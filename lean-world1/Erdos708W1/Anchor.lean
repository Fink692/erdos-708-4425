import Erdos708W1.Carrier
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Erdos708W1.Anchor

/-- Two disjoint consecutive half-open buckets cannot both bill the same weight. -/
theorem bucket_exclusive {a b c d w : ℝ} (h : b ≤ c) :
    ¬ (w ∈ Set.Ioc a b ∧ w ∈ Set.Ioc c d) :=
  fun ⟨hl, hr⟩ => (not_lt_of_ge (hl.2.trans h)) hr.1

theorem combine_bills {ordinary anchor O A delta : ℝ}
    (hd : 0 ≤ delta) (ho : ordinary ≤ O * delta) (ha : anchor ≤ A * delta)
    (h : O + A ≤ 1) : ordinary + anchor ≤ delta := by
  calc ordinary + anchor ≤ O * delta + A * delta := add_le_add ho ha
       _ = (O + A) * delta := (add_mul ..).symm
       _ ≤ delta := by simpa using mul_le_mul_of_nonneg_right h hd

/-- A single sample restricted to nested eligibility windows has nested winners.
Minimal companion sets make the shared-band events mutually exclusive. -/
theorem shared_sample_unique {α : Type*} [DecidableEq α]
    (sample E F C D : Finset α) (nested : E ⊆ F ∨ F ⊆ E)
    (hc : sample ∩ E = C) (hd : sample ∩ F = D)
    (hmin : ¬ C ⊂ D ∧ ¬ D ⊂ C) : C = D := by
  subst C
  subst D
  rcases nested with he | hf
  · exact Finset.Subset.antisymm (Finset.inter_subset_inter_left he)
      (by by_contra h; exact hmin.1 ⟨Finset.inter_subset_inter_left he,h⟩)
  · exact Finset.Subset.antisymm
      (by by_contra h; exact hmin.2 ⟨Finset.inter_subset_inter_left hf,h⟩)
      (Finset.inter_subset_inter_left hf)

/-- A larger label product cannot succeed at a larger reserve cutoff. -/
theorem fixed_count_unique {α : Type*} (cutoff product : α → ℕ)
    (antitone_cutoff : ∀ a b, product a ≤ product b → cutoff b ≤ cutoff a)
    {a b : α} (winners : ∀ x ∈ [a,b], ∀ y ∈ [a,b],
      cutoff x ≤ cutoff y → x ≠ y → product x < product y) : a = b := by
  by_contra h
  have ha : a ∈ [a,b] := by simp
  have hb : b ∈ [a,b] := by simp
  rcases le_total (product a) (product b) with h1 | h2
  · exact (not_lt_of_ge h1) (winners b hb a ha (antitone_cutoff a b h1) (Ne.symm h))
  · exact (not_lt_of_ge h2) (winners a ha b hb (antitone_cutoff b a h2) h)

open Finset

/-- The winning set for one common clock order restricted by a full-power cutoff. -/
def wins {α : Type*} (rank label : α → ℕ) (cut : ℕ) (C : Finset α) : Prop :=
  (∀ i ∈ C, label i ≤ cut) ∧
  ∀ i ∈ C, ∀ j, j ∉ C → label j ≤ cut → rank i < rank j

theorem winning_product_strict {α : Type*} (rank label : α → ℕ)
    (positive : ∀ i, 0 < label i) {C D : Finset α} {a b : ℕ}
    (hc : wins rank label a C) (hd : wins rank label b D)
    (hab : a ≤ b) (hne : C ≠ D) (hcard : C.card = D.card) :
    C.prod label < D.prod label := by
  classical
  obtain ⟨i,hi⟩ : (C \ D).Nonempty := sdiff_nonempty.mpr
    (fun h => hne (eq_of_subset_of_card_le h hcard.ge))
  obtain ⟨hiC, hiD⟩ := mem_sdiff.mp hi
  have hnew : (D \ C).Nonempty := sdiff_nonempty.mpr
    (fun h => hne (eq_of_subset_of_card_le h hcard.le).symm)
  have ha : 0 < a := (positive i).trans_le (hc.1 i hiC)
  have old : (C \ D).prod label ≤ a^(C \ D).card := by
    simpa using prod_le_prod' (s := C \ D)
      (fun j hj => hc.1 j (mem_sdiff.mp hj).1)
  have new' : a^(D \ C).card < (D \ C).prod label := by
    suffices h : (∏ _ ∈ D \ C, a) < (D \ C).prod label by simpa using h
    apply prod_lt_prod_of_nonempty (fun _ _ => ha) _ hnew
    intro j hj
    obtain ⟨hjD,hjC⟩ := mem_sdiff.mp hj
    by_contra! h
    exact (lt_asymm (hc.2 i hiC j hjC h)) (hd.2 j hjD i hiD ((hc.1 i hiC).trans hab))
  rw [card_sdiff_comm hcard] at old
  have both := mul_lt_mul_of_pos_right (old.trans_lt new')
    (prod_pos (s := C ∩ D) (fun j _ => positive j))
  rw [← prod_union (disjoint_sdiff_inter C D), sdiff_union_inter] at both
  rwa [inter_comm C D, ← prod_union (disjoint_sdiff_inter D C), sdiff_union_inter] at both

theorem fixed_race_unique {α : Type*} (rank label : α → ℕ) (positive : ∀ i, 0 < label i)
    (reserve M : ℕ) {C D : Finset α} (card : C.card = D.card)
    (hc : wins rank label (M/(reserve*C.prod label)) C)
    (hd : wins rank label (M/(reserve*D.prod label)) D)
    (hr : 0 < reserve) : C = D := by
  by_contra h
  have flip {A B : Finset α} (hp : A.prod label ≤ B.prod label) :
      M/(reserve*B.prod label) ≤ M/(reserve*A.prod label) :=
    Nat.div_le_div_left (Nat.mul_le_mul_left _ hp)
      (Nat.mul_pos hr (prod_pos fun j _ => positive j))
  rcases le_total (C.prod label) (D.prod label) with hp | hp
  · exact (not_lt_of_ge hp) (winning_product_strict _ _ positive hd hc (flip hp) (Ne.symm h) card.symm)
  · exact (not_lt_of_ge hp) (winning_product_strict _ _ positive hc hd (flip hp) h card)

/-- Lower bound for the probability of rejecting every eligible outsider in a
shared independent Bernoulli sample. Companions have inclusion probability α. -/
theorem band_sampling {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) {α b d : ℝ} (ha : 0 < α) (ha1 : α < 1)
    (hb : 0 < b) (hd : b ≤ d) (k : ℕ) :
    α^k*(1-α)^((∑ i ∈ S, min (w i) d)/b) ≤
      α^k*∏ i ∈ S, (1-α*min (w i/b) 1) := by
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha.le _)
  rw [Finset.sum_div, Real.rpow_sum_of_pos (sub_pos.mpr ha1)]
  apply prod_le_prod (fun i _ => (Real.rpow_pos_of_pos (sub_pos.mpr ha1) _).le)
  intro i hi
  have hu : 0 ≤ min (w i/b) 1 := le_min (div_nonneg (hw i hi) hb.le) zero_le_one
  have hmin : min (w i/b) 1 ≤ min (w i) d/b := by
    rw [← min_div_div_right hb.le]
    exact le_min (min_le_left ..) ((min_le_right ..).trans ((one_le_div hb).mpr hd))
  apply (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr ha1) (by linarith) hmin).trans
  simpa [sub_eq_add_neg, mul_comm] using
    rpow_one_add_le_one_add_mul_self (s := -α) (by linarith) hu (min_le_right ..)

end Erdos708W1.Anchor
