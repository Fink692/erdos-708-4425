import Erdos708W1.Anchor
import Erdos708W1.FiniteBudget

namespace Erdos708W1.LowMass
open Finset

variable {α : Type*} [DecidableEq α]

noncomputable def sampleMass (S : Finset α) (p : α → ℝ) (T : Finset α) : ℝ :=
  (∏ i ∈ T, p i) * ∏ i ∈ S \ T, (1-p i)

theorem sampleMass_sum (S : Finset α) (p : α → ℝ) :
    ∑ T ∈ S.powerset, sampleMass S p T = 1 := by
  simp [sampleMass, ← prod_add]

theorem sampleMass_window (S E C : Finset α) (hE : E ⊆ S) (hC : C ⊆ E) (p : α → ℝ) :
    ∑ T ∈ S.powerset.filter (fun T => T ∩ E = C), sampleMass S p T = sampleMass E p C := by
  classical
  let R := S \ E
  have splitMass (V : Finset α) (hv : V ∈ R.powerset) :
      sampleMass S p (C ∪ V) = sampleMass E p C * sampleMass R p V := by
    have hs : V ⊆ S \ E := mem_powerset.mp hv
    have disj : Disjoint C V := disjoint_left.mpr fun i hc hi => (mem_sdiff.mp (hs hi)).2 (hC hc)
    have diff : S \ (C ∪ V) = (E \ C) ∪ (R \ V) := by
      ext i
      have h1 := @hE i
      have h2 := @hC i
      have h3 : i ∈ V → i ∈ S ∧ i ∉ E := fun h => mem_sdiff.mp (hs h)
      simp only [R,mem_sdiff,mem_union]; tauto
    have rem : Disjoint (E \ C) (R \ V) := disjoint_left.mpr fun _ he hr =>
      (mem_sdiff.mp (mem_sdiff.mp hr).1).2 (mem_sdiff.mp he).1
    simp only [sampleMass,diff,prod_union disj,prod_union rem]; ring
  calc
    _ = ∑ V ∈ R.powerset, sampleMass S p (C ∪ V) := by
      symm
      apply sum_bij' (fun V _ => C ∪ V) (fun T _ => T \ E)
      · intro V hv
        have hs : V ⊆ S \ E := mem_powerset.mp hv
        refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hC.trans hE) (hs.trans sdiff_subset)),?_⟩
        ext i
        simp only [mem_inter,mem_union]
        exact ⟨fun h => h.1.elim id (fun hv => False.elim ((mem_sdiff.mp (hs hv)).2 h.2)),
          fun h => ⟨Or.inl h,hC h⟩⟩
      · intro T ht
        exact mem_powerset.mpr (fun i hi => mem_sdiff.mpr ⟨mem_powerset.mp (mem_filter.mp ht).1 (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩)
      · intro V hv
        have hs : V ⊆ S \ E := mem_powerset.mp hv
        ext i; simp only [mem_sdiff,mem_union]
        exact ⟨fun h => h.1.resolve_left (fun hc => h.2 (hC hc)),fun h => ⟨Or.inr h,(mem_sdiff.mp (hs h)).2⟩⟩
      · intro T ht
        rw [← (mem_filter.mp ht).2]
        ext i; simp only [mem_union,mem_inter,mem_sdiff]; tauto
      · intros; rfl
    _ = _ := by simp_rw [sum_congr rfl splitMass, ← mul_sum, sampleMass_sum, mul_one]

theorem shared_band_capacity (S : Finset α) (p : α → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1) (F : Finset (Finset α))
    (E : Finset α → Finset α) (sub : ∀ C ∈ F, C ⊆ E C ∧ E C ⊆ S)
    (nested : ∀ C ∈ F, ∀ D ∈ F, E C ⊆ E D ∨ E D ⊆ E C)
    (minimal : ∀ C ∈ F, ∀ D ∈ F, ¬ C ⊂ D) :
    ∑ C ∈ F, sampleMass (E C) p C ≤ 1 := by
  classical
  have marginal (C) (hc : C ∈ F) := sampleMass_window S (E C) C (sub C hc).2 (sub C hc).1 p
  calc
    _ = ∑ C ∈ F, ∑ T ∈ S.powerset, if T ∩ E C = C then sampleMass S p T else 0 := by
      apply sum_congr rfl; intro C hc; rw [← marginal C hc, sum_filter]
    _ ≤ ∑ T ∈ S.powerset, sampleMass S p T := by
      rw [sum_comm]
      apply sum_le_sum
      intro T ht
      have nn : 0 ≤ sampleMass S p T := mul_nonneg
        (prod_nonneg fun i hi => (hp i (mem_powerset.mp ht hi)).1)
        (prod_nonneg fun i hi => sub_nonneg.mpr (hp i (mem_sdiff.mp hi).1).2)
      by_cases hit : ∃ C ∈ F, T ∩ E C = C
      · obtain ⟨C,hc,win⟩ := hit
        rw [sum_eq_single_of_mem C hc,if_pos win]
        intro D hd ne
        exact if_neg (fun h => ne (Anchor.shared_sample_unique T _ _ _ _
          (nested D hd C hc) h win ⟨minimal D hd C hc,minimal C hc D hd⟩))
      · rw [sum_eq_zero (fun C hc => if_neg (fun h => hit ⟨C,hc,h⟩))]; exact nn
    _ = 1 := sampleMass_sum S p

/-- The lower probabilities used in a band fit simultaneously in one unit of payment. -/
theorem band_prices_sum (S : Finset α) (F : Finset (Finset α)) (E : Finset α → Finset α)
    (w : α → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (d : Finset α → ℝ) (hd : ∀ C ∈ F, b ≤ d C)
    (sub : ∀ C ∈ F, C ⊆ E C ∧ E C ⊆ S)
    (selected : ∀ C ∈ F, ∀ i ∈ C, b ≤ w i)
    (nested : ∀ C ∈ F, ∀ D ∈ F, E C ⊆ E D ∨ E D ⊆ E C)
    (minimal : ∀ C ∈ F, ∀ D ∈ F, ¬ C ⊂ D) :
    ∑ C ∈ F, a^C.card * (1-a)^((∑ i ∈ E C \ C, min (w i) (d C))/b) ≤ 1 := by
  let p := fun i => a * min (w i/b) 1
  have hp (i) (hi : i ∈ S) : 0 ≤ p i ∧ p i ≤ 1 := by
    have hl : 0 ≤ min (w i/b) 1 := le_min (div_nonneg (hw i hi) hb.le) zero_le_one
    exact ⟨mul_nonneg ha.le hl, (mul_le_mul_of_nonneg_left (min_le_right ..) ha.le).trans
      (by simpa using ha1.le)⟩
  apply le_trans _ (shared_band_capacity S p hp F E sub nested minimal)
  apply sum_le_sum
  intro C hc
  have hit : ∏ i ∈ C, p i = a^C.card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro i hi
    simp [p,min_eq_right ((one_le_div hb).mpr (selected C hc i hi))]
  rw [sampleMass,hit]
  exact Anchor.band_sampling _ w (fun i hi => hw i ((sub C hc).2 (mem_sdiff.mp hi).1))
    ha ha1 hb (hd C hc) _

theorem compiled_bucket_capacity (b : FiniteBudget.Bucket) (hb : b ∈ FiniteBudget.buckets) :
    max (10 * b.ordinary.foldl max 0) (b.tail.foldl max 0) +
      b.anchorTail + b.races.sum + (b.bands.map FiniteBudget.Band.cap).sum < 10^9 := by
  have h := List.all_eq_true.mp FiniteBudget.budgets_checked b hb
  simp only [FiniteBudget.check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

end Erdos708W1.LowMass
