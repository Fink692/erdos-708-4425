import Erdos708W1.Carrier

namespace Erdos708W1.Carrier
open Finset

variable {α : Type*} [DecidableEq α]

/-- Expectation over one size-biased order sampled without replacement.
The observable sees the entire ordered list. -/
noncomputable def orderMean (w : α → ℝ) : ℕ → Finset α → (List α → ℝ) → ℝ
  | 0, _, f => f []
  | n+1, S, f => if S = ∅ then f [] else
      (∑ p ∈ S, w p * orderMean w n (S.erase p) (fun ps => f (p :: ps))) / ∑ p ∈ S, w p

theorem orderMean_const (w : α → ℝ) (n : ℕ) (S : Finset α) (v : ℝ)
    (positive : ∀ p ∈ S, 0 < w p) : orderMean w n S (fun _ => v) = v := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    rw [orderMean]
    split_ifs with he
    · rfl
    · have pos := Finset.sum_pos positive (Finset.nonempty_iff_ne_empty.mpr he)
      apply (div_eq_iff pos.ne').mpr
      rw [mul_comm,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [ih _ (fun q hq => positive q (Finset.mem_of_mem_erase hq))]

theorem orderMean_nonneg (w : α → ℝ) (n : ℕ) (S : Finset α) (f : List α → ℝ)
    (pos : ∀ p ∈ S, 0 ≤ w p) (hf : ∀ ps, 0 ≤ f ps) : 0 ≤ orderMean w n S f := by
  induction n generalizing S f with
  | zero => exact hf []
  | succ n ih =>
    rw [orderMean]
    split_ifs
    · exact hf []
    · exact div_nonneg (sum_nonneg fun p hp => mul_nonneg (pos p hp)
        (ih _ _ (fun q hq => pos q (mem_of_mem_erase hq)) (fun ps => hf (p :: ps))))
        (sum_nonneg pos)

/-- Once all members are drawn, extra sampling steps have no effect. -/
theorem orderMean_stable (w : α → ℝ) (n : ℕ) (S : Finset α) (f : List α → ℝ)
    (h : S.card ≤ n) : orderMean w (n+1) S f = orderMean w n S f := by
  induction n generalizing S f with
  | zero => have : S = ∅ := card_eq_zero.mp (Nat.le_zero.mp h); simp [this,orderMean]
  | succ n ih =>
    conv_lhs => rw [orderMean]
    conv_rhs => rw [orderMean]
    split_ifs
    · rfl
    · congr 1
      apply sum_congr rfl
      intro p hp
      rw [ih _ _ (by rw [card_erase_of_mem hp]; omega)]


/-- Deleting ineligible draws from a common full ordering has exactly
the law of a weighted race on the eligible set. -/
theorem orderMean_filter (w : α → ℝ) (keep : α → Bool) (n : ℕ) (S : Finset α)
    (f : List α → ℝ) (h : S.card ≤ n) (pos : ∀ p ∈ S, 0 < w p) :
    orderMean w n S (fun ps => f (ps.filter keep)) =
      orderMean w n (S.filter (fun p => keep p)) f := by
  induction n generalizing S f with
  | zero => rfl
  | succ n ih =>
    let E := S.filter (fun p => keep p)
    let R := S.filter (fun p => ¬ keep p)
    let v := orderMean w (n+1) E f
    change _ = v
    by_cases hs : S = ∅
    · subst S; simp [v,E,orderMean]
    have total := sum_pos pos (nonempty_iff_ne_empty.mpr hs)
    rw [orderMean,if_neg hs]
    apply (div_eq_iff total.ne').mpr
    have step (p : α) (hp : p ∈ S) (g : List α → ℝ) :=
      ih (S.erase p) g (by rw [card_erase_of_mem hp]; omega)
        (fun q hq => pos q (mem_of_mem_erase hq))
    have part : Disjoint E R := disjoint_left.mpr fun p he hr =>
      (mem_filter.mp hr).2 (mem_filter.mp he).2
    have cover : E ∪ R = S := by ext p; cases hkp : keep p <;> simp [E,R,hkp]
    have inside : (∑ p ∈ E, w p * orderMean w n (S.erase p) (fun ps => f ((p :: ps).filter keep))) =
        v * ∑ p ∈ E, w p := by
      by_cases he : E = ∅
      · simp [he]
      have eqv : v = (∑ p ∈ E, w p * orderMean w n (E.erase p) (fun ps => f (p :: ps))) /
          ∑ p ∈ E, w p := by simp only [v,orderMean,if_neg he]
      rw [eqv,div_mul_cancel₀ _ (sum_pos (fun p hp => pos p (mem_filter.mp hp).1)
        (nonempty_iff_ne_empty.mpr he)).ne']
      apply sum_congr rfl
      intro p hp
      have kp := (mem_filter.mp hp).2
      simp only [List.filter_cons,kp,if_true]
      rw [step p (mem_filter.mp hp).1 (fun ps => f (p :: ps))]
      congr 2
      ext; simp [E]; tauto
    have outside : (∑ p ∈ R, w p * orderMean w n (S.erase p) (fun ps => f ((p :: ps).filter keep))) =
        v * ∑ p ∈ R, w p := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      have kp := (mem_filter.mp hp).2
      simp [List.filter_cons,Bool.eq_false_iff.mpr kp]
      rw [step p (mem_filter.mp hp).1 f]
      have eq : (S.erase p).filter (fun q => keep q) = E := by
        ext q
        by_cases hqp : q = p
        · subst q; simp [E,kp]
        · simp [E,hqp]
      have size : E.card ≤ n := by
        rw [← eq]
        have le := card_filter_le (S.erase p) (fun q => keep q = true)
        rw [card_erase_of_mem (mem_filter.mp hp).1] at le
        omega
      rw [eq,← orderMean_stable w n E f size,mul_comm]
    calc
      _ = (∑ p ∈ E, _) + (∑ p ∈ R, _) := by rw [← sum_union part,cover]
      _ = _ := by rw [inside,outside,← mul_add,← sum_union part,cover]

/-- Indicator that the unordered first block of the ordering is precisely C. -/
noncomputable def prefixHit (C : Finset α) : List α → ℝ
  | [] => if C = ∅ then 1 else 0
  | p :: ps => if C = ∅ then 1 else if p ∈ C then prefixHit (C.erase p) ps else 0

theorem prefixHit_empty (ps : List α) : prefixHit (∅ : Finset α) ps = 1 := by
  cases ps <;> simp [prefixHit]

/-- Exact recursion for the probability of a particular unordered prefix. -/
theorem orderMean_prefix_step (w : α → ℝ) (n : ℕ) (S C : Finset α)
    (sub : C ⊆ S) (ne : C.Nonempty) (pos : ∀ p ∈ S, 0 < w p) :
    orderMean w (n+1) S (prefixHit C) =
      (∑ p ∈ C, w p * orderMean w n (S.erase p) (prefixHit (C.erase p))) / ∑ p ∈ S, w p := by
  rw [orderMean,if_neg (ne.mono sub).ne_empty]
  congr 1
  rw [← Finset.sum_filter_of_ne (s := S) (p := fun p => p ∈ C)
    (f := fun p => w p * orderMean w n (S.erase p) (fun ps => prefixHit C (p :: ps)))]
  · rw [show S.filter (· ∈ C) = C by ext p; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨sub h,h⟩⟩]
    exact sum_congr rfl fun p hp => by simp only [prefixHit,if_neg ne.ne_empty,if_pos hp]
  · intro p hp h
    contrapose! h
    simp only [prefixHit,if_neg ne.ne_empty,if_neg h]
    rw [orderMean_const w n (S.erase p) 0 (fun q hq => pos q (mem_of_mem_erase hq)),mul_zero]

noncomputable def prefixLower (l Y : ℝ) (k : ℕ) :=
  ∏ j ∈ range k, (((j+1 : ℕ) : ℝ)*l) / (((j+1 : ℕ) : ℝ)*l + Y)

theorem prefixLower_nonneg {l Y : ℝ} (hl : 0 < l) (hY : 0 ≤ Y) (k : ℕ) :
    0 ≤ prefixLower l Y k := by unfold prefixLower; positivity

/-- Per-prefix lower probability with a common lower rate on the winners
and a fixed upper bound on the competing mass. -/
theorem orderMean_prefix_lower (w : α → ℝ) (n : ℕ) (S C : Finset α) (l Y : ℝ)
    (sub : C ⊆ S) (steps : C.card ≤ n) (pos : ∀ p ∈ S, 0 < w p)
    (hl : 0 < l) (rates : ∀ p ∈ C, l ≤ w p) (hY : ∑ p ∈ S \ C, w p ≤ Y) :
    prefixLower l Y C.card ≤ orderMean w n S (prefixHit C) := by
  induction n generalizing S C with
  | zero =>
    have he : C = ∅ := card_eq_zero.mp (Nat.le_zero.mp steps)
    subst C; simp [prefixLower,orderMean,prefixHit]
  | succ n ih =>
    have emptyCase (he : C = ∅) : prefixLower l Y C.card ≤ orderMean w (n+1) S (prefixHit C) := by
      subst C
      simp only [card_empty,prefixLower,range_zero,prod_empty]
      rw [show prefixHit (∅ : Finset α) = (fun _ => 1) from funext prefixHit_empty,
        orderMean_const w (n+1) S 1 pos]
    rcases C.eq_empty_or_nonempty with he | ne
    · exact emptyCase he
    have ht := sum_pos pos (ne.mono sub)
    have hy := (sum_nonneg (fun p hp => (pos p (mem_sdiff.mp hp).1).le)).trans hY
    let k := C.card - 1
    have hc : C.card = k+1 := by have := ne.card_pos; dsimp [k]; omega
    let b := prefixLower l Y k
    have bound (p : α) (hp : p ∈ C) : b ≤ orderMean w n (S.erase p) (prefixHit (C.erase p)) := by
      have sub' := erase_subset_erase p sub
      have hd : S.erase p \ C.erase p = S \ C := by ext q; by_cases h : q = p <;> simp_all
      have rec := ih (S.erase p) (C.erase p) sub' (by rw [card_erase_of_mem hp]; omega)
        (fun q hq => pos q (mem_of_mem_erase hq)) (fun q hq => rates q (mem_of_mem_erase hq))
        (by simpa [hd] using hY)
      simpa only [card_erase_of_mem hp] using rec
    have hcMass : (C.card : ℝ)*l ≤ ∑ p ∈ C, w p := by simpa using sum_le_sum rates
    have part := sum_sdiff sub (f := w)
    have mass : (C.card : ℝ)*l / ((C.card : ℝ)*l+Y) ≤ (∑ p ∈ C, w p)/(∑ p ∈ S, w p) := by
      have hcl : 0 < (C.card : ℝ)*l := mul_pos (Nat.cast_pos.mpr ne.card_pos) hl
      rw [div_le_div_iff₀ (by positivity) ht]
      nlinarith [mul_le_mul_of_nonneg_left hY hcl.le,mul_le_mul_of_nonneg_right hcMass hy]
    rw [orderMean_prefix_step w n S C sub ne pos]
    calc
      _ = b * ((C.card : ℝ)*l / ((C.card : ℝ)*l+Y)) := by
        conv_lhs => rw [hc,prefixLower,prod_range_succ]
        rw [hc]; rfl
      _ ≤ b * ((∑ p ∈ C, w p)/(∑ p ∈ S, w p)) :=
        mul_le_mul_of_nonneg_left mass (prefixLower_nonneg hl hy k)
      _ = (∑ p ∈ C, w p * b)/(∑ p ∈ S, w p) := by rw [← sum_mul]; ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ ht.le
        exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (bound p hp) (pos p (sub hp)).le

/-- The event used by a carrier in a shared race, evaluated on the common
order and then restricted to its own eligibility window. -/
theorem shared_prefix_probability (w : α → ℝ) (S E C : Finset α) (l Y : ℝ)
    (sub : C ⊆ E) (window : E ⊆ S) (pos : ∀ p ∈ S, 0 < w p)
    (hl : 0 < l) (rates : ∀ p ∈ C, l ≤ w p) (outside : ∑ p ∈ E \ C, w p ≤ Y) :
    race (range C.card) (fun j => ((j+1 : ℕ) : ℝ)*l) Y ≤
      orderMean w S.card S (fun ps => prefixHit C (ps.filter (fun p => decide (p ∈ E)))) := by
  rw [orderMean_filter _ _ _ _ _ le_rfl pos]
  have eq : S.filter (fun p => decide (p ∈ E) = true) = E := by
    ext p
    simp only [mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hp => ⟨window hp,hp⟩⟩
  rw [eq]
  exact orderMean_prefix_lower w _ E C l Y sub (card_le_card (sub.trans window))
    (fun p hp => pos p (window hp)) hl rates outside

end Erdos708W1.Carrier