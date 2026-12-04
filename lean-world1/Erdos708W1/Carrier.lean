import Erdos708W1.HighMass
import Mathlib.Tactic

namespace Erdos708W1.Carrier

/-- Increment of the target hinge when the next component is inserted. -/
noncomputable def increment (s w : ℝ) := max (s+w-1) 0 - max (s-1) 0

theorem increment_nonneg {s w : ℝ} (hw : 0 ≤ w) : 0 ≤ increment s w :=
  sub_nonneg.mpr (max_le_max_right 0 (by linarith))

theorem increment_eq {s w : ℝ} (hw : 0 ≤ w) :
    increment s w = min w (max (s+w-1) 0) := by
  unfold increment
  rcases le_total s 1 with h | h
  · rw [max_eq_right (by linarith : s-1 ≤ 0), sub_zero, min_eq_right (max_le (by linarith) hw)]
  · rw [max_eq_left (by linarith : 0 ≤ s+w-1), max_eq_left (by linarith : 0 ≤ s-1),
        min_eq_left (by linarith)]
    ring

noncomputable def payments (s : ℝ) : List ℝ → List ℝ
  | [] => []
  | w :: ws => increment s w :: payments (s+w) ws

theorem payments_sum (ws : List ℝ) (s : ℝ) :
    (payments s ws).sum = max (s + ws.sum - 1) 0 - max (s-1) 0 := by
  induction ws generalizing s with
  | nil => simp [payments]
  | cons w ws ih => simp [payments, increment, ih, add_assoc]

/-- Moving the smaller prime outside decreases the two-factor product. -/
theorem exchange {p q : ℝ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    p * (1 - 1/q) ≤ q * (1 - 1/p) := by
  have h : 0 ≤ (q-p)*(p*q-p-q) := by
    apply mul_nonneg (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ p-2 by linarith) (show 0 ≤ q-1 by linarith)]
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  apply (mul_le_mul_right (mul_pos hp0 hq0)).mp
  calc
    _ = p^2*(q-1) := by field_simp; ring
    _ ≤ q^2*(p-1) := by nlinarith
    _ = _ := by field_simp; ring

/-- The threshold-crossing member of an ordered list, retaining the earlier prefix. -/
theorem crossing {W s : ℝ} (ws : List ℝ) (hs : s ≤ W) (ht : W < s+ws.sum) :
    ∃ pre last rest, ws = pre ++ last :: rest ∧
      s+pre.sum ≤ W ∧ W < s+pre.sum+last := by
  induction ws generalizing s with
  | nil => simp at ht; linarith
  | cons w ws ih =>
    by_cases h : W < s+w
    · exact ⟨[], w, ws, rfl, by simpa using hs, by simpa using h⟩
    · obtain ⟨pre, last, rest, eq, h1, h2⟩ := ih (le_of_not_gt h)
        (by simpa [List.sum_cons, add_assoc] using ht)
      exact ⟨w::pre, last, rest, by simp [eq], by simpa [add_assoc] using h1,
        by simpa [add_assoc] using h2⟩

/-- Signed-interval aggregation of source and target payments by carrier. -/
theorem hinge_of_payments {ι : Type*} (C : Finset ι) (P : Profile) (a : ℤ) (M : ℕ)
    (source pay : ι → ℤ → ℝ)
    (hs : ∀ k ∈ interval 0 M, max (P.score k - (coefficient : ℝ)) 0 ≤ ∑ i ∈ C, source i k)
    (hc : ∀ i ∈ C, ∑ k ∈ interval 0 M, source i k ≤ ∑ x ∈ interval a M, pay i x)
    (ht : ∀ x ∈ interval a M, ∑ i ∈ C, pay i x ≤ max (P.score x-1) 0) :
    ProfileHinge P a M := by
  unfold ProfileHinge
  calc
    _ ≤ _ := Finset.sum_le_sum hs
    _ = _ := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum hc
    _ = _ := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum ht

open Finset

/-- The race probability for a list of lower bounds on the remaining total rates.
For the ordinary race use the rates l, 2l, ..., (h-1)l. -/
noncomputable def race {ι : Type*} (I : Finset ι) (rate : ι → ℝ) (y : ℝ) :=
  ∏ i ∈ I, rate i / (rate i+y)

theorem race_tangent {ι : Type*} (I : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 < r i) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    race I r z * (1 - (y-z) * ∑ i ∈ I, 1/(r i+z)) ≤ race I r y := by
  let u := fun i => (r i+y)/(r i+z)
  have hu : ∀ i ∈ I, 0 < u i := fun i hi =>
    div_pos (by linarith [hr i hi]) (by linarith [hr i hi])
  have hp : 0 < ∏ i ∈ I, u i := prod_pos hu
  have hl : Real.log (∏ i ∈ I, u i) ≤ (y-z) * ∑ i ∈ I, 1/(r i+z) := by
    rw [Real.log_prod _ _ (fun i hi => (hu i hi).ne'), mul_sum]
    apply sum_le_sum
    intro i hi
    apply (Real.log_le_sub_one_of_pos (hu i hi)).trans
    dsimp [u]
    have hn : r i + z ≠ 0 := by linarith [hr i hi]
    field_simp [hn]
  have he := Real.add_one_le_exp (-Real.log (∏ i ∈ I, u i))
  rw [Real.exp_neg, Real.exp_log hp] at he
  have hb : 1 - (y-z) * ∑ i ∈ I, 1/(r i+z) ≤ (∏ i ∈ I, u i)⁻¹ := by linarith
  have hz' : 0 ≤ race I r z := (prod_pos fun i hi => div_pos (hr i hi)
    (show 0 < r i + z by linarith [hr i hi])).le
  apply (mul_le_mul_of_nonneg_left hb hz').trans_eq
  rw [← div_eq_mul_inv, race, race, ← prod_div_distrib]
  apply prod_congr rfl
  intro i hi
  dsimp [u]
  field_simp [show r i+z ≠ 0 by linarith [hr i hi], show r i+y ≠ 0 by linarith [hr i hi]]

/-- Scaling the post-saturation tangent against the pre-saturation floor. -/
theorem scaled_affine {P A b m y : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hm : 0 ≤ m)
    (hy : 0 ≤ y) (hP : 0 ≤ P) (h : A ≤ P ∨ b-m*y ≤ P) :
    min 1 (A/b) * (b-m*y) ≤ P := by
  have hs : 0 ≤ min 1 (A/b) := le_min (by norm_num) (div_nonneg hA hb.le)
  rcases h with h | h
  · calc
      _ ≤ min 1 (A/b) * b := mul_le_mul_of_nonneg_left (by nlinarith) hs
      _ ≤ A := (le_div_iff₀ hb).mp (min_le_right ..)
      _ ≤ P := h
  · exact (mul_le_mul_of_nonneg_left h hs).trans
      (by simpa using mul_le_mul_of_nonneg_right (min_le_left 1 (A/b)) hP)

/-- The tangent bound averaged over the exact valuation class. -/
theorem race_mean {ι κ : Type*} (I : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 < r i) (T : Finset κ) (Y : κ → ℝ)
    (hy : ∀ x ∈ T, 0 ≤ Y x) {μ : ℝ} (hμ : 0 ≤ μ)
    (hmean : ∑ x ∈ T, Y x ≤ T.card * μ) :
    T.card * race I r μ ≤ ∑ x ∈ T, race I r (Y x) := by
  let d := ∑ i ∈ I, 1/(r i+μ)
  have hd : 0 ≤ d := sum_nonneg fun i hi => div_nonneg zero_le_one (by linarith [hr i hi])
  have hp : 0 ≤ race I r μ := prod_nonneg fun i hi =>
    div_nonneg (hr i hi).le (by linarith [hr i hi])
  have ht := sum_le_sum (fun x hx => race_tangent I r hr (hy x hx) hμ)
  change ∑ x ∈ T, race I r μ * (1-(Y x-μ)*d) ≤ _ at ht
  rw [← mul_sum, sum_sub_distrib, ← sum_mul, sum_sub_distrib] at ht
  simp only [sum_const, nsmul_eq_mul, mul_one] at ht
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmean) (mul_nonneg hd hp)]

noncomputable def momentRatio (r : ℕ) (a : ℝ) (j : ℕ) :=
  ((j : ℝ)-a) / (j.choose r : ℝ)

theorem moment_step {j r : ℕ} (h : r ≤ j) (a : ℝ) :
    (momentRatio r a (j+1) - momentRatio r a j) *
      ((j+1).choose r * ((j:ℝ)+1-r)) = r*a-((j:ℝ)+1)*(r-1 : ℝ) := by
  have ha : (0 : ℝ) < j.choose r := by exact_mod_cast Nat.choose_pos h
  have hb : (0 : ℝ) < (j+1).choose r := by exact_mod_cast Nat.choose_pos (show r ≤ j+1 by omega)
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq j r)
  push_cast [Nat.cast_sub (show r ≤ j+1 by omega)] at he
  unfold momentRatio
  push_cast
  rw [sub_mul]
  conv_lhs =>
    rhs
    rw [← he, ← mul_assoc, div_mul_cancel₀ _ ha.ne']
  rw [← mul_assoc, div_mul_cancel₀ _ hb.ne']
  ring

/-- The maximizing integer is characterized by the two inequalities defining
the floor of r*a/(r-1). Ties at an integer transition are permitted. -/
theorem moment_extremizer {r v : ℕ} {a : ℝ} (hr : 2 ≤ r) (hv : r ≤ v)
    (hlo : (v : ℝ)*(r-1 : ℝ) ≤ r*a)
    (hhi : r*a ≤ ((v : ℝ)+1)*(r-1 : ℝ)) (j : ℕ) (hj : r ≤ j) :
    momentRatio r a j ≤ momentRatio r a v := by
  have hr' : 0 ≤ (r-1 : ℝ) := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ r by omega))
  have pos (i : ℕ) (hi : r ≤ i) :
      0 < ((i+1).choose r : ℝ) * ((i:ℝ)+1-r) := by
    apply mul_pos
    · exact_mod_cast Nat.choose_pos (show r ≤ i+1 by omega)
    · have hh : (r:ℝ) ≤ i := by exact_mod_cast hi
      linarith
  have up (i : ℕ) (hi : r ≤ i) (hiv : i < v) :
      momentRatio r a i ≤ momentRatio r a (i+1) := by
    have hc : (i:ℝ)+1 ≤ v := by exact_mod_cast (show i+1 ≤ v by omega)
    have hs := moment_step hi a
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (pos i hi)
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hr']
  have down (i : ℕ) (hi : v ≤ i) :
      momentRatio r a (i+1) ≤ momentRatio r a i := by
    have hc : (v:ℝ) ≤ i := by exact_mod_cast hi
    have hs := moment_step (hv.trans hi) a
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_left _ (pos i (hv.trans hi))
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hr']
  rcases le_total j v with h | h
  · have chain (k : ℕ) (hk : j ≤ k) : k ≤ v → momentRatio r a j ≤ momentRatio r a k := by
      induction k, hk using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ k hk ih => exact fun hkv => (ih (by omega)).trans (up k (hj.trans hk) (by omega))
    exact chain v h le_rfl
  · clear hj
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (down i hi).trans ih

def fullPower (k p : ℕ) := p ^ k.factorization p

noncomputable def powerOrder (S : Finset ℕ) (k : ℕ) : List ℕ :=
  S.toList.mergeSort fun p q => decide (fullPower k p ≤ fullPower k q)

/-- Weight used by the assignment, including the possibly inactive reserve. -/
noncomputable def sourceWeight (P : Profile) (k p : ℕ) : ℝ :=
  if p ∈ P.primes then component P k p else 0

noncomputable def weightOrder (P : Profile) (k : ℕ) (bases : List ℕ) :=
  (bases.filter fun p => decide (0 < sourceWeight P k p)).mergeSort fun p q =>
    decide (sourceWeight P k q < sourceWeight P k p ∨
      (sourceWeight P k q = sourceWeight P k p ∧ p ≤ q))

noncomputable def firstCross (w : ℕ → ℝ) (s : ℝ) : List ℕ → List ℕ
  | [] => []
  | p :: ps => if 1+19/500 < s+w p then [p] else p :: firstCross w (s+w p) ps

noncomputable def reserveAllowance (θ : ℝ) : ℝ :=
  if θ ≤ 3/25 then 6/25 else if θ ≤ 9/50 then 29/50 else if θ ≤ 71/200 then 3/4 else 1

inductive Choice where
  | ordinary (labels : List ℕ)
  | anchor (pivot : ℕ) (companions : List ℕ)

/-- Exact exponents for the chosen bases are k.factorization. -/
noncomputable def assign (P : Profile) (k : ℕ) : Option Choice :=
  match (powerOrder k.primeFactors k).reverse with
  | [] => none
  | pivot :: rest =>
    let w := sourceWeight P k
    let labels := firstCross w 0 (weightOrder P k rest)
    if w pivot ≤ max (reserveAllowance (w (labels.getLastD 0))) (w (labels.headD 0)) then
      some (.ordinary labels)
    else some (.anchor pivot (firstCross w (w pivot) (weightOrder P k rest.tail)))

theorem target_payments_sum (P : Profile) (x : ℤ) :
    (payments 0 ((powerOrder P.primes x.natAbs).map (component P x))).sum =
      max (P.score x-1) 0 := by
  have h := ((List.mergeSort_perm P.primes.toList
    (fun p q => decide (fullPower x.natAbs p ≤ fullPower x.natAbs q))).map (component P x)).sum_eq
  rw [payments_sum, powerOrder, h, Finset.sum_map_toList]
  simp [Profile.score, component, ← Int.natCast_dvd, Nat.cast_pow]

/-- Markov's lower bound on the number of targets below a cutoff, including ties. -/
theorem markov_count {ι : Type*} (T : Finset ι) (Y : ι → ℝ) {X μ : ℝ}
    (hX : 0 < X) (hy : ∀ i ∈ T, 0 ≤ Y i) (hμ : ∑ i ∈ T, Y i ≤ T.card*μ) :
    T.card*(1-μ/X) ≤ ((T.filter fun i => Y i ≤ X).card : ℝ) := by
  classical
  have h := Finset.sum_le_sum (s := T) (f := fun i => if ¬ Y i ≤ X then X else 0)
    (g := Y) (fun i hi => by dsimp only; split_ifs with hh; exact hy i hi; exact le_of_not_ge hh)
  rw [← Finset.sum_filter] at h
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  have hc := Finset.filter_card_add_filter_neg_card_eq_card (s := T) (p := fun i => Y i ≤ X)
  have hc' := congrArg (Nat.cast : ℕ → ℝ) hc
  push_cast at hc'
  apply (mul_le_mul_right hX).mp
  rw [mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hX.ne']
  nlinarith [congrArg (fun v : ℝ => v*X) hc']

/-- Add the nested-layer increments to obtain the Markov staircase. -/
theorem staircase {ι κ : Type*} (T : Finset ι) (J : Finset κ) (Y pay : ι → ℝ)
    (X d : κ → ℝ) (μ : ℝ) (hy : ∀ i ∈ T, 0 ≤ Y i)
    (hμ : ∑ i ∈ T, Y i ≤ T.card*μ)
    (hX : ∀ j ∈ J, 0 < X j) (hd : ∀ j ∈ J, 0 ≤ d j)
    (hp : ∀ i ∈ T, (∑ j ∈ J, if Y i ≤ X j then d j else 0) ≤ pay i) :
    (∑ j ∈ J, d j * (T.card*(1-μ/X j))) ≤ ∑ i ∈ T, pay i := by
  apply le_trans _ (Finset.sum_le_sum hp)
  rw [Finset.sum_comm (s := T)]
  apply Finset.sum_le_sum
  intro j hj
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (markov_count T Y (hX j hj) hy hμ) (hd j hj)

/-- Chord from zero for the inverse of the ordinary race probability. -/
theorem inverse_race_chord {ι : Type*} (I : Finset ι) (d : ι → ℝ)
    (hd : ∀ i ∈ I, 0 ≤ d i) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ∏ i ∈ I, (1+t*d i) ≤ 1+t*((∏ i ∈ I, (1+d i))-1) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have di := hd i (mem_insert_self ..)
    have ds : ∀ j ∈ S, 0 ≤ d j := fun j hj => hd j (mem_insert_of_mem hj)
    have hP : 1 ≤ ∏ j ∈ S, (1+d j) := by
      simpa using prod_le_prod (fun j (_ : j ∈ S) => zero_le_one (α := ℝ))
        (fun j hj => show (1:ℝ) ≤ 1+d j by linarith [ds j hj])
    rw [prod_insert hi, prod_insert hi]
    apply (mul_le_mul_of_nonneg_left (ih ds) (by positivity)).trans
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht1)) di)
      (sub_nonneg.mpr hP)]

noncomputable def invRace {ι : Type*} (I : Finset ι) (r : ι → ℝ) (y : ℝ) :=
  ∏ i ∈ I, (1+y/r i)

theorem race_mul_inverse {ι : Type*} (I : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 < r i) {y : ℝ} (hy : 0 ≤ y) :
    race I r y * invRace I r y = 1 := by
  unfold race invRace
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i hi
  field_simp [(hr i hi).ne', show r i+y ≠ 0 by linarith [hr i hi]]

theorem before_saturation {ι : Type*} (I : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 < r i) {g l y : ℝ} (hg : 0 ≤ g) (hgl : g < l)
    (hy : 0 ≤ y) (hys : y ≤ l-g) :
    min g (l*race I r (l-g)) ≤ (g+y)*race I r y := by
  let A := min g (l*race I r (l-g))
  let t := y/(l-g)
  have ht : 0 ≤ t := div_nonneg hy (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr hys
  have heq : t*(l-g) = y := div_mul_cancel₀ _ (by linarith)
  have hpos (x : ℝ) (hx : 0 ≤ x) : 0 < race I r x :=
    prod_pos fun i hi => div_pos (hr i hi) (by linarith [hr i hi])
  have hA : 0 ≤ A := le_min hg (mul_nonneg (by linarith) (hpos _ (by linarith)).le)
  have hch := inverse_race_chord I (fun i => (l-g)/r i)
    (fun i hi => div_nonneg (by linarith) (hr i hi).le) ht ht1
  simp only [← mul_div_assoc, heq] at hch
  change invRace I r y ≤ 1+t*(invRace I r (l-g)-1) at hch
  have hR := race_mul_inverse I r hr (y := l-g) (by linarith)
  have hinv : 0 ≤ invRace I r (l-g) := prod_nonneg fun i hi =>
    add_nonneg zero_le_one (div_nonneg (by linarith) (hr i hi).le)
  have hAl : A * invRace I r (l-g) ≤ l := calc
    _ ≤ (l*race I r (l-g)) * invRace I r (l-g) :=
      mul_le_mul_of_nonneg_right (min_le_right ..) hinv
    _ = l := by rw [mul_assoc,hR,mul_one]
  have hAg : A ≤ g := min_le_left .. 
  have hAy : A*invRace I r y ≤ g+y := by
    nlinarith [mul_le_mul_of_nonneg_left hch hA, mul_le_mul_of_nonneg_left hAl ht,
      mul_le_mul_of_nonneg_left hAg (sub_nonneg.mpr ht1)]
  change A ≤ _
  have hmul := mul_le_mul_of_nonneg_right hAy (hpos y hy).le
  rwa [mul_assoc, mul_comm (invRace I r y), race_mul_inverse I r hr hy, mul_one] at hmul

/-- The scaled affine lower bound for the full payment, including the
unsaturated interval. The factor l multiplies the race before differentiation. -/
theorem affine_payment {ι : Type*} (I : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 < r i) {g l y z : ℝ} (hg : 0 ≤ g) (hgl : g < l)
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let f := l * race I r z
    let m := f * ∑ i ∈ I, 1/(r i+z)
    let b := f + m*z
    let A := min g (l*race I r (l-g))
    min 1 (A/b) * (b-m*y) ≤ min l (g+y) * race I r y := by
  dsimp only
  have hpos (x : ℝ) (hx : 0 ≤ x) : 0 < race I r x := prod_pos fun i hi =>
    div_pos (hr i hi) (by linarith [hr i hi])
  have hl : 0 < l := hg.trans_lt hgl
  have hd : 0 ≤ ∑ i ∈ I, 1/(r i+z) := sum_nonneg fun i hi =>
    div_nonneg zero_le_one (by linarith [hr i hi])
  apply scaled_affine (le_min hg (mul_nonneg hl.le (hpos _ (by linarith)).le))
    (by have := hpos z hz; positivity) (by have := hpos z hz; positivity) hy
    (mul_nonneg (le_min hl.le (by linarith)) (hpos _ hy).le)
  rcases le_total (g+y) l with h | h
  · left
    rw [min_eq_right h]
    exact before_saturation I r hr hg hgl hy (by linarith)
  · right
    rw [min_eq_left h]
    have ht := mul_le_mul_of_nonneg_left (race_tangent I r hr hy hz) hl.le
    linarith only [ht]

/-- Among prime sets of size n, the first n primes minimize a product of
positive nondecreasing factors. -/
theorem first_primes_minimize (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (f : ℕ → ℝ) (hf : ∀ p, Nat.Prime p → 0 ≤ f p)
    (hm : ∀ p q, Nat.Prime p → Nat.Prime q → p ≤ q → f p ≤ f q) :
    (∏ i ∈ range S.card, f (Nat.nth Nat.Prime i)) ≤ S.prod f := by
  induction S using Finset.induction_on_max with
  | h0 => simp
  | step a S hlt ih =>
    have ha := hS a (mem_insert_self ..)
    have hs : ∀ p ∈ S, Nat.Prime p := fun p hp => hS p (mem_insert_of_mem hp)
    have hc : S.card ≤ Nat.count Nat.Prime a := by
      rw [Nat.count_eq_card_filter_range]
      apply card_le_card
      exact fun p hp => mem_filter.mpr ⟨mem_range.mpr (hlt p hp),hs p hp⟩
    have hn := (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone hc
    rw [Nat.nth_count ha] at hn
    have hna : a ∉ S := fun h => (hlt a h).false
    rw [card_insert_of_not_mem hna, prod_range_succ, prod_insert hna, mul_comm (f a)]
    exact mul_le_mul (ih hs) (hm _ _ (Nat.prime_nth_prime _) ha hn)
      (hf _ (Nat.prime_nth_prime _)) (prod_nonneg fun p hp => hf p (hs p hp))

noncomputable def eulerFactor (p : ℕ) : ℝ := 1-1/(p:ℝ)
noncomputable def exteriorFactor (p : ℕ) : ℝ := p / eulerFactor p

theorem prime_exchange_bound (C J : Finset ℕ) (disj : Disjoint J C)
    (primes : ∀ p ∈ J ∪ C, Nat.Prime p) :
    (∏ i ∈ range J.card, (Nat.nth Nat.Prime i : ℝ)) *
      (∏ i ∈ range C.card, eulerFactor (Nat.nth Nat.Prime (J.card+i))) ≤
      (∏ p ∈ J, (p:ℝ)) * C.prod eulerFactor := by
  have pos (p : ℕ) (hp : Nat.Prime p) : 0 < eulerFactor p := by
    have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have mono (p q : ℕ) (hp : Nat.Prime p) (_hq : Nat.Prime q) (hpq : p ≤ q) :
      eulerFactor p ≤ eulerFactor q :=
    sub_le_sub_left (one_div_le_one_div_of_le (by exact_mod_cast hp.pos) (by exact_mod_cast hpq)) _
  have h₁ := first_primes_minimize (J ∪ C) primes eulerFactor (fun p h => (pos p h).le) mono
  have h₂ := first_primes_minimize J (fun p hp => primes p (mem_union_left _ hp)) exteriorFactor
    (fun p h => div_nonneg (Nat.cast_nonneg _) (pos p h).le) (fun p q hp hq hpq =>
      (div_le_div_iff₀ (pos p hp) (pos q hq)).mpr
        (exchange (by exact_mod_cast hp.two_le) (by exact_mod_cast hpq)))
  have cancel (S : Finset ℕ) (g : ℕ → ℕ) (h : ∀ i ∈ S, Nat.Prime (g i)) :
      (∏ i ∈ S, eulerFactor (g i)) * (∏ i ∈ S, exteriorFactor (g i)) =
      ∏ i ∈ S, (g i : ℝ) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    rw [exteriorFactor, mul_comm, div_mul_cancel₀ _ (pos _ (h i hi)).ne']
  have joint := mul_le_mul h₁ h₂
    (prod_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (pos _ (Nat.prime_nth_prime i)).le)
    (prod_nonneg fun i hi => (pos i (primes i hi)).le)
  rw [card_union_of_disjoint disj, prod_range_add, prod_union disj] at joint
  rw [mul_right_comm, cancel _ _ (fun i _ => Nat.prime_nth_prime i)] at joint
  have hJ : J.prod eulerFactor * J.prod exteriorFactor = ∏ p ∈ J, (p:ℝ) := cancel J id (fun i hi => primes i (mem_union_left _ hi))
  rw [mul_right_comm (J.prod eulerFactor), hJ] at joint
  exact joint

theorem cube_moment (ps : List ℝ) (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1)
    {a : ℝ} {r v : ℕ} (hr : 2 ≤ r) (hv : r ≤ v) (ha : (r:ℝ)-1 ≤ a)
    (hav : a ≤ v) (hlo : (v:ℝ)*(r-1 : ℝ) ≤ r*a)
    (hhi : r*a ≤ ((v:ℝ)+1)*(r-1 : ℝ)) :
    max (ps.sum-a) 0 ≤ momentRatio r a v * elementary ps r := by
  let A := momentRatio r a v
  let f := fun j : ℕ => A * j.choose r
  have hn : 0 ≤ A := div_nonneg (sub_nonneg.mpr hav) (Nat.cast_nonneg _)
  have eq : expectation ps f = A*elementary ps r := by
    simpa [f, expectation_choose] using expectation_linear ps A 0
      (fun j => (j.choose r : ℝ)) (fun _ => 0)
  rw [← eq]
  apply max_le
  · have h := expectation_affine_lower ps hp f 1 (-a) (by
      intro j
      simp only [one_mul, ← sub_eq_add_neg]
      by_cases hj : r ≤ j
      · exact (div_le_iff₀ (show (0:ℝ) < j.choose r by exact_mod_cast Nat.choose_pos hj)).mp
          (moment_extremizer hr hv hlo hhi j hj)
      · have hj' : (j:ℝ)+1 ≤ r := by exact_mod_cast (show j+1 ≤ r by omega)
        change _ ≤ A * (j.choose r : ℝ)
        exact (show (j:ℝ)-a ≤ 0 by linarith).trans (mul_nonneg hn (Nat.cast_nonneg _)))
    simpa [sub_eq_add_neg] using h
  · simpa using expectation_affine_lower ps hp f 0 0 (fun j => by
      simpa [f] using mul_nonneg hn (show (0:ℝ) ≤ j.choose r by positivity))

end Erdos708W1.Carrier
