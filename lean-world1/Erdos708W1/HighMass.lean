import Erdos708W1.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
namespace Erdos708W1

def H : ℚ := 1011/1000
def Q : ℕ := 210

theorem high_mass_margin :
    1 < (1-1/(Q : ℚ))*H - (5-coefficient)*H^5/120 -
      (coefficient-4)*H^6/720 := by norm_num [H, Q, coefficient]

theorem excess_le_choose (j k : ℕ) : j-k ≤ j.choose (k+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.choose_succ_succ]
    by_cases h : k ≤ j
    · have := Nat.choose_pos h
      change j+1-k ≤ j.choose k + j.choose (k+1)
      omega
    · omega

/-- Elementary symmetric coefficients, by adjoining one Bernoulli parameter. -/
noncomputable def elementary : List ℝ → ℕ → ℝ
  | [], r => if r = 0 then 1 else 0
  | _ :: _, 0 => 1
  | p :: ps, r+1 => elementary ps (r+1) + p * elementary ps r

noncomputable def expectation : List ℝ → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | p :: ps, f => (1-p)*expectation ps f + p*expectation ps (fun j => f (j+1))

theorem expectation_choose (ps : List ℝ) (k : ℕ) :
    expectation ps (fun j => (j.choose k : ℝ)) = elementary ps k := by
  have linear : ∀ (l : List ℝ) (f g : ℕ → ℝ),
      expectation l (fun j => f j + g j) = expectation l f + expectation l g := by
    intro l
    induction l with
    | nil => simp [expectation]
    | cons p l ih =>
      intro f g
      simp only [expectation]
      rw [ih f g, ih (fun j => f (j+1)) (fun j => g (j+1))]
      ring
  induction ps generalizing k with
  | nil => cases k <;> simp [expectation, elementary]
  | cons p ps ih =>
    cases k with
    | zero =>
      simp only [expectation, Nat.choose_zero_right, Nat.cast_one, elementary]
      have h := ih 0
      simp only [Nat.choose_zero_right, Nat.cast_one] at h
      have one : elementary ps 0 = 1 := by cases ps <;> rfl
      rw [h, one]
      ring
    | succ k =>
      simp only [expectation, elementary, Nat.choose_succ_succ, Nat.cast_add]
      rw [linear, ih, ih]
      ring

theorem expectation_affine_lower (ps : List ℝ)
    (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) (f : ℕ → ℝ) (m b : ℝ)
    (hf : ∀ j, m*j+b ≤ f j) : m*ps.sum+b ≤ expectation ps f := by
  induction ps generalizing f b with
  | nil => simpa [expectation] using hf 0
  | cons p ps ih =>
    have h := hp p (by simp)
    have hs : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 := fun q hq => hp q (by simp [hq])
    have h₀ := ih hs f b hf
    have h₁ := ih hs (fun j => f (j+1)) (m+b) (by
      intro j
      have := hf (j+1)
      push_cast at this
      linarith)
    simp only [List.sum_cons, expectation]
    nlinarith [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr h.2),
      mul_le_mul_of_nonneg_left h₁ h.1]

theorem expectation_linear (ps : List ℝ) (a b : ℝ) (f g : ℕ → ℝ) :
    expectation ps (fun j => a*f j+b*g j) =
      a*expectation ps f+b*expectation ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih =>
    simp only [expectation]
    rw [ih f g, ih (fun j => f (j+1)) (fun j => g (j+1))]
    ring

theorem bernoulli_hinge (ps : List ℝ) (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    max (ps.sum - (coefficient : ℝ)) 0 ≤
      (5-coefficient : ℝ)*elementary ps 5 + (coefficient-4 : ℝ)*elementary ps 6 := by
  let c : ℝ := coefficient
  have hc : 4 ≤ c ∧ c ≤ 5 := by norm_num [c, coefficient]
  let f := fun j : ℕ => (5-c)*(j.choose 5 : ℝ)+(c-4)*(j.choose 6 : ℝ)
  have eq : expectation ps f = (5-c)*elementary ps 5+(c-4)*elementary ps 6 := by
    unfold f
    rw [expectation_linear, expectation_choose, expectation_choose]
  change max (ps.sum-c) 0 ≤ _
  rw [← eq]
  apply max_le
  · have h := expectation_affine_lower ps hp f 1 (-c) (by
      intro j
      have aux (k : ℕ) : (j : ℝ)-k ≤ (j.choose (k+1) : ℝ) := by
        have hh : j ≤ j.choose (k+1) + k := by have := excess_le_choose j k; omega
        have hh' : (j : ℝ) ≤ (j.choose (k+1) : ℝ)+k := by exact_mod_cast hh
        linarith
      have h5 := aux 4
      have h6 := aux 5
      norm_num at h5 h6
      unfold f
      nlinarith [mul_le_mul_of_nonneg_left h5 (sub_nonneg.mpr hc.2),
        mul_le_mul_of_nonneg_left h6 (sub_nonneg.mpr hc.1)])
    simpa [sub_eq_add_neg] using h
  · have h := expectation_affine_lower ps hp f 0 0 (by
      intro j
      simp only [zero_mul, zero_add]
      exact add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _))
        (mul_nonneg (by linarith) (Nat.cast_nonneg _)))
    simpa using h

open Finset

/-- Below the cutoff product there is room for at most three distinct prime factors. -/
theorem small_cofactor (m : ℕ) (hm : 0 < m) (hQ : m < Q) : m.primeFactors.card ≤ 3 := by
  classical
  by_contra! h
  obtain ⟨s, hs, h5⟩ := exists_subset_card_eq (show 4 ≤ m.primeFactors.card by omega)
  let f := s.orderEmbOfFin h5
  have prime (i : Fin 4) : (f i).Prime :=
    Nat.prime_of_mem_primeFactors (hs (s.orderEmbOfFin_mem h5 i))
  have h0 := (prime 0).two_le
  have h1 : 3 ≤ f 1 := by have := f.strictMono (show (0 : Fin 4) < 1 by decide); omega
  have h2 : 5 ≤ f 2 := by
    have := f.strictMono (show (1 : Fin 4) < 2 by decide)
    by_contra! hh
    have eq : f 2 = 4 := by omega
    have := prime 2
    rw [eq] at this
    exact (by decide : ¬ Nat.Prime 4) this
  have h3 : 7 ≤ f 3 := by
    have := f.strictMono (show (2 : Fin 4) < 3 by decide)
    by_contra! hh
    have eq : f 3 = 6 := by omega
    have := prime 3
    rw [eq] at this
    exact (by decide : ¬ Nat.Prime 6) this
  have prodLower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) h3
  have eq : ∏ p ∈ s, p = ∏ i, f i := by
    conv_lhs => rw [← s.map_orderEmbOfFin_univ h5]
    rw [prod_map]
    rfl
  rw [Fin.prod_univ_four] at eq
  have div : (∏ p ∈ s, p) ∣ m := dvd_trans (prod_dvd_prod_of_subset _ _ _ hs) (Nat.prod_primeFactors_dvd m)
  have := Nat.le_of_dvd hm div
  unfold Q at hQ
  omega

theorem score_le_primeFactors (P : Profile) (k : ℕ) (hk : 0 < k) :
    P.score k ≤ k.primeFactors.card := by
  unfold Profile.score
  calc
    _ ≤ ∑ p ∈ P.primes, (if p ∈ k.primeFactors then (1 : ℝ) else 0) := by
      apply sum_le_sum
      intro p hp
      split_ifs with h
      · apply le_trans _ (P.capped p hp)
        apply sum_le_sum
        intro i _
        split_ifs <;> first | exact le_rfl | exact P.nonneg p i
      · apply le_of_eq
        apply sum_eq_zero
        intro i _
        apply if_neg
        intro hd
        have hd' : p^(i+1) ∣ k := by exact_mod_cast hd
        exact h (Nat.mem_primeFactors.mpr ⟨P.prime p hp,
          dvd_trans (dvd_pow_self p (Nat.succ_ne_zero i)) hd', hk.ne'⟩)
    _ ≤ _ := by
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_le_card (show P.primes.filter (· ∈ k.primeFactors) ⊆ k.primeFactors
        from fun _ hx => (mem_filter.mp hx).2)

theorem large_power_score (P : Profile) (k M p e : ℕ) (hp : p.Prime) (hk : 0 < k)
    (hM : k ≤ M) (hd : p^(e+1) ∣ k) (large : M / Q < p^(e+1)) :
    P.score k ≤ 4 := by
  obtain ⟨m,heq⟩ := hd
  have hm : 0 < m := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at heq; omega
  have hl : M < p^(e+1)*Q := (Nat.div_lt_iff_lt_mul (by decide : 0 < Q)).mp large
  have hq : m < Q := by
    apply Nat.lt_of_mul_lt_mul_left (a := p^(e+1))
    omega
  have hc := small_cofactor m hm hq
  have hcard : k.primeFactors.card ≤ 4 := by
    rw [heq, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hm.ne',
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp]
    have := card_union_le ({p} : Finset ℕ) m.primeFactors
    simp only [card_singleton] at this
    omega
  exact (score_le_primeFactors P k hk).trans (by exact_mod_cast hcard)

/-- Delete activation powers above the high-mass cutoff. -/
noncomputable def cut (P : Profile) (M : ℕ) : Profile where
  primes := P.primes
  prime := P.prime
  depth := P.depth
  weight := fun p i => if p^(i+1) ≤ M/Q then P.weight p i else 0
  nonneg := by intro p i; split_ifs <;> simp [P.nonneg]
  capped := by
    intro p hp
    apply le_trans _ (P.capped p hp)
    apply sum_le_sum
    intro i _
    split_ifs <;> simp [P.nonneg]

theorem cut_score_le (P : Profile) (M : ℕ) (x : ℤ) : (cut P M).score x ≤ P.score x := by
  unfold Profile.score cut
  dsimp only
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro i _
  split_ifs <;> simp_all [P.nonneg]

theorem cut_prefix_hinge (P : Profile) (M k : ℕ) (hk : 0 < k) (hM : k ≤ M) :
    max ((cut P M).score k - (coefficient : ℝ)) 0 =
    max (P.score k - (coefficient : ℝ)) 0 := by
  by_cases big : ∃ p ∈ P.primes, ∃ i ∈ range (P.depth p),
      p^(i+1) ∣ k ∧ M/Q < p^(i+1)
  · obtain ⟨p,hp,i,_,hd,hq⟩ := big
    have h := large_power_score P k M p i (P.prime p hp) hk hM hd hq
    have hc : (4 : ℝ) ≤ coefficient := by norm_num [coefficient]
    have hl := cut_score_le P M k
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  · congr 2
    unfold Profile.score cut
    dsimp only
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro i hi
    by_cases hd : (p : ℤ)^(i+1) ∣ (k : ℤ)
    · have hd' : p^(i+1) ∣ k := by exact_mod_cast hd
      have hl : p^(i+1) ≤ M/Q := le_of_not_gt fun hh => big ⟨p,hp,i,hi,hd',hh⟩
      simp [hd,hl]
    · simp [hd]

/-- The final deterministic step of the high-mass argument. -/
theorem hinge_of_truncated_total {ι : Type*} (P T : Finset ι) (S : ι → ℝ) (c : ℝ)
    (supply : ∑ x ∈ P, S x ≤ ∑ x ∈ T, S x)
    (trunc : (T.card : ℝ) ≤ ∑ x ∈ P, min (S x) c) :
    ∑ x ∈ P, max (S x-c) 0 ≤ ∑ x ∈ T, max (S x-1) 0 := by
  have split (s : Finset ι) (v : ℝ) :
      (∑ x ∈ s, max (S x-v) 0) + (∑ x ∈ s, min (S x) v) = ∑ x ∈ s, S x := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rcases le_total (S x) v with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), zero_add]
    · rw [min_eq_right h, max_eq_left (by linarith)]
      ring
  have h : ∑ x ∈ T, min (S x) 1 ≤ (T.card : ℝ) := by
    simpa using (sum_le_sum (s := T) (fun x _ => min_le_right (S x) (1 : ℝ)))
  linarith [split P c, split T 1]

private theorem power_tangent (s p : ℝ) (hs : 0 ≤ s) (hp : 0 ≤ p) (k : ℕ) :
    s^(k+1) + (k+1 : ℕ)*p*s^k ≤ (p+s)^(k+1) := by
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg hp hs)
    have rem : 0 ≤ ((k : ℝ)+1)*p^2*s^k := by positivity
    simp only [pow_succ, Nat.cast_add, Nat.cast_one] at h ⊢
    nlinarith

theorem elementary_moment (ps : List ℝ) (hp : ∀ p ∈ ps, 0 ≤ p) (k : ℕ) :
    (k.factorial : ℝ)*elementary ps k ≤ ps.sum^k := by
  induction ps generalizing k with
  | nil => cases k <;> simp [elementary]
  | cons p ps ih =>
    have hp' := hp p (by simp)
    have hs : ∀ q ∈ ps, 0 ≤ q := fun q hq => hp q (by simp [hq])
    cases k with
    | zero => simp [elementary]
    | succ k =>
      have h₀ := ih hs (k+1)
      have h₁ := mul_le_mul_of_nonneg_left (ih hs k)
        (mul_nonneg (show 0 ≤ ((k+1 : ℕ) : ℝ) by positivity) hp')
      have h₂ := power_tangent ps.sum p (List.sum_nonneg hs) hp' k
      simp only [elementary, List.sum_cons, Nat.factorial_succ, Nat.cast_mul] at h₀ ⊢
      nlinarith

noncomputable def component (P : Profile) (x : ℤ) (p : ℕ) : ℝ :=
  ∑ i ∈ range (P.depth p), if (p^(i+1) : ℕ) ∣ x.natAbs then P.weight p i else 0

noncomputable def baseMass (P : Profile) (p : ℕ) : ℝ :=
  ∑ i ∈ range (P.depth p), P.weight p i / (p : ℝ)^(i+1)

def multiples (M d : ℕ) := (interval 0 M).filter (fun x => d ∣ x.natAbs)

private theorem multiples_card (M d : ℕ) (hd : 0 < d) : (multiples M d).card = M/d := by
  simpa [multiples, Int.natCast_dvd] using prefix_multiples M d hd

private theorem intersect_multiples (M d q : ℕ) (cop : Nat.Coprime d q) :
    (multiples M d).filter (fun x => q ∣ x.natAbs) = multiples M (d*q) := by
  ext x
  simp only [multiples, mem_filter]
  constructor
  · rintro ⟨⟨hx,hd⟩,hq⟩
    exact ⟨hx,cop.mul_dvd_of_dvd_of_dvd hd hq⟩
  · rintro ⟨hx,h⟩
    exact ⟨⟨hx,dvd_trans (dvd_mul_right _ _) h⟩,dvd_trans (dvd_mul_left _ _) h⟩

private theorem elementary_zero (ps : List ℝ) : elementary ps 0 = 1 := by cases ps <;> rfl

theorem prefix_moment (P : Profile) (M : ℕ) (ps : List ℕ)
    (distinct : ps.Nodup) (pr : ∀ p ∈ ps, p.Prime) (k d : ℕ) (hd : 0 < d)
    (cop : ∀ p ∈ ps, Nat.Coprime d p) :
    ∑ x ∈ multiples M d, elementary (ps.map (component P x)) k ≤
      (M : ℝ)/d * elementary (ps.map (baseMass P)) k := by
  have count (d : ℕ) (hd : 0 < d) : ((multiples M d).card : ℝ) ≤ (M : ℝ)/d := by
    rw [multiples_card M d hd, le_div_iff₀ (by exact_mod_cast hd : 0 < (d : ℝ))]
    exact_mod_cast Nat.div_mul_le_self M d
  induction ps generalizing k d with
  | nil =>
    cases k <;> simp [elementary, count d hd]
  | cons p ps ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp distinct
    have hp := pr p (by simp)
    have hr : ∀ q ∈ ps, q.Prime := fun q h => pr q (by simp [h])
    have hc : ∀ q ∈ ps, Nat.Coprime d q := fun q h => cop q (by simp [h])
    cases k with
    | zero => simpa [elementary_zero] using count d hd
    | succ k =>
      simp only [List.map_cons, elementary, sum_add_distrib, mul_add]
      apply add_le_add (ih nd hr _ _ hd hc)
      unfold component baseMass at *
      simp_rw [sum_mul]
      rw [sum_comm, mul_sum]
      apply sum_le_sum
      intro i _
      let q := p^(i+1)
      have hq : 0 < q := pow_pos hp.pos _
      have cp : Nat.Coprime d q := (cop p (by simp)).pow_right _
      have other : ∀ u ∈ ps, Nat.Coprime (d*q) u := by
        intro u hu
        exact Nat.coprime_mul_iff_left.mpr ⟨hc u hu, ((Nat.coprime_primes hp (hr u hu)).mpr
          (by rintro rfl; exact notin hu)).pow_left _⟩
      have step := ih nd hr k (d*q) (Nat.mul_pos hd hq) other
      simp only [ite_mul, zero_mul]
      rw [← sum_filter, intersect_multiples M d q cp, ← mul_sum]
      apply le_trans (mul_le_mul_of_nonneg_left step (P.nonneg p i))
      push_cast
      simp [q, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

private theorem component_eq (P : Profile) (x : ℤ) (p : ℕ) :
    component P x p = ∑ i ∈ range (P.depth p),
      if (p : ℤ)^(i+1) ∣ x then P.weight p i else 0 := by
  simp only [component, ← Int.natCast_dvd, Nat.cast_pow]

theorem prefix_score_lower (P : Profile) (M : ℕ)
    (support : ∀ p ∈ P.primes, ∀ i ∈ range (P.depth p),
      M/Q < p^(i+1) → P.weight p i = 0) :
    (M : ℝ)*(1-1/(Q : ℝ))*P.reciprocalMass ≤ ∑ x ∈ interval 0 M, P.score x := by
  unfold Profile.reciprocalMass Profile.score
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro p hp
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro i hi
  let q := p^(i+1)
  have hq : 0 < q := pow_pos (P.prime p hp).pos _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have eq : ((interval 0 M).filter (fun x => (p : ℤ)^(i+1) ∣ x)).card = M/q := by
    simpa [q] using prefix_multiples M q hq
  rw [eq]
  by_cases h : M/Q < q
  · simp [support p hp i hi h]
  have hQ : 0 < Q := by decide
  have lower : q*Q ≤ M := (Nat.le_div_iff_mul_le hQ).mp (le_of_not_gt h)
  have rem := Nat.mod_lt M hq
  have split := Nat.mod_add_div M q
  have h₁ : (q : ℝ)*Q ≤ M := by exact_mod_cast lower
  have h₂ : ((M%q : ℕ) : ℝ) < q := by exact_mod_cast rem
  have h₃ : ((M%q : ℕ) : ℝ) + q*((M/q : ℕ) : ℝ) = M := by exact_mod_cast split
  have basic : (M : ℝ)*(1-1/(Q : ℝ)) / q ≤ ((M/q : ℕ) : ℝ) := by
    apply (div_le_iff₀ (by exact_mod_cast hq : 0 < (q : ℝ))).mpr
    norm_num [Q] at h₁ ⊢
    linarith
  have := mul_le_mul_of_nonneg_right basic (P.nonneg p i)
  simpa [q, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this

theorem normalized_truncation (P : Profile) (M : ℕ)
    (mass : P.reciprocalMass = (H : ℝ))
    (support : ∀ p ∈ P.primes, ∀ i ∈ range (P.depth p),
      M/Q < p^(i+1) → P.weight p i = 0) :
    (M : ℝ) ≤ ∑ x ∈ interval 0 M, min (P.score x) (coefficient : ℝ) := by
  let ps := P.primes.toList
  have hs (x : ℤ) : (ps.map (component P x)).sum = P.score x := by
    simp [ps, Profile.score, component_eq, Finset.sum_toList]
  have hm : (ps.map (baseMass P)).sum = (H : ℝ) := by
    rw [← mass]
    simp [ps, Profile.reciprocalMass, baseMass, Finset.sum_toList]
  have bn : ∀ u ∈ ps.map (baseMass P), 0 ≤ u := by
    intro u hu
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hu
    exact sum_nonneg fun i _ => div_nonneg (P.nonneg p i) (by positivity)
  let E := fun k x => elementary (ps.map (component P x)) k
  have moment (k : ℕ) : (∑ x ∈ interval 0 M, E k x) ≤ (M : ℝ)*(H : ℝ)^k/k.factorial := by
    have h := prefix_moment P M ps P.primes.nodup_toList
      (fun p hp => P.prime p (by simpa [ps] using hp)) k 1 (by decide) (by simp)
    simp [multiples] at h
    have hh := elementary_moment _ bn k
    rw [hm] at hh
    apply h.trans
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) M)]
  have cell (x : ℤ) := bernoulli_hinge (ps.map (component P x)) (by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
    rw [component_eq]
    constructor
    · apply sum_nonneg
      intro i _
      split_ifs <;> simp [P.nonneg]
    · apply le_trans _ (P.capped p (by simpa [ps] using hp))
      apply sum_le_sum
      intro i _
      split_ifs <;> simp [P.nonneg])
  have total := sum_le_sum (s := interval 0 M) fun x _ => cell x
  simp_rw [hs] at total
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at total
  have h6 := moment 5
  have h7 := moment 6
  have low := prefix_score_lower P M support
  rw [mass] at low
  have id : (∑ x ∈ interval 0 M, P.score x) =
      (∑ x ∈ interval 0 M, min (P.score x) (coefficient : ℝ)) +
        ∑ x ∈ interval 0 M, max (P.score x - (coefficient : ℝ)) 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rcases le_total (P.score x) (coefficient : ℝ) with hh | hh
    · simp [min_eq_left hh, max_eq_right (sub_nonpos.mpr hh)]
    · simp [min_eq_right hh, max_eq_left (sub_nonneg.mpr hh)]
  change (∑ x ∈ interval 0 M, max (P.score x - (coefficient : ℝ)) 0) ≤
    (5-coefficient : ℝ)*(∑ x ∈ interval 0 M, E 5 x) +
    (coefficient-4 : ℝ)*(∑ x ∈ interval 0 M, E 6 x) at total
  norm_num [coefficient, H, Q, Nat.factorial] at low h6 h7 total id ⊢
  linarith [Nat.cast_nonneg (α := ℝ) M]

noncomputable def scale (P : Profile) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : Profile where
  primes := P.primes
  prime := P.prime
  depth := P.depth
  weight := fun p i => t*P.weight p i
  nonneg := fun p i => mul_nonneg ht (P.nonneg p i)
  capped := by
    intro p hp
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (P.capped p hp) ht).trans (by simpa)

theorem high_mass_hinge (P : Profile) (M : ℕ) (a : ℤ)
    (high : (H : ℝ) ≤ (cut P M).reciprocalMass) : ProfileHinge P a M := by
  let R := cut P M
  let t := (H : ℝ)/R.reciprocalMass
  have hH : (0 : ℝ) < H := by norm_num [H]
  have hr : 0 < R.reciprocalMass := lt_of_lt_of_le hH high
  have ht : 0 ≤ t := div_nonneg hH.le hr.le
  have ht' : t ≤ 1 := (div_le_one hr).mpr high
  let V := scale R t ht ht'
  have hm : V.reciprocalMass = (H : ℝ) := by
    change (∑ p ∈ R.primes, ∑ i ∈ range (R.depth p), t*R.weight p i / (p : ℝ)^(i+1)) = _
    simp_rw [mul_div_assoc, ← mul_sum]
    exact div_mul_cancel₀ _ hr.ne'
  have support : ∀ p ∈ V.primes, ∀ i ∈ range (V.depth p), M/Q < p^(i+1) → V.weight p i = 0 := by
    intro p _ i _ h
    simp [V,scale,R,cut,not_le.mpr h]
  have sc (x : ℤ) : V.score x ≤ R.score x := by
    unfold Profile.score
    apply sum_le_sum
    intro p _
    apply sum_le_sum
    intro i _
    split_ifs
    · exact mul_le_of_le_one_left (R.nonneg p i) ht'
    · rfl
  have trunc := normalized_truncation V M hm support
  have card : (interval a M).card = M := by simp [interval, Int.card_Ioc]
  have reduced := hinge_of_truncated_total (interval 0 M) (interval a M) R.score (coefficient : ℝ)
    (profile_supply R a M) (by rw [card]; exact trunc.trans (sum_le_sum fun x _ => min_le_min_right _ (sc x)))
  unfold ProfileHinge
  apply le_trans _ (reduced.trans (sum_le_sum fun x _ =>
    max_le_max_right _ (sub_le_sub_right (cut_score_le P M x) 1)))
  apply sum_le_sum
  intro x hx
  have hx' := mem_Ioc.mp hx
  have hn : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
  have he := cut_prefix_hinge P M x.toNat (by omega) (by omega)
  rw [hn] at he
  exact he.ge

/-- Interface for the carrier, tail and finite-certificate proof. -/
def LowMassHinge : Prop :=
  ∀ (P : Profile) (a : ℤ) (M : ℕ), P.reciprocalMass < (H : ℝ) → ProfileHinge P a M

theorem profile_hinge_of_low_mass (low : LowMassHinge) (P : Profile) (a : ℤ) (M : ℕ) :
    ProfileHinge P a M := by
  rcases lt_or_ge (cut P M).reciprocalMass (H : ℝ) with h | h
  · have red := low (cut P M) a M h
    unfold ProfileHinge at red ⊢
    apply le_trans _ (red.trans (sum_le_sum fun x _ =>
      max_le_max_right _ (sub_le_sub_right (cut_score_le P M x) 1)))
    apply sum_le_sum
    intro x hx
    have hx' := mem_Ioc.mp hx
    have hn : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
    have he := cut_prefix_hinge P M x.toNat (by omega) (by omega)
    rw [hn] at he
    exact he.ge
  · exact high_mass_hinge P M a h

#print axioms power_tangent
#print axioms multiples_card
#print axioms intersect_multiples
#print axioms elementary_zero
#print axioms component_eq

end Erdos708W1
