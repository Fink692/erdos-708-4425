import Erdos708W1.AnchorEligibility

namespace Erdos708W1.LowMass
open Finset Carrier

theorem anchor_matching_modulus (P : Profile) {M k p : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor p ps) A) {x : ℤ}
    (hit : exactClass A.members A.exponent x = 1) :
    A.modulus = fullPower x.natAbs p * ps.toFinset.prod (fullPower x.natAbs) := by
  classical
  obtain ⟨_,_,_,_,r,bases,order,_,labels⟩ := assigned_anchor_row P src
  have perm : (powerOrder k.primeFactors k).reverse.Perm k.primeFactors.toList :=
    (List.reverse_perm _).trans (List.mergeSort_perm _ _)
  rw [order] at perm
  have nd := List.nodup_cons.mp (perm.nodup_iff.mpr k.primeFactors.nodup_toList)
  have ex : p ∉ ps.toFinset := by
    intro h
    exact nd.1 (List.mem_cons_of_mem _ (weightOrder_subset P k bases
      (firstCross_subset _ _ _ (labels ▸ List.mem_toFinset.mp h))))
  obtain ⟨_,_,assn,lab⟩ := mem_filter.mp src
  have memEq := congrArg CarrierLabel.members lab
  change A.members = insert p ps.toFinset at memEq
  rw [← prod_insert ex,← memEq]
  apply prod_congr rfl
  intro i hi
  have pr := Nat.prime_of_mem_primeFactors (assigned_members P k _ assn (memEq ▸ hi))
  rw [fullPower,(matching_valuation _ _ hit hi pr).2]

theorem fixed_anchor_actual_capacity (P : Profile) (M : ℕ) (x : ℤ) {p : ℕ} (hp : p ≠ 0)
    (F : Finset (Choice × CarrierLabel)) (keys : F ⊆ matchingFamily P M x p (some p))
    (R count : ℕ) (hr : 0 < R) (l : Finset ℕ → ℝ)
    (hl : ∀ K ∈ F, 0 < l (companions K)) (card : ∀ K ∈ F, (companions K).card = count)
    (source : ∀ K ∈ F, ∃ k ps m, K.1 = .anchor p ps ∧ k ∈ assignedSources P M K.1 K.2 ∧
      m+1 ≤ ((k/K.2.modulus).primeFactors \ K.2.members).card ∧
      R ≤ outsideProduct K.2.members m ∧ l (companions K) ≤ sourceWeight P k (ps.getLastD 0)) :
    let W := fun K : Choice × CarrierLabel => M/(K.2.modulus*R)
    ∑ K ∈ F, race (range (companions K).card) (keyRaceRate (l (companions K)))
      (raceExterior P K (W K) x) ≤ 1 := by
  classical
  intro W
  let label := fullPower x.natAbs
  let w := component P x
  let S := (earlier P x p).toFinset.filter fun i => 0 < w i
  let reserve := label p * R
  let cutoff := fun C : Finset ℕ => M/(reserve*C.prod label)
  let Y := fun C : Finset ℕ => ∑ i ∈ (S.filter fun i => label i ≤ cutoff C) \ C, w i
  have positive (i : ℕ) : 0 < label i := by
    by_cases z : i = 0
    · simp [label,fullPower,z]
    · exact pow_pos (Nat.pos_of_ne_zero z) _
  have facts {K} (h : K ∈ F) :
      cutoff (companions K) = W K ∧
      ∀ i ∈ companions K, i ∈ S ∧ label i ≤ W K ∧ l (companions K) ≤ w i := by
    obtain ⟨k,ps,m,branch,src,many,rle,lle⟩ := source K h
    have hit := (mem_filter.mp (keys h)).2.1
    rw [branch] at src
    have modulus := anchor_matching_modulus P src hit
    refine ⟨?_,?_⟩
    · dsimp [cutoff,reserve,W]
      rw [modulus]
      simp only [companions,branch,label]
      ac_rfl
    · intro i hi
      have sel : i ∈ ps := List.mem_toFinset.mp (by simpa only [companions,branch] using hi)
      obtain ⟨prior,eligible,weight⟩ := anchor_companion_eligible P src hit many sel
      refine ⟨mem_filter.mpr ⟨prior,(hl K h).trans_le (lle.trans weight)⟩,eligible.trans ?_,lle.trans weight⟩
      apply Nat.div_le_div_left (Nat.mul_le_mul_left _ rle)
      rw [modulus]
      exact Nat.mul_pos (Nat.mul_pos (positive p) (prod_pos fun i _ => positive i)) hr
  have cap := matching_fixed_anchor_capacity P M x hp F keys S w (fun _ h => (mem_filter.mp h).2)
    label positive reserve count (Nat.mul_pos (positive p) hr) l Y (by
      rintro _ h; obtain ⟨K,hK,rfl⟩ := mem_image.mp h
      exact fun i hi => ((facts hK).2 i hi).1) (by
      rintro _ h; obtain ⟨K,hK,rfl⟩ := mem_image.mp h; exact card K hK) (by
      rintro _ h; obtain ⟨K,hK,rfl⟩ := mem_image.mp h
      intro i hi; change label i ≤ cutoff _
      rw [(facts hK).1]; exact ((facts hK).2 i hi).2.1) (by
      rintro _ h; obtain ⟨K,hK,rfl⟩ := mem_image.mp h; exact hl K hK) (by
      rintro _ h; obtain ⟨K,hK,rfl⟩ := mem_image.mp h
      exact fun i hi => ((facts hK).2 i hi).2.2) (fun _ _ => le_rfl)
  apply le_trans _ cap
  apply sum_le_sum
  intro K h
  have term := (mem_filter.mp (keys h)).2.2.1
  have eqY : Y (companions K) = raceExterior P K (W K) x := by
    dsimp only [Y]
    rw [(facts h).1]
    simp only [raceExterior,targetExterior,term,S,label,w]
    apply sum_subset
    · intro i hi
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp a).1).1,(mem_filter.mp a).2⟩,b⟩
    · intro i hi notin
      have nn : 0 ≤ component P x i := sum_nonneg fun t _ => by split <;> first | exact P.nonneg _ _ | rfl
      by_contra ne
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      exact notin (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨(mem_filter.mp a).1,lt_of_le_of_ne nn (Ne.symm ne)⟩,(mem_filter.mp a).2⟩,b⟩)
  rw [eqY]

/-- The normalized linear factor times the j-th monomial has its peak at
`j/(j+1)`. Bernoulli's inequality gives the global tangent estimate. -/
theorem fixed_race_monomial_peak (j : ℕ) {T y : ℝ} (ht : 0 < T) (hy : 0 ≤ y) :
    (1-y/T)*y^j ≤ T^j*(j:ℝ)^j/((j:ℝ)+1)^(j+1) := by
  rcases j.eq_zero_or_pos with rfl | jpos
  · simp only [pow_zero,Nat.cast_zero,zero_add,zero_pow,one_pow,mul_one,div_one]
    linarith [div_nonneg hy ht.le]
  have jp : 0 < (j:ℝ) := by exact_mod_cast jpos
  rcases hy.eq_or_lt with rfl | yp
  · simp [zero_pow jpos.ne',jp.le,ht.le]
    positivity
  let c := T*j/((j:ℝ)+1)
  have cp : 0 < c := by dsimp [c]; positivity
  let t := y/c
  have tp : 0 < t := div_pos yp cp
  have inv : 1-t ≤ t⁻¹-1 := by
    have h := sq_nonneg (t-1)
    have a : t*(2-t) ≤ 1 := by nlinarith
    have b : 2-t ≤ 1/t := (le_div_iff₀ tp).mpr (by linarith only [a,mul_comm t (2-t)])
    linarith only [b,one_div t]
  have bern := one_add_mul_le_pow (by linarith [inv_pos.mpr tp] : -2 ≤ t⁻¹-1) j
  rw [show 1+(t⁻¹-1) = t⁻¹ by ring, inv_pow] at bern
  have tang : 1+j*(1-t) ≤ (t^j)⁻¹ := (add_le_add_left (mul_le_mul_of_nonneg_left inv jp.le) 1).trans bern
  have peak := mul_le_mul_of_nonneg_left tang (pow_nonneg tp.le j)
  rw [mul_inv_cancel₀ (pow_ne_zero _ tp.ne')] at peak
  have shift : 1+(j:ℝ)*(1-t) = ((j:ℝ)+1)*(1-y/T) := by
    dsimp [t,c]; field_simp; ring
  rw [shift] at peak
  change (y/c)^j * _ ≤ _ at peak
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos cp j)] at peak
  rw [one_mul] at peak
  have den : 0 < (j:ℝ)+1 := by positivity
  rw [pow_succ,← div_div,le_div_iff₀ den]
  dsimp [c] at peak
  rw [div_pow,mul_pow] at peak
  linarith only [peak]

/-- Sum the monomial bounds with the nonnegative inverse-race coefficients. -/
theorem fixed_race_polynomial_peak (n : ℕ) (coeff : ℕ → ℝ)
    (hc : ∀ j < n+1, 0 ≤ coeff j) {T y : ℝ} (ht : 0 < T) (hy : 0 ≤ y) :
    (1-y/T)*(∑ j ∈ range (n+1), coeff j*y^j) ≤
      ∑ j ∈ range (n+1), coeff j*(T^j*(j:ℝ)^j/((j:ℝ)+1)^(j+1)) := by
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  calc
    _ = coeff j*((1-y/T)*y^j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (fixed_race_monomial_peak j ht hy) (hc j (mem_range.mp hj))

end Erdos708W1.LowMass