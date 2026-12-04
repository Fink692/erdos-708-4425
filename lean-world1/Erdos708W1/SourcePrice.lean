import Erdos708W1.KeyPayment
import Erdos708W1.BinomialTail

namespace Erdos708W1.LowMass
open Finset Carrier

/-- Normalize the exterior increments so the cofactor Chernoff estimate
applies with a unit cap on each base. -/
noncomputable def normalizedExterior (P : Profile) {d : ℝ} (hd : 0 < d) (W : ℕ) : Profile where
  primes := P.primes
  prime := P.prime
  depth := P.depth
  weight p i := exteriorIncrement P d W p i / d
  nonneg p i := div_nonneg (exteriorIncrement_bounds ..).1 hd.le
  capped p _ := by
    rw [← sum_div, div_le_one hd]
    calc
      _ ≤ ∑ i ∈ range (P.depth p), cappedIncrement P d p i := by
        apply sum_le_sum
        intro i _
        unfold exteriorIncrement
        split
        · rfl
        · exact (cappedIncrement_bounds ..).1
      _ ≤ d := (sum_cappedIncrement P hd.le p _).le.trans (min_le_left ..)

theorem assigned_exponential_charge (P : Profile) (M : ℕ) (c : Choice) (A : CarrierLabel)
    {d z D : ℝ} (hd : 0 < d) (hz : 2 ≤ z) (W : ℕ)
    (hn : 0 < M/A.modulus)
    (fee : ∀ k ∈ assignedSources P M c A, P.score k - coefficient ≤
      (∑ p ∈ P.primes \ A.members, ∑ i ∈ range (P.depth p),
        if p^(i+1) ∣ k/A.modulus then exteriorIncrement P d W p i else 0) - D)
    (ρ : ℝ) (hr : 0 < ρ) :
    (∑ k ∈ assignedSources P M c A, max (P.score k - coefficient) 0) /
      (((M/A.modulus : ℕ) : ℝ)*ρ) ≤
      d/ρ * (if 31/10 ≤ z then 1/3 else 1) * z^(-(D/d)) *
        Real.exp ((z-1)*(∑ p ∈ P.primes \ A.members, baseMass (normalizedExterior P hd W) p)) := by
  classical
  let Q := normalizedExterior P hd W
  rw [← assignedCofactors_sum P M c A (fun x => max (P.score x - coefficient) 0)]
  refine exterior_charge Q _ _ (fun p hp => P.prime p (mem_sdiff.mp hp).1) hz hd hr hn _
    (fun _ hx => (assignedCofactors_properties _ _ _ _ hx).1) ?_ _ ?_
  · intro x _ p hp
    apply le_trans _ (Q.capped p (mem_sdiff.mp hp).1)
    unfold component
    apply sum_le_sum
    intro i _
    split <;> first | rfl | exact Q.nonneg p i
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    have recover : ((k/A.modulus : ℕ) : ℤ)*A.modulus = k := by
      exact_mod_cast assignedSources_recover P M c A hk
    rw [recover, max_eq_left (sub_nonneg.mpr (mem_filter.mp hk).2.1.le)]
    apply (fee k hk).trans_eq
    simp only [Q, component, normalizedExterior, Int.natAbs_natCast, mul_sub,
      mul_div_cancel₀ _ hd.ne', mul_sum]

    congr 1
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro i _
    split <;> field_simp

/-- Count the signed targets of the actual label, on any translated interval. -/
theorem matchingTargets_density (K : Choice × CarrierLabel) (a : ℤ) (M : ℕ)
    (pr : ∀ p ∈ K.2.members, p.Prime) :
    (M:ℝ)/K.2.modulus * (∏ p ∈ K.2.members, (1-1/(p:ℝ))) - 2^K.2.members.card ≤
      (matchingTargets K a M).card := by
  classical
  have h := (signed_carrier_coverage (ι := ℕ) a M _ K.2.exponent pr ∅
    (fun _ => 1) (fun _ => 0) 1 (by decide) (by simp) (by simp) (by simp) (by simp)
    0 (by simp)).1
  apply h.trans_eq
  simp only [matchingTargets, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  rw [exactClass_indicator]
  split <;> simp

/-- A matching target average can be estimated before division by its
cardinality. Only uncapped increments below the actual cutoff enter. -/
theorem matchingTargets_exterior_sum (P : Profile) (K : Choice × CarrierLabel) (a : ℤ)
    (M W R : ℕ) (hr : 0 < R) (cut : W ≤ M/(K.2.modulus*R))
    (pr : ∀ p ∈ K.2.members, p.Prime)
    (outside : ∀ x ∈ matchingTargets K a M,
      targetExterior P K W x ⊆ P.primes \ K.2.members)
    (nz : ∀ x ∈ matchingTargets K a M, x.natAbs ≠ 0) :
    ∑ x ∈ matchingTargets K a M, ∑ p ∈ targetExterior P K W x, component P x p ≤
      (M:ℝ)/K.2.modulus * (∑ p ∈ P.primes \ K.2.members, baseMass P p) *
        ((∏ p ∈ K.2.members, (1-1/(p:ℝ))) + 2^K.2.members.card/R) := by
  classical
  let T := matchingTargets K a M
  let S := P.primes \ K.2.members
  let u (p i : ℕ) := if p^(i+1) ≤ W then P.weight p i else 0
  let F (p : ℕ) (x : ℤ) := ∑ i ∈ range (P.depth p), u p i * multipleIndicator (p^(i+1)) x
  have nn p i : 0 ≤ u p i := by dsimp [u]; split <;> first | exact P.nonneg .. | rfl
  have per (p : ℕ) (hp : p ∈ S) := by
    let q (i : ℕ) := p^(i+1)
    have pp := P.prime p (mem_sdiff.mp hp).1
    have mass : ∑ i ∈ range (P.depth p), u p i/(q i : ℝ) ≤ baseMass P p := by
      unfold baseMass
      apply sum_le_sum
      intro i _
      dsimp [q,u]
      push_cast
      split <;> first | rfl | simpa only [zero_div] using div_nonneg (P.nonneg p i) (pow_nonneg (Nat.cast_nonneg p) (i+1))
    exact (signed_carrier_coverage a M _ K.2.exponent pr (range (P.depth p)) q (u p) R hr
      (fun i _ => nn p i) (fun _ _ => pow_pos pp.pos _) (fun i _ j hj =>
        ((Nat.coprime_primes (pr j hj) pp).mpr (fun h => (mem_sdiff.mp hp).2 (h ▸ hj))).pow_right _)
      (fun i _ h => (show q i ≤ W from by by_cases ok : p^(i+1) ≤ W; exact ok; simp [u,ok] at h).trans cut)
      _ mass).2
  calc
    _ ≤ ∑ x ∈ T, ∑ p ∈ S, F p x := by
      apply sum_le_sum
      intro x hx
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (outside x hx) (fun p _ _ =>
        sum_nonneg fun i _ => mul_nonneg (nn ..) (by unfold multipleIndicator; split <;> norm_num)))
      apply sum_le_sum
      intro p hp
      have pp := P.prime p (mem_sdiff.mp (outside x hx hp)).1
      have elig := (mem_filter.mp (mem_sdiff.mp hp).1).2
      unfold component
      apply sum_le_sum
      intro i _
      by_cases dv : p^(i+1) ∣ x.natAbs
      · have ok := (Nat.pow_le_pow_right pp.pos ((pp.pow_dvd_iff_le_factorization (nz x hx)).mp dv)).trans elig
        simpa [u, multipleIndicator, dv, ok, Int.natCast_dvd_natCast] using
          (show P.weight p i ≤ P.weight p i * (if ((p^(i+1):ℕ):ℤ) ∣ x then 1 else 0) by
            rw [if_pos (Int.natCast_dvd.mpr dv),mul_one])
      · simp only [if_neg dv]; exact mul_nonneg (nn ..) (by unfold multipleIndicator; split <;> norm_num)
    _ = ∑ p ∈ S, ∑ x ∈ interval a M, (exactClass K.2.members K.2.exponent x : ℝ) * F p x := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [show T = (interval a M).filter _ from rfl,sum_filter]
      apply sum_congr rfl
      intro x _
      rw [exactClass_indicator]
      split <;> simp
    _ ≤ _ := by
      rw [mul_sum,sum_mul]
      exact sum_le_sum per

/-- Specialize the signed count and mean to an assigned key. The two relative
discrepancy estimates use the same reserve product and Euler density. -/
theorem assigned_target_mean_errors (P : Profile) {K : Choice × CarrierLabel} {k M : ℕ}
    (src : k ∈ assignedSources P M K.1 K.2) (non : K.2.members.Nonempty)
    (a : ℤ) (W R : ℕ) (hr : 0 < R) (cut : W ≤ M/(K.2.modulus*R))
    (εcount εmean B : ℝ) (hε : 0 ≤ εmean) (h1 : εcount < 1) (hB : 0 ≤ B)
    (mass : ∑ p ∈ P.primes \ K.2.members, baseMass P p ≤ B)
    (countErr : (2:ℝ)^K.2.members.card ≤ εcount * ((M:ℝ)/K.2.modulus *
      ∏ p ∈ K.2.members, (1-1/(p:ℝ))))
    (meanErr : (2:ℝ)^K.2.members.card/R ≤ εmean * ∏ p ∈ K.2.members, (1-1/(p:ℝ))) :
    ∑ x ∈ matchingTargets K a M, ∑ p ∈ targetExterior P K W x, component P x p ≤
      (matchingTargets K a M).card * (B*(1+εmean)/(1-εcount)) := by
  classical
  have dataK := mem_filter.mp src
  have hm := congrArg CarrierLabel.members dataK.2.2.2
  change K.2.members = members K.1 at hm
  have ht := congrArg CarrierLabel.terminal dataK.2.2.2
  change K.2.terminal = paymentPrime k K.1 at ht
  have pr (p : ℕ) (hp : p ∈ K.2.members) := Nat.prime_of_mem_primeFactors
    (assigned_members P k K.1 dataK.2.2.1 (hm ▸ hp))
  obtain ⟨q,hq⟩ := non
  have bound := matchingTargets_exterior_sum P K a M W R hr cut pr (by
    intro x _ p hp
    obtain ⟨helig,excluded⟩ := mem_sdiff.mp hp
    have late := List.mem_toFinset.mp (mem_filter.mp helig).1
    have ne : p ≠ K.2.terminal := by simpa using List.mem_takeWhile_imp late
    have inOrder := (List.takeWhile_sublist _).subset late
    refine mem_sdiff.mpr ⟨mem_toList.mp ((List.mergeSort_perm _ _).mem_iff.mp inOrder),?_⟩
    intro hi
    apply excluded
    rw [hm] at hi
    cases e : K.1 with
    | ordinary ps => simpa [companions,e] using (mem_erase.mpr ⟨ne,by simpa [e,members] using hi⟩ : p ∈ ps.toFinset.erase K.2.terminal)
    | anchor pivot ps =>
      rw [e] at ht hi
      simp only [companions,e]; exact (mem_insert.mp hi).resolve_left (by simpa [ht,paymentPrime] using ne)) (by
    intro x hx
    exact (matching_valuation _ _ (mem_filter.mp hx).2 hq (pr q hq)).1)
  let ρ := ∏ p ∈ K.2.members, (1-1/(p:ℝ))
  let T := (M:ℝ)/K.2.modulus
  have hn : 0 ≤ T := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hρ : 0 ≤ ρ := prod_nonneg fun p hp => sub_nonneg.mpr
    ((div_le_one (by exact_mod_cast (pr p hp).pos)).mpr (by exact_mod_cast (pr p hp).one_le))
  have count := matchingTargets_density K a M pr
  change T*ρ-_ ≤ _ at count
  change _ ≤ εcount*(T*ρ) at countErr
  have low : T*ρ*(1-εcount) ≤ (matchingTargets K a M).card := by linarith
  have up : ρ+2^K.2.members.card/(R:ℝ) ≤ ρ*(1+εmean) := by
    change _ ≤ εmean*ρ at meanErr
    linarith
  apply bound.trans
  calc
    _ ≤ T*B*(ρ*(1+εmean)) := mul_le_mul (mul_le_mul_of_nonneg_left mass hn) up
      (add_nonneg hρ (by positivity)) (mul_nonneg hn hB)
    _ ≤ _ := by
      rw [← mul_div_assoc,le_div_iff₀ (sub_pos.mpr h1)]
      nlinarith only [mul_le_mul_of_nonneg_right low (mul_nonneg hB (by linarith : 0 ≤ 1+εmean))]

theorem assigned_target_mean (P : Profile) {K : Choice × CarrierLabel} {k M : ℕ}
    (src : k ∈ assignedSources P M K.1 K.2) (non : K.2.members.Nonempty)
    (a : ℤ) (W R : ℕ) (hr : 0 < R) (cut : W ≤ M/(K.2.modulus*R))
    (ε B : ℝ) (hε : 0 ≤ ε) (h1 : ε < 1) (hB : 0 ≤ B)
    (mass : ∑ p ∈ P.primes \ K.2.members, baseMass P p ≤ B)
    (countErr : (2:ℝ)^K.2.members.card ≤ ε * ((M:ℝ)/K.2.modulus *
      ∏ p ∈ K.2.members, (1-1/(p:ℝ))))
    (meanErr : (2:ℝ)^K.2.members.card/R ≤ ε * ∏ p ∈ K.2.members, (1-1/(p:ℝ))) :
    ∑ x ∈ matchingTargets K a M, ∑ p ∈ targetExterior P K W x, component P x p ≤
      (matchingTargets K a M).card * (B*(1+ε)/(1-ε)) :=
  assigned_target_mean_errors P src non a W R hr cut ε ε B hε h1 hB mass countErr meanErr

open TailArithmetic

/-- Contract the unrounded Chernoff base at the actual ordinary scale.
The ceiling used for the inverse race costs one factor of 1-alpha. -/
theorem ordinary_chernoff_contraction (s : Slab) (hs : s ∈ ordinary) {θ : ℝ}
    (hθ : 0 < θ) (j v : ℕ) (budget : j*θ ≤ (Tail.slabK s : ℝ))
    (ceilBound : (v:ℝ) ≤ (conditional err : ℝ)/θ + 1) :
    (Real.exp (((s.z-1)*mass : ℚ) : ℝ) / (s.z:ℝ)^(Tail.slabD s:ℝ))^(1/θ) ≤
      (s.radius:ℝ)^(1/θ) * (s.alpha:ℝ)^j * (1-(s.alpha:ℝ))^v / (1-(s.alpha:ℝ)) := by
  obtain ⟨hz,_,ha,ha1,hR,_⟩ := of_decide_eq_true (List.all_eq_true.mp ordinary_checked s hs)
  have a : 0 < (s.alpha:ℝ) := by exact_mod_cast ha
  have a1 : (s.alpha:ℝ) < 1 := by exact_mod_cast ha1
  have b := sub_pos.mpr a1
  have z : 0 < (s.z:ℝ) := by exact_mod_cast (show 0 < s.z by linarith)
  have r : 0 ≤ (s.radius:ℝ) := by exact_mod_cast hR.le
  have rad := Tail.ordinary_radius s hs
  have base := (div_le_iff₀ (Real.rpow_pos_of_pos z (Tail.slabD s:ℝ))).mpr
    (rad.trans_eq (show _ = (s.radius*(s.alpha:ℝ)^(Tail.slabK s:ℝ)*
      (1-(s.alpha:ℝ))^(conditional err:ℝ))*(s.z:ℝ)^(Tail.slabD s:ℝ) by ring))
  have scaled := Real.rpow_le_rpow (div_nonneg (Real.exp_pos _).le
    (Real.rpow_pos_of_pos z _).le) base (one_div_nonneg.mpr hθ.le)
  rw [Real.mul_rpow (mul_nonneg r (Real.rpow_nonneg a.le _)) (Real.rpow_nonneg b.le _),
    Real.mul_rpow r (Real.rpow_nonneg a.le _), ← Real.rpow_mul a.le, ← Real.rpow_mul b.le] at scaled
  have aj := Real.rpow_le_rpow_of_exponent_ge a a1.le (by
    rwa [← div_eq_mul_one_div, le_div_iff₀ hθ] : (j:ℝ) ≤ (Tail.slabK s:ℝ)*(1/θ))
  have bv := Real.rpow_le_rpow_of_exponent_ge b (by linarith : 1-(s.alpha:ℝ) ≤ 1)
    (by linarith [show (conditional err:ℝ)/θ = (conditional err:ℝ)*(1/θ) by ring] :
      (v:ℝ)-1 ≤ (conditional err:ℝ)*(1/θ))
  rw [Real.rpow_natCast] at aj
  rw [Real.rpow_sub b,Real.rpow_one,Real.rpow_natCast] at bv
  apply scaled.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left aj (Real.rpow_nonneg r _)) bv
    (Real.rpow_nonneg b.le _) (mul_nonneg (Real.rpow_nonneg r _) (pow_nonneg a.le _))

/-- Compare the uncontracted fine-scale price directly with the stored bill. -/
theorem ordinary_exponential_price_bill (s : Slab) (hs : s ∈ ordinary)
    (C : Finset ℕ) (ne : C.Nonempty) (pr : ∀ p ∈ C, p.Prime)
    (j v : ℕ) (size : C.card = j+1) (balance : j ≤ 2*v) {θ Y : ℝ}
    (hθ : 0 < θ) (hsml : θ ≤ 1/64) (hY : 0 ≤ Y) (rounded : Y ≤ v*θ)
    (budget : j*θ ≤ (Tail.slabK s:ℝ)) (ceilBound : (v:ℝ) ≤ (conditional err:ℝ)/θ+1) :
    let ρ := ∏ p ∈ C, (1-1/(p:ℝ))
    let L : ℝ := ((if 31/10 ≤ s.z then 3 else 1 : ℚ):ℝ)
    1/ρ * invRace (range j) (fun i => ((i+1:ℕ):ℝ)*θ) Y *
      (Real.exp (((s.z-1)*mass : ℚ):ℝ)/(s.z:ℝ)^(Tail.slabD s:ℝ))^(1/θ) /
      (L*(1-(err:ℝ))) ≤ s.bill/10^9 := by
  dsimp only
  have contraction := ordinary_chernoff_contraction s hs hθ j v budget ceilBound
  have bill := ordinary_tail_weighted_bill s hs C ne pr j v size balance hθ hsml hY rounded
  apply le_trans _ bill
  let L : ℝ := ((if 31/10 ≤ s.z then 3 else 1 : ℚ):ℝ)
  have hL : 0 ≤ L := by dsimp [L]; split <;> norm_num
  have denom : 0 ≤ L*(1-(err:ℝ)) := mul_nonneg hL (by norm_num [err])
  have hρ := prod_nonneg (s := C) (f := fun (p : ℕ) => 1-1/(p:ℝ)) fun p hp => sub_nonneg.mpr
    ((div_le_one (by exact_mod_cast (pr p hp).pos)).mpr (by exact_mod_cast (pr p hp).one_le))
  have ir : 0 ≤ invRace (range j) (fun i => ((i+1:ℕ):ℝ)*θ) Y := by
    unfold invRace
    exact prod_nonneg fun i _ => add_nonneg zero_le_one (div_nonneg hY (by positivity))
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left contraction (mul_nonneg (one_div_nonneg.mpr hρ) ir)) denom).trans_eq
    (by dsimp only [L]; simp only [div_eq_mul_inv,mul_inv_rev]; ring)

/-- Divide the geometric-tail Chernoff base by the sampling probability
at the conditional mean. The count allowance costs one factor of alpha. -/
theorem anchor_exponential_price (s : AnchorRow) (hs : s ∈ anchor)
    {d b μ : ℝ} (hd : 0 < d) (k : ℕ)
    (count : (k:ℝ) ≤ 1+(Tail.anchorE s:ℝ)/d)
    (sampling : μ/b ≤ ((conditional (Tail.anchorErr s)/(9/10):ℚ):ℝ)/d) :
    (Real.exp ((2*mass:ℚ):ℝ)/(3:ℝ)^(Tail.anchorD s:ℝ))^(1/d) /
      ((s.alpha:ℝ)^k * (1-(s.alpha:ℝ))^(μ/b)) ≤ (s.radius:ℝ)^(1/d)/(s.alpha:ℝ) := by
  obtain ⟨_,_,_,_,ha,ha1,hR,_⟩ := of_decide_eq_true (List.all_eq_true.mp anchor_checked s hs)
  have a : 0 < (s.alpha:ℝ) := by exact_mod_cast ha
  have a1 : (s.alpha:ℝ) < 1 := by exact_mod_cast ha1
  have pos := sub_pos.mpr a1
  have r : 0 ≤ (s.radius:ℝ) := by exact_mod_cast hR.le
  let V : ℝ := ((conditional (Tail.anchorErr s)/(9/10):ℚ):ℝ)
  have rad := Tail.anchor_radius s hs
  have base := (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<3) (Tail.anchorD s:ℝ))).mpr
    (rad.trans_eq (show _ = (s.radius*(s.alpha:ℝ)^(Tail.anchorE s:ℝ)*
      (1-(s.alpha:ℝ))^V)*(3:ℝ)^(Tail.anchorD s:ℝ) by dsimp [V]; ring))
  have scaled := Real.rpow_le_rpow (div_nonneg (Real.exp_pos _).le (by positivity))
    base (one_div_nonneg.mpr hd.le)
  rw [Real.mul_rpow (mul_nonneg r (Real.rpow_nonneg a.le _)) (Real.rpow_nonneg pos.le _),
    Real.mul_rpow r (Real.rpow_nonneg a.le _), ← Real.rpow_mul a.le, ← Real.rpow_mul pos.le] at scaled
  have aj := Real.rpow_le_rpow_of_exponent_ge a a1.le (by
    rw [← div_eq_mul_one_div]; linarith : (k:ℝ)-1 ≤ (Tail.anchorE s:ℝ)*(1/d))
  have bv := Real.rpow_le_rpow_of_exponent_ge pos (by linarith : 1-(s.alpha:ℝ) ≤ 1)
    (by rwa [← div_eq_mul_one_div] : μ/b ≤ V*(1/d))
  rw [Real.rpow_sub a,Real.rpow_one,Real.rpow_natCast] at aj
  apply (div_le_iff₀ (mul_pos (pow_pos a _) (Real.rpow_pos_of_pos pos _))).mpr
  apply scaled.trans
  exact (mul_le_mul (mul_le_mul_of_nonneg_left aj (Real.rpow_nonneg r _)) bv
    (Real.rpow_nonneg pos.le _) (by positivity)).trans_eq (by ring)

/-- The sampling factor is convex and decreasing in the eligible outside
mass. This finite-sum tangent proof also applies to an empty target class. -/
theorem band_sampling_mean {ι : Type*} (T : Finset ι) (Y : ι → ℝ) {a b μ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (mean : ∑ x ∈ T, Y x ≤ T.card*μ) :
    T.card * (1-a)^(μ/b) ≤ ∑ x ∈ T, (1-a)^(Y x/b) := by
  let m := Real.log (1-a)/b
  have hm : m ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (sub_pos.mpr ha1).le (by linarith)) hb.le
  have idpow (y : ℝ) : (1-a)^(y/b) = Real.exp (m*y) := by
    rw [Real.rpow_def_of_pos (sub_pos.mpr ha1)]; congr 1; dsimp [m]; ring
  simp_rw [idpow]
  have h := mul_le_mul_of_nonpos_left mean hm
  have tangent (x : ι) : Real.exp (m*μ) * (1+m*(Y x-μ)) ≤ Real.exp (m*Y x) := by
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (m*(Y x-μ)))
      (Real.exp_pos (m*μ)).le).trans_eq' _ |>.trans_eq _
    · ring
    · rw [← Real.exp_add]; congr 1; ring
  apply le_trans _ (sum_le_sum (fun x (_ : x ∈ T) => tangent x))
  simp only [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  rw [mul_comm (T.card:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  linarith

theorem band_key_transfer (P : Profile) (K : Choice × CarrierLabel) (a : ℤ) (M W : ℕ)
    {b d α μ price δ U : ℝ} (ha : 0 < α) (ha1 : α < 1) (hb : 0 < b)
    (hp : 0 ≤ price) (hδ : 0 ≤ δ)
    (mean : ∑ x ∈ matchingTargets K a M, ∑ p ∈ targetExterior P K W x, component P x p ≤
      (matchingTargets K a M).card * μ)
    (inc : ∀ x ∈ matchingTargets K a M, δ ≤ primeIncrement P x K.2.terminal)
    (source : (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M K.1 K.2 then
      max (P.score x - (coefficient:ℝ)) 0 else 0) ≤ U)
    (priced : U ≤ price * α^(companions K).card * δ *
      ((matchingTargets K a M).card * (1-α)^(μ/b))) :
    (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M K.1 K.2 then
      max (P.score x - (coefficient:ℝ)) 0 else 0) ≤
      ∑ x ∈ interval a M, keyPayment P K ⟨.band b d α,W,price⟩ x := by
  let T := matchingTargets K a M
  let Y (x : ℤ) := ∑ p ∈ targetExterior P K W x, min (component P x p) d
  have cap : ∑ x ∈ T, Y x ≤ T.card*μ :=
    (sum_le_sum fun x _ => sum_le_sum fun p _ => min_le_left (component P x p) d).trans mean
  have jensen := band_sampling_mean T Y ha ha1 hb cap
  have sc : 0 ≤ price*α^(companions K).card := mul_nonneg hp (pow_nonneg ha.le _)
  apply (source.trans priced).trans ((mul_le_mul_of_nonneg_left jensen (mul_nonneg sc hδ)).trans ?_)
  rw [mul_sum]
  calc
    _ ≤ ∑ x ∈ T, price*(α^(companions K).card*(1-α)^(Y x/b))*primeIncrement P x K.2.terminal := by
      apply sum_le_sum
      intro x hx
      have h := mul_le_mul_of_nonneg_left (inc x hx) (mul_nonneg sc
        (Real.rpow_nonneg (sub_pos.mpr ha1).le (Y x/b)))
      linarith only [h,mul_right_comm (price*α^(companions K).card) δ ((1-α)^(Y x/b)),
        mul_assoc price (α^(companions K).card) ((1-α)^(Y x/b)) ▸ h]
    _ = _ := by
      dsimp only [T,matchingTargets]
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases hit : exactClass K.2.members K.2.exponent x = 1 <;> simp [keyPayment,keyShare,Y,hit]

/-- Use the actual reserve bound to truncate every cofactor in a class.
The set of charging exterior primes may depend on the source. -/
theorem assigned_reserved_charge (P : Profile) (M : ℕ) (c : Choice) (A : CarrierLabel)
    {d z D B ρ : ℝ} (hd : 0 < d) (hz : 2 ≤ z) (hr : 0 < ρ)
    (hn : 0 < M/A.modulus) (m : ℕ)
    (many : ∀ k ∈ assignedSources P M c A, m ≤ ((k/A.modulus).primeFactors \ A.members).card)
    (fee : ∀ k ∈ assignedSources P M c A, ∃ S ⊆ P.primes \ A.members,
      max (P.score k - coefficient) 0 ≤ max ((∑ p ∈ S, min d (component P k p)) - D) 0)
    (mass : ∑ p ∈ P.primes \ A.members, baseMass P p ≤ B) :
    (∑ k ∈ assignedSources P M c A, max (P.score k - coefficient) 0) /
      (((M/A.modulus:ℕ):ℝ)*ρ) ≤ d/ρ * (if 31/10 ≤ z then 1/3 else 1) *
        z^(-(D/d)) * Real.exp ((z-1)*(B/d)) := by
  classical
  let W := (M/A.modulus)/outsideProduct A.members (m-1)
  have raw := assigned_exponential_charge P M c A hd hz W hn (by
    intro k hk
    obtain ⟨S,sub,charged⟩ := fee k hk
    have h := assigned_class_exterior_fee P hk (many k hk) S sub hd.le charged
    dsimp only at h
    have pos := sub_pos.mpr (mem_filter.mp hk).2.1
    rw [max_eq_left pos.le, le_max_iff] at h
    apply le_trans (h.resolve_right (not_le.mpr pos))
    apply sub_le_sub_right
    exact sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => sum_nonneg fun i _ =>
      by split <;> first | exact (exteriorIncrement_bounds ..).1 | rfl)) ρ hr
  have ext : ∑ p ∈ P.primes \ A.members, baseMass (normalizedExterior P hd W) p ≤ B/d := by
    apply le_trans _ (div_le_div_of_nonneg_right mass hd.le)
    rw [sum_div]
    apply sum_le_sum
    intro p _
    unfold baseMass
    rw [sum_div]
    apply sum_le_sum
    intro i _
    change exteriorIncrement P d W p i / d / (p:ℝ)^(i+1) ≤ _
    rw [div_right_comm]
    gcongr
    exact (exteriorIncrement_bounds ..).2
  apply raw.trans
  have hL : 0 ≤ (if 31/10 ≤ z then 1/3 else 1 : ℝ) := by split <;> norm_num
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ext (by linarith))) (mul_nonneg (mul_nonneg (div_nonneg hd.le hr.le) hL)
      (Real.rpow_nonneg (by linarith) _))

/-- Uniform factorial comparison for the two tail discrepancies. -/
theorem tail_factorial_error (h o : ℕ) (lo : 2 ≤ h) (shift : 1 ≤ o) :
    (h+1)*2^h*(o+3).factorial ≤ 12*(h+o+1).factorial := by
  induction h, lo using Nat.le_induction with
  | base => simp [show 2+o+1 = o+3 by omega]
  | succ h lo ih =>
    rw [show h+1+o+1 = (h+o+1)+1 by omega, Nat.factorial_succ (h+o+1),pow_succ]
    calc
      _ ≤ ((h+1)*2^h*(o+3).factorial)*(h+o+1+1) := by
        have : (h+1+1)*2 ≤ (h+1)*(h+o+1+1) := by nlinarith
        nlinarith only [Nat.mul_le_mul_right (2^h*(o+3).factorial) this]
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right (h+o+1+1) ih]

/-- Relative error for the actual exterior prime product, uniform in the
size of the label. Both ordinary and anchor tails use this bound. -/
theorem tail_reserve_discrepancy (C : Finset ℕ) (pr : ∀ p ∈ C, p.Prime)
    (j o : ℕ) (lo : 2 ≤ C.card) (shift : 1 ≤ o) (many : C.card+o ≤ j) :
    (2:ℝ)^C.card ≤ (12/((o+3).factorial:ℝ)) *
      ((∏ p ∈ C, (1-1/(p:ℝ)))*(outsideProduct C j:ℝ)) := by

  have e := (exchangeBound_lower C.card j).trans (outsideProduct_exchange C j pr)
  apply le_trans _ (mul_le_mul_of_nonneg_left e (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (C.card:ℝ)+1)]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have bigger := Nat.factorial_le (Nat.succ_le_succ many)
  have est := (tail_factorial_error C.card o lo shift).trans (Nat.mul_le_mul_left 12 bigger)
  exact_mod_cast (by simpa [mul_assoc,mul_comm,mul_left_comm] using est :
    2^C.card*(C.card+1)*(o+3).factorial ≤ 12*(j+1).factorial)

/-- Instantiate both relative discrepancy hypotheses and the exterior mean
at the reserve cutoff of a positive source. -/
theorem assigned_tail_target_mean (P : Profile) {K : Choice × CarrierLabel} {k M : ℕ}
    (src : k ∈ assignedSources P M K.1 K.2) (a : ℤ) (j o : ℕ)
    (lo : 2 ≤ K.2.members.card) (shift : 1 ≤ o) (gap : K.2.members.card+o ≤ j)
    (many : j ≤ ((k/K.2.modulus).primeFactors \ K.2.members).card)
    (W : ℕ) (cut : W ≤ M/(K.2.modulus * outsideProduct K.2.members j))
    (ε B : ℝ) (errBound : 12/((o+3).factorial:ℝ) ≤ ε) (h1 : ε < 1) (hB : 0 ≤ B)
    (mass : ∑ p ∈ P.primes \ K.2.members, baseMass P p ≤ B) :
    let T := (M:ℝ)/K.2.modulus
    let ρ := ∏ p ∈ K.2.members, (1-1/(p:ℝ))
    T*ρ*(1-ε) ≤ (matchingTargets K a M).card ∧
      ∑ x ∈ matchingTargets K a M, ∑ p ∈ targetExterior P K W x, component P x p ≤
        (matchingTargets K a M).card * (B*(1+ε)/(1-ε)) := by
  classical
  have cof : ((k/K.2.modulus:ℕ):ℤ) ∈ assignedCofactors P M K.1 K.2 := mem_image_of_mem _ src
  have pr := (assignedCofactors_properties _ _ _ _ cof).2.2
  let R := outsideProduct K.2.members j
  let ρ := ∏ p ∈ K.2.members, (1-1/(p:ℝ))
  have hρ : 0 ≤ ρ := prod_nonneg fun p hp => sub_nonneg.mpr
    ((div_le_one (by exact_mod_cast (pr p hp).pos)).mpr (by exact_mod_cast (pr p hp).one_le))
  have hr : 0 < R := outsideProduct_pos .. 
  have hm := (assigned_reserve P K.1 K.2 cof (by simpa using many)).1
  have hmod := K.2.modulus_pos pr
  have leT : (R:ℝ) ≤ (M:ℝ)/K.2.modulus := by
    apply (le_div_iff₀ (by exact_mod_cast hmod)).mpr
    exact_mod_cast (Nat.le_div_iff_mul_le hmod).mp hm
  have e : (2:ℝ)^K.2.members.card ≤ ε*(ρ*R) :=
    (tail_reserve_discrepancy _ pr j o lo shift gap).trans
      (mul_le_mul_of_nonneg_right errBound (mul_nonneg hρ (Nat.cast_nonneg _)))
  have he : 0 ≤ ε := (by positivity : (0:ℝ) ≤ 12/(o+3).factorial).trans errBound
  have ec := e.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left leT hρ) he)
  rw [mul_comm ρ ((M:ℝ)/K.2.modulus)] at ec
  refine ⟨?_,assigned_target_mean P src (card_pos.mp (by omega)) a W R hr cut ε B he h1 hB mass ec ?_⟩
  · have count := matchingTargets_density K a M pr
    change (M:ℝ)/K.2.modulus * ρ - _ ≤ _ at count
    change (M:ℝ)/K.2.modulus * ρ * (1-ε) ≤ _
    linarith
  · exact (div_le_iff₀ (by exact_mod_cast hr)).mpr (by simpa only [mul_assoc] using e)

end Erdos708W1.LowMass
