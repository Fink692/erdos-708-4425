import Erdos708W1.OrdinaryFiniteSource

namespace Erdos708W1.FiniteGeometry.TwoBaseRow
open Finset LowMass Carrier

private def l : ℚ := 1/8
private def u : ℚ := 9/50
private def Hext : ℚ := 1011/1000
private def R : ℚ := 2973354848106825
private def G : ℚ := 139747677861020775
private def y : ℚ := 1-4/G
private def μ : ℚ := Hext*(1+4/R)/y
private def gap : ℚ := 19/500
private def price : ℚ := 23575403/100000000
private def moment : ℚ := (14-79/6)*(Hext/u)^9/(Nat.descFactorial 14 9:ℕ)*(1+2/6825)
private def knot (i : Fin 4) : ℚ := 2^(i.val+1)*μ
private def height (i : Fin 4) : ℚ := min gap (l*rationalRace 1 l (knot i))
private def stepHeight (i : Fin 4) : ℚ :=
  height i - (if h : i.val+1 < 4 then height ⟨i.val+1,h⟩ else 0)
private def floorPay : ℚ := ∑ i, stepHeight i * (1-μ/knot i)

theorem stored_row :
    (ordinaryStrips 2).any (fun s => decide (s.lo = l ∧ s.hi = u) &&
      s.slices.any (fun t => decide (t.lo = 0 ∧ t.hi = 1) &&
        t.rows.any (fun r => decide (r.code = -2 ∧ r.moment = 9 ∧ r.bill = 23575403)))) = true := by
  decide +kernel

private theorem payment_checked :
    raceCheck 1 l gap μ floorPay (.staircase knot stepHeight) = true ∧
    u*moment ≤ price*floorPay*y := by decide +kernel

private def outside (i : ℕ) : ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47].getD i 0

private theorem mask_bounds {C : Finset ℕ} (pr : ∀ p ∈ C, p.Prime)
    (mask : C ∩ smallPrimes = {2}) (h : C.card = 2) :
    let ρ := ∏ p ∈ C, (1-1/(p:ℝ))
    (R:ℝ) ≤ ρ*(outsideProduct C 13:ℝ) ∧ (G:ℝ) ≤ ρ*(outsideProduct C 14:ℝ) := by
  intro ρ
  have n : (C \ smallPrimes).card = 1 := by
    have z := card_sdiff_add_card_inter C smallPrimes
    simp [mask,h] at z
    omega
  have qs : ∀ i < (C \ smallPrimes).card, rankCheck smallPrimes i 11 = true := by
    rw [n]; intro i hi; interval_cases i; decide
  have ts : ∀ i < 14, rankCheck (C ∩ smallPrimes) i (outside i) = true := by
    rw [mask]; intro i hi; interval_cases i <;> decide +kernel
  have one (j : ℕ) (hj : j ≤ 14) := mask_mass_factor pr j (fun _ => 11) outside
    (fun _ _ => (by decide : 1 ≤ 11)) qs (fun i hi => ts i (hi.trans_le hj))
  have x := one 13 (by decide)
  have z := one 14 le_rfl
  rw [mask,n] at x z
  norm_num [outside,prod_range_succ,List.getD] at x z
  simpa only [ρ,one_div,R,G,Rat.cast_ofNat] using And.intro x z

/-- The stored 23,575,403 charge pays every signed translate of the entire
two-base mask class in the (1/8, 9/50] strip. -/
theorem transfer (P : Profile) {M k : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A) (low : P.reciprocalMass < (H:ℝ))
    (mask : A.members ∩ smallPrimes = {2}) (size : ps.length = 2)
    (lo : (1/8:ℝ) < sourceWeight P k (ps.getLastD 0))
    (hi : sourceWeight P k (ps.getLastD 0) ≤ (9/50:ℝ)) (z : ℤ) :
    let K : Choice × CarrierLabel := (.ordinary ps,A)
    let W := M/(A.modulus*outsideProduct A.members 13)
    (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M K.1 K.2 then
      max (P.score x-coefficient) 0 else 0) ≤
        ∑ x ∈ interval z M, keyPayment P K ⟨.race (1/8) ,W,23575403/100000000⟩ x := by
  classical
  intro K W
  obtain ⟨_,_,_,lab⟩ := mem_filter.mp src
  have eqC := congrArg CarrierLabel.members lab
  change A.members = ps.toFinset at eqC
  have nd := (ordinary_selected_weights P src).1
  have card : A.members.card = 2 := by rw [eqC,List.toFinset_card_of_nodup nd,size]
  have cn : (companions K).card = 1 := by
    change (ps.toFinset.erase A.terminal).card = 1
    rw [card_erase_of_mem (ordinary_payer_mem P src),← eqC,card]
  have c2 : 2 ∈ A.members := (mem_inter.mp (mask ▸ (mem_singleton_self 2))).1
  have cof : ((k/A.modulus:ℕ):ℤ) ∈ assignedCofactors P M (.ordinary ps) A := mem_image_of_mem _ src
  have pr := (assignedCofactors_properties P M _ _ cof).2.2
  let ρ := ∏ p ∈ A.members, (1-1/(p:ℝ))
  have density : 0 < ρ := prod_pos fun p hp => sub_pos.mpr
    ((div_lt_one (by exact_mod_cast (pr p hp).pos)).mpr (by exact_mod_cast (pr p hp).one_lt))
  have ⟨rx,gx⟩ := mask_bounds pr mask card
  have ex := two_base_mask_denominator pr mask card
  have positive : 0 < (l:ℝ) := by norm_num [l]
  have lower : (l:ℝ) ≤ sourceWeight P k (ps.getLastD 0) := by simpa [l] using lo.le
  have upper : sourceWeight P k (ps.getLastD 0) ≤ (u:ℝ) := by simpa [u] using hi
  have cross := assigned_crossing_minimal P (.ordinary ps) A src
  have total : (ps.map (sourceWeight P k)).sum ≤ (59/50:ℝ) := by
    cases ps with
    | nil => simp at size
    | cons p rest =>
      cases rest with
      | nil => simp at size
      | cons q rest =>
        have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using size)
        subst rest
        simp at hi ⊢
        linarith [(sourceWeight_bounds P k p).2]
  have loss : max (reserveAllowance (u:ℝ)) (min 1 (59/50-((ps.length:ℝ)-1)*(l:ℝ))) = 1 := by
    norm_num [u,l,size,reserveAllowance]
  have mass : ∑ p ∈ P.primes \ A.members, baseMass P p ≤ (Hext:ℝ) := by
    have cap : P.reciprocalMass ≤ (Hext:ℝ) := by simpa [H,Hext] using low.le
    exact (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun p _ _ => sum_nonneg fun i _ => div_nonneg (P.nonneg p i) (by positivity))).trans cap
  have billMass : P.reciprocalMass - (l:ℝ)*(∑ p ∈ A.members, 1/(fullPower k p:ℝ)) ≤ (Hext:ℝ) := by
    have cap : P.reciprocalMass ≤ (Hext:ℝ) := by simpa [H,Hext] using low.le
    exact (sub_le_self _ (mul_nonneg positive.le (sum_nonneg fun _ _ => by positivity))).trans cap
  have f13 : ⌊(79/6:ℝ)⌋₊ = 13 := Nat.floor_eq_iff (by norm_num) |>.mpr (by norm_num)
  have f14 : ⌊(237/16:ℝ)⌋₊ = 14 := Nat.floor_eq_iff (by norm_num) |>.mpr (by norm_num)
  have ft : ⌊(2387/180:ℝ)⌋₊ = 13 := Nat.floor_eq_iff (by norm_num) |>.mpr (by norm_num)
  have srcMom := ordinary_cell_moment P src positive lower upper total A.members Subset.rfl
    ⟨2,c2⟩ 9 (by norm_num : (0:ℝ) < 6825) billMass
  dsimp only at srcMom
  rw [loss] at srcMom
  norm_num [coefficient,l,u,Nat.descFactorial] at srcMom
  have reserve := (ordinary_cell_source P src positive lower upper total).2
  rw [loss] at reserve
  norm_num [coefficient,u,crossingLevel] at reserve
  rw [ft] at reserve
  have tar := ordinary_cell_target (G := (G:ℝ)) P src reserve c2 (Nat.zero_le _) (by norm_num [R] : 0 < (R:ℝ))
    (by norm_num [Hext] : 0 ≤ (Hext:ℝ)) mass z
  dsimp only at tar
  rw [card] at tar
  have tg := tar rx (gx.trans (le_max_left ..)) (by norm_num [G])
  norm_num only [show (2:ℝ)^2 = 4 by norm_num] at tg
  have gapB : (gap:ℝ) ≤ (ps.map (sourceWeight P k)).sum-1 := by
    have h := cross.1
    change crossingLevel < 0 + _ at h
    norm_num [gap,crossingLevel] at h ⊢
    linarith
  rw [show (1/8:ℝ) = (l:ℝ) by norm_num [l],show (23575403/100000000:ℝ) = (price:ℝ) by norm_num [price]]
  apply ordinary_transfer_of_raceCheck P src z W l u gap μ moment y floorPay price (.staircase knot stepHeight)
    positive (by norm_num [u]) (by norm_num [gap]) (by exact_mod_cast (by decide +kernel : 0 ≤ μ))
    (by exact_mod_cast (by decide +kernel : 0 ≤ floorPay)) (by norm_num [price])
    (by exact_mod_cast (by decide +kernel : 0 ≤ moment)) lower gapB payment_checked.2
  · change raceCheck (companions K).card _ _ _ _ _ = true
    rw [cn]; exact payment_checked.1
  · rw [f13,f14] at srcMom
    have s := srcMom (by decide) (by simpa only [one_div] using ex)
    have dens : (∏ p ∈ A.members, (1-(p:ℝ)⁻¹)) ≠ 0 := by simpa only [ρ,one_div] using density.ne'
    rw [card,div_self dens] at s
    norm_num [moment,Hext,u,coefficient,Nat.descFactorial] at s ⊢
    apply s.trans
    have hb := min_le_right ((∏ p ∈ A.members, (1-(p:ℝ)⁻¹))⁻¹) (6827/6825:ℝ)
    linarith only [hb]
  · simpa [K,W,y,G] using tg.1
  · simpa [K,W,μ,y,G,R,Hext] using tg.2

end Erdos708W1.FiniteGeometry.TwoBaseRow
