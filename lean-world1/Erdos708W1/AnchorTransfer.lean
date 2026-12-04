import Erdos708W1.OrdinaryTransfer

namespace Erdos708W1.LowMass
open Finset Carrier TailArithmetic

theorem anchor_row_unique {s t : AnchorRow} (hs : s ∈ anchor) (ht : t ∈ anchor)
    {w : ℝ} (sl : (s.lo:ℝ) < w) (sr : w ≤ (s.hi:ℝ))
    (tl : (t.lo:ℝ) < w) (tr : w ≤ (t.hi:ℝ)) : s = t := by
  have tab : anchor.all (fun u => anchor.all (fun v =>
      decide (u.hi ≤ v.lo ∨ v.hi ≤ u.lo ∨
        (u.lo = v.lo ∧ u.hi = v.hi ∧ u.tau = v.tau ∧ u.alpha = v.alpha ∧
         u.bands = v.bands ∧ u.radius = v.radius ∧ u.bill = v.bill)))) := by decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp tab s hs) t ht) with a|a|a
  · have h : (s.hi:ℝ) ≤ t.lo := by exact_mod_cast a
    linarith
  · have h : (t.hi:ℝ) ≤ s.lo := by exact_mod_cast a
    linarith
  · cases s; cases t; simp_all

theorem anchor_charging_set (P : Profile) {M k pivot reserve : ℕ} {ps bases tail : List ℕ}
    {A : CarrierLabel} (src : k ∈ assignedSources P M (.anchor pivot ps) A)
    (order : (powerOrder k.primeFactors k).reverse = pivot :: reserve :: bases)
    (parts : weightOrder P k bases = ps ++ tail) {d D : ℝ} (hd : 0 ≤ d)
    (fee : max (P.score k - coefficient) 0 ≤ max ((∑ p ∈ (reserve :: tail).toFinset,
      min (sourceWeight P k p) d) - D) 0) :
    ∃ S ⊆ P.primes \ A.members, max (P.score k - coefficient) 0 ≤
      max ((∑ p ∈ S, min d (component P k p)) - D) 0 := by
  classical
  let B := (reserve :: tail).toFinset
  obtain ⟨_,_,_,lab⟩ := mem_filter.mp src
  have perm : (powerOrder k.primeFactors k).reverse.Perm k.primeFactors.toList :=
    (List.reverse_perm _).trans (List.mergeSort_perm _ _)
  rw [order] at perm
  have nd := List.nodup_cons.mp (perm.nodup_iff.mpr k.primeFactors.nodup_toList)
  have nr := List.nodup_cons.mp nd.2
  have wr : (weightOrder P k bases).Perm _ := List.mergeSort_perm _ _
  have n := wr.nodup_iff.mpr (nr.2.filter _)
  rw [parts] at n
  have dis : ∀ p ∈ B, p ∉ A.members := by
    intro p h hc
    rw [lab] at hc
    change p ∈ insert pivot ps.toFinset at hc
    rcases mem_insert.mp hc with rfl | sel
    · apply nd.1
      rcases List.mem_cons.mp (List.mem_toFinset.mp h) with eq | ht
      · simp [eq]
      · exact List.mem_cons_of_mem _ (weightOrder_subset P k bases (parts ▸ List.mem_append_right _ ht))
    · have mem := List.mem_toFinset.mp sel
      rcases List.mem_cons.mp (List.mem_toFinset.mp h) with rfl | ht
      · exact nr.1 (weightOrder_subset P k bases (parts ▸ List.mem_append_left _ mem))
      · exact (List.nodup_append.mp n).2.2 mem ht
  refine ⟨B.filter (· ∈ P.primes),fun p hp => mem_sdiff.mpr
    ⟨(mem_filter.mp hp).2,dis p (mem_filter.mp hp).1⟩,?_⟩
  apply fee.trans_eq
  rw [sum_filter]
  congr 2
  apply sum_congr rfl
  intro p _
  by_cases hp : p ∈ P.primes <;> simp [sourceWeight,hp,min_comm,hd]

theorem anchor_tail_reserved_charge (P : Profile) {M k pivot : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor pivot ps) A)
    {B : ℝ} (hn : 0 < M/A.modulus)
    (massBound : ∑ p ∈ P.primes \ A.members, baseMass P p ≤ B) :
    ∃ s ∈ anchor, (s.lo:ℝ) < sourceWeight P k pivot ∧ sourceWeight P k pivot ≤ (s.hi:ℝ) ∧
      let d := min (sourceWeight P k (ps.getLastD 0)) (s.tau:ℝ)
      0 < d ∧
      (∀ n ∈ assignedSources P M (.anchor pivot ps) A, ⌊(Tail.anchorD s:ℝ)/d⌋₊+1 ≤
        ((n/A.modulus).primeFactors \ A.members).card) ∧
      (∑ n ∈ assignedSources P M (.anchor pivot ps) A, max (P.score n - coefficient) 0) /
        ((M/A.modulus:ℕ):ℝ) ≤ d * (3:ℝ)^(-((Tail.anchorD s:ℝ)/d)) * Real.exp (2*(B/d)) := by
  classical
  obtain ⟨s,hs,sl,sr,pos,_⟩ := assigned_anchor_source P src
  have ne : ps ≠ [] := by
    rintro rfl
    have h := (assigned_crossing_minimal P _ _ src).1
    simp [crossingLevel] at h
    linarith [(sourceWeight_bounds P k pivot).2]
  have last : ps.getLastD 0 ∈ ps := by
    cases ps with
    | nil => contradiction
    | cons p rest => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
  let d := min (sourceWeight P k (ps.getLastD 0)) (s.tau:ℝ)
  have allSources (n : ℕ) (hn' : n ∈ assignedSources P M (.anchor pivot ps) A) :
      (⌊(Tail.anchorD s:ℝ)/d⌋₊+1 ≤ ((n/A.modulus).primeFactors \ A.members).card) ∧
      ∃ S ⊆ P.primes \ A.members, max (P.score n - coefficient) 0 ≤
        max ((∑ p ∈ S, min d (component P n p)) - (Tail.anchorD s:ℝ)) 0 := by
    have eqP := assigned_key_weights_eq P src hn' (p := pivot) (mem_insert_self ..)
    have eqL := assigned_key_weights_eq P src hn' (mem_insert_of_mem (List.mem_toFinset.mpr last))
    obtain ⟨t,ht,tl,tr,_,r,b,tail,order,parts,fee,many⟩ := assigned_anchor_source P hn'
    rw [eqP] at tl tr
    obtain rfl := anchor_row_unique hs ht sl sr tl tr
    rw [eqL] at fee many
    exact ⟨many,anchor_charging_set P hn' order parts pos.le fee⟩
  refine ⟨s,hs,sl,sr,pos,fun n h => (allSources n h).1,?_⟩
  have h := assigned_reserved_charge P M (.anchor pivot ps) A pos (by norm_num : (2:ℝ) ≤ 3)
    zero_lt_one hn _ (fun n h => (allSources n h).1) (fun n h => (allSources n h).2) massBound
  norm_num at h
  simpa using h

theorem anchor_tail_transfer (P : Profile) {M k pivot : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor pivot ps) A)
    (low : P.reciprocalMass < (H:ℝ)) :
    ∃ s ∈ anchor, (s.lo:ℝ) < sourceWeight P k pivot ∧ sourceWeight P k pivot ≤ (s.hi:ℝ) ∧
      let d := min (sourceWeight P k (ps.getLastD 0)) (s.tau:ℝ)
      let K : Choice × CarrierLabel := (.anchor pivot ps,A)
      let W := M/(A.modulus * outsideProduct A.members ⌊(Tail.anchorD s:ℝ)/d⌋₊)
      0 < d ∧ (∀ v ∈ assignedSources P M K.1 K.2, ⌊(Tail.anchorD s:ℝ)/d⌋₊+1 ≤
        ((v/A.modulus).primeFactors \ A.members).card) ∧
      (d ≤ (Tail.edge s:ℝ) → ∃ n : ℕ,
        let b := (Tail.edge s:ℝ)*(9/10:ℝ)^(n+1)
        let price := (s.radius:ℝ)^((1/(Tail.edge s:ℝ))*(10/9:ℝ)^n) /
          ((s.alpha:ℝ)*(eta:ℝ)*(1-(Tail.anchorErr s:ℝ)))
        b < d ∧ d ≤ (Tail.edge s:ℝ)*(9/10:ℝ)^n ∧ ∀ a : ℤ,
          (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M K.1 K.2 then
            max (P.score x - coefficient) 0 else 0) ≤
          ∑ x ∈ interval a M, keyPayment P K ⟨.band b d s.alpha,W,price⟩ x) := by
  classical
  have massBound : ∑ p ∈ P.primes \ A.members, baseMass P p ≤ (mass:ℝ) := by
    apply le_trans _ low.le
    apply sum_le_sum_of_subset_of_nonneg sdiff_subset
    intro p _ _
    exact sum_nonneg fun i _ => div_nonneg (P.nonneg p i) (by positivity)
  obtain ⟨bounds,_,assn,lab⟩ := mem_filter.mp src
  have memEq := congrArg CarrierLabel.members lab
  change A.members = insert pivot ps.toFinset at memEq
  have pr (p : ℕ) (hp : p ∈ A.members) := Nat.prime_of_mem_primeFactors
    (assigned_members P k _ assn (memEq ▸ hp))
  have modPos := A.modulus_pos pr
  have hk := (mem_Icc.mp bounds).1
  have recover := assignedSources_recover P M _ _ src
  have nk : 0 < k/A.modulus := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,zero_mul] at recover; omega
  have hn := nk.trans_le (Nat.div_le_div_right (mem_Icc.mp bounds).2)
  obtain ⟨s,hs,sl,sr,pos,many,source⟩ := anchor_tail_reserved_charge P src hn massBound
  refine ⟨s,hs,sl,sr,?_⟩
  intro d K W
  refine ⟨pos,many,?_⟩
  intro small
  obtain ⟨n,blo,bhi⟩ := anchor_tail_band_exists s pos small
  refine ⟨n,?_⟩
  intro b price
  refine ⟨blo,bhi,?_⟩
  intro a
  obtain ⟨t,ht,tl,tr,r,bases,order,_,labels⟩ := assigned_anchor_row P src
  obtain rfl := anchor_row_unique hs ht sl sr tl tr
  have cnt := anchor_companion_count P src order labels pos (min_le_left ..) s sl.le
  obtain ⟨o,shift,gap,errB⟩ := anchor_reserve_parameters s hs pos (min_le_right ..) cnt
  have perm : (powerOrder k.primeFactors k).reverse.Perm k.primeFactors.toList :=
    (List.reverse_perm _).trans (List.mergeSort_perm _ _)
  rw [order] at perm
  have nd := List.nodup_cons.mp (perm.nodup_iff.mpr k.primeFactors.nodup_toList)
  have ex : pivot ∉ ps.toFinset := by
    intro i
    exact nd.1 (List.mem_cons_of_mem _ (weightOrder_subset P k bases
      (firstCross_subset _ _ _ (labels ▸ List.mem_toFinset.mp i))))
  have size : A.members.card = ps.toFinset.card+1 := by simp [memEq,ex]
  have cross := (assigned_crossing_minimal P _ _ src).1
  change crossingLevel < sourceWeight P k pivot + (ps.map _).sum at cross
  have non : ps.toFinset.Nonempty := by
    cases ps with
    | nil => norm_num [crossingLevel] at cross; linarith [(sourceWeight_bounds P k pivot).2]
    | cons p rest => exact ⟨p,by simp⟩
  have two : 2 ≤ A.members.card := by have := card_pos.mpr non; omega
  have tab : anchor.all (fun t => decide (0 < Tail.edge t ∧ 0 ≤ Tail.anchorErr t ∧
    Tail.anchorErr t < 1 ∧ eta ≤ t.lo ∧ 0 < t.alpha ∧ t.alpha < 1 ∧ 0 < t.radius)) := by decide +kernel
  obtain ⟨he,h0,h1,hlo,ha,ha1,hr⟩ := of_decide_eq_true (List.all_eq_true.mp tab s hs)
  let e : ℝ := Tail.anchorErr s
  let μ : ℝ := conditional (Tail.anchorErr s)
  have e1 : e < 1 := by dsimp [e]; exact_mod_cast h1
  have mu0 : 0 ≤ μ := by
    dsimp [μ,conditional]; push_cast
    have h0' : (0:ℝ) ≤ (Tail.anchorErr s:ℝ) := by exact_mod_cast h0
    exact div_nonneg (mul_nonneg (by norm_num [mass]) (by linarith)) (sub_nonneg.mpr e1.le)
  have mean := assigned_tail_target_mean P (K := K) src a _ o two shift (size ▸ gap)
    (Nat.le_of_succ_le (many k src)) W le_rfl e mass errB e1 (by norm_num [mass]) massBound
  have edgePos : 0 < (Tail.edge s:ℝ) := by exact_mod_cast he
  have bpos : 0 < b := by dsimp [b]; positivity
  have sample : μ/b ≤ ((conditional (Tail.anchorErr s)/(9/10):ℚ):ℝ)/d := by
    push_cast
    rw [div_div,div_le_div_iff₀ bpos (mul_pos (by norm_num) pos)]
    have bnd := mul_le_mul_of_nonneg_left bhi (by norm_num : (0:ℝ) ≤ 9/10)
    change μ * (9/10*d) ≤ μ*b
    apply mul_le_mul_of_nonneg_left _ mu0
    dsimp [b]
    rw [pow_succ]; linarith
  have bill := anchor_band_price s hs A.members pr size pos bhi cnt sample
  let ρ := ∏ p ∈ A.members, (1-1/(p:ℝ))
  have hρ : 0 < ρ := prod_pos fun p hp => sub_pos.mpr ((div_lt_one (by exact_mod_cast (pr p hp).pos)).mpr
    (by exact_mod_cast (pr p hp).one_lt))
  let R := (Real.exp ((2*mass:ℚ):ℝ)/(3:ℝ)^(Tail.anchorD s:ℝ))^(1/d)
  let T := (M:ℝ)/A.modulus
  let prob := (s.alpha:ℝ)^ps.toFinset.card*(1-(s.alpha:ℝ))^(μ/b)
  have a0 : 0 < (s.alpha:ℝ) := by exact_mod_cast ha
  have a1 : (s.alpha:ℝ) < 1 := by exact_mod_cast ha1
  have pp : 0 < prob := mul_pos (pow_pos a0 _) (Real.rpow_pos_of_pos (sub_pos.mpr a1) _)
  have delta : 0 < (eta:ℝ) := by norm_num [eta]
  have rad : 0 < (s.radius:ℝ) := by exact_mod_cast hr
  have price0 : 0 ≤ price := div_nonneg (Real.rpow_nonneg rad.le _)
    (mul_nonneg (mul_nonneg a0.le delta.le) (sub_nonneg.mpr e1.le))
  have inc : (eta:ℝ) ≤ sourceWeight P k pivot := le_trans (by exact_mod_cast hlo) sl.le
  apply band_key_transfer P K a M W a0 a1 bpos price0 delta.le (μ := μ) (U := T*d*R)
  · simpa [μ,e,conditional] using mean.2
  · intro x hx
    apply le_trans _ (anchor_target_increment P src (mem_filter.mp hx).2 order labels (delta.trans_le inc) W)
    apply le_min inc
    have := raceExterior_nonneg P K W x
    unfold crossingLevel at cross
    dsimp [eta,K] at *
    push_cast
    linarith
  · rw [assigned_interval_fee]
    have raw := (div_le_iff₀ (show 0 < ((M/A.modulus:ℕ):ℝ) by exact_mod_cast hn)).mp source
    rw [show d * (3:ℝ)^(-((Tail.anchorD s:ℝ)/d)) * Real.exp (2*((mass:ℝ)/d)) = d*R by
      rw [mul_assoc]; congr 1
      convert chernoff_scale_eq (z := (3:ℝ)) (θ := d) (D := (Tail.anchorD s:ℝ)) (B := (mass:ℝ)) (by norm_num) using 1 <;>
        norm_num [R]] at raw
    have Nle : ((M/A.modulus:ℕ):ℝ) ≤ T := (le_div_iff₀ (by exact_mod_cast modPos)).mpr
      (by exact_mod_cast Nat.div_mul_le_self M A.modulus)
    have Rnn : 0 ≤ R := Real.rpow_nonneg (div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by norm_num) _)) _
    nlinarith [mul_le_mul_of_nonneg_left Nle (mul_nonneg pos.le Rnn)]
  · change (d/ρ)*(R/prob)/((eta:ℝ)*(1-e)) ≤ price at bill
    have h := (div_le_iff₀ (mul_pos delta (sub_pos.mpr e1))).mp bill
    rw [div_mul_div_comm] at h
    have bound := (div_le_iff₀ (mul_pos hρ pp)).mp h
    have tn : 0 ≤ T := by dsimp [T]; positivity
    have scaled := mul_le_mul_of_nonneg_left bound tn
    have counted := mul_le_mul_of_nonneg_left mean.1 (mul_nonneg (mul_nonneg price0 delta.le) pp.le)
    change T*d*R ≤ price*(s.alpha:ℝ)^ps.toFinset.card*eta*
      ((matchingTargets K a M).card*(1-(s.alpha:ℝ))^(μ/b))
    change price*eta*prob*(T*ρ*(1-e)) ≤ _ at counted
    dsimp only [prob] at scaled counted
    linarith only [scaled,counted]

end Erdos708W1.LowMass
