import Erdos708W1.TailSelection
import Erdos708W1.VariablePayment

namespace Erdos708W1.LowMass
open Finset Carrier TailArithmetic

theorem assigned_interval_fee (P : Profile) (M : ℕ) (c : Choice) (A : CarrierLabel) :
    (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M c A then
      max (P.score x - coefficient) 0 else 0) =
      ∑ n ∈ assignedSources P M c A, max (P.score n - coefficient) 0 := by
  classical
  rw [← sum_filter]
  apply sum_bij' (fun (x : ℤ) _ => x.natAbs) (fun (n : ℕ) _ => (n : ℤ))
  · intro x hx
    exact (mem_filter.mp hx).2
  · intro n hn
    have bounds := (mem_Icc.mp (mem_filter.mp hn).1)
    apply mem_filter.mpr
    exact ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by simpa using hn⟩
  · intro x hx
    have := (mem_Ioc.mp (mem_filter.mp hx).1).1
    omega
  · simp
  · intro x hx
    have := (mem_Ioc.mp (mem_filter.mp hx).1).1
    rw [show (x.natAbs:ℤ) = x by omega]

theorem chernoff_scale_eq {z θ D B : ℝ} (hz : 0 < z) :
    z^(-(D/θ))*Real.exp ((z-1)*(B/θ)) =
      (Real.exp ((z-1)*B)/z^D)^(1/θ) := by
  rw [Real.div_rpow (Real.exp_pos _).le (Real.rpow_pos_of_pos hz _).le,
    ← Real.rpow_mul hz.le, ← Real.exp_mul, Real.rpow_neg hz.le]
  rw [show D*(1/θ) = D/θ by ring, show (z-1)*B*(1/θ) = (z-1)*(B/θ) by ring]
  ring

theorem ordinary_stored_price {T N ρ L ε θ H r ir bill : ℝ}
    (t : 0 ≤ T) (density : 0 < ρ) (hl : 0 < L) (he : ε < 1) (hθ : 0 ≤ θ)
    (prob : 0 ≤ r) (inverse : r*ir = 1) (price : 0 ≤ bill)
    (targets : T*ρ*(1-ε) ≤ N)
    (bound : 1/ρ*ir*H/(L*(1-ε)) ≤ bill) :
    T*θ*H/L ≤ bill*θ*(N*r) := by
  have a := (div_le_iff₀ (mul_pos hl (sub_pos.mpr he))).mp bound
  have b := mul_le_mul_of_nonneg_left a density.le
  have c := mul_le_mul_of_nonneg_left b prob
  have ident : r*(ρ*(1/ρ*ir*H)) = H := by
    calc
      _ = (r*ir)*(ρ*(1/ρ))*H := by ring
      _ = H := by simp [inverse, density.ne']
  rw [ident] at c
  apply (div_le_iff₀ hl).mpr
  calc
    T*θ*H ≤ T*θ*(r*(ρ*(bill*(L*(1-ε))))) := mul_le_mul_of_nonneg_left c (mul_nonneg t hθ)
    _ = (bill*θ*r*L)*(T*ρ*(1-ε)) := by ring
    _ ≤ (bill*θ*r*L)*N := mul_le_mul_of_nonneg_left targets (by positivity)
    _ = _ := by ring

/-- For an actual ordinary tail class, the same slab, cutoff, and billed price
work for every signed translate. -/
theorem ordinary_tail_transfer (P : Profile) {M k : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A)
    (small : sourceWeight P k (ps.getLastD 0) ≤ 1/64)
    (low : P.reciprocalMass < (H:ℝ)) :
    let θ := sourceWeight P k (ps.getLastD 0)
    let K : Choice × CarrierLabel := (.ordinary ps,A)
    ∃ s ∈ ordinary, (s.left:ℝ) < sourceWeight P k (ps.headD 0) ∧
      sourceWeight P k (ps.headD 0) ≤ (s.right:ℝ) ∧
      ∀ a : ℤ, let W := M/(A.modulus * outsideProduct A.members ⌊(Tail.slabD s:ℝ)/θ⌋₊)
        (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M K.1 K.2 then
          max (P.score x - coefficient) 0 else 0) ≤
        ∑ x ∈ interval a M, keyPayment P K ⟨.race θ,W,s.bill/10^9⟩ x := by
  classical
  intro θ K
  have massBound : ∑ p ∈ P.primes \ A.members, baseMass P p ≤ (mass:ℝ) := by
    apply le_trans _ low.le
    apply sum_le_sum_of_subset_of_nonneg sdiff_subset
    intro p _ _
    exact sum_nonneg fun i _ => div_nonneg (P.nonneg p i) (by positivity)
  obtain ⟨b,_,assn,lab⟩ := mem_filter.mp src
  have memEq := congrArg CarrierLabel.members lab
  change A.members = ps.toFinset at memEq
  have pr (p : ℕ) (hp : p ∈ A.members) := Nat.prime_of_mem_primeFactors
    (assigned_members P k _ assn (memEq ▸ hp))
  have modPos := A.modulus_pos pr
  have hk := (mem_Icc.mp b).1
  have recover := assignedSources_recover P M _ _ src
  have nk : 0 < k/A.modulus := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,zero_mul] at recover; omega
  have hn := nk.trans_le (Nat.div_le_div_right (mem_Icc.mp b).2)
  obtain ⟨s,hs,sl,sr,pos,budget,many,source⟩ := ordinary_tail_reserved_charge P src small
    (ρ := 1) zero_lt_one hn massBound
  refine ⟨s,hs,sl,sr,?_⟩
  intro a W
  let j := ps.length-1
  let μ : ℝ := conditional err
  let v := ⌈μ/θ⌉₊
  let m := ⌊(Tail.slabD s:ℝ)/θ⌋₊
  obtain ⟨nd,_,_⟩ := ordinary_selected_weights P src
  have len : 2 ≤ ps.length := by
    have cross := (assigned_crossing_minimal P _ _ src).1
    cases ps with
    | nil => norm_num [crossingLevel] at cross
    | cons p rest =>
      cases rest with
      | nil =>
        simp [crossingLevel] at cross
        linarith [(sourceWeight_bounds P k p).2]
      | cons => simp
  have Csize : A.members.card = j+1 := by
    rw [memEq,List.toFinset_card_of_nodup nd]; dsimp [j]; omega
  have jEq : (companions K).card = j := by
    change (ps.toFinset.erase A.terminal).card = j
    rw [card_erase_of_mem (ordinary_payer_mem P src),List.toFinset_card_of_nodup nd]
  have two : 2 ≤ A.members.card := by rw [memEq,List.toFinset_card_of_nodup nd]; exact len
  have non := card_pos.mp (show 0 < A.members.card by omega)
  obtain ⟨shift,error⟩ := ordinary_reserve_shift s hs pos small budget
  have mean := assigned_tail_target_mean P (K := K) src a m 6 two (by decide)
    (Csize ▸ shift) (Nat.le_of_succ_le (many k src)) W le_rfl
    err mass error (by norm_num [err]) (by norm_num [mass]) massBound
  have μnn : 0 ≤ μ := by norm_num [μ,conditional,err,mass]
  obtain ⟨rounded,bal,ceilB⟩ := ordinary_tail_rounding s pos budget
  let ρ := ∏ p ∈ A.members, (1-1/(p:ℝ))
  have hρ : 0 < ρ := prod_pos fun p hp => sub_pos.mpr ((div_lt_one (by exact_mod_cast (pr p hp).pos)).mpr
    (by exact_mod_cast (pr p hp).one_lt))
  let L : ℝ := ((if 31/10 ≤ s.z then 3 else 1 : ℚ):ℝ)
  have hL : 0 < L := by dsimp [L]; split <;> norm_num
  let H := (Real.exp (((s.z-1)*mass:ℚ):ℝ)/(s.z:ℝ)^(Tail.slabD s:ℝ))^(1/θ)
  let r := race (range j) (keyRaceRate θ) μ
  have rp (i : ℕ) : 0 < keyRaceRate θ i := by dsimp [keyRaceRate]; positivity
  have rnn : 0 ≤ r := prod_nonneg fun i _ => div_nonneg (rp i).le (add_nonneg (rp i).le μnn)
  have bill := ordinary_exponential_price_bill s hs A.members non pr j v Csize bal pos small μnn
    rounded budget ceilB
  let T := (M:ℝ)/A.modulus
  have Tnn : 0 ≤ T := by dsimp [T]; positivity
  have priced := ordinary_stored_price Tnn hρ hL (show (err:ℝ) < 1 by norm_num [err]) pos.le rnn
    (race_mul_inverse _ _ (fun i _ => rp i) μnn) (by positivity : 0 ≤ (s.bill:ℝ)/10^9)
    mean.1 bill
  have hz : 0 < (s.z:ℝ) := by
    have h := (of_decide_eq_true (List.all_eq_true.mp ordinary_checked s hs)).1
    exact_mod_cast (show 0 < s.z by linarith)
  have Hnn : 0 ≤ H := Real.rpow_nonneg (div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hz.le _)) _
  have scale : (if 31/10 ≤ (s.z:ℝ) then 1/3 else 1 : ℝ) = 1/L := by
    dsimp [L]
    by_cases h : (31/10:ℚ) ≤ s.z
    · have hh := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at hh
      simp [h,hh]
    · have hh := (Rat.cast_lt (K := ℝ)).mpr (lt_of_not_ge h)
      push_cast at hh
      replace hh := not_le.mpr hh
      simp [h,hh]
  have Nle : ((M/A.modulus:ℕ):ℝ) ≤ T := (le_div_iff₀ (by exact_mod_cast modPos)).mpr
    (by exact_mod_cast Nat.div_mul_le_self M A.modulus)
  apply race_key_transfer P K a M W θ (s.bill/10^9) θ μ (T*θ*H/L) pos (by positivity) pos.le μnn
  · simpa [μ,conditional] using mean.2
  · intro x hx
    apply le_trans _ (ordinary_target_increment P src (mem_filter.mp hx).2 W)
    apply le_min le_rfl
    have cross := (assigned_crossing_minimal P _ _ src).1
    change crossingLevel < 0 + _ at cross
    have nn := raceExterior_nonneg P K W x
    dsimp [θ,K] at *
    unfold crossingLevel at cross
    linarith
  · rw [assigned_interval_fee]
    simp only [mul_one,div_one,scale] at source
    have raw := (div_le_iff₀ (show 0 < ((M/A.modulus:ℕ):ℝ) by exact_mod_cast hn)).mp source
    apply raw.trans
    calc
      _ = (((M/A.modulus:ℕ):ℝ)*θ/L) *
        ((s.z:ℝ)^(-((Tail.slabD s:ℝ)/θ))*Real.exp (((s.z:ℝ)-1)*((mass:ℝ)/θ))) := by dsimp [θ]; ring
      _ = (((M/A.modulus:ℕ):ℝ)*θ/L)*H := by rw [chernoff_scale_eq hz]; dsimp [H]; push_cast; rfl
      _ ≤ (T*θ/L)*H := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right Nle pos.le) hL.le) Hnn
      _ = _ := by ring
  · rw [jEq]
    exact priced

end Erdos708W1.LowMass
