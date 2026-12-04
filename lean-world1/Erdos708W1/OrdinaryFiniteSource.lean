import Erdos708W1.LabelSieve
import Erdos708W1.FiniteRacePayment

namespace Erdos708W1.LowMass
open Carrier Finset

private theorem allowance_mono : Monotone reserveAllowance := by
  intro x y h
  unfold reserveAllowance
  split_ifs <;> linarith

/-- Finite ordinary source splitting with the row's weight-dependent reserve
loss. Both the fee and the signed-target reserve count use the same loss. -/
theorem ordinary_cell_source (P : Profile) {M k : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A) {l u upper : ℝ} (hl : 0 < l)
    (lower : l ≤ sourceWeight P k (ps.getLastD 0))
    (high : sourceWeight P k (ps.getLastD 0) ≤ u) (total : (ps.map (sourceWeight P k)).sum ≤ upper) :
    let loss := max (reserveAllowance u) (min 1 (upper-((ps.length:ℝ)-1)*l))
    let a := ((coefficient:ℝ)-loss+l-upper)/u
    (P.score k-coefficient)/u ≤
      (∑ p ∈ P.primes \ A.members, min u (component P k p))/u-a ∧
      ⌊((coefficient:ℝ)-loss-crossingLevel)/u⌋₊+1 ≤ ((k/A.modulus).primeFactors \ A.members).card := by
  classical
  intro loss a
  let w := sourceWeight P k
  obtain ⟨_,non,selected⟩ := ordinary_selected_weights P src
  have pos := hl.trans_le (lower.trans high)
  have headBound : w (ps.headD 0) ≤ min 1 (upper-((ps.length:ℝ)-1)*l) := by
    apply le_min (sourceWeight_bounds ..).2
    cases ps with
    | nil => contradiction
    | cons p rest =>
      have h : ∀ t ∈ rest, l ≤ w t := fun t ht => lower.trans
        (selected t (List.mem_cons_of_mem _ ht)).2
      have restBound : (rest.length:ℝ)*l ≤ (rest.map w).sum := by
        calc
          _ = (rest.map (fun _ => l)).sum := by simp
          _ ≤ _ := by
            clear_value w
            clear * - h
            induction rest with
            | nil => simp
            | cons b bs ih =>
              simp only [List.map_cons,List.sum_cons]
              exact add_le_add (h b (by simp)) (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))
      simp only [List.headD_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      change w p + (rest.map w).sum ≤ upper at total
      linarith
  have lossHi : loss ≤ 1 := max_le (by unfold reserveAllowance; split_ifs <;> norm_num) (min_le_left ..)
  have headMem : ps.headD 0 ∈ ps := by cases ps with
    | nil => contradiction
    | cons => simp
  have endLoss : w (ps.getLastD 0) ≤ loss := (selected _ headMem).2.trans (headBound.trans (le_max_right ..))
  obtain ⟨_,sPos,assn,_⟩ := mem_filter.mp src
  unfold Carrier.assign at assn
  split at assn
  · contradiction
  next reserve bases order =>
    dsimp only at assn
    split at assn
    next branch =>
      injection assn with same
      injection same with labels
      rw [labels] at branch
      have reserveBound : w reserve ≤ loss := branch.trans (max_le_max (allowance_mono high) headBound)
      obtain ⟨tail,parts,fee,many⟩ := assigned_crossing_exterior P src [] bases
        (reserve := reserve) order loss l u upper 0 rfl ps labels.symm rfl
        (by norm_num [crossingLevel]) reserveBound pos
        (by norm_num [coefficient,crossingLevel]; linarith)
        ⟨lower,high,endLoss⟩ (by simpa using total)
      obtain ⟨S,sub,h⟩ := ordinary_charging_set P src order parts pos.le fee
      rw [max_eq_left (sub_nonneg.mpr sPos.le),le_max_iff] at h
      have raw := h.resolve_right (not_le_of_gt (sub_pos.mpr sPos))
      refine ⟨?_,many⟩
      dsimp [a]
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ pos.le
      exact raw.trans (sub_le_sub_right (sum_le_sum_of_subset_of_nonneg sub
        (fun p _ _ => le_min pos.le (sum_nonneg fun i _ => by split <;> first | exact P.nonneg p i | rfl))) _)
    next _ => cases assn

/-- A single row threshold controls every source with this ordinary key.
The sharp exchange denominator can be supplied by the row's prime mask. -/
theorem ordinary_cell_moment (P : Profile) {M k : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A) {l u upper : ℝ} (hl : 0 < l)
    (lower : l ≤ sourceWeight P k (ps.getLastD 0))
    (high : sourceWeight P k (ps.getLastD 0) ≤ u) (total : (ps.map (sourceWeight P k)).sum ≤ upper)
    (S : Finset ℕ) (sub : S ⊆ A.members) (non : S.Nonempty) (r : ℕ) {D H : ℝ}
    (hD : 0 < D) (mass : P.reciprocalMass - l*(∑ p ∈ A.members, 1/(fullPower k p:ℝ)) ≤ H) :
    let loss := max (reserveAllowance u) (min 1 (upper-((ps.length:ℝ)-1)*l))
    let a := ((coefficient:ℝ)-loss+l-upper)/u
    let ρ := ∏ p ∈ A.members, (1-1/(p:ℝ))
    let v := ⌊r*a/((r:ℝ)-1)⌋₊
    0 ≤ a → 2 ≤ r → r ≤ ⌊a⌋₊+1 → D ≤ ρ*(outsideProduct A.members (⌊a⌋₊+1-r):ℝ) →
      (∑ n ∈ assignedSources P M (.ordinary ps) A, (P.score n-coefficient)/u) /
        (((M/A.modulus:ℕ):ℝ)*ρ) ≤ (v-a)*(H/u)^r/(v.descFactorial r:ℝ) *
          min (1/ρ) ((∏ p ∈ S, (1-1/(p:ℝ)))/ρ+2^(S.card-1)/D) := by
  intro loss a ρ v ha hr hrm exchange
  apply assigned_partial_moment P src S sub non (hl.trans_le (lower.trans high)) ha r hr hrm hD
    exchange ((ordinary_exterior_mass P src lower).trans mass)
  intro n hn
  have same (p : ℕ) (hp : p ∈ ps) := assigned_key_weights_eq P src hn (List.mem_toFinset.mpr hp :
    p ∈ ps.toFinset)
  have last : ps.getLastD 0 ∈ ps := by
    have ne := (ordinary_selected_weights P src).2.1
    cases ps with
    | nil => contradiction
    | cons => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
  have endEq := same _ last
  have mapEq := List.map_congr_left (f := sourceWeight P n) (g := sourceWeight P k) same
  exact (ordinary_cell_source P hn hl (endEq ▸ lower) (endEq ▸ high) (mapEq ▸ total)).1

/-- Signed target estimates with the two independent mass-factor bounds
used by the ordinary certificate. The reserve fixes the window for this key. -/
theorem ordinary_cell_target (P : Profile) {M k m p q : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A)
    (many : m ≤ ((k/A.modulus).primeFactors \ A.members).card)
    (hp : p ∈ A.members) (hq : q ≤ fullPower k p) {R G B : ℝ} (rp : 0 < R) (bp : 0 ≤ B)
    (mass : ∑ i ∈ P.primes \ A.members, baseMass P i ≤ B) (z : ℤ) :
    let ρ := ∏ i ∈ A.members, (1-1/(i:ℝ))
    let J := outsideProduct A.members (m-1)
    let K : Choice × CarrierLabel := (.ordinary ps,A)
    let W := M/(A.modulus*J)
    let E := (2:ℝ)^A.members.card
    let y := 1-E/G
    R ≤ ρ*J → G ≤ max (ρ*(outsideProduct A.members m:ℝ)) ((q:ℝ)*(ρ*J)) → E < G →
      ((M:ℝ)/A.modulus)*ρ*y ≤ (matchingTargets K z M).card ∧
      (∑ x ∈ matchingTargets K z M, raceExterior P K W x) ≤
        (matchingTargets K z M).card*(B*(1+E/R)/y) := by
  classical
  intro ρ J K W E y rBound gBound eg
  have gp : 0 < G := (by positivity : 0 < (2:ℝ)^A.members.card).trans eg
  have jp : 0 < J := outsideProduct_pos .. 
  have epos : 0 ≤ E := by dsimp [E]; positivity
  have scale := gBound.trans (ordinary_target_scale P src many hp hq)
  have countErr : E ≤ E/G*((M:ℝ)/A.modulus*ρ) := by
    calc
      E = E/G*G := (div_mul_cancel₀ _ gp.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left scale (div_nonneg epos gp.le)
  have meanErr : E/(J:ℝ) ≤ E/R*ρ := by
    apply (div_le_iff₀ (by exact_mod_cast jp)).mpr
    calc
      E = E/R*R := (div_mul_cancel₀ _ rp.ne').symm
      _ ≤ E/R*(ρ*J) := mul_le_mul_of_nonneg_left rBound (div_nonneg epos rp.le)
      _ = _ := by ring
  have cof : ((k/A.modulus:ℕ):ℤ) ∈ assignedCofactors P M (.ordinary ps) A := mem_image_of_mem _ src
  have pr := (assignedCofactors_properties P M _ _ cof).2.2
  constructor
  · have count := matchingTargets_density K z M pr
    change (M:ℝ)/A.modulus*ρ-E ≤ _ at count
    dsimp only [y]
    linarith
  · exact assigned_target_mean_errors P src ⟨p,hp⟩ z W J jp le_rfl (E/G) (E/R) B
      (div_nonneg epos rp.le) ((div_lt_one gp).mpr eg) bp mass countErr meanErr

/-- Combine the normalized source and signed target estimates with a rational
payment witness. All quantities in the bill comparison are rational. -/
theorem ordinary_transfer_of_raceCheck (P : Profile) {M k : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A) (z : ℤ) (W : ℕ)
    (l u g μ moment y pay price : ℚ) (witness : RaceWitness)
    (hl : 0 < (l:ℝ)) (hu : 0 < (u:ℝ)) (hg : 0 ≤ (g:ℝ)) (hm : 0 ≤ (μ:ℝ))
    (hf : 0 ≤ (pay:ℝ)) (hp : 0 ≤ (price:ℝ)) (hmo : 0 ≤ (moment:ℝ))
    (terminal : (l:ℝ) ≤ sourceWeight P k (ps.getLastD 0))
    (gap : (g:ℝ) ≤ (ps.map (sourceWeight P k)).sum - 1)
    (numeric : u*moment ≤ price*pay*y) :
    let K : Choice × CarrierLabel := (.ordinary ps,A)
    let ρ := ∏ p ∈ A.members, (1-1/(p:ℝ))
    raceCheck (companions K).card l g μ pay witness = true →
    (∑ n ∈ assignedSources P M K.1 K.2, (P.score n-coefficient)/(u:ℝ)) /
      (((M/A.modulus:ℕ):ℝ)*ρ) ≤ (moment:ℝ) →
    (M:ℝ)/A.modulus*ρ*(y:ℝ) ≤ (matchingTargets K z M).card →
    (∑ x ∈ matchingTargets K z M, raceExterior P K W x) ≤ (matchingTargets K z M).card*(μ:ℝ) →
    (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M K.1 K.2 then
      max (P.score x-coefficient) 0 else 0) ≤
        ∑ x ∈ interval z M, keyPayment P K ⟨.race l,W,price⟩ x := by
  classical
  intro K ρ ok fee count mean
  have cof : ((k/A.modulus:ℕ):ℤ) ∈ assignedCofactors P M (.ordinary ps) A := mem_image_of_mem _ src
  have prop := assignedCofactors_properties P M _ _ cof
  have positive : 0 < M/A.modulus := by have h := mem_Ioc.mp prop.1; omega
  have density : 0 < ρ := prod_pos (fun p hp => sub_pos.mpr ((div_lt_one
    (by exact_mod_cast (prop.2.2 p hp).pos)).mpr (by exact_mod_cast (prop.2.2 p hp).one_lt)))
  have raw := (div_le_iff₀ (mul_pos (by exact_mod_cast positive) density)).mp fee
  rw [← sum_div,div_le_iff₀ hu] at raw
  have size : ((M/A.modulus:ℕ):ℝ) ≤ (M:ℝ)/A.modulus :=
    (le_div_iff₀ (by exact_mod_cast A.modulus_pos prop.2.2)).mpr (by exact_mod_cast Nat.div_mul_le_self M A.modulus)
  have cost : (u:ℝ)*moment ≤ (price:ℝ)*pay*y := by exact_mod_cast numeric
  let T := (M:ℝ)/A.modulus*ρ
  have tnn : 0 ≤ T := mul_nonneg (by positivity) density.le
  have amount := (mul_le_mul_of_nonneg_left cost tnn).trans_eq
    (show T*((price:ℝ)*pay*y) = (T*y)*((price:ℝ)*pay) by ring)
  have paid := amount.trans (mul_le_mul_of_nonneg_right count (mul_nonneg hp hf))
  apply le_trans _ (raceCheck_sound P K z M W l g μ pay hl hg hm price hp witness ok mean ?_)
  · rw [assigned_interval_fee]
    calc
      _ = ∑ n ∈ assignedSources P M K.1 K.2, (P.score n-coefficient) := by
        apply sum_congr rfl
        intro n hn
        exact max_eq_left (sub_nonneg.mpr (mem_filter.mp hn).2.1.le)
      _ ≤ _ := raw
      _ ≤ (moment:ℝ)*(T)*(u:ℝ) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right size density.le) hmo) hu.le
      _ = T*((u:ℝ)*moment) := by ring
      _ ≤ _ := paid
      _ = _ := by ring
  · intro x hx
    exact (min_le_min terminal (add_le_add_right gap _)).trans
      (ordinary_target_increment P src (mem_filter.mp hx).2 W)

end Erdos708W1.LowMass
