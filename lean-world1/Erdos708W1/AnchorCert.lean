import Erdos708W1.AnchorRacePayment
import Erdos708W1.AnchorCells

namespace Erdos708W1.FiniteGeometry
open LowMass Carrier Finset

/-- The geometric price occupies limb zero. Fixed races use their positive
companion count as the limb index. -/
def anchorLimb (packed index : ℕ) : ℚ :=
  ((packed / 4294967296^index % 4294967296 : ℕ) : ℚ)/1000000000

inductive AnchorMarkov where
  | fixed (scale : ℚ)
  | band (base alpha : ℚ)

def AnchorMarkov.rule : AnchorMarkov → ℝ → PaymentRule
  | .fixed l, _ => .race l
  | .band b α, d => .band b d α

def AnchorMarkov.factor : AnchorMarkov → ℕ → ℚ
  | .fixed _, _ => 1
  | .band _ α, n => α^n

def AnchorMarkov.index : AnchorMarkov → ℕ → ℕ
  | .fixed _, n => n
  | .band _ _, _ => 0

def checkAnchorMarkov (w : AnchorMarkov) (n packed : ℕ) (lo g μ T peak fee y : ℚ) : Bool :=
  decide (0 < n ∧ 0 < lo ∧ 0 < g ∧ 0 ≤ μ ∧ μ < T ∧ 0 < peak ∧
    fee ≤ anchorLimb packed (w.index n)*w.factor n*((1-μ/T)/peak)*y) &&
  match w with
  | .fixed l => decide (0 < l ∧ fixedRacePeak n l T ≤ peak*lo ∧
      (g < lo → 1 ≤ peak*g ∧ 1 ≤ peak*lo*rationalRace n l lo))
  | .band b α => decide (0 < b ∧ 0 < α ∧ α < 1 ∧
      (g < lo → powerUpper (1/(1-α)) (lo/b) ≤ peak*lo ∧ 1 ≤ peak*g)) &&
      bandGridCheck (1/(1-α)) b T lo peak

/-- Transfer a source charge bounded by scale times fee using the price in
the selected limb and the actual signed target count and mean. -/
theorem checkAnchorMarkov_sound (P : Profile) (key : Choice × CarrierLabel) (z : ℤ) (M W packed : ℕ)
    (w : AnchorMarkov) (lo g μ T peak fee y : ℚ) (d scale : ℝ) (hd : 0 ≤ d) (hs : 0 ≤ scale)
    (ok : checkAnchorMarkov w (companions key).card packed lo g μ T peak fee y = true)
    (count : scale*(y:ℝ) ≤ (matchingTargets key z M).card)
    (mean : ∑ x ∈ matchingTargets key z M, raceExterior P key W x ≤ (matchingTargets key z M).card*(μ:ℝ))
    (inc : ∀ x ∈ matchingTargets key z M, min (lo:ℝ) ((g:ℝ)+raceExterior P key W x) ≤
      primeIncrement P x key.2.terminal) :
    let price := anchorLimb packed (w.index (companions key).card)
    scale*(fee:ℝ) ≤ ∑ x ∈ interval z M, keyPayment P key ⟨w.rule d,W,price⟩ x := by
  intro price
  simp only [checkAnchorMarkov,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨base,checked⟩ := ok
  obtain ⟨_,hl,hg,hm,ht,pc,num⟩ := base
  have tp := hm.trans_lt ht
  have hp : 0 ≤ (price:ℝ) := by dsimp [price,anchorLimb]; positivity
  let n := (companions key).card
  let unit := (1-(μ:ℝ)/T)/(peak:ℝ)
  have nn : 0 ≤ unit := by
    apply div_nonneg (sub_nonneg.mpr ((div_le_one (by exact_mod_cast tp)).mpr (by exact_mod_cast ht.le)))
      (by exact_mod_cast pc.le)
  have reduce (hf : 0 ≤ (w.factor n:ℝ)) :
      scale*(fee:ℝ) ≤ (price:ℝ)*(w.factor n:ℝ)*((matchingTargets key z M).card*unit) := by
    have bill : (fee:ℝ) ≤ (price:ℝ)*(w.factor n:ℝ)*unit*(y:ℝ) := by
      dsimp only [unit,price,n]
      exact_mod_cast num
    calc
      _ ≤ scale*((price:ℝ)*(w.factor n:ℝ)*unit*y) := mul_le_mul_of_nonneg_left bill hs
      _ = (scale*y)*((price:ℝ)*(w.factor n:ℝ)*unit) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right count (mul_nonneg (mul_nonneg hp hf) nn)).trans_eq (by ring)
  cases w with
  | fixed l =>
    obtain ⟨lp,cap,early⟩ := of_decide_eq_true checked
    have bound := reduce (by simp [AnchorMarkov.factor])
    simp only [AnchorMarkov.factor,Rat.cast_one,mul_one] at bound
    exact bound.trans (fixed_anchor_race_payment P key z M W l T lo g peak μ price lp tp hl hg pc hp
      mean inc cap early)
  | band b α =>
    simp only [Bool.and_eq_true] at checked
    obtain ⟨params,grid⟩ := checked
    obtain ⟨bp,ap,a1,early⟩ := of_decide_eq_true params
    have bound := reduce (by simp only [AnchorMarkov.factor,Rat.cast_pow]; positivity)
    simp only [AnchorMarkov.factor,Rat.cast_pow] at bound
    exact bound.trans (band_grid_payment P key z M W bp tp hl hg pc ap a1 hd hp mean inc grid early)



theorem factorial_reserve_le (C : Finset ℕ) (j : ℕ) : (j+1).factorial ≤ outsideProduct C j := by
  obtain ⟨S,card,_,pr,eqn⟩ := outsideProduct_attained C j
  have bound := (exchangeBound_lower 0 j).trans
    (by simpa using outsideProduct_exchange ∅ j (by simp) :
      exchangeBound 0 j ≤ (outsideProduct ∅ j:ℝ))
  have first : (j+1).factorial ≤ outsideProduct ∅ j := by exact_mod_cast (by simpa using bound :
    ((j+1).factorial:ℝ) ≤ (outsideProduct ∅ j:ℝ))
  have next := outsideProduct_le (C := ∅) (by simp) pr
  rw [card,eqn] at next
  exact first.trans next

/-- The fixed-count race uses the same factorial reserve across its bands.
This specializes both signed discrepancies at that common cutoff. -/
theorem fixed_factorial_target (P : Profile) {key : Choice × CarrierLabel} {k M j : ℕ}
    (src : k ∈ assignedSources P M key.1 key.2) (non : key.2.members.Nonempty)
    (many : j ≤ ((k/key.2.modulus).primeFactors \ key.2.members).card)
    (z : ℤ) (B : ℝ) (bp : 0 ≤ B) (mass : ∑ p ∈ P.primes \ key.2.members, baseMass P p ≤ B) :
    let R := (j+1).factorial
    let W := M/(key.2.modulus*R)
    let ρ := ∏ p ∈ key.2.members, (1-1/(p:ℝ))
    let ε := (2:ℝ)^key.2.members.card*((key.2.members.card:ℝ)+1)/R
    ε < 1 → (M:ℝ)/key.2.modulus*ρ*(1-ε) ≤ (matchingTargets key z M).card ∧
      (∑ x ∈ matchingTargets key z M, raceExterior P key W x) ≤
        (matchingTargets key z M).card*(B*(1+ε)/(1-ε)) := by
  classical
  intro R W ρ ε small
  have cof : ((k/key.2.modulus:ℕ):ℤ) ∈ assignedCofactors P M key.1 key.2 := mem_image_of_mem _ src
  have pr := (assignedCofactors_properties _ _ _ _ cof).2.2
  have ρp : 0 < ρ := prod_pos fun p hp => sub_pos.mpr
    ((div_lt_one (by exact_mod_cast (pr p hp).pos)).mpr (by exact_mod_cast (pr p hp).one_lt))
  have rp : 0 < R := Nat.factorial_pos _
  have rm := (factorial_reserve_le key.2.members j).trans
    (assigned_reserve P key.1 key.2 cof (by simpa using many)).1
  have t : (R:ℝ) ≤ (M:ℝ)/key.2.modulus := by
    apply (le_div_iff₀ (by exact_mod_cast key.2.modulus_pos pr)).mpr
    exact_mod_cast (Nat.le_div_iff_mul_le (key.2.modulus_pos pr)).mp rm
  have den := (div_le_iff₀ ρp).mp (carrier_density_loss _ pr)
  have en : 0 ≤ ε := by dsimp only [ε]; positivity
  have err : (2:ℝ)^key.2.members.card/R ≤ ε*ρ := by
    dsimp only [ε]
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right (by exact_mod_cast rp),mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left den (by positivity : 0 ≤ (2:ℝ)^key.2.members.card)
  have countErr := ((div_le_iff₀ (by exact_mod_cast rp)).mp err).trans
    (mul_le_mul_of_nonneg_left t (mul_nonneg en ρp.le))
  rw [mul_assoc,mul_comm ρ] at countErr
  refine ⟨?_,assigned_target_mean P src non z W R rp le_rfl ε B en small bp mass countErr err⟩
  have raw := matchingTargets_density key z M pr
  change (M:ℝ)/key.2.modulus*ρ-_ ≤ _ at raw
  linarith



def fixedScale (s : TailArithmetic.AnchorRow) (n : ℕ) : ℚ :=
  if n ≤ 5 then s.tau else min s.tau (Tail.anchorE s/((n:ℚ)-1))

theorem anchor_fixed_reserve (P : Profile) {M k pivot : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor pivot ps) A) (s : TailArithmetic.AnchorRow)
    (hs : s ∈ TailArithmetic.anchor) (plo : (s.lo:ℝ) < sourceWeight P k pivot)
    (phi : sourceWeight P k pivot ≤ (s.hi:ℝ)) :
    let n := ps.toFinset.card
    let j := ⌊Tail.anchorD s/fixedScale s n⌋₊
    A.members.card = n+1 ∧ j+1 ≤ ((k/A.modulus).primeFactors \ A.members).card := by
  classical
  intro n j
  obtain ⟨t,ht,tl,tu,dp,r,b,_,order,_,_,many⟩ := assigned_anchor_source P src
  obtain rfl := anchor_row_unique hs ht plo phi tl tu
  obtain ⟨_,_,_,_,r',bases,ord,_,labels⟩ := assigned_anchor_row P src
  have perm : (powerOrder k.primeFactors k).reverse.Perm k.primeFactors.toList :=
    (List.reverse_perm _).trans (List.mergeSort_perm _ _)
  rw [ord] at perm
  have nd := List.nodup_cons.mp (perm.nodup_iff.mpr k.primeFactors.nodup_toList)
  have outside : pivot ∉ ps.toFinset := fun h => nd.1 (List.mem_cons_of_mem _
    (weightOrder_subset P k bases (firstCross_subset _ _ _ (labels ▸ List.mem_toFinset.mp h))))
  have memEq := congrArg CarrierLabel.members (mem_filter.mp src).2.2.2
  change A.members = insert pivot ps.toFinset at memEq
  refine ⟨by simp [memEq,outside,n],?_⟩
  let d := min (sourceWeight P k (ps.getLastD 0)) (s.tau:ℝ)
  have cnt := anchor_companion_count P src ord labels dp (min_le_left ..) s plo.le
  have cap : d ≤ (fixedScale s n:ℝ) := by
    unfold fixedScale
    split
    · exact min_le_right .. 
    next hn =>
      rw [Rat.cast_min]
      apply le_min (min_le_right ..)
      push_cast
      have big : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      apply (le_div_iff₀ (sub_pos.mpr big)).mpr
      have raw := (le_div_iff₀ dp).mp (show (n:ℝ)-1 ≤ (Tail.anchorE s:ℝ)/d by linarith)
      linarith
  have table : TailArithmetic.anchor.all (fun a => decide (0 ≤ Tail.anchorD a)) := by decide +kernel
  have nn : 0 ≤ (Tail.anchorD s:ℝ) := by exact_mod_cast of_decide_eq_true (List.all_eq_true.mp table s hs)
  have cmp := Nat.floor_mono (div_le_div_of_nonneg_left nn dp cap)
  have idx : j ≤ ⌊(Tail.anchorD s:ℝ)/d⌋₊ := by
    dsimp only [j]
    rw [← Rat.cast_div,← Int.floor_toNat, Rat.floor_cast, Int.floor_toNat] at cmp
    exact cmp
  exact (Nat.succ_le_succ idx).trans many

/-- Unscale the moment at the actual terminal weight. Since r is positive,
d*(H/d)^r is largest at the lower endpoint of the rectangle. -/
theorem anchor_class_fee_of_moment (P : Profile) {key : Choice × CarrierLabel} {k M : ℕ}
    (src : k ∈ assignedSources P M key.1 key.2) {l d H F : ℝ} {r : ℕ}
    (lp : 0 < l) (ld : l ≤ d) (hp : 0 ≤ H) (fp : 0 ≤ F) (rp : 0 < r) :
    let ρ := ∏ p ∈ key.2.members, (1-1/(p:ℝ))
    (∑ n ∈ assignedSources P M key.1 key.2, (P.score n-coefficient)/d) /
        (((M/key.2.modulus:ℕ):ℝ)*ρ) ≤ (H/d)^r * F →
    (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M key.1 key.2 then
      max (P.score x-coefficient) 0 else 0) ≤
        (M:ℝ)/key.2.modulus*ρ * (l*(H/l)^r*F) := by
  classical
  intro ρ moment
  have dp := lp.trans_le ld
  have cof : ((k/key.2.modulus:ℕ):ℤ) ∈ assignedCofactors P M key.1 key.2 := mem_image_of_mem _ src
  have prop := assignedCofactors_properties _ _ _ _ cof
  have positive : 0 < M/key.2.modulus := by have h := mem_Ioc.mp prop.1; omega
  have dens : 0 < ρ := prod_pos fun p hp => sub_pos.mpr ((div_lt_one
    (by exact_mod_cast (prop.2.2 p hp).pos)).mpr (by exact_mod_cast (prop.2.2 p hp).one_lt))
  have raw := (div_le_iff₀ (mul_pos (by exact_mod_cast positive) dens)).mp moment
  rw [← sum_div,div_le_iff₀ dp] at raw
  have size : ((M/key.2.modulus:ℕ):ℝ) ≤ (M:ℝ)/key.2.modulus :=
    (le_div_iff₀ (by exact_mod_cast key.2.modulus_pos prop.2.2)).mpr
      (by exact_mod_cast Nat.div_mul_le_self M key.2.modulus)
  have compare : d*(H/d)^r ≤ l*(H/l)^r := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero rp.ne'
    rw [pow_succ,pow_succ]
    calc
      _ = H*(H/d)^i := by field_simp; ring
      _ ≤ H*(H/l)^i := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg hp dp.le) (div_le_div_of_nonneg_left hp lp ld) _) hp
      _ = _ := by field_simp; ring
  rw [assigned_interval_fee]
  calc
    _ = ∑ n ∈ assignedSources P M key.1 key.2, (P.score n-coefficient) :=
      sum_congr rfl fun n hn => max_eq_left (sub_nonneg.mpr (mem_filter.mp hn).2.1.le)
    _ ≤ _ := raw
    _ = (((M/key.2.modulus:ℕ):ℝ)*ρ)*(d*(H/d)^r*F) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right size dens.le)
      (mul_le_mul_of_nonneg_right compare fp)
      (mul_nonneg (mul_nonneg dp.le (pow_nonneg (div_nonneg hp dp.le) _)) fp)
      (mul_nonneg (by positivity) dens.le)


/-- Both anchor cell shapes pay this source fee. The moment order and
extremizer can now be compared with rational arithmetic at the row bounds. -/
theorem anchor_cell_source_fee (P : Profile) {M k pivot : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor pivot ps) A) (s : TailArithmetic.AnchorRow)
    (hs : s ∈ TailArithmetic.anchor) (plo : (s.lo:ℝ) < sourceWeight P k pivot)
    (phi : sourceWeight P k pivot ≤ (s.hi:ℝ)) {l u f : ℝ} (lp : 0 < l)
    (low : P.reciprocalMass < (H:ℝ)) (r : ℕ) (hr : 2 ≤ r) :
    let θ := sourceWeight P k (ps.getLastD 0)
    let d := min θ (s.tau:ℝ)
    let a := if (s.tau:ℝ) < θ then (Tail.anchorD s:ℝ)/(s.tau:ℝ)
      else (Tail.anchorD s:ℝ)/u+1-f
    let m := ⌊a⌋₊+1
    let v := ⌊r*a/((r:ℝ)-1)⌋₊
    let ρ := ∏ p ∈ A.members, (1-1/(p:ℝ))
    l ≤ d → 0 ≤ a → r ≤ m →
    (θ ≤ (s.tau:ℝ) → θ ≤ u ∧ sourceWeight P k pivot +
      (ps.map (sourceWeight P k)).sum-crossingLevel ≤ f*θ) →
    (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M (.anchor pivot ps) A then
      max (P.score x-coefficient) 0 else 0) ≤
      ((M:ℝ)/A.modulus*ρ)*(l*((H:ℝ)/l)^r*((v-a)/(v.descFactorial r:ℝ)*
        (1+2^(A.members.card-1)*(A.members.card+1)/((m-r+1).factorial:ℝ)))) := by
  classical
  intro θ d a m v ρ ld ha hrm regular
  let D := ((m-r+1).factorial:ℝ)/((A.members.card:ℝ)+1)
  have cof : ((k/A.modulus:ℕ):ℤ) ∈ assignedCofactors P M (.anchor pivot ps) A := mem_image_of_mem _ src
  have pr := (assignedCofactors_properties _ _ _ _ cof).2.2
  have dp : 0 < D := by dsimp [D]; positivity
  have ex : D ≤ ρ*(outsideProduct A.members (m-r):ℝ) :=
    (exchangeBound_lower _ _).trans (outsideProduct_exchange _ _ pr)
  have mass : ∑ i ∈ P.primes \ A.members, baseMass P i ≤ (H:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun p _ _ => sum_nonneg fun i _ => div_nonneg (P.nonneg p i) (by positivity))).trans low.le
  have va := (source_floor_majorant a ha r hr hrm).2.1
  have estimate := anchor_class_fee_of_moment P (key := (.anchor pivot ps,A)) src lp ld
    (by norm_num [H] : 0 ≤ (H:ℝ))
    (show 0 ≤ (v-a)/(v.descFactorial r:ℝ)*(1+2^(A.members.card-1)/D) by
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr va) (Nat.cast_nonneg _)) (by positivity))
    (by omega : 0 < r)
  have fee : (∑ n ∈ assignedSources P M (.anchor pivot ps) A, (P.score n-coefficient)/d) /
      (((M/A.modulus:ℕ):ℝ)*ρ) ≤ (v-a)*((H:ℝ)/d)^r/(v.descFactorial r:ℝ)*
      (1+2^(A.members.card-1)/D) := by
    by_cases over : (s.tau:ℝ) < θ
    · have raw := overflow_anchor_class_moment P src s hs plo phi over r dp mass
        (by simpa only [a,if_pos over] using ha) hr (by simpa only [m,a,if_pos over] using hrm)
        (by simpa only [m,a,if_pos over] using ex)
      have eqd : d = s.tau := min_eq_right over.le
      have eqa : a = (Tail.anchorD s:ℝ)/s.tau := if_pos over
      rw [← eqa,← eqd] at raw
      apply raw.trans (mul_le_mul_of_nonneg_left (min_le_right ..) ?_)
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr va)
        (pow_nonneg (div_nonneg (by norm_num [H]) (lp.trans_le ld).le) _)) (Nat.cast_nonneg _)
    · have le := le_of_not_gt over
      obtain ⟨cap,frac⟩ := regular le
      have raw := regular_anchor_class_moment P src s hs phi cap frac r dp mass
        (by simpa only [a,if_neg over] using ha) hr (by simpa only [m,a,if_neg over] using hrm)
        (by simpa only [m,a,if_neg over] using ex)
      simpa only [v,a,if_neg over,d,min_eq_left le] using raw
  have out := estimate (by convert fee using 1; ring)
  simpa only [D,div_div_eq_mul_div,ρ] using out

inductive AnchorWitness where
  | mean
  | markov (cutoff peak : ℚ)
  | search


def anchorMeanProb (w : AnchorMarkov) (n : ℕ) (μ : ℚ) : ℚ :=
  match w with
  | .fixed l => rationalRace n l μ
  | .band b α => α^n / powerUpper (1/(1-α)) (μ/b)

theorem fixed_anchor_mean_payment (P : Profile) (key : Choice × CarrierLabel) (z : ℤ) (M W : ℕ)
    {l lo g μ : ℚ} {price : ℝ} (hl : 0 < l) (hlow : 0 ≤ lo) (hg : 0 ≤ g)
    (hm : 0 ≤ μ) (hp : 0 ≤ price)
    (mean : ∑ x ∈ matchingTargets key z M, raceExterior P key W x ≤ (matchingTargets key z M).card*(μ:ℝ))
    (inc : ∀ x ∈ matchingTargets key z M, min (lo:ℝ) ((g:ℝ)+raceExterior P key W x) ≤
      primeIncrement P x key.2.terminal) :
    price*((matchingTargets key z M).card*((min lo g * rationalRace (companions key).card l μ:ℚ):ℝ)) ≤
      ∑ x ∈ interval z M, keyPayment P key ⟨.race l,W,price⟩ x := by
  classical
  let T := matchingTargets key z M
  let I := range (companions key).card
  let r := keyRaceRate (l:ℝ)
  have rp (i : ℕ) : 0 < r i := by dsimp [r,keyRaceRate]; positivity
  have prob := race_mean I r (fun i _ => rp i) T (raceExterior P key W)
    (fun x _ => raceExterior_nonneg ..) (by exact_mod_cast hm : 0 ≤ (μ:ℝ)) mean
  have eqn : (rationalRace (companions key).card l μ:ℝ) = race I r μ := by
    simp [I,r,rationalRace,rationalRate,race,keyRaceRate]
  let δ : ℝ := min (lo:ℝ) (g:ℝ)
  have nn : 0 ≤ δ := le_min (by exact_mod_cast hlow) (by exact_mod_cast hg)
  rw [race_payment_sum]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [Rat.cast_mul,eqn,Rat.cast_min]
  change (T.card:ℝ)*(δ*_) ≤ _
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left prob nn).trans
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left ((min_le_min_left (lo:ℝ)
    (le_add_of_nonneg_right (raceExterior_nonneg P key W x))).trans (inc x hx))
  exact prod_nonneg fun i _ => div_nonneg (rp i).le (add_nonneg (rp i).le (raceExterior_nonneg ..))

theorem band_anchor_mean_prob {b α μ : ℚ} (n : ℕ) (bp : 0 < b) (ap : 0 < α)
    (a1 : α < 1) (hm : 0 ≤ μ) :
    (anchorMeanProb (.band b α) n μ:ℝ) ≤
      (α:ℝ)^n*(1-(α:ℝ))^((μ:ℝ)/(b:ℝ)) := by
  let v := 1/(1-α)
  have vp : 0 < v := one_div_pos.mpr (sub_pos.mpr a1)
  have t := powerUpper_sound vp (div_nonneg hm bp.le)
  have pos : 0 < (v:ℝ)^(((μ/b:ℚ):ℝ)) := Real.rpow_pos_of_pos (by exact_mod_cast vp) _
  have inv := one_div_le_one_div_of_le pos t
  have eqn : ((v:ℝ)^(((μ/b:ℚ):ℝ)))⁻¹ = (1-(α:ℝ))^((μ:ℝ)/(b:ℝ)) := by
    rw [← Real.inv_rpow (by exact_mod_cast vp.le),Rat.cast_div]
    congr 1
    · dsimp [v]; push_cast; simp
    · push_cast; rfl
  simp only [one_div,eqn] at inv
  change (((α^n / powerUpper v (μ/b)):ℚ):ℝ) ≤ _
  rw [Rat.cast_div,Rat.cast_pow,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left inv (pow_nonneg (by exact_mod_cast ap.le : 0 ≤ (α:ℝ)) n)

/-- Reconstruct the source moment and target count correction for one
companion count. A regular rectangle and the overflow share this calculation. -/
def checkAnchorCount (s : TailArithmetic.AnchorRow) (b l u fl fu : ℚ)
    (overflow : Bool) (races packed n : ℕ) (w : AnchorWitness) : Bool := Id.run do
  let D := Tail.anchorD s
  let a := D/u + (if overflow then 0 else 1-fu)
  let r := ⌊(D-TailArithmetic.mass)/u⌋₊+2
  let m := ⌊a⌋₊+1
  let v := ⌊r*a/((r:ℚ)-1)⌋₊
  let inflate := 1 + ((n:ℚ)+2)*2^n / ((m-r+1).factorial:ℚ)
  let fee := l*(TailArithmetic.mass/l)^r*(v-a)/(v.descFactorial r:ℚ)*inflate
  let g := max (TailArithmetic.eta+l*fl) (s.lo+n*l-1)
  let fixed := decide (n ≤ races)
  let validScale := fixedScale s n
  let err := if fixed then (2:ℚ)^(n+1)*(n+2)/((⌊D/validScale⌋₊+1).factorial:ℚ)
    else Tail.anchorErr s
  let μ := TailArithmetic.conditional err
  let rule := if fixed then AnchorMarkov.fixed l else AnchorMarkov.band b s.alpha
  let price := anchorLimb packed (rule.index n)
  let y := 1-err
  let params := decide (0 < l ∧ l ≤ u ∧ 0 < validScale ∧ 0 ≤ a ∧ r ≤ m ∧ r ≤ v ∧ a < v ∧
    0 < b ∧ 0 < s.lo ∧ 0 < g ∧ 0 < s.alpha ∧ s.alpha < 1 ∧ 0 ≤ err ∧ err < 1)
  let prob := anchorMeanProb rule n μ
  let meanOK := decide (fee ≤ price*min s.lo g*prob*y)
  let markov := fun T peak => checkAnchorMarkov rule n packed s.lo g μ T peak fee y
  return params && match w with
    | .mean => meanOK
    | .markov T peak => markov T peak
    | .search => meanOK || (if fixed then
        ([5/4,3/2,2,5/2,3,4] : List ℚ).any fun mult =>
          let T := mult*μ
          let early := if g < s.lo then max (1/g) (1/(s.lo*rationalRace n l s.lo)) else 0
          markov T (max early (fixedRacePeak n l T / s.lo))
      else ([2,3,4,6,8,10,12] : List ℚ).any fun step =>
        let T := μ+b*step
        let inv := 1/(1-s.alpha)
        let early := if g < s.lo then max (1/g) (powerUpper inv (s.lo/b)/s.lo) else 0
        let peak := (List.range ⌈8*T/b⌉₊).foldl (fun high i =>
          let left := (i:ℚ)*b/8
          max high ((1-left/T)*powerUpper inv ((left+b/8)/b)/s.lo)) early
        markov T peak)

def checkAnchorBox (s : TailArithmetic.AnchorRow) (band : ℕ) (box : Box) (races packed : ℕ)
    (w : ℕ → AnchorWitness) : Bool :=
  let top := s.tau*(9/10)^band
  let b := top*(9/10)
  let l := b+(top-b)*box.xlo/32
  let u := b+(top-b)*box.xhi/32
  let fl := (box.ylo:ℚ)/8
  let fu := (box.yhi:ℚ)/8
  let maximum := ⌊(1+TailArithmetic.eta-s.lo)/l+fu⌋₊
  decide (band < s.bands ∧ box.xlo < box.xhi ∧ box.xhi ≤ 32 ∧ box.ylo < box.yhi ∧ box.yhi ≤ 8) &&
    (List.range maximum).all (fun i => checkAnchorCount s b l u fl fu false races packed (i+1) (w (i+1)))

def checkAnchorOverflow (s : TailArithmetic.AnchorRow) (races packed : ℕ) (w : ℕ → AnchorWitness) : Bool :=
  let maximum := 1+⌊(1+TailArithmetic.eta-s.lo)/s.tau⌋₊
  decide (0 < s.tau ∧ s.tau < s.hi) &&
    (List.range maximum).all (fun i =>
      checkAnchorCount s (s.tau*(9/10)) s.tau s.tau 0 1 true races packed (i+1) (w (i+1)))

end Erdos708W1.FiniteGeometry
