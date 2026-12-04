import Erdos708W1.FiniteCells

namespace Erdos708W1.FiniteGeometry
open LowMass Carrier TailArithmetic

/-- Select the stored payment witness for the strip, slice and code of the
assigned ordinary carrier. The two inequalities retain the actual slice. -/
theorem assigned_ordinary_witness (P : Profile) {M k : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A)
    (finite : 1/64 < sourceWeight P k (ps.getLastD 0))
    (cells : FiniteCellSoundness) :
    let primes := (List.range 2048).filter Nat.Prime
    let h := ps.length
    let θ := sourceWeight P k (ps.getLastD 0)
    let S := (ps.map (sourceWeight P k)).sum
    ∃ s ∈ ordinaryStrips h, (s.lo:ℝ) < θ ∧ θ ≤ (s.hi:ℝ) ∧
      ∃ t ∈ s.slices, (sliceTotal h s t.lo:ℝ) ≤ S ∧ S ≤ (sliceTotal h s t.hi:ℝ) ∧
      ∃ row ∈ t.rows, row.code =
        (if h ≤ 3 ∧ ∀ p ∈ A.members, p^(A.exponent p) ≤ 7 then (A.modulus:ℤ)
         else if h ≤ 6 ∧ (1/8:ℚ) ≤ s.lo then -1-(mask (A.members ∩ smallPrimes):ℤ) else 0) ∧
        ∃ sift pay w, checkOrdinaryRow primes h s t row sift pay w = true := by
  intro primes h θ S
  have batch : ordinaryRowsCheck = true := by
    change checkFiniteCells = true at cells
    unfold checkFiniteCells at cells
    split at cells
    · contradiction
    · simp only [Bool.and_eq_true] at cells
      exact cells.1.1.1
  simp only [ordinaryRowsCheck,Bool.and_eq_true,List.all_eq_true] at batch
  obtain ⟨h2,h67,_⟩ := ordinary_finite_domain P src finite
  have sized : ps.length ∈ ordinarySizes := by
    exact List.mem_map.mpr ⟨ps.length-2,List.mem_range.mpr (by omega),by omega⟩
  obtain ⟨s,hs,sl,su,t,ht,tl,tu,r,hr,code⟩ := assigned_ordinary_row P src finite
  refine ⟨s,hs,sl,su,t,ht,?_,?_,r,hr,code,
    ordinaryBatchRow_witness batch.1 (batch.2 _ sized _ hs _ ht _ hr)⟩
  · simpa [sliceTotal,eta,crossingLevel,h,S] using tl
  · simpa [sliceTotal,eta,crossingLevel,h,S] using tu

private theorem checked_positive_count {N n : ℕ} {test : ℕ → Bool}
    (all : (List.range N).all (fun i => test (i+1)) = true) (hn : 0 < n) (bound : n ≤ N) :
    test n = true := by
  have checked := List.all_eq_true.mp all (n-1) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hn] using checked

private theorem anchor_count_pos (P : Profile) {M k pivot : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor pivot ps) A) : 0 < ps.toFinset.card := by
  have cross := (assigned_crossing_minimal P (.anchor pivot ps) A src).1
  by_contra! empty
  have nil : ps = [] := by simpa using Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero empty)
  subst ps
  change crossingLevel < sourceWeight P k pivot + (List.map _ ([] : List ℕ)).sum at cross
  have cap := (sourceWeight_bounds P k pivot).2
  simp only [List.map_nil,List.sum_nil,add_zero] at cross
  norm_num [crossingLevel] at cross
  linarith

/-- Pass from the list traversal to the actual companion count and the gap
used by the payment checker. -/
theorem assigned_box_count (P : Profile) {M k pivot : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor pivot ps) A)
    (s : AnchorRow) (j : ℕ) (box : Box) (races packed : ℕ) (w : ℕ → AnchorWitness)
    (ok : checkAnchorBox s j box races packed w = true)
    (plo : (s.lo:ℝ) ≤ sourceWeight P k pivot) :
    let top := s.tau*(9/10)^j
    let b := top*(9/10)
    let l := b+(top-b)*box.xlo/32
    let u := b+(top-b)*box.xhi/32
    let fl := (box.ylo:ℚ)/8
    let fu := (box.yhi:ℚ)/8
    let θ := sourceWeight P k (ps.getLastD 0)
    let total := sourceWeight P k pivot + (ps.map (sourceWeight P k)).sum
    let n := ps.toFinset.card
    0 < l → (l:ℝ) ≤ θ → (fl:ℝ)*θ ≤ total-crossingLevel → total-crossingLevel ≤ (fu:ℝ)*θ →
    checkAnchorCount s b l u fl fu false races packed n (w n) = true ∧
      (max (eta+l*fl) (s.lo+n*l-1):ℚ) ≤ total-(1:ℝ) := by
  intro top b l u fl fu θ total n lp low bot high
  have bounds := regular_anchor_count_gap P src (by exact_mod_cast lp : 0 < (l:ℝ))
    (by dsimp [fl]; positivity : 0 ≤ (fl:ℝ)) low plo bot high
  have castBound : n ≤ ⌊(1+eta-s.lo)/l+fu⌋₊ := by
    rw [← Int.floor_toNat, ← Rat.floor_cast (α := ℝ), Int.floor_toNat]
    simpa [crossingLevel,eta,n] using bounds.1
  simp only [checkAnchorBox,Bool.and_eq_true] at ok
  refine ⟨checked_positive_count (test := fun n => checkAnchorCount s b l u fl fu false races packed n (w n))
    ok.2 (anchor_count_pos P src) castBound,?_⟩
  exact_mod_cast bounds.2

theorem assigned_overflow_count (P : Profile) {M k pivot : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor pivot ps) A)
    (s : AnchorRow) (races packed : ℕ) (w : ℕ → AnchorWitness)
    (ok : checkAnchorOverflow s races packed w = true)
    (plo : (s.lo:ℝ) ≤ sourceWeight P k pivot)
    (over : (s.tau:ℝ) < sourceWeight P k (ps.getLastD 0)) :
    let n := ps.toFinset.card
    checkAnchorCount s (s.tau*(9/10)) s.tau s.tau 0 1 true races packed n (w n) = true ∧
    (max eta (s.lo+n*s.tau-1):ℚ) ≤
      sourceWeight P k pivot + (ps.map (sourceWeight P k)).sum - (1:ℝ) := by
  intro n
  simp only [checkAnchorOverflow,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,_,_,_,_,_,order,_,labels⟩ := assigned_anchor_row P src
  have pos : 0 < (s.tau:ℝ) := by exact_mod_cast ok.1.1
  have cnt := anchor_companion_count P src order labels pos over.le s plo
  have bound : n ≤ 1+⌊(1+eta-s.lo)/s.tau⌋₊ := by
    have q : (n:ℝ) ≤ ((1+(1+eta-s.lo)/s.tau:ℚ):ℝ) := by
      simpa [n,Tail.anchorE] using cnt
    have rat : (n:ℚ) ≤ 1+(1+eta-s.lo)/s.tau := by exact_mod_cast q
    have e : 0 ≤ (1+eta-s.lo)/s.tau := by
      apply div_nonneg _ ok.1.1.le
      have cap := plo.trans (sourceWeight_bounds P k pivot).2
      have capQ : s.lo ≤ 1 := by exact_mod_cast cap
      unfold eta
      linarith
    have h := Nat.le_floor rat
    rw [add_comm 1, Nat.floor_add_one e, add_comm] at h
    exact h
  refine ⟨checked_positive_count (test := fun m =>
    checkAnchorCount s (s.tau*(9/10)) s.tau s.tau 0 1 true races packed m (w m))
    ok.2 (anchor_count_pos P src) bound,?_⟩
  obtain ⟨_,_,_,positive,upper,_⟩ := assigned_anchor_cell P src
  have gap := (regular_anchor_count_gap P src pos (le_refl (0:ℝ)) over.le plo
    (by simpa using positive.le) (by simpa using upper : _ ≤ (1:ℝ)*_)).2
  simpa [n] using gap

/-- Pay the mean witness using the capped exterior in the actual geometric
share and the mean bound on the uncapped exterior. -/
theorem band_anchor_mean_payment (P : Profile) (key : Choice × CarrierLabel) (z : ℤ) (M W : ℕ)
    {b α lo g μ : ℚ} {price d : ℝ} (bp : 0 < b) (ap : 0 < α) (a1 : α < 1)
    (lp : 0 ≤ lo) (gp : 0 ≤ g) (hm : 0 ≤ μ) (hp : 0 ≤ price)
    (mean : ∑ x ∈ matchingTargets key z M, raceExterior P key W x ≤ (matchingTargets key z M).card*(μ:ℝ))
    (inc : ∀ x ∈ matchingTargets key z M, min (lo:ℝ) ((g:ℝ)+raceExterior P key W x) ≤
      primeIncrement P x key.2.terminal) :
    price*((matchingTargets key z M).card*
      ((min lo g * anchorMeanProb (.band b α) (companions key).card μ:ℚ):ℝ)) ≤
      ∑ x ∈ interval z M, keyPayment P key ⟨.band b d α,W,price⟩ x := by
  classical
  let T := matchingTargets key z M
  let Y := fun x => ∑ p ∈ targetExterior P key W x, min (component P x p) d
  let n := (companions key).card
  let δ := min (lo:ℝ) (g:ℝ)
  have non : 0 ≤ δ := le_min (by exact_mod_cast lp) (by exact_mod_cast gp)
  have prob := band_anchor_mean_prob n bp ap a1 hm
  have bound : ∑ x ∈ T, Y x ≤ T.card*(μ:ℝ) := (Finset.sum_le_sum
    (fun x (_ : x ∈ T) => (Finset.sum_le_sum (fun _ _ => min_le_left ..) : Y x ≤ raceExterior P key W x))).trans mean
  have avg := band_sampling_mean T Y (b := (b:ℝ)) (by exact_mod_cast ap : 0 < (α:ℝ))
    (by exact_mod_cast a1) (by exact_mod_cast bp) bound
  let rate := fun x => (1-(α:ℝ))^(Y x/(b:ℝ))
  have pos (x) : 0 ≤ rate x := Real.rpow_nonneg (sub_nonneg.mpr (by exact_mod_cast a1.le)) _
  have factor : 0 ≤ price*(α:ℝ)^n := mul_nonneg hp (pow_nonneg (by exact_mod_cast ap.le) n)
  have unit : ∀ x ∈ T, δ ≤ primeIncrement P x key.2.terminal := fun x hx =>
    (min_le_min_left _ (le_add_of_nonneg_right (raceExterior_nonneg P key W x))).trans (inc x hx)
  rw [Rat.cast_mul,Rat.cast_min]
  calc
    _ ≤ price*(T.card*(δ*((α:ℝ)^n*(1-(α:ℝ))^((μ:ℝ)/(b:ℝ))))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left prob non) (Nat.cast_nonneg _)) hp
    _ = (price*(α:ℝ)^n*δ)*(T.card*(1-(α:ℝ))^((μ:ℝ)/(b:ℝ))) := by ring
    _ ≤ (price*(α:ℝ)^n*δ)*∑ x ∈ T, rate x :=
      mul_le_mul_of_nonneg_left avg (mul_nonneg factor non)
    _ ≤ ∑ x ∈ T, price*(α:ℝ)^n*rate x*primeIncrement P x key.2.terminal := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x hx
      rw [mul_right_comm (price*(α:ℝ)^n) δ]
      exact mul_le_mul_of_nonneg_left (unit x hx) (mul_nonneg factor (pos x))
    _ = _ := by
      dsimp only [T,matchingTargets]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hit : exactClass key.2.members key.2.exponent x = 1 <;>
        simp [keyPayment,keyShare,rate,Y,n,hit,mul_assoc]

/-- At the fixed-count limb, both target inequalities use the factorial
window of the same carrier and the rational correction from the checker. -/
theorem assigned_fixed_anchor_targets (P : Profile) {M k pivot : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor pivot ps) A) (s : AnchorRow) (hs : s ∈ anchor)
    (plo : (s.lo:ℝ) < sourceWeight P k pivot) (phi : sourceWeight P k pivot ≤ (s.hi:ℝ))
    (low : P.reciprocalMass < (H:ℝ)) (z : ℤ) :
    let K : Choice × CarrierLabel := (.anchor pivot ps,A)
    let n := ps.toFinset.card
    let j := ⌊Tail.anchorD s/fixedScale s n⌋₊
    let W := M/(A.modulus*(j+1).factorial)
    let e := (2:ℚ)^(n+1)*(n+2)/((j+1).factorial:ℚ)
    let scale := (M:ℝ)/A.modulus*(∏ p ∈ A.members, (1-1/(p:ℝ)))
    e < 1 → scale*((1-e:ℚ):ℝ) ≤ (matchingTargets K z M).card ∧
      ∑ x ∈ matchingTargets K z M, raceExterior P K W x ≤ (matchingTargets K z M).card*(conditional e:ℝ) := by
  intro K n j W e scale small
  obtain ⟨card,many⟩ := anchor_fixed_reserve P src s hs plo phi
  change A.members.card = n+1 at card
  have non := Finset.card_pos.mp (show 0 < A.members.card by omega)
  have ext : ∑ p ∈ P.primes \ A.members, baseMass P p ≤ (H:ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun p _ _ => Finset.sum_nonneg fun i _ => div_nonneg (P.nonneg p i) (by positivity))).trans low.le
  have err : (2:ℝ)^A.members.card*((A.members.card:ℝ)+1)/(j+1).factorial = (e:ℝ) := by
    simp [e,card,Nat.cast_add]
    ring
  have result := fixed_factorial_target P (key := K) (j := j) src non (Nat.le_of_succ_le many)
    z H (by norm_num [H]) ext (err.trans_lt (by exact_mod_cast small))
  change scale*(1-_) ≤ _ ∧ _ ≤ _ at result
  rw [err] at result
  simpa only [Rat.cast_sub,Rat.cast_one,conditional,Rat.cast_div,Rat.cast_mul,Rat.cast_add,H,mass]
    using result

/-- Rational source fee for both geometries, with the natural floors taken
before casting. The flag records whether the terminal exceeds tau. -/
theorem assigned_anchor_rational_fee (P : Profile) {M k pivot : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor pivot ps) A) (s : AnchorRow) (hs : s ∈ anchor)
    (plo : (s.lo:ℝ) < sourceWeight P k pivot) (phi : sourceWeight P k pivot ≤ (s.hi:ℝ))
    (low : P.reciprocalMass < (H:ℝ)) (l u fu : ℚ) (overflow : Bool) (lp : 0 < l) :
    let θ := sourceWeight P k (ps.getLastD 0)
    let total := sourceWeight P k pivot + (ps.map (sourceWeight P k)).sum
    let a := Tail.anchorD s/u + (if overflow then 0 else 1-fu)
    let r := ⌊(Tail.anchorD s-mass)/u⌋₊+2
    let m := ⌊a⌋₊+1
    let v := ⌊r*a/((r:ℚ)-1)⌋₊
    let n := ps.toFinset.card
    let fee := l*(mass/l)^r*(v-a)/(v.descFactorial r:ℚ)*
      (1+((n:ℚ)+2)*2^n/((m-r+1).factorial:ℚ))
    (overflow = true ↔ (s.tau:ℝ) < θ) → (overflow = true → u = s.tau) →
    (l:ℝ) ≤ min θ (s.tau:ℝ) → 0 ≤ a → r ≤ m →
    (θ ≤ (s.tau:ℝ) → θ ≤ (u:ℝ) ∧ total-crossingLevel ≤ (fu:ℝ)*θ) →
    (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M (.anchor pivot ps) A then
      max (P.score x-coefficient) 0 else 0) ≤
      (M:ℝ)/A.modulus*(∏ p ∈ A.members, (1-1/(p:ℝ)))*(fee:ℝ) := by
  intro θ total a r m v n fee flag tau ld ha rm reg
  have realA : (if (s.tau:ℝ) < θ then (Tail.anchorD s:ℝ)/(s.tau:ℝ)
      else (Tail.anchorD s:ℝ)/(u:ℝ)+1-(fu:ℝ)) = (a:ℝ) := by
    cases overflow with
    | true => simp [a,flag.mp rfl,tau rfl]
    | false =>
      have le : ¬ (s.tau:ℝ) < θ := fun h => Bool.noConfusion (flag.mpr h)
      simp [a,le]
      ring
  have floorQ (q : ℚ) : ⌊(q:ℝ)⌋₊ = ⌊q⌋₊ := by
    simp only [← Int.floor_toNat,Rat.floor_cast]
  have realV : ⌊(r:ℝ)*(a:ℝ)/((r:ℝ)-1)⌋₊ = v := by
    simpa [v] using floorQ ((r:ℚ)*a/((r:ℚ)-1))
  have card := (anchor_fixed_reserve P src s hs plo phi).1
  change A.members.card = n+1 at card
  have feeBound := anchor_cell_source_fee P src s hs plo phi (l := (l:ℝ)) (u := (u:ℝ)) (f := (fu:ℝ))
    (by exact_mod_cast lp) low r (by dsimp [r]; omega)
  change (l:ℝ) ≤ min θ _ → 0 ≤ (if (s.tau:ℝ) < θ then _ else _) → _ at feeBound
  dsimp only [θ] at realA feeBound
  simp only [realA, floorQ,realV, show ⌊a⌋₊+1 = m from rfl] at feeBound
  apply (feeBound ld (by exact_mod_cast ha) rm reg).trans_eq
  congr 1
  simp only [fee,card,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Rat.cast_mul,Rat.cast_div,
    Rat.cast_pow,Rat.cast_sub,Rat.cast_add,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one]
  change _ = (l:ℝ)*((H:ℝ)/l)^r*((v:ℝ)-a)/(v.descFactorial r:ℝ)*
    (1+((n:ℝ)+2)*2^n/((m-r+1).factorial:ℝ))
  ring

theorem assigned_band_anchor_targets (P : Profile) {M k pivot : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor pivot ps) A) (s : AnchorRow) (hs : s ∈ anchor)
    (plo : (s.lo:ℝ) < sourceWeight P k pivot) (phi : sourceWeight P k pivot ≤ (s.hi:ℝ))
    (low : P.reciprocalMass < (H:ℝ)) (z : ℤ) :
    let K : Choice × CarrierLabel := (.anchor pivot ps,A)
    let d := min (sourceWeight P k (ps.getLastD 0)) (s.tau:ℝ)
    let j := ⌊(Tail.anchorD s:ℝ)/d⌋₊
    let W := M/(A.modulus*outsideProduct A.members j)
    let e := Tail.anchorErr s
    let scale := (M:ℝ)/A.modulus*(∏ p ∈ A.members, (1-1/(p:ℝ)))
    e < 1 → scale*((1-e:ℚ):ℝ) ≤ (matchingTargets K z M).card ∧
      ∑ x ∈ matchingTargets K z M, raceExterior P K W x ≤ (matchingTargets K z M).card*(conditional e:ℝ) := by
  intro K d j W e scale small
  obtain ⟨t,ht,lt,ut,dp,r,bs,_,_,_,_,many⟩ := assigned_anchor_source P src
  obtain rfl := anchor_row_unique hs ht plo phi lt ut
  obtain ⟨_,_,_,_,_,_,order,_,labels⟩ := assigned_anchor_row P src
  have cnt := anchor_companion_count P src order labels dp (min_le_left ..) s plo.le
  obtain ⟨o,shift,gap,err⟩ := anchor_reserve_parameters s hs dp (min_le_right ..) cnt
  have card := (anchor_fixed_reserve P src s hs plo phi).1
  have non := anchor_count_pos P src
  have ext : ∑ p ∈ P.primes \ A.members, baseMass P p ≤ (H:ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun p _ _ => Finset.sum_nonneg fun i _ => div_nonneg (P.nonneg p i) (by positivity))).trans low.le
  have bound := assigned_tail_target_mean P (K := K) src z j o (by change 2 ≤ A.members.card; omega)
    shift (card ▸ gap) (Nat.le_of_succ_le many) W le_rfl e H err
    (by exact_mod_cast small) (by norm_num [H]) ext
  simpa only [Rat.cast_sub,Rat.cast_one,conditional,Rat.cast_div,Rat.cast_mul,Rat.cast_add,H,mass]
    using bound

theorem assigned_anchor_count_payment (P : Profile) {M k pivot : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor pivot ps) A) (s : AnchorRow) (hs : s ∈ anchor)
    (plo : (s.lo:ℝ) < sourceWeight P k pivot) (phi : sourceWeight P k pivot ≤ (s.hi:ℝ))
    (low : P.reciprocalMass < (H:ℝ)) (z : ℤ) (b l u fl fu : ℚ)
    (overflow : Bool) (races packed : ℕ) (w : AnchorWitness)
    (ok : checkAnchorCount s b l u fl fu overflow races packed ps.toFinset.card w = true) :
    let K : Choice × CarrierLabel := (.anchor pivot ps,A)
    let n := ps.toFinset.card
    let θ := sourceWeight P k (ps.getLastD 0)
    let d := min θ (s.tau:ℝ)
    let total := sourceWeight P k pivot + (ps.map (sourceWeight P k)).sum
    let fixed := decide (n ≤ races)
    let rule := if fixed then AnchorMarkov.fixed l else AnchorMarkov.band b s.alpha
    let R := if fixed then (⌊Tail.anchorD s/fixedScale s n⌋₊+1).factorial
      else outsideProduct A.members ⌊(Tail.anchorD s:ℝ)/d⌋₊
    (overflow = true ↔ (s.tau:ℝ) < θ) → (overflow = true → u = s.tau) →
    (l:ℝ) ≤ d → (θ ≤ (s.tau:ℝ) → θ ≤ (u:ℝ) ∧ total-crossingLevel ≤ (fu:ℝ)*θ) →
    (max (eta+l*fl) (s.lo+n*l-1):ℚ) ≤ total-(1:ℝ) →
    (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M K.1 K.2 then
      max (P.score x-coefficient) 0 else 0) ≤
      ∑ x ∈ interval z M, keyPayment P K
        ⟨rule.rule d,M/(A.modulus*R),anchorLimb packed (rule.index n)⟩ x := by
  intro K n θ d total fixed rule R flag tau ld reg gap
  let a := Tail.anchorD s/u+(if overflow then 0 else 1-fu)
  let r := ⌊(Tail.anchorD s-mass)/u⌋₊+2
  let m := ⌊a⌋₊+1
  let v := ⌊r*a/((r:ℚ)-1)⌋₊
  let fee := l*(mass/l)^r*(v-a)/(v.descFactorial r:ℚ)*(1+((n:ℚ)+2)*2^n/((m-r+1).factorial:ℚ))
  let g := max (eta+l*fl) (s.lo+n*l-1)
  let e := if fixed then (2:ℚ)^(n+1)*(n+2)/((⌊Tail.anchorD s/fixedScale s n⌋₊+1).factorial:ℚ)
    else Tail.anchorErr s
  let μ := conditional e
  let price := anchorLimb packed (rule.index n)
  let scale := (M:ℝ)/A.modulus*(∏ p ∈ A.members, (1-1/(p:ℝ)))
  let W := M/(A.modulus*R)
  simp only [checkAnchorCount,Id.run,pure,Bool.and_eq_true] at ok
  obtain ⟨params,search⟩ := ok
  obtain ⟨lp,_,_,ha,rm,_,_,bp,sp,gp,ap,a1,ep,e1⟩ := of_decide_eq_true params
  change 0 ≤ e at ep
  change e < 1 at e1
  have cases : fee ≤ price*min s.lo g*anchorMeanProb rule n μ*(1-e) ∨
      ∃ T peak, checkAnchorMarkov rule n packed s.lo g μ T peak fee (1-e) = true := by
    cases w with
    | mean => exact Or.inl (of_decide_eq_true search)
    | markov T peak => exact Or.inr ⟨T,peak,search⟩
    | search =>
      rcases Bool.or_eq_true_iff.mp search with mean | mk
      · exact Or.inl (of_decide_eq_true mean)
      · split at mk <;> rename_i branch <;> obtain ⟨_,_,ok⟩ := List.any_eq_true.mp mk <;>
          simp only [rule,μ,e,fixed,n,branch,if_true,if_false,decide_eq_true_eq] <;> exact Or.inr ⟨_,_,ok⟩
  have source := assigned_anchor_rational_fee P src s hs plo phi low l u fu overflow lp flag tau ld ha rm reg
  have target : scale*((1-e:ℚ):ℝ) ≤ (matchingTargets K z M).card ∧
      ∑ x ∈ matchingTargets K z M, raceExterior P K W x ≤ (matchingTargets K z M).card*(μ:ℝ) := by
    by_cases h : fixed = true
    · simpa only [W,R,e,μ,h,if_true] using assigned_fixed_anchor_targets P src s hs plo phi low z
        (by simpa only [e,h,if_true] using e1)
    · simpa only [W,R,e,μ,h,if_false] using assigned_band_anchor_targets P src s hs plo phi low z
        (by simpa only [e,h,if_false] using e1)
  obtain ⟨_,_,_,_,_,_,order,_,labels⟩ := assigned_anchor_row P src
  have inc (x) (hx : x ∈ matchingTargets K z M) :
      min (s.lo:ℝ) ((g:ℝ)+raceExterior P K W x) ≤ primeIncrement P x K.2.terminal :=
    (min_le_min plo.le (add_le_add_right gap _)).trans
      (anchor_target_increment P src (Finset.mem_filter.mp hx).2 order labels
        ((by exact_mod_cast sp : 0 < (s.lo:ℝ)).trans plo) W)
  have cof : ((k/A.modulus:ℕ):ℤ) ∈ assignedCofactors P M K.1 A := Finset.mem_image_of_mem _ src
  have pr := (assignedCofactors_properties _ _ _ _ cof).2.2
  have hs0 : 0 ≤ scale := mul_nonneg (by positivity) (Finset.prod_nonneg fun p hp => sub_nonneg.mpr
    ((div_le_one (by exact_mod_cast (pr p hp).pos)).mpr (by exact_mod_cast (pr p hp).one_le)))
  have hd : 0 ≤ d := (by exact_mod_cast lp.le : 0 ≤ (l:ℝ)).trans ld
  apply source.trans
  rcases cases with mean | ⟨T,peak,markov⟩
  · have num : fee ≤ price*min s.lo g*anchorMeanProb rule n μ*(1-e) := mean
    have hp : 0 ≤ (price:ℝ) := by dsimp [price,anchorLimb]; positivity
    have hm : 0 ≤ μ := div_nonneg (mul_nonneg (by norm_num [mass]) (by change 0 ≤ 1+e; linarith))
      (sub_nonneg.mpr (by exact_mod_cast e1.le))
    have base : (0:ℚ) ≤ min s.lo g := le_min sp.le gp.le
    have applyMean (nn : 0 ≤ anchorMeanProb rule n μ) :
        scale*(fee:ℝ) ≤ (price:ℝ)*((matchingTargets K z M).card*
          ((min s.lo g * anchorMeanProb rule n μ:ℚ):ℝ)) := by
      have bound := mul_le_mul_of_nonneg_left (show (fee:ℝ) ≤ ((price*min s.lo g*anchorMeanProb rule n μ*(1-e):ℚ):ℝ) by exact_mod_cast num) hs0
      have cnt := mul_le_mul_of_nonneg_right target.1
        (mul_nonneg (mul_nonneg hp (by exact_mod_cast base)) (by exact_mod_cast nn) :
          0 ≤ (price:ℝ)*(min s.lo g:ℚ)*(anchorMeanProb rule n μ:ℚ))
      push_cast at bound cnt ⊢
      linarith only [bound,cnt]
    by_cases f : fixed = true
    · have eqn : rule = .fixed l := by simp [rule,f]
      have nn : 0 ≤ anchorMeanProb rule n μ := by
        rw [eqn]; unfold anchorMeanProb rationalRace
        apply Finset.prod_nonneg
        intro i _
        have rp : 0 < rationalRate l i := by dsimp [rationalRate]; positivity
        exact div_nonneg rp.le (add_nonneg rp.le hm)
      apply (applyMean nn).trans
      simpa only [price,eqn,AnchorMarkov.rule,anchorMeanProb] using
        fixed_anchor_mean_payment P K z M W lp sp.le gp.le hm hp target.2 inc
    · have eqn : rule = .band b s.alpha := by simp [rule,f]
      have nn : 0 ≤ anchorMeanProb rule n μ := by
        rw [eqn]; unfold anchorMeanProb powerUpper
        have h := Nat.floor_le (div_nonneg hm bp.le)
        have h' := Nat.lt_floor_add_one (μ/b)
        have pos := one_div_pos.mpr (sub_pos.mpr a1)
        apply div_nonneg (pow_nonneg ap.le _)
        apply mul_nonneg (pow_nonneg pos.le _)
        exact add_nonneg (by linarith) (mul_nonneg (by linarith) pos.le)
      apply (applyMean nn).trans
      simpa only [price,eqn,AnchorMarkov.rule] using
        band_anchor_mean_payment P K z M W bp ap a1 sp.le gp.le hm hp target.2 inc (d := d)
  · exact checkAnchorMarkov_sound P K z M W packed rule _ _ _ T peak fee _ d scale hd hs0
      markov target.1 target.2 inc

noncomputable def anchorCellPrice (s : AnchorRow) (b l : ℚ) (n races packed M : ℕ)
    (A : CarrierLabel) (d : ℝ) : KeyPrice :=
  let fixed := decide (n ≤ races)
  let rule := if fixed then AnchorMarkov.fixed l else AnchorMarkov.band b s.alpha
  let R := if fixed then (⌊Tail.anchorD s/fixedScale s n⌋₊+1).factorial
    else outsideProduct A.members ⌊(Tail.anchorD s:ℝ)/d⌋₊
  ⟨rule.rule d,M/(A.modulus*R),anchorLimb packed (rule.index n)⟩

theorem checkAnchorOverflow_sound (P : Profile) {M k pivot : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor pivot ps) A) (s : AnchorRow) (hs : s ∈ anchor)
    (plo : (s.lo:ℝ) < sourceWeight P k pivot) (phi : sourceWeight P k pivot ≤ (s.hi:ℝ))
    (low : P.reciprocalMass < (H:ℝ)) (z : ℤ) (races packed : ℕ) (w : ℕ → AnchorWitness)
    (ok : checkAnchorOverflow s races packed w = true)
    (over : (s.tau:ℝ) < sourceWeight P k (ps.getLastD 0)) :
    let K : Choice × CarrierLabel := (.anchor pivot ps,A)
    (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M K.1 K.2 then
      max (P.score x-coefficient) 0 else 0) ≤
      ∑ x ∈ interval z M, keyPayment P K
        (anchorCellPrice s (s.tau*(9/10)) s.tau ps.toFinset.card races packed M A s.tau) x := by
  obtain ⟨count,gap⟩ := assigned_overflow_count P src s races packed w ok plo.le over
  have fee := assigned_anchor_count_payment P src s hs plo phi low z _ _ _ _ _ true races packed _ count
    (iff_of_true rfl over) (fun _ => rfl) (le_min over.le le_rfl) (fun h => (not_le_of_gt over h).elim)
    (by simpa using gap)
  simpa only [min_eq_right over.le] using fee

theorem checkAnchorBox_sound (P : Profile) {M k pivot : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor pivot ps) A) (s : AnchorRow) (hs : s ∈ anchor)
    (plo : (s.lo:ℝ) < sourceWeight P k pivot) (phi : sourceWeight P k pivot ≤ (s.hi:ℝ))
    (low : P.reciprocalMass < (H:ℝ)) (z : ℤ) (j : ℕ) (box : Box) (races packed : ℕ)
    (w : ℕ → AnchorWitness) (ok : checkAnchorBox s j box races packed w = true) :
    let top := s.tau*(9/10)^j
    let b := top*(9/10)
    let l := b+(top-b)*box.xlo/32
    let θ := sourceWeight P k (ps.getLastD 0)
    let extra := sourceWeight P k pivot + (ps.map (sourceWeight P k)).sum-crossingLevel
    let K : Choice × CarrierLabel := (.anchor pivot ps,A)
    (b:ℝ) < θ → θ ≤ (top:ℝ) → (box.xlo:ℝ) ≤ 32*((θ-b)/(top-b)) →
    32*((θ-b)/(top-b)) ≤ (box.xhi:ℝ) → (box.ylo:ℝ) ≤ 8*(extra/θ) →
    8*(extra/θ) ≤ (box.yhi:ℝ) →
    (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M K.1 K.2 then
      max (P.score x-coefficient) 0 else 0) ≤
      ∑ x ∈ interval z M, keyPayment P K
        (anchorCellPrice s b l ps.toFinset.card races packed M A θ) x := by
  intro top b l θ extra K bot hi xl xu yl yu
  have width : 0 < (top:ℝ)-b := sub_pos.mpr (bot.trans_le hi)
  have tauPos : 0 < s.tau := by
    have := (assigned_anchor_source P src)
    obtain ⟨t,ht,lt,ut,dp,_⟩ := this
    obtain rfl := anchor_row_unique hs ht plo phi lt ut
    exact_mod_cast dp.trans_le (min_le_right ..)
  have tp : 0 < top := mul_pos tauPos (pow_pos (by norm_num) _)
  have bp : 0 < b := mul_pos tp (by norm_num)
  have lp : 0 < l := by
    apply add_pos_of_pos_of_nonneg bp
    exact div_nonneg (mul_nonneg (by exact_mod_cast width.le) (Nat.cast_nonneg _)) (by norm_num)
  have θp : 0 < θ := (by exact_mod_cast bp : 0 < (b:ℝ)).trans bot
  have reg : θ ≤ (s.tau:ℝ) := hi.trans (by
    exact_mod_cast (mul_le_of_le_one_right tauPos.le (pow_le_one₀ (by norm_num) (by norm_num)) :
      top ≤ s.tau))
  let u := b+(top-b)*box.xhi/32
  let fl := (box.ylo:ℚ)/8
  let fu := (box.yhi:ℚ)/8
  have ll : (l:ℝ) ≤ θ := by
    rw [mul_div_assoc',le_div_iff₀ width] at xl
    dsimp [l]; push_cast; linarith
  have uu : θ ≤ (u:ℝ) := by
    rw [mul_div_assoc',div_le_iff₀ width] at xu
    dsimp [u]; push_cast; linarith
  have lf : (fl:ℝ)*θ ≤ extra := by
    rw [mul_div_assoc',le_div_iff₀ θp] at yl
    change (((box.ylo:ℚ)/8:ℚ):ℝ)*θ ≤ extra
    push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0:ℝ) < 8),mul_comm extra]
    exact yl
  have uf : extra ≤ (fu:ℝ)*θ := by
    rw [mul_div_assoc',div_le_iff₀ θp] at yu
    change extra ≤ (((box.yhi:ℚ)/8:ℚ):ℝ)*θ
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0:ℝ) < 8),mul_comm extra]
    exact yu
  obtain ⟨count,gap⟩ := assigned_box_count P src s j box races packed w ok plo.le lp ll lf uf
  have fee := assigned_anchor_count_payment P src s hs plo phi low z b l u fl fu false races packed _ count
    (iff_of_false (by decide) (not_lt.mpr reg)) (by simp) (le_min ll (ll.trans reg)) (fun _ => ⟨uu,uf⟩) gap
  dsimp only [θ] at reg
  simpa only [min_eq_left reg] using fee

end Erdos708W1.FiniteGeometry
