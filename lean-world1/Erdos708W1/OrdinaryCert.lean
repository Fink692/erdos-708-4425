import Erdos708W1.OrdinaryFiniteSource

namespace Erdos708W1.FiniteGeometry
open LowMass Carrier Finset

/-- Sorted lower bounds for the internal primes outside the four-prime mask,
and for the exterior primes outside the known internal set. -/
structure MaskRanks where
  known : Finset ℕ
  internal : List ℕ
  exterior : List ℕ

def MaskRanks.factor (w : MaskRanks) (j : ℕ) : ℚ :=
  (∏ p ∈ w.known, (1-1/(p:ℚ))) *
  (∏ i ∈ range w.internal.length, (1-1/(w.internal.getD i 0:ℚ))) *
  ∏ i ∈ range j, (w.exterior.getD i 0:ℚ)

def MaskRanks.check (w : MaskRanks) (j : ℕ) : Bool :=
  (List.range w.internal.length).all (fun i =>
    decide (1 ≤ w.internal.getD i 0) && rankCheck smallPrimes i (w.internal.getD i 0)) &&
  (List.range j).all (fun i => rankCheck w.known i (w.exterior.getD i 0))

theorem MaskRanks.factor_sound (w : MaskRanks) (j : ℕ) {C : Finset ℕ}
    (pr : ∀ p ∈ C, p.Prime) (known : C ∩ smallPrimes = w.known)
    (length : (C \ smallPrimes).card = w.internal.length) (ok : w.check j = true) :
    (w.factor j:ℝ) ≤ (∏ p ∈ C, (1-1/(p:ℝ))) * (outsideProduct C j:ℝ) := by
  simp only [MaskRanks.check, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at ok
  have b := mask_mass_factor pr j (fun i => w.internal.getD i 0) (fun i => w.exterior.getD i 0)
    (fun i hi => (ok.1 i (length ▸ hi)).1) (fun i hi => (ok.1 i (length ▸ hi)).2)
    (fun i hi => known ▸ ok.2 i hi)
  rw [known,length] at b
  simpa [factor] using b

def sliceTotal (h : ℕ) (s : Strip) (f : ℚ) : ℚ :=
  let L := max (1+TailArithmetic.eta) (h*s.lo)
  let U := min (1+TailArithmetic.eta+s.hi) ((h:ℚ)-1+s.hi)
  L+f*(U-L)

def checkOrdinaryPayment (h : ℕ) (s : Strip) (t : Slice) (row : OrdinaryRow)
    (μ moment y pay : ℚ) (w : RaceWitness) : Bool :=
  let g := sliceTotal h s t.lo - 1
  decide (0 < s.lo ∧ 0 < s.hi ∧ 0 ≤ g ∧ 0 ≤ μ ∧ 0 ≤ pay ∧ 0 ≤ moment ∧
    s.hi*moment ≤ ((row.bill:ℚ)/100000000)*pay*y) &&
    raceCheck (h-1) s.lo g μ pay w

theorem checkOrdinaryPayment_sound (P : Profile) {M k : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A) (z : ℤ) (W : ℕ)
    (s : Strip) (t : Slice) (row : OrdinaryRow) (μ moment y pay : ℚ) (w : RaceWitness)
    (ok : checkOrdinaryPayment ps.length s t row μ moment y pay w = true)
    (terminal : (s.lo:ℝ) ≤ sourceWeight P k (ps.getLastD 0))
    (gap : (sliceTotal ps.length s t.lo - 1:ℚ) ≤ (ps.map (sourceWeight P k)).sum - (1:ℝ)) :
    let K : Choice × CarrierLabel := (.ordinary ps,A)
    let ρ := ∏ p ∈ A.members, (1-1/(p:ℝ))
    (∑ n ∈ assignedSources P M K.1 K.2, (P.score n-coefficient)/(s.hi:ℝ)) /
      (((M/A.modulus:ℕ):ℝ)*ρ) ≤ (moment:ℝ) →
    (M:ℝ)/A.modulus*ρ*(y:ℝ) ≤ (matchingTargets K z M).card →
    (∑ x ∈ matchingTargets K z M, raceExterior P K W x) ≤ (matchingTargets K z M).card*(μ:ℝ) →
    (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M K.1 K.2 then
      max (P.score x-coefficient) 0 else 0) ≤
      ∑ x ∈ interval z M, keyPayment P K ⟨.race s.lo,W,((row.bill:ℚ)/100000000:ℚ)⟩ x := by
  classical
  simp only [checkOrdinaryPayment,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hl,hu,hg,hm,hf,hmo,cost⟩,race⟩ := ok
  have cn : (companions (.ordinary ps,A)).card = ps.length-1 := by
    change (ps.toFinset.erase A.terminal).card = _
    rw [card_erase_of_mem (ordinary_payer_mem P src),
      List.toFinset_card_of_nodup (ordinary_selected_weights P src).1]
  apply ordinary_transfer_of_raceCheck P src z W s.lo s.hi _ μ moment y pay _ w
    (by exact_mod_cast hl) (by exact_mod_cast hu) (by exact_mod_cast hg)
    (by exact_mod_cast hm) (by exact_mod_cast hf) (by positivity) (by exact_mod_cast hmo)
    terminal gap cost
  simpa only [cn] using race


/-- The prime prefix is supplied once per batch. Its bound includes every
prime used in the generic exchange and mask-specific products. -/
def primePrefixOK (primes : List ℕ) : Bool :=
  primes == ((List.range (primes.getLastD 0 + 1)).filter Nat.Prime)

theorem filtered_prime_prefix (bound : ℕ) :
    (List.range bound).filter Nat.Prime =
      (List.range (Nat.count Nat.Prime bound)).map (Nat.nth Nat.Prime) := by
  induction bound with
  | zero => simp
  | succ bound ih =>
    rw [List.range_succ,List.filter_append,ih,Nat.count_succ]
    by_cases p : Nat.Prime bound
    · simp [p,List.range_succ,Nat.nth_count p]
    · simp [p]

theorem primePrefixOK_sound {primes : List ℕ} (ok : primePrefixOK primes = true) :
    primes = (List.range primes.length).map (Nat.nth Nat.Prime) := by
  have eqn := (beq_iff_eq.mp ok).trans (filtered_prime_prefix _)
  have len := congrArg List.length eqn
  simp only [List.length_map,List.length_range] at len
  rwa [len]

theorem primePrefix_getD {primes : List ℕ} (ok : primePrefixOK primes = true)
    {i : ℕ} (hi : i < primes.length) : primes.getD i 0 = Nat.nth Nat.Prime i := by
  have eqn := congrArg (fun xs : List ℕ => xs.getD i 0) (primePrefixOK_sound ok)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hi] using eqn

def genericExchange (primes : List ℕ) (h j : ℕ) : ℚ :=
  (∏ i ∈ range j, (primes.getD i 0:ℚ)) *
    ∏ i ∈ range h, (1-1/(primes.getD (j+i) 0:ℚ))

theorem genericExchange_sound {primes : List ℕ} (ok : primePrefixOK primes = true)
    (C : Finset ℕ) (j : ℕ) (pr : ∀ p ∈ C, p.Prime) (len : j+C.card ≤ primes.length) :
    (genericExchange primes C.card j:ℝ) ≤ (∏ p ∈ C, (1-1/(p:ℝ))) * (outsideProduct C j:ℝ) := by
  apply le_trans _ (outsideProduct_exchange C j pr)
  apply le_of_eq
  simp only [genericExchange,Rat.cast_mul,Rat.cast_prod,Rat.cast_natCast,Rat.cast_sub,Rat.cast_one,
    Rat.cast_div,exchangeBound,densityProduct,primeAt]
  congr 1
  · apply prod_congr rfl
    intro i hi
    rw [primePrefix_getD ok (by have := mem_range.mp hi; omega)]
  · apply prod_congr rfl
    intro i hi
    rw [primePrefix_getD ok (by have := mem_range.mp hi; omega)]

def densityQ (primes : List ℕ) : ℚ :=
  (primes.map (fun p => 1-1/(p:ℚ))).prod

def decodedBases (c : ℤ) : List ℕ :=
  let small := [2,3,5,7]
  if 0 < c then small.filter (fun p => c.toNat % p == 0)
  else (small.zipIdx.filter (fun a => (-1-c).toNat.testBit a.2)).map Prod.fst

def decodedPowers (c : ℤ) : List ℕ :=
  (decodedBases c).map (fun p => if p = 2 ∧ c.toNat % 4 = 0 then 4 else p)

theorem decode_mask {C : Finset ℕ} (sub : C ⊆ smallPrimes) :
    (decodedBases (-1-(mask C:ℤ))).toFinset = C := by
  have tab : ∀ D ∈ smallPrimes.powerset, (decodedBases (-1-(mask D:ℤ))).toFinset = D := by
    decide +kernel
  exact tab C (mem_powerset.mpr sub)

theorem decode_exact {C : Finset ℕ} (sub : C ⊆ smallPrimes) (square : Bool) :
    let c := exactCode C square
    (decodedBases c).toFinset = C ∧
    (decodedPowers c).foldl max 0 = C.sup (fun p => if p = 2 ∧ square then 4 else p) ∧
    ((decodedPowers c).map (fun p => 1/(p:ℚ))).sum =
      ∑ p ∈ C, 1/((if p = 2 ∧ square then 4 else p:ℕ):ℚ) := by
  have tab : ∀ D ∈ smallPrimes.powerset, ∀ flag : Bool,
      let c := exactCode D flag
      (decodedBases c).toFinset = D ∧
      (decodedPowers c).foldl max 0 = D.sup (fun p => if p = 2 ∧ flag then 4 else p) ∧
      ((decodedPowers c).map (fun p => 1/(p:ℚ))).sum =
        ∑ p ∈ D, 1/((if p = 2 ∧ flag then 4 else p:ℕ):ℚ) := by decide +kernel
  exact tab C (mem_powerset.mpr sub) square

/-- Recover both numerical advantages of an exact small-power modulus. -/
theorem exact_power_bounds (A : CarrierLabel) (non : A.members.Nonempty)
    (pr : ∀ p ∈ A.members, p.Prime) (active : ∀ p ∈ A.members, 0 < A.exponent p)
    (small : ∀ p ∈ A.members, p^(A.exponent p) ≤ 7) :
    let powers := decodedPowers (A.modulus:ℤ)
    (powers.map (fun q => 1/(q:ℚ))).sum = ∑ p ∈ A.members, 1/((p^A.exponent p:ℕ):ℚ) ∧
    ∃ p ∈ A.members, powers.foldl max 0 = p^A.exponent p := by
  classical
  intro powers
  obtain ⟨sub,code⟩ := exact_small_label A pr active small
  let flag := decide (2^A.exponent 2 = 4)
  let value := fun p : ℕ => if p = 2 ∧ flag then 4 else p
  have val (p : ℕ) (hp : p ∈ A.members) : p^A.exponent p = value p := by
    have opt := (small_power_options (pr p hp) (active p hp) (small p hp)).2
    by_cases two : p = 2
    · subst p; simpa [value,flag] using opt
    · simpa [value,two] using opt
  have decoded := decode_exact sub flag
  change (decodedBases (exactCode A.members flag)).toFinset = _ ∧
    (decodedPowers (exactCode A.members flag)).foldl max 0 = A.members.sup value ∧ _ at decoded
  change _ = exactCode A.members flag at code
  obtain ⟨p,hp,top⟩ := exists_mem_eq_sup A.members non value
  dsimp only [powers]
  rw [code]
  exact ⟨decoded.2.2.trans (sum_congr rfl fun q hq => by rw [val q hq]),
    p,hp,decoded.2.1.trans (top.trans (val p hp).symm)⟩

structure OrdinaryArithmetic where
  mean : ℚ
  moment : ℚ
  countFactor : ℚ
  valid : Bool

def ordinaryArithmetic (primes : List ℕ) (h : ℕ) (s : Strip) (t : Slice) (row : OrdinaryRow)
    (sift : ℕ) : OrdinaryArithmetic := Id.run do
  let l := s.lo
  let u := s.hi
  let upper := sliceTotal h s t.hi
  let reserve : ℚ := if u ≤ 3/25 then 6/25 else if u ≤ 9/50 then 29/50 else
    if u ≤ 71/200 then 3/4 else 1
  let loss := max reserve (min 1 (upper-((h:ℚ)-1)*l))
  let a := (coefficient-loss+l-upper)/u
  let r := row.moment
  let m := ⌊a⌋₊+1
  let m0 := ⌊(coefficient-loss-1-TailArithmetic.eta)/u⌋₊+1
  let v := ⌊r*a/((r:ℚ)-1)⌋₊
  let c := row.code
  let maskBits := (-1-c).toNat
  let known := decodedBases c
  let internal := if c = 0 then primes.take h else
    known ++ ((primes.drop 4).take (h-known.length))
  let powers := decodedPowers c
  let Hext := TailArithmetic.mass - l*(if 0 < c then (powers.map (fun p => 1/(p:ℚ))).sum else 0)
  let q := if 0 < c then powers.foldl max 0 else if h ≤ 3 then 8 else 1
  let massFactor := fun j =>
    let generic := genericExchange primes h j
    let specific := densityQ internal * (((primes.filter (fun p => !(known.contains p))).take j).prod:ℚ)
    if 0 < c then specific else if c < 0 then max generic specific else generic
  let D := massFactor (m-r)
  let sieve := if sift = 0 then 1/densityQ internal else
    1/densityQ (internal.drop sift) + (2:ℚ)^(sift-1)/D
  let R := massFactor (m0-1)
  let G := max (massFactor m0) (q*R)
  let y := 1-(2:ℚ)^h/G
  let μ := Hext*(1+(2:ℚ)^h/R)/y
  let moment := (v-a)*(Hext/u)^r/(v.descFactorial r:ℚ)*sieve
  let exactOK := h ≤ 3 ∧ known.length = h ∧ powers.prod = c.toNat
  let maskOK := h ≤ 6 ∧ (1/8:ℚ) ≤ l ∧ maskBits < 16 ∧ known.length ≤ h
  let defaultOK := 6 < h ∨ l < 1/8
  let codeOK := if 0 < c then decide exactOK else if c < 0 then decide maskOK else decide defaultOK
  return ⟨μ,moment,y,codeOK && decide (2 ≤ h ∧ h+max m m0 ≤ primes.length ∧
    4+h-known.length ≤ primes.length ∧ sift ≤ h ∧ 2 ≤ r ∧ r ≤ m ∧
    0 ≤ a ∧ r ≤ v ∧ a < v ∧ 0 < Hext ∧ 0 < D ∧ 0 < R ∧ 0 < y)⟩

def checkOrdinaryRow (primes : List ℕ) (h : ℕ) (s : Strip) (t : Slice) (row : OrdinaryRow)
    (sift : ℕ) (pay : ℚ) (w : RaceWitness) : Bool :=
  let a := ordinaryArithmetic primes h s t row sift
  primePrefixOK primes && a.valid &&
    checkOrdinaryPayment h s t row a.mean a.moment a.countFactor pay w

end Erdos708W1.FiniteGeometry
