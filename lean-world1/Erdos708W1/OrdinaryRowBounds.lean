import Erdos708W1.OrdinarySieve

namespace Erdos708W1.FiniteGeometry
open LowMass Carrier Finset

/-- The code supplies both the exterior mass allowance and a power attained
or exceeded by one of the actual carrier bases. -/
theorem ordinary_code_bounds (P : Profile) {M k : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A) (l : ℚ) (hl : 0 ≤ l)
    (budget : P.reciprocalMass ≤ (TailArithmetic.mass:ℝ)) :
    let h := ps.length
    let c : ℤ := if h ≤ 3 ∧ ∀ p ∈ A.members, p^A.exponent p ≤ 7 then A.modulus
      else if h ≤ 6 ∧ (1/8:ℚ) ≤ l then -1-(mask (A.members ∩ smallPrimes):ℤ) else 0
    let powers := decodedPowers c
    let H := TailArithmetic.mass - l*(if 0 < c then (powers.map (fun p => 1/(p:ℚ))).sum else 0)
    let q := if 0 < c then powers.foldl max 0 else if h ≤ 3 then 8 else 1
    P.reciprocalMass - l*(∑ p ∈ A.members, 1/(fullPower k p:ℝ)) ≤ (H:ℝ) ∧
      0 < q ∧ ∃ p ∈ A.members, q ≤ fullPower k p := by
  classical
  intro h c powers H q
  obtain ⟨_,_,assn,lab⟩ := mem_filter.mp src
  have eqn := congrArg CarrierLabel.members lab
  change A.members = ps.toFinset at eqn
  have sub (p : ℕ) (hp : p ∈ A.members) := assigned_members P k _ assn (eqn ▸ hp)
  have powEq (p : ℕ) (hp : p ∈ A.members) : p^A.exponent p = fullPower k p := by
    have mem : p ∈ members (.ordinary ps) := by change p ∈ ps.toFinset; rwa [← eqn]
    simp [lab,CarrierLabel.atSource,fullPower,mem]
  have pr (p : ℕ) (hp : p ∈ A.members) := Nat.prime_of_mem_primeFactors (sub p hp)
  have active (p : ℕ) (hp : p ∈ A.members) : 0 < A.exponent p := by
    have mem : p ∈ members (.ordinary ps) := by change p ∈ ps.toFinset; rwa [← eqn]
    have prop := Nat.mem_primeFactors.mp (sub p hp)
    simpa [lab,CarrierLabel.atSource,mem] using prop.1.factorization_pos_of_dvd prop.2.2 prop.2.1
  have non : A.members.Nonempty := ⟨A.terminal,eqn ▸ ordinary_payer_mem P src⟩
  by_cases small : h ≤ 3 ∧ ∀ p ∈ A.members, p^A.exponent p ≤ 7
  · have code : c = A.modulus := if_pos small
    have pos : 0 < c := code ▸ (by exact_mod_cast A.modulus_pos pr)
    obtain ⟨mass,p,hp,power⟩ := exact_power_bounds A non pr active small.2
    dsimp only [H,q,powers]
    rw [if_pos pos,if_pos pos,code]
    constructor
    · rw [mass]
      push_cast
      have same : (∑ i ∈ A.members, 1/(fullPower k i:ℝ)) =
          ∑ i ∈ A.members, 1/(i:ℝ)^A.exponent i := by
        apply sum_congr rfl
        intro i hi
        rw [← powEq i hi, Nat.cast_pow]
      rw [same]
      exact sub_le_sub_right budget _
    · exact ⟨power ▸ pow_pos (pr p hp).pos _,p,hp,(power.trans (powEq p hp)).le⟩
  · have np : ¬ 0 < c := by simp only [c,if_neg small]; split <;> omega
    simp only [H,q,if_neg np,mul_zero,sub_zero]
    constructor
    · exact (sub_le_self _ (mul_nonneg (by exact_mod_cast hl) (sum_nonneg fun p _ => by positivity))).trans budget
    · by_cases few : h ≤ 3
      · simp only [if_pos few]
        push_neg at small
        obtain ⟨p,hp,large⟩ := small few
        exact ⟨by decide,p,hp,powEq p hp ▸ large⟩
      · obtain ⟨p,hp⟩ := non
        rw [if_neg few]
        exact ⟨by decide,p,hp,by rw [← powEq p hp]; exact Nat.one_le_pow _ _ (pr p hp).pos⟩

private theorem filtered_range_ranks (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    (List.range n).filter P = (List.range (Nat.count P n)).map (Nat.nth P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,ih,Nat.count_succ]
    by_cases h : P n
    · simp [h,List.range_succ,Nat.nth_count h]
    · simp [h]

/-- The filtered prime prefix gives a lower product even when fewer than
the requested number of entries survive the exclusion. -/
theorem ordinary_filtered_product {primes known : List ℕ} (ok : primePrefixOK primes = true)
    {C : Finset ℕ} (sub : known.toFinset ⊆ C) (j : ℕ) :
    (((primes.filter (fun p => !(known.contains p))).take j).prod:ℝ) ≤ outsideProduct C j := by
  classical
  let E := known.toFinset
  let P := fun p : ℕ => p.Prime ∧ p ∉ E
  let N := primes.getLastD 0 + 1
  have inf : (setOf P).Infinite := Nat.infinite_setOf_prime.diff E.finite_toSet
  have prefixEq : primes = (List.range N).filter Nat.Prime := beq_iff_eq.mp ok
  have filt : primes.filter (fun p => !(known.contains p)) = (List.range N).filter P := by
    conv_lhs => rw [prefixEq,List.filter_filter]
    apply List.filter_congr
    intro p _
    simp [P,E,Bool.and_comm]
  rw [filt,filtered_range_ranks,← List.map_take,List.take_range]
  have prodEq (n : ℕ) : (((List.range n).map (Nat.nth P)).prod:ℝ) =
      ∏ i ∈ range n, (Nat.nth P i:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,prod_range_succ,ih]
  rw [prodEq]
  apply le_trans _ (masked_outside_lower sub j (Nat.nth P) ?_)
  · have bound : (∏ i ∈ range (min j (Nat.count P N)), Nat.nth P i) ≤ ∏ i ∈ range j, Nat.nth P i :=
      prod_le_prod_of_subset_of_one_le' (range_mono (Nat.min_le_left ..)) (fun i _ _ =>
        (Nat.nth_mem_of_infinite inf i).1.one_le)
    exact_mod_cast bound
  · intro i _
    apply decide_eq_true
    change ((range (Nat.nth P i)).filter P).card ≤ i
    rw [← Nat.count_eq_card_filter_range,Nat.count_nth_of_infinite inf]

theorem ordinary_default_ranks {primes : List ℕ} (ok : primePrefixOK primes = true)
    (C : Finset ℕ) (pr : ∀ p ∈ C, p.Prime) (len : C.card ≤ primes.length) :
    List.Forall₂ (fun p q : ℕ => p.Prime ∧ p ≤ q) (primes.take C.card) (C.sort (· ≤ ·)) := by
  have sz : (primes.take C.card).length = C.card := by simp [List.length_take,min_eq_left len]
  apply ranked_actual_list C ∅ _ sz (fun p hp => ⟨pr p hp,by simp⟩)
  intro i
  rcases i with ⟨i,hi⟩
  have rng : i < primes.length := (hi.trans_le sz.le).trans_le len
  have val : (primes.take C.card).get ⟨i,hi⟩ = Nat.nth Nat.Prime i := by
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,rng] using primePrefix_getD ok rng
  rw [val]
  refine ⟨Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _,?_⟩
  apply decide_eq_true
  simpa [Nat.count_eq_card_filter_range] using (Nat.count_nth_of_infinite Nat.infinite_setOf_prime i).le

/-- One ordered enumeration supplies both the full density lower bound and
the sieve multiplier at every legal width, including width zero. -/
theorem ordinary_ranked_sieve {internal actual : List ℕ}
    (ranks : List.Forall₂ (fun p q : ℕ => p.Prime ∧ p ≤ q) internal actual)
    (nd : actual.Nodup) (non : actual.toFinset.Nonempty)
    {sift : ℕ} (width : sift ≤ actual.length) (D : ℝ) :
    let C := actual.toFinset
    let ρ := ∏ p ∈ C, (1-1/(p:ℝ))
    (densityQ internal:ℝ) ≤ ρ ∧ ∃ S ⊆ C, S.Nonempty ∧
      min (1/ρ) ((∏ p ∈ S, (1-1/(p:ℝ)))/ρ+2^(S.card-1)/D) ≤
        if sift = 0 then 1/(densityQ internal:ℝ)
        else 1/(densityQ (internal.drop sift):ℝ)+2^(sift-1)/D := by
  intro C ρ
  have eqn : (densityQ actual:ℝ) = ρ := by
    dsimp only [ρ,C]
    rw [List.prod_toFinset _ nd]
    clear ρ C ranks nd non width
    induction actual with
    | nil => simp [densityQ]
    | cons p ps ih =>
      change (((1-1/(p:ℚ))*densityQ ps:ℚ):ℝ) = (1-1/(p:ℝ))*_
      push_cast
      rw [ih]
      rfl
  have density := (show (densityQ internal:ℝ) ≤ densityQ actual by exact_mod_cast densityQ_ordered ranks).trans_eq eqn
  refine ⟨density,?_⟩
  split_ifs with zero
  · refine ⟨C,Subset.rfl,non,(min_le_left ..).trans ?_⟩
    exact one_div_le_one_div_of_le (by exact_mod_cast densityQ_pos (rank_entries ranks).1) density
  · obtain ⟨S,sub,hn,card,suffix⟩ := ordinary_partial_sieve_suffix sift ranks nd width (Nat.pos_of_ne_zero zero)
    refine ⟨S,sub,hn,(min_le_right ..).trans ?_⟩
    rw [card]
    exact add_le_add_right suffix _

theorem ordinary_internal_ranks (A : CarrierLabel)
    (pr : ∀ p ∈ A.members, p.Prime) (active : ∀ p ∈ A.members, 0 < A.exponent p)
    (l : ℚ) (h : ℕ) (card : A.members.card = h) :
    let primes := (List.range 2048).filter Nat.Prime
    let c : ℤ := if h ≤ 3 ∧ ∀ p ∈ A.members, p^A.exponent p ≤ 7 then A.modulus
      else if h ≤ 6 ∧ (1/8:ℚ) ≤ l then -1-(mask (A.members ∩ smallPrimes):ℤ) else 0
    let known := decodedBases c
    let internal := if c = 0 then primes.take h else known ++ ((primes.drop 4).take (h-known.length))
    primePrefixOK primes = true → h ≤ primes.length →
      (c ≠ 0 → known.toFinset ⊆ A.members) ∧
      ∃ actual : List ℕ, actual.Nodup ∧ actual.toFinset = A.members ∧
        List.Forall₂ (fun p q : ℕ => p.Prime ∧ p ≤ q) internal actual := by
  intro primes c known internal ok len
  by_cases ex : h ≤ 3 ∧ ∀ p ∈ A.members, p^A.exponent p ≤ 7
  · obtain ⟨sub,eqn⟩ := exact_small_label A pr active ex.2
    have code : c = A.modulus := if_pos ex
    have nz : c ≠ 0 := code ▸ (by exact_mod_cast (A.modulus_pos pr).ne')
    have knownEq : known.toFinset = A.members := by
      dsimp only [known]
      rw [code,eqn]
      exact (decode_exact sub _).1
    have table : ∀ T ∈ smallPrimes.powerset, ∀ f : Bool, (decodedBases (exactCode T f)).Nodup := by
      decide +kernel
    have nd : known.Nodup := by
      dsimp only [known]; rw [code,eqn]; exact table _ (mem_powerset.mpr sub) _
    have size : h = known.length := card ▸ knownEq ▸ List.toFinset_card_of_nodup nd
    refine ⟨fun _ => by rw [knownEq],known,nd,knownEq,?_⟩
    simp only [internal,if_neg nz,size,Nat.sub_self,List.take_zero,List.append_nil]
    exact List.forall₂_of_length_eq_of_get rfl (fun i hi _ =>
      ⟨pr _ (knownEq ▸ List.mem_toFinset.mpr (List.get_mem known ⟨i,hi⟩)),le_rfl⟩)
  · by_cases masked : h ≤ 6 ∧ (1/8:ℚ) ≤ l
    · have code : c = -1-(mask (A.members ∩ smallPrimes):ℤ) := by simp only [c,if_neg ex,if_pos masked]
      have nz : c ≠ 0 := by rw [code]; omega
      have knownEq : known.toFinset = A.members ∩ smallPrimes := by
        dsimp only [known]; rw [code]; exact decode_mask inter_subset_right
      refine ⟨fun _ => knownEq ▸ inter_subset_left,?_⟩
      simpa only [internal,if_neg nz,known,code,← card,primes] using
        assigned_mask_ranks A.members pr (card ▸ masked.1)
    · have code : c = 0 := by simp only [c,if_neg ex,if_neg masked]
      refine ⟨fun hn => (hn code).elim,A.members.sort (· ≤ ·),sort_nodup ..,sort_toFinset ..,?_⟩
      simpa only [internal,code,if_pos rfl,← card] using ordinary_default_ranks ok A.members pr (card ▸ len)

def ordinaryMassFactor (primes internal known : List ℕ) (c : ℤ) (h j : ℕ) : ℚ :=
  let generic := genericExchange primes h j
  let specific := densityQ internal * (((primes.filter (fun p => !(known.contains p))).take j).prod:ℚ)
  if 0 < c then specific else if c < 0 then max generic specific else generic

theorem ordinaryMassFactor_sound {primes internal known : List ℕ} {c : ℤ} {C : Finset ℕ}
    (ok : primePrefixOK primes = true) (pr : ∀ p ∈ C, p.Prime)
    (sub : c ≠ 0 → known.toFinset ⊆ C)
    (den : (densityQ internal:ℝ) ≤ ∏ p ∈ C, (1-1/(p:ℝ)))
    (j : ℕ) (len : j+C.card ≤ primes.length) :
    (ordinaryMassFactor primes internal known c C.card j:ℝ) ≤
      (∏ p ∈ C, (1-1/(p:ℝ))) * outsideProduct C j := by
  have generic := genericExchange_sound ok C j pr len
  have specific (nz : c ≠ 0) := mul_le_mul den (ordinary_filtered_product ok (sub nz) j)
    (by positivity) (prod_nonneg fun p hp => sub_nonneg.mpr ((div_le_one
      (by exact_mod_cast (pr p hp).pos)).mpr (by exact_mod_cast (pr p hp).one_le)))
  unfold ordinaryMassFactor
  split_ifs with pos neg
  · simpa only [Rat.cast_mul,Rat.cast_natCast] using specific pos.ne'
  · simp only [Rat.cast_max,Rat.cast_mul,Rat.cast_natCast,max_le_iff]
    exact ⟨generic,specific neg.ne⟩
  · exact generic

private theorem cast_reserve (u : ℚ) :
    ((if u ≤ 3/25 then 6/25 else if u ≤ 9/50 then 29/50 else
      if u ≤ 71/200 then 3/4 else 1 : ℚ):ℝ) = reserveAllowance u := by
  unfold reserveAllowance
  have cmp (q : ℚ) : ((u:ℝ) ≤ (q:ℝ)) ↔ u ≤ q := by exact_mod_cast Iff.rfl
  have a := cmp (3/25)
  have b := cmp (9/50)
  have c := cmp (71/200)
  push_cast at a b c
  rw [if_congr a rfl rfl,if_congr b rfl rfl,if_congr c rfl rfl]
  split_ifs <;> norm_num

set_option maxHeartbeats 3000000 in
theorem checkOrdinaryRow_sound (P : Profile) {M k : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A) (z : ℤ)
    (budget : P.reciprocalMass ≤ (TailArithmetic.mass:ℝ))
    (s : Strip) (t : Slice) (row : OrdinaryRow) (sift : ℕ) (pay : ℚ) (w : RaceWitness)
    (lower : (s.lo:ℝ) ≤ sourceWeight P k (ps.getLastD 0))
    (high : sourceWeight P k (ps.getLastD 0) ≤ (s.hi:ℝ))
    (gap : (sliceTotal ps.length s t.lo:ℝ) ≤ (ps.map (sourceWeight P k)).sum)
    (total : (ps.map (sourceWeight P k)).sum ≤ (sliceTotal ps.length s t.hi:ℝ))
    (code : row.code = if ps.length ≤ 3 ∧ ∀ p ∈ A.members, p^A.exponent p ≤ 7 then (A.modulus:ℤ)
      else if ps.length ≤ 6 ∧ (1/8:ℚ) ≤ s.lo then -1-(mask (A.members ∩ smallPrimes):ℤ) else 0)
    (ok : checkOrdinaryRow ((List.range 2048).filter Nat.Prime) ps.length s t row sift pay w = true) :
    ∃ n ≤ ((k/A.modulus).primeFactors \ A.members).card,
      (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M (.ordinary ps) A then
        max (P.score x-coefficient) 0 else 0) ≤ ∑ x ∈ interval z M,
          keyPayment P (.ordinary ps,A) ⟨.race s.lo,M/(A.modulus*outsideProduct A.members (n-1)),
            ((row.bill:ℚ)/100000000:ℚ)⟩ x := by
  classical
  let primes := (List.range 2048).filter Nat.Prime
  let h := ps.length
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
  have ok' := ok
  change (primePrefixOK primes && (ordinaryArithmetic primes h s t row sift).valid &&
    checkOrdinaryPayment h s t row μ moment y pay w) = true at ok'
  simp only [Bool.and_eq_true] at ok'
  obtain ⟨⟨prefixOK,valid⟩,payment⟩ := ok'
  change (_ && decide (2 ≤ h ∧ h+max m m0 ≤ primes.length ∧ 4+h-known.length ≤ primes.length ∧
    sift ≤ h ∧ 2 ≤ r ∧ r ≤ m ∧ 0 ≤ a ∧ r ≤ v ∧ a < v ∧ 0 < Hext ∧ 0 < D ∧
    0 < R ∧ 0 < y)) = true at valid
  simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨_,size,_,width,hr,hrm,ha,_,hav,hH,hD,hR,hy⟩ := valid.2
  have payInfo := payment
  simp only [checkOrdinaryPayment,Bool.and_eq_true,decide_eq_true_eq] at payInfo
  have payValid := payInfo.1
  have hl : 0 < l := payValid.1
  have hu : 0 < u := payValid.2.1
  obtain ⟨_,_,assn,lab⟩ := mem_filter.mp src
  have eqn := congrArg CarrierLabel.members lab
  change A.members = ps.toFinset at eqn
  have card : A.members.card = h := eqn ▸ List.toFinset_card_of_nodup (ordinary_selected_weights P src).1
  have sub (p : ℕ) (hp : p ∈ A.members) := assigned_members P k _ assn (eqn ▸ hp)
  have pr (p : ℕ) (hp : p ∈ A.members) := Nat.prime_of_mem_primeFactors (sub p hp)
  have active (p : ℕ) (hp : p ∈ A.members) : 0 < A.exponent p := by
    have mem : p ∈ members (.ordinary ps) := by change p ∈ ps.toFinset; rwa [← eqn]
    have prop := Nat.mem_primeFactors.mp (sub p hp)
    simpa [lab,CarrierLabel.atSource,mem] using prop.1.factorization_pos_of_dvd prop.2.2 prop.2.1
  have rankData : (c ≠ 0 → known.toFinset ⊆ A.members) ∧
      ∃ actual : List ℕ, actual.Nodup ∧ actual.toFinset = A.members ∧
        List.Forall₂ (fun p q : ℕ => p.Prime ∧ p ≤ q) internal actual := by
    dsimp only [internal,known,c]; rw [code]
    exact ordinary_internal_ranks A pr active l h card prefixOK ((Nat.le_add_right h _).trans size)
  obtain ⟨inc,actual,nd,act,ranks⟩ := rankData
  have alen : actual.length = h := (List.toFinset_card_of_nodup nd).symm.trans (act ▸ card)
  have non : actual.toFinset.Nonempty := by rw [act,eqn]; exact ⟨_,ordinary_payer_mem P src⟩
  obtain ⟨den,S,subS,nonS,sieveEst⟩ := ordinary_ranked_sieve ranks nd non (alen ▸ width) (D:ℝ)
  rw [act] at den subS sieveEst
  let ρ := ∏ p ∈ A.members, (1-1/(p:ℝ))
  have factor (j : ℕ) (hj : j ≤ max m m0) : (massFactor j:ℝ) ≤ ρ * outsideProduct A.members j := by
    change (ordinaryMassFactor primes internal known c h j:ℝ) ≤ _
    rw [← card]
    exact ordinaryMassFactor_sound prefixOK pr inc den j (by omega)
  have codeData : P.reciprocalMass - l*(∑ p ∈ A.members, 1/(fullPower k p:ℝ)) ≤ (Hext:ℝ) ∧
      0 < q ∧ ∃ p ∈ A.members, q ≤ fullPower k p := by
    dsimp only [Hext,q,powers,c]; rw [code]
    exact ordinary_code_bounds P src l hl.le budget
  obtain ⟨mass,hq,p,hp,power⟩ := codeData
  have eReserve : (reserve:ℝ) = reserveAllowance u := cast_reserve u
  have lossEq : (loss:ℝ) = max (reserveAllowance u) (min 1 ((upper:ℝ)-((h:ℝ)-1)*l)) := by
    simp [loss,eReserve]
  have aEq : (a:ℝ) = ((coefficient:ℝ)-(loss:ℝ)+l-upper)/u := by simp [a]
  have mfloor : m = ⌊(a:ℝ)⌋₊+1 := by simp only [m,← Int.floor_toNat,Rat.floor_cast]
  have vfloor : v = ⌊r*(a:ℝ)/((r:ℝ)-1)⌋₊ := by
    dsimp only [v]
    rw [← Int.floor_toNat,← Rat.floor_cast (α := ℝ),Int.floor_toNat]
    push_cast
    rfl
  have many := (ordinary_cell_source P src (by exact_mod_cast hl : 0 < (l:ℝ)) lower high total).2
  have mEq : m0 = ⌊((coefficient:ℝ)-(loss:ℝ)-crossingLevel)/u⌋₊+1 := by
    dsimp only [m0]
    rw [← Int.floor_toNat,← Rat.floor_cast (α := ℝ),Int.floor_toNat]
    norm_num [TailArithmetic.eta,crossingLevel]
    ring_nf
  rw [← lossEq,← mEq] at many
  let J := outsideProduct A.members (m0-1)
  have factorR := factor (m0-1) (by omega)
  have factorG := factor m0 (by omega)
  have posG : 0 < G := (mul_pos (by exact_mod_cast hq : 0 < (q:ℚ)) hR).trans_le (le_max_right ..)
  have err : (2:ℚ)^h < G := (div_lt_one posG).mp (by change 0 < 1-_ at hy; linarith)
  have target := ordinary_cell_target P src many hp power (by exact_mod_cast hR)
    (by exact_mod_cast hH.le) ((ordinary_exterior_mass P src lower).trans mass) z factorR
    (G := (G:ℝ)) (by
      simp only [G,Rat.cast_max,Rat.cast_mul,Rat.cast_natCast]
      exact max_le_max factorG (mul_le_mul_of_nonneg_left factorR (Nat.cast_nonneg q))) (by
      rw [card]; exact_mod_cast err)
  have targetCount : (M:ℝ)/A.modulus*ρ*(y:ℝ) ≤ (matchingTargets (.ordinary ps,A) z M).card := by simpa only [y,Rat.cast_sub,Rat.cast_one,
    Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,card] using target.1
  have targetMean := target.2
  refine ⟨m0,many,checkOrdinaryPayment_sound P src z _ s t row μ moment y pay w payment lower
    (by push_cast; linarith) ?_ targetCount ?_⟩
  · have momentEst := ordinary_cell_moment P src (by exact_mod_cast hl) lower high total S subS nonS r
      (by exact_mod_cast hD : 0 < (D:ℝ)) mass
    dsimp only at momentEst
    rw [← lossEq,← aEq,← mfloor,← vfloor] at momentEst
    have bound := momentEst (by exact_mod_cast ha) hr hrm (factor (m-r) (by omega))
    apply bound.trans
    dsimp only [moment]
    simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast,Rat.cast_pow]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hav.le))
      (pow_nonneg (div_nonneg (by exact_mod_cast hH.le) (by exact_mod_cast hu.le)) _)) (Nat.cast_nonneg _))
    by_cases zero : sift = 0 <;> simpa [sieve,zero] using sieveEst
  · simpa only [μ,y,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
      Rat.cast_sub,card] using targetMean

end Erdos708W1.FiniteGeometry
