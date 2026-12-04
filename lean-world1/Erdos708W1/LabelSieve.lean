import Erdos708W1.OrdinaryLabels

namespace Erdos708W1.LowMass
open Finset

/-- At rank i the trial lower bound q is valid if at most i eligible primes
are strictly below q. This certificate uses bounded natural counts. -/
def rankCheck (excluded : Finset ℕ) (i q : ℕ) : Bool :=
  ((range q).filter (fun p => p.Prime ∧ p ∉ excluded)).card ≤ i

theorem rank_product_lower (excluded S : Finset ℕ) (q : ℕ → ℕ) (f : ℕ → ℝ)
    (ok : ∀ i < S.card, rankCheck excluded i (q i) = true)
    (valid : ∀ p ∈ S, p.Prime ∧ p ∉ excluded) (pos : ∀ i < S.card, 0 ≤ f (q i))
    (mono : Monotone f) :
    ∏ i ∈ range S.card, f (q i) ≤ ∏ p ∈ S, f p := by
  induction S using Finset.induction_on_max with
  | h0 => simp
  | step a S lt ih =>
    have ha : a ∉ S := fun h => (lt a h).false
    rw [card_insert_of_not_mem ha] at ok pos ⊢
    have lower : q S.card ≤ a := by
      by_contra! bad
      have sub : insert a S ⊆ (range (q S.card)).filter (fun p => p.Prime ∧ p ∉ excluded) := by
        intro p hp
        refine mem_filter.mpr ⟨mem_range.mpr (?_),valid p hp⟩
        rcases mem_insert.mp hp with rfl | h
        · exact bad
        · exact (lt p h).trans bad
      have count := card_le_card sub
      rw [card_insert_of_not_mem ha] at count
      have chk := of_decide_eq_true (ok S.card (Nat.lt_succ_self _))
      change ((range (q S.card)).filter (fun p => p.Prime ∧ p ∉ excluded)).card ≤ S.card at chk
      omega
    rw [prod_range_succ,prod_insert ha,mul_comm (f a)]
    exact mul_le_mul (ih (fun i h => ok i (Nat.lt_succ_of_lt h))
      (fun p h => valid p (mem_insert_of_mem h)) (fun i h => pos i (Nat.lt_succ_of_lt h)))
      (mono lower) (pos _ (Nat.lt_succ_self _)) (prod_nonneg fun p hp =>
        (pos 0 (Nat.zero_lt_succ _)).trans (mono (by
          by_contra! h
          have chk := of_decide_eq_true (ok 0 (Nat.zero_lt_succ _))
          have mem : p ∈ (range (q 0)).filter (fun p => p.Prime ∧ p ∉ excluded) :=
            mem_filter.mpr ⟨mem_range.mpr h,valid p (mem_insert_of_mem hp)⟩
          exact (not_lt_of_ge chk) (card_pos.mpr ⟨_,mem⟩))))

theorem masked_outside_lower {C E : Finset ℕ} (inc : E ⊆ C) (j : ℕ) (q : ℕ → ℕ)
    (ok : ∀ i < j, rankCheck E i (q i) = true) :
    (∏ i ∈ range j, (q i:ℝ)) ≤ (outsideProduct C j:ℝ) := by
  obtain ⟨S,card,dis,pr,prodEq⟩ := outsideProduct_attained C j
  have est := rank_product_lower E S q (fun p => (p:ℝ)) (card ▸ ok)
    (fun p hp => ⟨pr p hp,fun h => Finset.disjoint_left.mp dis (inc h) hp⟩)
    (fun i _ => Nat.cast_nonneg _) (fun _ _ le => Nat.cast_le.mpr le)
  change (∏ i ∈ range S.card, (q i:ℝ)) ≤ ∏ p ∈ S, (p:ℝ) at est
  rw [← prodEq,← card,Nat.cast_prod]
  exact est

/-- The density on an arbitrary set of primes bounded using rational rank data. -/
theorem ranked_density_lower {C E : Finset ℕ} (pr : ∀ p ∈ C, p.Prime ∧ p ∉ E)
    (q : ℕ → ℕ) (low : ∀ i < C.card, 1 ≤ q i)
    (ok : ∀ i < C.card, rankCheck E i (q i) = true) :
    (∏ i ∈ range C.card, (1-1/(q i:ℝ))) ≤ ∏ p ∈ C, (1-1/(p:ℝ)) := by
  let d (n : ℕ) : ℝ := 1-1/(max 1 n:ℕ)
  have mono : Monotone d := by
    intro a b h
    exact sub_le_sub_left (one_div_le_one_div_of_le
      (by exact_mod_cast (show 0 < max 1 a by omega)) (by exact_mod_cast max_le_max_left 1 h)) _
  have bound := rank_product_lower E C q d ok pr (fun i _ =>
    sub_nonneg.mpr ((div_le_one (by exact_mod_cast (show 0 < max 1 (q i) by omega))).mpr
      (by exact_mod_cast le_max_left 1 (q i)))) mono
  convert bound using 1
  · apply prod_congr rfl
    intro i hi
    simp only [d,max_eq_right (low i (mem_range.mp hi))]
  · apply prod_congr rfl
    intro p hp
    simp only [d,max_eq_right (pr p hp).1.one_le]

/-- A mask determines the exact small factors. All remaining bases must avoid
the four small primes, while outside primes must avoid the known members. -/
theorem mask_mass_factor {C : Finset ℕ} (pr : ∀ p ∈ C, p.Prime)
    (j : ℕ) (q t : ℕ → ℕ)
    (qlo : ∀ i < (C \ FiniteGeometry.smallPrimes).card, 1 ≤ q i)
    (qc : ∀ i < (C \ FiniteGeometry.smallPrimes).card,
      rankCheck FiniteGeometry.smallPrimes i (q i) = true)
    (tc : ∀ i < j, rankCheck (C ∩ FiniteGeometry.smallPrimes) i (t i) = true) :
    (∏ p ∈ C ∩ FiniteGeometry.smallPrimes, (1-1/(p:ℝ))) *
      (∏ i ∈ range (C \ FiniteGeometry.smallPrimes).card, (1-1/(q i:ℝ))) *
      (∏ i ∈ range j, (t i:ℝ)) ≤
      (∏ p ∈ C, (1-1/(p:ℝ))) * (outsideProduct C j:ℝ) := by
  have rho := ranked_density_lower (C := C \ FiniteGeometry.smallPrimes)
    (fun p hp => ⟨pr p (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩) q qlo qc
  have outer := masked_outside_lower (C := C) (E := C ∩ FiniteGeometry.smallPrimes)
    inter_subset_left j t tc
  have nn {p : ℕ} (hp : p ∈ C) : 0 ≤ 1-1/(p:ℝ) := sub_nonneg.mpr
    ((div_le_one (by exact_mod_cast (pr p hp).pos)).mpr (by exact_mod_cast (pr p hp).one_le))
  apply mul_le_mul _ outer (prod_nonneg fun _ _ => Nat.cast_nonneg _) (prod_nonneg fun _ hp => nn hp)
  have eqn := prod_inter_mul_prod_diff C FiniteGeometry.smallPrimes (fun p => (1-1/(p:ℝ)))
  rw [← eqn]
  exact mul_le_mul_of_nonneg_left rho (prod_nonneg fun _ hp => nn (mem_inter.mp hp).1)

/-- Denominator for the two-base mask containing only 2 with five outside
primes. This gives the full-sieve correction 1 + 2 / 6825. -/
theorem two_base_mask_denominator {C : Finset ℕ} (pr : ∀ p ∈ C, p.Prime)
    (mask : C ∩ FiniteGeometry.smallPrimes = {2}) (h : C.card = 2) :
    (6825:ℝ) ≤ (∏ p ∈ C, (1-1/(p:ℝ))) * (outsideProduct C 5:ℝ) := by
  let t (i : ℕ) := [3,5,7,11,13].getD i 0
  have n : (C \ FiniteGeometry.smallPrimes).card = 1 := by
    have z := card_sdiff_add_card_inter C FiniteGeometry.smallPrimes
    simp [mask,h] at z
    omega
  have qs : ∀ i < (C \ FiniteGeometry.smallPrimes).card,
      rankCheck FiniteGeometry.smallPrimes i 11 = true := by
    rw [n]; intro i hi; interval_cases i; decide
  have ts : ∀ i < 5, rankCheck (C ∩ FiniteGeometry.smallPrimes) i (t i) = true := by
    rw [mask]; intro i hi; interval_cases i <;> decide
  have z := mask_mass_factor pr 5 (fun _ => 11) t (fun _ _ => (by decide : 1 ≤ 11)) qs ts
  rw [mask,n] at z
  norm_num [t,prod_range_succ,List.getD] at z
  simpa only [one_div] using z

theorem assigned_count_of_normalized_fee (P : Profile) {M k : ℕ} {c : Carrier.Choice}
    {A : CarrierLabel} (src : k ∈ assignedSources P M c A) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (fee : (P.score k - coefficient)/d ≤
      (∑ p ∈ P.primes \ A.members, min d (component P k p))/d - a) :
    ⌊a⌋₊+1 ≤ ((k/A.modulus).primeFactors \ A.members).card := by
  classical
  obtain ⟨bounds,pos,_,lab⟩ := mem_filter.mp src
  have memEq := congrArg CarrierLabel.members lab
  change A.members = members c at memEq
  let E := P.primes \ A.members
  let w := fun p => min d (component P k p)/d
  have hit : a < ∑ p ∈ E, w p := by
    dsimp [w,E]
    rw [← sum_div]
    linarith [div_pos (sub_pos.mpr pos) hd]
  have ct := Carrier.active_count_of_capped_sum E w (cap := 1) zero_lt_one
    (fun _ _ => (div_le_one hd).mpr (min_le_left ..)) ha hit
  rw [div_one] at ct
  rw [assigned_cofactor_outside P src,← memEq]
  apply ct.trans (card_le_card _)
  intro p hp
  obtain ⟨hp,positive⟩ := mem_filter.mp hp
  obtain ⟨prime,ext⟩ := mem_sdiff.mp hp
  refine mem_sdiff.mpr ⟨?_,ext⟩
  by_contra bad
  have z : component P k p = 0 := by
    apply sum_eq_zero
    intro i _
    apply if_neg
    intro dv
    exact bad (Nat.mem_primeFactors.mpr ⟨P.prime p prime,dvd_trans (dvd_pow_self p (Nat.succ_ne_zero i))
      (by simpa using dv),Nat.ne_of_gt (mem_Icc.mp bounds).1⟩)
  simp [w,z,hd.le] at positive

/-- Apply the partial sieve to the actual cofactor class, with source fees
and the exterior mass normalized by the cell cap. -/
theorem assigned_partial_moment (P : Profile) {M k : ℕ} {c : Carrier.Choice} {A : CarrierLabel}
    (src : k ∈ assignedSources P M c A) (S : Finset ℕ) (sub : S ⊆ A.members) (non : S.Nonempty)
    {d a H D : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (r : ℕ) (hr : 2 ≤ r) (hrm : r ≤ ⌊a⌋₊+1)
    (hD : 0 < D) (exchange : D ≤ (∏ p ∈ A.members, (1-1/(p:ℝ))) *
      (outsideProduct A.members (⌊a⌋₊+1-r):ℝ))
    (mass : ∑ p ∈ P.primes \ A.members, baseMass P p ≤ H)
    (fee : ∀ n ∈ assignedSources P M c A, (P.score n - coefficient)/d ≤
      (∑ p ∈ P.primes \ A.members, min d (component P n p))/d - a) :
    let ρ := ∏ p ∈ A.members, (1-1/(p:ℝ))
    let v := ⌊r*a/((r:ℝ)-1)⌋₊
    (∑ n ∈ assignedSources P M c A, (P.score n - coefficient)/d) / (((M/A.modulus:ℕ):ℝ)*ρ) ≤
      (v-a)*(H/d)^r/(v.descFactorial r:ℝ) *
        min (1/ρ) ((∏ p ∈ S, (1-1/(p:ℝ)))/ρ+2^(S.card-1)/D) := by
  classical
  let Q := normalizedExterior P hd M
  let E := P.primes \ A.members
  let X := assignedCofactors P M c A
  have first : ((k/A.modulus:ℕ):ℤ) ∈ X := mem_image_of_mem _ src
  have prop := assignedCofactors_properties P M c A first
  have hn : 0 < M/A.modulus := by have h := mem_Ioc.mp prop.1; omega
  let term := fun (x : ℤ) (p : ℕ) => ∑ i ∈ range (Q.depth p),
    Q.weight p i * multipleIndicator (p^(i+1)) x
  have validTerm {n : ℕ} (hn : n ∈ assignedSources P M c A) {p : ℕ} (hp : p ∈ E) :
      term (n/A.modulus:ℕ) p = min d (component P n p)/d := by
    have bounds := mem_Icc.mp (mem_filter.mp hn).1
    have site := assigned_cofactor_site P hn (P.prime p (mem_sdiff.mp hp).1) (mem_sdiff.mp hp).2
      hd.le ((Nat.le_of_dvd bounds.1 (Nat.ordProj_dvd n p)).trans bounds.2)
    rw [← site,sum_div]
    apply sum_congr rfl
    intro i _
    simp only [Q,normalizedExterior,multipleIndicator,Int.natCast_dvd_natCast]
    split_ifs <;> simp_all
  have est := partial_source_moment_bound Q.depth Q.weight Q.nonneg E.toList E.nodup_toList
    A.members S sub non prop.2.2 (fun p hp => ⟨P.prime p (mem_sdiff.mp (mem_toList.mp hp)).1,
      (mem_sdiff.mp (mem_toList.mp hp)).2⟩) (M/A.modulus) r hn X
    (fun _ hx => (assignedCofactors_properties P M c A hx).1)
    (fun _ hx => (assignedCofactors_properties P M c A hx).2.1)
    a 1 (H/d) ha hr hrm D hD exchange (by
      rintro x hx; obtain ⟨n,hn,rfl⟩ := mem_image.mp hx; simpa using assigned_count_of_normalized_fee P hn ha hd (fee n hn))
    (by
      intro x hx p hp
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
      exact (validTerm hn (mem_toList.mp hp)).le.trans ((div_le_one hd).mpr (min_le_left ..)))
    (by
      rw [mul_one,Finset.sum_map_toList]
      apply le_trans _ (div_le_div_of_nonneg_right mass hd.le)
      rw [sum_div]
      apply sum_le_sum
      intro p _
      unfold baseMass
      rw [sum_div]
      apply sum_le_sum
      intro i _
      change exteriorIncrement P d M p i / d / (p:ℝ)^(i+1) ≤ _
      rw [div_right_comm]
      gcongr
      exact (exteriorIncrement_bounds ..).2)
    (fun x => (P.score (x*A.modulus)-coefficient)/d) (by
      intro x hx
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
      have recover : ((n/A.modulus:ℕ):ℤ)*A.modulus = n := by exact_mod_cast assignedSources_recover P M c A hn
      dsimp only
      rw [recover,Finset.sum_map_toList]
      apply (fee n hn).trans_eq
      rw [sum_div]
      congr 1
      exact sum_congr rfl fun p hp => (validTerm hn hp).symm)
  simp only [mul_one] at est
  rw [← assignedCofactors_sum P M c A (fun x => (P.score x-coefficient)/d)]
  exact est

open Carrier

theorem ordinary_power_reserve (P : Profile) {M k m : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A)
    (many : m ≤ ((k/A.modulus).primeFactors \ A.members).card) :
    ∀ p ∈ A.members, fullPower k p ≤ (M/A.modulus)/outsideProduct A.members (m-1) := by
  classical
  obtain ⟨_,_,assign,lab⟩ := mem_filter.mp src
  have memEq := congrArg CarrierLabel.members lab
  change A.members = ps.toFinset at memEq
  unfold Carrier.assign at assign
  split at assign
  · contradiction
  next reserve bases order =>
    dsimp only at assign
    split at assign
    next _ =>
      injection assign with eqn
      injection eqn with eqn
      have perm : (powerOrder k.primeFactors k).reverse.Perm k.primeFactors.toList :=
        (List.reverse_perm _).trans (List.mergeSort_perm _ _)
      rw [order] at perm
      have nd := List.nodup_cons.mp (perm.nodup_iff.mpr k.primeFactors.nodup_toList)
      have pr := Nat.prime_of_mem_primeFactors (mem_toList.mp (perm.mem_iff.mp List.mem_cons_self))
      have inside {p : ℕ} (h : p ∈ A.members) : p ∈ bases := by
        rw [memEq, List.mem_toFinset,← eqn] at h
        exact weightOrder_subset P k bases (firstCross_subset _ _ _ h)
      intro p hp
      exact reserved_companion_cutoff P src many pr (fun h => nd.1 (inside h))
        (ps := []) order (inside hp)
    next _ => cases assign

/-- The signed target count uses both the full exterior product and the
largest guaranteed carrier power times the one-prime-shorter product. -/
theorem ordinary_target_scale (P : Profile) {M k m : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A)
    (many : m ≤ ((k/A.modulus).primeFactors \ A.members).card)
    {q p : ℕ} (hp : p ∈ A.members) (hq : q ≤ fullPower k p) :
    let ρ := ∏ i ∈ A.members, (1-1/(i:ℝ))
    max (ρ*(outsideProduct A.members m:ℝ))
      ((q:ℝ)*(ρ*(outsideProduct A.members (m-1):ℝ))) ≤ (M:ℝ)/A.modulus*ρ := by
  classical
  intro ρ
  have cof : ((k/A.modulus:ℕ):ℤ) ∈ assignedCofactors P M (.ordinary ps) A := mem_image_of_mem _ src
  have pr := (assignedCofactors_properties P M _ _ cof).2.2
  have ρnn : 0 ≤ ρ := prod_nonneg fun i hi => sub_nonneg.mpr ((div_le_one
    (by exact_mod_cast (pr i hi).pos)).mpr (by exact_mod_cast (pr i hi).one_le))
  have h₀ := (assigned_reserve P _ _ cof (by simpa using many)).1
  have h₁ := (Nat.le_div_iff_mul_le (outsideProduct_pos A.members (m-1))).mp
    (hq.trans (ordinary_power_reserve P src many p hp))
  have bound {z : ℕ} (hz : z ≤ M/A.modulus) : (z:ℝ)*ρ ≤ (M:ℝ)/A.modulus*ρ := by
    apply mul_le_mul_of_nonneg_right _ ρnn
    apply (le_div_iff₀ (by exact_mod_cast A.modulus_pos pr)).mpr
    exact_mod_cast (Nat.le_div_iff_mul_le (A.modulus_pos pr)).mp hz
  exact max_le (by simpa [mul_comm] using bound h₀) (by simpa [mul_assoc,mul_left_comm,mul_comm] using bound h₁)

theorem ordinary_exterior_mass (P : Profile) {M k : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A) {l : ℝ}
    (lo : l ≤ sourceWeight P k (ps.getLastD 0)) :
    ∑ p ∈ P.primes \ A.members, baseMass P p ≤
      P.reciprocalMass - l*(∑ p ∈ A.members, 1/(fullPower k p:ℝ)) := by
  classical
  obtain ⟨bounds,_,_,lab⟩ := mem_filter.mp src
  have memEq := congrArg CarrierLabel.members lab
  change A.members = ps.toFinset at memEq
  have weights := (ordinary_selected_weights P src).2.2
  have selected {p : ℕ} (hp : p ∈ A.members) := weights p (List.mem_toFinset.mp (memEq ▸ hp))
  have active : A.members ⊆ P.primes := by
    intro p hp
    by_contra bad
    simpa [sourceWeight,bad] using (selected hp).1
  rw [le_sub_iff_add_le,mul_sum]
  apply (add_le_add_left (sum_le_sum (s := A.members) (f := fun p => l*(1/(fullPower k p:ℝ)))
    (g := baseMass P) ?_) _).trans (sum_sdiff active).le
  intro p hp
  dsimp only
  rw [mul_one_div]
  apply le_trans _ (component_div_fullPower_le_baseMass P (k := k) (P.prime p (active hp)) (by
    have := (mem_Icc.mp bounds).1; omega))
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [sourceWeight,if_pos (active hp)] using lo.trans (selected hp).2

end Erdos708W1.LowMass
