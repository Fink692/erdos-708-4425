import Erdos708W1.Carrier

namespace Erdos708W1.LowMass
open Finset

noncomputable def outsideProduct (C : Finset ℕ) (j : ℕ) : ℕ :=
  sInf {v | ∃ S : Finset ℕ, S.card = j ∧ Disjoint C S ∧ (∀ p ∈ S, Nat.Prime p) ∧
    ∏ p ∈ S, p = v}

theorem outsideProduct_le {C S : Finset ℕ} (disj : Disjoint C S)
    (pr : ∀ p ∈ S, Nat.Prime p) : outsideProduct C S.card ≤ ∏ p ∈ S, p :=
  Nat.sInf_le ⟨S,rfl,disj,pr,rfl⟩

theorem outsideProduct_attained (C : Finset ℕ) (j : ℕ) :
    ∃ S : Finset ℕ, S.card = j ∧ Disjoint C S ∧ (∀ p ∈ S, Nat.Prime p) ∧
      ∏ p ∈ S, p = outsideProduct C j := by
  have inf := Nat.infinite_setOf_prime.diff (s := {p | Nat.Prime p}) C.finite_toSet
  obtain ⟨S,sub,card⟩ := inf.exists_subset_card_eq j
  apply Nat.sInf_mem (s := {v | ∃ S : Finset ℕ, S.card = j ∧ Disjoint C S ∧ (∀ p ∈ S, Nat.Prime p) ∧ ∏ p ∈ S, p = v})
  refine ⟨_,S,card,disjoint_left.mpr (fun p hp hs => (sub hs).2 hp),fun p hp => (sub hp).1,rfl⟩

theorem outsideProduct_pos (C : Finset ℕ) (j : ℕ) : 0 < outsideProduct C j := by
  obtain ⟨S,_,_,pr,eq⟩ := outsideProduct_attained C j
  rw [← eq]
  exact prod_pos (fun p hp => (pr p hp).pos)
theorem matching_valuation (C : Finset ℕ) (e : ℕ → ℕ) {x : ℤ}
    (h : exactClass C e x = 1) {p : ℕ} (hp : p ∈ C) (prime : p.Prime) :
    x.natAbs ≠ 0 ∧ x.natAbs.factorization p = e p := by
  rw [exactClass_indicator] at h
  split_ifs at h with vals
  · obtain ⟨lo,hi⟩ := vals p hp
    have hx : x.natAbs ≠ 0 := by
      intro hz
      have := Int.natAbs_eq_zero.mp hz
      subst x
      exact hi (dvd_zero _)
    rw [← Nat.cast_pow,Int.natCast_dvd,prime.pow_dvd_iff_le_factorization hx] at lo hi
    exact ⟨hx,by omega⟩
  · omega
theorem source_exactClass (k : ℕ) (hk : 0 < k) (C : Finset ℕ)
    (pr : ∀ p ∈ C, Nat.Prime p) :
    exactClass C (fun p => k.factorization p) k = 1 := by
  rw [exactClass_indicator,if_pos]
  intro p hp
  simp only [← Nat.cast_pow,Int.natCast_dvd_natCast,(pr p hp).pow_dvd_iff_le_factorization hk.ne']
  omega

structure CarrierLabel where
  members : Finset ℕ
  terminal : ℕ
  exponent : ℕ → ℕ
  supported : ∀ p ∉ members, exponent p = 0

def CarrierLabel.atSource (k p : ℕ) (C : Finset ℕ) : CarrierLabel where
  members := C
  terminal := p
  exponent := fun i => if i ∈ C then k.factorization i else 0
  supported := fun _ hi => if_neg hi

theorem CarrierLabel.source_matches (k p : ℕ) (C : Finset ℕ) (hk : 0 < k)
    (pr : ∀ i ∈ C, i.Prime) :
    exactClass C (CarrierLabel.atSource k p C).exponent k = 1 := by
  rw [← source_exactClass k hk C pr]
  apply prod_congr rfl; intro i hi
  simp [CarrierLabel.atSource, hi]

theorem CarrierLabel.eq_of_matches (A B : CarrierLabel) (x : ℤ)
    (atA : exactClass A.members A.exponent x = 1) (atB : exactClass B.members B.exponent x = 1)
    (mem : A.members=B.members) (term : A.terminal=B.terminal)
    (pr : ∀ p ∈ A.members, p.Prime) : A=B := by
  have he : A.exponent = B.exponent := by
    funext p
    by_cases hp : p ∈ A.members
    · exact ((matching_valuation _ _ atA hp (pr p hp)).2).symm.trans
        (matching_valuation _ _ atB (mem ▸ hp) (pr p hp)).2
    · rw [A.supported p hp,B.supported p (mem ▸ hp)]
  cases A; cases B; simp_all

def CarrierLabel.modulus (A : CarrierLabel) : ℕ := ∏ p ∈ A.members, p^(A.exponent p)

theorem CarrierLabel.modulus_pos (A : CarrierLabel) (pr : ∀ p ∈ A.members, p.Prime) :
    0 < A.modulus := prod_pos (fun p hp => pow_pos (pr p hp).pos _)

theorem CarrierLabel.factorization_modulus (A : CarrierLabel) (pr : ∀ p ∈ A.members, p.Prime) (i : ℕ) :
    A.modulus.factorization i = A.exponent i := by
  unfold modulus
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (pr p hp).ne_zero), Finset.sum_apply']
  by_cases hi : i ∈ A.members
  · rw [sum_eq_single i]
    · simp [(pr i hi).factorization_pow]
    · intro j hj hn
      simp [(pr j hj).factorization_pow, Finsupp.single_apply, hn]
    · exact fun h => False.elim (h hi)
  · rw [A.supported i hi]
    apply sum_eq_zero
    intro j hj
    simp [(pr j hj).factorization_pow,Finsupp.single_apply,show j ≠ i from fun eq => hi (eq ▸ hj)]

theorem CarrierLabel.modulus_dvd (A : CarrierLabel) (pr : ∀ p ∈ A.members, p.Prime)
    {k : ℕ} (hk : 0 < k) (matchAt : exactClass A.members A.exponent k = 1) : A.modulus ∣ k := by
  apply (Nat.factorization_le_iff_dvd (A.modulus_pos pr).ne' hk.ne').1
  intro p
  rw [A.factorization_modulus pr]
  by_cases hp : p ∈ A.members
  · have hh := (matching_valuation _ _ matchAt hp (pr p hp)).2
    simpa using hh.symm.le
  · rw [A.supported p hp]; exact Nat.zero_le _

theorem CarrierLabel.cofactor_valuations (A : CarrierLabel) (pr : ∀ p ∈ A.members, p.Prime)
    {k : ℕ} (hk : 0 < k) (matchAt : exactClass A.members A.exponent k = 1) (p : ℕ) :
    (k/A.modulus).factorization p = if p ∈ A.members then 0 else k.factorization p := by
  rw [Nat.factorization_div (A.modulus_dvd pr hk matchAt), Finsupp.tsub_apply,A.factorization_modulus pr]
  split_ifs with hp
  · have hh := (matching_valuation _ _ matchAt hp (pr p hp)).2
    simp only [Int.natAbs_natCast] at hh
    simp [hh]
  · simp [A.supported p hp]

theorem CarrierLabel.cofactor_exact (A : CarrierLabel) (pr : ∀ p ∈ A.members, p.Prime)
    {k : ℕ} (hk : 0 < k) (matchAt : exactClass A.members A.exponent k = 1) :
    exactClass A.members (fun _ => 0) (k/A.modulus:ℕ) = 1 := by
  have dv := A.modulus_dvd pr hk matchAt
  have qpos : 0 < k/A.modulus := Nat.div_pos (Nat.le_of_dvd hk dv) (A.modulus_pos pr)
  rw [exactClass_indicator,if_pos]
  intro p hp
  simp only [← Nat.cast_pow,Int.natCast_dvd_natCast,(pr p hp).pow_dvd_iff_le_factorization qpos.ne',
    A.cofactor_valuations pr hk matchAt,if_pos hp,Nat.zero_le, true_and]
  omega
theorem truncation_of_complement {M P R q : ℕ} (h : P*R*q ≤ M)
    (hp : 0 < P) (hr : 0 < R) : q ≤ M/(P*R) :=
  (Nat.le_div_iff_mul_le (Nat.mul_pos hp hr)).2 (by simpa [mul_comm] using h)

theorem prime_exchange_factor {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    u^2 * (v-1) ≤ v^2 * (u-1) := by
  have h : 0 ≤ (u-1)*(v-1)-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ v-1 by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr huv) h]

noncomputable def primeAt (i : ℕ) : ℝ := Nat.nth Nat.Prime i

noncomputable def densityProduct (j h : ℕ) : ℝ :=
  ∏ i ∈ range h, (1 - 1 / primeAt (j+i))

noncomputable def exchangeBound (h j : ℕ) : ℝ :=
  (∏ i ∈ range j, primeAt i) * densityProduct j h

theorem densityProduct_lower (j h : ℕ) :
    1/((h:ℝ)+1) ≤ densityProduct j h := by
  induction h with
  | zero => simp [densityProduct]
  | succ h ih =>
    have hp : (h:ℝ)+2 ≤ primeAt (j+h) := by
      unfold primeAt
      exact_mod_cast (show h+2 ≤ Nat.nth Nat.Prime (j+h) from
        (by omega : h+2 ≤ j+h+2).trans (Nat.add_two_le_nth_prime _))
    have hh : (0:ℝ) < (h:ℝ)+2 := by positivity
    have hl := one_div_le_one_div_of_le hh hp
    simp only [densityProduct, prod_range_succ] at ih ⊢
    push_cast
    calc
      _ = (1/((h:ℝ)+1))*(1-1/((h:ℝ)+2)) := by field_simp; ring
      _ ≤ _ := mul_le_mul ih (by linarith) (by
        have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
          (by linarith [Nat.cast_nonneg (α := ℝ) h] : (1:ℝ) ≤ (h:ℝ)+2)
        linarith) ((by positivity : (0:ℝ) ≤ 1/((h:ℝ)+1)).trans ih)

theorem exchangeBound_lower (h j : ℕ) :
    ((j+1).factorial:ℝ)/((h:ℝ)+1) ≤ exchangeBound h j := by
  have hp : ((j+1).factorial:ℝ) ≤ ∏ i ∈ range j, primeAt i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, prod_range_succ, mul_comm]
      apply mul_le_mul ih
      · unfold primeAt
        exact_mod_cast Nat.add_two_le_nth_prime j
      · positivity
      · exact (by positivity : (0:ℝ) ≤ ((j+1).factorial:ℝ)).trans ih
  simpa [exchangeBound, div_eq_mul_inv] using mul_le_mul hp (densityProduct_lower j h)
    (by positivity) ((by positivity : (0:ℝ) ≤ ((j+1).factorial:ℝ)).trans hp)

theorem fullPower_product_dvd (k : ℕ) (hk : 0 < k) (S : Finset ℕ) (sub : S ⊆ k.primeFactors) :
    (∏ p ∈ S, p^(k.factorization p)) ∣ k := by
  have h := prod_dvd_prod_of_subset S k.primeFactors (fun p => p^(k.factorization p)) sub
  simpa only [← Nat.prod_factorization_eq_prod_primeFactors,Nat.factorization_prod_pow_eq_self hk.ne'] using h

theorem outside_cutoff (k M : ℕ) (hk : 0 < k) (hM : k ≤ M) (C S : Finset ℕ) (p : ℕ)
    (disj : Disjoint C S) (pc : p ∉ C) (ps : p ∉ S) (sub : insert p (C ∪ S) ⊆ k.primeFactors) :
    p^(k.factorization p) ≤ M/((∏ i ∈ C, i^(k.factorization i))*outsideProduct C S.card) := by
  have pr (i) (hi : i ∈ S) := Nat.prime_of_mem_primeFactors (sub (mem_insert_of_mem (mem_union_right _ hi)))
  have hi := fullPower_product_dvd k hk _ sub
  rw [prod_insert (by simp [pc,ps]),prod_union disj] at hi
  have prodpos (T : Finset ℕ) (hT : T ⊆ insert p (C ∪ S)) :
      0 < ∏ i ∈ T, i^(k.factorization i) := prod_pos fun i hi =>
    pow_pos (Nat.prime_of_mem_primeFactors (sub (hT hi))).pos _
  have bound : outsideProduct C S.card ≤ ∏ i ∈ S, i^(k.factorization i) := by
    apply (outsideProduct_le disj pr).trans
    apply prod_le_prod'
    intro i hi
    have pos : 0 < k.factorization i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (show i ∈ k.factorization.support from sub (mem_insert_of_mem (mem_union_right _ hi))))
    simpa only [pow_one] using Nat.pow_le_pow_right (pr i hi).pos (show 1 ≤ k.factorization i from pos)
  apply truncation_of_complement _ (prodpos C (fun i hi => mem_insert_of_mem (mem_union_left _ hi)))
    (outsideProduct_pos _ _)
  calc
    _ ≤ (∏ i ∈ C, i^(k.factorization i))*(∏ i ∈ S, i^(k.factorization i))*p^(k.factorization p) := by gcongr
    _ ≤ M := by simpa [mul_comm,mul_left_comm,mul_assoc] using (Nat.le_of_dvd hk hi).trans hM
theorem first_prime_product_min (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p)
    (f : ℝ → ℝ) (mono : MonotoneOn f (Set.Ici 2))
    (pos : ∀ x : ℝ, 2 ≤ x → 0 ≤ f x) :
    ∏ i ∈ range S.card, f (primeAt i) ≤ ∏ p ∈ S, f p := by
  let g := S.orderEmbOfFin (rfl : S.card = S.card)
  have pg (i : Fin S.card) : Nat.Prime (g i) := pr _ (S.orderEmbOfFin_mem _ _)
  have lb (i : ℕ) (hi : i < S.card) : Nat.nth Nat.Prime i ≤ g ⟨i,hi⟩ := by
    induction i with
    | zero => simpa using (pg ⟨0,hi⟩).two_le
    | succ i ih =>
      have hi' : i < S.card := by omega
      have h := (ih hi').trans_lt (g.strictMono (show (⟨i,hi'⟩ : Fin S.card) < ⟨i+1,hi⟩ by exact Nat.lt_succ_self i))
      by_contra! bad
      exact (not_le_of_gt h) (Nat.le_nth_of_lt_nth_succ bad (pg _))
  have eq : ∏ p ∈ S, f p = ∏ i : Fin S.card, f (g i) := by
    conv_lhs => rw [← S.map_orderEmbOfFin_univ rfl]
    rw [prod_map]; rfl
  rw [eq, ← Fin.prod_univ_eq_prod_range]
  apply prod_le_prod
  · intro i _; exact pos _ (by unfold primeAt; exact_mod_cast (Nat.prime_nth_prime i.val).two_le : 2 ≤ primeAt i.val)
  · intro i _
    have hi : 2 ≤ primeAt i.val := by unfold primeAt; exact_mod_cast (Nat.prime_nth_prime i.val).two_le
    have hgi : primeAt i.val ≤ (g i:ℝ) := by unfold primeAt; exact_mod_cast lb i.val i.isLt
    exact mono hi (hi.trans hgi) hgi

/-- Extract the common density on the union. The remaining outside factor
is increasing, so both products are minimized by initial segments of primes. -/
theorem prime_exchange (C J : Finset ℕ) (disj : Disjoint C J)
    (pr : ∀ p ∈ C ∪ J, Nat.Prime p) :
    exchangeBound C.card J.card ≤ (∏ p ∈ C, (1-1/(p:ℝ))) * ∏ p ∈ J, (p:ℝ) := by
  let d := fun x : ℝ => 1-1/x
  have dp {x : ℝ} (hx : 2 ≤ x) : 0 < d x := by
    dsimp [d]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have md : MonotoneOn d (Set.Ici 2) := by
    intro x hx y _ h
    change 2 ≤ x at hx
    exact sub_le_sub_left (one_div_le_one_div_of_le (by linarith) h) _
  have mu : MonotoneOn (fun x => x/d x) (Set.Ici 2) := by
    intro x hx y hy h
    apply (div_le_div_iff₀ (dp hx) (dp hy)).2
    change 2 ≤ x at hx
    change 2 ≤ y at hy
    dsimp [d]
    field_simp [show 0<x by linarith, show 0<y by linarith]
    apply (div_le_div_iff₀ (by linarith : 0 < y) (by linarith : 0 < x)).2
    nlinarith [prime_exchange_factor hx h]
  have u := first_prime_product_min (C ∪ J) pr d md (fun _ h => (dp h).le)
  have v := first_prime_product_min J (fun p hp => pr p (mem_union_right _ hp))
    (fun x => x/d x) mu (fun x hx => div_nonneg (by linarith) (dp hx).le)
  have hprime (i : ℕ) : 2 ≤ primeAt i := by unfold primeAt; exact_mod_cast (Nat.prime_nth_prime i).two_le
  have comb := mul_le_mul u v
    (prod_nonneg (fun i _ => div_nonneg (by linarith [hprime i]) (dp (hprime i)).le))
    (prod_nonneg (fun p hp => (dp (by exact_mod_cast (pr p hp).two_le)).le))
  rw [card_union_of_disjoint disj, Nat.add_comm C.card, prod_range_add, prod_union disj] at comb
  have cancel (s : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ i ∈ s, 2 ≤ g i) :
      (∏ i ∈ s, d (g i))*(∏ i ∈ s, g i/d (g i)) = ∏ i ∈ s, g i := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    field_simp [(dp (hg i hi)).ne']
  rw [mul_right_comm (∏ i ∈ range J.card, d (primeAt i)), cancel (range J.card) primeAt (fun i _ => hprime i),
    mul_assoc (∏ p ∈ C, d (p:ℝ)), cancel J (fun i : ℕ => (i:ℝ)) (fun i hi => by change (2:ℝ) ≤ (i:ℝ); exact_mod_cast (pr i (mem_union_right _ hi)).two_le)] at comb
  exact comb

theorem outsideProduct_exchange (C : Finset ℕ) (j : ℕ) (pr : ∀ p ∈ C, Nat.Prime p) :
    exchangeBound C.card j ≤ (∏ p ∈ C, (1-1/(p:ℝ)))*(outsideProduct C j:ℝ) := by
  obtain ⟨S,hs,disj,prime,eq⟩ := outsideProduct_attained C j
  have h := prime_exchange C S disj (fun p hp => (mem_union.mp hp).elim (pr p) (prime p))
  rw [← eq, Nat.cast_prod, ← hs]
  exact h

theorem carrier_density_loss (C : Finset ℕ) (pr : ∀ p ∈ C, Nat.Prime p) :
    1/(∏ p ∈ C, (1-1/(p:ℝ))) ≤ C.card+1 := by
  have h := prime_exchange C ∅ (by simp) (by simpa using pr)
  simp [exchangeBound] at h
  have lb := (densityProduct_lower 0 C.card).trans h
  have hc : (0:ℝ) < (C.card:ℝ)+1 := by positivity
  have hd := (one_div_pos.mpr hc).trans_le lb
  simp only [one_div] at *
  simpa using (one_div_le_one_div_of_le (inv_pos.mpr hc) lb)

/-- The sign of the discrete difference of the source moment quotient. -/
theorem choose_ratio_step (n r : ℕ) (hrn : r ≤ n) (a : ℝ) :
    ((n+1-a)/((n+1).choose r : ℝ) - (n-a)/(n.choose r : ℝ)) *
       ((n+1).choose r : ℝ) * ((n:ℝ)+1-r) =
      r*a-((r:ℝ)-1)*(n+1) := by
  have h₀ : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hrn
  have h₁ : (0:ℝ) < (n+1).choose r := by exact_mod_cast Nat.choose_pos (by omega : r ≤ n+1)
  have he := congrArg ((↑) : ℕ → ℝ) (Nat.choose_mul_succ_eq n r)
  push_cast [Nat.cast_sub (by omega : r ≤ n+1)] at he
  calc
    _ = ((n:ℝ)+1-a)*(n+1-r) -
        ((n:ℝ)-a)/(n.choose r : ℝ)*(((n+1).choose r : ℝ)*(n+1-r)) := by
          field_simp; ring
    _ = _ := by rw [← he]; field_simp; ring

theorem source_choose_majorant (a : ℝ) (r v : ℕ) (hr : 2 ≤ r)
    (ha : (r:ℝ)-1 ≤ a) (hv : r ≤ v) (hav : a ≤ v)
    (vlo : (v:ℝ)*((r:ℝ)-1) ≤ r*a)
    (vhi : r*a ≤ ((v:ℝ)+1)*((r:ℝ)-1)) (w : ℕ) :
    (w:ℝ)-a ≤ ((v:ℝ)-a)/(v.choose r : ℝ)*(w.choose r : ℝ) := by
  have dv : (0:ℝ) < v.choose r := by exact_mod_cast Nat.choose_pos hv
  by_cases hw : r ≤ w
  · let f (n : ℕ) := ((n:ℝ)-a)/(n.choose r : ℝ)
    have dir (n : ℕ) (hn : r ≤ n) :
        (n < v → f n ≤ f (n+1)) ∧ (v ≤ n → f (n+1) ≤ f n) := by
      have eq := choose_ratio_step n r hn a
      have hpos : (0:ℝ) < ((n+1).choose r : ℝ)*((n:ℝ)+1-r) := by
        apply mul_pos
        · exact_mod_cast Nat.choose_pos (by omega : r ≤ n+1)
        · have : (r:ℝ) ≤ n := by exact_mod_cast hn
          linarith
      have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
      have eq' : (f (n+1)-f n)*(((n+1).choose r : ℝ)*((n:ℝ)+1-r)) =
          r*a-((r:ℝ)-1)*(n+1) := by simpa [f, mul_assoc] using eq
      constructor
      · intro h
        have h' : (n:ℝ)+1 ≤ v := by exact_mod_cast h
        by_contra! bad
        nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr bad) hpos,
          mul_nonneg (sub_nonneg.mpr h') (by linarith : 0 ≤ (r:ℝ)-1)]
      · intro h
        have h' : (v:ℝ) ≤ n := by exact_mod_cast h
        by_contra! bad
        nlinarith [mul_pos (sub_pos.mpr bad) hpos,
          mul_nonneg (sub_nonneg.mpr h') (by linarith : 0 ≤ (r:ℝ)-1)]
    have best : f w ≤ f v := by
      rcases le_total w v with h | h
      · suffices ∀ n, w ≤ n → n ≤ v → f w ≤ f n from this v h le_rfl
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ n hn ih => intro hn'; exact (ih (by omega)).trans ((dir n (by omega)).1 (by omega))
      · induction w, h using Nat.le_induction with
        | base => rfl
        | succ n hn ih => exact ((dir n (by omega)).2 hn).trans (ih (by omega))
    exact (div_le_iff₀ (by exact_mod_cast Nat.choose_pos hw : (0:ℝ) < w.choose r)).mp best
  · have hw' : (w:ℝ)+1 ≤ r := by exact_mod_cast (show w+1 ≤ r by omega)
    exact (by linarith : (w:ℝ)-a ≤ 0).trans (mul_nonneg (div_nonneg (sub_nonneg.mpr hav) dv.le) (Nat.cast_nonneg _))

theorem source_floor_majorant (a : ℝ) (ha : 0 ≤ a) (r : ℕ) (hr : 2 ≤ r)
    (hrm : r ≤ ⌊a⌋₊+1) :
    let v := ⌊r*a/((r:ℝ)-1)⌋₊
    r ≤ v ∧ a ≤ (v:ℝ) ∧ ∀ j : ℕ, (j:ℝ)-a ≤ ((v:ℝ)-a)/(v.choose r:ℝ)*(j.choose r:ℝ) := by
  let v := ⌊r*a/((r:ℝ)-1)⌋₊
  have rr : (2:ℝ) ≤ r := by exact_mod_cast hr
  have rp : 0 < (r:ℝ)-1 := by linarith
  have hrm' : (r:ℝ) ≤ (⌊a⌋₊:ℝ)+1 := by exact_mod_cast hrm
  have ar : (r:ℝ)-1 ≤ a := by linarith [Nat.floor_le ha]
  have pos := div_nonneg (mul_nonneg (Nat.cast_nonneg r) ha) rp.le
  have vlo := (le_div_iff₀ rp).1 (Nat.floor_le pos)
  have vhi := (div_lt_iff₀ rp).1 (Nat.lt_floor_add_one ((r:ℝ)*a/(r-1)))
  have hv : r ≤ v := Nat.le_floor ((le_div_iff₀ rp).2 (mul_le_mul_of_nonneg_left ar (Nat.cast_nonneg _)))
  have h1 : a+1 ≤ (r:ℝ)*a/(r-1) := (le_div_iff₀ rp).2 (by nlinarith)
  have av : a ≤ v := by linarith [Nat.lt_floor_add_one ((r:ℝ)*a/(r-1))]
  exact ⟨hv,av,source_choose_majorant a r v hr ar hv av vlo vhi.le⟩

theorem rounded_source_moment (ps : List ℝ) (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1)
    (a B : ℝ) (r : ℕ) (major : ∀ j : ℕ, (j:ℝ)-a ≤ B*(j.choose r : ℝ)) :
    ps.sum-a ≤ B*elementary ps r := by
  have h := expectation_affine_lower ps hp (fun j => B*(j.choose r : ℝ)+0*0) 1 (-a)
    (fun j => by simpa [sub_eq_add_neg] using major j)
  rw [expectation_linear ps B 0 (fun j => (j.choose r : ℝ)) (fun _ => 0),
    expectation_choose] at h
  simpa [sub_eq_add_neg] using h

theorem signed_multiple_discrepancy (a : ℤ) (M d : ℕ) (hd : 0 < d) :
    |(((interval a M).filter (fun x => (d:ℤ) ∣ x)).card : ℝ) - M/d| ≤ 1 := by
  have hp : 0 < (d:ℚ) := by exact_mod_cast hd
  have h := Int.Ioc_filter_dvd_card a (a+M) (show (0:ℤ)<d by exact_mod_cast hd)
  push_cast at h
  have hle : (a:ℚ)/d ≤ (a+M:ℚ)/d := by
    apply div_le_div_of_nonneg_right _ hp.le
    linarith [Nat.cast_nonneg (α := ℚ) M]
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hle))] at h
  change |(((Ioc a (a+M)).filter (fun x => (d:ℤ) ∣ x)).card : ℝ) - M/d| ≤ 1
  have hq : (((Ioc a (a+M)).filter (fun x => (d:ℤ) ∣ x)).card : ℚ) =
      ⌊((a:ℚ)+M)/d⌋ - (⌊(a:ℚ)/d⌋:ℚ) := by exact_mod_cast h
  have aux := Int.floor_le (((a:ℚ)+M)/d)
  have aux' := Int.lt_floor_add_one (((a:ℚ)+M)/d)
  have h1 := Int.floor_le ((a:ℚ)/d)
  have h2 := Int.lt_floor_add_one ((a:ℚ)/d)
  rw [add_div] at aux aux' hq
  have hdist : |(((Ioc a (a+M)).filter (fun x => (d:ℤ) ∣ x)).card:ℚ)-M/d| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have lift := (Rat.cast_le (K := ℝ)).2 hdist
  push_cast at lift
  exact lift

/-- Each monomial records a distinct base and one activation index per factor. -/
def momentTerms (depth : ℕ → ℕ) : List ℕ → ℕ → List (List (ℕ × ℕ))
  | [], 0 => [[]]
  | [], _+1 => []
  | _ :: _, 0 => [[]]
  | p :: ps, r+1 => momentTerms depth ps (r+1) ++
      (List.range (depth p)).flatMap (fun i => (momentTerms depth ps r).map ((p,i) :: ·))

noncomputable def termValue (w : ℕ → ℕ → ℝ) (t : List (ℕ × ℕ)) : ℝ :=
  (t.map (fun u => w u.1 u.2)).prod

theorem termValue_cons (w : ℕ → ℕ → ℝ) (u : ℕ×ℕ) (t : List (ℕ×ℕ)) :
    termValue w (u::t) = w u.1 u.2 * termValue w t := by simp [termValue]

theorem termValue_nonneg {w : ℕ → ℕ → ℝ} (pos : ∀ p i, 0 ≤ w p i) (t : List (ℕ×ℕ)) :
    0 ≤ termValue w t := by
  induction t with
  | nil => simp [termValue]
  | cons u t ih => rw [termValue_cons]; exact mul_nonneg (pos _ _) ih

theorem momentTerms_expand (depth : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (ps : List ℕ) (r : ℕ) :
    ((momentTerms depth ps r).map (termValue w)).sum =
      elementary (ps.map (fun p => ∑ i ∈ range (depth p), w p i)) r := by
  induction ps generalizing r with
  | nil => cases r <;> simp [momentTerms,termValue,elementary]
  | cons p ps ih =>
    cases r with
    | zero => simp [momentTerms,termValue,elementary]
    | succ r =>
      simp only [momentTerms,List.map_append,List.sum_append,List.map_cons,elementary,ih]
      congr 1
      simp only [List.map_flatMap,List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,Function.comp_def]
      simp only [termValue_cons,List.sum_map_mul_left,List.sum_map_mul_right,ih]
      rw [← List.sum_toFinset _ List.nodup_range]
      rw [show (List.range (depth p)).toFinset = range (depth p) by ext; simp]

theorem momentTerms_labels {depth : ℕ → ℕ} {ps : List ℕ} (nd : ps.Nodup)
    {r : ℕ} {t : List (ℕ × ℕ)} (ht : t ∈ momentTerms depth ps r) :
    t.length = r ∧ (t.map Prod.fst).Nodup ∧
      ∀ u ∈ t, u.1 ∈ ps ∧ u.2 < depth u.1 := by
  induction ps generalizing r t with
  | nil => cases r <;> simp_all [momentTerms]
  | cons p ps ih =>
    obtain ⟨hn,nd'⟩ := List.nodup_cons.mp nd
    cases r with
    | zero => simp_all [momentTerms]
    | succ r =>
      simp only [momentTerms,List.mem_append,List.mem_flatMap,List.mem_range,List.mem_map] at ht
      rcases ht with h | ⟨i,hi,l,hl,rfl⟩
      · obtain ⟨len,ndt,sub⟩ := ih nd' h
        exact ⟨len,ndt,fun u hu => ⟨List.mem_cons_of_mem _ (sub u hu).1,(sub u hu).2⟩⟩
      · obtain ⟨len,ndt,sub⟩ := ih nd' hl
        refine ⟨by simp [len],List.nodup_cons.mpr ⟨?_,ndt⟩,?_⟩
        · intro hm
          obtain ⟨x,hx,eq⟩ := List.mem_map.mp hm
          apply hn
          change x.1 = p at eq
          rw [← eq]; exact (sub x hx).1
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨List.mem_cons_self,hi⟩
          · exact ⟨List.mem_cons_of_mem _ (sub x hx).1,(sub x hx).2⟩

/-- Both cofactor count estimates apply term by term before summing the moment. -/
theorem source_moment_count_ratio {ι : Type*} (terms : Finset ι) (w q count : ι → ℝ)
    {ν ρ J D E mass F : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) (hD : 0 < D) (hE : 0 ≤ E)
    (hF : 0 ≤ F) (exchange : D ≤ ρ*J) (hw : ∀ i ∈ terms, 0 ≤ w i) (hq : ∀ i ∈ terms, 0 < q i)
    (cut : ∀ i ∈ terms, 0 < count i → q i*J ≤ ν)
    (plain : ∀ i ∈ terms, count i ≤ ν/q i)
    (sieved : ∀ i ∈ terms, count i ≤ F*ρ*ν/q i+E)
    (hm : ∑ i ∈ terms, w i/q i ≤ mass) :
    (∑ i ∈ terms, w i*count i)/(ν*ρ) ≤ mass * min (1/ρ) (F+E/D) := by
  let B := min (1/ρ) (F+E/D)
  have hb : 0 ≤ B := le_min (by positivity) (by positivity)
  apply (div_le_iff₀ (mul_pos hν hρ)).2
  calc
    _ ≤ ∑ i ∈ terms, (w i/q i)*(B*(ν*ρ)) := by
      apply sum_le_sum
      intro i hi
      have qp := hq i hi
      by_cases active : 0 < count i
      swap
      · exact (mul_nonpos_of_nonneg_of_nonpos (hw i hi) (le_of_not_gt active)).trans
          (mul_nonneg (div_nonneg (hw i hi) qp.le) (mul_nonneg hb (mul_nonneg hν.le hρ.le)))
      have qe : q i*D ≤ ν*ρ := by
        nlinarith [mul_le_mul_of_nonneg_left exchange qp.le,
          mul_le_mul_of_nonneg_right (cut i hi active) hρ.le]
      have cc : count i * q i/(ν*ρ) ≤ B := by
        apply le_min
        · apply (div_le_div_iff₀ (mul_pos hν hρ) hρ).2
          nlinarith [mul_le_mul_of_nonneg_right ((le_div_iff₀ qp).1 (plain i hi)) hρ.le]
        · apply (div_le_iff₀ (mul_pos hν hρ)).2
          have s := mul_le_mul_of_nonneg_right (sieved i hi) qp.le
          rw [add_mul,div_mul_cancel₀ _ qp.ne'] at s
          have qe' := mul_le_mul_of_nonneg_left qe (div_nonneg hE hD.le)
          have simpE : E/D*(q i*D) = E*q i := by field_simp; ring
          rw [simpE] at qe'
          linarith
      have ww := mul_le_mul_of_nonneg_left ((div_le_iff₀ (mul_pos hν hρ)).1 cc) (hw i hi)
      rw [div_mul_eq_mul_div, le_div_iff₀ qp]
      linarith
    _ = (∑ i ∈ terms, w i/q i)*(B*(ν*ρ)) := (sum_mul ..).symm
    _ ≤ mass*(B*(ν*ρ)) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by ring

theorem source_moment_count {ι : Type*} (terms : Finset ι) (w q count : ι → ℝ)
    {ν ρ J D E mass : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) (hD : 0 < D) (hE : 0 ≤ E)
    (exchange : D ≤ ρ*J) (hw : ∀ i ∈ terms, 0 ≤ w i) (hq : ∀ i ∈ terms, 0 < q i)
    (cut : ∀ i ∈ terms, 0 < count i → q i*J ≤ ν)
    (plain : ∀ i ∈ terms, count i ≤ ν/q i)
    (sieved : ∀ i ∈ terms, count i ≤ ρ*ν/q i+E)
    (hm : ∑ i ∈ terms, w i/q i ≤ mass) :
    (∑ i ∈ terms, w i*count i)/(ν*ρ) ≤ mass * min (1/ρ) (1+E/D) := by
  apply source_moment_count_ratio terms w q count hν hρ hD hE zero_le_one exchange hw hq cut plain _ hm
  simpa only [one_mul] using sieved

noncomputable def multipleIndicator (q : ℕ) (x : ℤ) : ℝ :=
  if (q:ℤ) ∣ x then 1 else 0

def termDivisor (t : List (ℕ × ℕ)) : ℕ := (t.map (fun u => u.1^(u.2+1))).prod

theorem termDivisor_coprime {t : List (ℕ × ℕ)} {p : ℕ} (hp : p.Prime)
    (pr : ∀ u ∈ t, u.1.Prime ∧ p ≠ u.1) : p.Coprime (termDivisor t) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  exact ((Nat.coprime_primes hp (pr u hu).1).2 (pr u hu).2).pow_right _

theorem termDivisor_positive {t : List (ℕ × ℕ)} (pr : ∀ u ∈ t, u.1.Prime) :
    0 < termDivisor t := by
  induction t with
  | nil => decide
  | cons u t ih =>
    exact Nat.mul_pos (pow_pos (pr u List.mem_cons_self).pos _)
      (ih (fun u hu => pr _ (List.mem_cons_of_mem _ hu)))

theorem cofactor_cutoff (k d m r : ℕ) (hk : 0 < k) (hd : d ∣ k) (C T : Finset ℕ)
    (size : m ≤ (k.primeFactors \ C).card) (used : T.card ≤ r)
    (cop : ∀ p ∈ k.primeFactors \ T, p.Coprime d) :
    d * outsideProduct C (m-r) ≤ k := by
  have card := le_card_sdiff T (k.primeFactors \ C)
  obtain ⟨S,sub,hs⟩ := exists_subset_card_eq (by omega : m-r ≤ ((k.primeFactors \ C) \ T).card)
  have sf : S ⊆ k.primeFactors := fun p hp => (mem_sdiff.mp (mem_sdiff.mp (sub hp)).1).1
  have pc : Disjoint C S := disjoint_left.mpr fun p hp hs' =>
    (mem_sdiff.mp (mem_sdiff.mp (sub hs')).1).2 hp
  have ps := outsideProduct_le pc (fun p hp => Nat.prime_of_mem_primeFactors (sf hp))
  rw [hs] at ps
  have ds := (prod_dvd_prod_of_subset S k.primeFactors id sf).trans (Nat.prod_primeFactors_dvd k)
  have cd : Nat.Coprime d (∏ p ∈ S, p) := Nat.coprime_prod_right_iff.mpr
    (fun p hp => (cop p (mem_sdiff.mpr ⟨sf hp,(mem_sdiff.mp (sub hp)).2⟩)).symm)
  exact (Nat.mul_le_mul_left d ps).trans (Nat.le_of_dvd hk (cd.mul_dvd_of_dvd_of_dvd hd ds))

theorem multipleIndicator_mul {p q : ℕ} (hc : p.Coprime q) (x : ℤ) :
    multipleIndicator p x * multipleIndicator q x = multipleIndicator (p*q) x := by
  have h : p*q ∣ x.natAbs ↔ p ∣ x.natAbs ∧ q ∣ x.natAbs :=
    ⟨fun h => ⟨(dvd_mul_right p q).trans h,(dvd_mul_left q p).trans h⟩,
     fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [multipleIndicator, Int.natCast_dvd, h]
  split_ifs <;> simp_all

theorem termValue_on_site (w : ℕ → ℕ → ℝ) (t : List (ℕ × ℕ)) (x : ℤ)
    (nd : (t.map Prod.fst).Nodup) (pr : ∀ u ∈ t, u.1.Prime) :
    termValue (fun p i => w p i*multipleIndicator (p^(i+1)) x) t =
      termValue w t * multipleIndicator (termDivisor t) x := by
  induction t with
  | nil => simp [termValue,termDivisor,multipleIndicator]
  | cons u t ih =>
    obtain ⟨hn,nt⟩ := List.nodup_cons.mp nd
    have ht (v) (hv : v ∈ t) := pr v (List.mem_cons_of_mem _ hv)
    have cp := termDivisor_coprime (pr u List.mem_cons_self) (t := t) (fun v hv =>
      ⟨ht v hv,fun eq => hn (List.mem_map.mpr ⟨v,hv,eq.symm⟩)⟩)
    simp only [termValue_cons]
    rw [show termDivisor (u::t) = u.1^(u.2+1)*termDivisor t by simp [termDivisor]]
    rw [ih nt ht,← multipleIndicator_mul (cp.pow_left (u.2+1)) x]
    ring

theorem termValue_reciprocal (w : ℕ → ℕ → ℝ) (t : List (ℕ × ℕ)) :
    termValue (fun p i => w p i/(p:ℝ)^(i+1)) t = termValue w t/(termDivisor t:ℝ) := by
  induction t with
  | nil => simp [termValue,termDivisor]
  | cons u t ih =>
    simp only [termValue_cons]
    rw [show termDivisor (u::t) = u.1^(u.2+1)*termDivisor t by simp [termDivisor]]
    rw [ih]; push_cast; ring

/-- Inclusion-exclusion with a simultaneous outside divisor. The main term is
the interval length times its reciprocal divisor and the exact-class density. -/
theorem exact_discrepancy_of_multiples (a : ℤ) (M : ℕ) (center radius : ℝ)
    (base : ∀ q : ℕ, 0 < q →
      |(((interval a M).filter (fun x => (q:ℤ) ∣ x)).card:ℝ)-M/q+center| ≤ radius)
    (C : Finset ℕ) (e : ℕ → ℕ)
    (pr : ∀ p ∈ C, Nat.Prime p) (q : ℕ) (hq : 0 < q)
    (cop : ∀ p ∈ C, p.Coprime q) :
    |(∑ x ∈ interval a M, (exactClass C e x : ℝ)*multipleIndicator q x) -
      (M/q:ℝ)*(∏ p ∈ C, ((1-1/(p:ℝ))/(p:ℝ)^(e p))) + (if C=∅ then center else 0)| ≤ radius*2^C.card := by
  classical
  induction C using Finset.induction_on generalizing q with
  | empty =>
    simpa [exactClass, multipleIndicator, ← sum_filter] using base q hq
  | @insert p C hp ih =>
    have pp := pr p (mem_insert_self _ _)
    have cq := cop p (mem_insert_self _ _)
    have pr' : ∀ i ∈ C, Nat.Prime i := fun i hi => pr i (mem_insert_of_mem hi)
    have hb (z : ℕ) := ih pr' (p^z*q) (Nat.mul_pos (pow_pos pp.pos _) hq)
      (fun i hi => ((Nat.coprime_primes (pr' i hi) pp).2
        (fun he => hp (he ▸ hi))).pow_right z |>.mul_right (cop i (mem_insert_of_mem hi)))
    have h₀ := hb (e p)
    have h₁ := hb (e p + 1)
    have term (x : ℤ) : (exactClass (insert p C) e x : ℝ)*multipleIndicator q x =
        (exactClass C e x : ℝ)*multipleIndicator (p^(e p)*q) x -
        (exactClass C e x : ℝ)*multipleIndicator (p^(e p+1)*q) x := by
      rw [← multipleIndicator_mul (cq.pow_left _) x, ← multipleIndicator_mul (cq.pow_left _) x]
      have split : exactClass (insert p C) e x = exactClass {p} e x * exactClass C e x := by
        simp [exactClass,prod_insert hp]
      rw [split,Int.cast_mul]
      have one := exactClass_inclusion_exclusion {p} e {x}
      have first : exactClass {p} e x = activation p (e p) x - activation p (e p+1) x := by
        have ps : ({p} : Finset ℕ).powerset = {∅,{p}} := by
          ext T
          simp [subset_singleton_iff]
        have hn : (∅ : Finset ℕ) ∉ ({ {p} } : Finset (Finset ℕ)) := by
          simpa only [mem_singleton] using (singleton_ne_empty p).symm
        simpa [ps,sum_insert hn,sub_eq_add_neg,add_comm] using one
      rw [first,Int.cast_sub]
      have ha (z : ℕ) : (activation p z x : ℝ) = multipleIndicator (p^z) x := by
        unfold activation multipleIndicator
        push_cast
        split_ifs <;> norm_num
      rw [ha, ha]
      ring
    simp_rw [term]
    rw [sum_sub_distrib, prod_insert hp, card_insert_of_not_mem hp, pow_succ (2:ℝ) C.card]
    push_cast at h₀ h₁
    have pq : (p:ℝ) ≠ 0 := by exact_mod_cast pp.ne_zero
    have qq : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have alg (Z : ℝ) :
        (M:ℝ)/q*((1-1/p)/p^(e p)*Z) =
        (M:ℝ)/(p^(e p)*q)*Z - (M:ℝ)/(p^(e p+1)*q)*Z := by
      rw [pow_succ]; field_simp; ring
    rw [alg, if_neg (insert_ne_empty _ _),add_zero]
    apply abs_le.mpr
    rcases abs_le.mp h₀ with ⟨l₀,u₀⟩
    rcases abs_le.mp h₁ with ⟨l₁,u₁⟩
    constructor <;> linarith

theorem signed_exact_discrepancy (a : ℤ) (M : ℕ) (C : Finset ℕ) (e : ℕ → ℕ)
    (pr : ∀ p ∈ C, Nat.Prime p) (q : ℕ) (hq : 0 < q)
    (cop : ∀ p ∈ C, p.Coprime q) :
    |(∑ x ∈ interval a M, (exactClass C e x : ℝ)*multipleIndicator q x) -
      (M/q:ℝ)*(∏ p ∈ C, ((1-1/(p:ℝ))/(p:ℝ)^(e p)))| ≤ 2^C.card := by
  simpa using exact_discrepancy_of_multiples a M 0 1
    (fun d hd => by simpa using signed_multiple_discrepancy a M d hd) C e pr q hq cop

theorem prefix_exact_discrepancy (M : ℕ) (C : Finset ℕ) (non : C.Nonempty)
    (pr : ∀ p ∈ C, Nat.Prime p) (q : ℕ) (hq : 0 < q) (cop : ∀ p ∈ C, p.Coprime q) :
    |(∑ x ∈ interval 0 M, (exactClass C (fun _ => 0) x : ℝ)*multipleIndicator q x) -
      (M/q:ℝ)*(∏ p ∈ C, (1-1/(p:ℝ)))| ≤ 2^(C.card-1) := by
  have base (d : ℕ) (hd : 0 < d) :
      |(((interval 0 M).filter (fun x => (d:ℤ) ∣ x)).card:ℝ)-M/d+1/2| ≤ 1/2 := by
    rw [prefix_multiples M d hd]
    have pos : (0:ℝ)<d := by exact_mod_cast hd
    have lo : ((M/d:ℕ):ℝ) ≤ (M:ℝ)/d :=
      (le_div_iff₀ pos).2 (by exact_mod_cast Nat.div_mul_le_self M d)
    have hi : (M:ℝ)/d < ((M/d:ℕ):ℝ)+1 :=
      (div_lt_iff₀ pos).2 (by rw [mul_comm]; exact_mod_cast Nat.lt_mul_div_succ M hd)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have est := exact_discrepancy_of_multiples 0 M (1/2) (1/2) base C (fun _ => 0) pr q hq cop
  simp only [if_neg non.ne_empty,add_zero,pow_zero,div_one] at est
  have hc := card_pos.mpr non
  conv at est => rhs; rw [show C.card = (C.card-1)+1 by omega,pow_succ]
  linarith

theorem assigned_counts (N : ℕ) (X : Finset ℤ) (sub : X ⊆ interval 0 N)
    (C : Finset ℕ) (non : C.Nonempty) (pr : ∀ p ∈ C, Nat.Prime p)
    (exactOn : ∀ x ∈ X, exactClass C (fun _ => 0) x = 1)
    (d : ℕ) (hd : 0 < d) (cop : ∀ p ∈ C, p.Coprime d) :
    let n : ℝ := ((X.filter (fun x => (d:ℤ) ∣ x)).card : ℝ)
    n ≤ N/d ∧ n ≤ (∏ p ∈ C, (1-1/(p:ℝ)))*N/d + 2^(C.card-1) := by
  have hf : X.filter (fun x => (d:ℤ) ∣ x) ⊆ (interval 0 N).filter (fun x => (d:ℤ) ∣ x) :=
    filter_subset_filter _ sub
  have count := card_le_card hf
  rw [prefix_multiples N d hd] at count
  constructor
  · apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).2
    exact_mod_cast (Nat.mul_le_mul_right d count).trans (Nat.div_mul_le_self N d)
  · have bound := (abs_le.mp (prefix_exact_discrepancy N C non pr d hd cop)).2
    have lower : (((X.filter (fun x => (d:ℤ) ∣ x)).card):ℝ) ≤
        ∑ x ∈ interval 0 N, (exactClass C (fun _ => 0) x:ℝ)*multipleIndicator d x := by
      calc
        _ = ∑ x ∈ X, (exactClass C (fun _ => 0) x:ℝ)*multipleIndicator d x := by
          symm
          calc
            _ = ∑ x ∈ X, multipleIndicator d x := sum_congr rfl (fun x hx => by rw [exactOn x hx]; simp)
            _ = _ := by simp [multipleIndicator,← sum_filter]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => by
          rw [exactClass_indicator]; unfold multipleIndicator; split_ifs <;> norm_num)
    apply lower.trans
    calc
      _ ≤ (N:ℝ)/d*(∏ p ∈ C, (1-1/(p:ℝ)))+2^(C.card-1) := by linarith
      _ = _ := by ring

theorem partial_sieved_elementary_moment (depth : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (pos : ∀ p i, 0 ≤ w p i)
    (ps : List ℕ) (nd : ps.Nodup) (C B : Finset ℕ) (inc : B ⊆ C) (non : B.Nonempty)
    (pr : ∀ p ∈ C, p.Prime) (outside : ∀ p ∈ ps, p.Prime ∧ p ∉ C)
    (N m r : ℕ) (hN : 0 < N) (X : Finset ℤ) (sub : X ⊆ interval 0 N)
    (exactOn : ∀ x ∈ X, exactClass C (fun _ => 0) x = 1)
    (D : ℝ) (hD : 0 < D)
    (exchange : D ≤ (∏ p ∈ C, (1-1/(p:ℝ)))*(outsideProduct C (m-r):ℝ))
    (many : ∀ x ∈ X, m ≤ (x.natAbs.primeFactors \ C).card) :
    let ρ := ∏ p ∈ C, (1-1/(p:ℝ))
    (∑ x ∈ X, elementary (ps.map (fun p => ∑ i ∈ range (depth p),
      w p i*multipleIndicator (p^(i+1)) x)) r)/(N*ρ) ≤
      elementary (ps.map (fun p => ∑ i ∈ range (depth p), w p i/(p:ℝ)^(i+1))) r *
        min (1/ρ) ((∏ p ∈ B, (1-1/(p:ℝ)))/ρ+2^(B.card-1)/D) := by
  let ts := momentTerms depth ps r
  let label (i : Fin ts.length) := ts.get i
  let d (i : Fin ts.length) := termDivisor (label i)
  let wt (i : Fin ts.length) := termValue w (label i)
  let count (i : Fin ts.length) : ℝ := ((X.filter (fun x => (d i:ℤ) ∣ x)).card:ℝ)
  let ρ := ∏ p ∈ C, (1-1/(p:ℝ))
  have ρpos : 0 < ρ := prod_pos (fun p hp => sub_pos.mpr ((div_lt_one (by exact_mod_cast (pr p hp).pos)).2
    (by exact_mod_cast (pr p hp).one_lt)))
  have prop (i : Fin ts.length) := momentTerms_labels nd (show label i ∈ momentTerms depth ps r from List.get_mem _ _)
  have primes (i : Fin ts.length) (v) (hv : v ∈ label i) := (outside _ ((prop i).2.2 v hv).1).1
  have dp (i) := termDivisor_positive (primes i)
  have cop (i) (p) (hp : p ∈ C) : p.Coprime (d i) := termDivisor_coprime (pr p hp)
    (fun v hv => ⟨primes i v hv,fun he => (outside _ ((prop i).2.2 v hv).1).2 (he ▸ hp)⟩)
  have onB (x) (hx : x ∈ X) : exactClass B (fun _ => 0) x = 1 := by
    have orig := exactOn x hx
    rw [exactClass_indicator] at orig ⊢
    split_ifs at orig with ht
    · exact if_pos (fun p hp => ht p (inc hp))
    · contradiction
  let σ := ∏ p ∈ B, (1-1/(p:ℝ))
  have σpos : 0 < σ := prod_pos (fun p hp => sub_pos.mpr ((div_lt_one
    (by exact_mod_cast (pr p (inc hp)).pos)).2 (by exact_mod_cast (pr p (inc hp)).one_lt)))
  have cts (i) := assigned_counts N X sub B non (fun p hp => pr p (inc hp)) onB (d i) (dp i)
    (fun p hp => cop i p (inc hp))
  have idx (f : List (ℕ×ℕ) → ℝ) : ∑ i : Fin ts.length, f (label i) = (ts.map f).sum := by
    rw [← Fin.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map ts f)
  have num : (∑ x ∈ X, elementary (ps.map (fun p => ∑ i ∈ range (depth p),
      w p i*multipleIndicator (p^(i+1)) x)) r) = ∑ i, wt i*count i := by
    calc
      _ = ∑ x ∈ X, ∑ i, wt i*multipleIndicator (d i) x := by
        apply sum_congr rfl; intro x _
        rw [← momentTerms_expand,← idx]
        exact sum_congr rfl fun i _ => termValue_on_site w _ x (prop i).2.1 (primes i)
      _ = _ := by rw [sum_comm]; apply sum_congr rfl; intro i _; rw [← mul_sum]; simp [count,multipleIndicator,← sum_filter]
  have mass : ∑ i, wt i/(d i:ℝ) =
      elementary (ps.map (fun p => ∑ i ∈ range (depth p), w p i/(p:ℝ)^(i+1))) r := by
    rw [← momentTerms_expand,← idx]
    exact sum_congr rfl fun i _ => (termValue_reciprocal w _).symm
  rw [num]
  apply source_moment_count_ratio univ wt (fun i => (d i:ℝ)) count (hν := by exact_mod_cast hN)
    (hρ := ρpos) (hD := hD) (hE := by positivity) (hF := div_nonneg σpos.le ρpos.le)
    (exchange := exchange)
  · exact fun i _ => termValue_nonneg pos (label i)
  · intro i _; exact_mod_cast dp i
  · intro i _ hc
    dsimp [count] at hc
    obtain ⟨x,hx⟩ := card_pos.mp (by exact_mod_cast hc : 0 < (X.filter (fun x => (d i:ℤ) ∣ x)).card)
    obtain ⟨hX,div⟩ := mem_filter.mp hx
    have site := sub hX
    change x ∈ Ioc 0 (0+(N:ℤ)) at site
    obtain ⟨xp,xN⟩ := mem_Ioc.mp site
    have nx : (x.natAbs:ℤ) = x := by rw [Int.natCast_natAbs,abs_of_nonneg xp.le]
    have top : x.natAbs ≤ N := by exact_mod_cast (by omega : (x.natAbs:ℤ) ≤ N)
    let T := ((label i).map Prod.fst).toFinset
    have size : T.card ≤ r := by simp [T,List.toFinset_card_of_nodup (prop i).2.1,(prop i).1]
    have cut := cofactor_cutoff x.natAbs (d i) m r (by omega) (Int.natCast_dvd.mp div) C T (many x hX) size
      (fun p hp => termDivisor_coprime (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1)
        (fun v hv => ⟨primes i v hv,fun he => (mem_sdiff.mp hp).2 (List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨v,hv,he.symm⟩))⟩))
    exact_mod_cast cut.trans top
  · exact fun i _ => (cts i).1
  · intro i _
    simpa only [div_mul_cancel₀ _ ρpos.ne'] using (cts i).2
  · exact mass.le

theorem sieved_elementary_moment (depth : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (pos : ∀ p i, 0 ≤ w p i)
    (ps : List ℕ) (nd : ps.Nodup) (C : Finset ℕ) (non : C.Nonempty)
    (pr : ∀ p ∈ C, p.Prime) (outside : ∀ p ∈ ps, p.Prime ∧ p ∉ C)
    (N m r : ℕ) (hN : 0 < N) (X : Finset ℤ) (sub : X ⊆ interval 0 N)
    (exactOn : ∀ x ∈ X, exactClass C (fun _ => 0) x = 1)
    (many : ∀ x ∈ X, m ≤ (x.natAbs.primeFactors \ C).card) :
    let ρ := ∏ p ∈ C, (1-1/(p:ℝ))
    (∑ x ∈ X, elementary (ps.map (fun p => ∑ i ∈ range (depth p),
      w p i*multipleIndicator (p^(i+1)) x)) r)/(N*ρ) ≤
      elementary (ps.map (fun p => ∑ i ∈ range (depth p), w p i/(p:ℝ)^(i+1))) r *
        min (1/ρ) (1+2^(C.card-1)/exchangeBound C.card (m-r)) := by
  have boundPos := (by positivity : 0 < ((m-r+1).factorial:ℝ)/((C.card:ℝ)+1)).trans_le
    (exchangeBound_lower C.card (m-r))
  have density : 0 < ∏ p ∈ C, (1-1/(p:ℝ)) := prod_pos (fun p hp => sub_pos.mpr
    ((div_lt_one (by exact_mod_cast (pr p hp).pos)).2 (by exact_mod_cast (pr p hp).one_lt)))
  simpa only [div_self density.ne'] using partial_sieved_elementary_moment depth w pos ps nd C C
    Subset.rfl non pr outside N m r hN X sub exactOn _ boundPos (outsideProduct_exchange C (m-r) pr) many

/-- Source charge in units of the terminal weight, per unit of cofactor density. -/
theorem partial_source_moment_bound (depth : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (pos : ∀ p i, 0 ≤ w p i)
    (ps : List ℕ) (nd : ps.Nodup) (C S : Finset ℕ) (inc : S ⊆ C) (non : S.Nonempty)
    (pr : ∀ p ∈ C, p.Prime) (outside : ∀ p ∈ ps, p.Prime ∧ p ∉ C)
    (N r : ℕ) (hN : 0 < N) (X : Finset ℤ) (sub : X ⊆ interval 0 N)
    (exactOn : ∀ x ∈ X, exactClass C (fun _ => 0) x = 1)
    (a t massCap : ℝ) (ha : 0 ≤ a) (hr : 2 ≤ r) (hrm : r ≤ ⌊a⌋₊+1)
    (D : ℝ) (hD : 0 < D)
    (exchange : D ≤ (∏ p ∈ C, (1-1/(p:ℝ)))*(outsideProduct C (⌊a⌋₊+1-r):ℝ))
    (many : ∀ x ∈ X, ⌊a⌋₊+1 ≤ (x.natAbs.primeFactors \ C).card)
    (cap : ∀ x ∈ X, ∀ p ∈ ps, (∑ i ∈ range (depth p), w p i*multipleIndicator (p^(i+1)) x) ≤ 1)
    (mass : (ps.map (fun p => ∑ i ∈ range (depth p), w p i/(p:ℝ)^(i+1))).sum ≤ massCap*t)
    (fee : ℤ → ℝ) (charge : ∀ x ∈ X, fee x ≤ (ps.map (fun p => ∑ i ∈ range (depth p),
      w p i*multipleIndicator (p^(i+1)) x)).sum-a) :
    let ρ := ∏ p ∈ C, (1-1/(p:ℝ))
    let v := ⌊r*a/((r:ℝ)-1)⌋₊
    (∑ x ∈ X, fee x)/(N*ρ) ≤ (v-a)*(massCap*t)^r/(v.descFactorial r:ℝ) *
      min (1/ρ) ((∏ p ∈ S, (1-1/(p:ℝ)))/ρ+2^(S.card-1)/D) := by
  let ρ := ∏ p ∈ C, (1-1/(p:ℝ))
  let v := ⌊r*a/((r:ℝ)-1)⌋₊
  let V (x : ℤ) := ps.map (fun p => ∑ i ∈ range (depth p), w p i*multipleIndicator (p^(i+1)) x)
  let W := ps.map (fun p => ∑ i ∈ range (depth p), w p i/(p:ℝ)^(i+1))
  let corr := min (1/ρ) ((∏ p ∈ S, (1-1/(p:ℝ)))/ρ+2^(S.card-1)/D)
  have rp : 0 < ρ := prod_pos (fun p hp => sub_pos.mpr ((div_lt_one (by exact_mod_cast (pr p hp).pos)).2
    (by exact_mod_cast (pr p hp).one_lt)))
  have density : 0 < ∏ p ∈ S, (1-1/(p:ℝ)) := prod_pos (fun p hp => sub_pos.mpr
    ((div_lt_one (by exact_mod_cast (pr p (inc hp)).pos)).2 (by exact_mod_cast (pr p (inc hp)).one_lt)))
  have cp : 0 ≤ corr := le_min (by positivity) (by positivity)
  obtain ⟨hv,va,best⟩ := source_floor_majorant a ha r hr hrm
  change r ≤ v at hv
  change a ≤ (v:ℝ) at va
  have choosePos : 0 < (v.choose r:ℝ) := by exact_mod_cast Nat.choose_pos hv
  let B := ((v:ℝ)-a)/(v.choose r:ℝ)
  have bp : 0 ≤ B := div_nonneg (sub_nonneg.mpr va) choosePos.le
  have one (x : ℤ) (hx : x ∈ X) : fee x ≤ B*elementary (V x) r := by
    apply (charge x hx).trans
    apply rounded_source_moment _ _ a B r best
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    refine ⟨sum_nonneg (fun i _ => mul_nonneg (pos p i) ?_),cap x hx p hp⟩
    unfold multipleIndicator
    split_ifs <;> norm_num
  have wn : ∀ z ∈ W, 0 ≤ z := by
    intro z hz
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
    exact sum_nonneg (fun i _ => div_nonneg (pos p i) (by positivity))
  have factor : (0:ℝ) < r.factorial := by positivity
  have em : elementary W r ≤ (massCap*t)^r/(r.factorial:ℝ) := by
    apply (le_div_iff₀ factor).2
    rw [mul_comm]
    exact (elementary_moment W wn r).trans (pow_le_pow_left₀ (List.sum_nonneg wn) mass _)
  have sv := partial_sieved_elementary_moment depth w pos ps nd C S inc non pr outside N (⌊a⌋₊+1) r hN X sub exactOn D hD exchange many
  change (∑ x ∈ X, fee x)/(N*ρ) ≤ (v-a)*(massCap*t)^r/(v.descFactorial r:ℝ)*corr
  calc
    _ ≤ (∑ x ∈ X, B*elementary (V x) r)/(N*ρ) :=
      div_le_div_of_nonneg_right (sum_le_sum one) (by positivity)
    _ = B*((∑ x ∈ X, elementary (V x) r)/(N*ρ)) := by rw [← mul_sum,mul_div_assoc]
    _ ≤ B*(elementary W r*corr) := mul_le_mul_of_nonneg_left sv bp
    _ ≤ B*(((massCap*t)^r/(r.factorial:ℝ))*corr) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right em cp) bp
    _ = _ := by simp only [B,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]; ring

theorem source_moment_bound (depth : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (pos : ∀ p i, 0 ≤ w p i)
    (ps : List ℕ) (nd : ps.Nodup) (C : Finset ℕ) (non : C.Nonempty)
    (pr : ∀ p ∈ C, p.Prime) (outside : ∀ p ∈ ps, p.Prime ∧ p ∉ C)
    (N r : ℕ) (hN : 0 < N) (X : Finset ℤ) (sub : X ⊆ interval 0 N)
    (exactOn : ∀ x ∈ X, exactClass C (fun _ => 0) x = 1)
    (a t massCap : ℝ) (ha : 0 ≤ a) (hr : 2 ≤ r) (hrm : r ≤ ⌊a⌋₊+1)
    (many : ∀ x ∈ X, ⌊a⌋₊+1 ≤ (x.natAbs.primeFactors \ C).card)
    (cap : ∀ x ∈ X, ∀ p ∈ ps, (∑ i ∈ range (depth p), w p i*multipleIndicator (p^(i+1)) x) ≤ 1)
    (mass : (ps.map (fun p => ∑ i ∈ range (depth p), w p i/(p:ℝ)^(i+1))).sum ≤ massCap*t)
    (fee : ℤ → ℝ) (charge : ∀ x ∈ X, fee x ≤ (ps.map (fun p => ∑ i ∈ range (depth p),
      w p i*multipleIndicator (p^(i+1)) x)).sum-a) :
    let ρ := ∏ p ∈ C, (1-1/(p:ℝ))
    let v := ⌊r*a/((r:ℝ)-1)⌋₊
    (∑ x ∈ X, fee x)/(N*ρ) ≤ (v-a)*(massCap*t)^r/(v.descFactorial r:ℝ) *
      min (1/ρ) (1+2^(C.card-1)/exchangeBound C.card (⌊a⌋₊+1-r)) := by
  have boundPos := (by positivity : 0 < ((⌊a⌋₊+1-r+1).factorial:ℝ)/((C.card:ℝ)+1)).trans_le
    (exchangeBound_lower C.card (⌊a⌋₊+1-r))
  have density : 0 < ∏ p ∈ C, (1-1/(p:ℝ)) := prod_pos (fun p hp => sub_pos.mpr
    ((div_lt_one (by exact_mod_cast (pr p hp).pos)).2 (by exact_mod_cast (pr p hp).one_lt)))
  simpa only [div_self density.ne'] using partial_source_moment_bound depth w pos ps nd C C Subset.rfl
    non pr outside N r hN X sub exactOn a t massCap ha hr hrm _ boundPos
    (outsideProduct_exchange C _ pr) many cap mass fee charge

theorem exactClass_weighted_upper {ι : Type*} (I : Finset ℤ) (S : Finset ι)
    (A : ℤ → ℝ) (q : ι → ℕ) (weight : ι → ℝ) {y ρ E R mass : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ weight i) (hq : ∀ i ∈ S, 0 < q i) (hE : 0 ≤ E)
    (hR : 0 < R) (cut : ∀ i ∈ S, weight i ≠ 0 → (q i:ℝ) ≤ y/R)
    (count : ∀ i ∈ S, ∑ x ∈ I, A x * multipleIndicator (q i) x ≤ y*ρ/q i+E)
    (hm : ∑ i ∈ S, weight i/q i ≤ mass) (hfac : 0 ≤ y*(ρ+E/R)) :
    ∑ x ∈ I, A x * (∑ i ∈ S, weight i * multipleIndicator (q i) x) ≤
      y*mass*(ρ+E/R) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ S, weight i / q i * (y*(ρ+E/R)) := by
      apply sum_le_sum
      intro i hi
      by_cases zero : weight i = 0
      · simp [zero]
      simp_rw [mul_left_comm (A _) (weight i), ← mul_sum]
      apply (mul_le_mul_of_nonneg_left (count i hi) (hw i hi)).trans
      have pos : (0:ℝ) < q i := by exact_mod_cast hq i hi
      have hc := (le_div_iff₀ hR).1 (cut i hi zero)
      have hb : y*ρ/(q i)+E ≤ (y*(ρ+E/R))/(q i) := by
        apply (le_div_iff₀ pos).2
        field_simp
        apply (le_div_iff₀ hR).2
        nlinarith [mul_nonneg (sub_nonneg.mpr hc) hE]
      convert mul_le_mul_of_nonneg_left hb (hw i hi) using 1; ring
    _ = (∑ i ∈ S, weight i/q i)*(y*(ρ+E/R)) := (sum_mul ..).symm
    _ ≤ mass*(y*(ρ+E/R)) := mul_le_mul_of_nonneg_right hm hfac
    _ = _ := by ring

/-- Sum the signed exact-class payment, retaining its negative contributions. -/
theorem signed_payment_lower {ι : Type*} (I : Finset ι) (A U : ι → ℝ)
    {y ρ err H' err' K : ℝ} (hK : 0 < K)
    (lower : y*ρ-err ≤ ∑ x ∈ I, A x)
    (upper : ∑ x ∈ I, A x * U x ≤ y*H'*(ρ+err')) :
    y*ρ-err-y*H'*(ρ+err')/K ≤ ∑ x ∈ I, A x * (1-U x/K) := by
  simp_rw [mul_sub, mul_one, ← mul_div_assoc]
  rw [sum_sub_distrib, ← sum_div]
  exact sub_le_sub lower (div_le_div_of_nonneg_right upper hK.le)

theorem signed_carrier_coverage {ι : Type*} (a : ℤ) (M : ℕ)
    (C : Finset ℕ) (e : ℕ → ℕ) (pr : ∀ p ∈ C, p.Prime)
    (S : Finset ι) (q : ι → ℕ) (weight : ι → ℝ) (R : ℕ) (hr : 0 < R)
    (hw : ∀ i ∈ S, 0 ≤ weight i) (hq : ∀ i ∈ S, 0 < q i)
    (cop : ∀ i ∈ S, ∀ p ∈ C, p.Coprime (q i))
    (cut : ∀ i ∈ S, weight i ≠ 0 → q i ≤ M/((∏ p ∈ C, p^(e p))*R))
    (massCap : ℝ) (hm : ∑ i ∈ S, weight i/q i ≤ massCap) :
    let y := (M:ℝ)/((∏ p ∈ C, p^(e p):ℕ):ℝ)
    let ρ := ∏ p ∈ C, (1-1/(p:ℝ))
    y*ρ-2^C.card ≤ ∑ x ∈ interval a M, (exactClass C e x:ℝ) ∧
    (∑ x ∈ interval a M, (exactClass C e x:ℝ)*
      (∑ i ∈ S, weight i*multipleIndicator (q i) x)) ≤ y*massCap*(ρ+2^C.card/R) := by
  let P := ∏ p ∈ C, p^(e p)
  let ρ := ∏ p ∈ C, (1-1/(p:ℝ))
  let y := (M:ℝ)/P
  have pp : 0 < P := prod_pos (fun p hp => pow_pos (pr p hp).pos _)
  have pp' : (0:ℝ) < P := by exact_mod_cast pp
  have rr : (0:ℝ) < R := by exact_mod_cast hr
  have ρp : 0 < ρ := prod_pos (fun p hp => sub_pos.mpr ((div_lt_one (by exact_mod_cast (pr p hp).pos)).2
    (by exact_mod_cast (pr p hp).one_lt)))
  have main : (∏ p ∈ C, (1-1/(p:ℝ))/(p:ℝ)^(e p)) = ρ/(P:ℝ) := by
    simp only [ρ,P,prod_div_distrib,Nat.cast_prod,Nat.cast_pow]
  constructor
  · have lo := (abs_le.mp (signed_exact_discrepancy a M C e pr 1 (by decide) (by simp))).1
    simp only [multipleIndicator, Nat.cast_one,one_dvd,if_true,mul_one,div_one,main] at lo
    change y*ρ-_ ≤ _
    dsimp [y]; linarith [show (M:ℝ)/P*ρ=M*(ρ/P) by ring]
  · apply exactClass_weighted_upper _ S _ q weight (y := y) (ρ := ρ) (E := 2^C.card) hw hq (by positivity) rr _ _ hm
      (by dsimp [y]; positivity)
    · intro i hi nz
      apply (le_div_iff₀ rr).2
      apply (le_div_iff₀ pp').2
      have h := (Nat.le_div_iff_mul_le (Nat.mul_pos pp hr)).mp (cut i hi nz)
      exact_mod_cast (by simpa [mul_comm,mul_left_comm,mul_assoc] using h : q i*R*P ≤ M)
    · intro i hi
      have up := (abs_le.mp (signed_exact_discrepancy a M C e pr (q i) (hq i hi) (cop i hi))).2
      rw [main] at up
      change _ ≤ (M:ℝ)/P*ρ/q i+_
      linarith [show (M:ℝ)/(q i)*(ρ/P)=M/P*ρ/q i by ring]

/-- The bases selected by either branch of the actual assignment. -/
def members : Carrier.Choice → Finset ℕ
  | .ordinary ps => ps.toFinset
  | .anchor p ps => insert p ps.toFinset

theorem firstCross_subset (w : ℕ → ℝ) (s : ℝ) (ps : List ℕ) :
    Carrier.firstCross w s ps ⊆ ps := by
  induction ps generalizing s with
  | nil => simp [Carrier.firstCross]
  | cons p ps ih =>
    rw [Carrier.firstCross]
    split
    · simp
    · exact List.cons_subset_cons _ (ih _)

theorem weightOrder_subset (P : Profile) (k : ℕ) (ps : List ℕ) :
    Carrier.weightOrder P k ps ⊆ ps := by
  intro i hi
  unfold Carrier.weightOrder at hi
  exact List.mem_of_mem_filter ((List.mergeSort_perm _ _).mem_iff.mp hi)

theorem assigned_members (P : Profile) (k : ℕ) (c : Carrier.Choice)
    (hc : Carrier.assign P k = some c) : members c ⊆ k.primeFactors := by
  unfold Carrier.assign at hc
  split at hc
  · contradiction
  next pivot rest eqn =>
    have sub : pivot :: rest ⊆ k.primeFactors.toList := by
      intro i hi
      rw [← eqn, List.mem_reverse] at hi
      exact (List.mergeSort_perm _ _).mem_iff.mp hi
    intro i hi
    apply Finset.mem_toList.mp
    apply sub
    dsimp only at hc
    split at hc
    · cases hc
      exact List.mem_cons_of_mem _ (weightOrder_subset _ _ _
        (firstCross_subset _ _ _ (List.mem_toFinset.mp hi)))
    · cases hc
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact List.mem_cons_self
      · have hj := weightOrder_subset _ _ _ (firstCross_subset _ _ _ (List.mem_toFinset.mp hi))
        exact List.mem_cons_of_mem _ (List.tail_subset _ hj)

theorem assigned_source_class (P : Profile) {k : ℕ} (hk : 0 < k) {c : Carrier.Choice}
    (hc : Carrier.assign P k = some c) :
    exactClass (members c) (fun p => k.factorization p) k = 1 :=
  source_exactClass _ hk _ fun _ hi => Nat.prime_of_mem_primeFactors (assigned_members P k c hc hi)

/-- Taking out the full powers in the assignment leaves a sieved cofactor. -/
theorem assigned_cofactor_class (P : Profile) {k : ℕ} (hk : 0 < k) {c : Carrier.Choice}
    (hc : Carrier.assign P k = some c) :
    let A := CarrierLabel.atSource k 0 (members c)
    exactClass A.members (fun _ => 0) (k/A.modulus : ℕ) = 1 := by
  let A := CarrierLabel.atSource k 0 (members c)
  have primes : ∀ p ∈ members c, p.Prime := fun _ hi =>
    Nat.prime_of_mem_primeFactors (assigned_members P k c hc hi)
  exact A.cofactor_exact primes hk (CarrierLabel.source_matches _ _ _ hk primes)

noncomputable def paymentPrime (k : ℕ) : Carrier.Choice → ℕ
  | .ordinary ps => (Carrier.powerOrder ps.toFinset k).getLastD 0
  | .anchor pivot _ => pivot

noncomputable def assignedSources (P : Profile) (M : ℕ) (c : Carrier.Choice)
    (A : CarrierLabel) : Finset ℕ := by
  classical
  exact (Icc 1 M).filter (fun (k : ℕ) => (coefficient : ℝ) < P.score k ∧
    Carrier.assign P k = some c ∧ A = CarrierLabel.atSource k (paymentPrime k c) (members c))

/-- Cofactors of the positive sources assigned to a fixed choice and exact label. -/
noncomputable def assignedCofactors (P : Profile) (M : ℕ) (c : Carrier.Choice)
    (A : CarrierLabel) : Finset ℤ :=
  (assignedSources P M c A).image (fun k => ((k / A.modulus : ℕ) : ℤ))

theorem assignedCofactors_properties (P : Profile) (M : ℕ) (c : Carrier.Choice) (A : CarrierLabel)
    {x : ℤ} (hx : x ∈ assignedCofactors P M c A) :
    x ∈ interval 0 (M/A.modulus) ∧ exactClass A.members (fun _ => 0) x = 1 ∧
    ∀ p ∈ A.members, Nat.Prime p := by
  classical
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  obtain ⟨bounds,_,hc,he⟩ := mem_filter.mp hk
  obtain ⟨lo,hi⟩ := mem_Icc.mp bounds
  have hm := congrArg CarrierLabel.members he
  change A.members = members c at hm
  have primes : ∀ p ∈ A.members, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors
    (assigned_members P k c hc (hm ▸ hp))
  have mat : exactClass A.members A.exponent k = 1 := by
    conv_lhs => rw [he]
    exact CarrierLabel.source_matches _ _ _ lo (hm ▸ primes)
  refine ⟨mem_Ioc.mpr ⟨?_,?_⟩, A.cofactor_exact primes lo mat,primes⟩
  · exact_mod_cast Nat.div_pos (Nat.le_of_dvd lo (A.modulus_dvd primes lo mat)) (A.modulus_pos primes)
  · simpa using (show ((k/A.modulus:ℕ):ℤ) ≤ (M/A.modulus:ℕ) by exact_mod_cast Nat.div_le_div_right hi)

theorem assignedCofactors_counts (P : Profile) (M : ℕ) (c : Carrier.Choice) (A : CarrierLabel)
    (present : (assignedCofactors P M c A).Nonempty) (non : A.members.Nonempty)
    (d : ℕ) (hd : 0 < d) (cop : ∀ p ∈ A.members, p.Coprime d) :
    let N := M/A.modulus
    let n : ℝ := ((assignedCofactors P M c A).filter (fun x => (d:ℤ) ∣ x)).card
    n ≤ N/d ∧ n ≤ (∏ p ∈ A.members, (1-1/(p:ℝ)))*N/d + 2^(A.members.card-1) := by
  obtain ⟨x,hx⟩ := present
  exact assigned_counts _ _ (fun _ h => (assignedCofactors_properties _ _ _ _ h).1)
    _ non (assignedCofactors_properties _ _ _ _ hx).2.2
    (fun _ h => (assignedCofactors_properties _ _ _ _ h).2.1) d hd cop

/-- Sift by any nonempty subset of the internal bases, as in the ordinary mask rows. -/
theorem assigned_partial_sieve (P : Profile) (M : ℕ) (c : Carrier.Choice) (A : CarrierLabel)
    (present : (assignedCofactors P M c A).Nonempty) (B : Finset ℕ) (inc : B ⊆ A.members)
    (non : B.Nonempty) (d : ℕ) (hd : 0 < d) (cop : ∀ p ∈ B, p.Coprime d) :
    let N := M/A.modulus
    let n : ℝ := ((assignedCofactors P M c A).filter (fun x => (d:ℤ) ∣ x)).card
    n ≤ N/d ∧ n ≤ (∏ p ∈ B, (1-1/(p:ℝ)))*N/d + 2^(B.card-1) := by
  obtain ⟨x,hx⟩ := present
  apply assigned_counts _ _ (fun _ h => (assignedCofactors_properties _ _ _ _ h).1)
    _ non (fun p hp => (assignedCofactors_properties _ _ _ _ hx).2.2 p (inc hp)) _ d hd cop
  intro k hk
  have h := (assignedCofactors_properties _ _ _ _ hk).2.1
  rw [exactClass_indicator] at h ⊢
  split_ifs at h with ht
  · exact if_pos (fun p hp => ht p (inc hp))
  · contradiction

theorem assignedSources_recover (P : Profile) (M : ℕ) (c : Carrier.Choice) (A : CarrierLabel)
    {k : ℕ} (hk : k ∈ assignedSources P M c A) : k/A.modulus * A.modulus = k := by
  classical
  obtain ⟨bounds,_,hc,he⟩ := mem_filter.mp hk
  have lo := (mem_Icc.mp bounds).1
  have primes : ∀ p ∈ members c, p.Prime := fun _ hi =>
    Nat.prime_of_mem_primeFactors (assigned_members P k c hc hi)
  rw [he]
  apply Nat.div_mul_cancel
  exact CarrierLabel.modulus_dvd _ primes lo (CarrierLabel.source_matches _ _ _ lo primes)

theorem assignedCofactors_sum (P : Profile) (M : ℕ) (c : Carrier.Choice) (A : CarrierLabel)
    (f : ℤ → ℝ) :
    ∑ x ∈ assignedCofactors P M c A, f (x*A.modulus) =
      ∑ k ∈ assignedSources P M c A, f k := by
  classical
  have idk (k) (hk : k ∈ assignedSources P M c A) :
      ((k/A.modulus:ℕ):ℤ)*(A.modulus:ℤ) = k := by
    exact_mod_cast assignedSources_recover P M c A hk
  unfold assignedCofactors
  rw [sum_image]
  · exact sum_congr rfl (fun k hk => congrArg f (idk k hk))
  · intro i hi j hj eq
    have eq' := congrArg (fun x : ℤ => x * A.modulus) eq
    change ((i/A.modulus:ℕ):ℤ)*A.modulus = ((j/A.modulus:ℕ):ℤ)*A.modulus at eq'
    rw [idk i hi,idk j hj] at eq'
    exact_mod_cast eq'

theorem positive_source_assigned (P : Profile) {k : ℕ} (hk : 0 < k)
    (pos : (coefficient : ℝ) < P.score k) : ∃ c, Carrier.assign P k = some c := by
  have hscore := score_le_primeFactors P k hk
  obtain ⟨p,hp⟩ := (Finset.card_pos.mp (show 0 < k.primeFactors.card by
    by_contra! h; rw [Nat.le_zero.mp h] at hscore; norm_num [coefficient] at pos hscore; linarith))
  unfold Carrier.assign
  split
  next he =>
    have mem : p ∈ (Carrier.powerOrder k.primeFactors k).reverse := List.mem_reverse.mpr
      ((List.mergeSort_perm _ _).mem_iff.mpr (mem_toList.mpr hp))
    simp [he] at mem
  next pivot rest he =>
    dsimp only
    split <;> exact ⟨_,rfl⟩

noncomputable def sourceKey (P : Profile) (k : ℕ) : Carrier.Choice × CarrierLabel :=
  let c := (Carrier.assign P k).getD (.ordinary [])
  (c, CarrierLabel.atSource k (paymentPrime k c) (members c))

noncomputable def activeKeys (P : Profile) (M : ℕ) := by
  classical
  exact ((Icc (1:ℕ) M).filter fun (k : ℕ) => (coefficient:ℝ) < P.score k).image (sourceKey P)

theorem key_mem_sources (P : Profile) {k M : ℕ} (lo : 0 < k) (hi : k ≤ M)
    (pos : (coefficient:ℝ) < P.score k) :
    k ∈ assignedSources P M (sourceKey P k).1 (sourceKey P k).2 := by
  classical
  obtain ⟨c,hc⟩ := positive_source_assigned P lo pos
  apply mem_filter.mpr
  exact ⟨mem_Icc.mpr ⟨lo,hi⟩,pos,by simp [sourceKey,hc],rfl⟩

/-- Each positive source contributes its full excess exactly once. Only
the per-class transfers and the total target capacity remain hypotheses. -/
theorem hinge_of_assigned_transfers (P : Profile) (a : ℤ) (M : ℕ)
    (pay : Carrier.Choice × CarrierLabel → ℤ → ℝ)
    (transfer : ∀ K ∈ activeKeys P M,
      (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M K.1 K.2
        then max (P.score x-(coefficient:ℝ)) 0 else 0) ≤ ∑ x ∈ interval a M, pay K x)
    (capacity : ∀ x ∈ interval a M, ∑ K ∈ activeKeys P M, pay K x ≤ max (P.score x-1) 0) :
    ProfileHinge P a M := by
  classical
  apply Carrier.hinge_of_payments (activeKeys P M) P a M _ pay _ transfer capacity
  intro x hx
  obtain ⟨hx0,hxM⟩ := mem_Ioc.mp hx
  have idk : (x.natAbs:ℤ) = x := by rw [Int.natCast_natAbs,abs_of_nonneg hx0.le]
  have lo : 0 < x.natAbs := by omega
  have hi : x.natAbs ≤ M := by omega
  by_cases pos : (coefficient:ℝ) < P.score x
  · have pos' : (coefficient:ℝ) < P.score x.natAbs := by rwa [idk]
    have active : sourceKey P x.natAbs ∈ activeKeys P M :=
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,pos'⟩)
    have h := single_le_sum (f := fun K : Carrier.Choice × CarrierLabel =>
      if x.natAbs ∈ assignedSources P M K.1 K.2 then max (P.score x-(coefficient:ℝ)) 0 else 0)
      (fun i _ => by dsimp only; split_ifs; exact le_max_right ..; exact le_rfl) active
    simpa only [if_pos (key_mem_sources P lo hi pos')] using h
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt pos))]
    apply sum_nonneg
    intro i _
    split_ifs <;> exact le_rfl

/-- The reserve inequalities for a cofactor from either assignment branch.
The second bound applies to each exterior prime power dividing this cofactor. -/
theorem assigned_reserve (P : Profile) {M m : ℕ} (c : Carrier.Choice) (A : CarrierLabel)
    {x : ℤ} (hx : x ∈ assignedCofactors P M c A)
    (many : m ≤ (x.natAbs.primeFactors \ A.members).card) :
    outsideProduct A.members m ≤ M/A.modulus ∧
    ∀ p e : ℕ, p.Prime → p^e ∣ x.natAbs →
      p^e * outsideProduct A.members (m-1) ≤ M/A.modulus := by
  have fact := (assignedCofactors_properties P M c A hx).1
  obtain ⟨lo,hi⟩ := mem_Ioc.mp fact
  have eq : (x.natAbs:ℤ) = x := by rw [Int.natCast_natAbs,abs_of_nonneg lo.le]
  have pos : 0 < x.natAbs := by omega
  have top : x.natAbs ≤ M/A.modulus := by omega
  constructor
  · have h := cofactor_cutoff x.natAbs 1 m 0 pos (one_dvd _) A.members ∅ many (by simp)
      (fun _ _ => Nat.coprime_one_right _)
    simpa using h.trans top
  · intro p e pp dvd
    apply (cofactor_cutoff x.natAbs (p^e) m 1 pos dvd A.members {p} many (by simp) _).trans top
    intro i hi
    obtain ⟨mem,ne⟩ := mem_sdiff.mp hi
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors mem) pp).mpr
      (by simpa using ne)).pow_right e

end Erdos708W1.LowMass
