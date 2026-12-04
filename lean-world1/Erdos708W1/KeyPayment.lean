import Erdos708W1.ActiveKeys
import Erdos708W1.ReserveWindow
import Erdos708W1.SharedPayment
import Erdos708W1.Tail

namespace Erdos708W1.LowMass

open Finset Carrier

/-- The order is the carrier order, including components of weight zero. -/
noncomputable def earlier (P : Profile) (x : ℤ) (p : ℕ) : List ℕ :=
  (powerOrder P.primes x.natAbs).takeWhile (· != p)

noncomputable def primeIncrement (P : Profile) (x : ℤ) (p : ℕ) : ℝ :=
  if p ∈ P.primes then increment (((earlier P x p).map (component P x)).sum) (component P x p)
  else 0

private theorem increments_sum (w : ℕ → ℝ) (s : ℝ) (ps : List ℕ) (nd : ps.Nodup) :
    (∑ p ∈ ps.toFinset, increment (s + ((ps.takeWhile (· != p)).map w).sum) (w p)) =
      (payments s (ps.map w)).sum := by
  induction ps generalizing s with
  | nil => simp [payments]
  | cons q qs ih =>
    have hq := List.nodup_cons.mp nd
    rw [List.toFinset_cons, sum_insert (by simpa using hq.1)]
    simp only [List.map_cons,payments,List.sum_cons]
    simp only [List.takeWhile_cons,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
      List.map_nil,List.sum_nil,add_zero]
    congr 1
    rw [← ih _ hq.2]
    apply sum_congr rfl
    intro p hp
    have ne : q ≠ p := fun h => hq.1 (h ▸ List.mem_toFinset.mp hp)
    simp [ne,add_assoc]

theorem primeIncrement_sum (P : Profile) (x : ℤ) :
    ∑ p ∈ P.primes, primeIncrement P x p = max (P.score x - 1) 0 := by
  classical
  let ps := powerOrder P.primes x.natAbs
  have perm : ps.Perm P.primes.toList := List.mergeSort_perm _ _
  have bases : ps.toFinset = P.primes := by ext p; simpa using perm.mem_iff (a := p)
  rw [← target_payments_sum, ← increments_sum _ _ _ (perm.nodup_iff.mpr P.primes.nodup_toList),bases]
  apply sum_congr rfl
  intro p hp
  simp [primeIncrement,hp,earlier,ps]

theorem primeIncrement_nonneg (P : Profile) (x : ℤ) (p : ℕ) : 0 ≤ primeIncrement P x p := by
  unfold primeIncrement
  split
  · exact increment_nonneg (sum_nonneg fun i _ => by split <;> first | exact P.nonneg _ _ | rfl)
  · rfl

/-- Race and band prices use the same exterior window as the target weight in
their denominator. Parameters are fixed for a key across the target interval. -/
inductive PaymentRule where
  | race (lower : ℝ)
  | band (base cap probability : ℝ)

structure KeyPrice where
  rule : PaymentRule
  cutoff : ℕ
  price : ℝ

noncomputable def targetExterior (P : Profile) (K : Choice × CarrierLabel) (W : ℕ) (x : ℤ) :
    Finset ℕ :=
  ((earlier P x K.2.terminal).toFinset.filter (fun p => fullPower x.natAbs p ≤ W)) \ companions K

noncomputable def keyShare (P : Profile) (K : Choice × CarrierLabel) (t : KeyPrice)
    (x : ℤ) : ℝ :=
  if exactClass K.2.members K.2.exponent x = 1 then
    let E := targetExterior P K t.cutoff x
    let n := (companions K).card
    t.price * match t.rule with
      | .race l => race (range n) (fun j => ((j+1 : ℕ) : ℝ)*l) (∑ p ∈ E, component P x p)
      | .band b d a => a^n * (1-a)^((∑ p ∈ E, min (component P x p) d)/b)
  else 0

noncomputable def keyPayment (P : Profile) (K : Choice × CarrierLabel) (t : KeyPrice)
    (x : ℤ) : ℝ :=
  keyShare P K t x * primeIncrement P x K.2.terminal

/-- A unit budget for each paying prime bounds all the active key payments at x. -/
theorem keyPayment_capacity (P : Profile) (M : ℕ) (x : ℤ) (t : Choice × CarrierLabel → KeyPrice)
    (budget : ∀ p ∈ P.primes, ∑ K ∈ (activeKeys P M).filter (fun K => K.2.terminal = p),
        keyShare P K (t K) x ≤ 1) :
    ∑ K ∈ activeKeys P M, keyPayment P K (t K) x ≤ max (P.score x - 1) 0 := by
  classical
  calc
    _ = ∑ K ∈ activeKeys P M, ∑ p ∈ P.primes,
        if K.2.terminal = p then keyShare P K (t K) x * primeIncrement P x p else 0 := by
      apply sum_congr rfl
      intro K _
      by_cases h : K.2.terminal ∈ P.primes <;> simp [keyPayment,h,primeIncrement]
    _ = ∑ p ∈ P.primes, (∑ K ∈ (activeKeys P M).filter (fun K => K.2.terminal = p),
        keyShare P K (t K) x) * primeIncrement P x p := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_mul,sum_filter]
    _ ≤ ∑ p ∈ P.primes, primeIncrement P x p := sum_le_sum fun p hp =>
      (mul_le_mul_of_nonneg_right (budget p hp) (primeIncrement_nonneg ..)).trans_eq (one_mul _)
    _ = _ := primeIncrement_sum P x

noncomputable def matchingTargets (K : Choice × CarrierLabel) (a : ℤ) (M : ℕ) : Finset ℤ :=
  (interval a M).filter fun x => exactClass K.2.members K.2.exponent x = 1

/-- Jensen transfer at a single key. The signed target mean uses the very
same exact class, earlier primes and cutoff as its payment. -/
theorem race_key_transfer (P : Profile) (K : Choice × CarrierLabel) (a : ℤ) (M W : ℕ)
    (l price δ μ U : ℝ) (hl : 0 < l) (hp : 0 ≤ price) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ)
    (mean : ∑ x ∈ matchingTargets K a M, ∑ p ∈ targetExterior P K W x, component P x p ≤
      (matchingTargets K a M).card * μ)
    (incrementBound : ∀ x ∈ matchingTargets K a M, δ ≤ primeIncrement P x K.2.terminal)
    (source : (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M K.1 K.2 then
      max (P.score x - (coefficient : ℝ)) 0 else 0) ≤ U)
    (priced : U ≤ price * δ * ((matchingTargets K a M).card *
      race (range (companions K).card) (fun i => ((i+1 : ℕ) : ℝ)*l) μ)) :
    (∑ x ∈ interval 0 M, if x.natAbs ∈ assignedSources P M K.1 K.2 then
      max (P.score x - (coefficient : ℝ)) 0 else 0) ≤
      ∑ x ∈ interval a M, keyPayment P K ⟨.race l,W,price⟩ x := by
  classical
  let Y := fun x => ∑ p ∈ targetExterior P K W x, component P x p
  let I := range (companions K).card
  let r := fun i => ((i+1 : ℕ) : ℝ)*l
  have pos (i : ℕ) : 0 < r i := by dsimp [r]; positivity
  have nn (x : ℤ) : 0 ≤ Y x := sum_nonneg fun p _ =>
    sum_nonneg fun i _ => by split <;> first | exact P.nonneg _ _ | rfl
  have hm := race_mean I r (fun i _ => pos i) (matchingTargets K a M) Y
    (fun x _ => nn x) hμ mean
  apply (source.trans priced).trans
  apply (mul_le_mul_of_nonneg_left hm (mul_nonneg hp hδ)).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ x ∈ matchingTargets K a M, price * race I r (Y x) * primeIncrement P x K.2.terminal := by
      apply sum_le_sum
      intro x hx
      have hr : 0 ≤ race I r (Y x) := prod_nonneg fun i _ =>
        div_nonneg (pos i).le (add_nonneg (pos i).le (nn x))
      have := mul_le_mul_of_nonneg_left (incrementBound x hx) (mul_nonneg hp hr)
      linarith only [this, mul_right_comm price δ (race I r (Y x))]
    _ = _ := by
      rw [matchingTargets,sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases hit : exactClass K.2.members K.2.exponent x = 1 <;>
        simp [keyPayment,keyShare,hit,Y,I,r]
/-- Filter before erasing the payment prime. The branch tag distinguishes
ordinary keys from the anchored family at the same target and prime. -/
noncomputable def matchingFamily (P : Profile) (M : ℕ) (x : ℤ) (p : ℕ)
    (branch : Option ℕ) : Finset (Choice × CarrierLabel) := by
  classical
  exact (activeKeys P M).filter fun K => exactClass K.2.members K.2.exponent x = 1 ∧
    K.2.terminal = p ∧ anchorPrime K.1 = branch

theorem matchingFamily_sum (P : Profile) (M : ℕ) (x : ℤ) {p : ℕ} (hp : p ≠ 0)
    (b : Option ℕ) (F : Finset (Choice × CarrierLabel)) (sub : F ⊆ matchingFamily P M x p b)
    (v : Finset ℕ → ℝ) : ∑ K ∈ F, v (companions K) = ∑ C ∈ F.image companions, v C := by
  classical
  symm
  apply sum_image
  intro K hK L hL eqn
  obtain ⟨hk,hit,t,a⟩ := mem_filter.mp (sub hK)
  obtain ⟨hl,hit',u,b'⟩ := mem_filter.mp (sub hL)
  exact matching_companions_injective P hk hl hit hit' (t.trans u.symm) (t ▸ hp)
    (a.trans b'.symm) eqn

private theorem family_antichain (P : Profile) (M : ℕ) (x : ℤ) {p : ℕ} (hp : p ≠ 0)
    (b : Option ℕ) (F : Finset (Choice × CarrierLabel)) (sub : F ⊆ matchingFamily P M x p b)
    (C : Finset ℕ) (hc : C ∈ F.image companions) (D : Finset ℕ) (hd : D ∈ F.image companions)
    (incl : C ⊆ D) : C = D := by
  classical
  obtain ⟨K,hK,rfl⟩ := mem_image.mp hc
  obtain ⟨L,hL,rfl⟩ := mem_image.mp hd
  obtain ⟨hk,hit,t,_⟩ := mem_filter.mp (sub hK)
  obtain ⟨hl,hit',u,_⟩ := mem_filter.mp (sub hL)
  exact companions_antichain P hk hl hit hit' (t.trans u.symm) (t ▸ hp) incl
theorem matching_band_capacity (P : Profile) (M : ℕ) (x : ℤ) {p : ℕ} (hp : p ≠ 0)
    (F : Finset (Choice × CarrierLabel)) (keys : F ⊆ matchingFamily P M x p (some p))
    (S : Finset ℕ) (E : Finset ℕ → Finset ℕ) (w : ℕ → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (d : Finset ℕ → ℝ)
    (hd : ∀ C ∈ F.image companions, b ≤ d C)
    (sub : ∀ C ∈ F.image companions, C ⊆ E C ∧ E C ⊆ S)
    (selected : ∀ C ∈ F.image companions, ∀ i ∈ C, b ≤ w i)
    (nested : ∀ C ∈ F.image companions, ∀ D ∈ F.image companions, E C ⊆ E D ∨ E D ⊆ E C)
    :
    ∑ K ∈ F, a^(companions K).card * (1-a)^((∑ i ∈ E (companions K) \ companions K,
      min (w i) (d (companions K)))/b) ≤ 1 := by
  exact (matchingFamily_sum P M x hp _ F keys (fun C =>
    a^C.card * (1-a)^((∑ i ∈ E C \ C, min (w i) (d C))/b))).le.trans
      (band_prices_sum S _ E w hw ha ha1 hb d hd sub selected nested (fun C hc D hd lt =>
        lt.2 ((family_antichain P M x hp _ F keys C hc D hd lt.1).symm ▸ Subset.rfl)))

theorem matching_ordinary_capacity (P : Profile) (M : ℕ) (x : ℤ) {p : ℕ} (hp : p ≠ 0)
    (F : Finset (Choice × CarrierLabel)) (keys : F ⊆ matchingFamily P M x p none)
    (S : Finset ℕ) (w : ℕ → ℝ) (pos : ∀ i ∈ S, 0 < w i)
    (sub : ∀ C ∈ F.image companions, C ⊆ S)
    (l Y : Finset ℕ → ℝ) (hl : ∀ C ∈ F.image companions, 0 < l C)
    (rates : ∀ C ∈ F.image companions, ∀ i ∈ C, l C ≤ w i)
    (outside : ∀ C ∈ F.image companions, ∑ i ∈ S \ C, w i ≤ Y C) :
    ∑ K ∈ F, race (range (companions K).card)
      (fun j => ((j+1 : ℕ) : ℝ)*l (companions K)) (Y (companions K)) ≤ 1 := by
  exact (matchingFamily_sum P M x hp _ F keys (fun C =>
    race (range C.card) (fun j => ((j+1 : ℕ) : ℝ)*l C) (Y C))).le.trans
      (ordinary_prefix_races_sum S w pos _ sub (family_antichain P M x hp _ F keys) l Y hl rates outside)

open TailArithmetic

/-- Sum the prices of the occupied geometric bands of actual keys. Each
band's normalized charge is compared to the radius at that band's edge. -/
theorem anchor_key_tail_bill (s : AnchorRow) (hs : s ∈ anchor)
    (F : Finset (Choice × CarrierLabel)) (j : Choice × CarrierLabel → ℕ)
    (v : Choice × CarrierLabel → ℝ)
    (perBand : ∀ n ∈ F.image j, ∑ K ∈ F.filter (fun K => j K = n), v K ≤
      (s.radius : ℝ)^((1/(Tail.edge s : ℝ))*(10/9 : ℝ)^n) /
        ((s.alpha : ℝ)*(eta : ℝ)*(1-(Tail.anchorErr s : ℝ)))) :
    ∑ K ∈ F, v K ≤ s.bill/10^9 := by
  classical
  have verified : anchor.all (fun t => decide (0 < Tail.edge t ∧ 0 < t.radius ∧ t.radius < 1 ∧
      0 < t.alpha * eta * (1-Tail.anchorErr t))) = true := by decide +kernel
  obtain ⟨hed,hr,hr1,hden⟩ := of_decide_eq_true (List.all_eq_true.mp verified s hs)
  let c : ℝ := 1/(Tail.edge s : ℝ)
  let R : ℝ := s.radius
  let den : ℝ := (s.alpha : ℝ)*(eta : ℝ)*(1-(Tail.anchorErr s : ℝ))
  have hc : 0 < c := one_div_pos.mpr (by exact_mod_cast hed)
  have hR : 0 < R := by dsimp [R]; exact_mod_cast hr
  have h1 : R < 1 := by dsimp [R]; exact_mod_cast hr1
  have hD : 0 < den := by dsimp [den]; exact_mod_cast hden
  have summable : Summable (fun n : ℕ => R^(c*(10/9 : ℝ)^n)) := by
    refine Summable.of_nonneg_of_le (fun n => (Real.rpow_pos_of_pos hR _).le) ?_ (summable_geometric_of_lt_one (Real.rpow_pos_of_pos hR (c/9)).le
        (Real.rpow_lt_one hR.le h1 (by positivity)) )
    intro n
    rw [← Real.rpow_mul_natCast hR.le]
    apply Real.rpow_le_rpow_of_exponent_ge hR h1.le
    have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1/9) n
    norm_num at h
    nlinarith [mul_le_mul_of_nonneg_left h hc.le]
  calc
    _ = ∑ n ∈ F.image j, ∑ K ∈ F.filter (fun K => j K = n), v K :=
      (sum_fiberwise_of_maps_to (fun K => mem_image_of_mem j) v).symm
    _ ≤ ∑ n ∈ F.image j, R^(c*(10/9 : ℝ)^n)/den := sum_le_sum perBand
    _ = (∑ n ∈ F.image j, R^(c*(10/9 : ℝ)^n))/den := (sum_div ..).symm
    _ ≤ (∑' n : ℕ, R^(c*(10/9 : ℝ)^n))/den := div_le_div_of_nonneg_right
      (summable.sum_le_tsum _ (fun _ _ => (Real.rpow_pos_of_pos hR _).le)) hD.le
    _ ≤ _ := Tail.anchor_tail_bill s hs

end Erdos708W1.LowMass