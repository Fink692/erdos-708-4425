import Erdos708W1.SourcePrice

namespace Erdos708W1.LowMass
open Finset Carrier

/-- The exterior in the race is disjoint from the companions already paid before the terminal. -/
theorem primeIncrement_variable (P : Profile) (K : Choice × CarrierLabel) (x : ℤ) (W : ℕ)
    {l g : ℝ} (active : K.2.terminal ∈ P.primes)
    (prior : companions K ⊆ (earlier P x K.2.terminal).toFinset)
    (terminal : l ≤ component P x K.2.terminal)
    (cross : g ≤ component P x K.2.terminal + ∑ q ∈ companions K, component P x q - 1) :
    min l (g + ∑ q ∈ targetExterior P K W x, component P x q) ≤
      primeIncrement P x K.2.terminal := by
  classical
  let w := component P x
  have nn (p : ℕ) : 0 ≤ w p := sum_nonneg fun i _ => by
    split <;> first | exact P.nonneg _ _ | rfl
  have nd : (earlier P x K.2.terminal).Nodup := List.Nodup.sublist
    (List.takeWhile_prefix _).sublist ((List.mergeSort_perm P.primes.toList
    (fun p q => decide (fullPower x.natAbs p ≤ fullPower x.natAbs q))).nodup_iff.mpr
      P.primes.nodup_toList)
  have sub : companions K ∪ targetExterior P K W x ⊆ (earlier P x K.2.terminal).toFinset := by
    intro p hp
    exact (mem_union.mp hp).elim (fun h => prior h) (fun h => (mem_filter.mp (mem_sdiff.mp h).1).1)
  have dis : Disjoint (companions K) (targetExterior P K W x) :=
    Finset.disjoint_left.mpr fun _ hc he => (mem_sdiff.mp he).2 hc
  have h := sum_le_sum_of_subset_of_nonneg (f := w) sub (fun i _ _ => nn i)
  rw [sum_union dis, List.sum_toFinset _ nd] at h
  rw [primeIncrement,if_pos active,increment_eq (nn _)]
  apply min_le_min terminal
  apply le_trans _ (le_max_left ..)
  dsimp [w] at h
  linarith

theorem race_antitone_at {ι : Type*} (I : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 < r i) {y X : ℝ} (hy : 0 ≤ y) (h : y ≤ X) :
    race I r X ≤ race I r y := by
  apply prod_le_prod
  · intro i hi
    exact div_nonneg (hr i hi).le (by linarith [hr i hi])
  · intro i hi
    exact div_le_div_of_nonneg_left (hr i hi).le (by linarith [hr i hi]) (by linarith)

theorem race_layer_floor {ι : Type*} (I : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 < r i) {l g y X : ℝ} (hg : 0 ≤ g) (hl : g < l)
    (hy : 0 ≤ y) (hx : y ≤ X) :
    min g (min l (g+X) * race I r X) ≤ min l (g+y) * race I r y := by
  by_cases sat : l ≤ g+y
  · rw [min_eq_left sat, min_eq_left (by linarith : l ≤ g+X)]
    exact (min_le_right ..).trans (mul_le_mul_of_nonneg_left
      (race_antitone_at I r hr hy hx) (hg.trans hl.le))
  rw [min_eq_right (le_of_not_ge sat)]
  by_cases endSat : l ≤ g+X
  · rw [min_eq_left endSat]
    exact (min_le_min_left _ (mul_le_mul_of_nonneg_left
      (race_antitone_at I r hr (by linarith : 0 ≤ l-g) (by linarith : l-g ≤ X))
      (hg.trans hl.le))).trans (before_saturation I r hr hg hl hy (by linarith))
  rw [min_eq_right (le_of_not_ge endSat)]
  by_cases pos : 0 < X
  · have h := before_saturation I r hr hg (show g < g+X by linarith) hy (by linarith : y ≤ g+X-g)
    simpa using h
  · have eqn : X = y := by linarith
    subst X
    exact min_le_right ..

/-- Reassemble the actual signed payment from its matching targets. -/
theorem race_payment_sum (P : Profile) (K : Choice × CarrierLabel) (a : ℤ) (M W : ℕ)
    (l price : ℝ) :
    ∑ x ∈ interval a M, keyPayment P K ⟨.race l,W,price⟩ x =
      price * ∑ x ∈ matchingTargets K a M,
        race (range (companions K).card) (fun i => ((i+1 : ℕ) : ℝ)*l)
          (∑ q ∈ targetExterior P K W x, component P x q) * primeIncrement P x K.2.terminal := by
  classical
  rw [mul_sum,matchingTargets,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hit : exactClass K.2.members K.2.exponent x = 1 <;>
    simp [keyPayment,keyShare,hit,mul_assoc]

/-- A finite staircase certificate need only check the cumulative heights at its knots. -/
theorem race_staircase_pointwise {ι κ : Type*} (I : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 < r i) (J : Finset κ) (X d : κ → ℝ)
    {l g y : ℝ} (hg : 0 ≤ g) (hl : g < l) (hy : 0 ≤ y)
    (knots : ∀ j ∈ J, (∑ k ∈ J, if X j ≤ X k then d k else 0) ≤
      min g (min l (g+X j) * race I r (X j))) :
    (∑ j ∈ J, if y ≤ X j then d j else 0) ≤ min l (g+y) * race I r y := by
  classical
  let A := J.filter fun j => y ≤ X j
  by_cases h : A.Nonempty
  · obtain ⟨j,hj,minimal⟩ := A.exists_min_image X h
    obtain ⟨mem,le⟩ := mem_filter.mp hj
    apply le_trans _ ((knots j mem).trans (race_layer_floor I r hr hg hl hy le))
    apply le_of_eq (sum_congr rfl _)
    intro k hk
    have iff' : y ≤ X k ↔ X j ≤ X k :=
      ⟨fun e => minimal k (mem_filter.mpr ⟨hk,e⟩),le.trans⟩
    simp only [iff']
  · rw [← sum_filter]
    change ∑ j ∈ A, d j ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp h,sum_empty]
    exact mul_nonneg (le_min (hg.trans hl.le) (add_nonneg hg hy))
      (prod_nonneg fun i hi => div_nonneg (hr i hi).le (add_nonneg (hr i hi).le hy))

noncomputable def raceExterior (P : Profile) (K : Choice × CarrierLabel) (W : ℕ) (x : ℤ) :=
  ∑ q ∈ targetExterior P K W x, component P x q

noncomputable def keyRaceRate (l : ℝ) (i : ℕ) : ℝ := ((i+1 : ℕ) : ℝ)*l

theorem raceExterior_nonneg (P : Profile) (K : Choice × CarrierLabel) (W : ℕ) (x : ℤ) :
    0 ≤ raceExterior P K W x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
      split <;> first | exact P.nonneg _ _ | rfl

theorem staircase_payment_sum {κ : Type*} (P : Profile) (K : Choice × CarrierLabel)
    (a : ℤ) (M W : ℕ) (J : Finset κ) (X d : κ → ℝ) {g l price μ : ℝ}
    (hg : 0 ≤ g) (hl : g < l) (hp : 0 ≤ price)
    (mean : ∑ x ∈ matchingTargets K a M, raceExterior P K W x ≤ (matchingTargets K a M).card*μ)
    (hX : ∀ j ∈ J, 0 < X j) (hd : ∀ j ∈ J, 0 ≤ d j)
    (knots : ∀ j ∈ J, (∑ k ∈ J, if X j ≤ X k then d k else 0) ≤
      min g (min l (g+X j) * race (range (companions K).card) (keyRaceRate l) (X j)))
    (inc : ∀ x ∈ matchingTargets K a M, min l (g+raceExterior P K W x) ≤
      primeIncrement P x K.2.terminal) :
    price * (∑ j ∈ J, d j * ((matchingTargets K a M).card*(1-μ/X j))) ≤
      ∑ x ∈ interval a M, keyPayment P K ⟨.race l,W,price⟩ x := by
  rw [race_payment_sum]
  apply mul_le_mul_of_nonneg_left _ hp
  have pos (i : ℕ) : 0 < keyRaceRate l i := by
    have := hg.trans_lt hl
    unfold keyRaceRate
    positivity
  apply staircase (matchingTargets K a M) J (raceExterior P K W) _ X d μ
    (fun x _ => raceExterior_nonneg ..) mean hX hd
  intro x hx
  have nn := raceExterior_nonneg P K W x
  have layer := race_staircase_pointwise (range (companions K).card) (keyRaceRate l)
    (fun i _ => pos i) J X d hg hl nn knots
  apply layer.trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (inc x hx) (prod_nonneg fun i _ =>
    div_nonneg (pos i).le (add_nonneg (pos i).le nn))

theorem affine_payment_sum (P : Profile) (K : Choice × CarrierLabel) (a : ℤ) (M W : ℕ)
    {g l price μ z : ℝ} (hg : 0 ≤ g) (hl : g < l) (hp : 0 ≤ price) (hz : 0 ≤ z)
    (mean : ∑ x ∈ matchingTargets K a M, raceExterior P K W x ≤ (matchingTargets K a M).card*μ)
    (inc : ∀ x ∈ matchingTargets K a M, min l (g+raceExterior P K W x) ≤
      primeIncrement P x K.2.terminal) :
    let I := range (companions K).card
    let f := l * race I (keyRaceRate l) z
    let m := f * ∑ i ∈ I, 1/(keyRaceRate l i+z)
    let b := f + m*z
    let A := min g (l*race I (keyRaceRate l) (l-g))
    price * (min 1 (A/b) * ((matchingTargets K a M).card*(b-m*μ))) ≤
      ∑ x ∈ interval a M, keyPayment P K ⟨.race l,W,price⟩ x := by
  intro I f m b A
  let T := matchingTargets K a M
  let Y := raceExterior P K W
  have pos (i : ℕ) : 0 < keyRaceRate l i := by
    have := hg.trans_lt hl
    unfold keyRaceRate
    positivity
  have raceNN (v : ℝ) (hv : 0 ≤ v) : 0 ≤ race I (keyRaceRate l) v :=
    prod_nonneg fun i _ => div_nonneg (pos i).le (add_nonneg (pos i).le hv)
  have hf : 0 ≤ f := mul_nonneg (hg.trans hl.le) (raceNN _ hz)
  have hm : 0 ≤ m := mul_nonneg hf (sum_nonneg fun i _ => by
    exact div_nonneg zero_le_one (add_nonneg (pos i).le hz))
  have hb : 0 ≤ b := add_nonneg hf (mul_nonneg hm hz)
  have hA : 0 ≤ A := le_min hg (mul_nonneg (hg.trans hl.le) (raceNN _ (by linarith)))
  have hs := le_min (zero_le_one : (0:ℝ) ≤ 1) (div_nonneg hA hb)
  rw [race_payment_sum]
  apply mul_le_mul_of_nonneg_left _ hp
  calc
    _ ≤ min 1 (A/b) * ∑ x ∈ T, (b-m*Y x) := by
      apply mul_le_mul_of_nonneg_left _ hs
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      have h := mul_le_mul_of_nonneg_left mean hm
      change m * (∑ x ∈ T, Y x) ≤ m * (T.card * μ) at h
      change (T.card:ℝ)*(b-m*μ) ≤ _
      linarith only [h, mul_left_comm m (T.card:ℝ) μ]
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro x hx
      have nn := raceExterior_nonneg P K W x
      have aff := affine_payment I (keyRaceRate l) (fun i _ => pos i) hg hl nn hz
      apply aff.trans
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (inc x hx) (raceNN _ nn)

/-- Matching fixed-count anchors compete on the same positive-rate support, with a
different inverse-product window for each companion set. -/
theorem matching_fixed_anchor_capacity (P : Profile) (M : ℕ) (x : ℤ) {p : ℕ} (hp : p ≠ 0)
    (F : Finset (Choice × CarrierLabel)) (keys : F ⊆ matchingFamily P M x p (some p))
    (S : Finset ℕ) (w : ℕ → ℝ) (pos : ∀ i ∈ S, 0 < w i)
    (label : ℕ → ℕ) (positive : ∀ i, 0 < label i)
    (reserve count : ℕ) (hr : 0 < reserve)
    (l Y : Finset ℕ → ℝ) (contained : ∀ C ∈ F.image companions, C ⊆ S)
    (card : ∀ C ∈ F.image companions, C.card = count)
    (eligible : ∀ C ∈ F.image companions, ∀ i ∈ C, label i ≤ M/(reserve*C.prod label))
    (hl : ∀ C ∈ F.image companions, 0 < l C)
    (rates : ∀ C ∈ F.image companions, ∀ i ∈ C, l C ≤ w i)
    (outside : ∀ C ∈ F.image companions,
      ∑ i ∈ (S.filter (fun i => label i ≤ M/(reserve*C.prod label))) \ C, w i ≤ Y C) :
    ∑ K ∈ F, race (range (companions K).card) (keyRaceRate (l (companions K)))
      (Y (companions K)) ≤ 1 := by
  apply (matchingFamily_sum P M x hp _ F keys (fun C =>
    race (range C.card) (keyRaceRate (l C)) (Y C))).le.trans
  exact fixed_window_races_on S w pos label positive M reserve count hr _ l Y contained
    card eligible hl rates outside

open TailArithmetic in
theorem anchor_tail_share_sum (P : Profile) (M : ℕ) (x : ℤ) {p : ℕ} (hp : p ≠ 0)
    (F : Finset (Choice × CarrierLabel)) (keys : F ⊆ matchingFamily P M x p (some p))
    (s : AnchorRow) (hs : s ∈ anchor) (j : Choice × CarrierLabel → ℕ)
    (W : Choice × CarrierLabel → ℕ) (price : Choice × CarrierLabel → ℝ)
    (b : ℕ → ℝ) (d : Finset ℕ → ℝ) (S : Finset ℕ)
    (E : Finset ℕ → Finset ℕ) (w : ℕ → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hb : ∀ n ∈ F.image j, 0 < b n)
    (hd : ∀ K ∈ F, b (j K) ≤ d (companions K))
    (sub : ∀ K ∈ F, companions K ⊆ E (companions K) ∧ E (companions K) ⊆ S)
    (selected : ∀ K ∈ F, ∀ i ∈ companions K, b (j K) ≤ w i)
    (nested : ∀ K ∈ F, ∀ L ∈ F, j K = j L →
      E (companions K) ⊆ E (companions L) ∨ E (companions L) ⊆ E (companions K))
    (mass_eq : ∀ K ∈ F,
      (∑ i ∈ targetExterior P K (W K) x, min (component P x i) (d (companions K))) =
      ∑ i ∈ E (companions K) \ companions K, min (w i) (d (companions K)))
    (priced : ∀ K ∈ F, price K ≤
      (s.radius:ℝ)^((1/(Tail.edge s:ℝ))*(10/9:ℝ)^(j K)) /
        ((s.alpha:ℝ)*(eta:ℝ)*(1-(Tail.anchorErr s:ℝ)))) :
    ∑ K ∈ F, keyShare P K ⟨.band (b (j K)) (d (companions K)) s.alpha,W K,price K⟩ x
      ≤ s.bill/10^9 := by
  classical
  obtain ⟨_,_,_,_,ha,ha1,hR,_⟩ := of_decide_eq_true (List.all_eq_true.mp anchor_checked s hs)
  have a : 0 < (s.alpha:ℝ) := by exact_mod_cast ha
  have a1 : (s.alpha:ℝ) < 1 := by exact_mod_cast ha1
  have errOK : anchor.all (fun t => decide (Tail.anchorErr t < 1)) := by decide +kernel
  have e : (Tail.anchorErr s:ℝ) < 1 := by exact_mod_cast of_decide_eq_true (List.all_eq_true.mp errOK s hs)
  apply anchor_key_tail_bill s hs F j
  intro n hn
  let G := F.filter fun K => j K = n
  let U := (s.radius:ℝ)^((1/(Tail.edge s:ℝ))*(10/9:ℝ)^n) /
        ((s.alpha:ℝ)*(eta:ℝ)*(1-(Tail.anchorErr s:ℝ)))
  let prob := fun C : Finset ℕ => (s.alpha:ℝ)^C.card *
    (1-(s.alpha:ℝ))^((∑ i ∈ E C \ C, min (w i) (d C))/b n)
  have cap : ∑ K ∈ G, prob (companions K) ≤ 1 := by
    apply matching_band_capacity P M x hp G (fun _ h => keys ((mem_filter.mp h).1)) S E w hw a a1 (hb n hn) d
    · intro C h
      obtain ⟨K,hK,rfl⟩ := mem_image.mp h
      simpa only [(mem_filter.mp hK).2] using hd K (mem_filter.mp hK).1
    · intro C h
      obtain ⟨K,hK,rfl⟩ := mem_image.mp h
      exact sub K (mem_filter.mp hK).1
    · intro C h
      obtain ⟨K,hK,rfl⟩ := mem_image.mp h
      simpa only [(mem_filter.mp hK).2] using selected K (mem_filter.mp hK).1
    · intro C hc D he
      obtain ⟨K,hK,rfl⟩ := mem_image.mp hc
      obtain ⟨L,hL,rfl⟩ := mem_image.mp he
      exact nested K (mem_filter.mp hK).1 L (mem_filter.mp hL).1
        ((mem_filter.mp hK).2.trans (mem_filter.mp hL).2.symm)
  have Upos : 0 ≤ U := div_nonneg (Real.rpow_nonneg (by exact_mod_cast hR.le) _)
    (mul_nonneg (mul_nonneg a.le (by norm_num [eta])) (by linarith))
  apply le_trans _ ((mul_le_mul_of_nonneg_left cap Upos).trans_eq (mul_one _))
  rw [mul_sum]
  apply sum_le_sum
  intro K hK
  obtain ⟨mem,idx⟩ := mem_filter.mp hK
  have hit := (mem_filter.mp (keys mem)).2.1
  simp only [keyShare,hit,if_true,mass_eq K mem,idx]
  apply mul_le_mul_of_nonneg_right (by simpa only [idx] using priced K mem)
  exact mul_nonneg (pow_nonneg a.le _) (Real.rpow_nonneg (by linarith) _)

/-- Strictly smaller labels occur before the pivot in a sorted list. -/
theorem mem_before_of_label_lt (label : ℕ → ℕ) (ps : List ℕ) {p q : ℕ}
    (sorted : ps.Pairwise (fun i j => label i ≤ label j))
    (mem : q ∈ ps) (lt : label q < label p) : q ∈ ps.takeWhile (· != p) := by
  induction ps with
  | nil => simp at mem
  | cons i rest ih =>
    have h := List.pairwise_cons.mp sorted
    by_cases eqn : i = p
    · subst i
      rcases List.mem_cons.mp mem with rfl | m
      · exact (lt_irrefl _ lt).elim
      · exact (not_lt_of_ge (h.1 q m) lt).elim
    · simp [List.takeWhile_cons,eqn]
      exact (List.mem_cons.mp mem).imp_right (fun m => ih h.2 m)

theorem fullPower_ne_of_primeFactors {k p q : ℕ} (hp : p ∈ k.primeFactors)
    (hq : q ∈ k.primeFactors) (ne : p ≠ q) : fullPower k p ≠ fullPower k q := by
  intro eqn
  have pr := Nat.prime_of_mem_primeFactors hp
  have fac := pr.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2 (Nat.mem_primeFactors.mp hp).2.1
  have dvd : p ∣ fullPower k p := dvd_pow_self _ (by omega)
  rw [eqn] at dvd
  exact ne (((Nat.prime_of_mem_primeFactors hq).eq_one_or_self_of_dvd p
    (pr.dvd_of_dvd_pow dvd)).resolve_left pr.ne_one)

theorem assigned_power_eq (P : Profile) {M k : ℕ} {c : Choice} {A : CarrierLabel}
    (src : k ∈ assignedSources P M c A) {x : ℤ} (hit : exactClass A.members A.exponent x = 1)
    {p : ℕ} (mem : p ∈ members c) : fullPower x.natAbs p = fullPower k p := by
  classical
  obtain ⟨_,_,assigned,lab⟩ := mem_filter.mp src
  rw [lab] at hit
  have prime := Nat.prime_of_mem_primeFactors (assigned_members P k c assigned mem)
  have val := (matching_valuation _ _ hit mem prime).2
  simp only [CarrierLabel.atSource,if_pos mem] at val
  simp [fullPower,val]

theorem ordinary_prior (P : Profile) {M k : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A) {x : ℤ}
    (hit : exactClass A.members A.exponent x = 1)
    (active : ps.toFinset ⊆ P.primes) :
    companions (.ordinary ps,A) ⊆ (earlier P x A.terminal).toFinset := by
  classical
  obtain ⟨_,_,assn,lab⟩ := mem_filter.mp src
  have ht := congrArg CarrierLabel.terminal lab
  change A.terminal = (powerOrder ps.toFinset k).getLastD 0 at ht
  intro q hq
  obtain ⟨ne,mem⟩ := mem_erase.mp (show q ∈ ps.toFinset.erase A.terminal from hq)
  have perm : (powerOrder ps.toFinset k).Perm ps.toFinset.toList := List.mergeSort_perm _ _
  have mq := perm.mem_iff.mpr (mem_toList.mpr mem)
  have rev := powerOrder_descending ps.toFinset k
  cases eqn : (powerOrder ps.toFinset k).reverse with
  | nil => rw [List.reverse_eq_nil_iff.mp eqn] at mq; contradiction
  | cons t ts =>
    have fwd := congrArg List.reverse eqn
    simp only [List.reverse_reverse,List.reverse_cons] at fwd
    rw [fwd,List.getLastD_concat] at ht
    have mt : t ∈ ps.toFinset := mem_toList.mp (perm.mem_iff.mp (by simp [fwd]))
    have sub := assigned_members P k _ assn
    have lt : fullPower k q < fullPower k t := by
      rw [eqn] at rev
      have mtail : q ∈ ts := by
        have m := List.mem_reverse.mpr mq
        rw [eqn] at m
        exact (List.mem_cons.mp m).resolve_left (ht ▸ ne)
      exact lt_of_le_of_ne ((List.pairwise_cons.mp rev).1 q mtail)
        (fullPower_ne_of_primeFactors (sub mem) (sub mt) (ht ▸ ne))
    apply List.mem_toFinset.mpr
    apply mem_before_of_label_lt (fullPower x.natAbs) (powerOrder P.primes x.natAbs)
    · exact List.pairwise_reverse.mp (powerOrder_descending ..)
    · exact (List.mergeSort_perm _ _).mem_iff.mpr (mem_toList.mpr (active mem))
    · rw [ht,assigned_power_eq P src hit mem,assigned_power_eq P src hit mt]
      exact lt

theorem ordinary_selected_weights (P : Profile) {M k : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A) :
    ps.Nodup ∧ ps ≠ [] ∧ (∀ i ∈ ps, 0 < sourceWeight P k i ∧
      sourceWeight P k (ps.getLastD 0) ≤ sourceWeight P k i) := by
  classical
  obtain ⟨b,pos,assn,_⟩ := mem_filter.mp src
  unfold Carrier.assign at assn
  split at assn
  · contradiction
  next pivot rest order =>
    dsimp only at assn
    split at assn
    next =>
      injection assn with same
      injection same with labels
      let w := sourceWeight P k
      let ws := weightOrder P k rest
      have stop := (both_crossings P rest (mem_Icc.mp b).1 pos order).1
      obtain ⟨pre,q,tail,parts,cross,_,_⟩ := firstCross_split w 0 ws
        (by norm_num [crossingLevel]) (by simpa [ws,w] using stop)
      have eqn := labels.symm.trans cross
      have perm : (powerOrder k.primeFactors k).reverse.Perm k.primeFactors.toList :=
        (List.reverse_perm _).trans (List.mergeSort_perm _ _)
      rw [order] at perm
      have nd := (perm.nodup_iff.mpr k.primeFactors.nodup_toList).tail
      have wr : ws.Perm _ := List.mergeSort_perm _ _
      have nd' := wr.nodup_iff.mpr (nd.filter _)
      have split' : ws = ps ++ tail := by simp [eqn,parts]
      rw [split'] at nd'
      refine ⟨(List.nodup_append.mp nd').1,by simp [eqn],?_⟩
      intro i hi
      have m : i ∈ ws := split' ▸ List.mem_append_left _ hi
      refine ⟨of_decide_eq_true (List.mem_filter.mp (wr.mem_iff.mp m)).2,?_⟩
      have sort := weightOrder_decreasing P k rest
      change ws.Pairwise _ at sort
      rw [parts] at sort
      rw [eqn,List.getLastD_concat]
      rw [eqn,List.mem_append,List.mem_singleton] at hi
      exact hi.elim (fun h => (List.pairwise_append.mp sort).2.2 i h q (by simp)) (fun h => h ▸ le_rfl)
    next => cases assn

theorem ordinary_payer_mem (P : Profile) {M k : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A) : A.terminal ∈ ps.toFinset := by
  classical
  have ne := (ordinary_selected_weights P src).2.1
  obtain ⟨_,_,_,lab⟩ := mem_filter.mp src
  have ht := congrArg CarrierLabel.terminal lab
  change A.terminal = (powerOrder ps.toFinset k).getLastD 0 at ht
  have perm : (powerOrder ps.toFinset k).Perm ps.toFinset.toList := List.mergeSort_perm _ _
  cases eqn : powerOrder ps.toFinset k with
  | nil =>
    have h := perm.length_eq
    rw [eqn] at h
    have empty : ps.toFinset = ∅ := card_eq_zero.mp (by simpa using h.symm)
    cases ps <;> simp_all
  | cons p rest =>
    rw [ht,eqn,List.getLastD_cons]
    exact mem_toList.mp (perm.mem_iff.mp (eqn ▸ List.getLastD_mem_cons))

theorem ordinary_target_increment (P : Profile) {M k : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A) {x : ℤ}
    (hit : exactClass A.members A.exponent x = 1) (W : ℕ) :
    let θ := sourceWeight P k (ps.getLastD 0)
    let total := (ps.map (sourceWeight P k)).sum
    min θ (total-1 + raceExterior P (.ordinary ps,A) W x) ≤ primeIncrement P x A.terminal := by
  classical
  obtain ⟨nd,ne,positive⟩ := ordinary_selected_weights P src
  have active : ps.toFinset ⊆ P.primes := by
    intro i hi
    by_contra h
    simpa [sourceWeight,h] using (positive i (List.mem_toFinset.mp hi)).1
  have terminal := ordinary_payer_mem P src
  have value (i : ℕ) (hi : i ∈ ps.toFinset) : component P x i = sourceWeight P k i := by
    have eqn := assigned_target_weight P src hit hi
    simpa only [sourceWeight,if_pos (active hi),component,Int.natAbs_natCast] using eqn
  apply primeIncrement_variable P (.ordinary ps,A) x W (active terminal) (ordinary_prior P src hit active)
  · change _ ≤ component P x A.terminal
    rw [value _ terminal]
    exact (positive _ (List.mem_toFinset.mp terminal)).2
  · change _ ≤ component P x A.terminal + (∑ i ∈ ps.toFinset.erase A.terminal, component P x i) - 1
    rw [add_comm,Finset.sum_erase_add _ _ terminal]
    rw [← List.sum_toFinset _ nd]
    exact sub_le_sub_right (sum_le_sum fun i hi => (value i hi).symm.le) _

/-- On a matching anchor target the pivot pays after all its companions,
including at a transition. -/
theorem anchor_target_increment (P : Profile) {M k pivot reserve : ℕ} {ps bases : List ℕ}
    {A : CarrierLabel} (src : k ∈ assignedSources P M (.anchor pivot ps) A) {x : ℤ}
    (hit : exactClass A.members A.exponent x = 1)
    (order : (powerOrder k.primeFactors k).reverse = pivot :: reserve :: bases)
    (labels : ps = firstCross (sourceWeight P k) (sourceWeight P k pivot) (weightOrder P k bases))
    (pos : 0 < sourceWeight P k pivot) (W : ℕ) :
    min (sourceWeight P k pivot) (sourceWeight P k pivot + (ps.map (sourceWeight P k)).sum - 1 +
      raceExterior P (.anchor pivot ps,A) W x) ≤ primeIncrement P x A.terminal := by
  classical
  obtain ⟨_,_,assn,lab⟩ := mem_filter.mp src
  have ht := congrArg CarrierLabel.terminal lab
  change A.terminal = pivot at ht
  have perm : (powerOrder k.primeFactors k).reverse.Perm k.primeFactors.toList :=
    (List.reverse_perm _).trans (List.mergeSort_perm _ _)
  rw [order] at perm
  have nd := perm.nodup_iff.mpr k.primeFactors.nodup_toList
  have wr : (weightOrder P k bases).Perm _ := List.mergeSort_perm _ _
  have sub : ps.Sublist (weightOrder P k bases) := by
    rw [labels]
    generalize weightOrder P k bases = bs
    generalize sourceWeight P k pivot = z
    induction bs generalizing z with
    | nil => simp [firstCross]
    | cons p qs ih =>
      unfold firstCross
      split
      · exact (List.nil_sublist _).cons₂ _
      · exact (ih _).cons₂ _
  have ns := (wr.nodup_iff.mpr (nd.tail.tail.filter _)).sublist sub
  have subs := assigned_members P k _ assn
  have ip : pivot ∈ members (.anchor pivot ps) := mem_insert_self ..
  have selected (q : ℕ) (h : q ∈ ps) : q ∈ members (.anchor pivot ps) :=
    mem_insert_of_mem (List.mem_toFinset.mpr h)
  have active {i} (h : 0 < sourceWeight P k i) : i ∈ P.primes := by
    by_contra hn; simp [sourceWeight,hn] at h
  have act (q) (h : q ∈ ps) : q ∈ P.primes :=
    active (of_decide_eq_true (List.mem_filter.mp (wr.mem_iff.mp (sub.subset h))).2)
  have val {i} (hi : i ∈ members (.anchor pivot ps)) (ha : i ∈ P.primes) :
      component P x i = sourceWeight P k i := by
    simpa only [sourceWeight,if_pos ha,component,Int.natAbs_natCast] using assigned_target_weight P src hit hi
  have payer : A.terminal ∈ P.primes := ht.symm ▸ active pos
  apply primeIncrement_variable P (.anchor pivot ps,A) x W payer
  · intro q h
    change q ∈ ps.toFinset at h
    have m := List.mem_toFinset.mp h
    have mb := weightOrder_subset P k bases (sub.subset m)
    have sorted := powerOrder_descending k.primeFactors k
    rw [order] at sorted
    have le := (List.pairwise_cons.mp sorted).1 q (List.mem_cons_of_mem _ mb)
    have ne : q ≠ pivot := fun e => (List.nodup_cons.mp nd).1 (e ▸ List.mem_cons_of_mem _ mb)
    have lt := lt_of_le_of_ne le (fullPower_ne_of_primeFactors (subs (selected q m)) (subs ip) ne)
    apply List.mem_toFinset.mpr
    apply mem_before_of_label_lt (fullPower x.natAbs) (powerOrder P.primes x.natAbs)
    · exact List.pairwise_reverse.mp (powerOrder_descending ..)
    · exact (List.mergeSort_perm _ _).mem_iff.mpr (mem_toList.mpr (act q m))
    · change fullPower x.natAbs q < fullPower x.natAbs A.terminal
      rw [ht,assigned_power_eq P src hit ip,assigned_power_eq P src hit (selected q m)]
      exact lt
  · change _ ≤ component P x A.terminal
    rw [ht,val ip (active pos)]
  · change _ ≤ component P x A.terminal + (∑ q ∈ ps.toFinset, component P x q) - 1
    rw [ht,val ip (active pos),← List.sum_toFinset _ ns]
    gcongr with q hq
    exact (val (selected q (List.mem_toFinset.mp hq)) (act q (List.mem_toFinset.mp hq))).symm.le

end Erdos708W1.LowMass
