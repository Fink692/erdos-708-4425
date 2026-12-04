import Erdos708W1.LowMass

namespace Erdos708W1.Carrier

noncomputable abbrev crossingLevel : ℝ := 1 + 19/500

/-- Decompose the actual output into the members before the crossing, its
terminal member, and the unused suffix of the input. -/
theorem firstCross_split (w : ℕ → ℝ) (s : ℝ) (ps : List ℕ)
    (start : s ≤ crossingLevel) (stop : crossingLevel < s + (ps.map w).sum) :
    ∃ pre q tail, ps = pre ++ q :: tail ∧ firstCross w s ps = pre ++ [q] ∧
      s + (pre.map w).sum ≤ crossingLevel ∧ crossingLevel < s + (pre.map w).sum + w q := by
  induction ps generalizing s with
  | nil => simp at stop; exact False.elim ((not_lt_of_ge start) stop)
  | cons p ps ih =>
    by_cases hit : crossingLevel < s + w p
    · exact ⟨[], p, ps, rfl, by rw [firstCross, if_pos hit]; rfl,
        by simpa using start, by simpa using hit⟩
    · have next : crossingLevel < (s+w p) + (ps.map w).sum := by
        simpa [add_assoc] using stop
      obtain ⟨pre,q,tail,split',cross,lo,hi⟩ := ih _ (le_of_not_gt hit) next
      refine ⟨p :: pre,q,tail,by simp [split'],?_,?_,?_⟩
      · simp [firstCross, show ¬ 1+19/500 < s+w p from hit,cross]
      · simpa [add_assoc] using lo
      · simpa [add_assoc] using hi

/-- The weights of the chosen prefix decrease, including across ties. -/
theorem weightOrder_decreasing (P : Profile) (k : ℕ) (ps : List ℕ) :
    (weightOrder P k ps).Pairwise (fun p q => sourceWeight P k q ≤ sourceWeight P k p) := by
  unfold weightOrder
  apply List.Pairwise.imp _ (List.sorted_mergeSort _ _ _)
  · intro p q h
    simp only [decide_eq_true_eq] at h
    exact h.elim le_of_lt (fun e => e.1.le)
  · intro a b c
    simp only [decide_eq_true_eq]
    rintro (h | ⟨h,i⟩) (g | ⟨g,j⟩) <;> first | exact Or.inl (by linarith) | exact Or.inr ⟨g.trans h,i.trans j⟩
  · intro a b
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    rcases lt_trichotomy (sourceWeight P k a) (sourceWeight P k b) with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases le_total a b with i | i
      · exact Or.inl (Or.inr ⟨h.symm,i⟩)
      · exact Or.inr (Or.inr ⟨h,i⟩)
    · exact Or.inl (Or.inl h)

/-- Removing any member destroys the strict crossing, including for an
anchored race where the initial mass is held fixed. -/
theorem firstCross_minimal (w : ℕ → ℝ) (s : ℝ) (ps : List ℕ)
    (sorted : ps.Pairwise (fun p q => w q ≤ w p))
    (start : s ≤ crossingLevel) (stop : crossingLevel < s + (ps.map w).sum) :
    ∀ p ∈ firstCross w s ps, s + ((firstCross w s ps).map w).sum - w p ≤ crossingLevel := by
  obtain ⟨pre,q,tail,rfl,cross,lo,_⟩ := firstCross_split w s ps start stop
  rw [cross]
  intro p hp
  have h : w q ≤ w p := by
    rcases List.mem_append.mp hp with hp | hp
    · exact (List.pairwise_append.mp sorted).2.2 p hp q (by simp)
    · obtain rfl : p = q := by simpa using hp
      exact le_rfl
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero]
  linarith

/-- The cap loses mass only from the reserved component. This includes
the ordinary prefix and an anchored prefix below the transition. -/
theorem crossing_capped_fee {score s reserve rest terminal lower upper loss cap c : ℝ}
    (decomp : score = s + reserve + rest)
    (hr : reserve ≤ loss) (ht : terminal ≤ loss) (hc : terminal ≤ cap)
    (hl : lower ≤ terminal) (hs : s ≤ upper)
    (cross : s ≤ crossingLevel + terminal) :
    let U := min reserve cap + rest
    max (score-c) 0 ≤ max (U-(c-loss+lower-upper)) 0 ∧
      (c < score → c-loss-crossingLevel < U) := by
  dsimp
  have h : reserve - min reserve cap ≤ loss-terminal := by
    rcases le_total reserve cap with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  exact ⟨max_le_max (by linarith) le_rfl, fun _ => by linarith⟩

/-- In the transition every unselected small component is exterior, and
the original pre-terminal prefix bounds the total of the large components. -/
theorem transition_capped_fee {score pivot large small exterior hi c : ℝ}
    (decomp : score = pivot + large + small) (hp : pivot ≤ hi)
    (prior : large ≤ crossingLevel) (outside : small ≤ exterior) :
    max (score-c) 0 ≤ max (exterior-(c-hi-crossingLevel)) 0 ∧
      (c < score → c-hi-crossingLevel < exterior) :=
  ⟨max_le_max (by linarith) le_rfl, fun _ => by linarith⟩

theorem active_count_of_capped_sum {α : Type*} (S : Finset α) (w : α → ℝ)
    {cap threshold : ℝ} (hc : 0 < cap) (bounds : ∀ i ∈ S, w i ≤ cap)
    (pos : 0 ≤ threshold) (hit : threshold < ∑ i ∈ S, w i) :
    ⌊threshold/cap⌋₊ + 1 ≤ (S.filter (fun i => 0 < w i)).card := by
  classical
  let A := S.filter (fun i => 0 < w i)
  have h : ∑ i ∈ S, w i ≤ ∑ i ∈ S, (if 0 < w i then cap else 0) := by
    apply Finset.sum_le_sum
    intro i hi
    split_ifs with pos
    · exact bounds i hi
    · exact le_of_not_gt pos
  rw [← Finset.sum_filter] at h
  have lt : threshold / cap < (A.card : ℝ) := (div_lt_iff₀ hc).mpr (by
    simpa [A] using hit.trans_le h)
  exact Nat.succ_le_of_lt ((Nat.floor_lt (div_nonneg pos hc.le)).mpr lt)

theorem sourceWeight_bounds (P : Profile) (k p : ℕ) :
    0 ≤ sourceWeight P k p ∧ sourceWeight P k p ≤ 1 := by
  unfold sourceWeight
  split_ifs with hp
  · unfold component
    constructor
    · exact Finset.sum_nonneg fun i _ => by split_ifs <;> first | exact P.nonneg p i | rfl
    · apply le_trans _ (P.capped p hp)
      exact Finset.sum_le_sum fun i _ => by split_ifs <;> first | exact le_rfl | exact P.nonneg p i
  · norm_num

theorem weightOrder_sum (P : Profile) (k : ℕ) (ps : List ℕ) :
    ((weightOrder P k ps).map (sourceWeight P k)).sum = (ps.map (sourceWeight P k)).sum := by
  unfold weightOrder
  rw [((List.mergeSort_perm _ _).map _).sum_eq]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : 0 < sourceWeight P k p
    · simp [h,ih]
    · have hz := le_antisymm (le_of_not_gt h) (sourceWeight_bounds P k p).1
      simp [hz,ih]

theorem powerOrder_score (P : Profile) (k : ℕ) (hk : 0 < k) :
    (((powerOrder k.primeFactors k).reverse).map (sourceWeight P k)).sum = P.score k := by
  classical
  rw [List.map_reverse,List.sum_reverse,powerOrder,((List.mergeSort_perm _ _).map _).sum_eq,
    Finset.sum_map_toList]
  have outside (p : ℕ) (hp : p ∈ P.primes) (hn : p ∉ k.primeFactors) :
      component P k p = 0 := by
    unfold component
    apply Finset.sum_eq_zero
    intro i _
    apply if_neg
    intro h
    exact hn (Nat.mem_primeFactors.mpr ⟨P.prime p hp, dvd_trans
      (dvd_pow_self p (Nat.succ_ne_zero i)) (by simpa using h),hk.ne'⟩)
  calc
    _ = ∑ p ∈ k.primeFactors ∩ P.primes, component P k p := by
      rw [show k.primeFactors ∩ P.primes = k.primeFactors.filter (· ∈ P.primes) by ext; simp, Finset.sum_filter]
      rfl
    _ = ∑ p ∈ P.primes, component P k p := by
      exact Finset.sum_subset Finset.inter_subset_right fun p hp hn =>
        outside p hp (fun hd => hn (Finset.mem_inter.mpr ⟨hd,hp⟩))
    _ = _ := by
      unfold Profile.score component
      simp only [Int.natAbs_natCast,← Nat.cast_pow, Int.natCast_dvd_natCast]

/-- A positive source crosses even after reserving any one component;
retaining the pivot and reserving the next component also crosses. -/
theorem both_crossings (P : Profile) {k pivot : ℕ} (rest : List ℕ)
    (hk : 0 < k) (pos : (coefficient : ℝ) < P.score k)
    (order : (powerOrder k.primeFactors k).reverse = pivot :: rest) :
    crossingLevel < ((weightOrder P k rest).map (sourceWeight P k)).sum ∧
    crossingLevel < sourceWeight P k pivot +
      ((weightOrder P k rest.tail).map (sourceWeight P k)).sum := by
  have hs := powerOrder_score P k hk
  rw [order] at hs
  simp only [List.map_cons,List.sum_cons] at hs
  simp only [weightOrder_sum]
  norm_num [coefficient] at pos
  unfold crossingLevel
  constructor
  · linarith [(sourceWeight_bounds P k pivot).2]
  · cases rest with
    | nil => simp at hs ⊢; linarith
    | cons q qs =>
      simp only [List.map_cons,List.sum_cons] at hs
      simp only [List.tail_cons]
      linarith [(sourceWeight_bounds P k q).2]

open Finset in
theorem crossing_exterior (P : Profile) {k : ℕ} (bases : List ℕ) (reserve : ℕ)
    (initial loss l u upper : ℝ)
    (nd : (reserve :: weightOrder P k bases).Nodup)
    (start : initial ≤ crossingLevel)
    (score : P.score k = initial + sourceWeight P k reserve +
      ((weightOrder P k bases).map (sourceWeight P k)).sum)
    (pos : (coefficient : ℝ) < P.score k)
    (bound : sourceWeight P k reserve ≤ loss)
    (hu : 0 < u) (threshold : 0 ≤ (coefficient : ℝ)-loss-crossingLevel)
    (terminal : let q := (firstCross (sourceWeight P k) initial (weightOrder P k bases)).getLastD 0
                l ≤ sourceWeight P k q ∧ sourceWeight P k q ≤ u ∧ sourceWeight P k q ≤ loss)
    (cell : initial + ((firstCross (sourceWeight P k) initial (weightOrder P k bases)).map
      (sourceWeight P k)).sum ≤ upper) :
    ∃ pre q tail, weightOrder P k bases = pre ++ q :: tail ∧
      firstCross (sourceWeight P k) initial (weightOrder P k bases) = pre ++ [q] ∧
      let E := (reserve :: tail).toFinset
      let w := fun i => min (sourceWeight P k i) u
      max (P.score k - (coefficient : ℝ)) 0 ≤
        max ((∑ i ∈ E, w i) - ((coefficient : ℝ)-loss+l-upper)) 0 ∧
      ⌊((coefficient : ℝ)-loss-crossingLevel)/u⌋₊+1 ≤ (E.filter (fun i => 0 < w i)).card := by
  classical
  have stop : crossingLevel < initial + ((weightOrder P k bases).map (sourceWeight P k)).sum := by
    linarith
  obtain ⟨pre,q,tail,hs,hc,hlo,_⟩ := firstCross_split _ _ _ start stop
  refine ⟨pre,q,tail,hs,hc,?_⟩
  rw [hc] at terminal cell
  simp at terminal
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero] at cell
  have sorted := weightOrder_decreasing P k bases
  rw [hs] at sorted nd score
  have nodup : (reserve :: tail).Nodup := nd.sublist
    ((List.Sublist.cons₂ reserve ((List.sublist_cons_self q tail).trans
      (List.sublist_append_right pre (q :: tail)))))
  have small (i) (hi : i ∈ tail) : sourceWeight P k i ≤ u :=
    ((List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 i hi).trans terminal.2.1
  have sum_eq : (∑ i ∈ (reserve :: tail).toFinset, min (sourceWeight P k i) u) =
      min (sourceWeight P k reserve) u + (tail.map (sourceWeight P k)).sum := by
    rw [List.sum_toFinset _ nodup]
    simp only [List.map_cons,List.sum_cons]
    congr 1
    exact congrArg List.sum (List.map_congr_left fun i hi => min_eq_left (small i hi))
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at score
  have result := crossing_capped_fee (score := P.score k)
    (upper := upper) (s := initial + (pre.map (sourceWeight P k)).sum + sourceWeight P k q)
    (rest := (tail.map (sourceWeight P k)).sum) (c := (coefficient : ℝ))
    (by linarith) bound terminal.2.2 terminal.2.1 terminal.1 (by linarith) (by linarith)
  dsimp only
  constructor
  · rw [sum_eq]; exact result.1
  · apply active_count_of_capped_sum _ _ hu (fun _ _ => min_le_right ..) threshold
    rw [sum_eq]
    exact result.2 pos

theorem weightOrder_transform_sum (P : Profile) (k : ℕ) (ps : List ℕ) (g : ℕ → ℝ)
    (zero : ∀ i, sourceWeight P k i = 0 → g i = 0) :
    ((weightOrder P k ps).map g).sum = (ps.map g).sum := by
  unfold weightOrder
  rw [((List.mergeSort_perm _ _).map _).sum_eq]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : 0 < sourceWeight P k p
    · simp [h,ih]
    · simp [h,zero p (le_antisymm (le_of_not_gt h) (sourceWeight_bounds P k p).1),ih]

/-- The whole mass above the old terminal cutoff lies before the terminal
member in the original ordinary ordering. -/
theorem above_cutoff_sum (P : Profile) (k : ℕ) (bases : List ℕ) (τ : ℝ)
    (stop : crossingLevel < ((weightOrder P k bases).map (sourceWeight P k)).sum)
    (terminal : sourceWeight P k ((firstCross (sourceWeight P k) 0 (weightOrder P k bases)).getLastD 0) ≤ τ) :
    (bases.map (fun p => if τ < sourceWeight P k p then sourceWeight P k p else 0)).sum ≤ crossingLevel := by
  let w := sourceWeight P k
  let big := fun p => if τ < w p then w p else 0
  change (bases.map big).sum ≤ _
  rw [← weightOrder_transform_sum P k bases big (by intro i hi; simp [big,w,hi])]
  obtain ⟨pre,q,tail,split',cross,lo,_⟩ := firstCross_split w 0 (weightOrder P k bases)
    (by norm_num [crossingLevel]) (by simpa using stop)
  change w ((firstCross w 0 (weightOrder P k bases)).getLastD 0) ≤ τ at terminal
  rw [cross] at terminal
  simp at terminal
  have sorted := weightOrder_decreasing P k bases
  rw [split'] at sorted ⊢
  have noBig (p) (hp : p ∈ q :: tail) : big p = 0 := by
    apply if_neg
    apply not_lt_of_ge
    rcases List.mem_cons.mp hp with rfl | hp
    · exact terminal
    · exact ((List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 p hp).trans terminal
  have zeros : ((q :: tail).map big).sum = 0 := List.sum_eq_zero fun x hx => by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact noBig p hp
  rw [List.map_append,List.sum_append,zeros,add_zero]
  have bound (xs : List ℕ) : (xs.map big).sum ≤ (xs.map w).sum := by
    induction xs with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons,List.sum_cons]
      apply add_le_add _ ih
      dsimp [big]; split_ifs <;> first | rfl | exact (sourceWeight_bounds P k i).1
  exact (bound pre).trans (by simpa using lo)

/-- At an anchor transition the original above-cutoff mass pays for all
new companions. The unpaid small weights occur only in the exterior. -/
theorem anchor_transition_exterior (P : Profile) {k pivot reserve : ℕ} (bases : List ℕ)
    (hk : 0 < k) (pos : (coefficient : ℝ) < P.score k)
    (order : (powerOrder k.primeFactors k).reverse = pivot :: reserve :: bases)
    (τ hi : ℝ) (hτ : 0 ≤ τ) (pivotCap : sourceWeight P k pivot ≤ hi)
    (oldEnd : sourceWeight P k ((firstCross (sourceWeight P k) 0
      (weightOrder P k (reserve :: bases))).getLastD 0) ≤ τ)
    (companions tail : List ℕ) (newOrder : weightOrder P k bases = companions ++ tail)
    (above : ∀ p ∈ companions, τ < sourceWeight P k p) :
    let U := ((reserve :: tail).map (fun p => min (sourceWeight P k p) τ)).sum
    max (P.score k - (coefficient : ℝ)) 0 ≤ max (U-((coefficient : ℝ)-hi-crossingLevel)) 0 ∧
      (coefficient : ℝ)-hi-crossingLevel < U := by
  let w := sourceWeight P k
  let big := fun p => if τ < w p then w p else 0
  let small := fun p => if τ < w p then 0 else w p
  have prior := above_cutoff_sum P k (reserve :: bases) τ (both_crossings P _ hk pos order).1 oldEnd
  have splitSum (xs : List ℕ) : (xs.map w).sum = (xs.map big).sum + (xs.map small).sum := by
    induction xs with
    | nil => simp
    | cons p ps ih => simp only [List.map_cons,List.sum_cons,ih]; dsimp [big,small]; split_ifs <;> ring
  have score := powerOrder_score P k hk
  rw [order,List.map_cons,List.sum_cons,splitSum] at score
  have zero : (companions.map small).sum = 0 := List.sum_eq_zero fun x hx => by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact if_pos (above p hp)
  have replace : ((reserve :: bases).map small).sum = ((reserve :: tail).map small).sum := by
    simp only [List.map_cons,List.sum_cons]
    rw [← weightOrder_transform_sum P k bases small (by intro i hi; simp [small,w,hi]),
      newOrder,List.map_append,List.sum_append,zero,zero_add]
  have capSmall (xs : List ℕ) : (xs.map small).sum ≤ (xs.map (fun p => min (w p) τ)).sum := by
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons,List.sum_cons]
      apply add_le_add _ ih
      dsimp [small]; split_ifs with h
      · exact le_min (sourceWeight_bounds P k p).1 hτ
      · exact le_min le_rfl (le_of_not_gt h)
  have h := transition_capped_fee (c := (coefficient : ℝ)) (by linarith :
    P.score k = w pivot + ((reserve :: bases).map big).sum + ((reserve :: bases).map small).sum)
    pivotCap prior (replace.le.trans (capSmall _))
  exact ⟨h.1,h.2 pos⟩

end Erdos708W1.Carrier

namespace Erdos708W1.LowMass
open Carrier

/-- For each actual assigned class, the selected weights cross, and deleting
any ordinary member or any anchor companion brings the score back down. -/
theorem assigned_crossing_minimal (P : Profile) {k M : ℕ} (c : Carrier.Choice)
    (A : CarrierLabel) (hk : k ∈ assignedSources P M c A) :
    let w := Carrier.sourceWeight P k
    let initial := match c with
      | .ordinary _ => (0 : ℝ)
      | .anchor p _ => w p
    let labels := match c with
      | .ordinary ps | .anchor _ ps => ps
    let s := initial + (labels.map w).sum
    Carrier.crossingLevel < s ∧ ∀ p ∈ labels, s - w p ≤ Carrier.crossingLevel := by
  classical
  obtain ⟨range',pos,assign,_⟩ := Finset.mem_filter.mp hk
  have positive : 0 < k := (Finset.mem_Icc.mp range').1
  have general (init : ℝ) (bases : List ℕ) (start : init ≤ crossingLevel)
      (stop : crossingLevel < init + ((weightOrder P k bases).map (sourceWeight P k)).sum) :
      let ps := firstCross (sourceWeight P k) init (weightOrder P k bases)
      crossingLevel < init + (ps.map (sourceWeight P k)).sum ∧
        ∀ p ∈ ps, init + (ps.map (sourceWeight P k)).sum - sourceWeight P k p ≤ crossingLevel := by
    refine ⟨?_,firstCross_minimal _ _ _ (weightOrder_decreasing ..) start stop⟩
    obtain ⟨pre,q,_,_,eqn,_,hit⟩ := firstCross_split _ _ _ start stop
    simpa [eqn,add_assoc] using hit
  unfold Carrier.assign at assign
  split at assign
  · contradiction
  next pivot rest eqn =>
    have hr := both_crossings P rest positive pos eqn
    dsimp only at assign
    split at assign
    · cases assign
      exact general 0 rest (by norm_num [crossingLevel]) (by simpa using hr.1)
    · cases assign
      exact general _ _ ((sourceWeight_bounds P k pivot).2.trans (by norm_num [crossingLevel])) hr.2

end Erdos708W1.LowMass
