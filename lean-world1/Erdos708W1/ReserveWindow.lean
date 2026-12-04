import Erdos708W1.AssignedExterior
import Erdos708W1.WeightedOrder
import Erdos708W1.Anchor

namespace Erdos708W1.Carrier
open Finset

theorem powerOrder_descending (S : Finset ℕ) (k : ℕ) :
    (powerOrder S k).reverse.Pairwise (fun p q => fullPower k q ≤ fullPower k p) := by
  apply List.pairwise_reverse.mpr
  unfold powerOrder
  apply List.Pairwise.imp _ (List.sorted_mergeSort _ _ _)
  · simpa only [decide_eq_true_eq] using fun {a b : ℕ} (h : decide (fullPower k a ≤ fullPower k b) = true) => of_decide_eq_true h
  · simpa only [decide_eq_true_eq] using fun a b c => @le_trans ℕ _ (fullPower k a) (fullPower k b) (fullPower k c)
  · simpa only [Bool.or_eq_true, decide_eq_true_eq] using fun a b => le_total (fullPower k a) (fullPower k b)

/-- A successful prefix after filtering a shared order wins at the original ranks. -/
theorem prefixHit_wins {α : Type*} [DecidableEq α] (label : α → ℕ) (W : ℕ)
    (ps : List α) (C : Finset α) (eligible : ∀ i ∈ C, label i ≤ W)
    (hit : prefixHit C (ps.filter (fun i => decide (label i ≤ W))) = 1) :
    Anchor.wins (fun i => ps.idxOf i) label W C := by
  refine ⟨eligible, ?_⟩
  induction ps generalizing C with
  | nil =>
    by_cases e : C = ∅
    · simp [e]
    · simp [prefixHit, e] at hit
  | cons p ps ih =>
    intro i hi j hj hW
    change (p :: ps).idxOf i < (p :: ps).idxOf j
    have ne : C ≠ ∅ := ne_empty_of_mem hi
    by_cases h : label p ≤ W
    · by_cases hp : p ∈ C
      · simp [h, prefixHit, ne, hp] at hit
        have pj : p ≠ j := fun e => hj (e ▸ hp)
        rw [List.idxOf_cons_ne _ pj]
        by_cases pi : p = i
        · subst i
          simp
        · rw [List.idxOf_cons_ne _ pi]
          exact Nat.succ_lt_succ (ih (C.erase p) (fun a ha => eligible a (mem_erase.mp ha).2) hit
            i (mem_erase.mpr ⟨Ne.symm pi,hi⟩) j (fun hh => hj (mem_erase.mp hh).2) hW)
      · simp [h, prefixHit, ne, hp] at hit
    · simp [h] at hit
      have pi : p ≠ i := fun e => h (e ▸ eligible i hi)
      have pj : p ≠ j := fun e => h (e ▸ hW)
      rw [List.idxOf_cons_ne _ pi, List.idxOf_cons_ne _ pj]
      exact Nat.succ_lt_succ (ih C eligible hit i hi j hj hW)

theorem fixed_window_prefix_unique {α : Type*} [DecidableEq α] (label : α → ℕ)
    (positive : ∀ i, 0 < label i) (ps : List α) (reserve M : ℕ) (hr : 0 < reserve)
    {C D : Finset α} (card : C.card = D.card)
    (cut : Finset α → ℕ := fun B => M / (reserve * B.prod label))
    (cut_eq : ∀ B, cut B = M / (reserve * B.prod label) := by intros; rfl)
    (ec : ∀ i ∈ C, label i ≤ cut C) (ed : ∀ i ∈ D, label i ≤ cut D)
    (hc : prefixHit C (ps.filter (fun i => decide (label i ≤ cut C))) = 1)
    (hd : prefixHit D (ps.filter (fun i => decide (label i ≤ cut D))) = 1) : C = D := by
  apply Anchor.fixed_race_unique (fun i => ps.idxOf i) label positive reserve M card _ _ hr
  · rw [← cut_eq]
    exact prefixHit_wins label _ ps C ec hc
  · rw [← cut_eq]
    exact prefixHit_wins label _ ps D ed hd

private theorem prefixHit_binary {α : Type*} [DecidableEq α] (ps : List α) (C : Finset α) :
    prefixHit C ps = 0 ∨ prefixHit C ps = 1 := by
  induction ps generalizing C with
  | nil => by_cases h : C = ∅ <;> simp [prefixHit,h]
  | cons p ps ih =>
    by_cases h : C = ∅
    · simp [prefixHit,h]
    · by_cases hp : p ∈ C
      · simpa [prefixHit,h,hp] using ih (C.erase p)
      · simp [prefixHit,h,hp]

private theorem orderMean_family_le_one {α β : Type*} [DecidableEq α]
    (w : α → ℝ) (F : Finset β) (n : ℕ) (S : Finset α) (f : β → List α → ℝ)
    (pos : ∀ i ∈ S, 0 < w i) (cap : ∀ ps, ∑ b ∈ F, f b ps ≤ 1) :
    ∑ b ∈ F, orderMean w n S (f b) ≤ 1 := by
  induction n generalizing S f with
  | zero => exact cap []
  | succ n ih =>
    by_cases he : S = ∅
    · simpa [he,orderMean] using cap []
    · simp only [orderMean,if_neg he,← sum_div]
      apply (div_le_one (sum_pos pos (nonempty_iff_ne_empty.mpr he))).mpr
      rw [sum_comm]
      apply sum_le_sum
      intro p hp
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (ih (S.erase p) (fun b ps => f b (p::ps))
        (fun i hi => pos i (mem_of_mem_erase hi)) (fun ps => cap (p::ps))) (pos p hp).le).trans_eq
        (mul_one _)

theorem fixed_window_races_on {α : Type*} [DecidableEq α] (S : Finset α)
    (w : α → ℝ) (pos : ∀ i ∈ S, 0 < w i) (label : α → ℕ) (positive : ∀ i, 0 < label i)
    (M reserve k : ℕ) (hr : 0 < reserve) (F : Finset (Finset α)) (l Y : Finset α → ℝ)
    (contained : ∀ C ∈ F, C ⊆ S)
    (card : ∀ C ∈ F, C.card = k)
    (eligible : ∀ C ∈ F, ∀ i ∈ C, label i ≤ M / (reserve * C.prod label))
    (hl : ∀ C ∈ F, 0 < l C) (rates : ∀ C ∈ F, ∀ i ∈ C, l C ≤ w i)
    (outside : ∀ C ∈ F, ∑ i ∈ (S.filter (fun i => label i ≤ M/(reserve*C.prod label))) \ C,
      w i ≤ Y C) :
    ∑ C ∈ F, race (range C.card) (fun j => ((j+1 : ℕ) : ℝ)*l C) (Y C) ≤ 1 := by
  classical
  let cut := fun C : Finset α => M/(reserve*C.prod label)
  let f := fun (C : Finset α) (ps : List α) =>
    prefixHit C ((ps.filter (fun i => decide (i ∈ S))).filter (fun i => decide (label i ≤ cut C)))
  apply le_trans (b := ∑ C ∈ F, orderMean w S.card S (f C))
  · apply sum_le_sum
    intro C hC
    let E := S.filter (fun i => label i ≤ cut C)
    have sub : C ⊆ E := fun i hi => mem_filter.mpr ⟨contained C hC hi,eligible C hC i hi⟩
    simpa [E,f,List.filter_filter,Bool.and_comm] using shared_prefix_probability w S E C (l C) (Y C) sub (fun _ hi => (mem_filter.mp hi).1)
      pos (hl C hC) (rates C hC) (outside C hC)
  · apply orderMean_family_le_one _ _ _ _ _ pos
    intro ps
    by_cases h : ∃ C ∈ F, f C ps = 1
    · obtain ⟨C,hC,hit⟩ := h
      rw [sum_eq_single C,hit]
      · intro D hD ne
        apply (prefixHit_binary _ D).resolve_right
        intro hd
        exact ne (fixed_window_prefix_unique label positive (ps.filter (fun i => decide (i ∈ S))) reserve M hr
          ((card D hD).trans (card C hC).symm) cut (fun _ => rfl)
          (eligible D hD) (eligible C hC) hd hit)
      · exact fun hn => (hn hC).elim
    · rw [sum_eq_zero (fun C hc => (prefixHit_binary _ C).resolve_right
          (fun hit => h ⟨C,hc,hit⟩))]
      norm_num

theorem fixed_window_races_sum {α : Type*} [DecidableEq α] [Fintype α]
    (w : α → ℝ) (pos : ∀ i, 0 < w i) (label : α → ℕ) (positive : ∀ i, 0 < label i)
    (M reserve k : ℕ) (hr : 0 < reserve) (F : Finset (Finset α)) (l Y : Finset α → ℝ)
    (card : ∀ C ∈ F, C.card = k)
    (eligible : ∀ C ∈ F, ∀ i ∈ C, label i ≤ M / (reserve * C.prod label))
    (hl : ∀ C ∈ F, 0 < l C) (rates : ∀ C ∈ F, ∀ i ∈ C, l C ≤ w i)
    (outside : ∀ C ∈ F, ∑ i ∈ (univ.filter (fun i => label i ≤ M/(reserve*C.prod label))) \ C,
      w i ≤ Y C) :
    ∑ C ∈ F, race (range C.card) (fun j => ((j+1 : ℕ) : ℝ)*l C) (Y C) ≤ 1 := by
  exact fixed_window_races_on univ w (fun i _ => pos i) label positive M reserve k hr F l Y
    (fun _ _ => subset_univ _) card eligible hl rates outside

/-- Ordinary classes of different cardinalities share the same ordering. -/
theorem ordinary_prefix_races_sum {α : Type*} [DecidableEq α] (S : Finset α)
    (w : α → ℝ) (pos : ∀ i ∈ S, 0 < w i) (F : Finset (Finset α))
    (sub : ∀ C ∈ F, C ⊆ S)
    (minimal : ∀ C ∈ F, ∀ D ∈ F, C ⊆ D → C = D)
    (l Y : Finset α → ℝ) (hl : ∀ C ∈ F, 0 < l C) (rates : ∀ C ∈ F, ∀ i ∈ C, l C ≤ w i)
    (outside : ∀ C ∈ F, ∑ i ∈ S \ C, w i ≤ Y C) :
    ∑ C ∈ F, race (range C.card) (fun j => ((j+1 : ℕ) : ℝ)*l C) (Y C) ≤ 1 := by
  classical
  apply le_trans (b := ∑ C ∈ F, orderMean w S.card S (prefixHit C))
  · apply sum_le_sum
    intro C hc
    exact orderMean_prefix_lower w _ S C _ _ (sub C hc) (card_le_card (sub C hc)) pos
      (hl C hc) (rates C hc) (outside C hc)
  · apply orderMean_family_le_one _ _ _ _ _ pos
    intro ps
    have wins (C : Finset α) (hit : prefixHit C ps = 1) :
        Anchor.wins (fun i => ps.idxOf i) (fun _ => 0) 0 C :=
      prefixHit_wins _ _ _ _ (fun _ _ => le_rfl) (by simpa using hit)
    by_cases h : ∃ C ∈ F, prefixHit C ps = 1
    · obtain ⟨C,hC,h1⟩ := h
      rw [sum_eq_single C,h1]
      · intro D hD ne
        apply (prefixHit_binary _ D).resolve_right
        intro h2
        have hnC : ¬ C ⊆ D := fun hh => ne (minimal C hC D hD hh).symm
        have hnD : ¬ D ⊆ C := fun hh => ne (minimal D hD C hC hh)
        obtain ⟨i,hiC,hiD⟩ := Finset.not_subset.mp hnC
        obtain ⟨j,hjD,hjC⟩ := Finset.not_subset.mp hnD
        exact lt_asymm ((wins C h1).2 i hiC j hjC le_rfl) ((wins D h2).2 j hjD i hiD le_rfl)
      · exact fun hn => (hn hC).elim
    · rw [sum_eq_zero (fun C hc => (prefixHit_binary _ C).resolve_right
          (fun hit => h ⟨C,hc,hit⟩))]
      norm_num

end Erdos708W1.Carrier

namespace Erdos708W1.LowMass
open Finset Carrier

theorem reserved_companion_cutoff (P : Profile) {M k m reserve : ℕ} {c : Choice}
    {A : CarrierLabel} (src : k ∈ assignedSources P M c A)
    (many : m ≤ ((k/A.modulus).primeFactors \ A.members).card)
    (pr : reserve.Prime) (outside : reserve ∉ A.members) {ps rest : List ℕ}
    (order : (powerOrder k.primeFactors k).reverse = ps ++ reserve :: rest)
    {p : ℕ} (hp : p ∈ rest) :
    fullPower k p ≤ (M/A.modulus) / outsideProduct A.members (m-1) := by
  classical
  have sorted := powerOrder_descending k.primeFactors k
  rw [order] at sorted
  have le := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 p hp
  apply le.trans
  have cof : ((k/A.modulus : ℕ) : ℤ) ∈ assignedCofactors P M c A := mem_image_of_mem _ src
  have res := (assigned_reserve P c A cof (by simpa only [Int.natAbs_natCast] using many)).2
  obtain ⟨bounds,_,assign,he⟩ := mem_filter.mp src
  have hk : 0 < k := (mem_Icc.mp bounds).1
  have hm := congrArg CarrierLabel.members he
  change A.members = members c at hm
  have primes : ∀ q ∈ A.members, Nat.Prime q := fun q hq => Nat.prime_of_mem_primeFactors
    (assigned_members P k c assign (hm ▸ hq))
  have hit : exactClass A.members A.exponent k = 1 := by
    conv_lhs => rw [he]
    exact CarrierLabel.source_matches _ _ _ hk (hm ▸ primes)
  have val := A.cofactor_valuations primes hk hit reserve
  rw [if_neg outside] at val
  have dvd := Nat.ordProj_dvd (k/A.modulus) reserve
  change reserve^((k/A.modulus).factorization reserve) ∣ k/A.modulus at dvd
  rw [val] at dvd
  exact (Nat.le_div_iff_mul_le (outsideProduct_pos ..)).mpr
    (res reserve _ pr (by simpa only [Int.natAbs_natCast] using dvd))

private theorem source_factor_perm (k : ℕ) :
    (powerOrder k.primeFactors k).reverse.Perm k.primeFactors.toList :=
  (List.reverse_perm _).trans (List.mergeSort_perm _ _)

theorem assigned_cofactor_outside (P : Profile) {M k : ℕ} {c : Choice} {A : CarrierLabel}
    (src : k ∈ assignedSources P M c A) :
    (k/A.modulus).primeFactors \ A.members = k.primeFactors \ members c := by
  classical
  obtain ⟨bounds,_,assign,he⟩ := mem_filter.mp src
  have hk : 0 < k := (mem_Icc.mp bounds).1
  have hm := congrArg CarrierLabel.members he
  change A.members = members c at hm
  have primes : ∀ q ∈ A.members, Nat.Prime q := fun q hq => Nat.prime_of_mem_primeFactors
    (assigned_members P k c assign (hm ▸ hq))
  have hit : exactClass A.members A.exponent k = 1 := by
    conv_lhs => rw [he]
    exact CarrierLabel.source_matches _ _ _ hk (hm ▸ primes)
  ext p
  by_cases hp : p ∈ A.members
  · simp [← hm,hp]
  · have val := A.cofactor_valuations primes hk hit p
    simp only [if_neg hp] at val
    simp [← hm,hp,← Nat.support_factorization,Finsupp.mem_support_iff,val]

theorem anchor_transition_count (P : Profile) {M k pivot reserve : ℕ} {A : CarrierLabel}
    (bases companions tail : List ℕ) (src : k ∈ assignedSources P M (.anchor pivot companions) A)
    (order : (powerOrder k.primeFactors k).reverse = pivot :: reserve :: bases)
    (τ hi : ℝ) (hτ : 0 < τ) (hD : 0 ≤ (coefficient : ℝ)-hi-crossingLevel)
    (pivotCap : sourceWeight P k pivot ≤ hi)
    (oldEnd : sourceWeight P k ((firstCross (sourceWeight P k) 0
      (weightOrder P k (reserve :: bases))).getLastD 0) ≤ τ)
    (newOrder : weightOrder P k bases = companions ++ tail)
    (above : ∀ p ∈ companions, τ < sourceWeight P k p) :
    let D := (coefficient : ℝ)-hi-crossingLevel
    let E := (reserve :: tail).toFinset
    let w := fun p => min (sourceWeight P k p) τ
    max (P.score k - coefficient) 0 ≤ max ((∑ p ∈ E, w p)-D) 0 ∧
      ⌊D/τ⌋₊+1 ≤ ((k/A.modulus).primeFactors \ A.members).card := by
  classical
  obtain ⟨bounds,pos,_,_⟩ := mem_filter.mp src
  have perm := source_factor_perm k
  rw [order] at perm
  have nd := perm.nodup_iff.mpr k.primeFactors.nodup_toList
  have wr : (weightOrder P k bases).Perm _ := List.mergeSort_perm _ _
  have ndw := wr.nodup_iff.mpr (nd.tail.tail.filter _)
  rw [newOrder] at ndw
  have inc {p : ℕ} (hp : p ∈ companions ++ tail) : p ∈ bases :=
    weightOrder_subset P k bases (newOrder ▸ hp)
  have nr := (List.nodup_cons.mp nd.tail).1
  have np := (List.nodup_cons.mp nd).1
  have ne : (reserve :: tail).Nodup := List.nodup_cons.mpr
    ⟨fun h => nr (inc (List.mem_append_right _ h)),(List.nodup_append.mp ndw).2.1⟩
  have extp {p : ℕ} (hp : p ∈ reserve :: tail) :
      p ∈ k.primeFactors \ members (.anchor pivot companions) := by
    have hrb : p ∈ reserve :: bases := by
      rcases List.mem_cons.mp hp with rfl | ht
      · simp
      · exact List.mem_cons_of_mem _ (inc (List.mem_append_right _ ht))
    refine mem_sdiff.mpr ⟨mem_toList.mp (perm.mem_iff.mp (List.mem_cons_of_mem _ hrb)), ?_⟩
    simp only [members,mem_insert, List.mem_toFinset]
    rintro (rfl | hc)
    · exact np hrb
    · rcases List.mem_cons.mp hp with rfl | ht
      · exact nr (inc (List.mem_append_left _ hc))
      · exact (List.nodup_append.mp ndw).2.2 hc ht
  have fee := anchor_transition_exterior P bases (mem_Icc.mp bounds).1 pos order τ hi hτ.le
    pivotCap oldEnd companions tail newOrder above
  dsimp only at fee ⊢
  rw [← List.sum_toFinset _ ne] at fee
  refine ⟨fee.1,?_⟩
  rw [assigned_cofactor_outside P src]
  apply (active_count_of_capped_sum _ _ hτ (fun _ _ => min_le_right ..) hD fee.2).trans
  exact card_le_card (fun _ hp => extp (List.mem_toFinset.mp (mem_filter.mp hp).1))

/-- The same splitting argument covers the ordinary branch with an empty initial
list and the anchored branch with its pivot as the initial list. -/
theorem assigned_crossing_exterior (P : Profile) {M k reserve : ℕ} {A : CarrierLabel}
    {c : Choice} (src : k ∈ assignedSources P M c A) (top bases : List ℕ)
    (order : (powerOrder k.primeFactors k).reverse = top ++ reserve :: bases)
    (loss l u upper : ℝ)
    (initial : ℝ := (top.map (sourceWeight P k)).sum)
    (hs : initial = (top.map (sourceWeight P k)).sum := by rfl)
    (labels : List ℕ := firstCross (sourceWeight P k) initial (weightOrder P k bases))
    (hc : labels = firstCross (sourceWeight P k) initial (weightOrder P k bases) := by rfl)
    (car : members c = (top ++ labels).toFinset)
    (start : initial ≤ crossingLevel) (bound : sourceWeight P k reserve ≤ loss)
    (hu : 0 < u) (hD : 0 ≤ (coefficient : ℝ)-loss-crossingLevel)
    (terminal : l ≤ sourceWeight P k (labels.getLastD 0) ∧
      sourceWeight P k (labels.getLastD 0) ≤ u ∧ sourceWeight P k (labels.getLastD 0) ≤ loss)
    (cell : initial + (labels.map (sourceWeight P k)).sum ≤ upper) :
    ∃ tail, weightOrder P k bases = labels ++ tail ∧
      max (P.score k - coefficient) 0 ≤ max ((∑ p ∈ (reserve :: tail).toFinset,
        min (sourceWeight P k p) u) - ((coefficient : ℝ)-loss+l-upper)) 0 ∧
      ⌊((coefficient : ℝ)-loss-crossingLevel)/u⌋₊+1 ≤
        ((k/A.modulus).primeFactors \ A.members).card := by
  classical
  obtain ⟨bounds,pos,_,_⟩ := mem_filter.mp src
  have perm := source_factor_perm k
  rw [order] at perm
  have nd := perm.nodup_iff.mpr k.primeFactors.nodup_toList
  have nr := (List.nodup_append.mp nd).2.1
  have wr : (weightOrder P k bases).Perm _ := List.mergeSort_perm _ _
  have nw := wr.nodup_iff.mpr (nr.tail.filter _)
  have dis := (List.nodup_cons.mp nr).1
  have nds := List.nodup_cons.mpr ⟨fun hr => dis (weightOrder_subset P k bases hr),nw⟩
  have score := powerOrder_score P k (mem_Icc.mp bounds).1
  rw [order,List.map_append,List.sum_append,List.map_cons,List.sum_cons,← hs] at score
  have sw := weightOrder_transform_sum P k bases (sourceWeight P k) (fun _ h => h)
  obtain ⟨pre,q,tail,split',cross,fee,count⟩ := crossing_exterior P bases reserve
    initial loss l u upper nds start (by rw [sw]; linarith) pos bound hu hD
    (hc ▸ terminal) (hc ▸ cell)
  have parts : weightOrder P k bases = labels ++ tail := by rw [hc,cross,split']; simp
  refine ⟨tail,parts,fee,?_⟩
  rw [assigned_cofactor_outside P src,car]
  apply count.trans (card_le_card _)
  intro p hp
  have ht := List.mem_toFinset.mp (mem_filter.mp hp).1
  have inc {i : ℕ} (h : i ∈ labels ++ tail) : i ∈ bases := weightOrder_subset P k bases (parts ▸ h)
  have rb : p ∈ reserve :: bases := by
    rcases List.mem_cons.mp ht with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (inc (List.mem_append_right _ h))
  refine mem_sdiff.mpr ⟨mem_toList.mp (perm.mem_iff.mp (List.mem_append_right _ rb)),?_⟩
  simp only [List.mem_toFinset,List.mem_append,not_or]
  refine ⟨fun h => (List.nodup_append.mp nd).2.2 h rb,?_⟩
  intro hl
  rw [parts] at nw
  rcases List.mem_cons.mp ht with rfl | h
  · exact dis (inc (List.mem_append_left _ hl))
  · exact (List.nodup_append.mp nw).2.2 hl h

end Erdos708W1.LowMass
