import Erdos708W1.SourcePrice

namespace Erdos708W1.LowMass
open Finset Carrier TailArithmetic

/-- Rational interval coverage, including right endpoints. -/
def rowCover {α : Type*} (lo hi : α → ℚ) (stop : ℚ) : ℚ → List α → Bool
  | start, [] => decide (stop ≤ start)
  | start, s :: ss => decide (lo s ≤ start) && rowCover lo hi stop (hi s) ss

theorem rowCover_sound {α : Type*} (lo hi : α → ℚ) (stop : ℚ) (ss : List α)
    {start : ℚ} (ok : rowCover lo hi stop start ss) {x : ℝ}
    (hx : (start:ℝ) < x) (hx' : x ≤ (stop:ℝ)) :
    ∃ s ∈ ss, (lo s:ℝ) < x ∧ x ≤ (hi s:ℝ) := by
  induction ss generalizing start with
  | nil =>
    have h : stop ≤ start := of_decide_eq_true ok
    exact False.elim ((not_lt.mpr (hx'.trans (by exact_mod_cast h))) hx)
  | cons s ss ih =>
    simp only [rowCover,Bool.and_eq_true] at ok
    obtain ⟨h,next⟩ := ok
    have h' : lo s ≤ start := of_decide_eq_true h
    by_cases right : x ≤ (hi s:ℝ)
    · exact ⟨s,List.mem_cons_self,lt_of_le_of_lt (by exact_mod_cast h') hx,right⟩
    · obtain ⟨t,ht,a,b⟩ := ih next (lt_of_not_ge right)
      exact ⟨t,List.mem_cons_of_mem _ ht,a,b⟩

theorem ordinary_slab_exists {w : ℝ} (hw : 0 < w) (cap : w ≤ 1) :
    ∃ s ∈ ordinary, (s.left:ℝ) < w ∧ w ≤ (s.right:ℝ) :=
  rowCover_sound Slab.left Slab.right 1 ordinary (start := 0) (by decide +kernel)
    (by simpa using hw) (by simpa using cap)

theorem anchor_row_exists {w : ℝ} (hw : 6/25 < w) (cap : w ≤ 1) :
    ∃ s ∈ anchor, (s.lo:ℝ) < w ∧ w ≤ (s.hi:ℝ) :=
  rowCover_sound AnchorRow.lo AnchorRow.hi 1 anchor (start := 6/25) (by decide +kernel)
    (by norm_num; exact hw) (by simpa using cap)

theorem anchor_tail_band_exists (s : AnchorRow) {θ : ℝ} (h : 0 < θ)
    (small : θ ≤ (Tail.edge s:ℝ)) :
    ∃ n : ℕ, (Tail.edge s:ℝ)*(9/10:ℝ)^(n+1) < θ ∧ θ ≤ (Tail.edge s:ℝ)*(9/10:ℝ)^n := by
  have he := h.trans_le small
  obtain ⟨n,a,b⟩ := exists_nat_pow_near_of_lt_one (div_pos h he) ((div_le_one he).mpr small)
    (by norm_num : (0:ℝ) < 9/10) (by norm_num : (9/10:ℝ) < 1)
  exact ⟨n,by simpa [mul_comm] using (lt_div_iff₀ he).mp a,
    by simpa [mul_comm] using (div_le_iff₀ he).mp b⟩

/-- Round the common target mean once, preserving both the balance and ceiling
requirements of the stored ordinary bill. -/
theorem ordinary_tail_rounding (s : Slab) {j : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (budget : j*θ ≤ (Tail.slabK s:ℝ)) :
    let Y : ℝ := conditional err
    let v := ⌈Y/θ⌉₊
    Y ≤ v*θ ∧ j ≤ 2*v ∧ (v:ℝ) ≤ Y/θ+1 := by
  intro Y v
  have pos : 0 ≤ Y := by norm_num [Y,conditional,err,mass]
  have lower : Y/θ ≤ (v:ℝ) := Nat.le_ceil _
  have upper := Nat.ceil_lt_add_one (div_nonneg pos hθ.le)
  have k : Tail.slabK s ≤ 2*(conditional err) := by
    unfold Tail.slabK
    linarith [le_max_left (0:ℚ) (s.left-1/64),
      show 1+eta ≤ 2*conditional err by norm_num [eta,conditional,err,mass]]
  have k' : (Tail.slabK s:ℝ) ≤ 2*Y := by dsimp [Y]; exact_mod_cast k
  have hy := (div_le_iff₀ hθ).mp lower
  refine ⟨hy,?_,upper.le⟩
  have bound : (j:ℝ)*θ ≤ (2*(v:ℝ))*θ := by linarith
  exact_mod_cast (le_of_mul_le_mul_right bound hθ)

theorem assigned_key_weights_eq (P : Profile) {M k n : ℕ} {c : Choice} {A : CarrierLabel}
    (src : k ∈ assignedSources P M c A) (other : n ∈ assignedSources P M c A)
    {p : ℕ} (mem : p ∈ members c) : sourceWeight P n p = sourceWeight P k p := by
  classical
  obtain ⟨bounds,_,assign,lab⟩ := mem_filter.mp other
  have hit : exactClass A.members A.exponent n = 1 := by
    rw [lab]
    exact CarrierLabel.source_matches _ _ _ (mem_Icc.mp bounds).1 fun i hi =>
      Nat.prime_of_mem_primeFactors (assigned_members P n c assign hi)
  simpa using assigned_target_weight P src hit mem

theorem ordinary_prefix_budget (pre : List ℕ) (q : ℕ) (w : ℕ → ℝ) (s : Slab)
    (bounded : ∀ p, w p ≤ 1) (low : (pre.map w).sum ≤ crossingLevel)
    (high : crossingLevel < (pre.map w).sum + w q) (small : w q ≤ 1/64)
    (floor' : ∀ p ∈ pre, w q ≤ w p)
    (left : (s.left:ℝ) < w ((pre ++ [q]).headD 0)) :
    pre.length * w q ≤ (Tail.slabK s:ℝ) := by
  cases pre with
  | nil =>
    simp at high
    have := bounded q
    norm_num [crossingLevel] at high
    linarith
  | cons p rest =>
    have lower (xs : List ℕ) (h : ∀ t ∈ xs, w q ≤ w t) :
        xs.length*w q ≤ (xs.map w).sum := by
      induction xs with
      | nil => simp
      | cons t ts ih =>
        have a := h t (by simp)
        have b := ih (fun i hi => h i (by simp [hi]))
        simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons]
        linarith
    have h := lower rest (fun t ht => floor' t (by simp [ht]))
    have hp := floor' p (by simp)
    simp at left low
    simp [Tail.slabK,eta, crossingLevel] at low ⊢
    rcases le_total 0 ((s.left:ℝ)-(64:ℝ)⁻¹) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith

/-- The reserve test and the actual ordinary crossing give the source count and capped
fee at the last selected weight. The slab is indexed by the first selected weight. -/
theorem ordinary_tail_source (P : Profile) {M k : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A)
    (small : sourceWeight P k (ps.getLastD 0) ≤ 1/64) :
    let w := sourceWeight P k
    let θ := w (ps.getLastD 0)
    ∃ s ∈ ordinary, (s.left:ℝ) < w (ps.headD 0) ∧ w (ps.headD 0) ≤ (s.right:ℝ) ∧
      0 < θ ∧ ((ps.length-1:ℕ):ℝ)*θ ≤ (Tail.slabK s:ℝ) ∧ ∃ reserve bases tail,
        (powerOrder k.primeFactors k).reverse = reserve :: bases ∧
        weightOrder P k bases = ps ++ tail ∧
        max (P.score k - coefficient) 0 ≤ max ((∑ p ∈ (reserve :: tail).toFinset,
          min (w p) θ) - (Tail.slabD s:ℝ)) 0 ∧
        ⌊(Tail.slabD s:ℝ)/θ⌋₊+1 ≤ ((k/A.modulus).primeFactors \ A.members).card := by
  classical
  intro w θ
  obtain ⟨bounds,pos,assign,_⟩ := mem_filter.mp src
  unfold Carrier.assign at assign
  split at assign
  · contradiction
  next reserve bases order =>
    dsimp only at assign
    split at assign
    next branch =>
      injection assign with same
      injection same with labels
      let ws := weightOrder P k bases
      have stop := (both_crossings P bases (mem_Icc.mp bounds).1 pos order).1
      obtain ⟨pre,q,rest,parts,cross,low,high⟩ := firstCross_split w 0 ws
        (by norm_num [crossingLevel]) (by simpa [ws,w] using stop)
      have psEq : ps = pre ++ [q] := labels.symm.trans cross
      have last : ps.getLastD 0 = q := by simp [psEq]
      have hθ : 0 < θ := by dsimp [θ]; rw [last]; linarith
      have headMem : ps.headD 0 ∈ ps := by
        cases ps with
        | nil => simp at psEq
        | cons _ _ => simp
      have positive : ∀ i ∈ ps, 0 < w i := by
        intro i hi
        have h := firstCross_subset w 0 ws (labels.symm ▸ hi)
        exact of_decide_eq_true (List.mem_filter.mp ((List.mergeSort_perm _ _).mem_iff.mp h)).2
      obtain ⟨s,hs,left,right⟩ := ordinary_slab_exists (positive _ headMem)
        (sourceWeight_bounds P k _).2
      let loss : ℝ := max (6/25) (s.right:ℝ)
      have lossLo : 6/25 ≤ loss := le_max_left ..
      have reserveBound : w reserve ≤ loss := by
        rw [labels] at branch
        change w reserve ≤ max (reserveAllowance θ) (w (ps.headD 0)) at branch
        exact branch.trans (max_le (by rw [reserveAllowance,if_pos (by dsimp [θ,w]; linarith)]; exact lossLo)
          (right.trans (le_max_right ..)))
      have one : s.right ≤ 1 := by
        have tab : ordinary.all (fun t => decide (t.right ≤ 1)) := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp tab s hs)
      have lossHi : loss ≤ 1 := max_le (by norm_num) (by exact_mod_cast one)
      have eqD : (Tail.slabD s:ℝ) = (coefficient:ℝ)-loss-crossingLevel := by
        simp [Tail.slabD,loss,threshold,eta,coefficient,crossingLevel]; ring
      have sorted := weightOrder_decreasing P k bases
      change ws.Pairwise _ at sorted
      rw [parts] at sorted
      have budget := ordinary_prefix_budget pre q w s (fun i => (sourceWeight_bounds P k i).2)
        (by simpa using low) (by simpa using high) (by simpa only [← last] using small)
        (fun i hi => (List.pairwise_append.mp sorted).2.2 i hi q (by simp))
        (by simpa only [← psEq] using left)
      refine ⟨s,hs,left,right,hθ,?_,?_⟩
      · simpa [θ,last,psEq] using budget
      have upper : (ps.map w).sum ≤ crossingLevel + θ := by
        change _ ≤ crossingLevel + w (ps.getLastD 0)
        rw [last,psEq]
        simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
        linarith
      obtain ⟨tail,split',fee,count⟩ := assigned_crossing_exterior P src [] bases
        (reserve := reserve) order loss θ θ (crossingLevel+θ) 0 rfl ps labels.symm rfl
        (by norm_num [crossingLevel]) reserveBound hθ
        (by norm_num [coefficient,crossingLevel] at *; linarith)
        ⟨le_rfl,le_rfl,by change θ ≤ loss; dsimp [θ,w] at *; linarith⟩ (by simpa using upper)
      refine ⟨reserve,bases,tail,order,split',?_,?_⟩
      · rw [eqD]
        convert fee using 2; ring
      · rwa [eqD]
    next => cases assign

theorem ordinary_slab_unique {s t : Slab} (hs : s ∈ ordinary) (ht : t ∈ ordinary)
    {w : ℝ} (sl : (s.left:ℝ) < w) (sr : w ≤ (s.right:ℝ))
    (tl : (t.left:ℝ) < w) (tr : w ≤ (t.right:ℝ)) : s = t := by
  have tab : ordinary.all (fun u => ordinary.all (fun v =>
      decide (u.right ≤ v.left ∨ v.right ≤ u.left ∨
        (u.left = v.left ∧ u.right = v.right ∧ u.z = v.z ∧ u.alpha = v.alpha ∧
         u.expUpper = v.expUpper ∧ u.radius = v.radius ∧ u.bill = v.bill)))) := by decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp tab s hs) t ht) with a|a|a
  · have h : (s.right:ℝ) ≤ t.left := by exact_mod_cast a
    linarith
  · have h : (t.right:ℝ) ≤ s.left := by exact_mod_cast a
    linarith
  · cases s; cases t; simp_all

theorem ordinary_reserve_shift (s : Slab) (hs : s ∈ ordinary) {θ : ℝ} {j : ℕ}
    (pos : 0 < θ) (small : θ ≤ 1/64) (budget : j*θ ≤ (Tail.slabK s:ℝ)) :
    j+1+6 ≤ ⌊(Tail.slabD s:ℝ)/θ⌋₊ ∧ 12/((6+3).factorial:ℝ) ≤ (err:ℝ) := by
  have tab : ordinary.all (fun t => decide (Tail.slabK t + 7/64 ≤ Tail.slabD t)) := by decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp tab s hs)
  have gap := Rat.cast_le (K := ℝ) |>.mpr h
  push_cast at gap
  constructor
  · apply Nat.le_floor
    apply (le_div_iff₀ pos).mpr
    push_cast
    linarith
  · norm_num [err,Nat.factorial]

theorem anchor_old_scale (s : AnchorRow) (hs : s ∈ anchor) {u v : ℝ}
    (cap : v ≤ (s.hi:ℝ)) (branch : reserveAllowance u < v) : u ≤ (s.tau:ℝ) := by
  have tab : anchor.all (fun t => decide
      ((t.hi ≤ 29/50 ∧ 3/25 ≤ t.tau) ∨ (t.hi ≤ 3/4 ∧ 9/50 ≤ t.tau) ∨
       (t.hi ≤ 1 ∧ 71/200 ≤ t.tau))) := by decide +kernel
  have data := of_decide_eq_true (List.all_eq_true.mp tab s hs)
  rcases data with h | h | h <;>
    obtain ⟨a,b⟩ := h <;>
    replace a := (Rat.cast_le (K := ℝ)).mpr a <;>
    replace b := (Rat.cast_le (K := ℝ)).mpr b <;>
    push_cast at a b <;> unfold reserveAllowance at branch <;> split_ifs at branch <;> linarith

/-- An assigned anchor supplies its old crossing cutoff, including when the
new terminal exceeds the row scale and the transition estimate is needed. -/
theorem assigned_anchor_row (P : Profile) {M k pivot : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor pivot ps) A) :
    let w := sourceWeight P k
    ∃ s ∈ anchor, (s.lo:ℝ) < w pivot ∧ w pivot ≤ (s.hi:ℝ) ∧
      ∃ reserve bases, (powerOrder k.primeFactors k).reverse = pivot :: reserve :: bases ∧
        w ((firstCross w 0 (weightOrder P k (reserve :: bases))).getLastD 0) ≤ (s.tau:ℝ) ∧
        ps = firstCross w (w pivot) (weightOrder P k bases) := by
  classical
  intro w
  obtain ⟨bounds,pos,h,_⟩ := mem_filter.mp src
  unfold Carrier.assign at h
  split at h
  · contradiction
  next p rest order =>
    dsimp only at h
    split at h
    · cases h
    next branch =>
      injection h with same
      injection same with pivotEq psEq
      subst p
      let u := w ((firstCross w 0 (weightOrder P k rest)).getLastD 0)
      have br : reserveAllowance u < w pivot :=
        lt_of_le_of_lt (le_max_left ..) (lt_of_not_ge branch)
      have bottom : 6/25 ≤ reserveAllowance u := by unfold reserveAllowance; split_ifs <;> norm_num
      obtain ⟨s,hs,a,b⟩ := anchor_row_exists (bottom.trans_lt br) (sourceWeight_bounds P k pivot).2
      have old := anchor_old_scale s hs b br
      cases rest with
      | nil =>
        have cross := (both_crossings P [] (mem_Icc.mp bounds).1 pos order).1
        norm_num [weightOrder,crossingLevel] at cross
      | cons reserve bases =>
        exact ⟨s,hs,a,b,reserve,bases,order,old,psEq.symm⟩

theorem anchor_transition_source (P : Profile) {M k pivot reserve : ℕ} {ps bases : List ℕ}
    {A : CarrierLabel} (src : k ∈ assignedSources P M (.anchor pivot ps) A)
    (s : AnchorRow) (hs : s ∈ anchor)
    (order : (powerOrder k.primeFactors k).reverse = pivot :: reserve :: bases)
    (old : sourceWeight P k ((firstCross (sourceWeight P k) 0
      (weightOrder P k (reserve :: bases))).getLastD 0) ≤ (s.tau:ℝ))
    (labels : ps = firstCross (sourceWeight P k) (sourceWeight P k pivot) (weightOrder P k bases))
    (cap : sourceWeight P k pivot ≤ (s.hi:ℝ))
    (overflow : (s.tau:ℝ) < sourceWeight P k (ps.getLastD 0)) :
    ∃ tail, weightOrder P k bases = ps ++ tail ∧
      max (P.score k - coefficient) 0 ≤ max ((∑ p ∈ (reserve :: tail).toFinset,
        min (sourceWeight P k p) (s.tau:ℝ)) - (Tail.anchorD s:ℝ)) 0 ∧
      ⌊(Tail.anchorD s:ℝ)/(s.tau:ℝ)⌋₊+1 ≤ ((k/A.modulus).primeFactors \ A.members).card := by
  classical
  obtain ⟨bounds,pos,_,_⟩ := mem_filter.mp src
  have stop := (both_crossings P (reserve :: bases) (mem_Icc.mp bounds).1 pos order).2
  obtain ⟨pre,q,tail,parts,eqn,_,_⟩ := firstCross_split (sourceWeight P k) (sourceWeight P k pivot)
    (weightOrder P k bases) ((sourceWeight_bounds ..).2.trans (by norm_num [crossingLevel])) stop
  have psEq := labels.trans eqn
  have split' : weightOrder P k bases = ps ++ tail := by simp [psEq,parts]
  have sorted := weightOrder_decreasing P k bases
  rw [parts] at sorted
  have above (p : ℕ) (hp : p ∈ ps) : (s.tau:ℝ) < sourceWeight P k p := by
    simp only [psEq,List.getLastD_concat] at overflow
    rw [psEq,List.mem_append,List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact overflow.trans_le ((List.pairwise_append.mp sorted).2.2 p hp q (by simp))
    · exact overflow
  have table : anchor.all (fun t => decide (0 < t.tau ∧ t.hi ≤ 1)) := by decide +kernel
  obtain ⟨ht,hh⟩ := of_decide_eq_true (List.all_eq_true.mp table s hs)
  have hi : (s.hi:ℝ) ≤ 1 := by exact_mod_cast hh
  have D : (Tail.anchorD s:ℝ) = (coefficient:ℝ)-(s.hi:ℝ)-crossingLevel := by
    simp [Tail.anchorD,coefficient,threshold,eta,crossingLevel]; ring
  rw [D]
  exact ⟨tail,split',anchor_transition_count P bases ps tail src order _ _ (by exact_mod_cast ht)
    (by norm_num [coefficient,crossingLevel]; linarith) cap old split' above⟩

/-- Remove inactive bases from the source suffix to obtain precisely the kind of
exterior witness used in the reserved Chernoff charge. -/
theorem ordinary_charging_set (P : Profile) {M k reserve : ℕ} {ps bases tail : List ℕ}
    {A : CarrierLabel} (src : k ∈ assignedSources P M (.ordinary ps) A)
    (order : (powerOrder k.primeFactors k).reverse = reserve :: bases)
    (parts : weightOrder P k bases = ps ++ tail) {θ D : ℝ} (hθ : 0 ≤ θ)
    (fee : max (P.score k - coefficient) 0 ≤ max ((∑ p ∈ (reserve :: tail).toFinset,
      min (sourceWeight P k p) θ) - D) 0) :
    ∃ S ⊆ P.primes \ A.members, max (P.score k - coefficient) 0 ≤
      max ((∑ p ∈ S, min θ (component P k p)) - D) 0 := by
  classical
  let B := (reserve :: tail).toFinset
  obtain ⟨_,_,_,lab⟩ := mem_filter.mp src
  have perm : (powerOrder k.primeFactors k).reverse.Perm k.primeFactors.toList :=
    (List.reverse_perm _).trans (List.mergeSort_perm _ _)
  rw [order] at perm
  have nd := List.nodup_cons.mp (perm.nodup_iff.mpr k.primeFactors.nodup_toList)
  have wr : (weightOrder P k bases).Perm _ := List.mergeSort_perm _ _
  have n := wr.nodup_iff.mpr (nd.2.filter _)
  rw [parts] at n
  have dis : ∀ p ∈ B, p ∉ A.members := by
    intro p h hc
    rw [lab] at hc
    change p ∈ ps.toFinset at hc
    have mem := List.mem_toFinset.mp hc
    rcases List.mem_cons.mp (List.mem_toFinset.mp h) with rfl | ht
    · exact nd.1 (weightOrder_subset P k bases (parts ▸ List.mem_append_left _ mem))
    · exact (List.nodup_append.mp n).2.2 mem ht
  refine ⟨B.filter (· ∈ P.primes),fun p hp => mem_sdiff.mpr
    ⟨(mem_filter.mp hp).2,dis p (mem_filter.mp hp).1⟩,?_⟩
  apply fee.trans_eq
  rw [sum_filter]
  congr 2
  apply sum_congr rfl
  intro p _
  by_cases hp : p ∈ P.primes <;> simp [sourceWeight,hp,min_comm,hθ]

theorem ordinary_tail_reserved_charge (P : Profile) {M k : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A)
    (small : sourceWeight P k (ps.getLastD 0) ≤ 1/64)
    {B ρ : ℝ} (hr : 0 < ρ) (hn : 0 < M/A.modulus)
    (massBound : ∑ p ∈ P.primes \ A.members, baseMass P p ≤ B) :
    let θ := sourceWeight P k (ps.getLastD 0)
    ∃ s ∈ ordinary, (s.left:ℝ) < sourceWeight P k (ps.headD 0) ∧
      sourceWeight P k (ps.headD 0) ≤ (s.right:ℝ) ∧ 0 < θ ∧
      ((ps.length-1:ℕ):ℝ)*θ ≤ (Tail.slabK s:ℝ) ∧
      (∀ n ∈ assignedSources P M (.ordinary ps) A, ⌊(Tail.slabD s:ℝ)/θ⌋₊+1 ≤
        ((n/A.modulus).primeFactors \ A.members).card) ∧
      (∑ n ∈ assignedSources P M (.ordinary ps) A, max (P.score n - coefficient) 0) /
        (((M/A.modulus:ℕ):ℝ)*ρ) ≤ θ/ρ * (if 31/10 ≤ (s.z:ℝ) then 1/3 else 1) *
        (s.z:ℝ)^(-((Tail.slabD s:ℝ)/θ)) * Real.exp (((s.z:ℝ)-1)*(B/θ)) := by
  classical
  intro θ
  obtain ⟨s,hs,sl,sr,pos,budget,_⟩ := ordinary_tail_source P src small
  have ne : ps ≠ [] := by
    rintro rfl
    have h := (assigned_crossing_minimal P _ _ src).1
    norm_num [crossingLevel] at h
  have head : ps.headD 0 ∈ ps := by cases ps <;> simp_all
  have last : ps.getLastD 0 ∈ ps := by
    cases ps with
    | nil => contradiction
    | cons p rest => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
  have allSources (n : ℕ) (hn' : n ∈ assignedSources P M (.ordinary ps) A) :
      (⌊(Tail.slabD s:ℝ)/θ⌋₊+1 ≤ ((n/A.modulus).primeFactors \ A.members).card) ∧
      ∃ S ⊆ P.primes \ A.members, max (P.score n - coefficient) 0 ≤
        max ((∑ p ∈ S, min θ (component P n p)) - (Tail.slabD s:ℝ)) 0 := by
    have eqH := assigned_key_weights_eq P src hn' (List.mem_toFinset.mpr head)
    have eqL := assigned_key_weights_eq P src hn' (List.mem_toFinset.mpr last)
    obtain ⟨t,ht,tl,tr,_,_,r,b,tail,order,parts,fee,many⟩ :=
      ordinary_tail_source P hn' (eqL.symm ▸ small)
    rw [eqH] at tl tr
    obtain rfl := ordinary_slab_unique hs ht sl sr tl tr
    rw [eqL] at fee many
    exact ⟨many,ordinary_charging_set P hn' order parts pos.le fee⟩
  have check := of_decide_eq_true (List.all_eq_true.mp ordinary_checked s hs)
  refine ⟨s,hs,sl,sr,pos,budget,fun n h => (allSources n h).1,?_⟩
  exact assigned_reserved_charge P M (.ordinary ps) A pos (by exact_mod_cast check.1)
    hr hn _ (fun n h => (allSources n h).1) (fun n h => (allSources n h).2) massBound

/-- The actual scale pays for the density loss before the price is rounded
outward to the geometric band edge. -/
theorem anchor_band_price (s : AnchorRow) (hs : s ∈ anchor) (C : Finset ℕ)
    (pr : ∀ p ∈ C, p.Prime) {k n : ℕ} (card : C.card = k+1)
    {d b μ : ℝ} (hd : 0 < d)
    (upper : d ≤ (Tail.edge s:ℝ)*(9/10:ℝ)^n)
    (count : (k:ℝ) ≤ 1+(Tail.anchorE s:ℝ)/d)
    (sampling : μ/b ≤ ((conditional (Tail.anchorErr s)/(9/10):ℚ):ℝ)/d) :
    let ρ := ∏ p ∈ C, (1-1/(p:ℝ))
    (d/ρ) * ((Real.exp ((2*mass:ℚ):ℝ)/(3:ℝ)^(Tail.anchorD s:ℝ))^(1/d) /
      ((s.alpha:ℝ)^k*(1-(s.alpha:ℝ))^(μ/b))) /
      ((eta:ℝ)*(1-(Tail.anchorErr s:ℝ))) ≤
      (s.radius:ℝ)^((1/(Tail.edge s:ℝ))*(10/9:ℝ)^n) /
      ((s.alpha:ℝ)*(eta:ℝ)*(1-(Tail.anchorErr s:ℝ))) := by
  intro ρ
  have tab : anchor.all (fun t => decide (0 < Tail.edge t ∧
    Tail.anchorE t + 3*Tail.edge t ≤ 1 ∧ Tail.anchorErr t < 1)) := by decide +kernel
  obtain ⟨edge, room, errLt⟩ := of_decide_eq_true (List.all_eq_true.mp tab s hs)
  obtain ⟨_,_,_,_,ha,_,hr,hr1,_⟩ := of_decide_eq_true (List.all_eq_true.mp anchor_checked s hs)
  have he : 0 < (Tail.edge s:ℝ) := by exact_mod_cast edge
  have e : (Tail.anchorErr s:ℝ) < 1 := by exact_mod_cast errLt
  have space : (Tail.anchorE s:ℝ)+3*(Tail.edge s:ℝ) ≤ 1 := by exact_mod_cast room
  have dEdge := upper.trans ((mul_le_mul_of_nonneg_left
    (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num) : (9/10:ℝ)^n ≤ 1) he.le).trans_eq (mul_one _))
  have cnt := mul_le_mul_of_nonneg_right count hd.le
  rw [add_mul,div_mul_cancel₀ _ hd.ne'] at cnt
  have dense := mul_le_mul_of_nonneg_left (carrier_density_loss C pr) hd.le
  rw [card,Nat.cast_add,Nat.cast_one] at dense
  have loss : d/ρ ≤ 1 := by dsimp [ρ]; nlinarith [dense,show d/ρ = d*(1/ρ) by ring]
  have a : 0 < (s.alpha:ℝ) := by exact_mod_cast ha
  have prob := anchor_exponential_price s hs hd k count sampling
  have rpos : 0 < (s.radius:ℝ) := by exact_mod_cast hr
  have rlt : (s.radius:ℝ) < 1 := by exact_mod_cast hr1
  have expLe : 1/(Tail.edge s:ℝ)*(10/9:ℝ)^n ≤ 1/d := by
    have i := one_div_le_one_div_of_le hd upper
    convert i using 1
    simp only [one_div,mul_inv_rev,← inv_pow]
    rw [show (9/10:ℝ)⁻¹ = 10/9 by norm_num,mul_comm]
  have monot := Real.rpow_le_rpow_of_exponent_ge rpos rlt.le expLe
  have rhoPos : 0 < ρ := prod_pos fun p hp => sub_pos.mpr ((div_lt_one (by exact_mod_cast (pr p hp).pos)).mpr
    (by exact_mod_cast (pr p hp).one_lt))
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left prob (div_nonneg hd.le rhoPos.le))
    (mul_nonneg (by norm_num [eta]) (by linarith)))
  calc
    _ ≤ (1 * ((s.radius:ℝ)^((1/(Tail.edge s:ℝ))*(10/9:ℝ)^n)/(s.alpha:ℝ))) /
        ((eta:ℝ)*(1-(Tail.anchorErr s:ℝ))) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num [eta]) (by linarith))
      exact mul_le_mul loss (div_le_div_of_nonneg_right monot a.le)
        (div_nonneg (Real.rpow_nonneg rpos.le _) a.le) zero_le_one
    _ = _ := by simp only [one_mul,div_eq_mul_inv,mul_inv_rev]; ring

theorem anchor_dominates_rest (P : Profile) {M k pivot reserve : ℕ} {ps bases : List ℕ}
    {A : CarrierLabel} (src : k ∈ assignedSources P M (.anchor pivot ps) A)
    (order : (powerOrder k.primeFactors k).reverse = pivot :: reserve :: bases) :
    ∀ i ∈ reserve :: bases, sourceWeight P k i ≤ sourceWeight P k pivot := by
  classical
  obtain ⟨_,_,assn,_⟩ := mem_filter.mp src
  unfold Carrier.assign at assn
  rw [order] at assn
  dsimp only at assn
  split at assn
  · cases assn
  next branch =>
    let w := sourceWeight P k
    let ws := weightOrder P k (reserve :: bases)
    intro i hi
    by_cases pos : 0 < w i
    · have perm : ws.Perm _ := List.mergeSort_perm _ _
      have mem := perm.mem_iff.mpr (List.mem_filter.mpr ⟨hi,decide_eq_true pos⟩)
      have sorted := weightOrder_decreasing P k (reserve :: bases)
      change ws.Pairwise _ at sorted
      have head : w ((firstCross w 0 ws).headD 0) < w pivot :=
        lt_of_le_of_lt (le_max_right ..) (lt_of_not_ge branch)
      cases eqn : ws with
      | nil => rw [eqn] at mem; contradiction
      | cons q qs =>
        rw [eqn] at head mem sorted
        have he : (firstCross w 0 (q::qs)).headD 0 = q := by unfold firstCross; split <;> rfl
        rw [he] at head
        exact (List.mem_cons.mp mem).elim (fun h => h ▸ head.le)
          (fun h => ((List.pairwise_cons.mp sorted).1 _ h).trans head.le)
    · exact (le_of_not_gt pos).trans (sourceWeight_bounds ..).1

theorem anchor_regular_source (P : Profile) {M k pivot reserve : ℕ} {ps bases : List ℕ}
    {A : CarrierLabel} (src : k ∈ assignedSources P M (.anchor pivot ps) A)
    (s : AnchorRow) (hs : s ∈ anchor)
    (order : (powerOrder k.primeFactors k).reverse = pivot :: reserve :: bases)
    (labels : ps = firstCross (sourceWeight P k) (sourceWeight P k pivot) (weightOrder P k bases))
    (cap : sourceWeight P k pivot ≤ (s.hi:ℝ)) :
    let θ := sourceWeight P k (ps.getLastD 0)
    0 < θ ∧ ∃ tail, weightOrder P k bases = ps ++ tail ∧
      max (P.score k - coefficient) 0 ≤ max ((∑ p ∈ (reserve :: tail).toFinset,
        min (sourceWeight P k p) θ) - (Tail.anchorD s:ℝ)) 0 ∧
      ⌊(Tail.anchorD s:ℝ)/θ⌋₊+1 ≤ ((k/A.modulus).primeFactors \ A.members).card := by
  classical
  intro θ
  obtain ⟨bounds,pos,_,_⟩ := mem_filter.mp src
  let w := sourceWeight P k
  have stop := (both_crossings P (reserve :: bases) (mem_Icc.mp bounds).1 pos order).2
  have start : w pivot ≤ crossingLevel := (sourceWeight_bounds ..).2.trans (by norm_num [crossingLevel])
  obtain ⟨pre,q,rest,parts,cross,low,high⟩ := firstCross_split w (w pivot) (weightOrder P k bases) start stop
  have psEq := labels.trans cross
  have last : ps.getLastD 0 = q := by simp [psEq]
  have eqθ : θ = w q := congrArg w last
  have hθ : 0 < θ := by rw [eqθ]; linarith
  have upper : w pivot + (ps.map w).sum ≤ crossingLevel + θ := by
    simp [psEq,eqθ]; linarith
  have dom := anchor_dominates_rest P src order
  have qMem : q ∈ bases := weightOrder_subset P k bases (by simp [parts])
  have tab : anchor.all (fun t => decide (t.hi ≤ 1)) := by decide +kernel
  have hi : (s.hi:ℝ) ≤ 1 := by exact_mod_cast of_decide_eq_true (List.all_eq_true.mp tab s hs)
  have D : (Tail.anchorD s:ℝ) = (coefficient:ℝ)-(s.hi:ℝ)-crossingLevel := by
    simp [Tail.anchorD,coefficient,threshold,eta,crossingLevel]; ring
  obtain ⟨tail,sp,fee,many⟩ := assigned_crossing_exterior P src [pivot] bases (reserve := reserve)
    order (s.hi:ℝ) θ θ (crossingLevel+θ) (w pivot) (by simp [w]) ps labels (by simp [members]) start
    ((dom reserve (by simp)).trans cap) hθ (by norm_num [coefficient,crossingLevel]; linarith)
    ⟨le_rfl,le_rfl,(by rw [last]; exact (dom q (by simp [qMem])).trans cap)⟩ upper
  rw [D]
  refine ⟨hθ,tail,sp,?_,many⟩
  convert fee using 2; ring

theorem assigned_anchor_source (P : Profile) {M k pivot : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.anchor pivot ps) A) :
    ∃ s ∈ anchor, (s.lo:ℝ) < sourceWeight P k pivot ∧ sourceWeight P k pivot ≤ (s.hi:ℝ) ∧
      let d := min (sourceWeight P k (ps.getLastD 0)) (s.tau:ℝ)
      0 < d ∧ ∃ reserve bases tail,
        (powerOrder k.primeFactors k).reverse = pivot :: reserve :: bases ∧
        weightOrder P k bases = ps ++ tail ∧
        max (P.score k - coefficient) 0 ≤ max ((∑ p ∈ (reserve :: tail).toFinset,
          min (sourceWeight P k p) d) - (Tail.anchorD s:ℝ)) 0 ∧
        ⌊(Tail.anchorD s:ℝ)/d⌋₊+1 ≤ ((k/A.modulus).primeFactors \ A.members).card := by
  obtain ⟨s,hs,lo,hi,r,b,order,old,labels⟩ := assigned_anchor_row P src
  refine ⟨s,hs,lo,hi,?_⟩
  dsimp only
  rcases le_or_gt (sourceWeight P k (ps.getLastD 0)) (s.tau:ℝ) with h | h
  · rw [min_eq_left h]
    obtain ⟨pos,tail,split',fee,count⟩ := anchor_regular_source P src s hs order labels hi
    exact ⟨pos,r,b,tail,order,split',fee,count⟩
  · rw [min_eq_right h.le]
    have tab : anchor.all (fun t => decide (0 < t.tau)) := by decide +kernel
    obtain ⟨tail,split',fee,count⟩ := anchor_transition_source P src s hs order old labels hi h
    exact ⟨by exact_mod_cast of_decide_eq_true (List.all_eq_true.mp tab s hs),r,b,tail,order,split',fee,count⟩

theorem anchor_reserve_parameters (s : AnchorRow) (hs : s ∈ anchor) {k : ℕ} {d : ℝ}
    (hd : 0 < d) (cap : d ≤ (s.tau:ℝ)) (size : (k:ℝ) ≤ 1+(Tail.anchorE s:ℝ)/d) :
    ∃ o : ℕ, 1 ≤ o ∧ k+1+o ≤ ⌊(Tail.anchorD s:ℝ)/d⌋₊ ∧
      12/((o+3).factorial:ℝ) ≤ (Tail.anchorErr s:ℝ) := by
  let n := ⌊(Tail.anchorD s-Tail.anchorE s)/s.tau⌋.toNat
  have tab : anchor.all (fun t => decide (4 ≤ ⌊(Tail.anchorD t-Tail.anchorE t)/t.tau⌋.toNat-2 ∧
    0 < t.tau ∧ 0 ≤ Tail.anchorD t-Tail.anchorE t)) := by decide +kernel
  obtain ⟨shift,tau,delta⟩ := of_decide_eq_true (List.all_eq_true.mp tab s hs)
  change 4 ≤ n-2 at shift
  have fn : (n:ℚ) ≤ (Tail.anchorD s-Tail.anchorE s)/s.tau := by
    dsimp [n]; exact Nat.floor_le (div_nonneg delta tau.le)
  have bounded := (le_div_iff₀ tau).mp fn
  have bnd : (n:ℝ)*(s.tau:ℝ) ≤ (Tail.anchorD s:ℝ)-(Tail.anchorE s:ℝ) := by exact_mod_cast bounded
  have small := (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg n)).trans bnd
  have cnt := mul_le_mul_of_nonneg_right size hd.le
  rw [add_mul,div_mul_cancel₀ _ hd.ne'] at cnt
  refine ⟨n-2,by omega,?_,?_⟩
  · apply Nat.le_floor
    apply (le_div_iff₀ hd).mpr
    push_cast [show 2 ≤ n by omega]
    linarith
  · have h : (12:ℚ)/(n-2+3).factorial ≤ Tail.anchorErr s := le_max_right ..
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    exact h'

theorem anchor_companion_count (P : Profile) {M k pivot reserve : ℕ} {ps bases : List ℕ}
    {A : CarrierLabel} (src : k ∈ assignedSources P M (.anchor pivot ps) A)
    (order : (powerOrder k.primeFactors k).reverse = pivot :: reserve :: bases)
    (labels : ps = firstCross (sourceWeight P k) (sourceWeight P k pivot) (weightOrder P k bases))
    {d : ℝ} (hd : 0 < d) (scale : d ≤ sourceWeight P k (ps.getLastD 0))
    (s : AnchorRow) (lo : (s.lo:ℝ) ≤ sourceWeight P k pivot) :
    (ps.toFinset.card:ℝ) ≤ 1+(Tail.anchorE s:ℝ)/d := by
  classical
  obtain ⟨b,pos,_,_⟩ := mem_filter.mp src
  let w := sourceWeight P k
  have stop := (both_crossings P (reserve :: bases) (mem_Icc.mp b).1 pos order).2
  obtain ⟨pre,q,tail,split',cross,low,_⟩ := firstCross_split w (w pivot) (weightOrder P k bases)
    ((sourceWeight_bounds ..).2.trans (by norm_num [crossingLevel])) stop
  have eqn := labels.trans cross
  have sort := weightOrder_decreasing P k bases
  rw [split'] at sort
  have last : ps.getLastD 0 = q := by simp [eqn]
  rw [last] at scale
  have floor' := fun i (hi : i ∈ pre) =>
    scale.trans ((List.pairwise_append.mp sort).2.2 i hi q (by simp))
  have bound (xs : List ℕ) (all : ∀ i ∈ xs, d ≤ w i) : xs.length*d ≤ (xs.map w).sum := by
    induction xs with
    | nil => simp
    | cons p rest ih =>
      have tailB := ih (fun i hi => all i (by simp [hi]))
      have head := all p (by simp)
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons]
      linarith
  have cnt := bound pre floor'
  have size := List.toFinset_card_le ps
  rw [show ps.length = pre.length+1 by simp [eqn]] at size
  have hcast : (ps.toFinset.card:ℝ) ≤ (pre.length:ℝ)+1 := by exact_mod_cast size
  apply hcast.trans
  suffices h : (pre.length:ℝ) ≤ (Tail.anchorE s:ℝ)/d by linarith
  apply (le_div_iff₀ hd).mpr
  unfold Tail.anchorE eta crossingLevel at *
  push_cast
  change (s.lo:ℝ) ≤ w pivot at lo
  linarith

end Erdos708W1.LowMass
