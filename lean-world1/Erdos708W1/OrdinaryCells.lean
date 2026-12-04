import Erdos708W1.FiniteGeometry

namespace Erdos708W1.FiniteGeometry
open LowMass TailArithmetic Carrier Finset

structure OrdinaryRow where
  code : ℤ
  moment : ℕ
  bill : ℕ

structure Slice where
  lo : ℚ
  hi : ℚ
  rows : List OrdinaryRow

structure Strip where
  lo : ℚ
  hi : ℚ
  slices : List Slice

def bottom (h : ℕ) : ℚ := max (1/64) (2+eta-h)
def top (h : ℕ) : ℚ := min 1 ((1+eta)/(h-1))

def slicesCover (ss : List Slice) : Bool :=
  rowCover Slice.lo Slice.hi 1 0 ss && ss.any (fun t => decide (t.lo ≤ 0 ∧ 0 ≤ t.hi))

def stripsCover (h : ℕ) (ss : List Strip) : Bool :=
  rowCover Strip.lo Strip.hi (top h) (bottom h) ss && ss.all (fun t => slicesCover t.slices)

theorem select_ordinary_cell {h : ℕ} {ss : List Strip} (ok : stripsCover h ss = true)
    {θ z : ℝ} (hl : (bottom h:ℝ) < θ) (hu : θ ≤ (top h:ℝ)) (zl : 0 ≤ z) (zu : z ≤ 1) :
    ∃ s ∈ ss, (s.lo:ℝ) < θ ∧ θ ≤ (s.hi:ℝ) ∧
      ∃ t ∈ s.slices, (t.lo:ℝ) ≤ z ∧ z ≤ (t.hi:ℝ) := by
  simp only [stripsCover,Bool.and_eq_true] at ok
  obtain ⟨theta,all⟩ := ok
  obtain ⟨s,hs,a,b⟩ := rowCover_sound _ _ _ _ theta hl hu
  have v := List.all_eq_true.mp all s hs
  simp only [slicesCover,Bool.and_eq_true] at v
  obtain ⟨slices,zero⟩ := v
  refine ⟨s,hs,a,b,?_⟩
  rcases zl.eq_or_lt with rfl | pos
  · obtain ⟨t,ht,v⟩ := List.any_eq_true.mp zero
    have h : t.lo ≤ 0 ∧ 0 ≤ t.hi := of_decide_eq_true v
    exact ⟨t,ht,by exact_mod_cast h.1,by exact_mod_cast h.2⟩
  · obtain ⟨t,ht,l,u⟩ := rowCover_sound Slice.lo Slice.hi 1 _ slices (by simpa using pos) (by simpa using zu)
    exact ⟨t,ht,l.le,u⟩

/-- The actual crossing forces the strict lower endpoint, even for a
two-label key at the feasibility boundary. -/
theorem ordinary_finite_domain (P : Profile) {M k : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A)
    (finite : 1/64 < sourceWeight P k (ps.getLastD 0)) :
    let θ := sourceWeight P k (ps.getLastD 0)
    2 ≤ ps.length ∧ ps.length ≤ 67 ∧ (bottom ps.length:ℝ) < θ ∧ θ ≤ (top ps.length:ℝ) := by
  classical
  intro θ
  obtain ⟨_,ne,all⟩ := ordinary_selected_weights P src
  have last : ps.getLastD 0 ∈ ps := by
    cases ps with
    | nil => contradiction
    | cons p xs => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
  obtain ⟨cross,cap⟩ := assigned_crossing_minimal P _ _ src
  change crossingLevel < 0+(ps.map (sourceWeight P k)).sum at cross
  have minsum := cap _ last
  change 0+(ps.map (sourceWeight P k)).sum - θ ≤ crossingLevel at minsum
  let pre := ps.dropLast
  have parts : ps = pre ++ [ps.getLastD 0] := by
    have e : ps.getLastD 0 = ps.getLast ne := by cases ps <;> simp_all [List.getLastD]
    rw [e]
    exact (List.dropLast_append_getLast ne).symm
  have len : pre.length+1 = ps.length := by simpa using congrArg List.length parts.symm
  have bounds (xs : List ℕ) (sub : xs ⊆ ps) :
      xs.length*θ ≤ (xs.map (sourceWeight P k)).sum ∧
      (xs.map (sourceWeight P k)).sum ≤ (xs.length:ℝ) := by
    induction xs with
    | nil => simp
    | cons p qs ih =>
      obtain ⟨l,u⟩ := ih (fun i h => sub (List.mem_cons_of_mem _ h))
      have bl := (all p (sub (by simp))).2
      have bu := (sourceWeight_bounds P k p).2
      change θ ≤ _ at bl
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      constructor <;> linarith
  obtain ⟨lower,upper⟩ := bounds pre (fun i h => parts ▸ List.mem_append_left _ h)
  have total : (ps.map (sourceWeight P k)).sum = (pre.map (sourceWeight P k)).sum + θ := by
    conv_lhs => rw [parts,List.map_append,List.sum_append]
    simp [θ]
  rw [total] at cross minsum
  have L : (pre.length:ℝ)+1 = ps.length := by exact_mod_cast len
  have theta1 := (sourceWeight_bounds P k (ps.getLastD 0)).2
  change θ ≤ 1 at theta1
  have pos : 1/64 < θ := finite
  have npos : 0 < pre.length := by
    have t : (0:ℝ) < pre.length := by norm_num [crossingLevel] at cross; linarith
    exact_mod_cast t
  have one : (1:ℝ) < ps.length := by exact_mod_cast (show 1 < ps.length by omega)
  have size : ps.length ≤ 67 := by
    have mult := mul_le_mul_of_nonneg_left pos.le (Nat.cast_nonneg pre.length)
    have lim : (pre.length:ℝ) < 67 := by norm_num [crossingLevel] at minsum; linarith
    have small : pre.length < 67 := by exact_mod_cast lim
    omega
  refine ⟨by omega,size,?_,?_⟩
  · simp only [bottom,Rat.cast_max,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_sub,
      Rat.cast_add,Rat.cast_natCast,lt_max_iff,max_lt_iff]
    constructor
    · exact pos
    · norm_num [eta,crossingLevel] at cross ⊢
      linarith
  · simp only [top,Rat.cast_min,Rat.cast_one,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_natCast,le_min_iff]
    refine ⟨theta1,(le_div_iff₀ (sub_pos.mpr one)).mpr ?_⟩
    rw [← L,add_sub_cancel_right,mul_comm]
    norm_num [eta,crossingLevel] at minsum ⊢
    linarith

end Erdos708W1.FiniteGeometry