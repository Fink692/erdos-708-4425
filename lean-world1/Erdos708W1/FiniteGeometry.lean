import Erdos708W1.AnchorEligibility

namespace Erdos708W1.FiniteGeometry

/-- Half-open integer bounds on the 32 by 8 mesh, in certificate order. -/
structure Box where
  xlo : Nat
  xhi : Nat
  ylo : Nat
  yhi : Nat

def contains (b : Box) (i j : Nat) : Bool :=
  decide (b.xlo ≤ i ∧ i < b.xhi ∧ b.ylo ≤ j ∧ j < b.yhi)

def partition (boxes : List Box) : Bool :=
  (List.range 32).all fun i => (List.range 8).all fun j =>
    (boxes.filter (fun b => contains b i j)).length == 1

private theorem mesh_index {N : ℕ} (hn : 0 < N) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    ∃ i < N, (i:ℝ) ≤ N*x ∧ N*x ≤ i+1 := by
  have bot := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) hx)
  have top := Nat.lt_floor_add_one ((N:ℝ)*x)
  have bound := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg N)
  rw [mul_one] at bound
  by_cases h : ⌊(N:ℝ)*x⌋₊ < N
  · exact ⟨_,h,bot,top.le⟩
  · refine ⟨N-1,by omega,?_,?_⟩
    · exact le_trans (by exact_mod_cast (show N-1 ≤ ⌊(N:ℝ)*x⌋₊ by omega)) bot
    · simpa [Nat.cast_sub hn] using bound

theorem select_box {boxes : List Box} (valid : partition boxes = true) {x y : ℝ}
    (xl : 0 ≤ x) (xu : x ≤ 1) (yl : 0 ≤ y) (yu : y ≤ 1) :
    ∃ b ∈ boxes, (b.xlo:ℝ) ≤ 32*x ∧ 32*x ≤ b.xhi ∧
      (b.ylo:ℝ) ≤ 8*y ∧ 8*y ≤ b.yhi := by
  obtain ⟨i,hi,il,iu⟩ := mesh_index (N := 32) (by decide) xl xu
  obtain ⟨j,hj,jl,ju⟩ := mesh_index (N := 8) (by decide) yl yu
  have one := List.all_eq_true.mp (List.all_eq_true.mp valid i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  have len : (boxes.filter (fun b => contains b i j)).length = 1 := beq_iff_eq.mp one
  have non : boxes.filter (fun b => contains b i j) ≠ [] := by intro h; simp [h] at len
  let b := (boxes.filter (fun b => contains b i j)).head non
  obtain ⟨mem,ok⟩ := List.mem_filter.mp (List.head_mem non)
  obtain ⟨a,c,e,f⟩ := of_decide_eq_true (show contains b i j = true from ok)
  norm_num at il iu jl ju
  exact ⟨b,mem,(by exact_mod_cast a : (b.xlo:ℝ) ≤ i) |>.trans il,
    iu.trans (by exact_mod_cast Nat.succ_le_of_lt c),
    (by exact_mod_cast e : (b.ylo:ℝ) ≤ j) |>.trans jl,
    ju.trans (by exact_mod_cast Nat.succ_le_of_lt f)⟩

end Erdos708W1.FiniteGeometry