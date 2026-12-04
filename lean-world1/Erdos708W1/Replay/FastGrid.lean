import Erdos708W1.Replay.Ranges

namespace Erdos708W1.Replay
open LowMass

private def lineHeight (v a : ℚ) (k : Nat) := (a-k)*v^k

private theorem line_step (v a : ℚ) (k : Nat) :
    lineHeight v a (k+1) - lineHeight v a k = v^k*((a-k)*(v-1)-v) := by
  unfold lineHeight
  push_cast
  rw [pow_succ]
  ring

private def topIndex (v a : ℚ) := ⌈a - v/(v-1)⌉₊

private theorem rising {v a : ℚ} (hv : 1 < v) {k : Nat} (hk : k < topIndex v a) :
    lineHeight v a k ≤ lineHeight v a (k+1) := by
  have hk' := Nat.lt_ceil.mp hk
  have cmp : v/(v-1) ≤ a-k := by linarith
  have mul := (div_le_iff₀ (sub_pos.mpr hv)).mp cmp
  exact sub_nonneg.mp ((line_step v a k) ▸ mul_nonneg (pow_nonneg (by linarith) _) (sub_nonneg.mpr mul))

private theorem falling {v a : ℚ} (hv : 1 < v) {k : Nat} (hk : topIndex v a ≤ k) :
    lineHeight v a (k+1) ≤ lineHeight v a k := by
  have hk' := Nat.ceil_le.mp hk
  have cmp : a-k ≤ v/(v-1) := by linarith
  have mul := (le_div_iff₀ (sub_pos.mpr hv)).mp cmp
  exact sub_nonpos.mp ((line_step v a k) ▸ mul_nonpos_of_nonneg_of_nonpos
    (pow_nonneg (by linarith) _) (sub_nonpos.mpr mul))

private theorem height_le_clipped {v a : ℚ} (hv : 1 < v) (k K : Nat) (hk : k ≤ K) :
    lineHeight v a k ≤ lineHeight v a (min K (topIndex v a)) := by
  let j := min K (topIndex v a)
  by_cases h : k ≤ j
  · have aux (m : Nat) (hm : k ≤ m) : m ≤ j → lineHeight v a k ≤ lineHeight v a m := by
      induction m, hm using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ m hm ih =>
        intro hnext
        exact (ih (by omega)).trans (rising hv (lt_of_lt_of_le (by omega : m < j) (min_le_right ..)))
    exact aux _ h le_rfl
  · have lt : j < k := by omega
    have hj : j = topIndex v a := by dsimp [j] at *; omega
    have aux (m : Nat) (hm : j ≤ m) : lineHeight v a m ≤ lineHeight v a j := by
      induction m, hm using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih => exact (falling hv (hj ▸ hm)).trans ih
    exact aux _ lt.le

private theorem powerUpper_shift (v x : ℚ) (hx : 0 ≤ x) (k : Nat) :
    powerUpper v (x+k) = powerUpper v x * v^k := by
  unfold powerUpper
  dsimp only
  rw [Nat.floor_add_natCast hx, pow_add, Nat.cast_add]
  ring

private theorem powerUpper_nonneg {v x : ℚ} (hv : 1 ≤ v) (hx : 0 ≤ x) : 0 ≤ powerUpper v x := by
  unfold powerUpper
  apply mul_nonneg (pow_nonneg (by linarith) _)
  nlinarith [Nat.floor_le hx, mul_nonneg (sub_nonneg.mpr (Nat.floor_le hx)) (sub_nonneg.mpr hv)]

private def gridTerm (v b K lo : ℚ) (i : Nat) :=
  let left := (i:ℚ)*b/8
  (1-left/K)*powerUpper v ((left+b/8)/b)/lo

private theorem gridTerm_blocks {v b K lo : ℚ} (hb : b ≠ 0) (hK : K ≠ 0) (r k : Nat) :
    gridTerm v b K lo (r+8*k) =
      lineHeight v (K/b-(r:ℚ)/8) k * (powerUpper v (((r:ℚ)+1)/8) / ((K/b)*lo)) := by
  unfold gridTerm lineHeight
  push_cast
  have arg : ((((r:ℚ)+8*k)*b/8+b/8)/b) = ((r:ℚ)+1)/8+k := by field_simp; ring
  rw [arg, powerUpper_shift _ _ (by positivity)]
  by_cases hl : lo = 0
  · simp [hl]
  · field_simp
    ring

private def candidate (v b K : ℚ) (N r : Nat) :=
  r + 8 * min ((N-1-r)/8) (topIndex v (K/b-(r:ℚ)/8))

private def candidates (v b K : ℚ) (N : Nat) : List Nat :=
  (List.range (min 8 N)).map (candidate v b K N)

private theorem candidate_lt {v b K : ℚ} {N r : Nat} (hr : r < N) : candidate v b K N r < N := by
  unfold candidate
  omega

private theorem gridTerm_dominated {v b K lo : ℚ} (hv : 1 < v) (hb : 0 < b) (hK : 0 < K)
    (hl : 0 < lo) {N i : Nat} (hi : i < N) :
    ∃ j ∈ candidates v b K N, gridTerm v b K lo i ≤ gridTerm v b K lo j := by
  let r := i % 8
  let k := i / 8
  have eqi : r+8*k = i := Nat.mod_add_div .. 
  have hr : r < min 8 N := by dsimp [r]; omega
  refine ⟨candidate v b K N r,List.mem_map.mpr ⟨r,List.mem_range.mpr hr,rfl⟩,?_⟩
  conv_lhs => rw [← eqi]
  unfold candidate
  rw [gridTerm_blocks hb.ne' hK.ne',gridTerm_blocks hb.ne' hK.ne']
  apply mul_le_mul_of_nonneg_right (height_le_clipped hv k _ (by omega))
  apply div_nonneg (powerUpper_nonneg hv.le (by positivity))
  positivity

private def foldPeak (f : Nat → ℚ) (xs : List Nat) (seed : ℚ) :=
  xs.foldl (fun a i => max a (f i)) seed

private theorem foldPeak_le {f : Nat → ℚ} {xs : List Nat} {seed t : ℚ} :
    foldPeak f xs seed ≤ t ↔ seed ≤ t ∧ ∀ i ∈ xs, f i ≤ t := by
  induction xs generalizing seed with
  | nil => simp [foldPeak]
  | cons i xs ih =>
    change foldPeak f xs (max seed (f i)) ≤ t ↔ _
    rw [ih,max_le_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

private theorem valid_candidates {v b K : ℚ} {N i : Nat} (hi : i ∈ candidates v b K N) : i < N := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
  exact candidate_lt (lt_of_lt_of_le (List.mem_range.mp hr) (min_le_right ..))

private theorem dominated_fold {v b K lo : ℚ} (hv : 1 < v) (hb : 0 < b) (hK : 0 < K)
    (hl : 0 < lo) (N : Nat) (seed : ℚ) :
    foldPeak (gridTerm v b K lo) (List.range N) seed =
    foldPeak (gridTerm v b K lo) (candidates v b K N) seed := by
  apply le_antisymm
  · have bound := @foldPeak_le (gridTerm v b K lo) (candidates v b K N) seed _ |>.mp le_rfl
    apply foldPeak_le.mpr
    refine ⟨bound.1, ?_⟩
    intro i hi
    obtain ⟨j,hj,le⟩ := gridTerm_dominated hv hb hK hl (List.mem_range.mp hi)
    exact le.trans (bound.2 j hj)
  · have bound := @foldPeak_le (gridTerm v b K lo) (List.range N) seed _ |>.mp le_rfl
    exact foldPeak_le.mpr ⟨bound.1, fun i hi => bound.2 i (List.mem_range.mpr (valid_candidates hi))⟩

def fastGridPeak (v b K lo seed : ℚ) : ℚ :=
  let N := ⌈8*K/b⌉₊
  if 1 < v ∧ 0 < b ∧ 0 < K ∧ 0 < lo then
    foldPeak (gridTerm v b K lo) (candidates v b K N) seed
  else foldPeak (gridTerm v b K lo) (List.range N) seed

theorem gridPeak_eq_fast (v b K lo seed : ℚ) :
    (List.range ⌈8*K/b⌉₊).foldl (fun high i =>
      let left := (i:ℚ)*b/8
      max high ((1-left/K)*powerUpper v ((left+b/8)/b)/lo)) seed =
    fastGridPeak v b K lo seed := by
  have convert (xs : List Nat) (start : ℚ) :
      (xs : List ℚ).foldl (fun acc (i : ℚ) =>
        let left := i*b/8
        max acc ((1-left/K)*powerUpper v ((left+b/8)/b)/lo)) start =
      foldPeak (gridTerm v b K lo) xs start := by
    induction xs generalizing start with
    | nil => rfl
    | cons i xs ih => exact ih _
  rw [convert]
  unfold fastGridPeak
  dsimp only
  split
  next ok => exact dominated_fold ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 _ _
  next => rfl

def fastGridCheck (v b K lo peak : ℚ) : Bool :=
  let N := ⌈8*K/b⌉₊
  if 1 < v ∧ 0 < b ∧ 0 < K ∧ 0 < lo then
    (candidates v b K N).all fun i => decide (gridTerm v b K lo i ≤ peak)
  else bandGridCheck v b K lo peak

theorem gridCheck_eq_fast (v b K lo peak : ℚ) :
    bandGridCheck v b K lo peak = fastGridCheck v b K lo peak := by
  unfold fastGridCheck
  dsimp only
  split
  next ok =>
    apply Bool.eq_iff_iff.mpr
    simp only [bandGridCheck, List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h i hi
      exact (div_le_iff₀ ok.2.2.2).mpr (h i (List.mem_range.mpr (valid_candidates hi)))
    · intro h i hi
      obtain ⟨j,hj,le⟩ := gridTerm_dominated ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 (List.mem_range.mp hi)
      exact (div_le_iff₀ ok.2.2.2).mp (le.trans (h j hj))
  next => rfl

end Erdos708W1.Replay
