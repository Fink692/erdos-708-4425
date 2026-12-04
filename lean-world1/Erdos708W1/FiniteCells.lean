import Erdos708W1.OrdinaryCert
import Erdos708W1.AnchorCert
import Erdos708W1.BucketAssembly

namespace Erdos708W1.FiniteGeometry
open LowMass FiniteBudget TailArithmetic

theorem packed_limb_le {caps : List ℕ} {packed : ℕ} (ok : within caps packed = true)
    (i : Fin caps.length) : packed / 4294967296^i.val % 4294967296 ≤ caps.get i := by
  induction caps generalizing packed with
  | nil => exact Fin.elim0 i
  | cons c cs ih =>
    simp only [within,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases i with ⟨i,hi⟩
    cases i with
    | zero => simpa using ok.1
    | succ j =>
      have h := ih ok.2 ⟨j,by simpa using hi⟩
      simpa only [List.get_cons_succ, Nat.div_div_eq_div_mul, pow_succ', Fin.val_mk] using h

theorem anchorLimb_le_budget {b : Bucket} (hb : b ∈ buckets) {band : Band}
    (bandMem : band ∈ b.bands) {packed : ℕ} (cellMem : packed ∈ band.cells)
    (i : Fin (band.cap :: b.races).length) :
    anchorLimb packed i ≤ (((band.cap :: b.races).get i:ℕ):ℚ)/1000000000 := by
  have ok := List.all_eq_true.mp budgets_checked b hb
  simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
  have est := packed_limb_le (ok.1 band bandMem packed cellMem) i
  exact div_le_div_of_nonneg_right (by exact_mod_cast est) (by norm_num)

def ordinarySizes := (List.range 66).map (·+2)

def ordinaryBatchRow (primes : List ℕ) (h : ℕ) (s : Strip) (t : Slice) (r : OrdinaryRow) : Bool :=
  let widths := if r.code < 0 then List.range (h+1) else [0,h]
  widths.any fun sift => Id.run do
    let a := ordinaryArithmetic primes h s t r sift
    let g := sliceTotal h s t.lo - 1
    let pay := s.hi*a.moment/(((r.bill:ℚ)/100000000)*a.countFactor)
    let ok := checkOrdinaryPayment h s t r a.mean a.moment a.countFactor pay
    let X := fun i : Fin 4 => (2:ℚ)^(i.val+1)*a.mean
    let height := fun i => min g (s.lo*rationalRace (h-1) s.lo (X i))
    let step := fun i : Fin 4 => height i -
      (if hi : i.val+1 < 4 then height ⟨i.val+1,hi⟩ else 0)
    return a.valid && (ok .mean || ok (.staircase X step) ||
      ([1,3/2,2,3,4,6,8] : List ℚ).any (fun m => ok (.affine (m*a.mean))))

theorem ordinaryBatchRow_witness {primes : List ℕ} {h : ℕ} {s : Strip} {t : Slice} {r : OrdinaryRow}
    (prefixOk : primePrefixOK primes = true) (batch : ordinaryBatchRow primes h s t r = true) :
    ∃ sift pay w, checkOrdinaryRow primes h s t r sift pay w = true := by
  obtain ⟨sift,_,chosen⟩ := List.any_eq_true.mp batch
  simp only [Id.run, pure, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at chosen
  obtain ⟨valid,witness⟩ := chosen
  rcases witness with (mean | step) | ⟨mult,_,affine⟩
  · exact ⟨sift,_,.mean,by simpa only [checkOrdinaryRow,prefixOk,valid,Bool.true_and] using mean⟩
  · exact ⟨sift,_,_,by simpa only [checkOrdinaryRow,prefixOk,valid,Bool.true_and] using step⟩
  · exact ⟨sift,_,.affine _,by simpa only [checkOrdinaryRow,prefixOk,valid,Bool.true_and] using affine⟩

def ordinaryRowsCheck : Bool :=
  let primes := (List.range 2048).filter Nat.Prime
  primePrefixOK primes && ordinarySizes.all (fun h => (ordinaryStrips h).all fun s =>
    s.slices.all fun t => t.rows.all (ordinaryBatchRow primes h s t))

/-- The pivot must exceed the strip lower endpoint and cannot exceed the
slice total less the other h-1 weights. Compare all compatible rows. -/
def compatibleBills (lo hi : ℚ) (b : Bucket) : Bool :=
  let cap := b.ordinary.foldl max 0
  ordinarySizes.all (fun h => (ordinaryStrips h).all fun s => s.slices.all fun t =>
    let pivot := min 1 (sliceTotal h s t.hi-((h:ℚ)-1)*s.lo)
    decide ((s.lo < hi ∧ lo < pivot) → t.rows.all (fun r => decide (r.bill ≤ cap)) = true)) &&
  ordinary.all (fun s => decide (lo < s.right → s.bill ≤ b.tail.foldl max 0))

theorem compatibleBills_ordinary {lo hi : ℚ} {b : Bucket} (ok : compatibleBills lo hi b = true)
    {h : ℕ} (hh : h ∈ ordinarySizes) {s : Strip} (hs : s ∈ ordinaryStrips h)
    {t : Slice} (ht : t ∈ s.slices) {r : OrdinaryRow} (hr : r ∈ t.rows)
    (lower : s.lo < hi) (upper : lo < min 1 (sliceTotal h s t.hi-((h:ℚ)-1)*s.lo)) :
    r.bill ≤ b.ordinary.foldl max 0 := by
  simp only [compatibleBills, Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  exact ok.1 h hh s hs t ht ⟨lower,upper⟩ r hr

theorem compatibleBills_tail {lo hi : ℚ} {b : Bucket} (ok : compatibleBills lo hi b = true)
    {s : Slab} (hs : s ∈ ordinary) (right : lo < s.right) : s.bill ≤ b.tail.foldl max 0 := by
  simp only [compatibleBills, Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  exact ok.2 s hs right

theorem ordinary_payer_slice_bounds (P : Profile) {M k : ℕ} {ps : List ℕ} {A : CarrierLabel}
    (src : k ∈ assignedSources P M (.ordinary ps) A) (s : Strip) (t : Slice)
    (lower : (s.lo:ℝ) < Carrier.sourceWeight P k (ps.getLastD 0))
    (upper : (ps.map (Carrier.sourceWeight P k)).sum ≤ (sliceTotal ps.length s t.hi:ℝ)) :
    (s.lo:ℝ) < Carrier.sourceWeight P k A.terminal ∧ Carrier.sourceWeight P k A.terminal ≤
      (min 1 (sliceTotal ps.length s t.hi-((ps.length:ℚ)-1)*s.lo):ℚ) := by
  classical
  let w := Carrier.sourceWeight P k
  obtain ⟨nd,_,all⟩ := ordinary_selected_weights P src
  have mem := ordinary_payer_mem P src
  refine ⟨lower.trans_le (all _ (List.mem_toFinset.mp mem)).2,?_⟩
  push_cast
  apply le_min (Carrier.sourceWeight_bounds ..).2
  let rest := ps.toFinset.erase A.terminal
  have sum := Finset.sum_erase_add ps.toFinset w mem
  have card : (rest.card:ℝ) = ps.length-1 := by
    have pos : 0 < ps.length := List.length_pos_iff.mpr (ordinary_selected_weights P src).2.1
    dsimp [rest]
    rw [Finset.card_erase_of_mem mem,List.toFinset_card_of_nodup nd,Nat.cast_sub (by omega)]
    simp
  have other : (rest.card:ℝ)*s.lo ≤ ∑ p ∈ rest, w p := by
    simpa using Finset.sum_le_sum (s := rest) (f := fun _ => (s.lo:ℝ)) (g := w)
      (fun p hp => lower.le.trans (all p (List.mem_toFinset.mp (Finset.mem_erase.mp hp).2)).2)
  rw [card] at other
  rw [List.sum_toFinset _ nd] at sum
  change (∑ p ∈ rest, w p) + w A.terminal = (ps.map w).sum at sum
  change w A.terminal ≤ _
  change (ps.map w).sum ≤ _ at upper
  linarith

def anchorBucketCheck (s : AnchorRow) (ids : List (Fin 125)) (b : Bucket) : Bool :=
  decide (ids.length = s.bands ∧ b.bands.length = s.bands ∧ s.bill ≤ b.anchorTail) &&
  ((ids.zip b.bands).zipIdx.all fun ((id,band),j) =>
    let boxes := meshes.get id
    let overflow := decide (j = 0 ∧ s.tau < s.hi)
    decide (band.cells.length = boxes.length + (if overflow then 1 else 0)) &&
      (boxes.zip band.cells).all (fun (box,packed) =>
        checkAnchorBox s j box b.races.length packed (fun _ => .search)) &&
      (!overflow || checkAnchorOverflow s b.races.length (band.cells.getD boxes.length 0) (fun _ => .search)))

def checkFiniteCells : Bool :=
  match buckets with
  | [] => false
  | first :: rest =>
    ordinaryRowsCheck && compatibleBills 0 (6/25) first &&
    decide (anchor.length = bandMeshes.length ∧ anchor.length = rest.length) &&
    ((anchor.zip bandMeshes).zip rest).all (fun ((s,ids),b) =>
      compatibleBills s.lo s.hi b && anchorBucketCheck s ids b)


set_option maxRecDepth 10000 in
theorem stored_cell_counts :
    (ordinarySizes.map fun h => ((ordinaryStrips h).map fun s =>
      (s.slices.map fun t => t.rows.length).sum).sum).sum = 1663 ∧
    (bandMeshes.map fun ids => (ids.map fun id => (meshes.get id).length).sum).sum = 6179 ∧
    (anchor.filter (fun s => decide (s.tau < s.hi))).length = 32 := by decide +kernel

/-- Kernel replay of three stored label types. The small prefix suffices
for these particular strips. -/
private def samplePrimes := (List.range 150).filter Nat.Prime

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem sampleOrdinaryTypes :
    let maskStrip := (strips2.get ⟨3,by decide⟩)
    let maskSlice := maskStrip.slices.get ⟨0,by decide⟩
    let plainStrip := (strips2.get ⟨2,by decide⟩)
    let plainSlice := plainStrip.slices.get ⟨0,by decide⟩
    ordinaryBatchRow samplePrimes 2 maskStrip maskSlice (maskSlice.rows.get ⟨0,by decide⟩) = true ∧
    ordinaryBatchRow samplePrimes 2 maskStrip maskSlice (maskSlice.rows.get ⟨10,by decide⟩) = true ∧
    ordinaryBatchRow samplePrimes 2 plainStrip plainSlice (plainSlice.rows.get ⟨9,by decide⟩) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem sampleAnchorCells :
    let s := anchor.get ⟨0,by decide⟩
    let b := FiniteBudget.bucket01
    let band := b.bands.get ⟨0,by decide⟩
    let boxes := meshes.get ⟨0,by decide⟩
    checkAnchorBox s 0 (boxes.get ⟨0,by decide⟩) b.races.length (band.cells.getD 0 0) (fun _ => .search) = true ∧
    checkAnchorOverflow s b.races.length (band.cells.getD boxes.length 0) (fun _ => .search) = true := by
  decide +kernel

end Erdos708W1.FiniteGeometry

namespace Erdos708W1

def FiniteCellSoundness : Prop := FiniteGeometry.checkFiniteCells = true

instance : Decidable FiniteCellSoundness := inferInstanceAs (Decidable (FiniteGeometry.checkFiniteCells = true))

end Erdos708W1
