import Erdos708W1.CellSelection

namespace Erdos708W1.FiniteGeometry
open FiniteBudget TailArithmetic LowMass

private theorem checked_zip {α β : Type*} {xs : List α} {ys : List β} {test : α × β → Bool}
    (all : (xs.zip ys).all test = true) {i : ℕ} (hx : i < xs.length) (hy : i < ys.length) :
    test (xs[i],ys[i]) = true := by
  have bound : i < (xs.zip ys).length := by simp [List.length_zip,hx,hy]
  simpa only [List.getElem_zip] using List.all_eq_true.mp all _ (List.getElem_mem bound)

/-- The bucket and mesh identifiers at an anchor index pass both checks
for that same anchor row. -/
theorem checked_anchor_bucket (cells : FiniteCellSoundness) (i : Fin anchor.length) :
    ∃ b ∈ buckets, buckets[i.val+1]? = some b ∧ ∃ ids : List (Fin 125), bandMeshes[i.val]? = some ids ∧
      compatibleBills (anchor.get i).lo (anchor.get i).hi b = true ∧
      anchorBucketCheck (anchor.get i) ids b = true := by
  change checkFiniteCells = true at cells
  unfold checkFiniteCells at cells
  split at cells
  · contradiction
  next first rest eqn =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at cells
    obtain ⟨⟨_,lengths⟩,all⟩ := cells
    have hm : i.val < bandMeshes.length := by rw [← lengths.1]; exact i.isLt
    have hb : i.val < rest.length := by rw [← lengths.2]; exact i.isLt
    have hx : i.val < (anchor.zip bandMeshes).length := by simp [List.length_zip,hm,i.isLt]
    have checked := checked_zip all hx hb
    simp only [List.getElem_zip,Bool.and_eq_true] at checked
    exact ⟨rest[i.val],eqn ▸ List.mem_cons_of_mem _ (List.getElem_mem hb),by rw [eqn]; exact List.getElem?_eq_getElem hb,bandMeshes[i.val],
      List.getElem?_eq_getElem hm,checked⟩

private theorem checked_band {s : AnchorRow} {ids : List (Fin 125)} {b : Bucket}
    (ok : anchorBucketCheck s ids b = true) (j : Fin ids.length) :
    ∃ band ∈ b.bands, b.bands[j.val]? = some band ∧ let boxes := meshes.get (ids.get j)
      let overflow := decide (j.val = 0 ∧ s.tau < s.hi)
      band.cells.length = boxes.length + (if overflow then 1 else 0) ∧
      (boxes.zip band.cells).all (fun (box,packed) =>
        checkAnchorBox s j box b.races.length packed (fun _ => .search)) = true ∧
      (overflow = true → checkAnchorOverflow s b.races.length (band.cells.getD boxes.length 0)
        (fun _ => .search) = true) := by
  simp only [anchorBucketCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨li,lb,_⟩,rows⟩ := ok
  have hb : j.val < b.bands.length := lb ▸ li ▸ j.isLt
  have hz : j.val < (ids.zip b.bands).length := by simp [List.length_zip,j.isLt,hb]
  have mem := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hz)
  have row := List.all_eq_true.mp rows _ mem
  simp only [List.getElem_zip,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
    Bool.not_eq_true'] at row
  refine ⟨b.bands[j.val],List.getElem_mem hb,List.getElem?_eq_getElem hb,by simpa only [decide_eq_true_eq] using row.1.1,row.1.2,?_⟩
  intro overflow
  exact row.2.resolve_left (by rw [overflow]; decide)

theorem checked_anchor_rectangle {s : AnchorRow} {ids : List (Fin 125)} {b : Bucket}
    (ok : anchorBucketCheck s ids b = true) (j : Fin ids.length) {box : Box}
    (mem : box ∈ meshes.get (ids.get j)) :
    ∃ band ∈ b.bands, b.bands[j.val]? = some band ∧ ∃ packed ∈ band.cells,
      checkAnchorBox s j box b.races.length packed (fun _ => .search) = true := by
  obtain ⟨band,hb,index,len,rows,_⟩ := checked_band ok j
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  have hi : i.val < band.cells.length := by rw [len]; exact i.isLt.trans_le (Nat.le_add_right ..)
  exact ⟨band,hb,index,band.cells[i.val],List.getElem_mem hi,checked_zip rows i.isLt hi⟩

theorem checked_anchor_overflow {s : AnchorRow} {ids : List (Fin 125)} {b : Bucket}
    (ok : anchorBucketCheck s ids b = true) (first : 0 < ids.length) (overflow : s.tau < s.hi) :
    ∃ band ∈ b.bands, b.bands[0]? = some band ∧ ∃ packed ∈ band.cells,
      checkAnchorOverflow s b.races.length packed (fun _ => .search) = true := by
  let j : Fin ids.length := ⟨0,first⟩
  obtain ⟨band,hb,index,len,_,check⟩ := checked_band ok j
  have flag : decide (j.val = 0 ∧ s.tau < s.hi) = true := decide_eq_true ⟨rfl,overflow⟩
  have bound : (meshes.get (ids.get j)).length < band.cells.length := by simp [len,flag]
  refine ⟨band,hb,index,_,?_,check flag⟩
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound]
  exact List.getElem_mem bound

end Erdos708W1.FiniteGeometry