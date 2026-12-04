import Erdos708W1.FiniteCells

namespace Erdos708W1.Replay
open FiniteGeometry FiniteBudget TailArithmetic

abbrev OrdinaryJob := Nat × Strip × Slice × OrdinaryRow
abbrev AnchorJob := AnchorRow × Nat × Box × Nat × Nat

def primes := (List.range 2048).filter Nat.Prime

def ordinaryJobs : List OrdinaryJob := ordinarySizes.flatMap fun h =>
  (ordinaryStrips h).flatMap fun s => s.slices.flatMap fun t => t.rows.map fun r => (h,s,t,r)

def anchorJobs : List AnchorJob :=
  ((anchor.zip bandMeshes).zip buckets.tail).flatMap fun ((s,ids),b) =>
    (ids.zip b.bands).zipIdx.flatMap fun ((id,band),j) =>
      ((meshes.get id).zip band.cells).map fun (box,p) => (s,j,box,b.races.length,p)

def ordinaryJobOK (a : OrdinaryJob) :=
  ordinaryBatchRow primes a.1 a.2.1 a.2.2.1 a.2.2.2

def anchorJobOK (a : AnchorJob) :=
  checkAnchorBox a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 (fun _ => .search)

theorem ordinaryRows_of_jobs (hp : primePrefixOK primes = true)
    (jobs : ordinaryJobs.all ordinaryJobOK = true) : ordinaryRowsCheck = true := by
  unfold ordinaryRowsCheck
  rw [Bool.and_eq_true]
  refine ⟨hp, ?_⟩
  simp only [List.all_eq_true]
  intro h hh s hs t ht r hr
  apply List.all_eq_true.mp jobs (h,s,t,r)
  exact List.mem_flatMap.mpr ⟨h, hh, List.mem_flatMap.mpr ⟨s, hs,
    List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨r,hr,rfl⟩⟩⟩⟩

theorem anchor_box_of_jobs (jobs : anchorJobs.all anchorJobOK = true)
    {s ids b} (hb : ((s,ids),b) ∈ (anchor.zip bandMeshes).zip buckets.tail)
    {id band j} (hj : ((id,band),j) ∈ (ids.zip b.bands).zipIdx)
    {box packed} (hc : (box,packed) ∈ (meshes.get id).zip band.cells) :
    checkAnchorBox s j box b.races.length packed (fun _ => .search) = true := by
  apply List.all_eq_true.mp jobs (s,j,box,b.races.length,packed)
  exact List.mem_flatMap.mpr ⟨_, hb, List.mem_flatMap.mpr ⟨_, hj,
    List.mem_map.mpr ⟨_,hc,rfl⟩⟩⟩

theorem all_of_split {α} {xs : List α} {p : α → Bool} (n : Nat)
    (head : (xs.take n).all p = true) (tail : (xs.drop n).all p = true) : xs.all p = true := by
  rw [← List.take_append_drop n xs, List.all_append, head, tail]
  rfl

end Erdos708W1.Replay
