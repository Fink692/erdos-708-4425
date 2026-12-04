import Erdos708W1.Replay.Cells

namespace Erdos708W1.Replay
open FiniteGeometry FiniteBudget TailArithmetic

def bandExtras (s : AnchorRow) (races : Nat) (id : Fin 125) (band : Band) (j : Nat) : Bool :=
  let boxes := meshes.get id
  let overflow := decide (j = 0 ∧ s.tau < s.hi)
  decide (band.cells.length = boxes.length + (if overflow then 1 else 0)) &&
    (!overflow || checkAnchorOverflow s races (band.cells.getD boxes.length 0) (fun _ => .search))

def bucketExtras (s : AnchorRow) (ids : List (Fin 125)) (b : Bucket) : Bool :=
  decide (ids.length = s.bands ∧ b.bands.length = s.bands ∧ s.bill ≤ b.anchorTail) &&
    (ids.zip b.bands).zipIdx.all (fun ((id,band),j) => bandExtras s b.races.length id band j)

theorem anchor_of_jobs (jobs : anchorJobs.all anchorJobOK = true)
    {s ids b} (hb : ((s,ids),b) ∈ (anchor.zip bandMeshes).zip buckets.tail)
    (extra : bucketExtras s ids b = true) : anchorBucketCheck s ids b = true := by
  simp only [bucketExtras, Bool.and_eq_true, List.all_eq_true] at extra
  unfold anchorBucketCheck
  rw [Bool.and_eq_true]
  refine ⟨extra.1, List.all_eq_true.mpr ?_⟩
  rintro ⟨⟨id,band⟩,j⟩ hj
  have he := extra.2 _ hj
  simp only [bandExtras, Bool.and_eq_true] at he
  simp only [Bool.and_eq_true]
  refine ⟨⟨he.1, List.all_eq_true.mpr ?_⟩, he.2⟩
  rintro ⟨box,packed⟩ hc
  exact anchor_box_of_jobs jobs hb hj hc

theorem sound_of_jobs
    (ord : ordinaryRowsCheck = true)
    (anc : anchorJobs.all anchorJobOK = true)
    (first : (buckets.head?.map (compatibleBills 0 (6/25))) = some true)
    (sizes : anchor.length = bandMeshes.length ∧ anchor.length = buckets.tail.length)
    (extras : ((anchor.zip bandMeshes).zip buckets.tail).all (fun ((s,ids),b) =>
      compatibleBills s.lo s.hi b && bucketExtras s ids b) = true) : FiniteCellSoundness := by
  change checkFiniteCells = true
  unfold checkFiniteCells
  split
  next h => simp [h] at first
  next b bs h =>
    obtain ⟨hlen, hrest⟩ := sizes
    rw [h] at first hrest
    change some (compatibleBills 0 (6/25) b) = some true at first
    have firstOK := Option.some.inj first
    simp only [List.tail_cons] at hrest
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨ord,firstOK⟩,hlen,hrest⟩, List.all_eq_true.mpr ?_⟩
    rintro ⟨⟨s,ids⟩,bucket⟩ hb
    have hm : ((s,ids),bucket) ∈ (anchor.zip bandMeshes).zip buckets.tail := by
      simpa only [h, List.tail_cons] using hb
    have he := List.all_eq_true.mp extras _ hm
    rw [Bool.and_eq_true] at he ⊢
    exact ⟨he.1, anchor_of_jobs anc hm he.2⟩

end Erdos708W1.Replay
