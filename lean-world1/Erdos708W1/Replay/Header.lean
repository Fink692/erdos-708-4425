import Erdos708W1.Replay.Ranges

namespace Erdos708W1.Replay
open FiniteGeometry FiniteBudget TailArithmetic

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem first_checked : buckets.head?.map (compatibleBills 0 (6/25)) = some true := by decide +kernel

theorem lengths_checked : anchor.length = bandMeshes.length ∧ anchor.length = buckets.tail.length := by
  decide +kernel

theorem of_replays (ord : ordinaryJobs.all tableJobOK = true)
    (anc : anchorJobs.all anchorJobOK = true) (aux : extraJobs.all extraJobOK = true) :
    FiniteCellSoundness := by
  apply sound_of_jobs _ anc first_checked lengths_checked
  · apply List.all_eq_true.mpr
    rintro ⟨⟨s,ids⟩,b⟩ hb
    exact List.all_eq_true.mp aux ((s,ids),b) hb
  · exact ordinaryRows_of_jobs prefix_checked (by rwa [ordinaryJob_eq])

end Erdos708W1.Replay
