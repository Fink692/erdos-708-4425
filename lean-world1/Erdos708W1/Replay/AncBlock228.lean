import Erdos708W1.Replay.AncBlock219

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3649 : window anchorJobs fastJobOK 3649 8 := by
  unfold window
  decide +kernel

private theorem AncAt3657 : window anchorJobs fastJobOK 3657 8 := by
  unfold window
  decide +kernel

theorem AncSlice228 : window anchorJobs anchorJobOK 3649 16 := by
  rw [anchorJob_eq]
  exact join AncAt3649 AncAt3657

end Erdos708W1.Replay
