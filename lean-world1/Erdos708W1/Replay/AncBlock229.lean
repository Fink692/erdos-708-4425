import Erdos708W1.Replay.AncBlock220

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3665 : window anchorJobs fastJobOK 3665 8 := by
  unfold window
  decide +kernel

private theorem AncAt3673 : window anchorJobs fastJobOK 3673 8 := by
  unfold window
  decide +kernel

theorem AncSlice229 : window anchorJobs anchorJobOK 3665 16 := by
  rw [anchorJob_eq]
  exact join AncAt3665 AncAt3673

end Erdos708W1.Replay
