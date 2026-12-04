import Erdos708W1.Replay.AncBlock209

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3489 : window anchorJobs fastJobOK 3489 8 := by
  unfold window
  decide +kernel

private theorem AncAt3497 : window anchorJobs fastJobOK 3497 8 := by
  unfold window
  decide +kernel

theorem AncSlice218 : window anchorJobs anchorJobOK 3489 16 := by
  rw [anchorJob_eq]
  exact join AncAt3489 AncAt3497

end Erdos708W1.Replay
