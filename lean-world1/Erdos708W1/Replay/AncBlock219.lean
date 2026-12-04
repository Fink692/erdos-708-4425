import Erdos708W1.Replay.AncBlock210

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3505 : window anchorJobs fastJobOK 3505 8 := by
  unfold window
  decide +kernel

private theorem AncAt3513 : window anchorJobs fastJobOK 3513 8 := by
  unfold window
  decide +kernel

theorem AncSlice219 : window anchorJobs anchorJobOK 3505 16 := by
  rw [anchorJob_eq]
  exact join AncAt3505 AncAt3513

end Erdos708W1.Replay
