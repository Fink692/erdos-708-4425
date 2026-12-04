import Erdos708W1.Replay.AncBlock212

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3537 : window anchorJobs fastJobOK 3537 8 := by
  unfold window
  decide +kernel

private theorem AncAt3545 : window anchorJobs fastJobOK 3545 8 := by
  unfold window
  decide +kernel

theorem AncSlice221 : window anchorJobs anchorJobOK 3537 16 := by
  rw [anchorJob_eq]
  exact join AncAt3537 AncAt3545

end Erdos708W1.Replay
