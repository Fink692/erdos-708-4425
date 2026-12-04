import Erdos708W1.Replay.AncBlock146

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2481 : window anchorJobs fastJobOK 2481 8 := by
  unfold window
  decide +kernel

private theorem AncAt2489 : window anchorJobs fastJobOK 2489 8 := by
  unfold window
  decide +kernel

theorem AncSlice155 : window anchorJobs anchorJobOK 2481 16 := by
  rw [anchorJob_eq]
  exact join AncAt2481 AncAt2489

end Erdos708W1.Replay
