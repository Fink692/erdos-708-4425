import Erdos708W1.Replay.AncBlock271

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4481 : window anchorJobs fastJobOK 4481 8 := by
  unfold window
  decide +kernel

private theorem AncAt4489 : window anchorJobs fastJobOK 4489 8 := by
  unfold window
  decide +kernel

theorem AncSlice280 : window anchorJobs anchorJobOK 4481 16 := by
  rw [anchorJob_eq]
  exact join AncAt4481 AncAt4489

end Erdos708W1.Replay
