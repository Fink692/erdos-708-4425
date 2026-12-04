import Erdos708W1.Replay.AncBlock143

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2433 : window anchorJobs fastJobOK 2433 8 := by
  unfold window
  decide +kernel

private theorem AncAt2441 : window anchorJobs fastJobOK 2441 8 := by
  unfold window
  decide +kernel

theorem AncSlice152 : window anchorJobs anchorJobOK 2433 16 := by
  rw [anchorJob_eq]
  exact join AncAt2433 AncAt2441

end Erdos708W1.Replay
