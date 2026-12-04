import Erdos708W1.Replay.AncBlock140

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2385 : window anchorJobs fastJobOK 2385 8 := by
  unfold window
  decide +kernel

private theorem AncAt2393 : window anchorJobs fastJobOK 2393 8 := by
  unfold window
  decide +kernel

theorem AncSlice149 : window anchorJobs anchorJobOK 2385 16 := by
  rw [anchorJob_eq]
  exact join AncAt2385 AncAt2393

end Erdos708W1.Replay
