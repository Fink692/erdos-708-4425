import Erdos708W1.Replay.AncBlock083

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1473 : window anchorJobs fastJobOK 1473 8 := by
  unfold window
  decide +kernel

private theorem AncAt1481 : window anchorJobs fastJobOK 1481 8 := by
  unfold window
  decide +kernel

theorem AncSlice092 : window anchorJobs anchorJobOK 1473 16 := by
  rw [anchorJob_eq]
  exact join AncAt1473 AncAt1481

end Erdos708W1.Replay
