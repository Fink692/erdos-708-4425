import Erdos708W1.Replay.AncBlock081

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1441 : window anchorJobs fastJobOK 1441 8 := by
  unfold window
  decide +kernel

private theorem AncAt1449 : window anchorJobs fastJobOK 1449 8 := by
  unfold window
  decide +kernel

theorem AncSlice090 : window anchorJobs anchorJobOK 1441 16 := by
  rw [anchorJob_eq]
  exact join AncAt1441 AncAt1449

end Erdos708W1.Replay
