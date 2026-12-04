import Erdos708W1.Replay.AncBlock088

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1553 : window anchorJobs fastJobOK 1553 8 := by
  unfold window
  decide +kernel

private theorem AncAt1561 : window anchorJobs fastJobOK 1561 8 := by
  unfold window
  decide +kernel

theorem AncSlice097 : window anchorJobs anchorJobOK 1553 16 := by
  rw [anchorJob_eq]
  exact join AncAt1553 AncAt1561

end Erdos708W1.Replay
