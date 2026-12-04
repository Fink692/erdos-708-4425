import Erdos708W1.Replay.AncBlock084

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1489 : window anchorJobs fastJobOK 1489 8 := by
  unfold window
  decide +kernel

private theorem AncAt1497 : window anchorJobs fastJobOK 1497 8 := by
  unfold window
  decide +kernel

theorem AncSlice093 : window anchorJobs anchorJobOK 1489 16 := by
  rw [anchorJob_eq]
  exact join AncAt1489 AncAt1497

end Erdos708W1.Replay
