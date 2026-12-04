import Erdos708W1.Replay.AncBlock064

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1105 : window anchorJobs fastJobOK 1105 8 := by
  unfold window
  decide +kernel

private theorem AncAt1113 : window anchorJobs fastJobOK 1113 8 := by
  unfold window
  decide +kernel

theorem AncSlice069 : window anchorJobs anchorJobOK 1105 16 := by
  rw [anchorJob_eq]
  exact join AncAt1105 AncAt1113

end Erdos708W1.Replay
