import Erdos708W1.Replay.AncBlock062

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1073 : window anchorJobs fastJobOK 1073 8 := by
  unfold window
  decide +kernel

private theorem AncAt1081 : window anchorJobs fastJobOK 1081 8 := by
  unfold window
  decide +kernel

theorem AncSlice067 : window anchorJobs anchorJobOK 1073 16 := by
  rw [anchorJob_eq]
  exact join AncAt1073 AncAt1081

end Erdos708W1.Replay
