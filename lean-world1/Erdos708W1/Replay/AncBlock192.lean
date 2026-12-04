import Erdos708W1.Replay.AncBlock183

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3073 : window anchorJobs fastJobOK 3073 8 := by
  unfold window
  decide +kernel

private theorem AncAt3081 : window anchorJobs fastJobOK 3081 8 := by
  unfold window
  decide +kernel

theorem AncSlice192 : window anchorJobs anchorJobOK 3073 16 := by
  rw [anchorJob_eq]
  exact join AncAt3073 AncAt3081

end Erdos708W1.Replay
