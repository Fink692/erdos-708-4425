import Erdos708W1.Replay.AncBlock066

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1217 : window anchorJobs fastJobOK 1217 8 := by
  unfold window
  decide +kernel

private theorem AncAt1225 : window anchorJobs fastJobOK 1225 8 := by
  unfold window
  decide +kernel

theorem AncSlice076 : window anchorJobs anchorJobOK 1217 16 := by
  rw [anchorJob_eq]
  exact join AncAt1217 AncAt1225

end Erdos708W1.Replay
