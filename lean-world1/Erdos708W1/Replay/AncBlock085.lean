import Erdos708W1.Replay.AncBlock076

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1361 : window anchorJobs fastJobOK 1361 8 := by
  unfold window
  decide +kernel

private theorem AncAt1369 : window anchorJobs fastJobOK 1369 8 := by
  unfold window
  decide +kernel

theorem AncSlice085 : window anchorJobs anchorJobOK 1361 16 := by
  rw [anchorJob_eq]
  exact join AncAt1361 AncAt1369

end Erdos708W1.Replay
