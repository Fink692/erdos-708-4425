import Erdos708W1.Replay.AncBlock071

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1281 : window anchorJobs fastJobOK 1281 8 := by
  unfold window
  decide +kernel

private theorem AncAt1289 : window anchorJobs fastJobOK 1289 8 := by
  unfold window
  decide +kernel

theorem AncSlice080 : window anchorJobs anchorJobOK 1281 16 := by
  rw [anchorJob_eq]
  exact join AncAt1281 AncAt1289

end Erdos708W1.Replay
