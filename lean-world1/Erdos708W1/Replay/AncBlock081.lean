import Erdos708W1.Replay.AncBlock072

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1297 : window anchorJobs fastJobOK 1297 8 := by
  unfold window
  decide +kernel

private theorem AncAt1305 : window anchorJobs fastJobOK 1305 8 := by
  unfold window
  decide +kernel

theorem AncSlice081 : window anchorJobs anchorJobOK 1297 16 := by
  rw [anchorJob_eq]
  exact join AncAt1297 AncAt1305

end Erdos708W1.Replay
