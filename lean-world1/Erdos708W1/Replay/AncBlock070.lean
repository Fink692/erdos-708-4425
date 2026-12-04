import Erdos708W1.Replay.AncBlock065

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1121 : window anchorJobs fastJobOK 1121 8 := by
  unfold window
  decide +kernel

private theorem AncAt1129 : window anchorJobs fastJobOK 1129 8 := by
  unfold window
  decide +kernel

theorem AncSlice070 : window anchorJobs anchorJobOK 1121 16 := by
  rw [anchorJob_eq]
  exact join AncAt1121 AncAt1129

end Erdos708W1.Replay
