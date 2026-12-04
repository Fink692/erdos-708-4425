import Erdos708W1.Replay.AncBlock311

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5121 : window anchorJobs fastJobOK 5121 8 := by
  unfold window
  decide +kernel

private theorem AncAt5129 : window anchorJobs fastJobOK 5129 8 := by
  unfold window
  decide +kernel

theorem AncSlice320 : window anchorJobs anchorJobOK 5121 16 := by
  rw [anchorJob_eq]
  exact join AncAt5121 AncAt5129

end Erdos708W1.Replay
