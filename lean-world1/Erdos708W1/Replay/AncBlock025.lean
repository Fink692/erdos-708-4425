import Erdos708W1.Replay.AncBlock020

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt401 : window anchorJobs fastJobOK 401 8 := by
  unfold window
  decide +kernel

private theorem AncAt409 : window anchorJobs fastJobOK 409 8 := by
  unfold window
  decide +kernel

theorem AncSlice025 : window anchorJobs anchorJobOK 401 16 := by
  rw [anchorJob_eq]
  exact join AncAt401 AncAt409

end Erdos708W1.Replay
