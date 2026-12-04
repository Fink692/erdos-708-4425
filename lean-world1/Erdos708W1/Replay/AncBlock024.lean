import Erdos708W1.Replay.AncBlock019

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt385 : window anchorJobs fastJobOK 385 8 := by
  unfold window
  decide +kernel

private theorem AncAt393 : window anchorJobs fastJobOK 393 8 := by
  unfold window
  decide +kernel

theorem AncSlice024 : window anchorJobs anchorJobOK 385 16 := by
  rw [anchorJob_eq]
  exact join AncAt385 AncAt393

end Erdos708W1.Replay
