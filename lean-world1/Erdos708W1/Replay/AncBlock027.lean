import Erdos708W1.Replay.AncBlock022

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt433 : window anchorJobs fastJobOK 433 8 := by
  unfold window
  decide +kernel

private theorem AncAt441 : window anchorJobs fastJobOK 441 8 := by
  unfold window
  decide +kernel

theorem AncSlice027 : window anchorJobs anchorJobOK 433 16 := by
  rw [anchorJob_eq]
  exact join AncAt433 AncAt441

end Erdos708W1.Replay
