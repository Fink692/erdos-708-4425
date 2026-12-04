import Erdos708W1.Replay.AncBlock141

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2401 : window anchorJobs fastJobOK 2401 8 := by
  unfold window
  decide +kernel

private theorem AncAt2409 : window anchorJobs fastJobOK 2409 8 := by
  unfold window
  decide +kernel

theorem AncSlice150 : window anchorJobs anchorJobOK 2401 16 := by
  rw [anchorJob_eq]
  exact join AncAt2401 AncAt2409

end Erdos708W1.Replay
