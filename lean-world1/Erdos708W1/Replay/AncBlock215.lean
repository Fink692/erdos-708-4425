import Erdos708W1.Replay.AncBlock206

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3441 : window anchorJobs fastJobOK 3441 8 := by
  unfold window
  decide +kernel

private theorem AncAt3449 : window anchorJobs fastJobOK 3449 8 := by
  unfold window
  decide +kernel

theorem AncSlice215 : window anchorJobs anchorJobOK 3441 16 := by
  rw [anchorJob_eq]
  exact join AncAt3441 AncAt3449

end Erdos708W1.Replay
