import Erdos708W1.Replay.AncBlock213

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3553 : window anchorJobs fastJobOK 3553 8 := by
  unfold window
  decide +kernel

private theorem AncAt3561 : window anchorJobs fastJobOK 3561 8 := by
  unfold window
  decide +kernel

theorem AncSlice222 : window anchorJobs anchorJobOK 3553 16 := by
  rw [anchorJob_eq]
  exact join AncAt3553 AncAt3561

end Erdos708W1.Replay
