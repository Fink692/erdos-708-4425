import Erdos708W1.Replay.AncBlock192

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3217 : window anchorJobs fastJobOK 3217 8 := by
  unfold window
  decide +kernel

private theorem AncAt3225 : window anchorJobs fastJobOK 3225 8 := by
  unfold window
  decide +kernel

theorem AncSlice201 : window anchorJobs anchorJobOK 3217 16 := by
  rw [anchorJob_eq]
  exact join AncAt3217 AncAt3225

end Erdos708W1.Replay
