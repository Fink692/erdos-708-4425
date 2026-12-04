import Erdos708W1.Replay.AncBlock016

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt337 : window anchorJobs fastJobOK 337 8 := by
  unfold window
  decide +kernel

private theorem AncAt345 : window anchorJobs fastJobOK 345 8 := by
  unfold window
  decide +kernel

theorem AncSlice021 : window anchorJobs anchorJobOK 337 16 := by
  rw [anchorJob_eq]
  exact join AncAt337 AncAt345

end Erdos708W1.Replay
