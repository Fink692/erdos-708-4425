import Erdos708W1.Replay.AncBlock208

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3473 : window anchorJobs fastJobOK 3473 8 := by
  unfold window
  decide +kernel

private theorem AncAt3481 : window anchorJobs fastJobOK 3481 8 := by
  unfold window
  decide +kernel

theorem AncSlice217 : window anchorJobs anchorJobOK 3473 16 := by
  rw [anchorJob_eq]
  exact join AncAt3473 AncAt3481

end Erdos708W1.Replay
