import Erdos708W1.Replay.AncBlock026

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt497 : window anchorJobs fastJobOK 497 8 := by
  unfold window
  decide +kernel

private theorem AncAt505 : window anchorJobs fastJobOK 505 8 := by
  unfold window
  decide +kernel

theorem AncSlice031 : window anchorJobs anchorJobOK 497 16 := by
  rw [anchorJob_eq]
  exact join AncAt497 AncAt505

end Erdos708W1.Replay
