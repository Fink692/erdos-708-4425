import Erdos708W1.Replay.AncBlock337

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5537 : window anchorJobs fastJobOK 5537 8 := by
  unfold window
  decide +kernel

private theorem AncAt5545 : window anchorJobs fastJobOK 5545 8 := by
  unfold window
  decide +kernel

theorem AncSlice346 : window anchorJobs anchorJobOK 5537 16 := by
  rw [anchorJob_eq]
  exact join AncAt5537 AncAt5545

end Erdos708W1.Replay
