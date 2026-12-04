import Erdos708W1.Replay.AncBlock344

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5649 : window anchorJobs fastJobOK 5649 8 := by
  unfold window
  decide +kernel

private theorem AncAt5657 : window anchorJobs fastJobOK 5657 8 := by
  unfold window
  decide +kernel

theorem AncSlice353 : window anchorJobs anchorJobOK 5649 16 := by
  rw [anchorJob_eq]
  exact join AncAt5649 AncAt5657

end Erdos708W1.Replay
