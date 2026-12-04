import Erdos708W1.Replay.AncBlock342

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5617 : window anchorJobs fastJobOK 5617 8 := by
  unfold window
  decide +kernel

private theorem AncAt5625 : window anchorJobs fastJobOK 5625 8 := by
  unfold window
  decide +kernel

theorem AncSlice351 : window anchorJobs anchorJobOK 5617 16 := by
  rw [anchorJob_eq]
  exact join AncAt5617 AncAt5625

end Erdos708W1.Replay
