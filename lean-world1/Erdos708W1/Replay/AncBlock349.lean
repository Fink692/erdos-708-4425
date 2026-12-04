import Erdos708W1.Replay.AncBlock340

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5585 : window anchorJobs fastJobOK 5585 8 := by
  unfold window
  decide +kernel

private theorem AncAt5593 : window anchorJobs fastJobOK 5593 8 := by
  unfold window
  decide +kernel

theorem AncSlice349 : window anchorJobs anchorJobOK 5585 16 := by
  rw [anchorJob_eq]
  exact join AncAt5585 AncAt5593

end Erdos708W1.Replay
