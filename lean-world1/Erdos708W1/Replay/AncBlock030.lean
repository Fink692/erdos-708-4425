import Erdos708W1.Replay.AncBlock025

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt481 : window anchorJobs fastJobOK 481 8 := by
  unfold window
  decide +kernel

private theorem AncAt489 : window anchorJobs fastJobOK 489 8 := by
  unfold window
  decide +kernel

theorem AncSlice030 : window anchorJobs anchorJobOK 481 16 := by
  rw [anchorJob_eq]
  exact join AncAt481 AncAt489

end Erdos708W1.Replay
