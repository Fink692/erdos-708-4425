import Erdos708W1.Replay.AncBlock328

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5393 : window anchorJobs fastJobOK 5393 8 := by
  unfold window
  decide +kernel

private theorem AncAt5401 : window anchorJobs fastJobOK 5401 8 := by
  unfold window
  decide +kernel

theorem AncSlice337 : window anchorJobs anchorJobOK 5393 16 := by
  rw [anchorJob_eq]
  exact join AncAt5393 AncAt5401

end Erdos708W1.Replay
