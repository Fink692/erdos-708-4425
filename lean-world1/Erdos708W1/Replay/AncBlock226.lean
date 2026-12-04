import Erdos708W1.Replay.AncBlock217

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3617 : window anchorJobs fastJobOK 3617 8 := by
  unfold window
  decide +kernel

private theorem AncAt3625 : window anchorJobs fastJobOK 3625 8 := by
  unfold window
  decide +kernel

theorem AncSlice226 : window anchorJobs anchorJobOK 3617 16 := by
  rw [anchorJob_eq]
  exact join AncAt3617 AncAt3625

end Erdos708W1.Replay
