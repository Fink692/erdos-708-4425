import Erdos708W1.Replay.AncBlock234

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3889 : window anchorJobs fastJobOK 3889 8 := by
  unfold window
  decide +kernel

private theorem AncAt3897 : window anchorJobs fastJobOK 3897 8 := by
  unfold window
  decide +kernel

theorem AncSlice243 : window anchorJobs anchorJobOK 3889 16 := by
  rw [anchorJob_eq]
  exact join AncAt3889 AncAt3897

end Erdos708W1.Replay
