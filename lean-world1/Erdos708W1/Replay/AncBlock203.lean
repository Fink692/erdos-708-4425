import Erdos708W1.Replay.AncBlock194

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3249 : window anchorJobs fastJobOK 3249 8 := by
  unfold window
  decide +kernel

private theorem AncAt3257 : window anchorJobs fastJobOK 3257 8 := by
  unfold window
  decide +kernel

theorem AncSlice203 : window anchorJobs anchorJobOK 3249 16 := by
  rw [anchorJob_eq]
  exact join AncAt3249 AncAt3257

end Erdos708W1.Replay
