import Erdos708W1.Replay.AncBlock230

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3825 : window anchorJobs fastJobOK 3825 8 := by
  unfold window
  decide +kernel

private theorem AncAt3833 : window anchorJobs fastJobOK 3833 8 := by
  unfold window
  decide +kernel

theorem AncSlice239 : window anchorJobs anchorJobOK 3825 16 := by
  rw [anchorJob_eq]
  exact join AncAt3825 AncAt3833

end Erdos708W1.Replay
