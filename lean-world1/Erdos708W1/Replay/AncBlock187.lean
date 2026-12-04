import Erdos708W1.Replay.AncBlock178

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2993 : window anchorJobs fastJobOK 2993 8 := by
  unfold window
  decide +kernel

private theorem AncAt3001 : window anchorJobs fastJobOK 3001 8 := by
  unfold window
  decide +kernel

theorem AncSlice187 : window anchorJobs anchorJobOK 2993 16 := by
  rw [anchorJob_eq]
  exact join AncAt2993 AncAt3001

end Erdos708W1.Replay
