import Erdos708W1.Replay.AncBlock187

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3137 : window anchorJobs fastJobOK 3137 8 := by
  unfold window
  decide +kernel

private theorem AncAt3145 : window anchorJobs fastJobOK 3145 8 := by
  unfold window
  decide +kernel

theorem AncSlice196 : window anchorJobs anchorJobOK 3137 16 := by
  rw [anchorJob_eq]
  exact join AncAt3137 AncAt3145

end Erdos708W1.Replay
