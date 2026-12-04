import Erdos708W1.Replay.AncBlock195

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3265 : window anchorJobs fastJobOK 3265 8 := by
  unfold window
  decide +kernel

private theorem AncAt3273 : window anchorJobs fastJobOK 3273 8 := by
  unfold window
  decide +kernel

theorem AncSlice204 : window anchorJobs anchorJobOK 3265 16 := by
  rw [anchorJob_eq]
  exact join AncAt3265 AncAt3273

end Erdos708W1.Replay
