import Erdos708W1.Replay.AncBlock233

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3873 : window anchorJobs fastJobOK 3873 8 := by
  unfold window
  decide +kernel

private theorem AncAt3881 : window anchorJobs fastJobOK 3881 8 := by
  unfold window
  decide +kernel

theorem AncSlice242 : window anchorJobs anchorJobOK 3873 16 := by
  rw [anchorJob_eq]
  exact join AncAt3873 AncAt3881

end Erdos708W1.Replay
