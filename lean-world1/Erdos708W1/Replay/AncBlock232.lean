import Erdos708W1.Replay.AncBlock223

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3713 : window anchorJobs fastJobOK 3713 8 := by
  unfold window
  decide +kernel

private theorem AncAt3721 : window anchorJobs fastJobOK 3721 8 := by
  unfold window
  decide +kernel

theorem AncSlice232 : window anchorJobs anchorJobOK 3713 16 := by
  rw [anchorJob_eq]
  exact join AncAt3713 AncAt3721

end Erdos708W1.Replay
