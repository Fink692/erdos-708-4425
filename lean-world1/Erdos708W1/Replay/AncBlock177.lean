import Erdos708W1.Replay.AncBlock168

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2833 : window anchorJobs fastJobOK 2833 8 := by
  unfold window
  decide +kernel

private theorem AncAt2841 : window anchorJobs fastJobOK 2841 8 := by
  unfold window
  decide +kernel

theorem AncSlice177 : window anchorJobs anchorJobOK 2833 16 := by
  rw [anchorJob_eq]
  exact join AncAt2833 AncAt2841

end Erdos708W1.Replay
