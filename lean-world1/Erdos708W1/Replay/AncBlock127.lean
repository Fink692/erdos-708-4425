import Erdos708W1.Replay.AncBlock118

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2033 : window anchorJobs fastJobOK 2033 8 := by
  unfold window
  decide +kernel

private theorem AncAt2041 : window anchorJobs fastJobOK 2041 8 := by
  unfold window
  decide +kernel

theorem AncSlice127 : window anchorJobs anchorJobOK 2033 16 := by
  rw [anchorJob_eq]
  exact join AncAt2033 AncAt2041

end Erdos708W1.Replay
