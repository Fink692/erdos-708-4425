import Erdos708W1.Replay.AncBlock125

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2145 : window anchorJobs fastJobOK 2145 8 := by
  unfold window
  decide +kernel

private theorem AncAt2153 : window anchorJobs fastJobOK 2153 8 := by
  unfold window
  decide +kernel

theorem AncSlice134 : window anchorJobs anchorJobOK 2145 16 := by
  rw [anchorJob_eq]
  exact join AncAt2145 AncAt2153

end Erdos708W1.Replay
