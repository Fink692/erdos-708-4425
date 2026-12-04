import Erdos708W1.Replay.AncBlock306

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5041 : window anchorJobs fastJobOK 5041 8 := by
  unfold window
  decide +kernel

private theorem AncAt5049 : window anchorJobs fastJobOK 5049 8 := by
  unfold window
  decide +kernel

theorem AncSlice315 : window anchorJobs anchorJobOK 5041 16 := by
  rw [anchorJob_eq]
  exact join AncAt5041 AncAt5049

end Erdos708W1.Replay
