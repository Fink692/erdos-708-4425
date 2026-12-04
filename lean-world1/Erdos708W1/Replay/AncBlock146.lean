import Erdos708W1.Replay.AncBlock137

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2337 : window anchorJobs fastJobOK 2337 8 := by
  unfold window
  decide +kernel

private theorem AncAt2345 : window anchorJobs fastJobOK 2345 8 := by
  unfold window
  decide +kernel

theorem AncSlice146 : window anchorJobs anchorJobOK 2337 16 := by
  rw [anchorJob_eq]
  exact join AncAt2337 AncAt2345

end Erdos708W1.Replay
