import Erdos708W1.Replay.AncBlock135

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2305 : window anchorJobs fastJobOK 2305 8 := by
  unfold window
  decide +kernel

private theorem AncAt2313 : window anchorJobs fastJobOK 2313 8 := by
  unfold window
  decide +kernel

theorem AncSlice144 : window anchorJobs anchorJobOK 2305 16 := by
  rw [anchorJob_eq]
  exact join AncAt2305 AncAt2313

end Erdos708W1.Replay
