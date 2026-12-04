import Erdos708W1.Replay.AncBlock138

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2353 : window anchorJobs fastJobOK 2353 8 := by
  unfold window
  decide +kernel

private theorem AncAt2361 : window anchorJobs fastJobOK 2361 8 := by
  unfold window
  decide +kernel

theorem AncSlice147 : window anchorJobs anchorJobOK 2353 16 := by
  rw [anchorJob_eq]
  exact join AncAt2353 AncAt2361

end Erdos708W1.Replay
