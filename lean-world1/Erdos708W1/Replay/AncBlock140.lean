import Erdos708W1.Replay.AncBlock131

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2241 : window anchorJobs fastJobOK 2241 8 := by
  unfold window
  decide +kernel

private theorem AncAt2249 : window anchorJobs fastJobOK 2249 8 := by
  unfold window
  decide +kernel

theorem AncSlice140 : window anchorJobs anchorJobOK 2241 16 := by
  rw [anchorJob_eq]
  exact join AncAt2241 AncAt2249

end Erdos708W1.Replay
