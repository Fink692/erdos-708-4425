import Erdos708W1.Replay.AncBlock134

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2289 : window anchorJobs fastJobOK 2289 8 := by
  unfold window
  decide +kernel

private theorem AncAt2297 : window anchorJobs fastJobOK 2297 8 := by
  unfold window
  decide +kernel

theorem AncSlice143 : window anchorJobs anchorJobOK 2289 16 := by
  rw [anchorJob_eq]
  exact join AncAt2289 AncAt2297

end Erdos708W1.Replay
