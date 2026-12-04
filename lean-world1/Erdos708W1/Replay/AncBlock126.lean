import Erdos708W1.Replay.AncBlock117

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2017 : window anchorJobs fastJobOK 2017 8 := by
  unfold window
  decide +kernel

private theorem AncAt2025 : window anchorJobs fastJobOK 2025 8 := by
  unfold window
  decide +kernel

theorem AncSlice126 : window anchorJobs anchorJobOK 2017 16 := by
  rw [anchorJob_eq]
  exact join AncAt2017 AncAt2025

end Erdos708W1.Replay
