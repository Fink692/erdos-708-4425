import Erdos708W1.Replay.AncBlock015

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt321 : window anchorJobs fastJobOK 321 8 := by
  unfold window
  decide +kernel

private theorem AncAt329 : window anchorJobs fastJobOK 329 8 := by
  unfold window
  decide +kernel

theorem AncSlice020 : window anchorJobs anchorJobOK 321 16 := by
  rw [anchorJob_eq]
  exact join AncAt321 AncAt329

end Erdos708W1.Replay
