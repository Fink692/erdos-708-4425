import Erdos708W1.Replay.AncBlock312

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5137 : window anchorJobs fastJobOK 5137 8 := by
  unfold window
  decide +kernel

private theorem AncAt5145 : window anchorJobs fastJobOK 5145 8 := by
  unfold window
  decide +kernel

theorem AncSlice321 : window anchorJobs anchorJobOK 5137 16 := by
  rw [anchorJob_eq]
  exact join AncAt5137 AncAt5145

end Erdos708W1.Replay
