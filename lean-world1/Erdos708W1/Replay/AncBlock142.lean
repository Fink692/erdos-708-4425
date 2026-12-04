import Erdos708W1.Replay.AncBlock133

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2273 : window anchorJobs fastJobOK 2273 8 := by
  unfold window
  decide +kernel

private theorem AncAt2281 : window anchorJobs fastJobOK 2281 8 := by
  unfold window
  decide +kernel

theorem AncSlice142 : window anchorJobs anchorJobOK 2273 16 := by
  rw [anchorJob_eq]
  exact join AncAt2273 AncAt2281

end Erdos708W1.Replay
