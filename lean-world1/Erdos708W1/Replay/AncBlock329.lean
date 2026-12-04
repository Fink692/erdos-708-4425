import Erdos708W1.Replay.AncBlock320

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5265 : window anchorJobs fastJobOK 5265 8 := by
  unfold window
  decide +kernel

private theorem AncAt5273 : window anchorJobs fastJobOK 5273 8 := by
  unfold window
  decide +kernel

theorem AncSlice329 : window anchorJobs anchorJobOK 5265 16 := by
  rw [anchorJob_eq]
  exact join AncAt5265 AncAt5273

end Erdos708W1.Replay
