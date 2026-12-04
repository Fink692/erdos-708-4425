import Erdos708W1.Replay.AncBlock338

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5553 : window anchorJobs fastJobOK 5553 8 := by
  unfold window
  decide +kernel

private theorem AncAt5561 : window anchorJobs fastJobOK 5561 8 := by
  unfold window
  decide +kernel

theorem AncSlice347 : window anchorJobs anchorJobOK 5553 16 := by
  rw [anchorJob_eq]
  exact join AncAt5553 AncAt5561

end Erdos708W1.Replay
