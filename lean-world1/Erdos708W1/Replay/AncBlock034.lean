import Erdos708W1.Replay.AncBlock029

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt545 : window anchorJobs fastJobOK 545 8 := by
  unfold window
  decide +kernel

private theorem AncAt553 : window anchorJobs fastJobOK 553 8 := by
  unfold window
  decide +kernel

theorem AncSlice034 : window anchorJobs anchorJobOK 545 16 := by
  rw [anchorJob_eq]
  exact join AncAt545 AncAt553

end Erdos708W1.Replay
