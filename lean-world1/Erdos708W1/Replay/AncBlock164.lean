import Erdos708W1.Replay.AncBlock155

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2625 : window anchorJobs fastJobOK 2625 8 := by
  unfold window
  decide +kernel

private theorem AncAt2633 : window anchorJobs fastJobOK 2633 8 := by
  unfold window
  decide +kernel

theorem AncSlice164 : window anchorJobs anchorJobOK 2625 16 := by
  rw [anchorJob_eq]
  exact join AncAt2625 AncAt2633

end Erdos708W1.Replay
