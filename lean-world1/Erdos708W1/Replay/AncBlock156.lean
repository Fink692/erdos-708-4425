import Erdos708W1.Replay.AncBlock147

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2497 : window anchorJobs fastJobOK 2497 8 := by
  unfold window
  decide +kernel

private theorem AncAt2505 : window anchorJobs fastJobOK 2505 8 := by
  unfold window
  decide +kernel

theorem AncSlice156 : window anchorJobs anchorJobOK 2497 16 := by
  rw [anchorJob_eq]
  exact join AncAt2497 AncAt2505

end Erdos708W1.Replay
