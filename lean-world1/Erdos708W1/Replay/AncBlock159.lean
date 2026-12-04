import Erdos708W1.Replay.AncBlock150

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2545 : window anchorJobs fastJobOK 2545 8 := by
  unfold window
  decide +kernel

private theorem AncAt2553 : window anchorJobs fastJobOK 2553 8 := by
  unfold window
  decide +kernel

theorem AncSlice159 : window anchorJobs anchorJobOK 2545 16 := by
  rw [anchorJob_eq]
  exact join AncAt2545 AncAt2553

end Erdos708W1.Replay
