import Erdos708W1.Replay.AncBlock033

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt609 : window anchorJobs fastJobOK 609 8 := by
  unfold window
  decide +kernel

private theorem AncAt617 : window anchorJobs fastJobOK 617 8 := by
  unfold window
  decide +kernel

theorem AncSlice038 : window anchorJobs anchorJobOK 609 16 := by
  rw [anchorJob_eq]
  exact join AncAt609 AncAt617

end Erdos708W1.Replay
