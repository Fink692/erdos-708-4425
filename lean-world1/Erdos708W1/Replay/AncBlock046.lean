import Erdos708W1.Replay.AncBlock041

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt737 : window anchorJobs fastJobOK 737 8 := by
  unfold window
  decide +kernel

private theorem AncAt745 : window anchorJobs fastJobOK 745 8 := by
  unfold window
  decide +kernel

theorem AncSlice046 : window anchorJobs anchorJobOK 737 16 := by
  rw [anchorJob_eq]
  exact join AncAt737 AncAt745

end Erdos708W1.Replay
