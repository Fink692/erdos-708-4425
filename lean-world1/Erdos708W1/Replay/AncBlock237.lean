import Erdos708W1.Replay.AncBlock228

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3793 : window anchorJobs fastJobOK 3793 8 := by
  unfold window
  decide +kernel

private theorem AncAt3801 : window anchorJobs fastJobOK 3801 8 := by
  unfold window
  decide +kernel

theorem AncSlice237 : window anchorJobs anchorJobOK 3793 16 := by
  rw [anchorJob_eq]
  exact join AncAt3793 AncAt3801

end Erdos708W1.Replay
