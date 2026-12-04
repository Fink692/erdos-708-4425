import Erdos708W1.Replay.AncBlock175

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2945 : window anchorJobs fastJobOK 2945 8 := by
  unfold window
  decide +kernel

private theorem AncAt2953 : window anchorJobs fastJobOK 2953 8 := by
  unfold window
  decide +kernel

theorem AncSlice184 : window anchorJobs anchorJobOK 2945 16 := by
  rw [anchorJob_eq]
  exact join AncAt2945 AncAt2953

end Erdos708W1.Replay
