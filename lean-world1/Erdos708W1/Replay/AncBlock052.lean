import Erdos708W1.Replay.AncBlock047

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt833 : window anchorJobs fastJobOK 833 8 := by
  unfold window
  decide +kernel

private theorem AncAt841 : window anchorJobs fastJobOK 841 8 := by
  unfold window
  decide +kernel

theorem AncSlice052 : window anchorJobs anchorJobOK 833 16 := by
  rw [anchorJob_eq]
  exact join AncAt833 AncAt841

end Erdos708W1.Replay
