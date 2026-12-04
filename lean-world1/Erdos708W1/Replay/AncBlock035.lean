import Erdos708W1.Replay.AncBlock030

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt561 : window anchorJobs fastJobOK 561 8 := by
  unfold window
  decide +kernel

private theorem AncAt569 : window anchorJobs fastJobOK 569 8 := by
  unfold window
  decide +kernel

theorem AncSlice035 : window anchorJobs anchorJobOK 561 16 := by
  rw [anchorJob_eq]
  exact join AncAt561 AncAt569

end Erdos708W1.Replay
