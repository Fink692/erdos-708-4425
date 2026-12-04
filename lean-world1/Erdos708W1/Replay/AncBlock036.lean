import Erdos708W1.Replay.AncBlock031

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt577 : window anchorJobs fastJobOK 577 8 := by
  unfold window
  decide +kernel

private theorem AncAt585 : window anchorJobs fastJobOK 585 8 := by
  unfold window
  decide +kernel

theorem AncSlice036 : window anchorJobs anchorJobOK 577 16 := by
  rw [anchorJob_eq]
  exact join AncAt577 AncAt585

end Erdos708W1.Replay
