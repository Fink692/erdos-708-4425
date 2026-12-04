import Erdos708W1.Replay.AncBlock318

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5233 : window anchorJobs fastJobOK 5233 8 := by
  unfold window
  decide +kernel

private theorem AncAt5241 : window anchorJobs fastJobOK 5241 8 := by
  unfold window
  decide +kernel

theorem AncSlice327 : window anchorJobs anchorJobOK 5233 16 := by
  rw [anchorJob_eq]
  exact join AncAt5233 AncAt5241

end Erdos708W1.Replay
