import Erdos708W1.Replay.AncBlock009

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt225 : window anchorJobs fastJobOK 225 8 := by
  unfold window
  decide +kernel

private theorem AncAt233 : window anchorJobs fastJobOK 233 8 := by
  unfold window
  decide +kernel

theorem AncSlice014 : window anchorJobs anchorJobOK 225 16 := by
  rw [anchorJob_eq]
  exact join AncAt225 AncAt233

end Erdos708W1.Replay
