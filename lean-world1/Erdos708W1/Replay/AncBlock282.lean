import Erdos708W1.Replay.AncBlock273

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4513 : window anchorJobs fastJobOK 4513 8 := by
  unfold window
  decide +kernel

private theorem AncAt4521 : window anchorJobs fastJobOK 4521 8 := by
  unfold window
  decide +kernel

theorem AncSlice282 : window anchorJobs anchorJobOK 4513 16 := by
  rw [anchorJob_eq]
  exact join AncAt4513 AncAt4521

end Erdos708W1.Replay
