import Erdos708W1.Replay.AncBlock266

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4401 : window anchorJobs fastJobOK 4401 8 := by
  unfold window
  decide +kernel

private theorem AncAt4409 : window anchorJobs fastJobOK 4409 8 := by
  unfold window
  decide +kernel

theorem AncSlice275 : window anchorJobs anchorJobOK 4401 16 := by
  rw [anchorJob_eq]
  exact join AncAt4401 AncAt4409

end Erdos708W1.Replay
