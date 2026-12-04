import Erdos708W1.Replay.AncBlock254

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4209 : window anchorJobs fastJobOK 4209 8 := by
  unfold window
  decide +kernel

private theorem AncAt4217 : window anchorJobs fastJobOK 4217 8 := by
  unfold window
  decide +kernel

theorem AncSlice263 : window anchorJobs anchorJobOK 4209 16 := by
  rw [anchorJob_eq]
  exact join AncAt4209 AncAt4217

end Erdos708W1.Replay
