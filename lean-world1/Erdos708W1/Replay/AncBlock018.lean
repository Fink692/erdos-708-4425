import Erdos708W1.Replay.AncBlock013

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt289 : window anchorJobs fastJobOK 289 8 := by
  unfold window
  decide +kernel

private theorem AncAt297 : window anchorJobs fastJobOK 297 8 := by
  unfold window
  decide +kernel

theorem AncSlice018 : window anchorJobs anchorJobOK 289 16 := by
  rw [anchorJob_eq]
  exact join AncAt289 AncAt297

end Erdos708W1.Replay
