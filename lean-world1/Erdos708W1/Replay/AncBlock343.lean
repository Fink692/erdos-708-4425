import Erdos708W1.Replay.AncBlock334

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5489 : window anchorJobs fastJobOK 5489 8 := by
  unfold window
  decide +kernel

private theorem AncAt5497 : window anchorJobs fastJobOK 5497 8 := by
  unfold window
  decide +kernel

theorem AncSlice343 : window anchorJobs anchorJobOK 5489 16 := by
  rw [anchorJob_eq]
  exact join AncAt5489 AncAt5497

end Erdos708W1.Replay
