import Erdos708W1.Replay.AncBlock329

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5409 : window anchorJobs fastJobOK 5409 8 := by
  unfold window
  decide +kernel

private theorem AncAt5417 : window anchorJobs fastJobOK 5417 8 := by
  unfold window
  decide +kernel

theorem AncSlice338 : window anchorJobs anchorJobOK 5409 16 := by
  rw [anchorJob_eq]
  exact join AncAt5409 AncAt5417

end Erdos708W1.Replay
