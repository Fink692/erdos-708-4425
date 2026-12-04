import Erdos708W1.Replay.AncBlock261

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4321 : window anchorJobs fastJobOK 4321 8 := by
  unfold window
  decide +kernel

private theorem AncAt4329 : window anchorJobs fastJobOK 4329 8 := by
  unfold window
  decide +kernel

theorem AncSlice270 : window anchorJobs anchorJobOK 4321 16 := by
  rw [anchorJob_eq]
  exact join AncAt4321 AncAt4329

end Erdos708W1.Replay
