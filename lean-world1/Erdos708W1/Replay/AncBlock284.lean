import Erdos708W1.Replay.AncBlock275

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4545 : window anchorJobs fastJobOK 4545 8 := by
  unfold window
  decide +kernel

private theorem AncAt4553 : window anchorJobs fastJobOK 4553 8 := by
  unfold window
  decide +kernel

theorem AncSlice284 : window anchorJobs anchorJobOK 4545 16 := by
  rw [anchorJob_eq]
  exact join AncAt4545 AncAt4553

end Erdos708W1.Replay
