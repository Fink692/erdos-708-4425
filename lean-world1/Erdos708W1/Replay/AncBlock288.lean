import Erdos708W1.Replay.AncBlock279

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4609 : window anchorJobs fastJobOK 4609 8 := by
  unfold window
  decide +kernel

private theorem AncAt4617 : window anchorJobs fastJobOK 4617 8 := by
  unfold window
  decide +kernel

theorem AncSlice288 : window anchorJobs anchorJobOK 4609 16 := by
  rw [anchorJob_eq]
  exact join AncAt4609 AncAt4617

end Erdos708W1.Replay
