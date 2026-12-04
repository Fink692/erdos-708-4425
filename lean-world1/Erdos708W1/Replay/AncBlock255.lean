import Erdos708W1.Replay.AncBlock246

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4081 : window anchorJobs fastJobOK 4081 8 := by
  unfold window
  decide +kernel

private theorem AncAt4089 : window anchorJobs fastJobOK 4089 8 := by
  unfold window
  decide +kernel

theorem AncSlice255 : window anchorJobs anchorJobOK 4081 16 := by
  rw [anchorJob_eq]
  exact join AncAt4081 AncAt4089

end Erdos708W1.Replay
