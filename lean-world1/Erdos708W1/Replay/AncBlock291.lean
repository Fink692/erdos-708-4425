import Erdos708W1.Replay.AncBlock282

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4657 : window anchorJobs fastJobOK 4657 8 := by
  unfold window
  decide +kernel

private theorem AncAt4665 : window anchorJobs fastJobOK 4665 8 := by
  unfold window
  decide +kernel

theorem AncSlice291 : window anchorJobs anchorJobOK 4657 16 := by
  rw [anchorJob_eq]
  exact join AncAt4657 AncAt4665

end Erdos708W1.Replay
