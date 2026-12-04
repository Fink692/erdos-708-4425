import Erdos708W1.Replay.AncBlock177

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2977 : window anchorJobs fastJobOK 2977 8 := by
  unfold window
  decide +kernel

private theorem AncAt2985 : window anchorJobs fastJobOK 2985 8 := by
  unfold window
  decide +kernel

theorem AncSlice186 : window anchorJobs anchorJobOK 2977 16 := by
  rw [anchorJob_eq]
  exact join AncAt2977 AncAt2985

end Erdos708W1.Replay
