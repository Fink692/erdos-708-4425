import Erdos708W1.Replay.AncBlock056

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt977 : window anchorJobs fastJobOK 977 8 := by
  unfold window
  decide +kernel

private theorem AncAt985 : window anchorJobs fastJobOK 985 8 := by
  unfold window
  decide +kernel

theorem AncSlice061 : window anchorJobs anchorJobOK 977 16 := by
  rw [anchorJob_eq]
  exact join AncAt977 AncAt985

end Erdos708W1.Replay
