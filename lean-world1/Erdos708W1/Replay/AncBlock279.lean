import Erdos708W1.Replay.AncBlock270

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4465 : window anchorJobs fastJobOK 4465 8 := by
  unfold window
  decide +kernel

private theorem AncAt4473 : window anchorJobs fastJobOK 4473 8 := by
  unfold window
  decide +kernel

theorem AncSlice279 : window anchorJobs anchorJobOK 4465 16 := by
  rw [anchorJob_eq]
  exact join AncAt4465 AncAt4473

end Erdos708W1.Replay
