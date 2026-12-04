import Erdos708W1.Replay.AncBlock163

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2753 : window anchorJobs fastJobOK 2753 8 := by
  unfold window
  decide +kernel

private theorem AncAt2761 : window anchorJobs fastJobOK 2761 8 := by
  unfold window
  decide +kernel

theorem AncSlice172 : window anchorJobs anchorJobOK 2753 16 := by
  rw [anchorJob_eq]
  exact join AncAt2753 AncAt2761

end Erdos708W1.Replay
