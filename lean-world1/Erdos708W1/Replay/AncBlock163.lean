import Erdos708W1.Replay.AncBlock154

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2609 : window anchorJobs fastJobOK 2609 8 := by
  unfold window
  decide +kernel

private theorem AncAt2617 : window anchorJobs fastJobOK 2617 8 := by
  unfold window
  decide +kernel

theorem AncSlice163 : window anchorJobs anchorJobOK 2609 16 := by
  rw [anchorJob_eq]
  exact join AncAt2609 AncAt2617

end Erdos708W1.Replay
