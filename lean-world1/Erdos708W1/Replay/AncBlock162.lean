import Erdos708W1.Replay.AncBlock153

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2593 : window anchorJobs fastJobOK 2593 8 := by
  unfold window
  decide +kernel

private theorem AncAt2601 : window anchorJobs fastJobOK 2601 8 := by
  unfold window
  decide +kernel

theorem AncSlice162 : window anchorJobs anchorJobOK 2593 16 := by
  rw [anchorJob_eq]
  exact join AncAt2593 AncAt2601

end Erdos708W1.Replay
