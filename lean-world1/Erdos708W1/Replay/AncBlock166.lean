import Erdos708W1.Replay.AncBlock157

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2657 : window anchorJobs fastJobOK 2657 8 := by
  unfold window
  decide +kernel

private theorem AncAt2665 : window anchorJobs fastJobOK 2665 8 := by
  unfold window
  decide +kernel

theorem AncSlice166 : window anchorJobs anchorJobOK 2657 16 := by
  rw [anchorJob_eq]
  exact join AncAt2657 AncAt2665

end Erdos708W1.Replay
