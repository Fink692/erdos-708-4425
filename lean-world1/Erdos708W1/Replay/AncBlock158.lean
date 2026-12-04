import Erdos708W1.Replay.AncBlock149

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2529 : window anchorJobs fastJobOK 2529 8 := by
  unfold window
  decide +kernel

private theorem AncAt2537 : window anchorJobs fastJobOK 2537 8 := by
  unfold window
  decide +kernel

theorem AncSlice158 : window anchorJobs anchorJobOK 2529 16 := by
  rw [anchorJob_eq]
  exact join AncAt2529 AncAt2537

end Erdos708W1.Replay
