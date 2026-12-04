import Erdos708W1.Replay.AncBlock156

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2641 : window anchorJobs fastJobOK 2641 8 := by
  unfold window
  decide +kernel

private theorem AncAt2649 : window anchorJobs fastJobOK 2649 8 := by
  unfold window
  decide +kernel

theorem AncSlice165 : window anchorJobs anchorJobOK 2641 16 := by
  rw [anchorJob_eq]
  exact join AncAt2641 AncAt2649

end Erdos708W1.Replay
