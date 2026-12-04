import Erdos708W1.Replay.AncBlock145

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2465 : window anchorJobs fastJobOK 2465 8 := by
  unfold window
  decide +kernel

private theorem AncAt2473 : window anchorJobs fastJobOK 2473 8 := by
  unfold window
  decide +kernel

theorem AncSlice154 : window anchorJobs anchorJobOK 2465 16 := by
  rw [anchorJob_eq]
  exact join AncAt2465 AncAt2473

end Erdos708W1.Replay
