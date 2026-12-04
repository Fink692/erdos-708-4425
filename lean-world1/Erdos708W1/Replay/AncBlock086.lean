import Erdos708W1.Replay.AncBlock077

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1377 : window anchorJobs fastJobOK 1377 8 := by
  unfold window
  decide +kernel

private theorem AncAt1385 : window anchorJobs fastJobOK 1385 8 := by
  unfold window
  decide +kernel

theorem AncSlice086 : window anchorJobs anchorJobOK 1377 16 := by
  rw [anchorJob_eq]
  exact join AncAt1377 AncAt1385

end Erdos708W1.Replay
