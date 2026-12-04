import Erdos708W1.Replay.AncBlock151

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2561 : window anchorJobs fastJobOK 2561 8 := by
  unfold window
  decide +kernel

private theorem AncAt2569 : window anchorJobs fastJobOK 2569 8 := by
  unfold window
  decide +kernel

theorem AncSlice160 : window anchorJobs anchorJobOK 2561 16 := by
  rw [anchorJob_eq]
  exact join AncAt2561 AncAt2569

end Erdos708W1.Replay
