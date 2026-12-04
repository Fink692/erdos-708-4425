import Erdos708W1.Replay.AncBlock265

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4385 : window anchorJobs fastJobOK 4385 8 := by
  unfold window
  decide +kernel

private theorem AncAt4393 : window anchorJobs fastJobOK 4393 8 := by
  unfold window
  decide +kernel

theorem AncSlice274 : window anchorJobs anchorJobOK 4385 16 := by
  rw [anchorJob_eq]
  exact join AncAt4385 AncAt4393

end Erdos708W1.Replay
