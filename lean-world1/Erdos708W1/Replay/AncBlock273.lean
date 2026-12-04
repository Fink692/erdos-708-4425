import Erdos708W1.Replay.AncBlock264

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4369 : window anchorJobs fastJobOK 4369 8 := by
  unfold window
  decide +kernel

private theorem AncAt4377 : window anchorJobs fastJobOK 4377 8 := by
  unfold window
  decide +kernel

theorem AncSlice273 : window anchorJobs anchorJobOK 4369 16 := by
  rw [anchorJob_eq]
  exact join AncAt4369 AncAt4377

end Erdos708W1.Replay
