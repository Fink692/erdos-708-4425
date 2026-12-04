import Erdos708W1.Replay.AncBlock203

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3393 : window anchorJobs fastJobOK 3393 8 := by
  unfold window
  decide +kernel

private theorem AncAt3401 : window anchorJobs fastJobOK 3401 8 := by
  unfold window
  decide +kernel

theorem AncSlice212 : window anchorJobs anchorJobOK 3393 16 := by
  rw [anchorJob_eq]
  exact join AncAt3393 AncAt3401

end Erdos708W1.Replay
