import Erdos708W1.Replay.AncBlock201

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3361 : window anchorJobs fastJobOK 3361 8 := by
  unfold window
  decide +kernel

private theorem AncAt3369 : window anchorJobs fastJobOK 3369 8 := by
  unfold window
  decide +kernel

theorem AncSlice210 : window anchorJobs anchorJobOK 3361 16 := by
  rw [anchorJob_eq]
  exact join AncAt3361 AncAt3369

end Erdos708W1.Replay
