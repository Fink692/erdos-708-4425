import Erdos708W1.Replay.AncBlock051

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt897 : window anchorJobs fastJobOK 897 8 := by
  unfold window
  decide +kernel

private theorem AncAt905 : window anchorJobs fastJobOK 905 8 := by
  unfold window
  decide +kernel

theorem AncSlice056 : window anchorJobs anchorJobOK 897 16 := by
  rw [anchorJob_eq]
  exact join AncAt897 AncAt905

end Erdos708W1.Replay
