import Erdos708W1.Replay.AncBlock325

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5345 : window anchorJobs fastJobOK 5345 8 := by
  unfold window
  decide +kernel

private theorem AncAt5353 : window anchorJobs fastJobOK 5353 8 := by
  unfold window
  decide +kernel

theorem AncSlice334 : window anchorJobs anchorJobOK 5345 16 := by
  rw [anchorJob_eq]
  exact join AncAt5345 AncAt5353

end Erdos708W1.Replay
