import Erdos708W1.Replay.AncBlock333

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5473 : window anchorJobs fastJobOK 5473 8 := by
  unfold window
  decide +kernel

private theorem AncAt5481 : window anchorJobs fastJobOK 5481 8 := by
  unfold window
  decide +kernel

theorem AncSlice342 : window anchorJobs anchorJobOK 5473 16 := by
  rw [anchorJob_eq]
  exact join AncAt5473 AncAt5481

end Erdos708W1.Replay
