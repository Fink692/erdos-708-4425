import Erdos708W1.Replay.AncBlock335

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5505 : window anchorJobs fastJobOK 5505 8 := by
  unfold window
  decide +kernel

private theorem AncAt5513 : window anchorJobs fastJobOK 5513 8 := by
  unfold window
  decide +kernel

theorem AncSlice344 : window anchorJobs anchorJobOK 5505 16 := by
  rw [anchorJob_eq]
  exact join AncAt5505 AncAt5513

end Erdos708W1.Replay
