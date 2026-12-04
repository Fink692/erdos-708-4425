import Erdos708W1.Replay.AncBlock332

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5457 : window anchorJobs fastJobOK 5457 8 := by
  unfold window
  decide +kernel

private theorem AncAt5465 : window anchorJobs fastJobOK 5465 8 := by
  unfold window
  decide +kernel

theorem AncSlice341 : window anchorJobs anchorJobOK 5457 16 := by
  rw [anchorJob_eq]
  exact join AncAt5457 AncAt5465

end Erdos708W1.Replay
