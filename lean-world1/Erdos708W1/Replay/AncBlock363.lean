import Erdos708W1.Replay.AncBlock354

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5809 : window anchorJobs fastJobOK 5809 8 := by
  unfold window
  decide +kernel

private theorem AncAt5817 : window anchorJobs fastJobOK 5817 8 := by
  unfold window
  decide +kernel

theorem AncSlice363 : window anchorJobs anchorJobOK 5809 16 := by
  rw [anchorJob_eq]
  exact join AncAt5809 AncAt5817

end Erdos708W1.Replay
