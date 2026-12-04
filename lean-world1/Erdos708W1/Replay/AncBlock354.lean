import Erdos708W1.Replay.AncBlock345

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5665 : window anchorJobs fastJobOK 5665 8 := by
  unfold window
  decide +kernel

private theorem AncAt5673 : window anchorJobs fastJobOK 5673 8 := by
  unfold window
  decide +kernel

theorem AncSlice354 : window anchorJobs anchorJobOK 5665 16 := by
  rw [anchorJob_eq]
  exact join AncAt5665 AncAt5673

end Erdos708W1.Replay
