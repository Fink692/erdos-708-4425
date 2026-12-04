import Erdos708W1.Replay.AncBlock355

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5825 : window anchorJobs fastJobOK 5825 8 := by
  unfold window
  decide +kernel

private theorem AncAt5833 : window anchorJobs fastJobOK 5833 8 := by
  unfold window
  decide +kernel

theorem AncSlice364 : window anchorJobs anchorJobOK 5825 16 := by
  rw [anchorJob_eq]
  exact join AncAt5825 AncAt5833

end Erdos708W1.Replay
