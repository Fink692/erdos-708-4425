import Erdos708W1.Replay.AncBlock362

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5937 : window anchorJobs fastJobOK 5937 8 := by
  unfold window
  decide +kernel

private theorem AncAt5945 : window anchorJobs fastJobOK 5945 8 := by
  unfold window
  decide +kernel

theorem AncSlice371 : window anchorJobs anchorJobOK 5937 16 := by
  rw [anchorJob_eq]
  exact join AncAt5937 AncAt5945

end Erdos708W1.Replay
