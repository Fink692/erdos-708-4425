import Erdos708W1.Replay.AncBlock351

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5761 : window anchorJobs fastJobOK 5761 8 := by
  unfold window
  decide +kernel

private theorem AncAt5769 : window anchorJobs fastJobOK 5769 8 := by
  unfold window
  decide +kernel

theorem AncSlice360 : window anchorJobs anchorJobOK 5761 16 := by
  rw [anchorJob_eq]
  exact join AncAt5761 AncAt5769

end Erdos708W1.Replay
