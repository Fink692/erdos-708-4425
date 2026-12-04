import Erdos708W1.Replay.AncBlock180

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3025 : window anchorJobs fastJobOK 3025 8 := by
  unfold window
  decide +kernel

private theorem AncAt3033 : window anchorJobs fastJobOK 3033 8 := by
  unfold window
  decide +kernel

theorem AncSlice189 : window anchorJobs anchorJobOK 3025 16 := by
  rw [anchorJob_eq]
  exact join AncAt3025 AncAt3033

end Erdos708W1.Replay
