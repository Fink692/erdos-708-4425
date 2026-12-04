import Erdos708W1.Replay.AncBlock114

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1969 : window anchorJobs fastJobOK 1969 8 := by
  unfold window
  decide +kernel

private theorem AncAt1977 : window anchorJobs fastJobOK 1977 8 := by
  unfold window
  decide +kernel

theorem AncSlice123 : window anchorJobs anchorJobOK 1969 16 := by
  rw [anchorJob_eq]
  exact join AncAt1969 AncAt1977

end Erdos708W1.Replay
