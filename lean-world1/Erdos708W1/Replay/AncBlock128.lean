import Erdos708W1.Replay.AncBlock119

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2049 : window anchorJobs fastJobOK 2049 8 := by
  unfold window
  decide +kernel

private theorem AncAt2057 : window anchorJobs fastJobOK 2057 8 := by
  unfold window
  decide +kernel

theorem AncSlice128 : window anchorJobs anchorJobOK 2049 16 := by
  rw [anchorJob_eq]
  exact join AncAt2049 AncAt2057

end Erdos708W1.Replay
