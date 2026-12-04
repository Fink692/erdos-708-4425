import Erdos708W1.Replay.AncBlock126

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2161 : window anchorJobs fastJobOK 2161 8 := by
  unfold window
  decide +kernel

private theorem AncAt2169 : window anchorJobs fastJobOK 2169 8 := by
  unfold window
  decide +kernel

theorem AncSlice135 : window anchorJobs anchorJobOK 2161 16 := by
  rw [anchorJob_eq]
  exact join AncAt2161 AncAt2169

end Erdos708W1.Replay
