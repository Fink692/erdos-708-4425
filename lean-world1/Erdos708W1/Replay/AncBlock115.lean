import Erdos708W1.Replay.AncBlock106

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1841 : window anchorJobs fastJobOK 1841 8 := by
  unfold window
  decide +kernel

private theorem AncAt1849 : window anchorJobs fastJobOK 1849 8 := by
  unfold window
  decide +kernel

theorem AncSlice115 : window anchorJobs anchorJobOK 1841 16 := by
  rw [anchorJob_eq]
  exact join AncAt1841 AncAt1849

end Erdos708W1.Replay
