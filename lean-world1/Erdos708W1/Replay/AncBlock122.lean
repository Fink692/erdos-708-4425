import Erdos708W1.Replay.AncBlock113

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1953 : window anchorJobs fastJobOK 1953 8 := by
  unfold window
  decide +kernel

private theorem AncAt1961 : window anchorJobs fastJobOK 1961 8 := by
  unfold window
  decide +kernel

theorem AncSlice122 : window anchorJobs anchorJobOK 1953 16 := by
  rw [anchorJob_eq]
  exact join AncAt1953 AncAt1961

end Erdos708W1.Replay
