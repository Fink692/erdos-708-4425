import Erdos708W1.Replay.AncBlock301

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4961 : window anchorJobs fastJobOK 4961 8 := by
  unfold window
  decide +kernel

private theorem AncAt4969 : window anchorJobs fastJobOK 4969 8 := by
  unfold window
  decide +kernel

theorem AncSlice310 : window anchorJobs anchorJobOK 4961 16 := by
  rw [anchorJob_eq]
  exact join AncAt4961 AncAt4969

end Erdos708W1.Replay
