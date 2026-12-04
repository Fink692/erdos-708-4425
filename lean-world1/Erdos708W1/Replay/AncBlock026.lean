import Erdos708W1.Replay.AncBlock021

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt417 : window anchorJobs fastJobOK 417 8 := by
  unfold window
  decide +kernel

private theorem AncAt425 : window anchorJobs fastJobOK 425 8 := by
  unfold window
  decide +kernel

theorem AncSlice026 : window anchorJobs anchorJobOK 417 16 := by
  rw [anchorJob_eq]
  exact join AncAt417 AncAt425

end Erdos708W1.Replay
