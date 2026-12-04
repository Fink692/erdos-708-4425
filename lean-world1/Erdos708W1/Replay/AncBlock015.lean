import Erdos708W1.Replay.AncBlock010

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt241 : window anchorJobs fastJobOK 241 8 := by
  unfold window
  decide +kernel

private theorem AncAt249 : window anchorJobs fastJobOK 249 8 := by
  unfold window
  decide +kernel

theorem AncSlice015 : window anchorJobs anchorJobOK 241 16 := by
  rw [anchorJob_eq]
  exact join AncAt241 AncAt249

end Erdos708W1.Replay
