import Erdos708W1.Replay.AncBlock309

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5089 : window anchorJobs fastJobOK 5089 8 := by
  unfold window
  decide +kernel

private theorem AncAt5097 : window anchorJobs fastJobOK 5097 8 := by
  unfold window
  decide +kernel

theorem AncSlice318 : window anchorJobs anchorJobOK 5089 16 := by
  rw [anchorJob_eq]
  exact join AncAt5089 AncAt5097

end Erdos708W1.Replay
