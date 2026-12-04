import Erdos708W1.Replay.AncBlock242

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4017 : window anchorJobs fastJobOK 4017 8 := by
  unfold window
  decide +kernel

private theorem AncAt4025 : window anchorJobs fastJobOK 4025 8 := by
  unfold window
  decide +kernel

theorem AncSlice251 : window anchorJobs anchorJobOK 4017 16 := by
  rw [anchorJob_eq]
  exact join AncAt4017 AncAt4025

end Erdos708W1.Replay
