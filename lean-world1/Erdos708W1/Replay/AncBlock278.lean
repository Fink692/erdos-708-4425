import Erdos708W1.Replay.AncBlock269

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4449 : window anchorJobs fastJobOK 4449 8 := by
  unfold window
  decide +kernel

private theorem AncAt4457 : window anchorJobs fastJobOK 4457 8 := by
  unfold window
  decide +kernel

theorem AncSlice278 : window anchorJobs anchorJobOK 4449 16 := by
  rw [anchorJob_eq]
  exact join AncAt4449 AncAt4457

end Erdos708W1.Replay
