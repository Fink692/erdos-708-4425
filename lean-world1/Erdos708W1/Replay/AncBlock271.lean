import Erdos708W1.Replay.AncBlock262

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4337 : window anchorJobs fastJobOK 4337 8 := by
  unfold window
  decide +kernel

private theorem AncAt4345 : window anchorJobs fastJobOK 4345 8 := by
  unfold window
  decide +kernel

theorem AncSlice271 : window anchorJobs anchorJobOK 4337 16 := by
  rw [anchorJob_eq]
  exact join AncAt4337 AncAt4345

end Erdos708W1.Replay
