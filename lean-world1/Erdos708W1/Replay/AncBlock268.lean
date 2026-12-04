import Erdos708W1.Replay.AncBlock259

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4289 : window anchorJobs fastJobOK 4289 8 := by
  unfold window
  decide +kernel

private theorem AncAt4297 : window anchorJobs fastJobOK 4297 8 := by
  unfold window
  decide +kernel

theorem AncSlice268 : window anchorJobs anchorJobOK 4289 16 := by
  rw [anchorJob_eq]
  exact join AncAt4289 AncAt4297

end Erdos708W1.Replay
