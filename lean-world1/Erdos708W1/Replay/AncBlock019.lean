import Erdos708W1.Replay.AncBlock014

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt305 : window anchorJobs fastJobOK 305 8 := by
  unfold window
  decide +kernel

private theorem AncAt313 : window anchorJobs fastJobOK 313 8 := by
  unfold window
  decide +kernel

theorem AncSlice019 : window anchorJobs anchorJobOK 305 16 := by
  rw [anchorJob_eq]
  exact join AncAt305 AncAt313

end Erdos708W1.Replay
