import Erdos708W1.Replay.AncBlock012

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt273 : window anchorJobs fastJobOK 273 8 := by
  unfold window
  decide +kernel

private theorem AncAt281 : window anchorJobs fastJobOK 281 8 := by
  unfold window
  decide +kernel

theorem AncSlice017 : window anchorJobs anchorJobOK 273 16 := by
  rw [anchorJob_eq]
  exact join AncAt273 AncAt281

end Erdos708W1.Replay
