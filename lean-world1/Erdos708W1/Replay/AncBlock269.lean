import Erdos708W1.Replay.AncBlock260

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4305 : window anchorJobs fastJobOK 4305 8 := by
  unfold window
  decide +kernel

private theorem AncAt4313 : window anchorJobs fastJobOK 4313 8 := by
  unfold window
  decide +kernel

theorem AncSlice269 : window anchorJobs anchorJobOK 4305 16 := by
  rw [anchorJob_eq]
  exact join AncAt4305 AncAt4313

end Erdos708W1.Replay
