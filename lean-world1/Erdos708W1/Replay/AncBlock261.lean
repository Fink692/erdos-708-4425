import Erdos708W1.Replay.AncBlock252

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4177 : window anchorJobs fastJobOK 4177 8 := by
  unfold window
  decide +kernel

private theorem AncAt4185 : window anchorJobs fastJobOK 4185 8 := by
  unfold window
  decide +kernel

theorem AncSlice261 : window anchorJobs anchorJobOK 4177 16 := by
  rw [anchorJob_eq]
  exact join AncAt4177 AncAt4185

end Erdos708W1.Replay
