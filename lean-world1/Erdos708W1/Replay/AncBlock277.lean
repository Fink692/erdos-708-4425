import Erdos708W1.Replay.AncBlock268

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4433 : window anchorJobs fastJobOK 4433 8 := by
  unfold window
  decide +kernel

private theorem AncAt4441 : window anchorJobs fastJobOK 4441 8 := by
  unfold window
  decide +kernel

theorem AncSlice277 : window anchorJobs anchorJobOK 4433 16 := by
  rw [anchorJob_eq]
  exact join AncAt4433 AncAt4441

end Erdos708W1.Replay
