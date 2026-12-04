import Erdos708W1.Replay.AncBlock278

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4593 : window anchorJobs fastJobOK 4593 8 := by
  unfold window
  decide +kernel

private theorem AncAt4601 : window anchorJobs fastJobOK 4601 8 := by
  unfold window
  decide +kernel

theorem AncSlice287 : window anchorJobs anchorJobOK 4593 16 := by
  rw [anchorJob_eq]
  exact join AncAt4593 AncAt4601

end Erdos708W1.Replay
