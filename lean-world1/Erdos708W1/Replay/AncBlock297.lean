import Erdos708W1.Replay.AncBlock288

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4753 : window anchorJobs fastJobOK 4753 8 := by
  unfold window
  decide +kernel

private theorem AncAt4761 : window anchorJobs fastJobOK 4761 8 := by
  unfold window
  decide +kernel

theorem AncSlice297 : window anchorJobs anchorJobOK 4753 16 := by
  rw [anchorJob_eq]
  exact join AncAt4753 AncAt4761

end Erdos708W1.Replay
