import Erdos708W1.Replay.AncBlock276

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4561 : window anchorJobs fastJobOK 4561 8 := by
  unfold window
  decide +kernel

private theorem AncAt4569 : window anchorJobs fastJobOK 4569 8 := by
  unfold window
  decide +kernel

theorem AncSlice285 : window anchorJobs anchorJobOK 4561 16 := by
  rw [anchorJob_eq]
  exact join AncAt4561 AncAt4569

end Erdos708W1.Replay
