import Erdos708W1.Replay.AncBlock245

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4065 : window anchorJobs fastJobOK 4065 8 := by
  unfold window
  decide +kernel

private theorem AncAt4073 : window anchorJobs fastJobOK 4073 8 := by
  unfold window
  decide +kernel

theorem AncSlice254 : window anchorJobs anchorJobOK 4065 16 := by
  rw [anchorJob_eq]
  exact join AncAt4065 AncAt4073

end Erdos708W1.Replay
