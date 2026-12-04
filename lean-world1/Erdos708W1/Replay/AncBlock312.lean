import Erdos708W1.Replay.AncBlock303

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4993 : window anchorJobs fastJobOK 4993 8 := by
  unfold window
  decide +kernel

private theorem AncAt5001 : window anchorJobs fastJobOK 5001 8 := by
  unfold window
  decide +kernel

theorem AncSlice312 : window anchorJobs anchorJobOK 4993 16 := by
  rw [anchorJob_eq]
  exact join AncAt4993 AncAt5001

end Erdos708W1.Replay
