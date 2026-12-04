import Erdos708W1.Replay.AncBlock297

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4897 : window anchorJobs fastJobOK 4897 8 := by
  unfold window
  decide +kernel

private theorem AncAt4905 : window anchorJobs fastJobOK 4905 8 := by
  unfold window
  decide +kernel

theorem AncSlice306 : window anchorJobs anchorJobOK 4897 16 := by
  rw [anchorJob_eq]
  exact join AncAt4897 AncAt4905

end Erdos708W1.Replay
