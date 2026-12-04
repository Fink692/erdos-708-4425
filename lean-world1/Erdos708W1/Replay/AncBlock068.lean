import Erdos708W1.Replay.AncBlock063

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1089 : window anchorJobs fastJobOK 1089 8 := by
  unfold window
  decide +kernel

private theorem AncAt1097 : window anchorJobs fastJobOK 1097 8 := by
  unfold window
  decide +kernel

theorem AncSlice068 : window anchorJobs anchorJobOK 1089 16 := by
  rw [anchorJob_eq]
  exact join AncAt1089 AncAt1097

end Erdos708W1.Replay
