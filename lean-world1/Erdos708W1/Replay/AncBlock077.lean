import Erdos708W1.Replay.AncBlock067

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1233 : window anchorJobs fastJobOK 1233 8 := by
  unfold window
  decide +kernel

private theorem AncAt1241 : window anchorJobs fastJobOK 1241 8 := by
  unfold window
  decide +kernel

theorem AncSlice077 : window anchorJobs anchorJobOK 1233 16 := by
  rw [anchorJob_eq]
  exact join AncAt1233 AncAt1241

end Erdos708W1.Replay
