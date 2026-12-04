import Erdos708W1.Replay.AncBlock068

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1249 : window anchorJobs fastJobOK 1249 8 := by
  unfold window
  decide +kernel

private theorem AncAt1257 : window anchorJobs fastJobOK 1257 8 := by
  unfold window
  decide +kernel

theorem AncSlice078 : window anchorJobs anchorJobOK 1249 16 := by
  rw [anchorJob_eq]
  exact join AncAt1249 AncAt1257

end Erdos708W1.Replay
