import Erdos708W1.Replay.AncBlock298

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4913 : window anchorJobs fastJobOK 4913 8 := by
  unfold window
  decide +kernel

private theorem AncAt4921 : window anchorJobs fastJobOK 4921 8 := by
  unfold window
  decide +kernel

theorem AncSlice307 : window anchorJobs anchorJobOK 4913 16 := by
  rw [anchorJob_eq]
  exact join AncAt4913 AncAt4921

end Erdos708W1.Replay
