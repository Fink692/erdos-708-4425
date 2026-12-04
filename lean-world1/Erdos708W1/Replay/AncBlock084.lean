import Erdos708W1.Replay.AncBlock075

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1345 : window anchorJobs fastJobOK 1345 8 := by
  unfold window
  decide +kernel

private theorem AncAt1353 : window anchorJobs fastJobOK 1353 8 := by
  unfold window
  decide +kernel

theorem AncSlice084 : window anchorJobs anchorJobOK 1345 16 := by
  rw [anchorJob_eq]
  exact join AncAt1345 AncAt1353

end Erdos708W1.Replay
