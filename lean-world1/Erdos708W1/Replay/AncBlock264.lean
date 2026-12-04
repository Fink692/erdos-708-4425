import Erdos708W1.Replay.AncBlock255

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4225 : window anchorJobs fastJobOK 4225 8 := by
  unfold window
  decide +kernel

private theorem AncAt4233 : window anchorJobs fastJobOK 4233 8 := by
  unfold window
  decide +kernel

theorem AncSlice264 : window anchorJobs anchorJobOK 4225 16 := by
  rw [anchorJob_eq]
  exact join AncAt4225 AncAt4233

end Erdos708W1.Replay
