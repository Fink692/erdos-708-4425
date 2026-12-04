import Erdos708W1.Replay.AncBlock008

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt209 : window anchorJobs fastJobOK 209 8 := by
  unfold window
  decide +kernel

private theorem AncAt217 : window anchorJobs fastJobOK 217 8 := by
  unfold window
  decide +kernel

theorem AncSlice013 : window anchorJobs anchorJobOK 209 16 := by
  rw [anchorJob_eq]
  exact join AncAt209 AncAt217

end Erdos708W1.Replay
