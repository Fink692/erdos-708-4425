import Erdos708W1.Replay.AncBlock215

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3585 : window anchorJobs fastJobOK 3585 8 := by
  unfold window
  decide +kernel

private theorem AncAt3593 : window anchorJobs fastJobOK 3593 8 := by
  unfold window
  decide +kernel

theorem AncSlice224 : window anchorJobs anchorJobOK 3585 16 := by
  rw [anchorJob_eq]
  exact join AncAt3585 AncAt3593

end Erdos708W1.Replay
