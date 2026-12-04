import Erdos708W1.Replay.AncBlock094

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1649 : window anchorJobs fastJobOK 1649 8 := by
  unfold window
  decide +kernel

private theorem AncAt1657 : window anchorJobs fastJobOK 1657 8 := by
  unfold window
  decide +kernel

theorem AncSlice103 : window anchorJobs anchorJobOK 1649 16 := by
  rw [anchorJob_eq]
  exact join AncAt1649 AncAt1657

end Erdos708W1.Replay
