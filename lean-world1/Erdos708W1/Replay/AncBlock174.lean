import Erdos708W1.Replay.AncBlock165

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2785 : window anchorJobs fastJobOK 2785 8 := by
  unfold window
  decide +kernel

private theorem AncAt2793 : window anchorJobs fastJobOK 2793 8 := by
  unfold window
  decide +kernel

theorem AncSlice174 : window anchorJobs anchorJobOK 2785 16 := by
  rw [anchorJob_eq]
  exact join AncAt2785 AncAt2793

end Erdos708W1.Replay
