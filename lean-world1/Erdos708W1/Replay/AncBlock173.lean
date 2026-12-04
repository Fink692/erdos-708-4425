import Erdos708W1.Replay.AncBlock164

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2769 : window anchorJobs fastJobOK 2769 8 := by
  unfold window
  decide +kernel

private theorem AncAt2777 : window anchorJobs fastJobOK 2777 8 := by
  unfold window
  decide +kernel

theorem AncSlice173 : window anchorJobs anchorJobOK 2769 16 := by
  rw [anchorJob_eq]
  exact join AncAt2769 AncAt2777

end Erdos708W1.Replay
