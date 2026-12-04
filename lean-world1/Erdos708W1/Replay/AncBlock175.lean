import Erdos708W1.Replay.AncBlock166

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2801 : window anchorJobs fastJobOK 2801 8 := by
  unfold window
  decide +kernel

private theorem AncAt2809 : window anchorJobs fastJobOK 2809 8 := by
  unfold window
  decide +kernel

theorem AncSlice175 : window anchorJobs anchorJobOK 2801 16 := by
  rw [anchorJob_eq]
  exact join AncAt2801 AncAt2809

end Erdos708W1.Replay
