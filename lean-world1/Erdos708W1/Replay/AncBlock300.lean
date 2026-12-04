import Erdos708W1.Replay.AncBlock291

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt4801 : window anchorJobs fastJobOK 4801 8 := by
  unfold window
  decide +kernel

private theorem AncAt4809 : window anchorJobs fastJobOK 4809 8 := by
  unfold window
  decide +kernel

theorem AncSlice300 : window anchorJobs anchorJobOK 4801 16 := by
  rw [anchorJob_eq]
  exact join AncAt4801 AncAt4809

end Erdos708W1.Replay
