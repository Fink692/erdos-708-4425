import Erdos708W1.Replay.AncBlock356

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5841 : window anchorJobs fastJobOK 5841 8 := by
  unfold window
  decide +kernel

private theorem AncAt5849 : window anchorJobs fastJobOK 5849 8 := by
  unfold window
  decide +kernel

theorem AncSlice365 : window anchorJobs anchorJobOK 5841 16 := by
  rw [anchorJob_eq]
  exact join AncAt5841 AncAt5849

end Erdos708W1.Replay
