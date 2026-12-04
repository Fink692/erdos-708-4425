import Erdos708W1.Replay.AncBlock054

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt945 : window anchorJobs fastJobOK 945 8 := by
  unfold window
  decide +kernel

private theorem AncAt953 : window anchorJobs fastJobOK 953 8 := by
  unfold window
  decide +kernel

theorem AncSlice059 : window anchorJobs anchorJobOK 945 16 := by
  rw [anchorJob_eq]
  exact join AncAt945 AncAt953

end Erdos708W1.Replay
