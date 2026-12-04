import Erdos708W1.Replay.AncBlock308

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5073 : window anchorJobs fastJobOK 5073 8 := by
  unfold window
  decide +kernel

private theorem AncAt5081 : window anchorJobs fastJobOK 5081 8 := by
  unfold window
  decide +kernel

theorem AncSlice317 : window anchorJobs anchorJobOK 5073 16 := by
  rw [anchorJob_eq]
  exact join AncAt5073 AncAt5081

end Erdos708W1.Replay
