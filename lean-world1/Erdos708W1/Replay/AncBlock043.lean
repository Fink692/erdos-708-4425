import Erdos708W1.Replay.AncBlock038

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt689 : window anchorJobs fastJobOK 689 8 := by
  unfold window
  decide +kernel

private theorem AncAt697 : window anchorJobs fastJobOK 697 8 := by
  unfold window
  decide +kernel

theorem AncSlice043 : window anchorJobs anchorJobOK 689 16 := by
  rw [anchorJob_eq]
  exact join AncAt689 AncAt697

end Erdos708W1.Replay
