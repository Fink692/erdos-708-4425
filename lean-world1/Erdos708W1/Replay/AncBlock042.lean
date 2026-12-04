import Erdos708W1.Replay.AncBlock037

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt673 : window anchorJobs fastJobOK 673 8 := by
  unfold window
  decide +kernel

private theorem AncAt681 : window anchorJobs fastJobOK 681 8 := by
  unfold window
  decide +kernel

theorem AncSlice042 : window anchorJobs anchorJobOK 673 16 := by
  rw [anchorJob_eq]
  exact join AncAt673 AncAt681

end Erdos708W1.Replay
