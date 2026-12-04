import Erdos708W1.Replay.AncBlock346

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5681 : window anchorJobs fastJobOK 5681 8 := by
  unfold window
  decide +kernel

private theorem AncAt5689 : window anchorJobs fastJobOK 5689 8 := by
  unfold window
  decide +kernel

theorem AncSlice355 : window anchorJobs anchorJobOK 5681 16 := by
  rw [anchorJob_eq]
  exact join AncAt5681 AncAt5689

end Erdos708W1.Replay
