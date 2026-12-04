import Erdos708W1.Replay.AncBlock343

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5633 : window anchorJobs fastJobOK 5633 8 := by
  unfold window
  decide +kernel

private theorem AncAt5641 : window anchorJobs fastJobOK 5641 8 := by
  unfold window
  decide +kernel

theorem AncSlice352 : window anchorJobs anchorJobOK 5633 16 := by
  rw [anchorJob_eq]
  exact join AncAt5633 AncAt5641

end Erdos708W1.Replay
