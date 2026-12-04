import Erdos708W1.Replay.AncBlock349

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5729 : window anchorJobs fastJobOK 5729 8 := by
  unfold window
  decide +kernel

private theorem AncAt5737 : window anchorJobs fastJobOK 5737 8 := by
  unfold window
  decide +kernel

theorem AncSlice358 : window anchorJobs anchorJobOK 5729 16 := by
  rw [anchorJob_eq]
  exact join AncAt5729 AncAt5737

end Erdos708W1.Replay
