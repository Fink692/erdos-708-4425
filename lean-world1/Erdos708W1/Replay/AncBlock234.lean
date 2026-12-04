import Erdos708W1.Replay.AncBlock225

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3745 : window anchorJobs fastJobOK 3745 8 := by
  unfold window
  decide +kernel

private theorem AncAt3753 : window anchorJobs fastJobOK 3753 8 := by
  unfold window
  decide +kernel

theorem AncSlice234 : window anchorJobs anchorJobOK 3745 16 := by
  rw [anchorJob_eq]
  exact join AncAt3745 AncAt3753

end Erdos708W1.Replay
