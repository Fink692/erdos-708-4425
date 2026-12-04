import Erdos708W1.Replay.AncBlock040

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt721 : window anchorJobs fastJobOK 721 8 := by
  unfold window
  decide +kernel

private theorem AncAt729 : window anchorJobs fastJobOK 729 8 := by
  unfold window
  decide +kernel

theorem AncSlice045 : window anchorJobs anchorJobOK 721 16 := by
  rw [anchorJob_eq]
  exact join AncAt721 AncAt729

end Erdos708W1.Replay
