import Erdos708W1.Replay.AncBlock098

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1713 : window anchorJobs fastJobOK 1713 8 := by
  unfold window
  decide +kernel

private theorem AncAt1721 : window anchorJobs fastJobOK 1721 8 := by
  unfold window
  decide +kernel

theorem AncSlice107 : window anchorJobs anchorJobOK 1713 16 := by
  rw [anchorJob_eq]
  exact join AncAt1713 AncAt1721

end Erdos708W1.Replay
