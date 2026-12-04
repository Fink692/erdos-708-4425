import Erdos708W1.Replay.AncBlock042

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt753 : window anchorJobs fastJobOK 753 8 := by
  unfold window
  decide +kernel

private theorem AncAt761 : window anchorJobs fastJobOK 761 8 := by
  unfold window
  decide +kernel

theorem AncSlice047 : window anchorJobs anchorJobOK 753 16 := by
  rw [anchorJob_eq]
  exact join AncAt753 AncAt761

end Erdos708W1.Replay
