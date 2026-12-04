import Erdos708W1.Replay.AncBlock091

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1601 : window anchorJobs fastJobOK 1601 8 := by
  unfold window
  decide +kernel

private theorem AncAt1609 : window anchorJobs fastJobOK 1609 8 := by
  unfold window
  decide +kernel

theorem AncSlice100 : window anchorJobs anchorJobOK 1601 16 := by
  rw [anchorJob_eq]
  exact join AncAt1601 AncAt1609

end Erdos708W1.Replay
