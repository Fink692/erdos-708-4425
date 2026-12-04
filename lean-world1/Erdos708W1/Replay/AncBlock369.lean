import Erdos708W1.Replay.AncBlock360

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5905 : window anchorJobs fastJobOK 5905 8 := by
  unfold window
  decide +kernel

private theorem AncAt5913 : window anchorJobs fastJobOK 5913 8 := by
  unfold window
  decide +kernel

theorem AncSlice369 : window anchorJobs anchorJobOK 5905 16 := by
  rw [anchorJob_eq]
  exact join AncAt5905 AncAt5913

end Erdos708W1.Replay
