import Erdos708W1.Replay.AncBlock322

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5297 : window anchorJobs fastJobOK 5297 8 := by
  unfold window
  decide +kernel

private theorem AncAt5305 : window anchorJobs fastJobOK 5305 8 := by
  unfold window
  decide +kernel

theorem AncSlice331 : window anchorJobs anchorJobOK 5297 16 := by
  rw [anchorJob_eq]
  exact join AncAt5297 AncAt5305

end Erdos708W1.Replay
