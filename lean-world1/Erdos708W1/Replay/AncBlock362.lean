import Erdos708W1.Replay.AncBlock353

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5793 : window anchorJobs fastJobOK 5793 8 := by
  unfold window
  decide +kernel

private theorem AncAt5801 : window anchorJobs fastJobOK 5801 8 := by
  unfold window
  decide +kernel

theorem AncSlice362 : window anchorJobs anchorJobOK 5793 16 := by
  rw [anchorJob_eq]
  exact join AncAt5793 AncAt5801

end Erdos708W1.Replay
