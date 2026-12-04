import Erdos708W1.Replay.AncBlock226

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3761 : window anchorJobs fastJobOK 3761 8 := by
  unfold window
  decide +kernel

private theorem AncAt3769 : window anchorJobs fastJobOK 3769 8 := by
  unfold window
  decide +kernel

theorem AncSlice235 : window anchorJobs anchorJobOK 3761 16 := by
  rw [anchorJob_eq]
  exact join AncAt3761 AncAt3769

end Erdos708W1.Replay
