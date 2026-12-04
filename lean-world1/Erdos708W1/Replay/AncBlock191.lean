import Erdos708W1.Replay.AncBlock182

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3057 : window anchorJobs fastJobOK 3057 8 := by
  unfold window
  decide +kernel

private theorem AncAt3065 : window anchorJobs fastJobOK 3065 8 := by
  unfold window
  decide +kernel

theorem AncSlice191 : window anchorJobs anchorJobOK 3057 16 := by
  rw [anchorJob_eq]
  exact join AncAt3057 AncAt3065

end Erdos708W1.Replay
