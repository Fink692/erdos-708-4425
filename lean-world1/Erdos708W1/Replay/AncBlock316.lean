import Erdos708W1.Replay.AncBlock307

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5057 : window anchorJobs fastJobOK 5057 8 := by
  unfold window
  decide +kernel

private theorem AncAt5065 : window anchorJobs fastJobOK 5065 8 := by
  unfold window
  decide +kernel

theorem AncSlice316 : window anchorJobs anchorJobOK 5057 16 := by
  rw [anchorJob_eq]
  exact join AncAt5057 AncAt5065

end Erdos708W1.Replay
