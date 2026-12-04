import Erdos708W1.Replay.AncBlock036

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt657 : window anchorJobs fastJobOK 657 8 := by
  unfold window
  decide +kernel

private theorem AncAt665 : window anchorJobs fastJobOK 665 8 := by
  unfold window
  decide +kernel

theorem AncSlice041 : window anchorJobs anchorJobOK 657 16 := by
  rw [anchorJob_eq]
  exact join AncAt657 AncAt665

end Erdos708W1.Replay
