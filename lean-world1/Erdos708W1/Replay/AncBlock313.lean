import Erdos708W1.Replay.AncBlock304

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5009 : window anchorJobs fastJobOK 5009 8 := by
  unfold window
  decide +kernel

private theorem AncAt5017 : window anchorJobs fastJobOK 5017 8 := by
  unfold window
  decide +kernel

theorem AncSlice313 : window anchorJobs anchorJobOK 5009 16 := by
  rw [anchorJob_eq]
  exact join AncAt5009 AncAt5017

end Erdos708W1.Replay
