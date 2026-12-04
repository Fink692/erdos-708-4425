import Erdos708W1.Replay.AncBlock179

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3009 : window anchorJobs fastJobOK 3009 8 := by
  unfold window
  decide +kernel

private theorem AncAt3017 : window anchorJobs fastJobOK 3017 8 := by
  unfold window
  decide +kernel

theorem AncSlice188 : window anchorJobs anchorJobOK 3009 16 := by
  rw [anchorJob_eq]
  exact join AncAt3009 AncAt3017

end Erdos708W1.Replay
