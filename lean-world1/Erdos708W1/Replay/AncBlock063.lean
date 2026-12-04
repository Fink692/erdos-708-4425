import Erdos708W1.Replay.AncBlock058

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1009 : window anchorJobs fastJobOK 1009 8 := by
  unfold window
  decide +kernel

private theorem AncAt1017 : window anchorJobs fastJobOK 1017 8 := by
  unfold window
  decide +kernel

theorem AncSlice063 : window anchorJobs anchorJobOK 1009 16 := by
  rw [anchorJob_eq]
  exact join AncAt1009 AncAt1017

end Erdos708W1.Replay
