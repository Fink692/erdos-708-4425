import Erdos708W1.Replay.AncBlock079

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1409 : window anchorJobs fastJobOK 1409 8 := by
  unfold window
  decide +kernel

private theorem AncAt1417 : window anchorJobs fastJobOK 1417 8 := by
  unfold window
  decide +kernel

theorem AncSlice088 : window anchorJobs anchorJobOK 1409 16 := by
  rw [anchorJob_eq]
  exact join AncAt1409 AncAt1417

end Erdos708W1.Replay
