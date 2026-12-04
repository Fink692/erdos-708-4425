import Erdos708W1.Replay.AncBlock139

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2369 : window anchorJobs fastJobOK 2369 8 := by
  unfold window
  decide +kernel

private theorem AncAt2377 : window anchorJobs fastJobOK 2377 8 := by
  unfold window
  decide +kernel

theorem AncSlice148 : window anchorJobs anchorJobOK 2369 16 := by
  rw [anchorJob_eq]
  exact join AncAt2369 AncAt2377

end Erdos708W1.Replay
