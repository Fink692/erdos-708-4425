import Erdos708W1.Replay.AncBlock136

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2321 : window anchorJobs fastJobOK 2321 8 := by
  unfold window
  decide +kernel

private theorem AncAt2329 : window anchorJobs fastJobOK 2329 8 := by
  unfold window
  decide +kernel

theorem AncSlice145 : window anchorJobs anchorJobOK 2321 16 := by
  rw [anchorJob_eq]
  exact join AncAt2321 AncAt2329

end Erdos708W1.Replay
