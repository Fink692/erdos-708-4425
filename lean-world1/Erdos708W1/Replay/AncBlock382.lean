import Erdos708W1.Replay.AncBlock373

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt6113 : window anchorJobs fastJobOK 6113 8 := by
  unfold window
  decide +kernel

private theorem AncAt6121 : window anchorJobs fastJobOK 6121 8 := by
  unfold window
  decide +kernel

theorem AncSlice382 : window anchorJobs anchorJobOK 6113 16 := by
  rw [anchorJob_eq]
  exact join AncAt6113 AncAt6121

end Erdos708W1.Replay
