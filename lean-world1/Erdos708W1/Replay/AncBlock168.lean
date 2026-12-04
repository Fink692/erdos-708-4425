import Erdos708W1.Replay.AncBlock159

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2689 : window anchorJobs fastJobOK 2689 8 := by
  unfold window
  decide +kernel

private theorem AncAt2697 : window anchorJobs fastJobOK 2697 8 := by
  unfold window
  decide +kernel

theorem AncSlice168 : window anchorJobs anchorJobOK 2689 16 := by
  rw [anchorJob_eq]
  exact join AncAt2689 AncAt2697

end Erdos708W1.Replay
