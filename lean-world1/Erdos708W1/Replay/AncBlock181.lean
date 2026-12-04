import Erdos708W1.Replay.AncBlock172

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2897 : window anchorJobs fastJobOK 2897 8 := by
  unfold window
  decide +kernel

private theorem AncAt2905 : window anchorJobs fastJobOK 2905 8 := by
  unfold window
  decide +kernel

theorem AncSlice181 : window anchorJobs anchorJobOK 2897 16 := by
  rw [anchorJob_eq]
  exact join AncAt2897 AncAt2905

end Erdos708W1.Replay
