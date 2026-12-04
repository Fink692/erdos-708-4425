import Erdos708W1.Replay.AncBlock162

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2737 : window anchorJobs fastJobOK 2737 8 := by
  unfold window
  decide +kernel

private theorem AncAt2745 : window anchorJobs fastJobOK 2745 8 := by
  unfold window
  decide +kernel

theorem AncSlice171 : window anchorJobs anchorJobOK 2737 16 := by
  rw [anchorJob_eq]
  exact join AncAt2737 AncAt2745

end Erdos708W1.Replay
