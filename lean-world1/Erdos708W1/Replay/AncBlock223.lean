import Erdos708W1.Replay.AncBlock214

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3569 : window anchorJobs fastJobOK 3569 8 := by
  unfold window
  decide +kernel

private theorem AncAt3577 : window anchorJobs fastJobOK 3577 8 := by
  unfold window
  decide +kernel

theorem AncSlice223 : window anchorJobs anchorJobOK 3569 16 := by
  rw [anchorJob_eq]
  exact join AncAt3569 AncAt3577

end Erdos708W1.Replay
