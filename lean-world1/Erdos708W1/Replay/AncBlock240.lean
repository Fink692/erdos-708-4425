import Erdos708W1.Replay.AncBlock231

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3841 : window anchorJobs fastJobOK 3841 8 := by
  unfold window
  decide +kernel

private theorem AncAt3849 : window anchorJobs fastJobOK 3849 8 := by
  unfold window
  decide +kernel

theorem AncSlice240 : window anchorJobs anchorJobOK 3841 16 := by
  rw [anchorJob_eq]
  exact join AncAt3841 AncAt3849

end Erdos708W1.Replay
