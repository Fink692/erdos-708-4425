import Erdos708W1.Replay.AncBlock052

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt913 : window anchorJobs fastJobOK 913 8 := by
  unfold window
  decide +kernel

private theorem AncAt921 : window anchorJobs fastJobOK 921 8 := by
  unfold window
  decide +kernel

theorem AncSlice057 : window anchorJobs anchorJobOK 913 16 := by
  rw [anchorJob_eq]
  exact join AncAt913 AncAt921

end Erdos708W1.Replay
