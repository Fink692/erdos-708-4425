import Erdos708W1.Replay.AncBlock050

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt881 : window anchorJobs fastJobOK 881 8 := by
  unfold window
  decide +kernel

private theorem AncAt889 : window anchorJobs fastJobOK 889 8 := by
  unfold window
  decide +kernel

theorem AncSlice055 : window anchorJobs anchorJobOK 881 16 := by
  rw [anchorJob_eq]
  exact join AncAt881 AncAt889

end Erdos708W1.Replay
