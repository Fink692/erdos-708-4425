import Erdos708W1.Replay.AncBlock005
import Erdos708W1.Replay.AnchorEvaluator

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt129 : window anchorJobs fastJobOK 129 8 := by
  unfold window
  decide +kernel

private theorem AncAt137 : window anchorJobs fastJobOK 137 8 := by
  unfold window
  decide +kernel

theorem AncSlice008 : window anchorJobs anchorJobOK 129 16 := by
  rw [anchorJob_eq]
  exact join AncAt129 AncAt137

end Erdos708W1.Replay
