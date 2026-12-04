import Erdos708W1.Replay.AncBlock004
import Erdos708W1.Replay.AnchorEvaluator

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt113 : window anchorJobs fastJobOK 113 8 := by
  unfold window
  decide +kernel

private theorem AncAt121 : window anchorJobs fastJobOK 121 8 := by
  unfold window
  decide +kernel

theorem AncSlice007 : window anchorJobs anchorJobOK 113 16 := by
  rw [anchorJob_eq]
  exact join AncAt113 AncAt121

end Erdos708W1.Replay
