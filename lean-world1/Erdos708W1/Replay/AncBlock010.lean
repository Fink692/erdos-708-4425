import Erdos708W1.Replay.AncBlock004
import Erdos708W1.Replay.AnchorEvaluator

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt161 : window anchorJobs fastJobOK 161 8 := by
  unfold window
  decide +kernel

private theorem AncAt169 : window anchorJobs fastJobOK 169 8 := by
  unfold window
  decide +kernel

theorem AncSlice010 : window anchorJobs anchorJobOK 161 16 := by
  rw [anchorJob_eq]
  exact join AncAt161 AncAt169

end Erdos708W1.Replay
