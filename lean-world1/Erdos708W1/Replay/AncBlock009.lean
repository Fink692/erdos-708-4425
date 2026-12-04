import Erdos708W1.Replay.AncBlock003
import Erdos708W1.Replay.AnchorEvaluator

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt145 : window anchorJobs fastJobOK 145 8 := by
  unfold window
  decide +kernel

private theorem AncAt153 : window anchorJobs fastJobOK 153 8 := by
  unfold window
  decide +kernel

theorem AncSlice009 : window anchorJobs anchorJobOK 145 16 := by
  rw [anchorJob_eq]
  exact join AncAt145 AncAt153

end Erdos708W1.Replay
