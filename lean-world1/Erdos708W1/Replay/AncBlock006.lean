import Erdos708W1.Replay.AncBlock003
import Erdos708W1.Replay.AnchorEvaluator

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt97 : window anchorJobs fastJobOK 97 8 := by
  unfold window
  decide +kernel

private theorem AncAt105 : window anchorJobs fastJobOK 105 8 := by
  unfold window
  decide +kernel

theorem AncSlice006 : window anchorJobs anchorJobOK 97 16 := by
  rw [anchorJob_eq]
  exact join AncAt97 AncAt105

end Erdos708W1.Replay
