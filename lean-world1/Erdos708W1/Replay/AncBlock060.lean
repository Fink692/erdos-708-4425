import Erdos708W1.Replay.AncBlock055

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt961 : window anchorJobs fastJobOK 961 8 := by
  unfold window
  decide +kernel

private theorem AncAt969 : window anchorJobs fastJobOK 969 8 := by
  unfold window
  decide +kernel

theorem AncSlice060 : window anchorJobs anchorJobOK 961 16 := by
  rw [anchorJob_eq]
  exact join AncAt961 AncAt969

end Erdos708W1.Replay
