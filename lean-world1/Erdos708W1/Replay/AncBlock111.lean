import Erdos708W1.Replay.AncBlock102

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1777 : window anchorJobs fastJobOK 1777 8 := by
  unfold window
  decide +kernel

private theorem AncAt1785 : window anchorJobs fastJobOK 1785 8 := by
  unfold window
  decide +kernel

theorem AncSlice111 : window anchorJobs anchorJobOK 1777 16 := by
  rw [anchorJob_eq]
  exact join AncAt1777 AncAt1785

end Erdos708W1.Replay
