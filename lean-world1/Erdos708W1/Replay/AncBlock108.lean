import Erdos708W1.Replay.AncBlock099

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1729 : window anchorJobs fastJobOK 1729 8 := by
  unfold window
  decide +kernel

private theorem AncAt1737 : window anchorJobs fastJobOK 1737 8 := by
  unfold window
  decide +kernel

theorem AncSlice108 : window anchorJobs anchorJobOK 1729 16 := by
  rw [anchorJob_eq]
  exact join AncAt1729 AncAt1737

end Erdos708W1.Replay
