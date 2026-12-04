import Erdos708W1.Replay.AncBlock101

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1761 : window anchorJobs fastJobOK 1761 8 := by
  unfold window
  decide +kernel

private theorem AncAt1769 : window anchorJobs fastJobOK 1769 8 := by
  unfold window
  decide +kernel

theorem AncSlice110 : window anchorJobs anchorJobOK 1761 16 := by
  rw [anchorJob_eq]
  exact join AncAt1761 AncAt1769

end Erdos708W1.Replay
