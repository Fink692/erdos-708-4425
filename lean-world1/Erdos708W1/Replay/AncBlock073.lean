import Erdos708W1.Replay.AncBlock068

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1169 : window anchorJobs fastJobOK 1169 8 := by
  unfold window
  decide +kernel

private theorem AncAt1177 : window anchorJobs fastJobOK 1177 8 := by
  unfold window
  decide +kernel

theorem AncSlice073 : window anchorJobs anchorJobOK 1169 16 := by
  rw [anchorJob_eq]
  exact join AncAt1169 AncAt1177

end Erdos708W1.Replay
