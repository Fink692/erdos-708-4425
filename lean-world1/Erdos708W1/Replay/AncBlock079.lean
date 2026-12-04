import Erdos708W1.Replay.AncBlock070

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1265 : window anchorJobs fastJobOK 1265 8 := by
  unfold window
  decide +kernel

private theorem AncAt1273 : window anchorJobs fastJobOK 1273 8 := by
  unfold window
  decide +kernel

theorem AncSlice079 : window anchorJobs anchorJobOK 1265 16 := by
  rw [anchorJob_eq]
  exact join AncAt1265 AncAt1273

end Erdos708W1.Replay
