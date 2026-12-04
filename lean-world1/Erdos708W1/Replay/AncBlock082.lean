import Erdos708W1.Replay.AncBlock073

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1313 : window anchorJobs fastJobOK 1313 8 := by
  unfold window
  decide +kernel

private theorem AncAt1321 : window anchorJobs fastJobOK 1321 8 := by
  unfold window
  decide +kernel

theorem AncSlice082 : window anchorJobs anchorJobOK 1313 16 := by
  rw [anchorJob_eq]
  exact join AncAt1313 AncAt1321

end Erdos708W1.Replay
