import Erdos708W1.Replay.AncBlock107

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1857 : window anchorJobs fastJobOK 1857 8 := by
  unfold window
  decide +kernel

private theorem AncAt1865 : window anchorJobs fastJobOK 1865 8 := by
  unfold window
  decide +kernel

theorem AncSlice116 : window anchorJobs anchorJobOK 1857 16 := by
  rw [anchorJob_eq]
  exact join AncAt1857 AncAt1865

end Erdos708W1.Replay
