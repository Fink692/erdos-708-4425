import Erdos708W1.Replay.AncBlock112

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1937 : window anchorJobs fastJobOK 1937 8 := by
  unfold window
  decide +kernel

private theorem AncAt1945 : window anchorJobs fastJobOK 1945 8 := by
  unfold window
  decide +kernel

theorem AncSlice121 : window anchorJobs anchorJobOK 1937 16 := by
  rw [anchorJob_eq]
  exact join AncAt1937 AncAt1945

end Erdos708W1.Replay
