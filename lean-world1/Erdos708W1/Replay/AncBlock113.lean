import Erdos708W1.Replay.AncBlock104

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1809 : window anchorJobs fastJobOK 1809 8 := by
  unfold window
  decide +kernel

private theorem AncAt1817 : window anchorJobs fastJobOK 1817 8 := by
  unfold window
  decide +kernel

theorem AncSlice113 : window anchorJobs anchorJobOK 1809 16 := by
  rw [anchorJob_eq]
  exact join AncAt1809 AncAt1817

end Erdos708W1.Replay
