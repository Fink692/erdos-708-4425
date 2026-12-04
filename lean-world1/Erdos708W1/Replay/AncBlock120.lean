import Erdos708W1.Replay.AncBlock111

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1921 : window anchorJobs fastJobOK 1921 8 := by
  unfold window
  decide +kernel

private theorem AncAt1929 : window anchorJobs fastJobOK 1929 8 := by
  unfold window
  decide +kernel

theorem AncSlice120 : window anchorJobs anchorJobOK 1921 16 := by
  rw [anchorJob_eq]
  exact join AncAt1921 AncAt1929

end Erdos708W1.Replay
