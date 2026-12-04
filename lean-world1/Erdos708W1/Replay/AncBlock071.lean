import Erdos708W1.Replay.AncBlock066

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1137 : window anchorJobs fastJobOK 1137 8 := by
  unfold window
  decide +kernel

private theorem AncAt1145 : window anchorJobs fastJobOK 1145 8 := by
  unfold window
  decide +kernel

theorem AncSlice071 : window anchorJobs anchorJobOK 1137 16 := by
  rw [anchorJob_eq]
  exact join AncAt1137 AncAt1145

end Erdos708W1.Replay
