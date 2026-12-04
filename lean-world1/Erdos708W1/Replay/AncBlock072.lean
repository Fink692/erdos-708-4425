import Erdos708W1.Replay.AncBlock067

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt1153 : window anchorJobs fastJobOK 1153 8 := by
  unfold window
  decide +kernel

private theorem AncAt1161 : window anchorJobs fastJobOK 1161 8 := by
  unfold window
  decide +kernel

theorem AncSlice072 : window anchorJobs anchorJobOK 1153 16 := by
  rw [anchorJob_eq]
  exact join AncAt1153 AncAt1161

end Erdos708W1.Replay
