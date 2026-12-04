import Erdos708W1.Replay.AncBlock313

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5153 : window anchorJobs fastJobOK 5153 8 := by
  unfold window
  decide +kernel

private theorem AncAt5161 : window anchorJobs fastJobOK 5161 8 := by
  unfold window
  decide +kernel

theorem AncSlice322 : window anchorJobs anchorJobOK 5153 16 := by
  rw [anchorJob_eq]
  exact join AncAt5153 AncAt5161

end Erdos708W1.Replay
