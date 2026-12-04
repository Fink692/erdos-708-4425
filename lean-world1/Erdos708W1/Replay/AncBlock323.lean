import Erdos708W1.Replay.AncBlock314

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5169 : window anchorJobs fastJobOK 5169 8 := by
  unfold window
  decide +kernel

private theorem AncAt5177 : window anchorJobs fastJobOK 5177 8 := by
  unfold window
  decide +kernel

theorem AncSlice323 : window anchorJobs anchorJobOK 5169 16 := by
  rw [anchorJob_eq]
  exact join AncAt5169 AncAt5177

end Erdos708W1.Replay
