import Erdos708W1.Replay.AncBlock352

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt5777 : window anchorJobs fastJobOK 5777 8 := by
  unfold window
  decide +kernel

private theorem AncAt5785 : window anchorJobs fastJobOK 5785 8 := by
  unfold window
  decide +kernel

theorem AncSlice361 : window anchorJobs anchorJobOK 5777 16 := by
  rw [anchorJob_eq]
  exact join AncAt5777 AncAt5785

end Erdos708W1.Replay
