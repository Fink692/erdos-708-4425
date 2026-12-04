import Erdos708W1.Replay.AncBlock232

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt3857 : window anchorJobs fastJobOK 3857 8 := by
  unfold window
  decide +kernel

private theorem AncAt3865 : window anchorJobs fastJobOK 3865 8 := by
  unfold window
  decide +kernel

theorem AncSlice241 : window anchorJobs anchorJobOK 3857 16 := by
  rw [anchorJob_eq]
  exact join AncAt3857 AncAt3865

end Erdos708W1.Replay
