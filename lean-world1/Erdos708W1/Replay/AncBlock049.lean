import Erdos708W1.Replay.AncBlock044

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt785 : window anchorJobs fastJobOK 785 8 := by
  unfold window
  decide +kernel

private theorem AncAt793 : window anchorJobs fastJobOK 793 8 := by
  unfold window
  decide +kernel

theorem AncSlice049 : window anchorJobs anchorJobOK 785 16 := by
  rw [anchorJob_eq]
  exact join AncAt785 AncAt793

end Erdos708W1.Replay
