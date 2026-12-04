import Erdos708W1.Replay.AncBlock043

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt769 : window anchorJobs fastJobOK 769 8 := by
  unfold window
  decide +kernel

private theorem AncAt777 : window anchorJobs fastJobOK 777 8 := by
  unfold window
  decide +kernel

theorem AncSlice048 : window anchorJobs anchorJobOK 769 16 := by
  rw [anchorJob_eq]
  exact join AncAt769 AncAt777

end Erdos708W1.Replay
