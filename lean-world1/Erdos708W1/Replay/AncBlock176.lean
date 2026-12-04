import Erdos708W1.Replay.AncBlock167

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt2817 : window anchorJobs fastJobOK 2817 8 := by
  unfold window
  decide +kernel

private theorem AncAt2825 : window anchorJobs fastJobOK 2825 8 := by
  unfold window
  decide +kernel

theorem AncSlice176 : window anchorJobs anchorJobOK 2817 16 := by
  rw [anchorJob_eq]
  exact join AncAt2817 AncAt2825

end Erdos708W1.Replay
