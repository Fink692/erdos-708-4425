import Erdos708W1.Replay.AncBlock375

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt6145 : window anchorJobs fastJobOK 6145 8 := by
  unfold window
  decide +kernel

private theorem AncAt6153 : window anchorJobs fastJobOK 6153 8 := by
  unfold window
  decide +kernel

theorem AncSlice384 : window anchorJobs anchorJobOK 6145 16 := by
  rw [anchorJob_eq]
  exact join AncAt6145 AncAt6153

end Erdos708W1.Replay
