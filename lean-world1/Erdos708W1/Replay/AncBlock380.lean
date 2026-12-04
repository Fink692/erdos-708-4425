import Erdos708W1.Replay.AncBlock371

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt6081 : window anchorJobs fastJobOK 6081 8 := by
  unfold window
  decide +kernel

private theorem AncAt6089 : window anchorJobs fastJobOK 6089 8 := by
  unfold window
  decide +kernel

theorem AncSlice380 : window anchorJobs anchorJobOK 6081 16 := by
  rw [anchorJob_eq]
  exact join AncAt6081 AncAt6089

end Erdos708W1.Replay
