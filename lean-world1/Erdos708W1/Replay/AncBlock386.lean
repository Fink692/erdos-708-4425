import Erdos708W1.Replay.AncBlock377

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt6177 : window anchorJobs fastJobOK 6177 2 := by
  unfold window
  decide +kernel

theorem AncSlice386 : window anchorJobs anchorJobOK 6177 2 := by
  rw [anchorJob_eq]
  exact AncAt6177

end Erdos708W1.Replay
