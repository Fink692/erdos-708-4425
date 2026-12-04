import Erdos708W1.Replay.AncBlock369

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt6049 : window anchorJobs fastJobOK 6049 8 := by
  unfold window
  decide +kernel

private theorem AncAt6057 : window anchorJobs fastJobOK 6057 8 := by
  unfold window
  decide +kernel

theorem AncSlice378 : window anchorJobs anchorJobOK 6049 16 := by
  rw [anchorJob_eq]
  exact join AncAt6049 AncAt6057

end Erdos708W1.Replay
