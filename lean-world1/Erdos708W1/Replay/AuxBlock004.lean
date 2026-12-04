import Erdos708W1.Replay.AuxBlock003

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AuxAt8 : window extraJobs extraJobOK 8 1 := by
  unfold window
  decide +kernel

private theorem AuxAt9 : window extraJobs extraJobOK 9 1 := by
  unfold window
  decide +kernel

theorem AuxSlice004 : window extraJobs extraJobOK 8 2 :=
  (join AuxAt8 AuxAt9)

end Erdos708W1.Replay
