import Erdos708W1.Replay.AuxBlock000

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AuxAt2 : window extraJobs extraJobOK 2 1 := by
  unfold window
  decide +kernel

private theorem AuxAt3 : window extraJobs extraJobOK 3 1 := by
  unfold window
  decide +kernel

theorem AuxSlice001 : window extraJobs extraJobOK 2 2 :=
  (join AuxAt2 AuxAt3)

end Erdos708W1.Replay
