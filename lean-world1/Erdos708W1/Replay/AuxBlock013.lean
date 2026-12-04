import Erdos708W1.Replay.AuxBlock012

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AuxAt26 : window extraJobs extraJobOK 26 1 := by
  unfold window
  decide +kernel

private theorem AuxAt27 : window extraJobs extraJobOK 27 1 := by
  unfold window
  decide +kernel

theorem AuxSlice013 : window extraJobs extraJobOK 26 2 :=
  (join AuxAt26 AuxAt27)

end Erdos708W1.Replay
