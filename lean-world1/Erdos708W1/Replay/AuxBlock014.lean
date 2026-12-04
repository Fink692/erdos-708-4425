import Erdos708W1.Replay.AuxBlock013

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AuxAt28 : window extraJobs extraJobOK 28 1 := by
  unfold window
  decide +kernel

private theorem AuxAt29 : window extraJobs extraJobOK 29 1 := by
  unfold window
  decide +kernel

theorem AuxSlice014 : window extraJobs extraJobOK 28 2 :=
  (join AuxAt28 AuxAt29)

end Erdos708W1.Replay
