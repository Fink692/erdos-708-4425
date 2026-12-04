import Erdos708W1.Replay.AuxBlock014

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AuxAt30 : window extraJobs extraJobOK 30 1 := by
  unfold window
  decide +kernel

private theorem AuxAt31 : window extraJobs extraJobOK 31 1 := by
  unfold window
  decide +kernel

theorem AuxSlice015 : window extraJobs extraJobOK 30 2 :=
  (join AuxAt30 AuxAt31)

end Erdos708W1.Replay
