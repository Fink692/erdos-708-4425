import Erdos708W1.Replay.AuxBlock005

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AuxAt12 : window extraJobs extraJobOK 12 1 := by
  unfold window
  decide +kernel

private theorem AuxAt13 : window extraJobs extraJobOK 13 1 := by
  unfold window
  decide +kernel

theorem AuxSlice006 : window extraJobs extraJobOK 12 2 :=
  (join AuxAt12 AuxAt13)

end Erdos708W1.Replay
