import Erdos708W1.Replay.AuxBlock009

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AuxAt20 : window extraJobs extraJobOK 20 1 := by
  unfold window
  decide +kernel

private theorem AuxAt21 : window extraJobs extraJobOK 21 1 := by
  unfold window
  decide +kernel

theorem AuxSlice010 : window extraJobs extraJobOK 20 2 :=
  (join AuxAt20 AuxAt21)

end Erdos708W1.Replay
