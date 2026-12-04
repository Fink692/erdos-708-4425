import Erdos708W1.Replay.AuxBlock011

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AuxAt24 : window extraJobs extraJobOK 24 1 := by
  unfold window
  decide +kernel

private theorem AuxAt25 : window extraJobs extraJobOK 25 1 := by
  unfold window
  decide +kernel

theorem AuxSlice012 : window extraJobs extraJobOK 24 2 :=
  (join AuxAt24 AuxAt25)

end Erdos708W1.Replay
