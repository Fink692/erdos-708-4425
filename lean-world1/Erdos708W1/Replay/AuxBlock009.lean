import Erdos708W1.Replay.AuxBlock008

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AuxAt18 : window extraJobs extraJobOK 18 1 := by
  unfold window
  decide +kernel

private theorem AuxAt19 : window extraJobs extraJobOK 19 1 := by
  unfold window
  decide +kernel

theorem AuxSlice009 : window extraJobs extraJobOK 18 2 :=
  (join AuxAt18 AuxAt19)

end Erdos708W1.Replay
