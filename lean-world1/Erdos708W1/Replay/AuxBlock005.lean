import Erdos708W1.Replay.AuxBlock004

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AuxAt10 : window extraJobs extraJobOK 10 1 := by
  unfold window
  decide +kernel

private theorem AuxAt11 : window extraJobs extraJobOK 11 1 := by
  unfold window
  decide +kernel

theorem AuxSlice005 : window extraJobs extraJobOK 10 2 :=
  (join AuxAt10 AuxAt11)

end Erdos708W1.Replay
