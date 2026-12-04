import Erdos708W1.Replay.AuxBlock007

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AuxAt16 : window extraJobs extraJobOK 16 1 := by
  unfold window
  decide +kernel

private theorem AuxAt17 : window extraJobs extraJobOK 17 1 := by
  unfold window
  decide +kernel

theorem AuxSlice008 : window extraJobs extraJobOK 16 2 :=
  (join AuxAt16 AuxAt17)

end Erdos708W1.Replay
