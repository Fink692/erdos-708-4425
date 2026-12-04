import Erdos708W1.Replay.AuxBlock010

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AuxAt22 : window extraJobs extraJobOK 22 1 := by
  unfold window
  decide +kernel

private theorem AuxAt23 : window extraJobs extraJobOK 23 1 := by
  unfold window
  decide +kernel

theorem AuxSlice011 : window extraJobs extraJobOK 22 2 :=
  (join AuxAt22 AuxAt23)

end Erdos708W1.Replay
