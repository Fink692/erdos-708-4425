import Erdos708W1.Replay.Ranges

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AuxAt0 : window extraJobs extraJobOK 0 1 := by
  unfold window
  decide +kernel

private theorem AuxAt1 : window extraJobs extraJobOK 1 1 := by
  unfold window
  decide +kernel

theorem AuxSlice000 : window extraJobs extraJobOK 0 2 :=
  (join AuxAt0 AuxAt1)

end Erdos708W1.Replay
