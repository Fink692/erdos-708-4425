import Erdos708W1.Replay.AuxBlock001

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AuxAt4 : window extraJobs extraJobOK 4 1 := by
  unfold window
  decide +kernel

private theorem AuxAt5 : window extraJobs extraJobOK 5 1 := by
  unfold window
  decide +kernel

theorem AuxSlice002 : window extraJobs extraJobOK 4 2 :=
  (join AuxAt4 AuxAt5)

end Erdos708W1.Replay
