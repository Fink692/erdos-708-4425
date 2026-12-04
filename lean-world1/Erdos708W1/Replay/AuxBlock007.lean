import Erdos708W1.Replay.AuxBlock006

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AuxAt14 : window extraJobs extraJobOK 14 1 := by
  unfold window
  decide +kernel

private theorem AuxAt15 : window extraJobs extraJobOK 15 1 := by
  unfold window
  decide +kernel

theorem AuxSlice007 : window extraJobs extraJobOK 14 2 :=
  (join AuxAt14 AuxAt15)

end Erdos708W1.Replay
