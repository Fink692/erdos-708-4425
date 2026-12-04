import Erdos708W1.Replay.AuxBlock002

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AuxAt6 : window extraJobs extraJobOK 6 1 := by
  unfold window
  decide +kernel

private theorem AuxAt7 : window extraJobs extraJobOK 7 1 := by
  unfold window
  decide +kernel

theorem AuxSlice003 : window extraJobs extraJobOK 6 2 :=
  (join AuxAt6 AuxAt7)

end Erdos708W1.Replay
