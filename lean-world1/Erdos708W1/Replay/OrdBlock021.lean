import Erdos708W1.Replay.OrdBlock019

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt440 : window ordinaryJobs tableJobOK 440 5 := by
  unfold window
  decide +kernel

private theorem OrdAt445 : window ordinaryJobs tableJobOK 445 5 := by
  unfold window
  decide +kernel

private theorem OrdAt450 : window ordinaryJobs tableJobOK 450 5 := by
  unfold window
  decide +kernel

private theorem OrdAt455 : window ordinaryJobs tableJobOK 455 5 := by
  unfold window
  decide +kernel

theorem OrdSlice021 : window ordinaryJobs tableJobOK 440 20 :=
  (join (join OrdAt440 OrdAt445) (join OrdAt450 OrdAt455))

end Erdos708W1.Replay
