import Erdos708W1.Replay.OrdBlock025

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt560 : window ordinaryJobs tableJobOK 560 5 := by
  unfold window
  decide +kernel

private theorem OrdAt565 : window ordinaryJobs tableJobOK 565 5 := by
  unfold window
  decide +kernel

private theorem OrdAt570 : window ordinaryJobs tableJobOK 570 5 := by
  unfold window
  decide +kernel

private theorem OrdAt575 : window ordinaryJobs tableJobOK 575 5 := by
  unfold window
  decide +kernel

theorem OrdSlice027 : window ordinaryJobs tableJobOK 560 20 :=
  (join (join OrdAt560 OrdAt565) (join OrdAt570 OrdAt575))

end Erdos708W1.Replay
