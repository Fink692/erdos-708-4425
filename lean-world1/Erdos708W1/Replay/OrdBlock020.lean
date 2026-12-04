import Erdos708W1.Replay.OrdBlock018

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt420 : window ordinaryJobs tableJobOK 420 5 := by
  unfold window
  decide +kernel

private theorem OrdAt425 : window ordinaryJobs tableJobOK 425 5 := by
  unfold window
  decide +kernel

private theorem OrdAt430 : window ordinaryJobs tableJobOK 430 5 := by
  unfold window
  decide +kernel

private theorem OrdAt435 : window ordinaryJobs tableJobOK 435 5 := by
  unfold window
  decide +kernel

theorem OrdSlice020 : window ordinaryJobs tableJobOK 420 20 :=
  (join (join OrdAt420 OrdAt425) (join OrdAt430 OrdAt435))

end Erdos708W1.Replay
