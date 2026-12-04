import Erdos708W1.Replay.OrdBlock017

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt400 : window ordinaryJobs tableJobOK 400 5 := by
  unfold window
  decide +kernel

private theorem OrdAt405 : window ordinaryJobs tableJobOK 405 5 := by
  unfold window
  decide +kernel

private theorem OrdAt410 : window ordinaryJobs tableJobOK 410 5 := by
  unfold window
  decide +kernel

private theorem OrdAt415 : window ordinaryJobs tableJobOK 415 5 := by
  unfold window
  decide +kernel

theorem OrdSlice019 : window ordinaryJobs tableJobOK 400 20 :=
  (join (join OrdAt400 OrdAt405) (join OrdAt410 OrdAt415))

end Erdos708W1.Replay
