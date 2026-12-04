import Erdos708W1.Replay.OrdBlock022

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt500 : window ordinaryJobs tableJobOK 500 5 := by
  unfold window
  decide +kernel

private theorem OrdAt505 : window ordinaryJobs tableJobOK 505 5 := by
  unfold window
  decide +kernel

private theorem OrdAt510 : window ordinaryJobs tableJobOK 510 5 := by
  unfold window
  decide +kernel

private theorem OrdAt515 : window ordinaryJobs tableJobOK 515 5 := by
  unfold window
  decide +kernel

theorem OrdSlice024 : window ordinaryJobs tableJobOK 500 20 :=
  (join (join OrdAt500 OrdAt505) (join OrdAt510 OrdAt515))

end Erdos708W1.Replay
