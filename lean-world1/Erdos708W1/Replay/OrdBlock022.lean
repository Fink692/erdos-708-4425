import Erdos708W1.Replay.OrdBlock020

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt460 : window ordinaryJobs tableJobOK 460 5 := by
  unfold window
  decide +kernel

private theorem OrdAt465 : window ordinaryJobs tableJobOK 465 5 := by
  unfold window
  decide +kernel

private theorem OrdAt470 : window ordinaryJobs tableJobOK 470 5 := by
  unfold window
  decide +kernel

private theorem OrdAt475 : window ordinaryJobs tableJobOK 475 5 := by
  unfold window
  decide +kernel

theorem OrdSlice022 : window ordinaryJobs tableJobOK 460 20 :=
  (join (join OrdAt460 OrdAt465) (join OrdAt470 OrdAt475))

end Erdos708W1.Replay
