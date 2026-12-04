import Erdos708W1.Replay.OrdBlock023

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt520 : window ordinaryJobs tableJobOK 520 5 := by
  unfold window
  decide +kernel

private theorem OrdAt525 : window ordinaryJobs tableJobOK 525 5 := by
  unfold window
  decide +kernel

private theorem OrdAt530 : window ordinaryJobs tableJobOK 530 5 := by
  unfold window
  decide +kernel

private theorem OrdAt535 : window ordinaryJobs tableJobOK 535 5 := by
  unfold window
  decide +kernel

theorem OrdSlice025 : window ordinaryJobs tableJobOK 520 20 :=
  (join (join OrdAt520 OrdAt525) (join OrdAt530 OrdAt535))

end Erdos708W1.Replay
