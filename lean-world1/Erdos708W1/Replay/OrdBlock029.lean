import Erdos708W1.Replay.OrdBlock027

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt600 : window ordinaryJobs tableJobOK 600 5 := by
  unfold window
  decide +kernel

private theorem OrdAt605 : window ordinaryJobs tableJobOK 605 5 := by
  unfold window
  decide +kernel

private theorem OrdAt610 : window ordinaryJobs tableJobOK 610 5 := by
  unfold window
  decide +kernel

private theorem OrdAt615 : window ordinaryJobs tableJobOK 615 5 := by
  unfold window
  decide +kernel

theorem OrdSlice029 : window ordinaryJobs tableJobOK 600 20 :=
  (join (join OrdAt600 OrdAt605) (join OrdAt610 OrdAt615))

end Erdos708W1.Replay
