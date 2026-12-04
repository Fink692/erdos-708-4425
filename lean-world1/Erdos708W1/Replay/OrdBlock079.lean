import Erdos708W1.Replay.OrdBlock077

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1600 : window ordinaryJobs tableJobOK 1600 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1605 : window ordinaryJobs tableJobOK 1605 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1610 : window ordinaryJobs tableJobOK 1610 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1615 : window ordinaryJobs tableJobOK 1615 5 := by
  unfold window
  decide +kernel

theorem OrdSlice079 : window ordinaryJobs tableJobOK 1600 20 :=
  (join (join OrdAt1600 OrdAt1605) (join OrdAt1610 OrdAt1615))

end Erdos708W1.Replay
