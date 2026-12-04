import Erdos708W1.Replay.OrdBlock073

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1520 : window ordinaryJobs tableJobOK 1520 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1525 : window ordinaryJobs tableJobOK 1525 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1530 : window ordinaryJobs tableJobOK 1530 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1535 : window ordinaryJobs tableJobOK 1535 5 := by
  unfold window
  decide +kernel

theorem OrdSlice075 : window ordinaryJobs tableJobOK 1520 20 :=
  (join (join OrdAt1520 OrdAt1525) (join OrdAt1530 OrdAt1535))

end Erdos708W1.Replay
