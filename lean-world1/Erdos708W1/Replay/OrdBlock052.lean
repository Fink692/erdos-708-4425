import Erdos708W1.Replay.OrdBlock050

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1060 : window ordinaryJobs tableJobOK 1060 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1065 : window ordinaryJobs tableJobOK 1065 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1070 : window ordinaryJobs tableJobOK 1070 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1075 : window ordinaryJobs tableJobOK 1075 5 := by
  unfold window
  decide +kernel

theorem OrdSlice052 : window ordinaryJobs tableJobOK 1060 20 :=
  (join (join OrdAt1060 OrdAt1065) (join OrdAt1070 OrdAt1075))

end Erdos708W1.Replay
