import Erdos708W1.Replay.OrdBlock049

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1040 : window ordinaryJobs tableJobOK 1040 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1045 : window ordinaryJobs tableJobOK 1045 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1050 : window ordinaryJobs tableJobOK 1050 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1055 : window ordinaryJobs tableJobOK 1055 5 := by
  unfold window
  decide +kernel

theorem OrdSlice051 : window ordinaryJobs tableJobOK 1040 20 :=
  (join (join OrdAt1040 OrdAt1045) (join OrdAt1050 OrdAt1055))

end Erdos708W1.Replay
