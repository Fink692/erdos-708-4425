import Erdos708W1.Replay.OrdBlock053

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1120 : window ordinaryJobs tableJobOK 1120 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1125 : window ordinaryJobs tableJobOK 1125 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1130 : window ordinaryJobs tableJobOK 1130 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1135 : window ordinaryJobs tableJobOK 1135 5 := by
  unfold window
  decide +kernel

theorem OrdSlice055 : window ordinaryJobs tableJobOK 1120 20 :=
  (join (join OrdAt1120 OrdAt1125) (join OrdAt1130 OrdAt1135))

end Erdos708W1.Replay
