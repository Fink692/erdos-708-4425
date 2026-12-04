import Erdos708W1.Replay.OrdBlock058

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1220 : window ordinaryJobs tableJobOK 1220 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1225 : window ordinaryJobs tableJobOK 1225 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1230 : window ordinaryJobs tableJobOK 1230 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1235 : window ordinaryJobs tableJobOK 1235 5 := by
  unfold window
  decide +kernel

theorem OrdSlice060 : window ordinaryJobs tableJobOK 1220 20 :=
  (join (join OrdAt1220 OrdAt1225) (join OrdAt1230 OrdAt1235))

end Erdos708W1.Replay
