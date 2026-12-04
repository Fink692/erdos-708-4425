import Erdos708W1.Replay.OrdBlock052

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1100 : window ordinaryJobs tableJobOK 1100 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1105 : window ordinaryJobs tableJobOK 1105 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1110 : window ordinaryJobs tableJobOK 1110 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1115 : window ordinaryJobs tableJobOK 1115 5 := by
  unfold window
  decide +kernel

theorem OrdSlice054 : window ordinaryJobs tableJobOK 1100 20 :=
  (join (join OrdAt1100 OrdAt1105) (join OrdAt1110 OrdAt1115))

end Erdos708W1.Replay
