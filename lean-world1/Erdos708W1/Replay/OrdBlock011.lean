import Erdos708W1.Replay.OrdBlock009

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt240 : window ordinaryJobs tableJobOK 240 5 := by
  unfold window
  decide +kernel

private theorem OrdAt245 : window ordinaryJobs tableJobOK 245 5 := by
  unfold window
  decide +kernel

private theorem OrdAt250 : window ordinaryJobs tableJobOK 250 5 := by
  unfold window
  decide +kernel

private theorem OrdAt255 : window ordinaryJobs tableJobOK 255 5 := by
  unfold window
  decide +kernel

theorem OrdSlice011 : window ordinaryJobs tableJobOK 240 20 :=
  (join (join OrdAt240 OrdAt245) (join OrdAt250 OrdAt255))

end Erdos708W1.Replay
