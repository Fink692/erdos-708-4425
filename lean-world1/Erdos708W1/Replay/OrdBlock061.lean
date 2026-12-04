import Erdos708W1.Replay.OrdBlock059

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1240 : window ordinaryJobs tableJobOK 1240 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1245 : window ordinaryJobs tableJobOK 1245 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1250 : window ordinaryJobs tableJobOK 1250 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1255 : window ordinaryJobs tableJobOK 1255 5 := by
  unfold window
  decide +kernel

theorem OrdSlice061 : window ordinaryJobs tableJobOK 1240 20 :=
  (join (join OrdAt1240 OrdAt1245) (join OrdAt1250 OrdAt1255))

end Erdos708W1.Replay
