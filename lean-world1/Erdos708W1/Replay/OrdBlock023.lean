import Erdos708W1.Replay.OrdBlock021

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt480 : window ordinaryJobs tableJobOK 480 5 := by
  unfold window
  decide +kernel

private theorem OrdAt485 : window ordinaryJobs tableJobOK 485 5 := by
  unfold window
  decide +kernel

private theorem OrdAt490 : window ordinaryJobs tableJobOK 490 5 := by
  unfold window
  decide +kernel

private theorem OrdAt495 : window ordinaryJobs tableJobOK 495 5 := by
  unfold window
  decide +kernel

theorem OrdSlice023 : window ordinaryJobs tableJobOK 480 20 :=
  (join (join OrdAt480 OrdAt485) (join OrdAt490 OrdAt495))

end Erdos708W1.Replay
