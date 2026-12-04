import Erdos708W1.Replay.OrdBlock014

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt340 : window ordinaryJobs tableJobOK 340 5 := by
  unfold window
  decide +kernel

private theorem OrdAt345 : window ordinaryJobs tableJobOK 345 5 := by
  unfold window
  decide +kernel

private theorem OrdAt350 : window ordinaryJobs tableJobOK 350 5 := by
  unfold window
  decide +kernel

private theorem OrdAt355 : window ordinaryJobs tableJobOK 355 5 := by
  unfold window
  decide +kernel

theorem OrdSlice016 : window ordinaryJobs tableJobOK 340 20 :=
  (join (join OrdAt340 OrdAt345) (join OrdAt350 OrdAt355))

end Erdos708W1.Replay
