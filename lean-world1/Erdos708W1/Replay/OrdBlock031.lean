import Erdos708W1.Replay.OrdBlock029

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt640 : window ordinaryJobs tableJobOK 640 5 := by
  unfold window
  decide +kernel

private theorem OrdAt645 : window ordinaryJobs tableJobOK 645 5 := by
  unfold window
  decide +kernel

private theorem OrdAt650 : window ordinaryJobs tableJobOK 650 5 := by
  unfold window
  decide +kernel

private theorem OrdAt655 : window ordinaryJobs tableJobOK 655 5 := by
  unfold window
  decide +kernel

theorem OrdSlice031 : window ordinaryJobs tableJobOK 640 20 :=
  (join (join OrdAt640 OrdAt645) (join OrdAt650 OrdAt655))

end Erdos708W1.Replay
