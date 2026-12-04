import Erdos708W1.Replay.OrdBlock031

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt680 : window ordinaryJobs tableJobOK 680 5 := by
  unfold window
  decide +kernel

private theorem OrdAt685 : window ordinaryJobs tableJobOK 685 5 := by
  unfold window
  decide +kernel

private theorem OrdAt690 : window ordinaryJobs tableJobOK 690 5 := by
  unfold window
  decide +kernel

private theorem OrdAt695 : window ordinaryJobs tableJobOK 695 5 := by
  unfold window
  decide +kernel

theorem OrdSlice033 : window ordinaryJobs tableJobOK 680 20 :=
  (join (join OrdAt680 OrdAt685) (join OrdAt690 OrdAt695))

end Erdos708W1.Replay
