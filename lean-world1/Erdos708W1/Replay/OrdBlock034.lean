import Erdos708W1.Replay.OrdBlock032

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt700 : window ordinaryJobs tableJobOK 700 5 := by
  unfold window
  decide +kernel

private theorem OrdAt705 : window ordinaryJobs tableJobOK 705 5 := by
  unfold window
  decide +kernel

private theorem OrdAt710 : window ordinaryJobs tableJobOK 710 5 := by
  unfold window
  decide +kernel

private theorem OrdAt715 : window ordinaryJobs tableJobOK 715 5 := by
  unfold window
  decide +kernel

theorem OrdSlice034 : window ordinaryJobs tableJobOK 700 20 :=
  (join (join OrdAt700 OrdAt705) (join OrdAt710 OrdAt715))

end Erdos708W1.Replay
