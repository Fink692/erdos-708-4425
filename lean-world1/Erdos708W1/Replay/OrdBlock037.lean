import Erdos708W1.Replay.OrdBlock035

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt760 : window ordinaryJobs tableJobOK 760 5 := by
  unfold window
  decide +kernel

private theorem OrdAt765 : window ordinaryJobs tableJobOK 765 5 := by
  unfold window
  decide +kernel

private theorem OrdAt770 : window ordinaryJobs tableJobOK 770 5 := by
  unfold window
  decide +kernel

private theorem OrdAt775 : window ordinaryJobs tableJobOK 775 5 := by
  unfold window
  decide +kernel

theorem OrdSlice037 : window ordinaryJobs tableJobOK 760 20 :=
  (join (join OrdAt760 OrdAt765) (join OrdAt770 OrdAt775))

end Erdos708W1.Replay
