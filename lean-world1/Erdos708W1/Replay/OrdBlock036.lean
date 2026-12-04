import Erdos708W1.Replay.OrdBlock034

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt740 : window ordinaryJobs tableJobOK 740 5 := by
  unfold window
  decide +kernel

private theorem OrdAt745 : window ordinaryJobs tableJobOK 745 5 := by
  unfold window
  decide +kernel

private theorem OrdAt750 : window ordinaryJobs tableJobOK 750 5 := by
  unfold window
  decide +kernel

private theorem OrdAt755 : window ordinaryJobs tableJobOK 755 5 := by
  unfold window
  decide +kernel

theorem OrdSlice036 : window ordinaryJobs tableJobOK 740 20 :=
  (join (join OrdAt740 OrdAt745) (join OrdAt750 OrdAt755))

end Erdos708W1.Replay
