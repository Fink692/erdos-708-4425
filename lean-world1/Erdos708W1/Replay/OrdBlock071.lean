import Erdos708W1.Replay.OrdBlock069

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1440 : window ordinaryJobs tableJobOK 1440 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1445 : window ordinaryJobs tableJobOK 1445 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1450 : window ordinaryJobs tableJobOK 1450 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1455 : window ordinaryJobs tableJobOK 1455 5 := by
  unfold window
  decide +kernel

theorem OrdSlice071 : window ordinaryJobs tableJobOK 1440 20 :=
  (join (join OrdAt1440 OrdAt1445) (join OrdAt1450 OrdAt1455))

end Erdos708W1.Replay
