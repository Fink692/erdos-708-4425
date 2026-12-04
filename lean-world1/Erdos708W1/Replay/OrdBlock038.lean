import Erdos708W1.Replay.OrdBlock036

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt780 : window ordinaryJobs tableJobOK 780 5 := by
  unfold window
  decide +kernel

private theorem OrdAt785 : window ordinaryJobs tableJobOK 785 5 := by
  unfold window
  decide +kernel

private theorem OrdAt790 : window ordinaryJobs tableJobOK 790 5 := by
  unfold window
  decide +kernel

private theorem OrdAt795 : window ordinaryJobs tableJobOK 795 5 := by
  unfold window
  decide +kernel

theorem OrdSlice038 : window ordinaryJobs tableJobOK 780 20 :=
  (join (join OrdAt780 OrdAt785) (join OrdAt790 OrdAt795))

end Erdos708W1.Replay
