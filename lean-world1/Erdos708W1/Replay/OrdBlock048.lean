import Erdos708W1.Replay.OrdBlock046

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt980 : window ordinaryJobs tableJobOK 980 5 := by
  unfold window
  decide +kernel

private theorem OrdAt985 : window ordinaryJobs tableJobOK 985 5 := by
  unfold window
  decide +kernel

private theorem OrdAt990 : window ordinaryJobs tableJobOK 990 5 := by
  unfold window
  decide +kernel

private theorem OrdAt995 : window ordinaryJobs tableJobOK 995 5 := by
  unfold window
  decide +kernel

theorem OrdSlice048 : window ordinaryJobs tableJobOK 980 20 :=
  (join (join OrdAt980 OrdAt985) (join OrdAt990 OrdAt995))

end Erdos708W1.Replay
