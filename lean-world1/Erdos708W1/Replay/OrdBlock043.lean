import Erdos708W1.Replay.OrdBlock041

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt880 : window ordinaryJobs tableJobOK 880 5 := by
  unfold window
  decide +kernel

private theorem OrdAt885 : window ordinaryJobs tableJobOK 885 5 := by
  unfold window
  decide +kernel

private theorem OrdAt890 : window ordinaryJobs tableJobOK 890 5 := by
  unfold window
  decide +kernel

private theorem OrdAt895 : window ordinaryJobs tableJobOK 895 5 := by
  unfold window
  decide +kernel

theorem OrdSlice043 : window ordinaryJobs tableJobOK 880 20 :=
  (join (join OrdAt880 OrdAt885) (join OrdAt890 OrdAt895))

end Erdos708W1.Replay
