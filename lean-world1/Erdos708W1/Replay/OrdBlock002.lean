import Erdos708W1.Replay.OrdBlock000

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt60 : window ordinaryJobs tableJobOK 60 5 := by
  unfold window
  decide +kernel

private theorem OrdAt65 : window ordinaryJobs tableJobOK 65 5 := by
  unfold window
  decide +kernel

private theorem OrdAt70 : window ordinaryJobs tableJobOK 70 5 := by
  unfold window
  decide +kernel

private theorem OrdAt75 : window ordinaryJobs tableJobOK 75 5 := by
  unfold window
  decide +kernel

theorem OrdSlice002 : window ordinaryJobs tableJobOK 60 20 :=
  (join (join OrdAt60 OrdAt65) (join OrdAt70 OrdAt75))

end Erdos708W1.Replay
