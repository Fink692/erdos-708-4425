import Erdos708W1.Replay.OrdBlock013

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt320 : window ordinaryJobs tableJobOK 320 5 := by
  unfold window
  decide +kernel

private theorem OrdAt325 : window ordinaryJobs tableJobOK 325 5 := by
  unfold window
  decide +kernel

private theorem OrdAt330 : window ordinaryJobs tableJobOK 330 5 := by
  unfold window
  decide +kernel

private theorem OrdAt335 : window ordinaryJobs tableJobOK 335 5 := by
  unfold window
  decide +kernel

theorem OrdSlice015 : window ordinaryJobs tableJobOK 320 20 :=
  (join (join OrdAt320 OrdAt325) (join OrdAt330 OrdAt335))

end Erdos708W1.Replay
