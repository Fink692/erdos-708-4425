import Erdos708W1.Replay.OrdBlock010

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt260 : window ordinaryJobs tableJobOK 260 5 := by
  unfold window
  decide +kernel

private theorem OrdAt265 : window ordinaryJobs tableJobOK 265 5 := by
  unfold window
  decide +kernel

private theorem OrdAt270 : window ordinaryJobs tableJobOK 270 5 := by
  unfold window
  decide +kernel

private theorem OrdAt275 : window ordinaryJobs tableJobOK 275 5 := by
  unfold window
  decide +kernel

theorem OrdSlice012 : window ordinaryJobs tableJobOK 260 20 :=
  (join (join OrdAt260 OrdAt265) (join OrdAt270 OrdAt275))

end Erdos708W1.Replay
