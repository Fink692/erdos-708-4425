import Erdos708W1.Replay.OrdBlock002

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt100 : window ordinaryJobs tableJobOK 100 5 := by
  unfold window
  decide +kernel

private theorem OrdAt105 : window ordinaryJobs tableJobOK 105 5 := by
  unfold window
  decide +kernel

private theorem OrdAt110 : window ordinaryJobs tableJobOK 110 5 := by
  unfold window
  decide +kernel

private theorem OrdAt115 : window ordinaryJobs tableJobOK 115 5 := by
  unfold window
  decide +kernel

theorem OrdSlice004 : window ordinaryJobs tableJobOK 100 20 :=
  (join (join OrdAt100 OrdAt105) (join OrdAt110 OrdAt115))

end Erdos708W1.Replay
