import Erdos708W1.Replay.OrdBlock055

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt1160 : window ordinaryJobs tableJobOK 1160 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1165 : window ordinaryJobs tableJobOK 1165 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1170 : window ordinaryJobs tableJobOK 1170 5 := by
  unfold window
  decide +kernel

private theorem OrdAt1175 : window ordinaryJobs tableJobOK 1175 5 := by
  unfold window
  decide +kernel

theorem OrdSlice057 : window ordinaryJobs tableJobOK 1160 20 :=
  (join (join OrdAt1160 OrdAt1165) (join OrdAt1170 OrdAt1175))

end Erdos708W1.Replay
