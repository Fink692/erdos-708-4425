import Erdos708W1.Replay.OrdBlock005

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem OrdAt160 : window ordinaryJobs tableJobOK 160 5 := by
  unfold window
  decide +kernel

private theorem OrdAt165 : window ordinaryJobs tableJobOK 165 5 := by
  unfold window
  decide +kernel

private theorem OrdAt170 : window ordinaryJobs tableJobOK 170 5 := by
  unfold window
  decide +kernel

private theorem OrdAt175 : window ordinaryJobs tableJobOK 175 5 := by
  unfold window
  decide +kernel

theorem OrdSlice007 : window ordinaryJobs tableJobOK 160 20 :=
  (join (join OrdAt160 OrdAt165) (join OrdAt170 OrdAt175))

end Erdos708W1.Replay
