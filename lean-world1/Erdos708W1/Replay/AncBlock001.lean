import Erdos708W1.Replay.AncStart

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt17 : window anchorJobs anchorJobOK 17 1 := by
  unfold window
  decide +kernel

private theorem AncAt18 : window anchorJobs anchorJobOK 18 1 := by
  unfold window
  decide +kernel

private theorem AncAt19 : window anchorJobs anchorJobOK 19 1 := by
  unfold window
  decide +kernel

private theorem AncAt20 : window anchorJobs anchorJobOK 20 1 := by
  unfold window
  decide +kernel

private theorem AncAt21 : window anchorJobs anchorJobOK 21 1 := by
  unfold window
  decide +kernel

private theorem AncAt22 : window anchorJobs anchorJobOK 22 1 := by
  unfold window
  decide +kernel

private theorem AncAt23 : window anchorJobs anchorJobOK 23 1 := by
  unfold window
  decide +kernel

private theorem AncAt24 : window anchorJobs anchorJobOK 24 1 := by
  unfold window
  decide +kernel

private theorem AncAt25 : window anchorJobs anchorJobOK 25 1 := by
  unfold window
  decide +kernel

private theorem AncAt26 : window anchorJobs anchorJobOK 26 1 := by
  unfold window
  decide +kernel

private theorem AncAt27 : window anchorJobs anchorJobOK 27 1 := by
  unfold window
  decide +kernel

private theorem AncAt28 : window anchorJobs anchorJobOK 28 1 := by
  unfold window
  decide +kernel

private theorem AncAt29 : window anchorJobs anchorJobOK 29 1 := by
  unfold window
  decide +kernel

private theorem AncAt30 : window anchorJobs anchorJobOK 30 1 := by
  unfold window
  decide +kernel

private theorem AncAt31 : window anchorJobs anchorJobOK 31 1 := by
  unfold window
  decide +kernel

private theorem AncAt32 : window anchorJobs anchorJobOK 32 1 := by
  unfold window
  decide +kernel

theorem AncSlice001 : window anchorJobs anchorJobOK 17 16 :=
  (join (join (join (join AncAt17 AncAt18) (join AncAt19 AncAt20)) (join (join AncAt21 AncAt22) (join AncAt23 AncAt24))) (join (join (join AncAt25 AncAt26) (join AncAt27 AncAt28)) (join (join AncAt29 AncAt30) (join AncAt31 AncAt32))))

end Erdos708W1.Replay
