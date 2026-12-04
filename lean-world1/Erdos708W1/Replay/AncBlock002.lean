import Erdos708W1.Replay.AncStart

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt33 : window anchorJobs anchorJobOK 33 1 := by
  unfold window
  decide +kernel

private theorem AncAt34 : window anchorJobs anchorJobOK 34 1 := by
  unfold window
  decide +kernel

private theorem AncAt35 : window anchorJobs anchorJobOK 35 1 := by
  unfold window
  decide +kernel

private theorem AncAt36 : window anchorJobs anchorJobOK 36 1 := by
  unfold window
  decide +kernel

private theorem AncAt37 : window anchorJobs anchorJobOK 37 1 := by
  unfold window
  decide +kernel

private theorem AncAt38 : window anchorJobs anchorJobOK 38 1 := by
  unfold window
  decide +kernel

private theorem AncAt39 : window anchorJobs anchorJobOK 39 1 := by
  unfold window
  decide +kernel

private theorem AncAt40 : window anchorJobs anchorJobOK 40 1 := by
  unfold window
  decide +kernel

private theorem AncAt41 : window anchorJobs anchorJobOK 41 1 := by
  unfold window
  decide +kernel

private theorem AncAt42 : window anchorJobs anchorJobOK 42 1 := by
  unfold window
  decide +kernel

private theorem AncAt43 : window anchorJobs anchorJobOK 43 1 := by
  unfold window
  decide +kernel

private theorem AncAt44 : window anchorJobs anchorJobOK 44 1 := by
  unfold window
  decide +kernel

private theorem AncAt45 : window anchorJobs anchorJobOK 45 1 := by
  unfold window
  decide +kernel

private theorem AncAt46 : window anchorJobs anchorJobOK 46 1 := by
  unfold window
  decide +kernel

private theorem AncAt47 : window anchorJobs anchorJobOK 47 1 := by
  unfold window
  decide +kernel

private theorem AncAt48 : window anchorJobs anchorJobOK 48 1 := by
  unfold window
  decide +kernel

theorem AncSlice002 : window anchorJobs anchorJobOK 33 16 :=
  (join (join (join (join AncAt33 AncAt34) (join AncAt35 AncAt36)) (join (join AncAt37 AncAt38) (join AncAt39 AncAt40))) (join (join (join AncAt41 AncAt42) (join AncAt43 AncAt44)) (join (join AncAt45 AncAt46) (join AncAt47 AncAt48))))

end Erdos708W1.Replay
