import Erdos708W1.Replay.AncBlock001

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt65 : window anchorJobs anchorJobOK 65 1 := by
  unfold window
  decide +kernel

private theorem AncAt66 : window anchorJobs anchorJobOK 66 1 := by
  unfold window
  decide +kernel

private theorem AncAt67 : window anchorJobs anchorJobOK 67 1 := by
  unfold window
  decide +kernel

private theorem AncAt68 : window anchorJobs anchorJobOK 68 1 := by
  unfold window
  decide +kernel

private theorem AncAt69 : window anchorJobs anchorJobOK 69 1 := by
  unfold window
  decide +kernel

private theorem AncAt70 : window anchorJobs anchorJobOK 70 1 := by
  unfold window
  decide +kernel

private theorem AncAt71 : window anchorJobs anchorJobOK 71 1 := by
  unfold window
  decide +kernel

private theorem AncAt72 : window anchorJobs anchorJobOK 72 1 := by
  unfold window
  decide +kernel

private theorem AncAt73 : window anchorJobs anchorJobOK 73 1 := by
  unfold window
  decide +kernel

private theorem AncAt74 : window anchorJobs anchorJobOK 74 1 := by
  unfold window
  decide +kernel

private theorem AncAt75 : window anchorJobs anchorJobOK 75 1 := by
  unfold window
  decide +kernel

private theorem AncAt76 : window anchorJobs anchorJobOK 76 1 := by
  unfold window
  decide +kernel

private theorem AncAt77 : window anchorJobs anchorJobOK 77 1 := by
  unfold window
  decide +kernel

private theorem AncAt78 : window anchorJobs anchorJobOK 78 1 := by
  unfold window
  decide +kernel

private theorem AncAt79 : window anchorJobs anchorJobOK 79 1 := by
  unfold window
  decide +kernel

private theorem AncAt80 : window anchorJobs anchorJobOK 80 1 := by
  unfold window
  decide +kernel

theorem AncSlice004 : window anchorJobs anchorJobOK 65 16 :=
  (join (join (join (join AncAt65 AncAt66) (join AncAt67 AncAt68)) (join (join AncAt69 AncAt70) (join AncAt71 AncAt72))) (join (join (join AncAt73 AncAt74) (join AncAt75 AncAt76)) (join (join AncAt77 AncAt78) (join AncAt79 AncAt80))))

end Erdos708W1.Replay
