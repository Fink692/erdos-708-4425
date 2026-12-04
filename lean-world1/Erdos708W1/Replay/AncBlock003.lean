import Erdos708W1.Replay.AncBlock000

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem AncAt49 : window anchorJobs anchorJobOK 49 1 := by
  unfold window
  decide +kernel

private theorem AncAt50 : window anchorJobs anchorJobOK 50 1 := by
  unfold window
  decide +kernel

private theorem AncAt51 : window anchorJobs anchorJobOK 51 1 := by
  unfold window
  decide +kernel

private theorem AncAt52 : window anchorJobs anchorJobOK 52 1 := by
  unfold window
  decide +kernel

private theorem AncAt53 : window anchorJobs anchorJobOK 53 1 := by
  unfold window
  decide +kernel

private theorem AncAt54 : window anchorJobs anchorJobOK 54 1 := by
  unfold window
  decide +kernel

private theorem AncAt55 : window anchorJobs anchorJobOK 55 1 := by
  unfold window
  decide +kernel

private theorem AncAt56 : window anchorJobs anchorJobOK 56 1 := by
  unfold window
  decide +kernel

private theorem AncAt57 : window anchorJobs anchorJobOK 57 1 := by
  unfold window
  decide +kernel

private theorem AncAt58 : window anchorJobs anchorJobOK 58 1 := by
  unfold window
  decide +kernel

private theorem AncAt59 : window anchorJobs anchorJobOK 59 1 := by
  unfold window
  decide +kernel

private theorem AncAt60 : window anchorJobs anchorJobOK 60 1 := by
  unfold window
  decide +kernel

private theorem AncAt61 : window anchorJobs anchorJobOK 61 1 := by
  unfold window
  decide +kernel

private theorem AncAt62 : window anchorJobs anchorJobOK 62 1 := by
  unfold window
  decide +kernel

private theorem AncAt63 : window anchorJobs anchorJobOK 63 1 := by
  unfold window
  decide +kernel

private theorem AncAt64 : window anchorJobs anchorJobOK 64 1 := by
  unfold window
  decide +kernel

theorem AncSlice003 : window anchorJobs anchorJobOK 49 16 :=
  (join (join (join (join AncAt49 AncAt50) (join AncAt51 AncAt52)) (join (join AncAt53 AncAt54) (join AncAt55 AncAt56))) (join (join (join AncAt57 AncAt58) (join AncAt59 AncAt60)) (join (join AncAt61 AncAt62) (join AncAt63 AncAt64))))

end Erdos708W1.Replay
