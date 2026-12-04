import Erdos708W1.Replay.AuxBlock015

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem AuxDone : extraJobs.all extraJobOK = true :=
  finish (n := 32) (by decide +kernel) (join (join (join (join AuxSlice000 AuxSlice001) (join AuxSlice002 AuxSlice003)) (join (join AuxSlice004 AuxSlice005) (join AuxSlice006 AuxSlice007))) (join (join (join AuxSlice008 AuxSlice009) (join AuxSlice010 AuxSlice011)) (join (join AuxSlice012 AuxSlice013) (join AuxSlice014 AuxSlice015))))

end Erdos708W1.Replay
