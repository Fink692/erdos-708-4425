import Erdos708W1.Replay.OrdBlock082
import Erdos708W1.Replay.OrdBlock081

namespace Erdos708W1.Replay
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem OrdDone : ordinaryJobs.all tableJobOK = true :=
  finish (n := 1663) (by decide +kernel) (join (join (join (join (join (join OrdSeed OrdSlice000) (join OrdSlice001 (join OrdSlice002 OrdSlice003))) (join (join OrdSlice004 OrdSlice005) (join OrdSlice006 (join OrdSlice007 OrdSlice008)))) (join (join (join OrdSlice009 OrdSlice010) (join OrdSlice011 (join OrdSlice012 OrdSlice013))) (join (join OrdSlice014 (join OrdSlice015 OrdSlice016)) (join OrdSlice017 (join OrdSlice018 OrdSlice019))))) (join (join (join (join OrdSlice020 OrdSlice021) (join OrdSlice022 (join OrdSlice023 OrdSlice024))) (join (join OrdSlice025 OrdSlice026) (join OrdSlice027 (join OrdSlice028 OrdSlice029)))) (join (join (join OrdSlice030 OrdSlice031) (join OrdSlice032 (join OrdSlice033 OrdSlice034))) (join (join OrdSlice035 (join OrdSlice036 OrdSlice037)) (join OrdSlice038 (join OrdSlice039 OrdSlice040)))))) (join (join (join (join (join OrdSlice041 OrdSlice042) (join OrdSlice043 (join OrdSlice044 OrdSlice045))) (join (join OrdSlice046 OrdSlice047) (join OrdSlice048 (join OrdSlice049 OrdSlice050)))) (join (join (join OrdSlice051 OrdSlice052) (join OrdSlice053 (join OrdSlice054 OrdSlice055))) (join (join OrdSlice056 (join OrdSlice057 OrdSlice058)) (join OrdSlice059 (join OrdSlice060 OrdSlice061))))) (join (join (join (join OrdSlice062 OrdSlice063) (join OrdSlice064 (join OrdSlice065 OrdSlice066))) (join (join OrdSlice067 OrdSlice068) (join OrdSlice069 (join OrdSlice070 OrdSlice071)))) (join (join (join OrdSlice072 OrdSlice073) (join OrdSlice074 (join OrdSlice075 OrdSlice076))) (join (join OrdSlice077 (join OrdSlice078 OrdSlice079)) (join OrdSlice080 (join OrdSlice081 OrdSlice082)))))))

end Erdos708W1.Replay
