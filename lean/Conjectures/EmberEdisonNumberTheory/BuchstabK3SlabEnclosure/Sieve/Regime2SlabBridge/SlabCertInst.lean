import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosure.Sieve.Regime2SlabBridge.SlabCertInst2ab
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosure.Sieve.Regime2SlabBridge.SlabCertInst2c

namespace BuchstabSwitching.SieveInst

theorem allSlabs_bridges_inst (consts : External.CertifiedConstants) :
    ∀ c ∈ BuchstabSwitching.allSlabs, External.SlabCertBridge consts.li2 consts c := by
  intro c hc
  rw [(List.take_append_drop 61 BuchstabSwitching.allSlabs).symm, List.mem_append] at hc
  rcases hc with hab | h2c
  · exact allSlabs2ab_bridges_inst consts c hab
  · exact allSlabs2c_bridges_inst consts c h2c

end BuchstabSwitching.SieveInst
