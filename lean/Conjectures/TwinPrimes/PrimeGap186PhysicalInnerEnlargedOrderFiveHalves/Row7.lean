import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row7Seed
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186EnlargedOrderFiveHalves.Row7
noncomputable section

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 5 7 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  exact (DualInput.spec (b := 5) (q := 7) (a := 8128) (c := 11705) (t := 35419) (z := 26939034451281237162416318360074619807094062284693736982822010736014)
    (by decide +kernel) inputsPair.property (by decide +kernel)).2

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem fits : Schedule (endRadial 5 7) [1] (jetTarget 39) [x] := by
  unfold Schedule
  decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem cost : checkJetQuote (lowFamily 5 7) (group (lowFace 5 7)) x = true := by
  rw [← eqFam]
  have hb : fam.Bounded := by rw [eqFam]; exact low_bounded setup.hk setup.he
  unfold checkJetQuote
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_⟩
  change ledgerQuote (rowWidth x.1) (fam.storage x.1.atoms) (group (lowFace 5 7)) x = true
  rw [← Trim186.atoms_eq hb]
  have eq : init = Store.via seedPack := funext fun i => (Store.via_eq seedPack i).symm
  change settledQuote (rowWidth x.1) (evaluateBank (rowWidth x.1) init x.1.gates) (group (lowFace 5 7)) x.1 x.2 = true
  rw [eq]
  decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem result : innerAmount 5 7 / Imin ≤ (50667881720 : ℝ) / 10^18 := by
  refine low_inner_coarse (xs := [x]) (limit := 50667881720) setup (by decide) fits ?_ ?_
  · exact List.forall_mem_singleton.mpr cost
  · decide +kernel

end
end Inner186EnlargedOrderFiveHalves.Row7
