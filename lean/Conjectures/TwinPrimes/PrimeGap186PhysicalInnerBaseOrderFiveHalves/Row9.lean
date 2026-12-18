import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.Row9Seed
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186BaseOrderFiveHalves.Row9
noncomputable section

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : HighSetup 3 9 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  intro k hk
  interval_cases k <;> decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem fits : Schedule (rankMaskEnd 3) [3] (jetTarget 39) [x] := by
  unfold Schedule
  decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem cost : checkJetQuote (highFamily 3) (group (binaryFace 3)) x = true := by
  change checkJetQuote fam (group (binaryFace 3)) x = true
  have hb : fam.Bounded := high_bounded 3 setup.he
  unfold checkJetQuote
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_⟩
  change ledgerQuote (rowWidth x.1) (fam.storage x.1.atoms) (group (binaryFace 3)) x = true
  rw [← Trim186.atoms_eq hb]
  have eq : init = Store.via seedPack := funext fun i => (Store.via_eq seedPack i).symm
  change settledQuote (rowWidth x.1) (evaluateBank (rowWidth x.1) init x.1.gates) (group (binaryFace 3)) x.1 x.2 = true
  rw [eq]
  decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem result : innerAmount 3 9 / Imin ≤ (686922192553 : ℝ) / 10^18 := by
  refine high_inner_coarse (xs := [x]) (limit := 686922192553) setup (by decide) (by decide +kernel) fits ?_ ?_
  · exact List.forall_mem_singleton.mpr cost
  · decide +kernel

end
end Inner186BaseOrderFiveHalves.Row9
