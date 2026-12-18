import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row16Seed
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186EnlargedOrderFiveHalves.Row16
noncomputable section

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : HighSetup 5 16 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  intro k hk
  interval_cases k <;> decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem fits : Schedule (rankMaskEnd 5) [3] (jetTarget 39) [x] := by
  unfold Schedule
  decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem cost : checkJetQuote (highFamily 5) (group (binaryFace 5)) x = true := by
  change checkJetQuote fam (group (binaryFace 5)) x = true
  have hb : fam.Bounded := high_bounded 5 setup.he
  unfold checkJetQuote
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_⟩
  change ledgerQuote (rowWidth x.1) (fam.storage x.1.atoms) (group (binaryFace 5)) x = true
  rw [← Trim186.atoms_eq hb]
  have eq : init = Store.via seedPack := funext fun i => (Store.via_eq seedPack i).symm
  change settledQuote (rowWidth x.1) (evaluateBank (rowWidth x.1) init x.1.gates) (group (binaryFace 5)) x.1 x.2 = true
  rw [eq]
  decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem result : innerAmount 5 16 / Imin ≤ (737132501820 : ℝ) / 10^18 := by
  refine high_inner_coarse (xs := [x]) (limit := 737132501820) setup (by decide) (by decide +kernel) fits ?_ ?_
  · exact List.forall_mem_singleton.mpr cost
  · decide +kernel

end
end Inner186EnlargedOrderFiveHalves.Row16
