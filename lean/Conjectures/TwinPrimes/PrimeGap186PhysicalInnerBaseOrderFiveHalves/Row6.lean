import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.Row6Seed
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186BaseOrderFiveHalves.Row6
noncomputable section

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 3 6 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  exact (DualInput.spec (b := 3) (q := 6) (a := 14045) (c := 17912) (t := 35265) (z := 26949345296816997826729770953277919741452970728733746502652080568539)
    (by decide +kernel) inputsPair.property (by decide +kernel)).2

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem fits : Schedule (endRadial 3 6) [1] (jetTarget 39) [x] := by
  unfold Schedule
  decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem cost : checkJetQuote (lowFamily 3 6) (group (lowFace 3 6)) x = true := by
  rw [← eqFam]
  have hb : fam.Bounded := by rw [eqFam]; exact low_bounded setup.hk setup.he
  unfold checkJetQuote
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_⟩
  change ledgerQuote (rowWidth x.1) (fam.storage x.1.atoms) (group (lowFace 3 6)) x = true
  rw [← Trim186.atoms_eq hb]
  have eq : init = Store.via seedPack := funext fun i => (Store.via_eq seedPack i).symm
  change settledQuote (rowWidth x.1) (evaluateBank (rowWidth x.1) init x.1.gates) (group (lowFace 3 6)) x.1 x.2 = true
  rw [eq]
  decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem result : innerAmount 3 6 / Imin ≤ (5548294545493 : ℝ) / 10^18 := by
  refine low_inner_coarse (xs := [x]) (limit := 5548294545493) setup (by decide) fits ?_ ?_
  · exact List.forall_mem_singleton.mpr cost
  · decide +kernel

end
end Inner186BaseOrderFiveHalves.Row6
