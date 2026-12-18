import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.Row1Seed
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186BaseOrderTwo.Row1
noncomputable section

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 2 1 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  exact (DualInput.spec (b := 2) (q := 1) (a := 4703) (c := 9754) (t := 44781) (z := 26940466277221987988496524560332540392890825404535467532981581760331)
    (by decide +kernel) inputsPair.property (by decide +kernel)).2

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem fits : Schedule (endRadial 2 1) [1] (jetTarget 39) [x] := by
  unfold Schedule
  decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem cost : checkJetQuote (lowFamily 2 1) (group (lowFace 2 1)) x = true := by
  rw [← eqFam]
  have hb : fam.Bounded := by rw [eqFam]; exact low_bounded setup.hk setup.he
  unfold checkJetQuote
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_⟩
  change ledgerQuote (rowWidth x.1) (fam.storage x.1.atoms) (group (lowFace 2 1)) x = true
  rw [← Trim186.atoms_eq hb]
  have eq : init = Store.via seedPack := funext fun i => (Store.via_eq seedPack i).symm
  change settledQuote (rowWidth x.1) (evaluateBank (rowWidth x.1) init x.1.gates) (group (lowFace 2 1)) x.1 x.2 = true
  rw [eq]
  decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem result : innerAmount 2 1 / Imin ≤ (1511410893 : ℝ) / 10^18 := by
  refine low_inner_coarse (xs := [x]) (limit := 1511410893) setup (by decide) fits ?_ ?_
  · exact List.forall_mem_singleton.mpr cost
  · decide +kernel

end
end Inner186BaseOrderTwo.Row1
