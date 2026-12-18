import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row4Seed
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace InnerEnlarged186.Row4
noncomputable section

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem setup : LowSetup 4 4 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  exact (DualInput.spec (b := 4) (q := 4) (a := 16854) (c := 20226) (t := 44976) (z := 26950491189901335549046833735682125504995518903771508741645630785534)
    (by decide +kernel) inputsPair.property (by decide +kernel)).2

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem fits : Schedule (endRadial 4 4) [1] (jetTarget 39) [x] := by
  unfold Schedule
  decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem cost : checkJetQuote (lowFamily 4 4) (group (lowFace 4 4)) x = true := by
  rw [← eqFam]
  have hb : fam.Bounded := by rw [eqFam]; exact low_bounded setup.hk setup.he
  unfold checkJetQuote
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_⟩
  change ledgerQuote (rowWidth x.1) (fam.storage x.1.atoms) (group (lowFace 4 4)) x = true
  rw [← Trim186.atoms_eq hb]
  have eq : init = Store.via seedPack := funext fun i => (Store.via_eq seedPack i).symm
  change settledQuote (rowWidth x.1) (evaluateBank (rowWidth x.1) init x.1.gates) (group (lowFace 4 4)) x.1 x.2 = true
  rw [eq]
  decide +kernel

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 0 in
theorem result : innerAmount 4 4 / Imin ≤ (247732013063 : ℝ) / 10^18 := by
  refine low_inner_coarse (xs := [x]) (limit := 247732013063) setup (by decide) fits ?_ ?_
  · exact List.forall_mem_singleton.mpr cost
  · decide +kernel

end
end InnerEnlarged186.Row4
