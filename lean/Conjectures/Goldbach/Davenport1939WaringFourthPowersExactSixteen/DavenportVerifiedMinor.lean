import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.DavenportMinorEndpoint
import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.VendorBdg
open MeasureTheory
open scoped BigOperators
namespace DavenportVerifiedMinor
open DavenportMomentBDG (momentCount)
open DavenportMinorEndpoint DavenportLowFrequencies
open DavenportShiftedAssembly (trueMinor)
noncomputable section
set_option maxHeartbeats 500000 in
private theorem bdgCountEq (k s X : ℕ) :
    (letI := Classical.propDecidable;
      ((Finset.univ : Finset ((Fin s → Fin X) × (Fin s → Fin X))).filter
          (fun xy : (Fin s → Fin X) × (Fin s → Fin X) =>
             ∀ j ∈ Finset.Icc 1 k,
                (∑ i : Fin s, (((xy.1 i).val + 1) ^ j)) =
                (∑ i : Fin s, (((xy.2 i).val + 1) ^ j)))).card) =
    DavenportMomentBDG.momentCount k s X := by
  unfold DavenportMomentBDG.momentCount
  refine congrArg Finset.card ?_
  apply Finset.ext
  intro xy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
set_option maxHeartbeats 500000 in
theorem rawBDG (k s : ℕ) (ε : ℝ) (hk : 1 ≤ k) (hs : 1 ≤ s) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
        (momentCount k s X:ℝ) ≤ C * (X:ℝ)^ε *
          ((X:ℝ)^s + (X:ℝ)^(2*(s:ℝ)-((k*(k+1):ℕ):ℝ)/2)) := by
  obtain ⟨C,hC,H⟩ := Conjectures.Goldbach.BdgWooley2016VinogradovMeanValueMainConjecture k s ε hk hs hε
  refine ⟨C,hC,fun X hX => ?_⟩
  rw [← bdgCountEq]
  exact H X hX

set_option maxHeartbeats 500000 in
theorem published_BDG_quartic :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 2 ≤ P → (momentCount 4 10 (2*P):ℝ) ≤ C*(P:ℝ)^(10+1/24:ℝ) := by
  let t : ℝ := 1/24
  obtain ⟨C,hC,hBDG⟩ := rawBDG
    4 10 t (by omega) (by omega) (by norm_num [t])
  refine ⟨2*C*2^(10+t),by positivity,fun P hP => ?_⟩
  have hd : (momentCount 4 10 (2*P):ℝ) ≤ C*((2*P:ℕ):ℝ)^t*
      (((2*P:ℕ):ℝ)^10+((2*P:ℕ):ℝ)^(2*((10:ℕ):ℝ)-(((4*(4+1):ℕ):ℝ)/2))) :=
    hBDG (2*P) (by omega)
  have he : 2*((10:ℕ):ℝ)-(((4*(4+1):ℕ):ℝ)/2)=10 := by norm_num
  have H : (momentCount 4 10 (2*P):ℝ) ≤ C*(2*(P:ℝ))^t*
      ((2*(P:ℝ))^10+(2*(P:ℝ))^(10:ℝ)) := by
    rw [he] at hd
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hd
  have hp : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hpos : 0 < 2*(P:ℝ) := by positivity
  have hpw : (2*(P:ℝ))^(10:ℝ) = (2*(P:ℝ))^(10:ℕ) := Real.rpow_natCast _ 10
  calc
    _ ≤ _ := H
    _ = (2*C)*((2*(P:ℝ))^(10:ℝ)*(2*(P:ℝ))^t) := by
      rw [hpw]
      ring
    _ = 2*C*2^(10+t)*(P:ℝ)^(10+t) := by
      rw [← Real.rpow_add hpos,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
      ring
    _ = _ := rfl


set_option maxHeartbeats 500000 in
/-- Wooley's shifted quartic minor-arc bound, using published BDG and Hua. -/
theorem minor16_quartic :
    ∃ K : ℝ, 0 < K ∧ ∀ P : ℕ, 2 ≤ P → ∀ w : ℝ → ℂ,
      (∀ᵐ θ ∂volume.restrict (trueMinor P), ‖w θ‖ = 1) →
      ‖∫ θ in trueMinor P, univariateWave P θ ^16*w θ‖ ≤ K*(P:ℝ)^(12-1/12:ℝ) := by
  obtain ⟨C,hC,hB⟩ := published_BDG_quartic
  obtain ⟨C8,hC8,h8⟩ := published_Hua_quartic
  exact minor16_from_count_and_Hua hC hC8 hB h8


end
end DavenportVerifiedMinor
