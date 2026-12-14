import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Assembly
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Minor
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.BoxPNT
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.ModePNT
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.LatticeCancel
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.FiniteChars
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.SiegelWalfisz
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Transport


/- Adapted from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary in Goldbach-Proofs
at revision 4feb19e8832c30e2e4ae17cbd0ce58c4b0e2bb17 (Apache-2.0).
For conductor eight we separate the character of the unique prime over two.
The resulting lower bound holds at every target with odd coordinate sum. -/
open NumberField Filter CMGold

theorem CMGold.ternary_odd_targets (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {8} ℚ K]
    (z : 𝓞 K) (f : 𝓞 K →+* ZMod 2) (hz : f z = 1) :
    ∃ q₁ q₂ q₃ : 𝓞 K, Prime q₁ ∧ Prime q₂ ∧ Prime q₃ ∧ q₁ + q₂ + q₃ = z := by
  classical
  have hp : (8:ℕ) = 8 := rfl
  letI : Fact ((8:ℕ) = 8) := ⟨hp⟩
  letI : IsPrincipalIdealRing (𝓞 K) := eight_pid K
  have hp2 : 2 < (8:ℕ) := by decide
  let : IsTotallyComplex K := IsCyclotomicExtension.Rat.isTotallyComplex K hp2
  obtain ⟨δ, C, k, hδ, hδ', hC, hk, hg⟩ := grid_bound K
  obtain ⟨E, hE, hl⟩ := lattice_bound_of_grid hδ hδ' hC hg
  have hs : 0 < δ/2 := by positivity
  have hw := cyclo_siegel_walfisz_psi K 8 hs (by linarith) hE hl.ray
  have hm := mode_pnt K hs hE hk hl hw (cyclo_siegel_walfisz_principal K 8)
  obtain ⟨c, ⟨_, hminor⟩, hlarge⟩ := ((minor_estimate K).and
    (tendsto_intCast_atTop_atTop.eventually (eventually_ge_atTop (geoConst K + 2)))).exists
  have hc : geoConst K + 2 ≤ |(c : ℝ)| := hlarge.trans (le_abs_self _)
  have hd : geoConst K + 2 ≤ |((-2*c : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hc, abs_nonneg (c : ℝ)]
  exact ternary_of_estimates hp (inv_pos.mpr (dedekindZeta_residue_pos K))
    (by linarith only [hc]) (box_major_estimate hm hc) (box_major_estimate hm hd) hminor z f hz

theorem Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem : (by
  classical
  exact
    let I : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.X ^ 4 + 1}
    let mk8 : ℤ → ℤ → ℤ → ℤ → Polynomial ℤ ⧸ I := fun a₀ a₁ a₂ a₃ =>
      Ideal.Quotient.mk I
        (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₃ * Polynomial.X ^ 3)
    let nm8 : ℤ → ℤ → ℤ → ℤ → ℤ := fun a₀ a₁ a₂ a₃ =>
      (a₀ ^ 2 - a₂ ^ 2 + 2 * a₁ * a₃) ^ 2 + (2 * a₀ * a₂ - a₁ ^ 2 + a₃ ^ 2) ^ 2
    ∃ N₀ : ℕ, ∀ a₀ a₁ a₂ a₃ : ℤ,
      Odd (a₀ + a₁ + a₂ + a₃) → (N₀ : ℤ) ≤ nm8 a₀ a₁ a₂ a₃ →
      ∃ p q r : Polynomial ℤ ⧸ I, Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = mk8 a₀ a₁ a₂ a₃) := by
  classical
  let K := CyclotomicField 8 ℚ
  letI : IsCyclotomicExtension {8} ℚ K := CyclotomicField.isCyclotomicExtension 8 ℚ
  refine ⟨0, ?_⟩
  intro a b c d ho _
  exact transport_odd K (ternary_odd_targets K) _ (parityMap_odd a b c d ho)
