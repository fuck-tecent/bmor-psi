import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Assembly
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Minor
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.BoxPNT
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ModePNT
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.LatticeShift
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.LatticeCancel
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SWPrincipal
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SiegelWalfisz

/- Use three dilating boxes with centers summing to zero. This allows any
fixed target, with no lower bound on its norm. The PID hypothesis is used
in passing between prime ideals and prime elements. -/
open NumberField Filter CMGold

theorem CMGold.ternary_all_targets (K : Type) [Field K] [NumberField K]
    (p : ℕ) [hprime : Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]
    [IsPrincipalIdealRing (𝓞 K)] (hp : p % 2 = 1) (z : 𝓞 K) :
    ∃ q₁ q₂ q₃ : 𝓞 K, Prime q₁ ∧ Prime q₂ ∧ Prime q₃ ∧ q₁ + q₂ + q₃ = z := by
  classical
  have hp2 : 2 < p := by have := hprime.out.two_le; omega
  let : IsTotallyComplex K := IsCyclotomicExtension.Rat.isTotallyComplex K hp2
  obtain ⟨δ, C, k, hδ, hδ', hC, hk, hg⟩ := grid_bound K
  obtain ⟨E, hE, hl⟩ := lattice_bound_of_grid hδ hδ' hC hg
  have hs : 0 < δ/2 := by positivity
  have hw := cyclo_siegel_walfisz_psi K p hs (by linarith) hE hl.ray
  have hm := mode_pnt K hs hE hk hl hw (cyclo_siegel_walfisz_principal K p)
  obtain ⟨c, ⟨_, hminor⟩, hlarge⟩ := ((minor_estimate K).and
    (tendsto_intCast_atTop_atTop.eventually (eventually_ge_atTop (geoConst K + 2)))).exists
  have hc : geoConst K + 2 ≤ |(c : ℝ)| := hlarge.trans (le_abs_self _)
  have hd : geoConst K + 2 ≤ |((-2*c : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hc, abs_nonneg (c : ℝ)]
  exact ternary_of_estimates hp (inv_pos.mpr (dedekindZeta_residue_pos K))
    (by linarith only [hc]) (box_major_estimate hm hc) (box_major_estimate hm hd) hminor z

theorem Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary : (by
  classical
  exact ∀ (p : ℕ) [Fact p.Prime],
    p % 2 = 1 →
    IsPrincipalIdealRing (NumberField.RingOfIntegers (CyclotomicField p ℚ)) →
    ∃ N : ℕ,
      ∀ z : NumberField.RingOfIntegers (CyclotomicField p ℚ),
        N ≤ (Algebra.norm ℤ z).natAbs →
        ∃ q₁ q₂ q₃ : NumberField.RingOfIntegers (CyclotomicField p ℚ),
          Prime q₁ ∧ Prime q₂ ∧ Prime q₃ ∧ q₁ + q₂ + q₃ = z) := by
  classical
  intro p hprime hp hpid
  let K := CyclotomicField p ℚ
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let : IsPrincipalIdealRing (𝓞 K) := hpid
  exact ⟨0, fun z _ => ternary_all_targets K p hp z⟩
