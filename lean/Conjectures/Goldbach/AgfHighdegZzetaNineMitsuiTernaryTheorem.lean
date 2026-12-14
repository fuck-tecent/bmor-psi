import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Assembly
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Minor
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.BoxPNT
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.ModePNT
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.LatticeShift
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.LatticeCancel
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SWPrincipal
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SiegelWalfisz
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Nine

/- Adapted from Goldbach-Proofs, AntCycloOddPrimePidMitsuiTernary
   and its supporting modules, revision 4feb19e8832c30e2e4ae17cbd0ce58c4b0e2bb17.
   The conductor is now the square of an odd prime. The Euler factors
   use residue degrees modulo the square, and imprimitive characters
   are estimated by passing to their primitive characters. -/

/- Use three dilating boxes with centers summing to zero. This allows any
fixed target, with no lower bound on its norm. The PID hypothesis is used
in passing between prime ideals and prime elements. -/
open NumberField Filter CMGoldNine

theorem CMGoldNine.ternary_all_targets (K : Type) [Field K] [NumberField K]
    (p : ℕ) [hprime : Fact p.Prime] [IsCyclotomicExtension {p ^ 2} ℚ K]
    [IsPrincipalIdealRing (𝓞 K)] (hp : p % 2 = 1) (z : 𝓞 K) :
    ∃ q₁ q₂ q₃ : 𝓞 K, Prime q₁ ∧ Prime q₂ ∧ Prime q₃ ∧ q₁ + q₂ + q₃ = z := by
  classical
  have hp2 : 2 < p ^ 2 := by have := hprime.out.two_le; nlinarith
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

theorem Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem : (by
  classical
  exact
    let I₉ : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1}
    ∃ N₀ : ℕ, ∀ z : Polynomial ℤ ⧸ I₉,
      z ≠ 0 → N₀ ≤ Nat.card ((Polynomial ℤ ⧸ I₉) ⧸ Ideal.span ({z} : Set (Polynomial ℤ ⧸ I₉))) →
      ∃ p q r : Polynomial ℤ ⧸ I₉, Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z) := by
  classical
  let K := CyclotomicField (3 ^ 2) ℚ
  letI : IsCyclotomicExtension {3 ^ 2} ℚ K := CyclotomicField.isCyclotomicExtension _ _
  letI : IsPrincipalIdealRing (𝓞 K) := nine_pid K
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨0, ?_⟩
  intro z _ _
  let e := nine_equiv K
  obtain ⟨p,q,r,hp,hq,hr,he⟩ := ternary_all_targets K 3 (by decide) (e z)
  refine ⟨e.symm p,e.symm q,e.symm r,(MulEquiv.prime_iff e.symm).mpr hp,
    (MulEquiv.prime_iff e.symm).mpr hq,(MulEquiv.prime_iff e.symm).mpr hr,?_⟩
  rw [← map_add, ← map_add, he, e.symm_apply_apply]
