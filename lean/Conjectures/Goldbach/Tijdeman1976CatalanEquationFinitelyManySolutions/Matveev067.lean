import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev027
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev035
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev059
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev060
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev066

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.Core -/
section
open NumberField Height Real Finset

namespace Matveev

theorem matveev_irreducible_large {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (S : AuxSetup K ι) (A : ι → ℝ) (hS : S.Hyp A) (_hp : S.p ≠ 0)
    (_hLp : log (wLen (fun u ↦ (S.P.qw u)⁻¹) S.p) ≤ S.P.D * (S.P.n * S.P.e1 * S.P.G))
    (_hL₀c : (S.L₀.card : ℝ) ≤ S.P.Xc + 1) (_hκ : S.kapSigma = S.P.κ)
    (hind : LinearIndependent ℤ S.ℓ) (_hreal : S.P.κ = 1 → ∀ j, (S.ℓ j).im = 0)
    (hΩ : S.P.Ω = ∏ j, A j)
    (_hL : 0.99 * (Cn S.P.n S.P.κ * C0 S.P.n S.P.D * W0 S.P.B S.P.D * S.P.D ^ 2 * S.P.Ω) ≤
      S.P.n * (S.P.B * A S.j₀))
    (hirr : ¬ Reducible S.b A)
    (hpv : ∃ u : Fin (S.P.L0 + 1) × {l // l ∈ S.L₀}, u.2.1 = S.v₀ ∧ S.p u ≠ 0)
    (hΛ : log ‖S.Lam‖ ≤ -(Cn S.P.n S.P.κ * C0 S.P.n S.P.D * W0 S.P.B S.P.D * S.P.D ^ 2 * S.P.Ω))
    (hchain : ∀ s ≤ S.P.S, S.Van s S.P.n)
    (h201 : Real.exp (-3) * (S.P.n : ℝ) ^ 2 * S.P.c1 / 3 ≤ S.P.C0N * S.P.om) : False := by
  obtain ⟨ν, hν1, hνn, Z, hZ, ⟨q, hq⟩, T, hT, hor⟩ :=
    hS.prop192_apply hΩ h201 hind hpv (hchain S.P.S le_rfl) hΛ
  have hνn' := hνn
  rw [← hS.hn] at hνn hor
  have hP0 : 0 ≤ ∏ i, ∑ j, A j * |(Z i j : ℝ)| :=
    prod_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (hS.ha j).le (abs_nonneg _)
  have hQ0 : 0 ≤ ∏ j ∈ T, (A j * (S.Lp A (some j) : ℝ)) :=
    prod_nonneg fun j _ ↦ mul_nonneg (hS.ha j).le (Nat.cast_nonneg _)
  have h198 := hor.elim (fun h ↦ S.le_of_197 hν1 hQ0 h) id
  have hb := hS.bound_198 h201 T hT hP0 h198
  have hg := g203_le S.P.n ν S.hP.hn hν1 hνn
  apply hirr
  refine reducible_of_bound S.b A hνn' Z hZ q hq ?_
  rw [← hS.hn, ← hΩ]
  calc ∏ i, ∑ j, A j * |(Z i j : ℝ)| ≤ _ := hb
    _ ≤ S.P.Ω * (1 / 2 * (4 * exp 1 ^ 2) ^ (S.P.n - ν)) :=
        mul_le_mul_of_nonneg_left hg S.hP.hΩ.le
    _ = _ := by ring

theorem matveev_irreducible_contra {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (S : AuxSetup K ι) (A : ι → ℝ) (hS : S.Hyp A) (hp : S.p ≠ 0)
    (hLp : log (wLen (fun u ↦ (S.P.qw u)⁻¹) S.p) ≤ S.P.D * (S.P.n * S.P.e1 * S.P.G))
    (hL₀c : (S.L₀.card : ℝ) ≤ S.P.Xc + 1) (hκ : S.kapSigma = S.P.κ)
    (hind : LinearIndependent ℤ S.ℓ) (hreal : S.P.κ = 1 → ∀ j, (S.ℓ j).im = 0)
    (hΩ : S.P.Ω = ∏ j, A j)
    (hL : 0.99 * (Cn S.P.n S.P.κ * C0 S.P.n S.P.D * W0 S.P.B S.P.D * S.P.D ^ 2 * S.P.Ω) ≤
      S.P.n * (S.P.B * A S.j₀))
    (hirr : ¬ Reducible S.b A)
    (hpv : ∃ u : Fin (S.P.L0 + 1) × {l // l ∈ S.L₀}, u.2.1 = S.v₀ ∧ S.p u ≠ 0)
    (hΛ : log ‖S.Lam‖ ≤ -(Cn S.P.n S.P.κ * C0 S.P.n S.P.D * W0 S.P.B S.P.D * S.P.D ^ 2 * S.P.Ω))
    (hchain : ∀ s ≤ S.P.S, S.Van s S.P.n) : False := by
  by_cases hsmall : S.P.C0N * S.P.om < Real.exp (-3) * (S.P.n : ℝ) ^ 2 * S.P.c1 / 3
  · exact hS.small_omega_false hpv (hchain S.P.S le_rfl) hsmall
  · push Not at hsmall
    exact matveev_irreducible_large S A hS hp hLp hL₀c hκ hind hreal hΩ hL hirr hpv hΛ hchain
      hsmall

theorem matveev_irreducible_main {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (S : AuxSetup K ι) (A : ι → ℝ) (hS : S.Hyp A) (hp : S.p ≠ 0)
    (hLp : log (wLen (fun u ↦ (S.P.qw u)⁻¹) S.p) ≤ S.P.D * (S.P.n * S.P.e1 * S.P.G))
    (hL₀c : (S.L₀.card : ℝ) ≤ S.P.Xc + 1) (hκ : S.kapSigma = S.P.κ) (h00 : S.Van 0 0)
    (hind : LinearIndependent ℤ S.ℓ) (hreal : S.P.κ = 1 → ∀ j, (S.ℓ j).im = 0)
    (hΩ : S.P.Ω = ∏ j, A j)
    (hL : 0.99 * (Cn S.P.n S.P.κ * C0 S.P.n S.P.D * W0 S.P.B S.P.D * S.P.D ^ 2 * S.P.Ω) ≤
      S.P.n * (S.P.B * A S.j₀))
    (hirr : ¬ Reducible S.b A)
    (hpv : ∃ u : Fin (S.P.L0 + 1) × {l // l ∈ S.L₀}, u.2.1 = S.v₀ ∧ S.p u ≠ 0) :
    -(Cn S.P.n S.P.κ * C0 S.P.n S.P.D * W0 S.P.B S.P.D * S.P.D ^ 2 * S.P.Ω) < log ‖S.Lam‖ := by
  by_contra hcon
  push Not at hcon
  have h121 := S.hP.lam_bound hcon
  have hchain := hS.van_chain hp hLp hL₀c hκ h121 h00
  exact matveev_irreducible_contra S A hS hp hLp hL₀c hκ hind hreal hΩ hL hirr hpv hcon
    hchain

theorem matveev_irreducible_core {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (hdisc : DiscBound K α) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (hreal : chi σ = 1 → ∀ j, (ℓ j).im = 0)
    (b : ι → ℤ) (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j)
    (j₀ : ι) (hbj₀ : b j₀ ≠ 0) (B : ℝ) (hB1 : 1 ≤ B) (hBw : ∀ j, (|b j| : ℝ) * A j ≤ B * A j₀)
    (hn : 2 ≤ Fintype.card ι)
    (hL : 0.99 * (Cn (Fintype.card ι) (chi σ) * C0 (Fintype.card ι) (Module.finrank ℚ K) *
        W0 B (Module.finrank ℚ K) * (Module.finrank ℚ K : ℝ) ^ 2 * ∏ j, A j) ≤
        Fintype.card ι * (B * A j₀))
    (hirr : ¬ Reducible b A) :
    -(Cn (Fintype.card ι) (chi σ) * C0 (Fintype.card ι) (Module.finrank ℚ K) *
        W0 B (Module.finrank ℚ K) * (Module.finrank ℚ K : ℝ) ^ 2 * ∏ j, A j)
      < log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  classical
  obtain ⟨S, hS, hσ, hα, hℓS, hb, hj₀, hPn, hPκ, hPD, hPB, hPΩ, hp, hLp, hL₀c, hκ, h00, hpv⟩ :=
    exists_setup σ α hdisc ℓ hℓ hind hreal b A hA j₀ hbj₀ B hB1 hBw hn hL
  have hL' : 0.99 * (Cn S.P.n S.P.κ * C0 S.P.n S.P.D * W0 S.P.B S.P.D * S.P.D ^ 2 * S.P.Ω) ≤
      S.P.n * (S.P.B * A S.j₀) := by
    rw [hPn, hPκ, hPD, hPB, hPΩ, hj₀]; exact hL
  have h := matveev_irreducible_main S A hS hp hLp hL₀c hκ h00 (by rw [hℓS]; exact hind)
    (by rw [hPκ, hℓS]; exact hreal) hPΩ hL' (by rw [hb]; exact hirr) hpv
  have hLam : S.Lam = ∑ j, (b j : ℂ) * ℓ j := by
    unfold AuxSetup.Lam; rw [hb, hℓS]
  rw [hLam, hPn, hPκ, hPD, hPB, hPΩ] at h
  exact h

end Matveev
end
