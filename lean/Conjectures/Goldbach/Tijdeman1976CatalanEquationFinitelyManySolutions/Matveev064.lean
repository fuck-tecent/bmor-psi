import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev063

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.Apply192 -/
section
open Real Finset

namespace Matveev

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

lemma sum_const_div_le (x n : ℕ) : ∑ _i ∈ range (n + 1), x / (n + 1) ≤ x := by
  rw [sum_const, card_range, smul_eq_mul, mul_comm]
  exact Nat.div_mul_le_self x (n + 1)

lemma Mp_cast (A : AuxSetup K ι) : (A.Mp : ℤ) = A.P.Mnu A.P.S A.P.n := by
  have hP := A.hP
  have h := hP.Mnu_ge A.P.S
  have he0 := hP.e0_pos
  have hmu := hP.mu_pos
  have hn := hP.n_ge
  have hM0 : (0 : ℤ) ≤ A.P.Mnu A.P.S A.P.n := by
    have : (0 : ℝ) < A.P.e0 * A.P.mu / (1 + A.P.e0) + A.P.n := by positivity
    exact_mod_cast (this.trans_le h).le
  unfold Mp; exact Int.toNat_of_nonneg hM0

theorem Hyp.h192 (hA : A.Hyp a) (hS : A.Van A.P.S A.P.n) :
    ∀ x ≤ A.Xp, ∀ (μ₀ : ℕ) (μ : ι → ℕ), μ A.j₀ = 0 → μ₀ + ∑ j, μ j ≤ A.Mp →
      zeroVal A.b A.j₀ A.vth (A.Lp a) (famCoeff (A.ES a) (A.Qsh a)) μ₀ μ x = 0 := by
  intro x hx μ₀ μ hμ hM
  refine hA.zeroVal_vanish hS x hx μ₀ μ hμ ?_
  rw [← A.Mp_cast]; exact_mod_cast hM

lemma theta_linInd (A : AuxSetup K ι) (hind : LinearIndependent ℤ A.ℓ) :
    LinearIndependent ℤ A.theta := by
  have hN : ((intLattice ι).relIndex A.lat : ℂ) ≠ 0 := by exact_mod_cast A.hN
  have e : A.theta = fun j ↦ ((intLattice ι).relIndex A.lat : ℂ)⁻¹ • A.ℓ j := by
    funext j; unfold theta; rw [smul_eq_mul, div_eq_inv_mul]
  rw [e]
  rw [linearIndependent_iff'] at hind ⊢
  intro s g hg i hi
  refine hind s g ?_ i hi
  have h := congrArg (fun z ↦ ((intLattice ι).relIndex A.lat : ℂ) * z) hg
  simp only [mul_zero, Finset.mul_sum] at h
  rw [← h]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [zsmul_eq_mul, zsmul_eq_mul, smul_eq_mul]
  field_simp

lemma vth_alg (A : AuxSetup K ι) (j : ι) : IsAlgebraic ℚ (A.vth j) := by
  have hN : ((intLattice ι).relIndex A.lat : ℂ) ≠ 0 := by exact_mod_cast A.hN
  have hpow : A.vth j ^ (intLattice ι).relIndex A.lat = A.σ (A.α j) := by
    unfold vth theta
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hN, A.hℓ]
  refine IsAlgebraic.of_pow (Nat.pos_of_ne_zero A.hN) ?_
  rw [hpow]
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (A.α j)).algHom A.σ.toRatAlgHom

theorem Hyp.prop192_apply (hA : A.Hyp a) (hΩ : A.P.Ω = ∏ j, a j)
    (h201 : exp (-3) * (A.P.n : ℝ) ^ 2 * A.P.c1 / 3 ≤ A.P.C0N * A.P.om)
    (hind : LinearIndependent ℤ A.ℓ)
    (hpv : ∃ u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}, u.2.1 = A.v₀ ∧ A.p u ≠ 0)
    (hS : A.Van A.P.S A.P.n)
    (hΛ : log ‖A.Lam‖ ≤ -(Cn A.P.n A.P.κ * C0 A.P.n A.P.D * W0 A.P.B A.P.D * A.P.D ^ 2 * A.P.Ω)) :
    ∃ ν, 1 ≤ ν ∧ ν < Fintype.card ι ∧ ∃ Z : Fin ν → ι → ℤ, LinearIndependent ℤ Z ∧
      (∃ q : Fin ν → ℚ, ∀ j, (A.b j : ℚ) = ∑ i, q i * Z i j) ∧
      ∃ S : Finset ι, S.card = ν ∧
        ((((A.Xp / (Fintype.card ι + 1)) + 1 : ℕ) : ℝ) *
            ((A.Mp / (Fintype.card ι + 1) + ν - 1).choose (ν - 1) : ℕ) *
            ∏ i, ∑ j, a j * |(Z i j : ℝ)| ≤
          C192 (Fintype.card ι) ν * ∏ j ∈ S, (a j * A.Lp a (some j)) ∨
        (((A.Xp / (Fintype.card ι + 1)) + 1 : ℕ) : ℝ) *
            ((A.Mp / (Fintype.card ι + 1) + ν).choose ν : ℕ) * ∏ i, ∑ j, a j * |(Z i j : ℝ)| ≤
          C192 (Fintype.card ι) ν * (ν + 1) * A.Lp a none * ∏ j ∈ S, (a j * A.Lp a (some j))) := by
  have hn : 2 ≤ Fintype.card ι := hA.hn ▸ A.hP.hn
  exact matveev_prop192 hn A.b A.j₀ A.hb A.vth A.theta (fun _ ↦ rfl) A.vth_alg
    (A.theta_linInd hind) (A.Lp a) A.Xp A.Mp (fun _ ↦ A.Xp / (Fintype.card ι + 1))
    (fun _ ↦ A.Mp / (Fintype.card ι + 1)) (fun _ _ ↦ le_rfl) (sum_const_div_le _ _)
    (fun _ _ ↦ le_rfl) (sum_const_div_le _ _) (hA.h191 hΩ h201) _ (hA.famCoeff_nonzero hpv)
    (hA.h192 hS) (A.h194 hΛ) hA.h195 (A.h196 hA.hn) a hA.ha

end AuxSetup

end Matveev
end
