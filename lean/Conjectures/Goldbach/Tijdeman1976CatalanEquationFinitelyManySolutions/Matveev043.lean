import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev042

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.SigmaPlace -/
section
open Real Finset Height AdmissibleAbsValues NumberField

namespace Matveev

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

noncomputable def delta0 (A : AuxSetup K ι) (s : ℕ) (m : ι → ℕ) (z : ℂ) : ℂ :=
  Complex.exp (A.dot (A.vs s) * z) * (A.strue s m z - A.psi s m z)

lemma exp_strue_eq (A : AuxSetup K ι) (s : ℕ) (m : ι → ℕ) (z : ℂ) :
    Complex.exp (A.dot (A.vs s) * z) * A.strue s m z = A.fS s m z + A.delta0 s m z := by
  unfold fS delta0; ring

lemma re_ℓ (A : AuxSetup K ι) (j : ι) : (A.ℓ j).re = log ‖A.σ (A.α j)‖ := by
  rw [← A.hℓ j, Complex.norm_exp, Real.log_exp]

lemma Hyp.norm_exp_neg_le (hA : A.Hyp a) (s : ℕ) (z : ℤ) :
    ‖Complex.exp (-(A.dot (A.vs s) * z))‖ ≤ exp (A.expB a s z (place A.σ)) := by
  rw [Complex.norm_exp]
  refine exp_le_exp.mpr ?_
  have hre : (-(A.dot (A.vs s) * z)).re = ∑ j, (-((z : ℝ) * A.vs s j)) * log ‖A.σ (A.α j)‖ := by
    unfold dot
    rw [Complex.neg_re, sum_mul, Complex.re_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    have : ((A.vs s j : ℂ) * A.ℓ j * (z : ℂ)).re = A.vs s j * (z : ℝ) * (A.ℓ j).re := by
      simp [Complex.mul_re]; ring
    rw [this, re_ℓ]; ring
  rw [hre]
  unfold expB
  simp only [place_apply]
  have h0 : 0 ≤ ∑ j, |(z : ℝ)| * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / (2 * a j))) *
      |log ‖A.σ (A.α j)‖| := by
    refine sum_nonneg fun j _ ↦ ?_
    have := A.hP.L_nonneg; have := hA.ha j; positivity
  linarith

theorem Hyp.norm_sigma_phiS_le (hA : A.Hyp a) (s : ℕ) (z : ℤ) (m : ι → ℕ) :
    ‖A.σ (A.phiS s z m)‖ ≤
      exp (A.expB a s z (place A.σ)) * (‖A.fS s m z‖ + ‖A.delta0 s m z‖) := by
  rw [sigma_phiS]
  have e : A.strue s m z =
      Complex.exp (-(A.dot (A.vs s) * z)) * (A.fS s m z + A.delta0 s m z) := by
    rw [← exp_strue_eq, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      one_mul]
  rw [e, norm_mul]
  exact mul_le_mul (hA.norm_exp_neg_le s z) (norm_add_le _ _) (norm_nonneg _) (exp_pos _).le

lemma strue_sub_psi (A : AuxSetup K ι) (s : ℕ) (m : ι → ℕ) (z : ℂ) :
    A.strue s m z - A.psi s m z = ∑ u, A.Kc s m u *
      (A.qpol m u).eval ((2 : ℂ) ^ (A.P.S - s) * z) *
      (Complex.exp (z * A.dot (A.lam s u.2)) - Complex.exp (z * A.beta (A.lam s u.2))) := by
  unfold strue psi
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [term_eq, term_eq]; ring

theorem Hyp.norm_delta0_le (hA : A.Hyp a) {s : ℕ} {ρ : ℝ} (hρ : A.P.PolyOK s ρ)
    (m : ι → ℕ) (hm : ∑ j, m j ≤ A.P.M0) (z : ℝ) (hz : |z| ≤ ρ) :
    ‖A.delta0 s m z‖ ≤ ‖Complex.exp (A.dot (A.vs s) * z)‖ *
      ((∑ u, ‖A.σ (A.p u)‖ * (A.P.qw u)⁻¹) * A.cTerm * A.errX a s z) := by
  have hzc : ‖(z : ℂ)‖ ≤ ρ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hz
  unfold delta0
  rw [norm_mul, strue_sub_psi]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun u _ ↦ ?_
  have hD := hA.norm_diff_le s u.2 z
  rw [norm_sub_rev, mul_comm (A.beta _)] at hD
  rw [norm_mul, norm_mul]
  exact mul_le_mul (hA.norm_Kc_qpol_le hρ m hm u z hzc) hD (norm_nonneg _)
    (by have := A.cTerm_pos; have := exp_pos (A.P.C0N * ((A.P.L0 : ℝ) - (u.1 : ℕ)));
        unfold MData.qw; positivity)

end AuxSetup

end Matveev
end
