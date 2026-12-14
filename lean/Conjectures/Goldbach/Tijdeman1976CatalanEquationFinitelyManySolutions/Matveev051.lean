import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev007
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev050

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.Kummer18 -/
section
open Real Finset

namespace Matveev

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

noncomputable def halfRoot (ℓ : ι → ℂ) (t : ι → ℝ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * ∑ j, (t j : ℂ) * ℓ j)

lemma halfRoot_sq (ℓ : ι → ℂ) (t : ι → ℝ) :
    halfRoot ℓ t ^ 2 = Complex.exp (∑ j, (t j : ℂ) * ℓ j) := by
  unfold halfRoot
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma halfRoot_ne_zero (ℓ : ι → ℂ) (t : ι → ℝ) : halfRoot ℓ t ≠ 0 := Complex.exp_ne_zero _

theorem half_mem_of_ratio (σ : K →+* ℂ) (α : ι → K) (ℓ : ι → ℂ) {t t' : ι → ℝ}
    (ht : t ∈ fracMult σ α ℓ) (ht' : t' ∈ fracMult σ α ℓ) {γ : K}
    (hγ : halfRoot ℓ t = σ γ * halfRoot ℓ t') :
    ((1 / 2 : ℝ) • (t - t')) ∈ fracMult σ α ℓ := by
  have hd : t - t' ∈ fracMult σ α ℓ := sub_mem ht ht'
  obtain ⟨β, hβ0, hβe, hβv⟩ := hd
  have hγ0 : γ ≠ 0 := by
    intro h; rw [h, map_zero, zero_mul] at hγ; exact halfRoot_ne_zero ℓ t hγ
  
  have hσγ : σ γ = Complex.exp (∑ j, ((((1 / 2 : ℝ) • (t - t')) j : ℝ) : ℂ) * ℓ j) := by
    have h1 : σ γ = halfRoot ℓ t / halfRoot ℓ t' := by
      rw [hγ, mul_div_assoc, div_self (halfRoot_ne_zero ℓ t'), mul_one]
    rw [h1]
    unfold halfRoot
    rw [← Complex.exp_sub]; congr 1
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    push_cast; ring
  have hsq : γ ^ 2 = β := by
    apply σ.injective
    rw [map_pow, hσγ, ← hβe, ← Complex.exp_nat_mul]
    congr 1
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    push_cast; ring
  refine ⟨γ, hγ0, hσγ.symm, fun v ↦ ?_⟩
  have h := hβv v
  rw [← hsq, map_pow, Real.log_pow] at h
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have e : ∑ j, 1 / 2 * (t j - t' j) * Real.log (v (α j)) =
      (1 / 2) * ∑ j, (t - t') j * Real.log (v (α j)) := by
    rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_; simp only [Pi.sub_apply]; ring
  rw [e, ← h]; push_cast; ring

end Matveev
end
