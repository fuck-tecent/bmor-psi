import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Field
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMSingularIntegral

/-!
# Exact differences on a finite torsion grid
-/
open NumberField CMGold Finset Filter
open scoped Classical Topology
noncomputable section
namespace SLEis
variable {D X Y Q W m n P : ℕ} {r b h t : Fr K}

variable {c : ℤ} {z : O}

def series (a : O → ℂ) (c : ℤ) (X : ℕ) (t : Fr K) :=
  ∑ x ∈ box K c X, a x * wave t x

lemma box_diameter {x y : O} (hx : x ∈ box K c X) (hy : y ∈ box K c X) :
    ht (x-y) ≤ 2 * (X:ℝ) := by
  have h := ht_sub_le (x - center K c X) (y - center K c X)
  rw [sub_sub_sub_cancel_right] at h
  linarith only [h,mem_box.mp hx,mem_box.mp hy]

theorem pair_grid (hx : 0 < X) (hp : 10*X ≤ P) (hz : ht z ≤ X)
    (a g : O → ℂ) (hg : ∀ y ∉ box K c X, g y = 0) :
    (∑ t ∈ tors K P, series a c X t * star (series g c X t) * star (wave t z)) =
      (P:ℂ)^2 * ∑ x ∈ box K c X, a x * star (g (x-z)) := by
  have hp' : 10*(X:ℝ) ≤ P := by exact_mod_cast hp
  have hx' : 0 < (X:ℝ) := by positivity
  simp only [series,star_sum,sum_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x h₁
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  have he (y : O) (h₂ : y ∈ box K c X) :
      (∑ t ∈ tors K P, a x * wave t x * star (g y * wave t y) * star (wave t z)) =
        a x * star (g y) * (if x-z = y then (P:ℂ)^2 else 0) := by
    have hh : ht (x-y-z) < P := by
      linarith only [hx',hp',box_diameter h₁ h₂,ht_sub_le (x-y) z,hz]
    have hh' := sum_wave_tors (by omega : 0 < P) hh
    rw [deg_eq,rankTwo,show (x-y-z = 0) = (x-z = y) from
      propext (by rw [sub_right_comm,sub_eq_zero])] at hh'
    rw [← hh',mul_sum]
    apply sum_congr rfl
    intro t _
    rw [star_mul,wave_sub,wave_sub]
    ring
  rw [sum_eq_single (x-z)]
  · by_cases h₀ : x-z ∈ box K c X
    · rw [he _ h₀,ite_eq_left rfl,mul_comm]
    · rw [hg _ h₀]
      simp
  · intro y hy hne
    rw [he _ hy,ite_eq_right hne.symm,mul_zero]
  · intro hn
    simp [hg _ hn]

end SLEis
end
