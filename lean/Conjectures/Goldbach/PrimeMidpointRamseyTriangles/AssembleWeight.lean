import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Kernel
import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Local
import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Exponents

/-!
The signed weight can be tested against both the prime count and a uniform Fourier error.
-/

noncomputable section
namespace PrimeMid
open Finset

/-- Weighted mass on pairs from the same finite set. -/
def mass (A : Finset ℕ) (D : ℕ) (H : ℕ → ℝ) : ℝ :=
  B A (fun a b => H (2 * a - b) * W D a b) 1 1

theorem B_pointwise_sum {ι : Type*} (A : Finset ℕ) (s : Finset ι) (J : ι → Ker) :
    B A (fun a b => ∑ i ∈ s, J i a b) 1 1 = ∑ i ∈ s, B A (J i) 1 1 := by
  rw [← B_sum]
  congr 1
  funext a b
  simp

theorem mass_sub (A : Finset ℕ) (D : ℕ) (H F : ℕ → ℝ) :
    mass A D (fun n => H n - F n) = mass A D H - mass A D F := by
  unfold mass
  rw [← B_sub]
  simp only [sub_mul]
  rfl

theorem mass_upper {X : ℕ} {A : Finset ℕ} (hA : Good X A) (D : ℕ) :
    mass A D w ≤ Real.log (3 * (X : ℝ)) * (D : ℝ) ^ 3 * (pairCount A : ℝ) := by
  have hw (a b : ℕ) : W D a b ≤ (D : ℝ) ^ 3 := by
    exact (sum_le_sum fun d _ => (le_abs_self _).trans (kp_U_abs d a b)).trans (sum_four_le D)
  rw [mass, B_one_one, ← sum_product']
  let M := Real.log (3 * (X : ℝ)) * (D : ℝ) ^ 3
  calc
    _ ≤ ∑ z ∈ A ×ˢ A, if (2 * z.1 - z.2).Prime then M else 0 := by
      refine sum_le_sum ?_
      rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      change w (2 * a - b) * W D a b ≤ if (2 * a - b).Prime then M else 0
      by_cases hp : (2 * a - b).Prime
      · rw [w, ite_eq_left hp, ite_eq_left hp]
        have hp1 : (1 : ℝ) ≤ ((2 * a - b : ℕ) : ℝ) := by exact_mod_cast hp.one_lt.le
        have hn : ((2 * a - b : ℕ) : ℝ) ≤ 3 * (X : ℝ) := by
          have haX := (hA.mem a ha).2.2
          have hbX := (hA.mem b hb).2.1
          exact_mod_cast (show 2 * a - b ≤ 3 * X by omega)
        exact (mul_le_mul_of_nonneg_left (hw a b) (Real.log_nonneg hp1)).trans
          (mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith) hn) (by positivity))
      · simp [w, hp]
    _ = _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      rfl

/-- Each local factor preserves the diagonal form at a bounded cost.
The triangle inequality can then be applied to all squarefree weights. -/
theorem mass_abs_le {A : Finset ℕ} {H : ℕ → ℝ} {T : ℝ}
    (h : Dom A (fun a b => H (2 * a - b)) (fun a b => T * diag a b))
    (hT : 0 ≤ T) (D : ℕ) :
    |mass A D H| ≤ T * (D : ℝ) ^ 3 * (A.card : ℝ) := by
  let J : ℕ → Ker := fun d a b => H (2 * a - b) * kp U d a b
  have he : mass A D H = ∑ d ∈ Q D, B A (J d) 1 1 := by
    rw [← B_pointwise_sum]
    simp only [mass, W, J, mul_sum]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Q D, (4 : ℝ) ^ d.primeFactors.card * T * (A.card : ℝ) := by
      refine sum_le_sum fun d _ => ?_
      have hd := (kp_U_dom h hT d).abs_B_le 1
      rw [B_smul_diag] at hd
      simpa [J] using hd
    _ = (∑ d ∈ Q D, (4 : ℝ) ^ d.primeFactors.card) * T * (A.card : ℝ) := by
      rw [sum_mul, sum_mul]
    _ ≤ _ := by
      rw [mul_comm T]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sum_four_le D) hT) (by positivity)

theorem pair_count_of_mass {X D : ℕ} {A : Finset ℕ} {τ : ℝ}
    (hX : 0 < X) (hA : Good X A)
    (hprice : 2 * Real.log (3 * (X : ℝ)) * (D : ℝ) ^ 3 ≤ (X : ℝ) ^ (4 * τ))
    (hmass : (A.card : ℝ) ^ 2 / 2 ≤ mass A D w) :
    (A.card : ℝ) ^ 2 * (X : ℝ) ^ (-(4 * τ)) ≤ (pairCount A : ℝ) := by
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hx _)]
  have hu := hmass.trans (mass_upper hA D)
  rw [mul_comm (pairCount A : ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hprice (by positivity : 0 ≤ (pairCount A : ℝ)))
  linarith only [hu]

end PrimeMid
