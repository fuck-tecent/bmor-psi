import Conjectures.Goldbach.Ogp01Maass.PacketModel

noncomputable section
namespace MaassReduction.Harcos
open Finset MaassMode

def kernel (T : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 T, c n * e (n*t)

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}

lemma translated_mode (H : Form χ f a) (n r : ℕ) {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    (∫ t in (-(1/2:ℝ))..(1/2:ℝ), e (n*t) * f ((r:ℂ)*x + z + t)) =
    e ((r:ℝ)*n*(-x)) * mode (horizontal f z) n := by
  let F (y : ℝ) := e (n*y) * horizontal f z y
  have hp : Function.Periodic (horizontal f z) 1 := by
    intro t
    have ht := (H.modular 1 1 0 1 (by norm_num)).1 (dvd_zero _) (z+t) (by simpa using hz)
    simpa [horizontal, add_assoc] using ht
  have hf : Function.Periodic F 1 := by
    intro t
    simp only [F, hp t, mul_add, mul_one, e_add, e_nat]
  have he (t : ℝ) : e (n*t) * f ((r:ℂ)*x + z + t) =
      e ((r:ℝ)*n*(-x)) * F (t + r*x) := by
    rw [show F (t + r*x) = e (n*(t+r*x)) * f (z+((t+r*x:ℝ):ℂ)) from rfl,
      ← mul_assoc, ← e_add, show (r:ℝ)*n*(-x) + n*(t+r*x) = n*t by ring]
    push_cast
    rw [show (r:ℂ)*x+z+t = z+(t+r*x) by ring]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right,
    show (1/2:ℝ)+r*x = -(1/2:ℝ)+r*x+1 by ring,
    hf.intervalIntegral_add_eq _ 0, zero_add]
  rfl

lemma kernel_expand (H : Form χ f a) (T r : ℕ) {z : ℂ} (hz : 0 < z.im)
    (c : ℕ → ℂ) (x : ℝ) :
    (∫ t in (-(1/2:ℝ))..(1/2:ℝ), kernel T c t * f ((r:ℂ)*x + z + t)) =
    ∑ n ∈ Icc 1 T, c n * (e ((r:ℝ)*n*(-x)) * mode (horizontal f z) n) := by
  have hf : Continuous (fun t : ℝ => f ((r:ℂ)*x + z + t)) := by
    exact H.smooth.continuousOn.comp_continuous (continuous_const.add Complex.continuous_ofReal)
      (fun t => by simpa using hz)
  simp_rw [kernel, sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum
    (f := fun n t => c n * (e (n*t) * f ((r:ℂ)*x + z + t)))
    (fun n _ => (continuous_const.mul
      ((e_cont.comp (continuous_const.mul continuous_id')).mul hf)).intervalIntegrable _ _)]
  refine sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_const_mul, translated_mode H n r hz x, mul_assoc (r:ℝ)]

theorem kernel_identity (H : Form χ f a) (hn : Normalized f a) (T r : ℕ) (W : ℝ → ℝ)
    (s : Finset ℕ) (z : ℕ → ℂ) (c : ℕ → ℕ → ℂ) (hz : ∀ i ∈ s, 0 < (z i).im)
    (hc : ∀ n ∈ Icc 1 T, ∑ i ∈ s, c i n * mode (horizontal f (n*z i)) 1 =
      (W (r*n) : ℂ) * Real.sqrt n) (x : ℝ) :
    packet a T r W (-x) = ∑ i ∈ s, ∫ t in (-(1/2:ℝ))..(1/2:ℝ),
      kernel T (c i) t * f ((r:ℂ)*x + z i + t) := by
  refine Eq.trans ?_ (sum_congr rfl (fun i hi => (kernel_expand H T r (hz i hi) (c i) x).symm))
  rw [sum_comm (s := s)]
  unfold packet
  refine sum_congr rfl fun n h => ?_
  have hn' : 0 < n := (mem_Icc.mp h).1
  have hp : (Real.sqrt (n:ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr
    (show 0 < (n:ℝ) by positivity)).ne'
  apply mul_left_cancel₀ hp
  calc
    _ = (W (r*n) * (Real.sqrt n : ℂ)) * a n * e ((r:ℝ)*n*(-x)) := by ring
    _ = _ := by
      rw [← hc n h, sum_mul, sum_mul, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      linear_combination -c i n * e ((r:ℝ)*n*(-x)) * hn.2 n hn' (z i) (hz i hi)

end MaassReduction.Harcos
end
