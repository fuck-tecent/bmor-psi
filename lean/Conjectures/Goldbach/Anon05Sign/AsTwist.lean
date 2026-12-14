import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Data
import Conjectures.Goldbach.Ogp05DiskAll.Boundary

open Finset Real Filter GaussianChen GaussDisk
open scoped Classical ComplexConjugate
noncomputable section
namespace As05

def freq (m : ℤ) (t : ℝ) : ℂ := (2:ℂ)*t - (m:ℂ)*Complex.I

def rot (ξ z : ℂ) : ℂ := Complex.exp (Complex.I * ((ξ * Complex.log z).re : ℂ))

@[simp] lemma norm_rot (ξ z : ℂ) : ‖rot ξ z‖ = 1 := by
  simp [rot,Complex.norm_exp]

theorem rot_eq (m : ℤ) (t : ℝ) (z : ℂ) :
    rot (freq m t) z = Complex.exp (Complex.I * (↑((m:ℝ)*z.arg + 2*t*log ‖z‖) : ℂ)) := by
  have hr : ((freq m t) * Complex.log z).re = (m:ℝ)*z.arg + 2*t*log ‖z‖ := by
    simp [freq,Complex.mul_re,Complex.mul_im,Complex.log_re,Complex.log_im]
    ring
  rw [rot,hr]

lemma two_freq (m : ℤ) (t : ℝ) (z : ℂ) :
    rot (freq (2*m) (2*t)) z = rot (freq m t) z ^ 2 := by
  rw [rot_eq,rot_eq,sq,← Complex.exp_add]
  congr 1
  push_cast
  ring

structure Twist (q : G) (χ : Fn) (m : ℤ) : Prop where
  nz : q ≠ 0
  periodic : ∀ a b, q ∣ a-b → χ a = χ b
  mul : ∀ a b, χ (a*b) = χ a * χ b
  vanishes : ∀ a, ¬ IsCoprime a q → χ a = 0
  units : ∀ u, IsUnit u → χ u * ι u ^ m = 1

variable {q : G} {χ : Fn} {m : ℤ} {t : ℝ}

lemma Twist.one (h : Twist q χ m) : χ 1 = 1 := by
  simpa using h.units 1 isUnit_one

lemma Twist.pow (h : Twist q χ m) (z : G) (n : ℕ) : χ (z^n) = χ z^n := by
  induction n with
  | zero => simp [h.one]
  | succ n ih => rw [pow_succ,h.mul,ih,pow_succ]

lemma Twist.bound (h : Twist q χ m) (z : G) : ‖χ z‖ ≤ 1 := by
  let := finite_gMod h.nz
  obtain ⟨i,j,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => gModMk q (z^n))
  have e := congrArg norm (h.periodic _ _ (gModMk_eq_iff.mp he))
  rw [h.pow,h.pow,norm_pow,norm_pow] at e
  by_contra! h1
  exact hn ((pow_right_strictMono₀ h1).injective e)

def wave (χ : Fn) (m : ℤ) (t : ℝ) (z : G) : ℂ :=
  if z = 0 then 0 else χ z * rot (freq m t) (ι z)

@[simp] lemma wave_zero : wave χ m t 0 = 0 := by simp [wave]

lemma wave_bound (h : Twist q χ m) (t : ℝ) (z : G) : ‖wave χ m t z‖ ≤ 1 := by
  unfold wave
  split
  · simp
  · rw [norm_mul, norm_rot, mul_one]
    exact h.bound z

lemma rot_form (m : ℤ) (t : ℝ) {z : ℂ} (hz : z ≠ 0) :
    rot (freq m t) z =
      (z / (‖z‖ : ℂ)) ^ m * Complex.exp (Complex.I * (↑(2*t*log ‖z‖) : ℂ)) := by
  have he : Complex.exp ((z.arg:ℂ)*Complex.I) = z / (‖z‖ : ℂ) := by
    rw [eq_div_iff (by exact_mod_cast norm_ne_zero_iff.mpr hz : (‖z‖ : ℂ) ≠ 0),
      mul_comm, Complex.norm_mul_exp_arg_mul_I]
  rw [rot_eq, ← he, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma rot_mul (m : ℤ) (t : ℝ) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    rot (freq m t) (z*w) = rot (freq m t) z * rot (freq m t) w := by
  rw [rot_form m t (mul_ne_zero hz hw),rot_form m t hz,rot_form m t hw,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hw),Complex.ofReal_mul ‖z‖ ‖w‖,
    mul_div_mul_comm, mul_zpow]
  rw [mul_add,Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

lemma map_nz {z : G} (hz : z ≠ 0) : ι z ≠ 0 :=
  (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr hz

lemma wave_mul (h : Twist q χ m) (t : ℝ) (z w : G) :
    wave χ m t (z*w) = wave χ m t z * wave χ m t w := by
  by_cases hz : z = 0
  · simp [hz]
  by_cases hw : w = 0
  · simp [hw]
  simp only [wave,ite_eq_right hz,ite_eq_right hw,ite_eq_right (mul_ne_zero hz hw),
    map_mul,h.mul,rot_mul m t (map_nz hz) (map_nz hw)]
  ring

lemma wave_units (h : Twist q χ m) (t : ℝ) {u : G} (hu : IsUnit u) :
    wave χ m t u = 1 := by
  have he : ‖ι u‖ = 1 := by
    have hx : ‖ι u‖^2 = 1 := by rw [← N_sq,N_nat,gnorm_unit hu,Nat.cast_one]
    nlinarith [norm_nonneg (ι u)]
  rw [wave,ite_eq_right hu.ne_zero,rot_form _ _ (map_nz hu.ne_zero),he]
  simpa using h.units u hu

lemma Twist.sq (h : Twist q χ m) : Twist q (fun z => χ z ^ 2) (2*m) := by
  refine ⟨h.nz, fun a b hab => by rw [h.periodic _ _ hab],fun a b => by rw [h.mul,mul_pow],
    fun a ha => by simp [h.vanishes a ha], fun u hu => ?_⟩
  rw [mul_comm (2:ℤ), zpow_mul, zpow_ofNat, ← mul_pow,h.units u hu,one_pow]

lemma wave_sq (χ : Fn) (m : ℤ) (t : ℝ) (z : G) :
    wave (fun a => χ a ^ 2) (2*m) (2*t) z = wave χ m t z ^ 2 := by
  by_cases hz : z = 0
  · simp [hz]
  simp [wave,hz,two_freq,mul_pow]

end As05
