import Conjectures.Goldbach.PcFixedShiftApDistribution.Shell
import Conjectures.Goldbach.PcFixedShiftApDistribution.Packet
import Conjectures.Goldbach.PcFixedShiftApDistribution.Energy

noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

theorem holder_seven (w : Finset ℕ) (f g : ℕ → ℝ) (hf : ∀ j ∈ w, 0 ≤ f j)
    (hg : ∀ j ∈ w, 0 ≤ g j) {M : ℝ} (hm : 0 ≤ M) (h : ∀ j ∈ w, g j ≤ M) :
    (∑ j ∈ w, f j * g j)^7 ≤
    (∑ j ∈ w, (f j)^(7/4:ℝ))^4 * ((∑ j ∈ w, (g j)^2)^3 * M) := by
  have hpq : Real.HolderConjugate (7/4) (7/3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h1 := Real.inner_le_Lp_mul_Lq_of_nonneg w hpq hf hg
  have hf' : 0 ≤ ∑ j ∈ w, f j ^ (7/4:ℝ) :=
    sum_nonneg fun i hi => Real.rpow_nonneg (hf i hi) _
  have hg' : 0 ≤ ∑ j ∈ w, g j ^ (7/3:ℝ) :=
    sum_nonneg fun i hi => Real.rpow_nonneg (hg i hi) _
  have h2 : ∑ j ∈ w, g j ^ (7/3:ℝ) ≤ (∑ j ∈ w, g j ^ 2) * M^(1/3:ℝ) := by
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [show (7/3:ℝ) = 2+1/3 by norm_num,
      Real.rpow_add_of_nonneg (hg i hi) (by norm_num) (by norm_num),Real.rpow_two]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hg i hi) (h i hi) (by norm_num))
      (sq_nonneg _)
  refine (pow_le_pow_left₀ (sum_nonneg fun i hi => mul_nonneg (hf i hi) (hg i hi)) h1 7).trans ?_
  rw [mul_pow,← Real.rpow_mul_natCast hf',← Real.rpow_mul_natCast hg',
    show (1/(7/4:ℝ)) * (7:ℕ) = (4:ℕ) by norm_num,
    show (1/(7/3:ℝ)) * (7:ℕ) = (3:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_natCast]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hg' h2 3).trans_eq ?_) (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast hm,show (1/3:ℝ)*(3:ℕ) = 1 by norm_num,Real.rpow_one]

variable {b X D H k u : ℕ} {U C : ℝ} {m : ℕ → ℕ} {a : ℤ}

theorem save_pos (s : Scale b X D U) (k : ℕ) : 0 < saving b k := by
  unfold saving
  have := s.bp
  positivity

theorem save_one (s : Scale b X D U) (k : ℕ) : saving b k ≤ 1 := by
  have h : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b from s.bp)
  exact Real.rpow_le_one_of_one_le_of_nonpos h (by
    exact div_nonpos_of_nonpos_of_nonneg (by simp) (by norm_num))

theorem scale_margin (s : Scale b X D U) (he : X = b*b^H) (hk : 175*k ≤ H+1) :
    ((X:ℝ)^(8/625:ℝ))^4 * U^237 ≤ X * saving b k ^ 7 := by
  have hu := s.pos
  have hb : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b from s.bp)
  have hx : (0:ℝ) < X := by rw [s.size]; positivity
  have h1 : U^237 = (X:ℝ)^(237/250:ℝ) := by
    rw [s.size,← Real.rpow_natCast_mul hu.le,
      show (↑(250:ℕ):ℝ) * (237/250:ℝ) = (237:ℕ) by norm_num,Real.rpow_natCast]
  have h2 : (X:ℝ) = (b:ℝ)^(H+1) := by
    rw [he,Nat.cast_mul,Nat.cast_pow,pow_succ']
  rw [h1,← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx,h2,
    ← Real.rpow_natCast_mul (by positivity),saving,← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_natCast (b:ℝ) (H+1),← Real.rpow_add (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le hb
  push_cast
  linarith only [show 175*(k:ℝ) ≤ H+1 by exact_mod_cast hk]

theorem save_margin (s : Scale b X D U) (he : X = b*b^H) (hk : 175*k ≤ H+1) :
    U^237 ≤ X * saving b k := by
  have h1 : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by have := s.ten; omega)
  have h2 := le_mul_of_one_le_left (pow_nonneg s.pos.le 237)
    (one_le_pow₀ (n := 4) (Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 8/625)))
  refine h2.trans ((scale_margin s he hk).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact pow_le_of_le_one (save_pos s k).le (save_one s k) (by decide)

theorem err_pos (s : Scale b X D U) (hc : 0 < C) : 0 < errAll X U C := by
  have hu := s.pos
  have hl := zero_lt_one.trans_le (one_le_logs s.ten)
  unfold errAll
  positivity

theorem err_rate (s : Scale b X D U) (hc : 0 < C) (he : X = b*b^H) (hk : 175*k ≤ H+1) :
    errAll X U C ≤ (62+3*C) * X * logs X ^ 5 * saving b k := by
  have hh := one_le_logs s.ten
  have hl := zero_le_one.trans hh
  have hu := s.pos
  calc
    _ ≤ (62+3*C) * ((X:ℝ) * saving b k) * logs X ^ 5 := by
      unfold errAll
      exact mul_le_mul (mul_le_mul_of_nonneg_left (save_margin s he hk) (by positivity))
        (pow_le_pow_right₀ hh (by decide : 4 ≤ 5)) (by positivity)
        (mul_nonneg (by positivity) (mul_nonneg (by positivity) (save_pos s k).le))
    _ = _ := by ring

end PCDist
