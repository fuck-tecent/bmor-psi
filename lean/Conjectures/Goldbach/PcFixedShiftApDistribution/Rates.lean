import Conjectures.Goldbach.PcFixedShiftApDistribution.Total

noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b H X D k L M : ℕ} {U : ℝ}

def level (X : ℕ) := ⌊(X:ℝ)^(33/125:ℝ)⌋₊

theorem scale_exists (hb : 100 ≤ b) (hh : 250 ≤ H+1) (he : X = b*b^H) :
    ∃ U : ℝ, Scale b X (level X) U := by
  let U := (X:ℝ)^(1/250:ℝ)
  have hp : (0:ℝ) < X := by rw [he]; positivity
  have hu : 0 < U := by unfold U; positivity
  have heq : (X:ℝ) = U^250 := by
    unfold U
    rw [← Real.rpow_mul_natCast hp.le,
      show (1/250:ℝ)*(250:ℕ) = 1 by norm_num,Real.rpow_one]
  refine ⟨U,hb,?_,heq,?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : (250:ℕ) ≠ 0) hu.le
    rw [← heq,he,← pow_succ',Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b by omega)) hh
  · have h : (X:ℝ)^(33/125:ℝ) = U^66 := by
      unfold U
      rw [← Real.rpow_mul_natCast hp.le,
        show (1/250:ℝ)*(66:ℕ) = 33/125 by norm_num]
    exact (Nat.floor_le (by positivity)).trans_eq h

def rate (M : ℕ) : ℝ := 1 / (400 * M)
def loss (M : ℕ) := (3:ℝ)^5 * (Nat.factorial 10:ℝ) / (rate M)^10

theorem rate_pos (hm : 0 < M) : 0 < rate M := by unfold rate; positivity

theorem loss_pos (hm : 0 < M) : 0 < loss M := by
  have := rate_pos hm
  unfold loss
  positivity

theorem choose_k (hL : 1 ≤ L) (hH : 5*L*35^2 ≤ H) :
    ∃ k : ℕ, 0 < k ∧ 5*(L*k*k) ≤ H ∧ 175*k ≤ H+1 ∧ H+1 ≤ 4*(5*L)*k^2 := by
  let M := 5*L
  let k := Nat.sqrt (H/M)
  have hp : 0 < M := by unfold M; omega
  have hk : 35 ≤ k := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hp).mpr
    (by rw [mul_comm]; exact hH))
  have h1 : k^2*M ≤ H := (Nat.le_div_iff_mul_le hp).mp (Nat.sqrt_le' (H/M))
  have h2 : H < (k+1)^2*M :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.sqrt_lt'.mp (Nat.lt_succ_self k))
  have hm : 5 ≤ M := by unfold M; omega
  refine ⟨k,by omega,?_,?_,?_⟩
  · unfold M at h1
    nlinarith only [h1]
  · have h3 : 35*k ≤ k^2 := by nlinarith
    nlinarith only [h3,h1,mul_le_mul_of_nonneg_right hm (Nat.zero_le (k^2))]
  · have h3 : (k+1)^2 ≤ 4*k^2 := by nlinarith
    change H+1 ≤ 4*M*k^2
    exact (show H+1 ≤ (k+1)^2*M from h2).trans
      ((Nat.mul_le_mul_right M h3).trans_eq (by ring))

theorem root_le (hb : 100 ≤ b) (hm : 0 < M) (he : X = b*b^H) (hk : H+1 ≤ 4*M*k^2) :
    Real.sqrt (Real.log X) ≤ 4 * M * (k:ℝ) * Real.log b := by
  have hh : 1 ≤ Real.log b := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9,show (100:ℝ) ≤ b by exact_mod_cast hb]
  have hl := zero_le_one.trans hh
  have hm' : 1 ≤ (M:ℝ) := by exact_mod_cast hm
  have hu : (H:ℝ) + 1 ≤ 4 * M * (k:ℝ)^2 := by exact_mod_cast hk
  have hv : (X:ℝ) = (b:ℝ)^(H+1) := by rw [he,Nat.cast_mul,Nat.cast_pow,pow_succ']
  rw [Real.sqrt_le_iff,hv,Real.log_pow,Nat.cast_add,Nat.cast_one]
  refine ⟨by positivity,(mul_le_mul_of_nonneg_right hu hl).trans ?_⟩
  have hw : 1 ≤ 4 * (M:ℝ) * Real.log b := by nlinarith
  calc
    _ ≤ (4 * M * (k:ℝ)^2 * Real.log b) * (4 * (M:ℝ) * Real.log b) :=
      le_mul_of_one_le_right (by positivity) hw
    _ = _ := by ring

theorem save_exp (hb : 100 ≤ b) (hm : 0 < M) (he : X = b*b^H)
    (hk : H+1 ≤ 4*M*k^2) :
    saving b k ≤ Real.exp (-(2 * rate M * Real.sqrt (Real.log X))) := by
  rw [saving,Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.mpr
  have h := root_le hb hm he hk
  unfold rate
  field_simp
  linarith

theorem log_exp (hm : 0 < M) (hx : 1 ≤ X) :
    logs X ^ 5 ≤ loss M * Real.exp (rate M * Real.sqrt (Real.log X)) := by
  have hp := rate_pos hm
  have hl := Real.log_nonneg (by exact_mod_cast hx : 1 ≤ (X:ℝ))
  let y := Real.sqrt (Real.log X)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg hp.le hy) 10
  have h1 : y^10 = Real.log X ^ 5 := by
    rw [show 10 = 2*5 by decide,pow_mul,Real.sq_sqrt hl]
  rw [mul_pow,h1] at h
  have hf : 0 < (Nat.factorial 10:ℝ) := by positivity
  rw [div_le_iff₀ hf] at h
  unfold logs loss
  calc
    _ = ((3:ℝ)^5/(rate M)^10) * ((rate M)^10 * Real.log X ^ 5) := by
      rw [mul_pow]
      field_simp
    _ ≤ ((3:ℝ)^5/(rate M)^10) * (Real.exp (rate M * y) * (Nat.factorial 10:ℝ)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by unfold y; ring

theorem final_rate (hb : 100 ≤ b) (hm : 0 < M) (he : X = b*b^H)
    (hk : H+1 ≤ 4*M*k^2) :
    logs X ^ 5 * saving b k ≤ loss M * Real.exp (-rate M * Real.sqrt (Real.log X)) := by
  have hx : 1 ≤ X := by rw [he]; exact Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hs : 0 ≤ saving b k := by unfold saving; positivity
  refine (mul_le_mul (log_exp hm hx) (save_exp hb hm he hk) hs
    (mul_nonneg (loss_pos hm).le (Real.exp_pos _).le)).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

end PCDist
