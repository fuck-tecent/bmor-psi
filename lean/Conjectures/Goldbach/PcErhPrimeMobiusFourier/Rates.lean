import Conjectures.Goldbach.PcErhPrimeMobiusFourier.Model

noncomputable section
open Finset
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval
namespace PCFourier

def level (X : ℕ) := ⌊(X:ℝ) ^ (244/1000:ℝ)⌋₊
def scale (X : ℕ) := (X:ℝ) ^ (1 - 244/1000:ℝ)
def budget (X : ℕ) := scale X * logs X ^ 3

theorem x_ge {X : ℕ} (hx : 256 ≤ X) : (1:ℝ) ≤ X := by
  exact_mod_cast (show 1 ≤ X by omega)

theorem scale_nonneg (X : ℕ) : 0 ≤ scale X := by unfold scale; positivity

theorem scale_mono {X : ℕ} (hx : 256 ≤ X) :
    (X:ℝ) ^ (3/4:ℝ) ≤ scale X :=
  Real.rpow_le_rpow_of_exponent_le (x_ge hx) (by norm_num)

theorem quarter_sq (X : ℕ) : ((X:ℝ) ^ (1/4:ℝ)) ^ 2 = Real.sqrt X := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem level_le {X : ℕ} (hx : 256 ≤ X) :
    (level X : ℝ) ≤ (X:ℝ) ^ (1/4:ℝ) :=
  (Nat.floor_le (by positivity : 0 ≤ (X:ℝ) ^ (244/1000:ℝ))).trans
    (Real.rpow_le_rpow_of_exponent_le (x_ge hx) (by norm_num))

theorem level_small {X : ℕ} (hx : 256 ≤ X) : 2 * level X ≤ X.sqrt := by
  have h₁ : (4:ℝ) ≤ Real.sqrt X :=
    Real.le_sqrt_of_sq_le (by
      have : (256:ℝ) ≤ X := by exact_mod_cast hx
      linarith)
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg (level X) : (0:ℝ) ≤ level X) (level_le hx) 2
  rw [quarter_sq] at h₂
  have h₃ : ((↑(2 * level X : ℕ) : ℝ))^2 ≤ (X:ℝ) := by
    push_cast
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg X), mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg X)]
  exact Nat.le_sqrt'.mpr (by exact_mod_cast h₃)

theorem J_le (X : ℕ) : (X.sqrt:ℝ) ≤ Real.sqrt X :=
  Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' X)

theorem J_lower {X : ℕ} (hx : 256 ≤ X) : X ≤ 4 * X.sqrt ^ 2 := by
  have hj : 1 ≤ X.sqrt := Nat.le_sqrt'.mpr (by norm_num; omega)
  nlinarith [Nat.lt_succ_sqrt' X]

theorem quarter_product (X : ℕ) :
    (X:ℝ) ^ (1/4:ℝ) * Real.sqrt X = (X:ℝ) ^ (3/4:ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num)]
  norm_num

theorem J_times_level {X : ℕ} (hx : 256 ≤ X) :
    (X.sqrt:ℝ) * level X ≤ scale X := by
  refine le_trans ?_ (scale_mono hx)
  rw [← quarter_product, mul_comm (X.sqrt:ℝ)]
  exact mul_le_mul (level_le hx) (J_le X) (by positivity) (by positivity)

theorem sqrt_J_times_sqrt {X : ℕ} (hx : 256 ≤ X) :
    Real.sqrt X.sqrt * Real.sqrt X ≤ scale X := by
  refine le_trans ?_ (scale_mono hx)
  rw [← quarter_product]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by rw [quarter_sq]; exact J_le _⟩

theorem level_tail {X : ℕ} (hx : 256 ≤ X) :
    (X:ℝ) / (level X + 1 : ℝ) ≤ scale X := by
  have hp : (0:ℝ) < X := lt_of_lt_of_le zero_lt_one (x_ge hx)
  have ht : (X:ℝ) ^ (244/1000:ℝ) < (level X:ℝ) + 1 := Nat.lt_floor_add_one _
  rw [div_le_iff₀ (by positivity)]
  calc
    (X:ℝ) = scale X * (X:ℝ) ^ (244/1000:ℝ) := by
      rw [scale, ← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left ht.le (scale_nonneg X)

theorem bound_add {X : ℕ} {E : ℝ} (hx : 256 ≤ X) (hE : 0 < E) :
    E * Real.sqrt X.sqrt * Real.sqrt X * logs X ^ 3 +
    30 * logs X ^ 2 * ((X:ℝ) / (level X + 1 : ℝ)) +
    60 * (X.sqrt:ℝ) * level X * logs X ^ 2 ≤ (E + 90) * budget X := by
  have hr := one_le_logs (show 10 ≤ X by omega)
  have hr0 := zero_le_one.trans hr
  have h23 : logs X ^ 2 ≤ logs X ^ 3 := by gcongr; norm_num
  have hs := scale_nonneg X
  have h₁ := mul_le_mul_of_nonneg_right (sqrt_J_times_sqrt hx)
    (show 0 ≤ E * logs X ^ 3 by positivity)
  have h₂ := mul_le_mul (level_tail hx) h23 (sq_nonneg _) hs
  have h₃ := mul_le_mul (J_times_level hx) h23 (sq_nonneg _) hs
  unfold budget
  linarith only [h₁,h₂,h₃]

theorem prime_minus_model (grh : SingleN2sSelberg.GRHProp) :
    ∃ C : ℝ, 0 < C ∧ ∀ X A B : ℕ, 256 ≤ X → 1000 * X.sqrt ≤ A → B ≤ X →
      ∀ θ : ℝ, ‖block pw θ A B - block (model (level X)) θ A B‖ ≤ C * budget X := by
  obtain ⟨E,hE,h⟩ := prime_approx grh
  refine ⟨E+90,by positivity,?_⟩
  intro X A B hx hA hB θ
  have hj : 1 ≤ X.sqrt := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hJX := Nat.sqrt_le_self X
  have hX : 10 ≤ X := by omega
  obtain ⟨q,a,hq,hqJ,ha,hβ⟩ := dirichlet_approx θ X.sqrt hj
  let β := θ - (a:ℝ)/q
  have he : (a:ℝ)/q + β = θ := by dsimp [β]; ring
  have hp := h X X.sqrt q a β A B hX (J_lower hx) hJX hq hqJ ha hβ hA hB
  have hm := model_approx A B hX hJX (level_small hx) hq hqJ ha (β := β) hβ
  rw [he] at hp hm
  have ht := tail_main (Q := level X) (A := A) hX hq (hqJ.trans hJX) hB β
  let V := if q ≤ level X then coeff q * geom A B β else 0
  calc
    _ ≤ ‖block pw θ A B - V‖ + ‖V - block (model (level X)) θ A B‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      rw [norm_sub_rev V]
      have h1 := norm_sub_le_norm_sub_add_norm_sub (block pw θ A B) (coeff q * geom A B β) V
      exact (add_le_add (h1.trans (add_le_add hp ht)) hm).trans (bound_add hx hE)

end PCFourier
