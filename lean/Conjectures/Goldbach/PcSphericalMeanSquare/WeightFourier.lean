import Conjectures.Goldbach.PcSphericalMeanSquare.ModelBounds
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseErhPrimeMobiusFourier

namespace SphMS
noncomputable section
open Finset
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical

namespace PCSphere

def e_fn (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem e_fn_eq_ee (x : ℝ) : e_fn x = ee x :=
  PCFourier.ee_spec x

theorem abel_ioc_bound {A : ℕ} (k : ℕ) (w : ℕ → ℝ) (a : ℕ → ℂ) {U : ℝ}
    (_hU : 0 ≤ U)
    (hw_nn : ∀ x ∈ Ioc A (A + k), 0 ≤ w x)
    (hw_anti : ∀ x, A < x → x < A + k → w (x + 1) ≤ w x)
    (hS : ∀ B, A ≤ B → B ≤ A + k → ‖∑ x ∈ Ioc A B, a x‖ ≤ U) :
    ‖∑ x ∈ Ioc A (A + k), ((w x : ℝ) : ℂ) * a x‖ ≤
      (if k = 0 then 0 else w (A + 1)) * U := by
  induction k generalizing w with
  | zero =>
    simp
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst k
      have hioc : Ioc A (A + 1) = {A + 1} := by
        ext x
        simp only [mem_Ioc, mem_singleton]
        omega
      have h1 := hS (A + 1) (by omega) (by omega)
      rw [hioc, sum_singleton] at h1 ⊢
      simp only [Nat.succ_ne_zero, ite_false]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hw_nn (A + 1) (by rw [hioc]; exact mem_singleton_self _))]
      exact mul_le_mul_of_nonneg_left h1
        (hw_nn (A + 1) (by rw [hioc]; exact mem_singleton_self _))
    · simp only [Nat.succ_ne_zero, hk0, ite_false] at ih ⊢
      let M := A + k
      let S : ℕ → ℂ := fun B => ∑ x ∈ Ioc A B, a x
      have hid : ∑ x ∈ Ioc A (M + 1), ((w x : ℝ) : ℂ) * a x =
          (∑ x ∈ Ioc A M, (((w x - w (M + 1)) : ℝ) : ℂ) * a x) +
          ((w (M + 1) : ℝ) : ℂ) * S (M + 1) := by
        have h1 : Ioc A (M + 1) = insert (M + 1) (Ioc A M) := by
          ext x
          simp only [mem_Ioc, mem_insert]
          omega
        have hnot : M + 1 ∉ Ioc A M := by simp [mem_Ioc]
        dsimp only [S]
        rw [h1, sum_insert hnot, sum_insert hnot, mul_add]
        have hsplit : ∑ x ∈ Ioc A M, ((w x : ℝ) : ℂ) * a x =
            (∑ x ∈ Ioc A M, (((w x - w (M + 1)) : ℝ) : ℂ) * a x) +
            ∑ x ∈ Ioc A M, ((w (M + 1) : ℝ) : ℂ) * a x := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun x _ => ?_
          push_cast
          ring
        rw [hsplit, ← mul_sum]
        ring
      let w' : ℕ → ℝ := fun x => w x - w (M + 1)
      have hw'_nn : ∀ x ∈ Ioc A M, 0 ≤ w' x := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := mem_Ioc.mp hx
        dsimp only [w']
        have hmono : ∀ d : ℕ, x + d ≤ M + 1 → w (x + d) ≤ w x := by
          intro d
          induction d with
          | zero => intro _; simp
          | succ d ihd =>
            intro hd
            exact (hw_anti (x + d) (by omega) (by dsimp [M] at hd; omega)).trans (ihd (by omega))
        have hM_le := hmono (M + 1 - x) (by omega)
        rw [show x + (M + 1 - x) = M + 1 by omega] at hM_le
        linarith
      have hw'_anti : ∀ x, A < x → x < M → w' (x + 1) ≤ w' x := by
        intro x hx1 hx2
        dsimp only [w']
        have := hw_anti x hx1 (by dsimp [M] at hx2 ⊢; omega)
        linarith
      have hih := ih w' hw'_nn hw'_anti (fun B h1 h2 => hS B h1 (by omega))
      have hSM := hS (M + 1) (by dsimp [M]; omega) (by dsimp [M]; omega)
      have hwM_nn : 0 ≤ w (M + 1) := hw_nn (M + 1) (mem_Ioc.mpr ⟨by dsimp [M]; omega, le_rfl⟩)
      rw [show A + (k + 1) = M + 1 by dsimp [M]; omega, hid]
      refine (norm_add_le _ _).trans ?_
      have hsecond : ‖((w (M + 1) : ℝ) : ℂ) * S (M + 1)‖ ≤ w (M + 1) * U := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwM_nn]
        exact mul_le_mul_of_nonneg_left hSM hwM_nn
      calc
        ‖∑ x ∈ Ioc A M, ((w' x : ℝ) : ℂ) * a x‖ + ‖((w (M + 1) : ℝ) : ℂ) * S (M + 1)‖
          ≤ w' (A + 1) * U + w (M + 1) * U := add_le_add hih hsecond
        _ = w (A + 1) * U := by dsimp [w']; ring

theorem f0_eq_residual_re (b h x : ℕ) :
    ((f0 b h x : ℝ) : ℂ) = PCFourier.residual (b ^ h) (Z_cut b h) x := by
  unfold f0 P0 M0 PCFourier.residual
  have hZ : PCFourier.cutoff b h = Z_cut b h := rfl
  have hQ : PCFourier.level (b ^ h) = Q_cut (b ^ h) := rfl
  have hpw : ((P_wt x : ℝ) : ℂ) = PCFourier.pw x := rfl
  split_ifs with hm
  · push_cast
    rw [hpw, ← model_eq_LambdaQR, hQ]
  · simp

theorem residual_grid_fourier_bound
    (grh : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (b : ℕ) (hb : 100 ≤ b) :
    ∃ h_four : ℕ, 8 ≤ h_four ∧ ∀ (h : ℕ), h_four ≤ h →
      let X : ℕ := b ^ h
      ∀ F : ℕ → ℝ, (F = f0 b h ∨ F = f0_w b h) →
        ∀ j ∈ range X,
          ‖((X : ℂ)⁻¹) * ∑ x ∈ range X, ((F x : ℝ) : ℂ) *
            e_fn ((j : ℝ) * (x : ℝ) / (X : ℝ))‖ ≤
            (X : ℝ) ^ (-(243 / 1000 : ℝ)) := by
  obtain ⟨C, hC, hpm⟩ := PCFourier.prime_minus_model grh
  have hlogb_pos : 0 < Real.log (b : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  let rate_h : ℝ := Real.log (b : ℝ) / 2000
  have hrate_pos : 0 < rate_h := by positivity
  let K_abs : ℝ := 54 * C * (Real.log (b : ℝ)) ^ 3 * 6 / rate_h ^ 3
  obtain ⟨H₁, hH₁⟩ := exists_nat_gt (Real.log (max 1 K_abs) / rate_h)
  refine ⟨max 100 H₁, by omega, ?_⟩
  intro h hh X F hF j _
  have hh100 : 100 ≤ h := (le_max_left 100 H₁).trans hh
  have hh8 : 8 ≤ h := by omega
  have hhH₁ : H₁ ≤ h := (le_max_right 100 H₁).trans hh
  have hX256 : 256 ≤ X := by
    dsimp [X]
    calc
      256 ≤ 100 ^ 8 := by decide
      _ ≤ b ^ 8 := Nat.pow_le_pow_left hb 8
      _ ≤ b ^ h := Nat.pow_le_pow_right (by omega) hh8
  have hX_pos : 0 < X := by omega
  let Z := Z_cut b h
  have hZ_pos : 1 ≤ Z := Nat.one_le_pow _ b (by omega)
  have hZ_lt_X : Z < X := by
    dsimp [Z, Z_cut, X]
    apply Nat.pow_lt_pow_right (by omega : 1 < b)
    have h100 : (100 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh100
    have hle : ((Nat.ceil ((985 : ℝ) * (h : ℝ) / 1000) : ℕ) : ℝ) < (h : ℝ) := by
      refine lt_of_lt_of_le (Nat.ceil_lt_add_one (by positivity)) ?_
      linarith
    exact_mod_cast hle
  let θ : ℝ := (j : ℝ) / (X : ℝ)
  have hphase : ∀ x : ℕ, (j : ℝ) * (x : ℝ) / (X : ℝ) = (x : ℝ) * θ := by
    intro x; dsimp [θ]; ring
  let a_seq : ℕ → ℂ := fun x =>
    (PCFourier.pw x - PCFourier.model (PCFourier.level X) x) * ee ((x : ℝ) * θ)
  have hA_cut : 1000 * X.sqrt ≤ Z - 1 := by
    have := PCFourier.cutoff_large hb hh8
    simpa only [X, Z, Z_cut, PCFourier.cutoff] using this
  have hS_bound : ∀ B : ℕ, Z - 1 ≤ B → B ≤ X - 1 →
      ‖∑ x ∈ Ioc (Z - 1) B, a_seq x‖ ≤ C * PCFourier.budget X := by
    intro B _ hBX
    have hB_le : B ≤ X := hBX.trans (Nat.sub_le X 1)
    have heq_blk : (∑ x ∈ Ioc (Z - 1) B, a_seq x) =
        PCFourier.block PCFourier.pw θ (Z - 1) B -
        PCFourier.block (PCFourier.model (PCFourier.level X)) θ (Z - 1) B := by
      unfold PCFourier.block a_seq
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_comm θ (x : ℝ)]
      ring
    rw [heq_blk]
    exact hpm X (Z - 1) B hX256 hA_cut hB_le θ
  have hioc_eq : (range X).filter (fun x => Z ≤ x ∧ x < X) = Ioc (Z - 1) (X - 1) := by
    ext x
    rw [mem_filter, mem_range, mem_Ioc]
    omega
  have hunnorm : ‖∑ x ∈ range X, ((F x : ℝ) : ℂ) * e_fn ((j : ℝ) * (x : ℝ) / (X : ℝ))‖ ≤
      2 * C * PCFourier.budget X := by
    have hrew : (∑ x ∈ range X, ((F x : ℝ) : ℂ) * e_fn ((j : ℝ) * (x : ℝ) / (X : ℝ))) =
        ∑ x ∈ range X, ((F x : ℝ) : ℂ) * ee ((x : ℝ) * θ) := by
      refine sum_congr rfl fun x _ => ?_
      rw [e_fn_eq_ee, hphase]
    rw [hrew]
    rcases hF with rfl | rfl
    · have hsum_eq : (∑ x ∈ range X, ((f0 b h x : ℝ) : ℂ) * ee ((x : ℝ) * θ)) =
          ∑ x ∈ Ioc (Z - 1) (X - 1), a_seq x := by
        have h1 : (∑ x ∈ range X, ((f0 b h x : ℝ) : ℂ) * ee ((x : ℝ) * θ)) =
            ∑ x ∈ (range X).filter (fun x => Z ≤ x ∧ x < X), a_seq x := by
          rw [sum_filter]
          refine sum_congr rfl fun x _ => ?_
          rw [f0_eq_residual_re]
          unfold PCFourier.residual a_seq
          dsimp only [X, Z]
          split_ifs <;> ring
        rwa [hioc_eq] at h1
      rw [hsum_eq]
      have h1 := hS_bound (X - 1) (by omega) le_rfl
      have hbud_nn : 0 ≤ PCFourier.budget X := PCFourier.budget_nonneg hX256
      nlinarith
    · let w_fn : ℕ → ℝ := fun x => Real.log (X : ℝ) / Real.log (x : ℝ)
      have hsum_eq : (∑ x ∈ range X, ((f0_w b h x : ℝ) : ℂ) * ee ((x : ℝ) * θ)) =
          ∑ x ∈ Ioc (Z - 1) (X - 1), ((w_fn x : ℝ) : ℂ) * a_seq x := by
        have h1 : (∑ x ∈ range X, ((f0_w b h x : ℝ) : ℂ) * ee ((x : ℝ) * θ)) =
            ∑ x ∈ (range X).filter (fun x => Z ≤ x ∧ x < X), ((w_fn x : ℝ) : ℂ) * a_seq x := by
          rw [sum_filter]
          refine sum_congr rfl fun x _ => ?_
          rw [f0_w_eq_mul, Complex.ofReal_mul, f0_eq_residual_re]
          unfold omega_wt PCFourier.residual a_seq w_fn
          dsimp only [X, Z]
          split_ifs <;> ring
        rwa [hioc_eq] at h1
      let k := X - Z
      have hk_eq : (Z - 1) + k = X - 1 := by dsimp [k]; omega
      rw [hsum_eq, ← hk_eq]
      have hZ_gt1 : 1 < Z := by
        dsimp [Z, Z_cut]
        have hkZ : Nat.ceil ((985 : ℝ) * (h : ℝ) / 1000) ≠ 0 := by
          have : (0 : ℝ) < (985 : ℝ) * (h : ℝ) / 1000 := by positivity
          exact (Nat.ceil_pos.mpr this).ne'
        exact lt_of_lt_of_le (by omega : 1 < b) (Nat.le_self_pow hkZ b)
      have hw_nn : ∀ x ∈ Ioc (Z - 1) ((Z - 1) + k), 0 ≤ w_fn x := by
        intro x hx
        have hxZ : Z ≤ x := by have := (mem_Ioc.mp hx).1; omega
        have hx1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast lt_of_lt_of_le hZ_gt1 hxZ
        have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
        exact div_nonneg (Real.log_nonneg hX1) (Real.log_pos hx1).le
      have hw_anti : ∀ x, Z - 1 < x → x < (Z - 1) + k → w_fn (x + 1) ≤ w_fn x := by
        intro x hx1 _
        have hxZ : Z ≤ x := by omega
        have hx_gt1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast lt_of_lt_of_le hZ_gt1 hxZ
        have hx1_gt1 : (1 : ℝ) < ((x + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < x + 1)
        have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
        dsimp only [w_fn]
        exact div_le_div_of_nonneg_left (Real.log_nonneg hX1) (Real.log_pos hx_gt1)
          (Real.log_le_log (lt_trans zero_lt_one hx_gt1) (by exact_mod_cast (Nat.le_succ x)))
      have hbud_nn : 0 ≤ PCFourier.budget X := PCFourier.budget_nonneg hX256
      have hab := abel_ioc_bound k w_fn a_seq (mul_nonneg hC.le hbud_nn) hw_nn hw_anti
        (fun B h1 h2 => hS_bound B h1 (by omega))
      have hZ_sub : Z - 1 + 1 = Z := by omega
      have hwZ_le2 : w_fn Z ≤ 2 := by
        have hom := (omega_wt_bounds (b := b) (h := h) (x := Z) hb (by omega)).2
        unfold omega_wt at hom
        have hmem : Z ≤ Z ∧ Z < b ^ h := ⟨le_rfl, hZ_lt_X⟩
        rw [ite_eq_left_iff.mpr fun hc => (hc hmem).elim] at hom
        exact hom
      have hk_ne : k ≠ 0 := by dsimp [k]; omega
      rw [ite_eq_right_iff.mpr fun hc => (hk_ne hc).elim, hZ_sub] at hab
      exact hab.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hwZ_le2 (by positivity))
  have hnorm_step : ‖(X : ℂ)⁻¹ * ∑ x ∈ range X, ((F x : ℝ) : ℂ) * e_fn ((j : ℝ) * (x : ℝ) / (X : ℝ))‖ ≤
      27 * (2 * C) * (X : ℝ) ^ (-(244 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ (3 : ℝ) := by
    have hX_posR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX_pos
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left hunnorm (by positivity)).trans_eq ?_
    rw [PCFourier.budget, PCFourier.scale, PCFourier.logs, sub_eq_add_neg,
      Real.rpow_add hX_posR, Real.rpow_one,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
    ring
  refine hnorm_step.trans ?_
  have hX_posR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX_pos
  have hsplit_rpow : (X : ℝ) ^ (-(244 / 1000 : ℝ)) =
      (X : ℝ) ^ (-(1 / 1000 : ℝ)) * (X : ℝ) ^ (-(243 / 1000 : ℝ)) := by
    rw [← Real.rpow_add hX_posR]
    norm_num
  rw [hsplit_rpow]
  have hfac_le1 : 27 * (2 * C) * (X : ℝ) ^ (-(1 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ (3 : ℝ) ≤ 1 := by
    have hlogX : Real.log (X : ℝ) = (h : ℝ) * Real.log (b : ℝ) := by
      dsimp [X]; rw [Nat.cast_pow, Real.log_pow]
    have hrpow_exp : (X : ℝ) ^ (-(1 / 1000 : ℝ)) = Real.exp (-2 * rate_h * (h : ℝ)) := by
      rw [Real.rpow_def_of_pos hX_posR, hlogX]
      congr 1
      dsimp [rate_h]
      ring
    have hrpow3 : (Real.log (X : ℝ)) ^ (3 : ℝ) = (h : ℝ) ^ 3 * (Real.log (b : ℝ)) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hlogX, mul_pow]
    rw [hrpow_exp, hrpow3]
    have hexp3 := Real.pow_div_factorial_le_exp (rate_h * (h : ℝ)) (by positivity) 3
    have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac3, div_le_iff₀ (by norm_num : (0 : ℝ) < 6), mul_pow] at hexp3
    have hh3 : (h : ℝ) ^ 3 ≤ (6 / rate_h ^ 3) * Real.exp (rate_h * (h : ℝ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have hH_gt : Real.log (max 1 K_abs) < rate_h * (h : ℝ) := by
      have h1 : Real.log (max 1 K_abs) < (H₁ : ℝ) * rate_h := (div_lt_iff₀ hrate_pos).mp hH₁
      have h2 : (H₁ : ℝ) ≤ (h : ℝ) := by exact_mod_cast hhH₁
      nlinarith
    have hK_le_exp : K_abs ≤ Real.exp (rate_h * (h : ℝ)) := by
      have hmax_pos : 0 < max 1 K_abs := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      exact (le_max_right 1 K_abs).trans ((Real.log_lt_iff_lt_exp hmax_pos).mp hH_gt).le
    calc
      27 * (2 * C) * Real.exp (-2 * rate_h * (h : ℝ)) * ((h : ℝ) ^ 3 * (Real.log (b : ℝ)) ^ 3)
        ≤ 54 * C * (Real.log (b : ℝ)) ^ 3 * ((6 / rate_h ^ 3) * Real.exp (rate_h * (h : ℝ))) *
            Real.exp (-2 * rate_h * (h : ℝ)) := by
          have : 0 ≤ 54 * C * (Real.log (b : ℝ)) ^ 3 * Real.exp (-2 * rate_h * (h : ℝ)) := by positivity
          nlinarith
      _ = K_abs * Real.exp (-rate_h * (h : ℝ)) := by
          rw [show 54 * C * (Real.log (b : ℝ)) ^ 3 * ((6 / rate_h ^ 3) * Real.exp (rate_h * (h : ℝ))) *
            Real.exp (-2 * rate_h * (h : ℝ)) =
            K_abs * (Real.exp (rate_h * (h : ℝ)) * Real.exp (-2 * rate_h * (h : ℝ))) by
              dsimp [K_abs]; ring, ← Real.exp_add]
          ring_nf
      _ ≤ Real.exp (rate_h * (h : ℝ)) * Real.exp (-rate_h * (h : ℝ)) :=
          mul_le_mul_of_nonneg_right hK_le_exp (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  calc
    27 * (2 * C) * ((X : ℝ) ^ (-(1 / 1000 : ℝ)) * (X : ℝ) ^ (-(243 / 1000 : ℝ))) * (Real.log (X : ℝ)) ^ (3 : ℝ)
      = (27 * (2 * C) * (X : ℝ) ^ (-(1 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ (3 : ℝ)) *
          (X : ℝ) ^ (-(243 / 1000 : ℝ)) := by ring
    _ ≤ 1 * (X : ℝ) ^ (-(243 / 1000 : ℝ)) :=
        mul_le_mul_of_nonneg_right hfac_le1 (by positivity)
    _ = (X : ℝ) ^ (-(243 / 1000 : ℝ)) := one_mul _

end PCSphere
end
end SphMS
