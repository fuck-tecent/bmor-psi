import Mathlib
import Conjectures.Goldbach.KcOmegaWindowPoisson.TypeIIRamare
import Conjectures.Goldbach.KcOmegaWindowPoisson.TypeIIMinusMinorB
import Conjectures.Goldbach.KcOmegaWindowPoisson.TypeIIMinusMajorB

namespace KcOmegaWindowPoisson

open Complex Real Filter Metric Set ArithmeticFunction
open GoldbachQuasiRh GoldbachTypeI GoldbachVaughan GoldbachMod8a
open GoldbachSubexp GoldbachSubexpMajor GoldbachMod8bSubexp
open GoldbachVaughanComp GoldbachMod8aComp
open KcOmegaWindowPoisson.TypeIIMinusMinor KcOmegaWindowPoisson.TypeIIMinusMajor
open scoped BigOperators Classical ArithmeticFunction.Moebius Topology

noncomputable section

/-! ### 1. Fixed-shift exponential threshold helper -/

private lemma h_le_exp_two_cbrt_log {h x : ℕ} (hh : 1 ≤ h)
    (hx_exp : ⌈Real.exp ((max (1 : ℝ) (Real.log (h : ℝ))) ^ (3 : ℕ))⌉₊ + 1 ≤ x) :
    (h : ℝ) ≤ Real.exp (2 * (Real.log (x : ℝ)) ^ ((1 : ℝ) / 3)) := by
  let Lh : ℝ := max (1 : ℝ) (Real.log (h : ℝ))
  have hLh_pos : 0 < Lh := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hexp_le : Real.exp (Lh ^ (3 : ℕ)) ≤ (x : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (Lh ^ (3 : ℕ))⌉₊ ≤ x by dsimp only [Lh]; omega))
  have hlog_ge : Lh ^ (3 : ℕ) ≤ Real.log (x : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at h1
  have hcbrt : Lh ≤ (Real.log (x : ℝ)) ^ ((1 : ℝ) / 3) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg hLh_pos.le 3) hlog_ge (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
    have h2 : (Lh ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = Lh := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLh_pos.le]
      norm_num
    linarith
  have hlogh_le : Real.log (h : ℝ) ≤ 2 * (Real.log (x : ℝ)) ^ ((1 : ℝ) / 3) := by
    have hle_Lh : Real.log (h : ℝ) ≤ Lh := le_max_right _ _
    linarith
  calc (h : ℝ) = Real.exp (Real.log (h : ℝ)) := (Real.exp_log hhpos).symm
    _ ≤ Real.exp (2 * (Real.log (x : ℝ)) ^ ((1 : ℝ) / 3)) := Real.exp_le_exp.mpr hlogh_le

/-! ### 2. Positive-shift dyadic-box Type II bound for `F_J flat x h k J z_c (m * n + h)` -/

private lemma typeII_box_plus_bound (h : ℕ) (hh : 1 ≤ h) (A_box : ℝ) (hA : 1 ≤ A_box) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ x0 : ℕ, max 256 (4 * h + 1) ≤ x0 ∧
      ∀ (x M N : ℕ) (J : Finset ℕ) (flat : Bool) (z_c : ℂ),
        x0 ≤ x → ‖z_c‖ ≤ 1 →
        1 ≤ M → 1 ≤ N → x ≤ 4 * (M * N) → M * N ≤ 2 * x →
        ((M * N : ℕ) : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) ≤ (M : ℝ) →
        ((M * N : ℕ) : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) ≤ (N : ℝ) →
        J ∈ (Finset.range (q6j x)).powersetCard (3 * k) →
        ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
          if x < m * n ∧ m * n ≤ 2 * x then
            (((ArithmeticFunction.moebius m : ℝ) * q07 (q1n x) h m : ℝ) : ℂ) *
            ((q5i (q6k (1 / 2 : ℝ) x) n * q07 (q1n x) h n : ℝ) : ℂ) *
            F_J flat x h k J z_c (m * n + h)
          else 0‖ ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ A_box := by
  let A_q : ℝ := 2 * A_box + 20
  obtain ⟨k, hk, A0, hA0, x_min, _, hMinor⟩ :=
    qfy_subexp (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      grh_half 1 (by norm_num) zero_le_one (by norm_num : (0 : ℝ) ≤ 2) A_q
  obtain ⟨C_rm, hCrm, hRemove⟩ := qks
  obtain ⟨x_maj, _, hMajor⟩ :=
    qfx_subexp_inst k hk hA0 (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 5) A_q
  obtain ⟨x_mert, _, hMert⟩ :=
    q56 (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) grh_half
  set C_pre : ℝ := 6 * 5 * C_rm * (1 + (3 : ℝ) ^ k * (4 * (k : ℝ) + 4) *
    Real.sqrt (18 * (2 : ℝ) ^ A_q)) + 6 * 5 * C_rm * 4 + 72 * 8 + 16 with hCpre_def
  obtain ⟨x_e10, _, hL_exp10⟩ :=
    exists_poly_log_le_exp_rpow (12 * (k : ℝ) * (C_pre + 1) + 1) (A_box + 8) (1 / 10 : ℝ)
      (by positivity) (by norm_num)
  obtain ⟨x_z1, _, hZ_pow1⟩ :=
    exists_exp_log_rpow_le_rpow (4 * (C_pre + 1)) (3 / 10 : ℝ) (q0z (1 / 2 : ℝ) / 4)
      (by positivity) (by norm_num) (by norm_num) (by unfold q0z; norm_num)
  obtain ⟨x_z2, _, hZ_pow2⟩ :=
    exists_exp_log_rpow_le_rpow 8 (3 / 10 : ℝ) (1 / (4 * (k : ℝ)))
      (by norm_num) (by norm_num) (by norm_num) (by positivity)
  obtain ⟨x_p1, _, hL_pow1⟩ :=
    exists_poly_log_le_rpow (256 * (C_pre + 1)) (A_box + 8) (1 / 2 : ℝ) (by positivity) (by norm_num)
  obtain ⟨x_p2, _, hL_pow2⟩ :=
    exists_poly_log_le_rpow (16 * (C_pre + 1)) (A_box + 8) (q0z (1 / 2 : ℝ) / 4)
      (by positivity) (by unfold q0z; norm_num)
  set x_exp : ℕ := ⌈Real.exp (C_pre + 16)⌉₊ + 1 with hx_exp_def
  set x_hexp : ℕ := ⌈Real.exp ((max (1 : ℝ) (Real.log (h : ℝ))) ^ (3 : ℕ))⌉₊ + 1 with hx_hexp_def
  set x0 : ℕ := max (max (max x_min x_maj) (max x_mert x_e10))
    (max (max x_z1 x_z2) (max (max x_p1 x_p2) (max (max 256 (4 * h + 1)) (max x_exp x_hexp)))) with hx0_def
  have hx0_lo : max 256 (4 * h + 1) ≤ x0 := by
    exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨k, hk, x0, hx0_lo, fun x M N J flat z_c hx hz hM hN hMN_lo hMN_hi hM_ge hN_ge hJ => ?_⟩
  have h1 : max (max x_min x_maj) (max x_mert x_e10) ≤ x := (le_max_left _ _).trans hx
  have h2 : max (max x_z1 x_z2)
      (max (max x_p1 x_p2) (max (max 256 (4 * h + 1)) (max x_exp x_hexp))) ≤ x := (le_max_right _ _).trans hx
  have hxmin : x_min ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans h1)
  have hxmaj : x_maj ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans h1)
  have hxmert : x_mert ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans h1)
  have hxe10 : x_e10 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans h1)
  have hxz1 : x_z1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans h2)
  have hxz2 : x_z2 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans h2)
  have hxp1 : x_p1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans h2))
  have hxp2 : x_p2 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans h2))
  have hx_base : max 256 (4 * h + 1) ≤ x :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h2))
  have hx256 : 256 ≤ x := (le_max_left _ _).trans hx_base
  have hx4h : 4 * h + 1 ≤ x := (le_max_right _ _).trans hx_base
  have hx_exps : max x_exp x_hexp ≤ x :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h2))
  have hxexp : x_exp ≤ x := (le_max_left _ _).trans hx_exps
  have hxhexp : x_hexp ≤ x := (le_max_right _ _).trans hx_exps
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hMNpos : (0 : ℝ) < ((M * N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM hN
  have hC16 : 16 ≤ C_pre := by
    rw [hCpre_def]
    linarith [show 0 ≤ 6 * 5 * C_rm * (1 + (3 : ℝ) ^ k * (4 * (k : ℝ) + 4) *
      Real.sqrt (18 * (2 : ℝ) ^ A_q)) + 6 * 5 * C_rm * 4 + 72 * 8 by positivity]
  have hL_ge : C_pre + 16 ≤ Real.log (x : ℝ) := by
    have hle : Real.exp (C_pre + 16) ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (C_pre + 16)⌉₊ ≤ x by rw [hx_exp_def] at hxexp; omega))
    calc C_pre + 16 = Real.log (Real.exp (C_pre + 16)) := (Real.log_exp _).symm
      _ ≤ Real.log (x : ℝ) := Real.log_le_log (Real.exp_pos _) hle
  have hL4 : 4 ≤ Real.log (x : ℝ) := by linarith
  have hLpos : 0 < Real.log (x : ℝ) := by linarith
  have hLMN_lo : (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ Real.log ((M * N : ℕ) : ℝ) := by
    have hlog4 : Real.log 4 ≤ (1 / 2 : ℝ) * Real.log (x : ℝ) := by
      have h4_le : (4 : ℝ) ≤ (256 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (256 : ℝ) = (16 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      have hx_le := h4_le.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hx256 : (256 : ℝ) ≤ (x : ℝ)) (by norm_num))
      have hl := Real.log_le_log (by norm_num) hx_le
      rwa [Real.log_rpow hxpos] at hl
    have hx4 : (x : ℝ) / 4 ≤ ((M * N : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      linarith [show (x : ℝ) ≤ 4 * ((M * N : ℕ) : ℝ) by exact_mod_cast hMN_lo]
    have hl := Real.log_le_log (by positivity) hx4
    rw [Real.log_div hxpos.ne' (by norm_num)] at hl
    linarith
  have hLMN_hi : Real.log ((M * N : ℕ) : ℝ) ≤ 2 * Real.log (x : ℝ) := by
    have hsq : M * N ≤ x ^ 2 := by rw [sq]; nlinarith only [hMN_hi, hx256]
    have hl := Real.log_le_log hMNpos (by exact_mod_cast hsq : ((M * N : ℕ) : ℝ) ≤ (x : ℝ) ^ (2 : ℕ))
    rwa [Real.log_pow] at hl
  have hh_le_x2 : h ≤ x ^ 2 := by rw [sq]; nlinarith only [hx4h, hx256]
  have hh_le_exp : (h : ℝ) ≤ Real.exp (2 * (Real.log (x : ℝ)) ^ ((1 : ℝ) / 3)) :=
    h_le_exp_two_cbrt_log hh (by rw [hx_hexp_def] at hxhexp; exact hxhexp)
  obtain ⟨hV_pos, hV_le⟩ := q27_bounds hJ (hMert x h hxmert hh hh_le_x2)
  let α0 : ℕ → ℂ := fun m => (((ArithmeticFunction.moebius m : ℝ) * q07 (q1n x) h m : ℝ) : ℂ)
  let β0 : ℕ → ℂ := fun n => ((q5i (q6k (1 / 2 : ℝ) x) n * q07 (q1n x) h n : ℝ) : ℂ)
  let W : ℕ → ℕ → ℂ := fun m n => F_J flat x h k J z_c (m * n + h)
  have hα0_bd : ∀ m ∈ Finset.Ioc M (2 * M), ‖α0 m‖ ≤ 1 := by
    intro m _
    dsimp only [α0]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hmu : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
    exact (mul_le_mul hmu (q8u (q1n x) h m) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hβ0_bd : ∀ n ∈ Finset.Ioc N (2 * N), ‖β0 n‖ ≤ (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) := by
    intro n hn
    dsimp only [β0]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hq5 : |q5i (q6k (1 / 2 : ℝ) x) n| ≤ Real.log (n : ℝ) := by
      rw [abs_of_nonneg (qp7 _ _)]
      exact qp6 hn1
    have hn_le_4x : n ≤ 4 * x := by
      have hn2 := (Finset.mem_Ioc.mp hn).2
      have hN_le : N ≤ M * N := Nat.le_mul_of_pos_left N hM
      omega
    have hn_le_x4 : n ≤ x ^ 4 := by
      calc n ≤ 4 * x := hn_le_4x
        _ ≤ x * x := Nat.mul_le_mul_right x (by omega)
        _ = x ^ 2 := (sq x).symm
        _ ≤ x ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hlogn : Real.log (n : ℝ) ≤ 4 * Real.log (x : ℝ) := by
      have hl := Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hn_le_x4 : (n : ℝ) ≤ (x : ℝ) ^ (4 : ℕ))
      rwa [Real.log_pow] at hl
    calc |q5i (q6k (1 / 2 : ℝ) x) n| * |q07 (q1n x) h n|
        ≤ Real.log (n : ℝ) * 1 :=
          mul_le_mul hq5 (q8u _ _ _) (abs_nonneg _) (Real.log_nonneg (by exact_mod_cast hn1))
      _ ≤ 8 * Real.log ((M * N : ℕ) : ℝ) := by linarith only [hlogn, hLMN_lo]
      _ ≤ (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) := by
          rw [Real.rpow_two]
          have h8 : 8 ≤ Real.log ((M * N : ℕ) : ℝ) := by linarith only [hLMN_lo, hL_ge, hC16]
          nlinarith only [h8]
  have hW_bd : ∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N), ‖W m n‖ ≤ 1 :=
    fun m _ n _ => norm_F_J_le_one hz (m * n + h)
  let K : ℕ := Nat.log 2 ((q1n x) ^ k) + 1
  have hK_a : ∀ a ∈ jx x h k J, a < 2 ^ K := fun a ha =>
    (mem_jx_le_q1n_pow (by omega) hJ ha).trans_lt (Nat.lt_pow_succ_log_self (by norm_num) _)
  obtain ⟨hK_le, h2K_le⟩ := K_param_bounds hx256 hk hMN_lo hL4 (hZ_pow2 x hxz2)
  set B_pure : ℝ := (1 + (3 : ℝ) ^ k * (4 * (k : ℝ) + 4) * Real.sqrt (18 * (2 : ℝ) ^ A_q)) *
    (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) with hBpure_def
  have hB_nn : 0 ≤ B_pure := by positivity
  let T : ℝ := (x : ℝ) ^ (3 : ℕ)
  let T_rm : ℝ := (x : ℝ) ^ (2 : ℕ)
  let B_mellin : ℝ := C_rm * B_pure +
    C_rm * (M : ℝ) * (N : ℝ) * 1 * (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) / T_rm
  have hBox : ∀ t ∈ Set.Icc (-T) T,
      let s : ℂ := ((1 / Real.log (x : ℝ) : ℝ) : ℂ) + (t : ℂ) * I
      ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
        (α0 m * (m : ℂ) ^ (-s)) * (β0 n * (n : ℂ) ^ (-s)) * W m n‖ ≤ B_mellin := by
    intro t ht
    dsimp only
    let σ : ℝ := 1 / Real.log (x : ℝ)
    let αt : ℕ → ℂ := fun m => α0 m * (m : ℂ) ^ (-(t : ℂ) * I)
    let βt : ℕ → ℂ := fun n => β0 n * (n : ℂ) ^ (-(((σ : ℝ) : ℂ) + (t : ℂ) * I))
    have hsplit :
        (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
          (α0 m * (m : ℂ) ^ (-(((σ : ℝ) : ℂ) + (t : ℂ) * I))) *
            (β0 n * (n : ℂ) ^ (-(((σ : ℝ) : ℂ) + (t : ℂ) * I))) * W m n) =
        ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
          (αt m * (m : ℂ) ^ (-(σ : ℂ))) * βt n * W m n := by
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n _ => ?_
      have hmpos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hcp : (m : ℂ) ^ (-(((σ : ℝ) : ℂ) + (t : ℂ) * I)) =
          (m : ℂ) ^ (-(t : ℂ) * I) * (m : ℂ) ^ (-(σ : ℂ)) := by
        rw [← Complex.cpow_add _ _ (by exact_mod_cast hmpos.ne')]
        congr 1; ring
      dsimp only [αt, βt]
      rw [hcp]
      ring
    rw [hsplit]
    have hαt_bd : ∀ m ∈ Finset.Ioc M (2 * M), ‖αt m‖ ≤ 1 := by
      intro m hm
      have hmpos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
      dsimp only [αt]
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hmpos]
      simp only [neg_mul, Complex.neg_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
        Real.rpow_zero, mul_one]
      exact hα0_bd m hm
    have hβt_bd : ∀ n ∈ Finset.Ioc N (2 * N), ‖βt n‖ ≤ (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) := by
      intro n hn
      have hnpos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
      dsimp only [βt]
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hnpos]
      rw [show (-(((σ : ℝ) : ℂ) + (t : ℂ) * I)).re = -σ by simp]
      have hn_le1 : (n : ℝ) ^ (-σ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hnpos)
          (by dsimp only [σ]; linarith [one_div_pos.mpr hLpos])
      exact (mul_le_mul (hβ0_bd n hn) hn_le1 (by positivity) (by positivity)).trans_eq (mul_one _)
    have hβt_supp : ∀ n ∈ Finset.Ioc N (2 * N), βt n ≠ 0 →
        n.Coprime h ∧ ∀ p ∈ n.primeFactors, q1n x < p := by
      intro n _ hne
      have hq07_ne : q07 (q1n x) h n ≠ 0 := fun h0 => hne (by dsimp only [βt, β0]; rw [h0]; simp)
      unfold q07 q2z at hq07_ne
      exact ⟨by by_contra hnc; apply hq07_ne; rw [ite_eq_right hnc, mul_zero],
             by by_contra hnr; apply hq07_ne; rw [ite_eq_right hnr, zero_mul]⟩
    refine hRemove hM hN (by dsimp only [σ]; positivity)
      (by dsimp only [σ]; rw [div_le_one hLpos]; linarith)
      zero_le_one (by positivity) (one_le_pow₀ (by exact_mod_cast (show 1 ≤ x by omega))) hB_nn
      hαt_bd hβt_bd hW_bd fun ξ hξ => ?_
    let v0 : ℝ := ξ - t
    let αp : ℕ → ℂ := fun m =>
      (if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
        q25 (q1n x) m * (m : ℂ) ^ ((v0 : ℂ) * I)
    have hsum_eq :
        (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
          (αt m * (m : ℂ) ^ ((ξ : ℂ) * I)) * βt n * W m n) =
        q5t_plus flat x h k J M N αp βt z_c := by
      unfold q5t_plus
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n _ => ?_
      have hmpos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hcp : (m : ℂ) ^ (-(t : ℂ) * I) * (m : ℂ) ^ ((ξ : ℂ) * I) =
          (m : ℂ) ^ (((v0 : ℝ) : ℂ) * I) := by
        rw [← Complex.cpow_add _ _ (by exact_mod_cast hmpos.ne')]
        congr 1
        dsimp only [v0]
        push_cast
        ring
      dsimp only [αt, αp, W, F_J, α0]
      rw [← alpha_mul_cpow_eq (q1n x) h m v0, ← hcp]
      ring
    rw [hsum_eq]
    have hv0 : |v0| ≤ ((M * N : ℕ) : ℝ) ^ (5 : ℝ) := by
      have hx4 : (x : ℝ) / 4 ≤ ((M * N : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]
        linarith only [show (x : ℝ) ≤ 4 * ((M * N : ℕ) : ℝ) by exact_mod_cast hMN_lo]
      have hx256' : (256 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx256
      calc |ξ - t| ≤ |ξ| + |t| := abs_sub ξ t
        _ ≤ (x : ℝ) ^ (2 : ℕ) + (x : ℝ) ^ (3 : ℕ) := by
            exact add_le_add (abs_le.mpr hξ) (abs_le.mpr ht)
        _ ≤ ((x : ℝ) / 4) ^ (5 : ℕ) := by
            have hx2 : (2048 : ℝ) ≤ (x : ℝ) ^ (2 : ℕ) := by nlinarith only [hx256']
            have hx3 : (x : ℝ) ^ (2 : ℕ) ≤ (x : ℝ) ^ (3 : ℕ) := by
              rw [pow_succ]
              have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
              exact le_mul_of_one_le_right (sq_nonneg (x : ℝ)) hx1
            have h2048 : 2048 * (x : ℝ) ^ (3 : ℕ) ≤ (x : ℝ) ^ (5 : ℕ) := by
              rw [show (5 : ℕ) = 2 + 3 by norm_num, pow_add]
              exact mul_le_mul_of_nonneg_right hx2 (pow_nonneg hxpos.le 3)
            have hdiv5 : ((x : ℝ) / 4) ^ (5 : ℕ) = (x : ℝ) ^ (5 : ℕ) / 1024 := by ring
            linarith only [hx3, h2048, hdiv5]
        _ ≤ ((M * N : ℕ) : ℝ) ^ (5 : ℝ) := by
            rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            exact pow_le_pow_left₀ (by positivity) hx4 5
    have hαp_bd : ∀ m ∈ Finset.Ioc M (2 * M), ‖αp m‖ ≤ 1 := by
      intro m hm
      have hmpos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
      dsimp only [αp]
      rw [← alpha_mul_cpow_eq (q1n x) h m v0, norm_mul, Complex.norm_natCast_cpow_of_pos hmpos]
      simp only [Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.rpow_zero, mul_one]
      exact hα0_bd m hm
    have hαp_supp_r : ∀ m ∈ Finset.Ioc M (2 * M), αp m ≠ 0 → ∀ p ∈ m.primeFactors, q1n x < p := by
      intro m _ hne
      by_contra hnot
      apply hne
      dsimp only [αp, q25]
      rw [ite_eq_right hnot]
      ring
    have hαp_supp : ∀ m ∈ Finset.Ioc M (2 * M), αp m ≠ 0 →
        m.Coprime h ∧ ∀ p ∈ m.primeFactors, q1n x < p :=
      fun m hm hne => ⟨by by_contra hnc; apply hne; dsimp only [αp]; rw [ite_eq_right hnc]; ring,
        hαp_supp_r m hm hne⟩
    refine typeII_pure_plus_bound flat hx256 hh hk hM hN hMN_lo hMN_hi (by omega) hN_ge hJ hC16 hA hL4
      hLMN_lo hLMN_hi hV_pos hV_le (fun j hj => (hMert x h hxmert hh hh_le_x2 j hj).2)
      hK_a hK_le h2K_le (hL_exp10 x hxe10) (hZ_pow1 x hxz1) (hL_pow2 x hxp2)
      hαp_bd hβt_bd hαp_supp_r hz fun j _ => ?_
    have hmaj := hMajor x h M N J βt j v0 hxmaj hh hh_le_exp hM hN hMN_lo hMN_hi
      hM_ge hN_ge hJ hv0 hβt_bd hβt_supp
    have hmin := hMinor x h M N J αp βt j hxmin hh (by omega : h ≤ 1 * x)
      hM hN hMN_lo hMN_hi hM_ge hN_ge hJ hαp_bd hαp_supp hβt_bd hβt_supp
    have hre : q68 x h k J M N αp βt j = (q71 x h k J M N αp βt j A0 + q5c x h k J M N αp βt j A0).re := by
      rw [← qe7]; simp
    rw [hre]
    exact (Complex.re_le_norm _).trans ((norm_add_le _ _).trans (by linarith))
  have hmellin := qno (hx := by omega) hM hN zero_le_one (by positivity)
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ x by omega))) (by dsimp only [B_mellin]; positivity)
    hα0_bd hβ0_bd hW_bd hBox
  exact hmellin.trans (typeII_mellin_combine (k := k) hx256 hMN_hi hCrm hA hB_nn
    hCpre_def hBpure_def hL_ge hLMN_hi (hL_pow1 x hxp1))

/-! ### 3. Negative-shift dyadic-box Type II bound for `F_J flat x h k J z_c (m * n - h)` -/

private lemma typeII_box_minus_bound (h : ℕ) (hh : 1 ≤ h) (A_box : ℝ) (hA : 1 ≤ A_box) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ x0 : ℕ, max 256 (4 * h + 1) ≤ x0 ∧
      ∀ (x M N : ℕ) (J : Finset ℕ) (flat : Bool) (z_c : ℂ),
        x0 ≤ x → ‖z_c‖ ≤ 1 →
        1 ≤ M → 1 ≤ N → x ≤ 4 * (M * N) → M * N ≤ 2 * x →
        ((M * N : ℕ) : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) ≤ (M : ℝ) →
        ((M * N : ℕ) : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) ≤ (N : ℝ) →
        J ∈ (Finset.range (q6j x)).powersetCard (3 * k) →
        ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
          if x < m * n ∧ m * n ≤ 2 * x then
            (((ArithmeticFunction.moebius m : ℝ) * q07 (q1n x) h m : ℝ) : ℂ) *
            ((q5i (q6k (1 / 2 : ℝ) x) n * q07 (q1n x) h n : ℝ) : ℂ) *
            F_J flat x h k J z_c (m * n - h)
          else 0‖ ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ A_box := by
  let A_q : ℝ := 2 * A_box + 20
  obtain ⟨k, hk, A0, hA0, x_min, _, hMinor⟩ :=
    qfy_comp_subexp (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      grh_half 1 (by norm_num) zero_le_one (by norm_num : (0 : ℝ) ≤ 2) A_q
  obtain ⟨C_rm, hCrm, hRemove⟩ := qks
  obtain ⟨x_maj, _, hMajor⟩ :=
    qfx_comp_subexp_inst k hk hA0 (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 5) A_q
  obtain ⟨x_mert, _, hMert⟩ :=
    q56 (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) grh_half
  set C_pre : ℝ := 6 * 5 * C_rm * (1 + (3 : ℝ) ^ k * (4 * (k : ℝ) + 4) *
    Real.sqrt (18 * (2 : ℝ) ^ A_q)) + 6 * 5 * C_rm * 4 + 72 * 8 + 16 with hCpre_def
  obtain ⟨x_e10, _, hL_exp10⟩ :=
    exists_poly_log_le_exp_rpow (12 * (k : ℝ) * (C_pre + 1) + 1) (A_box + 8) (1 / 10 : ℝ)
      (by positivity) (by norm_num)
  obtain ⟨x_z1, _, hZ_pow1⟩ :=
    exists_exp_log_rpow_le_rpow (4 * (C_pre + 1)) (3 / 10 : ℝ) (q0z (1 / 2 : ℝ) / 4)
      (by positivity) (by norm_num) (by norm_num) (by unfold q0z; norm_num)
  obtain ⟨x_z2, _, hZ_pow2⟩ :=
    exists_exp_log_rpow_le_rpow 8 (3 / 10 : ℝ) (1 / (4 * (k : ℝ)))
      (by norm_num) (by norm_num) (by norm_num) (by positivity)
  obtain ⟨x_p1, _, hL_pow1⟩ :=
    exists_poly_log_le_rpow (256 * (C_pre + 1)) (A_box + 8) (1 / 2 : ℝ) (by positivity) (by norm_num)
  obtain ⟨x_p2, _, hL_pow2⟩ :=
    exists_poly_log_le_rpow (16 * (C_pre + 1)) (A_box + 8) (q0z (1 / 2 : ℝ) / 4)
      (by positivity) (by unfold q0z; norm_num)
  set x_exp : ℕ := ⌈Real.exp (C_pre + 16)⌉₊ + 1 with hx_exp_def
  set x_hexp : ℕ := ⌈Real.exp ((max (1 : ℝ) (Real.log (h : ℝ))) ^ (3 : ℕ))⌉₊ + 1 with hx_hexp_def
  set x0 : ℕ := max (max (max x_min x_maj) (max x_mert x_e10))
    (max (max x_z1 x_z2) (max (max x_p1 x_p2) (max (max 256 (4 * h + 1)) (max x_exp x_hexp)))) with hx0_def
  have hx0_lo : max 256 (4 * h + 1) ≤ x0 := by
    exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨k, hk, x0, hx0_lo, fun x M N J flat z_c hx hz hM hN hMN_lo hMN_hi hM_ge hN_ge hJ => ?_⟩
  have h1 : max (max x_min x_maj) (max x_mert x_e10) ≤ x := (le_max_left _ _).trans hx
  have h2 : max (max x_z1 x_z2)
      (max (max x_p1 x_p2) (max (max 256 (4 * h + 1)) (max x_exp x_hexp))) ≤ x := (le_max_right _ _).trans hx
  have hxmin : x_min ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans h1)
  have hxmaj : x_maj ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans h1)
  have hxmert : x_mert ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans h1)
  have hxe10 : x_e10 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans h1)
  have hxz1 : x_z1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans h2)
  have hxz2 : x_z2 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans h2)
  have hxp1 : x_p1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans h2))
  have hxp2 : x_p2 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans h2))
  have hx_base : max 256 (4 * h + 1) ≤ x :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h2))
  have hx256 : 256 ≤ x := (le_max_left _ _).trans hx_base
  have hx4h : 4 * h + 1 ≤ x := (le_max_right _ _).trans hx_base
  have hx_exps : max x_exp x_hexp ≤ x :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h2))
  have hxexp : x_exp ≤ x := (le_max_left _ _).trans hx_exps
  have hxhexp : x_hexp ≤ x := (le_max_right _ _).trans hx_exps
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hMNpos : (0 : ℝ) < ((M * N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM hN
  have hC16 : 16 ≤ C_pre := by
    rw [hCpre_def]
    linarith [show 0 ≤ 6 * 5 * C_rm * (1 + (3 : ℝ) ^ k * (4 * (k : ℝ) + 4) *
      Real.sqrt (18 * (2 : ℝ) ^ A_q)) + 6 * 5 * C_rm * 4 + 72 * 8 by positivity]
  have hL_ge : C_pre + 16 ≤ Real.log (x : ℝ) := by
    have hle : Real.exp (C_pre + 16) ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (C_pre + 16)⌉₊ ≤ x by rw [hx_exp_def] at hxexp; omega))
    calc C_pre + 16 = Real.log (Real.exp (C_pre + 16)) := (Real.log_exp _).symm
      _ ≤ Real.log (x : ℝ) := Real.log_le_log (Real.exp_pos _) hle
  have hL4 : 4 ≤ Real.log (x : ℝ) := by linarith
  have hLpos : 0 < Real.log (x : ℝ) := by linarith
  have hLMN_lo : (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ Real.log ((M * N : ℕ) : ℝ) := by
    have hlog4 : Real.log 4 ≤ (1 / 2 : ℝ) * Real.log (x : ℝ) := by
      have h4_le : (4 : ℝ) ≤ (256 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (256 : ℝ) = (16 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      have hx_le := h4_le.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hx256 : (256 : ℝ) ≤ (x : ℝ)) (by norm_num))
      have hl := Real.log_le_log (by norm_num) hx_le
      rwa [Real.log_rpow hxpos] at hl
    have hx4 : (x : ℝ) / 4 ≤ ((M * N : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      linarith [show (x : ℝ) ≤ 4 * ((M * N : ℕ) : ℝ) by exact_mod_cast hMN_lo]
    have hl := Real.log_le_log (by positivity) hx4
    rw [Real.log_div hxpos.ne' (by norm_num)] at hl
    linarith
  have hLMN_hi : Real.log ((M * N : ℕ) : ℝ) ≤ 2 * Real.log (x : ℝ) := by
    have hsq : M * N ≤ x ^ 2 := by rw [sq]; nlinarith only [hMN_hi, hx256]
    have hl := Real.log_le_log hMNpos (by exact_mod_cast hsq : ((M * N : ℕ) : ℝ) ≤ (x : ℝ) ^ (2 : ℕ))
    rwa [Real.log_pow] at hl
  have hh_le_x2 : h ≤ x ^ 2 := by rw [sq]; nlinarith only [hx4h, hx256]
  have hh_le_exp : (h : ℝ) ≤ Real.exp (2 * (Real.log (x : ℝ)) ^ ((1 : ℝ) / 3)) :=
    h_le_exp_two_cbrt_log hh (by rw [hx_hexp_def] at hxhexp; exact hxhexp)
  obtain ⟨hV_pos, hV_le⟩ := q27_bounds hJ (hMert x h hxmert hh hh_le_x2)
  let α0 : ℕ → ℂ := fun m => (((ArithmeticFunction.moebius m : ℝ) * q07 (q1n x) h m : ℝ) : ℂ)
  let β0 : ℕ → ℂ := fun n => ((q5i (q6k (1 / 2 : ℝ) x) n * q07 (q1n x) h n : ℝ) : ℂ)
  let W : ℕ → ℕ → ℂ := fun m n => F_J flat x h k J z_c (m * n - h)
  have hα0_bd : ∀ m ∈ Finset.Ioc M (2 * M), ‖α0 m‖ ≤ 1 := by
    intro m _
    dsimp only [α0]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hmu : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
    exact (mul_le_mul hmu (q8u (q1n x) h m) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hβ0_bd : ∀ n ∈ Finset.Ioc N (2 * N), ‖β0 n‖ ≤ (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) := by
    intro n hn
    dsimp only [β0]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hq5 : |q5i (q6k (1 / 2 : ℝ) x) n| ≤ Real.log (n : ℝ) := by
      rw [abs_of_nonneg (qp7 _ _)]
      exact qp6 hn1
    have hn_le_4x : n ≤ 4 * x := by
      have hn2 := (Finset.mem_Ioc.mp hn).2
      have hN_le : N ≤ M * N := Nat.le_mul_of_pos_left N hM
      omega
    have hn_le_x4 : n ≤ x ^ 4 := by
      calc n ≤ 4 * x := hn_le_4x
        _ ≤ x * x := Nat.mul_le_mul_right x (by omega)
        _ = x ^ 2 := (sq x).symm
        _ ≤ x ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hlogn : Real.log (n : ℝ) ≤ 4 * Real.log (x : ℝ) := by
      have hl := Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hn_le_x4 : (n : ℝ) ≤ (x : ℝ) ^ (4 : ℕ))
      rwa [Real.log_pow] at hl
    calc |q5i (q6k (1 / 2 : ℝ) x) n| * |q07 (q1n x) h n|
        ≤ Real.log (n : ℝ) * 1 :=
          mul_le_mul hq5 (q8u _ _ _) (abs_nonneg _) (Real.log_nonneg (by exact_mod_cast hn1))
      _ ≤ 8 * Real.log ((M * N : ℕ) : ℝ) := by linarith only [hlogn, hLMN_lo]
      _ ≤ (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) := by
          rw [Real.rpow_two]
          have h8 : 8 ≤ Real.log ((M * N : ℕ) : ℝ) := by linarith only [hLMN_lo, hL_ge, hC16]
          nlinarith only [h8]
  have hW_bd : ∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc N (2 * N), ‖W m n‖ ≤ 1 :=
    fun m _ n _ => norm_F_J_le_one hz (m * n - h)
  let K : ℕ := Nat.log 2 ((q1n x) ^ k) + 1
  have hK_a : ∀ a ∈ jx x h k J, a < 2 ^ K := fun a ha =>
    (mem_jx_le_q1n_pow (by omega) hJ ha).trans_lt (Nat.lt_pow_succ_log_self (by norm_num) _)
  obtain ⟨hK_le, h2K_le⟩ := K_param_bounds hx256 hk hMN_lo hL4 (hZ_pow2 x hxz2)
  set B_pure : ℝ := (1 + (3 : ℝ) ^ k * (4 * (k : ℝ) + 4) * Real.sqrt (18 * (2 : ℝ) ^ A_q)) *
    (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A_box + 5)) with hBpure_def
  have hB_nn : 0 ≤ B_pure := by positivity
  let T : ℝ := (x : ℝ) ^ (3 : ℕ)
  let T_rm : ℝ := (x : ℝ) ^ (2 : ℕ)
  let B_mellin : ℝ := C_rm * B_pure +
    C_rm * (M : ℝ) * (N : ℝ) * 1 * (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) / T_rm
  have hBox : ∀ t ∈ Set.Icc (-T) T,
      let s : ℂ := ((1 / Real.log (x : ℝ) : ℝ) : ℂ) + (t : ℂ) * I
      ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
        (α0 m * (m : ℂ) ^ (-s)) * (β0 n * (n : ℂ) ^ (-s)) * W m n‖ ≤ B_mellin := by
    intro t ht
    dsimp only
    let σ : ℝ := 1 / Real.log (x : ℝ)
    let αt : ℕ → ℂ := fun m => α0 m * (m : ℂ) ^ (-(t : ℂ) * I)
    let βt : ℕ → ℂ := fun n => β0 n * (n : ℂ) ^ (-(((σ : ℝ) : ℂ) + (t : ℂ) * I))
    have hsplit :
        (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
          (α0 m * (m : ℂ) ^ (-(((σ : ℝ) : ℂ) + (t : ℂ) * I))) *
            (β0 n * (n : ℂ) ^ (-(((σ : ℝ) : ℂ) + (t : ℂ) * I))) * W m n) =
        ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
          (αt m * (m : ℂ) ^ (-(σ : ℂ))) * βt n * W m n := by
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n _ => ?_
      have hmpos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hcp : (m : ℂ) ^ (-(((σ : ℝ) : ℂ) + (t : ℂ) * I)) =
          (m : ℂ) ^ (-(t : ℂ) * I) * (m : ℂ) ^ (-(σ : ℂ)) := by
        rw [← Complex.cpow_add _ _ (by exact_mod_cast hmpos.ne')]
        congr 1; ring
      dsimp only [αt, βt]
      rw [hcp]
      ring
    rw [hsplit]
    have hαt_bd : ∀ m ∈ Finset.Ioc M (2 * M), ‖αt m‖ ≤ 1 := by
      intro m hm
      have hmpos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
      dsimp only [αt]
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hmpos]
      simp only [neg_mul, Complex.neg_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
        Real.rpow_zero, mul_one]
      exact hα0_bd m hm
    have hβt_bd : ∀ n ∈ Finset.Ioc N (2 * N), ‖βt n‖ ≤ (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ) := by
      intro n hn
      have hnpos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
      dsimp only [βt]
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hnpos]
      rw [show (-(((σ : ℝ) : ℂ) + (t : ℂ) * I)).re = -σ by simp]
      have hn_le1 : (n : ℝ) ^ (-σ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hnpos)
          (by dsimp only [σ]; linarith [one_div_pos.mpr hLpos])
      exact (mul_le_mul (hβ0_bd n hn) hn_le1 (by positivity) (by positivity)).trans_eq (mul_one _)
    have hβt_supp : ∀ n ∈ Finset.Ioc N (2 * N), βt n ≠ 0 →
        n.Coprime h ∧ ∀ p ∈ n.primeFactors, q1n x < p := by
      intro n _ hne
      have hq07_ne : q07 (q1n x) h n ≠ 0 := fun h0 => hne (by dsimp only [βt, β0]; rw [h0]; simp)
      unfold q07 q2z at hq07_ne
      exact ⟨by by_contra hnc; apply hq07_ne; rw [ite_eq_right hnc, mul_zero],
             by by_contra hnr; apply hq07_ne; rw [ite_eq_right hnr, zero_mul]⟩
    refine hRemove hM hN (by dsimp only [σ]; positivity)
      (by dsimp only [σ]; rw [div_le_one hLpos]; linarith)
      zero_le_one (by positivity) (one_le_pow₀ (by exact_mod_cast (show 1 ≤ x by omega))) hB_nn
      hαt_bd hβt_bd hW_bd fun ξ hξ => ?_
    let v0 : ℝ := ξ - t
    let αp : ℕ → ℂ := fun m =>
      (if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
        q25 (q1n x) m * (m : ℂ) ^ ((v0 : ℂ) * I)
    have hsum_eq :
        (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
          (αt m * (m : ℂ) ^ ((ξ : ℂ) * I)) * βt n * W m n) =
        q5t_minus flat x h k J M N αp βt z_c := by
      unfold q5t_minus
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n _ => ?_
      have hmpos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hcp : (m : ℂ) ^ (-(t : ℂ) * I) * (m : ℂ) ^ ((ξ : ℂ) * I) =
          (m : ℂ) ^ (((v0 : ℝ) : ℂ) * I) := by
        rw [← Complex.cpow_add _ _ (by exact_mod_cast hmpos.ne')]
        congr 1
        dsimp only [v0]
        push_cast
        ring
      dsimp only [αt, αp, W, F_J, α0]
      rw [← alpha_mul_cpow_eq (q1n x) h m v0, ← hcp]
      ring
    rw [hsum_eq]
    have hv0 : |v0| ≤ ((M * N : ℕ) : ℝ) ^ (5 : ℝ) := by
      have hx4 : (x : ℝ) / 4 ≤ ((M * N : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]
        linarith only [show (x : ℝ) ≤ 4 * ((M * N : ℕ) : ℝ) by exact_mod_cast hMN_lo]
      have hx256' : (256 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx256
      calc |ξ - t| ≤ |ξ| + |t| := abs_sub ξ t
        _ ≤ (x : ℝ) ^ (2 : ℕ) + (x : ℝ) ^ (3 : ℕ) := by
            exact add_le_add (abs_le.mpr hξ) (abs_le.mpr ht)
        _ ≤ ((x : ℝ) / 4) ^ (5 : ℕ) := by
            have hx2 : (2048 : ℝ) ≤ (x : ℝ) ^ (2 : ℕ) := by nlinarith only [hx256']
            have hx3 : (x : ℝ) ^ (2 : ℕ) ≤ (x : ℝ) ^ (3 : ℕ) := by
              rw [pow_succ]
              have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
              exact le_mul_of_one_le_right (sq_nonneg (x : ℝ)) hx1
            have h2048 : 2048 * (x : ℝ) ^ (3 : ℕ) ≤ (x : ℝ) ^ (5 : ℕ) := by
              rw [show (5 : ℕ) = 2 + 3 by norm_num, pow_add]
              exact mul_le_mul_of_nonneg_right hx2 (pow_nonneg hxpos.le 3)
            have hdiv5 : ((x : ℝ) / 4) ^ (5 : ℕ) = (x : ℝ) ^ (5 : ℕ) / 1024 := by ring
            linarith only [hx3, h2048, hdiv5]
        _ ≤ ((M * N : ℕ) : ℝ) ^ (5 : ℝ) := by
            rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            exact pow_le_pow_left₀ (by positivity) hx4 5
    have hαp_bd : ∀ m ∈ Finset.Ioc M (2 * M), ‖αp m‖ ≤ 1 := by
      intro m hm
      have hmpos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
      dsimp only [αp]
      rw [← alpha_mul_cpow_eq (q1n x) h m v0, norm_mul, Complex.norm_natCast_cpow_of_pos hmpos]
      simp only [Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.rpow_zero, mul_one]
      exact hα0_bd m hm
    have hαp_supp_r : ∀ m ∈ Finset.Ioc M (2 * M), αp m ≠ 0 → ∀ p ∈ m.primeFactors, q1n x < p := by
      intro m _ hne
      by_contra hnot
      apply hne
      dsimp only [αp, q25]
      rw [ite_eq_right hnot]
      ring
    have hαp_supp : ∀ m ∈ Finset.Ioc M (2 * M), αp m ≠ 0 →
        m.Coprime h ∧ ∀ p ∈ m.primeFactors, q1n x < p :=
      fun m hm hne => ⟨by by_contra hnc; apply hne; dsimp only [αp]; rw [ite_eq_right hnc]; ring,
        hαp_supp_r m hm hne⟩
    refine typeII_pure_minus_bound flat hx256 hh hk hM hN hMN_lo hMN_hi (by omega) hN_ge hJ hC16 hA hL4
      hLMN_lo hLMN_hi hV_pos hV_le (fun j hj => (hMert x h hxmert hh hh_le_x2 j hj).2)
      hK_a hK_le h2K_le (hL_exp10 x hxe10) (hZ_pow1 x hxz1) (hL_pow2 x hxp2)
      hαp_bd hβt_bd hαp_supp_r hz fun j _ => ?_
    have hmaj := hMajor x h M N J βt j v0 hxmaj hh hh_le_exp hM hN hMN_lo hMN_hi
      hM_ge hN_ge hJ hv0 hβt_bd hβt_supp
    have hmin := hMinor x h M N J αp βt j hxmin hh (by omega : h ≤ 1 * x)
      hM hN hMN_lo hMN_hi hM_ge hN_ge hJ hαp_bd hαp_supp hβt_bd hβt_supp
    have hre : q68_comp x h k J M N αp βt j =
        (q71_comp x h k J M N αp βt j A0 + q5c_comp x h k J M N αp βt j A0).re := by
      rw [← qe7_comp]; simp
    rw [hre]
    exact (Complex.re_le_norm _).trans ((norm_add_le _ _).trans (by linarith))
  have hmellin := qno (hx := by omega) hM hN zero_le_one (by positivity)
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ x by omega))) (by dsimp only [B_mellin]; positivity)
    hα0_bd hβ0_bd hW_bd hBox
  exact hmellin.trans (typeII_mellin_combine (k := k) hx256 hMN_hi hCrm hA hB_nn
    hCpre_def hBpure_def hL_ge hLMN_hi (hL_pow1 x hxp1))

/-! ### 4. Generic dyadic assembly from box bounds to `vaughanTypeII` -/

private lemma typeII_dyadic_assemble
    {h k x_box : ℕ} {A_tot : ℝ} (_hA : 1 ≤ A_tot)
    (W_fn : ℕ → Finset ℕ → ℂ → ℕ → ℂ)
    (hBox : ∀ (x M N : ℕ) (J : Finset ℕ) (z_c : ℂ),
      x_box ≤ x → ‖z_c‖ ≤ 1 →
      1 ≤ M → 1 ≤ N → x ≤ 4 * (M * N) → M * N ≤ 2 * x →
      ((M * N : ℕ) : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) ≤ (M : ℝ) →
      ((M * N : ℕ) : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) ≤ (N : ℝ) →
      J ∈ (Finset.range (q6j x)).powersetCard (3 * k) →
      ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
        if x < m * n ∧ m * n ≤ 2 * x then
          (((ArithmeticFunction.moebius m : ℝ) * q07 (q1n x) h m : ℝ) : ℂ) *
          ((q5i (q6k (1 / 2 : ℝ) x) n * q07 (q1n x) h n : ℝ) : ℂ) *
          W_fn x J z_c (m * n)
        else 0‖ ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ (A_tot + 4)) :
    ∃ x₀ : ℕ, max (max 256 x_box) (h + 1) ≤ x₀ ∧
      ∀ x : ℕ, x₀ ≤ x →
      ∀ z_c : ℂ, ‖z_c‖ ≤ 1 →
      ∀ J ∈ (Finset.range (q6j x)).powersetCard (3 * k),
        ‖vaughanTypeII x h (W_fn x J z_c)‖ ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ A_tot := by
  let A_box : ℝ := A_tot + 4
  obtain ⟨x_u, _, hU_pow⟩ := exists_poly_log_le_rpow 4 0 (q0z (1 / 2 : ℝ) / 2)
    (by norm_num) (by unfold q0z; norm_num)
  let x_l16 : ℕ := ⌈Real.exp 16⌉₊ + 1
  let x₀ : ℕ := max (max (max 256 x_box) (h + 1)) (max x_u x_l16)
  refine ⟨x₀, le_max_left _ _, fun x hx z_c hz J hJ => ?_⟩
  have h1 : max (max 256 x_box) (h + 1) ≤ x := (le_max_left _ _).trans hx
  have h2 : max x_u x_l16 ≤ x := (le_max_right _ _).trans hx
  have hx256 : 256 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans h1)
  have hx_box : x_box ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans h1)
  have hx_u : x_u ≤ x := (le_max_left _ _).trans h2
  have hx_l16 : x_l16 ≤ x := (le_max_right _ _).trans h2
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hL16 : 16 ≤ Real.log (x : ℝ) := by
    have h1' : Real.exp 16 ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp 16⌉₊ ≤ x by dsimp only [x_l16] at hx_l16; omega))
    have h2' := Real.log_le_log (Real.exp_pos 16) h1'
    rwa [Real.log_exp] at h2'
  have hLpos : 0 < Real.log (x : ℝ) := by linarith
  have hU_ge : (2 * (x : ℝ)) ^ (q0z (1 / 2 : ℝ) / 2) ≤ (q6k (1 / 2 : ℝ) x : ℝ) := by
    have h4 := hU_pow x hx_u
    rw [Real.rpow_zero, mul_one] at h4
    have h2r : (2 : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) ≤ 2 := by
      have h' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by unfold q0z; norm_num : q0z (1 / 2 : ℝ) / 2 ≤ 1)
      rwa [Real.rpow_one] at h'
    have hmul : (2 * (x : ℝ)) ^ (q0z (1 / 2 : ℝ) / 2) ≤ 2 * (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) := by
      rw [Real.mul_rpow (by norm_num) hxpos.le]
      exact mul_le_mul_of_nonneg_right h2r (by positivity)
    have hsq : (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) * (x : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) =
        (x : ℝ) ^ (q0z (1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hxpos]; congr 1; ring
    have hfl := Nat.lt_floor_add_one ((x : ℝ) ^ (q0z (1 / 2 : ℝ)))
    have hnn := Real.rpow_nonneg hxpos.le (q0z (1 / 2 : ℝ) / 2)
    unfold q6k
    nlinarith only [h4, hmul, hsq, hfl, hnn]
  have hU1 : 1 ≤ q6k (1 / 2 : ℝ) x := by
    have h1' : (1 : ℝ) ≤ (2 * (x : ℝ)) ^ (q0z (1 / 2 : ℝ) / 2) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ 2 * x by omega)) (by unfold q0z; norm_num)
    exact_mod_cast (show (1 : ℝ) ≤ (q6k (1 / 2 : ℝ) x : ℝ) by linarith)
  let Imax : ℕ := Nat.log 2 (2 * x / q6k (1 / 2 : ℝ) x + 1) + 1
  have hImax_le : (Imax : ℝ) ≤ 4 * Real.log (x : ℝ) := by
    have h2pow : (2 : ℝ) ^ (Nat.log 2 (2 * x / q6k (1 / 2 : ℝ) x + 1)) ≤ 3 * (x : ℝ) := by
      have h1' : 2 ^ Nat.log 2 (2 * x / q6k (1 / 2 : ℝ) x + 1) ≤ 2 * x / q6k (1 / 2 : ℝ) x + 1 :=
        Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
      have h2' : 2 * x / q6k (1 / 2 : ℝ) x ≤ 2 * x := Nat.div_le_self _ _
      exact_mod_cast (show 2 ^ Nat.log 2 (2 * x / q6k (1 / 2 : ℝ) x + 1) ≤ 3 * x by omega)
    have hlog := Real.log_le_log (by positivity) h2pow
    rw [Real.log_pow, Real.log_mul (by norm_num) hxpos.ne'] at hlog
    have hlog3 : 2 * Real.log 3 ≤ Real.log (x : ℝ) := by
      have h9 := Real.log_le_log (by norm_num) (by exact_mod_cast (show 9 ≤ x by omega) : (9 : ℝ) ≤ (x : ℝ))
      rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h9
      push_cast at h9
      linarith
    have hnn : (0 : ℝ) ≤ (Nat.log 2 (2 * x / q6k (1 / 2 : ℝ) x + 1) : ℝ) := Nat.cast_nonneg _
    dsimp only [Imax]
    push_cast
    nlinarith only [hlog, hlog3, hL16, hnn, log_two_ge_half]
  let F2 : ℕ → ℕ → ℂ := fun d r =>
    if x < d * r ∧ d * r ≤ 2 * x then
      (((ArithmeticFunction.moebius d : ℝ) * q07 (q1n x) h d : ℝ) : ℂ) *
      ((q5i (q6k (1 / 2 : ℝ) x) r * q07 (q1n x) h r : ℝ) : ℂ) *
      W_fn x J z_c (d * r)
    else 0
  have hdecomp : vaughanTypeII x h (W_fn x J z_c) =
      ∑ i ∈ Finset.range Imax, ∑ j ∈ Finset.range Imax,
        ∑ d ∈ Finset.Ioc (2 ^ i * q6k (1 / 2 : ℝ) x) (2 * (2 ^ i * q6k (1 / 2 : ℝ) x)),
        ∑ r ∈ Finset.Ioc (2 ^ j * q6k (1 / 2 : ℝ) x) (2 * (2 ^ j * q6k (1 / 2 : ℝ) x)), F2 d r := by
    change (∑ d ∈ Finset.Ioc (q6k (1 / 2 : ℝ) x) (2 * x),
      ∑ r ∈ Finset.Ioc (q6k (1 / 2 : ℝ) x) (2 * x), F2 d r) = _
    rw [dyadic_sum_Ioc_complex hU1 (fun d => ∑ r ∈ Finset.Ioc (q6k (1 / 2 : ℝ) x) (2 * x), F2 d r)
      (fun d hd => Finset.sum_eq_zero fun r hr => by
        have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
        dsimp only [F2]
        rw [ite_eq_right (by intro hc; nlinarith)])]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun d hd => dyadic_sum_Ioc_complex hU1 (F2 d) (fun r hr => by
      have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
      dsimp only [F2]
      rw [ite_eq_right (by intro hc; nlinarith)]), Finset.sum_comm]
  rw [hdecomp]
  have hper_box : ∀ i ∈ Finset.range Imax, ∀ j ∈ Finset.range Imax,
      ‖∑ d ∈ Finset.Ioc (2 ^ i * q6k (1 / 2 : ℝ) x) (2 * (2 ^ i * q6k (1 / 2 : ℝ) x)),
       ∑ r ∈ Finset.Ioc (2 ^ j * q6k (1 / 2 : ℝ) x) (2 * (2 ^ j * q6k (1 / 2 : ℝ) x)), F2 d r‖ ≤
      (x : ℝ) / (Real.log (x : ℝ)) ^ A_box := by
    intro i _ j _
    let M : ℕ := 2 ^ i * q6k (1 / 2 : ℝ) x
    let N : ℕ := 2 ^ j * q6k (1 / 2 : ℝ) x
    by_cases hMN : x ≤ 4 * (M * N) ∧ M * N ≤ 2 * x
    · have hM1 : 1 ≤ M := Nat.mul_pos (pow_pos (by norm_num) i) hU1
      have hN1 : 1 ≤ N := Nat.mul_pos (pow_pos (by norm_num) j) hU1
      have hpow_MN : ((M * N : ℕ) : ℝ) ^ (q0z (1 / 2 : ℝ) / 2) ≤ (2 * (x : ℝ)) ^ (q0z (1 / 2 : ℝ) / 2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hMN.2) (by unfold q0z; norm_num)
      have hUM : (q6k (1 / 2 : ℝ) x : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left (q6k (1 / 2 : ℝ) x) (pow_pos (by norm_num) i)
      have hUN : (q6k (1 / 2 : ℝ) x : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left (q6k (1 / 2 : ℝ) x) (pow_pos (by norm_num) j)
      exact hBox x M N J z_c hx_box hz hM1 hN1 hMN.1 hMN.2
        (hpow_MN.trans (hU_ge.trans hUM)) (hpow_MN.trans (hU_ge.trans hUN)) hJ
    · have h0 : (∑ d ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc N (2 * N), F2 d r) = 0 :=
        Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => by
          have hd' := Finset.mem_Ioc.mp hd
          have hr' := Finset.mem_Ioc.mp hr
          dsimp only [F2]
          rw [ite_eq_right]
          rintro ⟨hlo, hhi⟩
          exact hMN ⟨by nlinarith, by nlinarith⟩
      rw [h0, norm_zero]
      positivity
  calc ‖∑ i ∈ Finset.range Imax, ∑ j ∈ Finset.range Imax,
          ∑ d ∈ Finset.Ioc (2 ^ i * q6k (1 / 2 : ℝ) x) (2 * (2 ^ i * q6k (1 / 2 : ℝ) x)),
          ∑ r ∈ Finset.Ioc (2 ^ j * q6k (1 / 2 : ℝ) x) (2 * (2 ^ j * q6k (1 / 2 : ℝ) x)), F2 d r‖
      ≤ ∑ i ∈ Finset.range Imax, ∑ j ∈ Finset.range Imax,
          ‖∑ d ∈ Finset.Ioc (2 ^ i * q6k (1 / 2 : ℝ) x) (2 * (2 ^ i * q6k (1 / 2 : ℝ) x)),
           ∑ r ∈ Finset.Ioc (2 ^ j * q6k (1 / 2 : ℝ) x) (2 * (2 ^ j * q6k (1 / 2 : ℝ) x)), F2 d r‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _i ∈ Finset.range Imax, ∑ _j ∈ Finset.range Imax, ((x : ℝ) / (Real.log (x : ℝ)) ^ A_box) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hper_box i hi j hj
    _ = (Imax : ℝ) ^ 2 * ((x : ℝ) / (Real.log (x : ℝ)) ^ A_box) := by
        simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
    _ ≤ (16 * (Real.log (x : ℝ)) ^ 2) * ((x : ℝ) / (Real.log (x : ℝ)) ^ A_box) :=
        mul_le_mul_of_nonneg_right (by have := pow_le_pow_left₀ (Nat.cast_nonneg Imax) hImax_le 2; linarith) (by positivity)
    _ ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ A_tot := by
        have h16L : 16 * (Real.log (x : ℝ)) ^ 2 ≤ (Real.log (x : ℝ)) ^ (4 : ℝ) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have h1' : (16 : ℝ) ≤ (Real.log (x : ℝ)) ^ 2 := by nlinarith
          have h2' := mul_le_mul_of_nonneg_right h1' (sq_nonneg (Real.log (x : ℝ)))
          linarith [show (Real.log (x : ℝ)) ^ 2 * (Real.log (x : ℝ)) ^ 2 = (Real.log (x : ℝ)) ^ 4 by ring]
        have hcancel : (Real.log (x : ℝ)) ^ (4 : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ A_box) =
            (x : ℝ) / (Real.log (x : ℝ)) ^ A_tot := by
          have hpow : (Real.log (x : ℝ)) ^ A_box =
              (Real.log (x : ℝ)) ^ A_tot * (Real.log (x : ℝ)) ^ (4 : ℝ) := by
            rw [← Real.rpow_add hLpos]
          rw [hpow]
          field_simp [(Real.rpow_pos_of_pos hLpos (4 : ℝ)).ne']
        exact (mul_le_mul_of_nonneg_right h16L (by positivity)).trans_eq hcancel

/-! ### 5. Main signed-shift Type II theorem for arbitrary fixed `b ≠ 0` and `flat : Bool` -/

/-- Uniform Type II cancellation on `(x, 2x]` for `F_J flat x (Int.natAbs b) k J z_c (shiftNat b n)`
over all `‖z_c‖ ≤ 1`, valid for any fixed nonzero signed shift `b : ℤ` and both `flat` modes. -/
theorem typeII_signed_bound (b : ℤ) (hb : b ≠ 0) (flat : Bool) (A_tot : ℝ) (hA : 1 ≤ A_tot) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ x₀ : ℕ, 16 ≤ x₀ ∧ Int.natAbs b < x₀ ∧
      ∀ x : ℕ, x₀ ≤ x →
      ∀ z_c : ℂ, ‖z_c‖ ≤ 1 →
      ∀ J ∈ (Finset.range (GoldbachTypeI.q6j x)).powersetCard (3 * k),
        ‖vaughanTypeII x (Int.natAbs b)
          (fun n => F_J flat x (Int.natAbs b) k J z_c (shiftNat b n))‖ ≤
          (x : ℝ) / (Real.log (x : ℝ)) ^ A_tot := by
  let h : ℕ := Int.natAbs b
  have hh : 1 ≤ h := Int.natAbs_pos.mpr hb
  rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
  · obtain ⟨k, hk, x_box, hx_box_lo, hBox⟩ :=
      typeII_box_plus_bound h hh (A_tot + 4) (by linarith)
    obtain ⟨x₀, hx₀_lo, hmain⟩ :=
      typeII_dyadic_assemble (h := h) (k := k) (x_box := x_box) hA
        (fun x J z_c n => F_J flat x h k J z_c (shiftNat b n))
        (fun x M N J z_c hx hz hM hN hMN_lo hMN_hi hM_ge hN_ge hJ => by
          have hcongr :
              (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
                if x < m * n ∧ m * n ≤ 2 * x then
                  (((ArithmeticFunction.moebius m : ℝ) * q07 (q1n x) h m : ℝ) : ℂ) *
                  ((q5i (q6k (1 / 2 : ℝ) x) n * q07 (q1n x) h n : ℝ) : ℂ) *
                  F_J flat x h k J z_c (shiftNat b (m * n))
                else 0) =
              ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
                if x < m * n ∧ m * n ≤ 2 * x then
                  (((ArithmeticFunction.moebius m : ℝ) * q07 (q1n x) h m : ℝ) : ℂ) *
                  ((q5i (q6k (1 / 2 : ℝ) x) n * q07 (q1n x) h n : ℝ) : ℂ) *
                  F_J flat x h k J z_c (m * n + h)
                else 0 := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
            rw [shiftNat_of_neg hb_neg (m * n)]
          rw [hcongr]
          exact hBox x M N J flat z_c hx hz hM hN hMN_lo hMN_hi hM_ge hN_ge hJ)
    refine ⟨k, hk, x₀, ?_, ?_, hmain⟩
    · have : 256 ≤ x₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hx₀_lo)
      omega
    · have : h + 1 ≤ x₀ := (le_max_right _ _).trans hx₀_lo
      omega
  · obtain ⟨k, hk, x_box, hx_box_lo, hBox⟩ :=
      typeII_box_minus_bound h hh (A_tot + 4) (by linarith)
    obtain ⟨x₀, hx₀_lo, hmain⟩ :=
      typeII_dyadic_assemble (h := h) (k := k) (x_box := x_box) hA
        (fun x J z_c n => F_J flat x h k J z_c (shiftNat b n))
        (fun x M N J z_c hx hz hM hN hMN_lo hMN_hi hM_ge hN_ge hJ => by
          have hx4h : 4 * h + 1 ≤ x :=
            (le_max_right _ _).trans (hx_box_lo.trans hx)
          have hcongr :
              (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
                if x < m * n ∧ m * n ≤ 2 * x then
                  (((ArithmeticFunction.moebius m : ℝ) * q07 (q1n x) h m : ℝ) : ℂ) *
                  ((q5i (q6k (1 / 2 : ℝ) x) n * q07 (q1n x) h n : ℝ) : ℂ) *
                  F_J flat x h k J z_c (shiftNat b (m * n))
                else 0) =
              ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
                if x < m * n ∧ m * n ≤ 2 * x then
                  (((ArithmeticFunction.moebius m : ℝ) * q07 (q1n x) h m : ℝ) : ℂ) *
                  ((q5i (q6k (1 / 2 : ℝ) x) n * q07 (q1n x) h n : ℝ) : ℂ) *
                  F_J flat x h k J z_c (m * n - h)
                else 0 := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
            split_ifs with hcond
            · rw [shiftNat_of_pos hb_pos (show Int.natAbs b ≤ m * n by dsimp only [h] at hx4h; omega)]
            · rfl
          rw [hcongr]
          exact hBox x M N J flat z_c hx hz hM hN hMN_lo hMN_hi hM_ge hN_ge hJ)
    refine ⟨k, hk, x₀, ?_, ?_, hmain⟩
    · have : 256 ≤ x₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hx₀_lo)
      omega
    · have : h + 1 ≤ x₀ := (le_max_right _ _).trans hx₀_lo
      omega

end

end KcOmegaWindowPoisson
