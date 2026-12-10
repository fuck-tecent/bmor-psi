import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.SoftDefs
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.KernelMellinL1
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.LargeXKl

/-!
# The remainder R(s) (bilinear_norms.md C.0; assembly.md Lemma 2.4), part 1

* `Dker s xi = Kker s xi - A s`, the remainder kernel D_s.
* `Rem M N a b s`, the remainder R(s) of C.0.
* `summable_Dker_series`: absolute convergence of the c-series for Re s > 1/2
  (from |D_s(xi)| <= pi xi and |S(m,n;c)| <= c; terms are O(mn c^(-1-2 sigma))).
* `differentiableOn_Rem`: holomorphy on Re s > 1/2 (Weierstrass M-test; the majorant
  pi mn (c+1)^(-2) is uniform on the whole half plane).
-/

namespace DISoft.SR

open MeasureTheory Complex

/-! Step0 cannot be loaded together with LargeXKl (both bring in a module defining
`DISoft.kl_open`), so the two elementary facts used from it are re-proved here. -/

theorem klT_eq_klS (m n c : ℕ) : klT m n c = DISoft.klS m n c := rfl

theorem norm_klT_le' (m n c : ℕ) : ‖klT m n c‖ ≤ c := by
  unfold klT
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c),
      ‖Complex.exp (2 * Real.pi * Complex.I *
        ((((m : ℤ) * (x : ℤ) + (n : ℤ) * Nat.gcdA x c : ℤ) : ℂ) / (c : ℂ)))‖ = 1 := by
    intro x _
    rw [show (2 * Real.pi * Complex.I *
        ((((m : ℤ) * (x : ℤ) + (n : ℤ) * Nat.gcdA x c : ℤ) : ℂ) / (c : ℂ))) =
        ((2 * Real.pi * (((m : ℤ) * (x : ℤ) + (n : ℤ) * Nat.gcdA x c : ℤ) : ℝ) / (c : ℝ) : ℝ) : ℂ) *
          Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [Finset.sum_congr rfl h1]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range c).le

theorem summable_shift_rpow' {p : ℝ} (hp : p < -1) :
    Summable (fun c : ℕ => ((c + 1 : ℕ) : ℝ) ^ p) :=
  (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ p) 1).mpr (Real.summable_nat_rpow.mpr hp)

theorem norm_klT_cpow_le' (m n c : ℕ) (s : ℂ) :
    ‖klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s)‖ ≤ ((c + 1 : ℕ) : ℝ) ^ (1 - 2 * s.re) := by
  have hc : (0 : ℝ) < ((c + 1 : ℕ) : ℝ) := by positivity
  rw [norm_mul, norm_natCast_cpow_of_pos (Nat.succ_pos c)]
  have hre : (-2 * s).re = -2 * s.re := by simp
  rw [hre, show (1 - 2 * s.re) = 1 + (-2 * s.re) by ring, Real.rpow_add hc, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (norm_klT_le' m n (c + 1)) (Real.rpow_nonneg hc.le _)

/-- D_s(xi) = K_s(xi) - K_s(0). -/
noncomputable def Dker (s : ℂ) (ξ : ℝ) : ℂ := DISoft.Kker s ξ - DISoft.A s

/-- The remainder R(s) of bilinear_norms.md C.0. -/
noncomputable def Rem (M N : ℕ) (a b : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, a m * b n * ((m * n : ℕ) : ℂ) ^ (s - 1/2) *
    ∑' c : ℕ, klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s) *
      Dker s ((m * n : ℕ) / ((c + 1 : ℕ) : ℝ) ^ 2)

/-- The c-th term of the inner series of `Rem`. -/
noncomputable def remTerm (m n : ℕ) (s : ℂ) (c : ℕ) : ℂ :=
  klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s) * Dker s ((m * n : ℕ) / ((c + 1 : ℕ) : ℝ) ^ 2)

theorem norm_Dker_le {s : ℂ} (hs : 1 / 2 < s.re) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ‖Dker s ξ‖ ≤ Real.pi * ξ :=
  DISoft.norm_Kker_sub_A_le hs hξ

theorem norm_remTerm_le (m n : ℕ) {s : ℂ} (hs : 1 / 2 < s.re) (c : ℕ) :
    ‖remTerm m n s c‖ ≤
      Real.pi * ((m * n : ℕ) : ℝ) * ((c + 1 : ℕ) : ℝ) ^ (-1 - 2 * s.re) := by
  have hc : (0 : ℝ) < ((c + 1 : ℕ) : ℝ) := by positivity
  have hξ : (0 : ℝ) ≤ ((m * n : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have h1 := norm_klT_cpow_le' m n c s
  have h2 := norm_Dker_le hs hξ
  unfold remTerm
  rw [norm_mul]
  calc _ ≤ ((c + 1 : ℕ) : ℝ) ^ (1 - 2 * s.re) *
        (Real.pi * (((m * n : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by
      have e : ((c + 1 : ℕ) : ℝ) ^ (-1 - 2 * s.re) =
          ((c + 1 : ℕ) : ℝ) ^ (1 - 2 * s.re) / ((c + 1 : ℕ) : ℝ) ^ 2 := by
        rw [show (-1 - 2 * s.re) = (1 - 2 * s.re) - 2 by ring, Real.rpow_sub hc (1 - 2 * s.re) 2,
          Real.rpow_two]
      rw [e]
      field_simp

theorem summable_Dker_series (m n : ℕ) {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable (fun c : ℕ => klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s) *
      Dker s ((m * n : ℕ) / ((c + 1 : ℕ) : ℝ) ^ 2)) :=
  Summable.of_norm_bounded
    ((summable_shift_rpow' (p := -1 - 2 * s.re) (by linarith)).mul_left
      (Real.pi * ((m * n : ℕ) : ℝ)))
    (fun c => norm_remTerm_le m n hs c)

theorem summable_remTerm (m n : ℕ) {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable (remTerm m n s) :=
  summable_Dker_series m n hs

theorem norm_remTerm_le_unif (m n : ℕ) {s : ℂ} (hs : 1 / 2 < s.re) (c : ℕ) :
    ‖remTerm m n s c‖ ≤ Real.pi * ((m * n : ℕ) : ℝ) * ((c + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
  refine (norm_remTerm_le m n hs c).trans ?_
  have h1 : (1 : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos c
  have h2 : ((c + 1 : ℕ) : ℝ) ^ (-1 - 2 * s.re) ≤ ((c + 1 : ℕ) : ℝ) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have h3 : 0 ≤ Real.pi * ((m * n : ℕ) : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left h2 h3

theorem isOpen_re_gt_half' : IsOpen {s : ℂ | 1 / 2 < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem differentiableOn_remTerm (m n c : ℕ) :
    DifferentiableOn ℂ (fun s => remTerm m n s c) {s : ℂ | 1 / 2 < s.re} := by
  have hξ : (0 : ℝ) ≤ ((m * n : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ) ^ 2 := by positivity
  unfold remTerm Dker
  refine DifferentiableOn.mul (DifferentiableOn.mul (differentiableOn_const _) ?_) ?_
  · intro s _
    have hc : ((c + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero c
    exact (DifferentiableAt.const_cpow (differentiableAt_id.const_mul (-2 : ℂ))
      (Or.inl hc)).differentiableWithinAt
  · refine DifferentiableOn.sub (DISoft.Kker_differentiableOn hξ) ?_
    exact DISoft.A_differentiableOn.mono (fun s hs => by
      simp only [Set.mem_ofPred_eq] at hs ⊢
      linarith)

theorem differentiableOn_tsum_remTerm (m n : ℕ) :
    DifferentiableOn ℂ (fun s => ∑' c : ℕ, remTerm m n s c) {s : ℂ | 1 / 2 < s.re} :=
  differentiableOn_tsum_of_summable_norm
    ((summable_shift_rpow' (p := -2) (by norm_num)).mul_left (Real.pi * ((m * n : ℕ) : ℝ)))
    (fun c => differentiableOn_remTerm m n c) isOpen_re_gt_half'
    (fun c s hs => norm_remTerm_le_unif m n hs c)

theorem Rem_eq (M N : ℕ) (a b : ℕ → ℂ) (s : ℂ) :
    Rem M N a b s = ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
      a m * b n * ((m * n : ℕ) : ℂ) ^ (s - 1/2) * ∑' c : ℕ, remTerm m n s c := rfl

theorem differentiableOn_Rem (M N : ℕ) (a b : ℕ → ℂ) :
    DifferentiableOn ℂ (Rem M N a b) {s | 1/2 < s.re} := by
  have h : Rem M N a b = fun s => ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
      a m * b n * ((m * n : ℕ) : ℂ) ^ (s - 1/2) * ∑' c : ℕ, remTerm m n s c := rfl
  rw [h]
  refine DifferentiableOn.fun_sum (fun m hm => DifferentiableOn.fun_sum (fun n hn => ?_))
  rw [Finset.mem_Icc] at hm hn
  have hmn : ((m * n : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (by omega) (by omega)
  refine DifferentiableOn.mul ?_ (by simpa using differentiableOn_tsum_remTerm m n)
  refine DifferentiableOn.mul (differentiableOn_const _) ?_
  intro s _
  exact (DifferentiableAt.const_cpow (differentiableAt_id.sub_const _)
    (Or.inl hmn)).differentiableWithinAt

end DISoft.SR
