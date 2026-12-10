import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.Defs

/-! Block H-B (Section 4 of the fixed-shift paper, the major arcs), generic facts:
the functions `w ↦ w^(iτ)` for positive real `w`, the additive character `ee`, the expansion
of a bounded function on the units modulo `Q` into Dirichlet characters, the number of
characters, and the weight `(1 + |τ - σ|/T)^(-4)`. -/

noncomputable section

open Finset MeasureTheory

namespace KcShiftTII.HB

open KcShiftTII

/-! ## Imaginary powers of positive reals -/

lemma cpowI_eq_exp {w : ℝ} (hw : 0 < w) (τ : ℝ) :
    (w : ℂ) ^ (Complex.I * (τ : ℂ)) =
      Complex.exp (Complex.I * ((Real.log w * τ : ℝ) : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hw.ne'), ← Complex.ofReal_log hw.le]
  push_cast
  ring_nf

lemma norm_cpowI {w : ℝ} (hw : 0 < w) (τ : ℝ) : ‖(w : ℂ) ^ (Complex.I * (τ : ℂ))‖ = 1 := by
  rw [cpowI_eq_exp hw, Complex.norm_exp]
  simp

lemma norm_natCpowI {n : ℕ} (hn : 0 < n) (τ : ℝ) :
    ‖(n : ℂ) ^ (Complex.I * (τ : ℂ))‖ = 1 := by
  have := norm_cpowI (w := (n : ℝ)) (by exact_mod_cast hn) τ
  simpa using this

lemma cpowI_mul {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (τ : ℝ) :
    ((u * v : ℝ) : ℂ) ^ (Complex.I * (τ : ℂ)) =
      (u : ℂ) ^ (Complex.I * (τ : ℂ)) * (v : ℂ) ^ (Complex.I * (τ : ℂ)) := by
  rw [cpowI_eq_exp (mul_pos hu hv), cpowI_eq_exp hu, cpowI_eq_exp hv, ← Complex.exp_add,
    Real.log_mul hu.ne' hv.ne']
  congr 1
  push_cast
  ring

lemma star_cpowI {w : ℝ} (hw : 0 < w) (τ : ℝ) :
    star ((w : ℂ) ^ (Complex.I * (τ : ℂ))) = (w : ℂ) ^ (Complex.I * ((-τ : ℝ) : ℂ)) := by
  rw [cpowI_eq_exp hw, cpowI_eq_exp hw, Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

lemma continuous_cpowI {w : ℝ} (hw : 0 < w) :
    Continuous fun τ : ℝ => (w : ℂ) ^ (Complex.I * (τ : ℂ)) := by
  have h : (fun τ : ℝ => (w : ℂ) ^ (Complex.I * (τ : ℂ))) =
      fun τ : ℝ => Complex.exp (Complex.I * ((Real.log w * τ : ℝ) : ℂ)) := by
    funext τ
    exact cpowI_eq_exp hw τ
  rw [h]
  fun_prop

/-! ## The additive character -/

lemma ee_add (u v : ℝ) : ee (u + v) = ee u * ee v := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_ee (u : ℝ) : ‖ee u‖ = 1 := by
  unfold ee
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma ee_int (n : ℤ) : ee (n : ℝ) = 1 := by
  unfold ee
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma continuous_ee : Continuous ee := by
  unfold ee
  fun_prop

/-! ## Characters -/

lemma card_chars_le (Q : ℕ) [NeZero Q] :
    ((univ : Finset (DirichletCharacter ℂ Q)).card : ℝ) ≤ Q := by
  have h2 : (univ : Finset (DirichletCharacter ℂ Q)).card = Q.totient := by
    rw [card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ Q
  rw [h2]
  exact_mod_cast Nat.totient_le Q

/-- A bounded function on the units modulo `Q` is a combination of characters with
coefficients of modulus at most one. -/
lemma unit_expand (Q : ℕ) [NeZero Q] (f : ZMod Q → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) :
    ∃ c : DirichletCharacter ℂ Q → ℂ, (∀ χ, ‖c χ‖ ≤ 1) ∧
      ∀ u : ZMod Q, IsUnit u → f u = ∑ χ : DirichletCharacter ℂ Q, c χ * χ u := by
  classical
  have hφ : (0 : ℝ) < Q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hφC : (Q.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  refine ⟨fun χ => ((Q.totient : ℂ))⁻¹ * ∑ v : (ZMod Q)ˣ, f v * χ ((v : ZMod Q)⁻¹), ?_, ?_⟩
  · intro χ
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hs : ‖∑ v : (ZMod Q)ˣ, f v * χ ((v : ZMod Q)⁻¹)‖ ≤ Q.totient := by
      calc _ ≤ ∑ _v : (ZMod Q)ˣ, (1 : ℝ) := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
            rw [norm_mul]
            exact mul_le_one₀ (hf _) (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
        _ = Q.totient := by
            rw [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
    calc _ ≤ (Q.totient : ℝ)⁻¹ * Q.totient := by gcongr
      _ = 1 := inv_mul_cancel₀ hφ.ne'
  · intro u hu
    have key : ∀ v : (ZMod Q)ˣ, ∑ χ : DirichletCharacter ℂ Q, χ ((v : ZMod Q)⁻¹) * χ u =
        if (v : ZMod Q) = u then (Q.totient : ℂ) else 0 :=
      fun v => DirichletCharacter.sum_char_inv_mul_char_eq ℂ v.isUnit u
    have h1 : ∑ χ : DirichletCharacter ℂ Q,
        ((Q.totient : ℂ))⁻¹ * (∑ v : (ZMod Q)ˣ, f v * χ ((v : ZMod Q)⁻¹)) * χ u =
        ((Q.totient : ℂ))⁻¹ * ∑ v : (ZMod Q)ˣ, f v *
          ∑ χ : DirichletCharacter ℂ Q, χ ((v : ZMod Q)⁻¹) * χ u := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun v _ => sum_congr rfl fun χ _ => by ring
    rw [h1]
    simp only [key]
    rw [Finset.sum_eq_single hu.unit]
    · rw [if_pos (by simp)]
      have : f (hu.unit : ZMod Q) = f u := by simp
      rw [this]
      field_simp
    · intro v _ hv
      rw [if_neg]
      · ring
      · intro h
        apply hv
        ext
        simp [h]
    · intro h
      exact absurd (mem_univ _) h

/-! ## The weight -/

/-- `(1 + |τ - σ| / T)^(-4)`. -/
def wt (T σ τ : ℝ) : ℝ := (1 + |τ - σ| / T) ^ (-(4 : ℝ))

lemma wt_nonneg {T : ℝ} (hT : 0 < T) (σ τ : ℝ) : 0 ≤ wt T σ τ := by
  unfold wt
  exact Real.rpow_nonneg (by positivity) _

lemma wt_le_one {T : ℝ} (hT : 0 < T) (σ τ : ℝ) : wt T σ τ ≤ 1 := by
  unfold wt
  exact Real.rpow_le_one_of_one_le_of_nonpos (by have := div_nonneg (abs_nonneg (τ - σ)) hT.le; linarith)
    (by norm_num)

lemma continuous_wt {T : ℝ} (hT : 0 < T) (σ : ℝ) : Continuous (wt T σ) := by
  unfold wt
  refine Continuous.rpow_const (by fun_prop) (fun τ => Or.inl ?_)
  have := div_nonneg (abs_nonneg (τ - σ)) hT.le
  linarith

lemma integrable_wt {T : ℝ} (hT : 0 < T) (σ : ℝ) : Integrable (wt T σ) := by
  have h1 : Integrable (fun y : ℝ => (1 + ‖y‖) ^ (-(4 : ℝ))) :=
    integrable_one_add_norm (by norm_num)
  have h2 : Integrable (fun y : ℝ => (1 + ‖y / T‖) ^ (-(4 : ℝ))) :=
    h1.comp_div hT.ne'
  have h3 := h2.comp_sub_right σ
  refine h3.congr (Filter.Eventually.of_forall fun τ => ?_)
  simp only [wt, Real.norm_eq_abs, abs_div, abs_of_pos hT]

/-- A weight times the square of a bounded continuous function is integrable. -/
lemma integrable_wt_mul {T : ℝ} (hT : 0 < T) (σ : ℝ) (P : ℝ → ℂ) (hP : Continuous P)
    (C : ℝ) (hC : ∀ τ, ‖P τ‖ ≤ C) : Integrable (fun τ => wt T σ τ * ‖P τ‖ ^ 2) := by
  have hb : ∀ τ, ‖‖P τ‖ ^ 2‖ ≤ C ^ 2 := by
    intro τ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC τ) 2
  have := (integrable_wt hT σ).mul_bdd (c := C ^ 2)
    (by fun_prop : Continuous fun τ => ‖P τ‖ ^ 2).aestronglyMeasurable
    (Filter.Eventually.of_forall hb)
  simpa using this

end KcShiftTII.HB
