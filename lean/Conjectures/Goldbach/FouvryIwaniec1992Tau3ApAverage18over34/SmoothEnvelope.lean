import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.SmoothSeparation
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.SmoothVariation

/-! Combining the support estimate with the low frequency cutoff. -/

noncomputable section
open Finset
namespace Dwork.Tau.Mean.Abel

def factor (m : ℕ) : ℝ :=
  ((m:ℝ) + 1) * (1 + 4 * Real.pi * ((m:ℝ) + 1)^2)

lemma factor_pos (m : ℕ) : 0 < factor m := by
  unfold factor
  positivity

variable {m W Q H L : ℕ} {I : Finset ℕ} {Y : ℝ}

private lemma card_bound (hI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ (m+1)*W) :
    (I.card : ℝ) ≤ (((m+1)*W:ℕ) : ℝ) := by
  have h : I ⊆ Icc 1 ((m+1)*W) := fun z hz => mem_Icc.mpr (hI z hz)
  exact_mod_cast (show I.card ≤ (m+1)*W by simpa [Nat.card_Icc] using card_le_card h)

/-- The cutoff H costs just Y in the variation, with Y = X^(5e). -/
private lemma amplitude (hQ : 1 ≤ Q) (hW : 0 < W) (hY : 1 ≤ Y)
    (hH : (H : ℝ) ≤ (Q : ℝ) / W * Y) (hI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ (m+1)*W) :
    I.card * (1 + (2 / (Q:ℝ)) * ((m:ℝ)+1) *
      (2 * Real.pi * (((m+1)*W:ℕ) : ℝ) * H)) ≤ factor m * W * Y := by
  have hc := card_bound hI
  have hW' : 0 < (W : ℝ) := Nat.cast_pos.mpr hW
  have hQ' : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
  calc
    _ ≤ (((m+1)*W:ℕ) : ℝ) * (Y + (2 / (Q:ℝ)) * ((m:ℝ)+1) *
        (2 * Real.pi * (((m+1)*W:ℕ) : ℝ) * ((Q:ℝ) / W * Y))) := by gcongr
    _ = _ := by
      unfold factor
      push_cast
      field_simp
      ring

private lemma coeffAt_eq {q : ℕ} [NeZero q] (I : Finset ℕ) (L m t : ℕ) :
    coeffAt q I L m t = (q:ℂ)⁻¹ * weight I L m (t : ZMod q) := by
  simp only [coeffAt, dite_eq_right (NeZero.ne q)]

lemma coeff_end (hQ : 1 ≤ Q) (hW : 0 < W) (hY : 1 ≤ Y)
    (hL : 1 ≤ L) (hI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ (m+1)*W) (t : ℕ) :
    ‖coeffAt (Q+1) I L m t‖ ≤ factor m * W * Y * ((Q+1:ℕ):ℝ)⁻¹ := by
  have h : (I.card:ℝ) ≤ factor m * W * Y := by
    simpa using amplitude (H := 0) hQ hW hY (by simp; positivity) hI
  rw [coeffAt_eq, norm_mul, norm_inv, Complex.norm_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right ((weight_le_card I hL m _).trans h) (by positivity)

lemma coeff_step (hQ : 1 ≤ Q) (hW : 0 < W) (hY : 1 ≤ Y)
    (hH : (H : ℝ) ≤ (Q : ℝ) / W * Y)
    (hL : 1 ≤ L) (hLW : L ≤ W) (hI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ (m+1)*W)
    {j t : ℕ} (hj : Q / 2 < j) (ht : t ≤ H) :
    ‖coeffAt j I L m t - coeffAt (j+1) I L m t‖ ≤
      factor m * W * Y * ((j:ℝ)⁻¹ - ((j+1:ℕ):ℝ)⁻¹) := by
  have hj₀ : 0 < j := (Nat.zero_le _).trans_lt hj
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj₀
  have : NeZero j := ⟨hj₀.ne'⟩
  have hΔ : 0 ≤ (j:ℝ)⁻¹ - ((j+1:ℕ):ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_strictAnti₀ hj' (by push_cast; linarith)).le
  have hΔ' : ‖(j:ℂ)⁻¹ - ((j+1:ℕ):ℂ)⁻¹‖ = (j:ℝ)⁻¹ - ((j+1:ℕ):ℝ)⁻¹ := by
    have hcast : (j:ℂ)⁻¹ - ((j+1:ℕ):ℂ)⁻¹ =
        ((((j:ℝ)⁻¹ - ((j+1:ℕ):ℝ)⁻¹) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔ]
  have hB : L ≤ (m+1)*W := hLW.trans (Nat.le_mul_of_pos_left W (Nat.succ_pos m))
  have hw := weight_lip (q := j) (r := j+1) (fun z hz => (hI z hz).2) hL hB m ht
  rw [abs_of_nonneg hΔ] at hw
  have hr := reciprocal_le hQ (show Q / 2 < j+1 by omega)
  rw [coeffAt_eq, coeffAt_eq]
  refine (prod_diff _ _ _ _).trans ?_
  rw [hΔ', norm_inv, Complex.norm_natCast]
  refine (add_le_add (mul_le_mul_of_nonneg_left (weight_le_card I hL m _) hΔ)
    (mul_le_mul hr hw (norm_nonneg _) (by positivity))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (amplitude hQ hW hY hH hI) hΔ)
  ring

end Dwork.Tau.Mean.Abel
