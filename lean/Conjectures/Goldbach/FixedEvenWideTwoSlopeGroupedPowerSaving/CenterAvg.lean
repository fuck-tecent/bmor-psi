import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.PhaseDefs

/-! Triangular averages of products of centered congruence indicators. -/

open Finset
noncomputable section
namespace Slope

private lemma short_hits {s D : ℕ} [NeZero s] (r i : ℕ) (h : D ≤ s) :
    ∑ j ∈ range D, hit s r (i+j) =
      if ((r : ZMod s) - i).val < D then 1 else 0 := by
  let a := (r : ZMod s) - i
  have hc (j : ℕ) (hj : j ∈ range D) : Nat.ModEq s (i+j) r ↔ j = a.val := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ← eq_sub_iff_add_eq']
    change (j : ZMod s) = a ↔ j = a.val
    constructor
    · intro hja
      rw [← hja, ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le h)]
    · intro hja
      rw [hja, ZMod.natCast_zmod_val]
  calc
    _ = ∑ j ∈ range D, if j = a.val then (1:ℂ) else 0 := by
      refine sum_congr rfl fun j hj => ?_
      simp only [hit, hc j hj]
    _ = _ := by simp only [sum_ite_eq', mem_range, a]

private lemma row_hits (D s r i : ℕ) (hs : 0 < s) :
    ‖(∑ j ∈ range D, hit s r (i+j)) - (D:ℂ) / s‖ ≤ 1 := by
  let _ : NeZero s := ⟨hs.ne'⟩
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    by_cases hd : D ≤ s
    · rw [short_hits r i hd]
      have h₀ : 0 ≤ (D:ℝ) / s := by positivity
      have h₁ : (D:ℝ) / s ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hd)
      split
      · rw [show (1:ℂ) - (D:ℂ) / s = ((1 - (D:ℝ) / s : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h₁)]
        exact sub_le_self _ h₀
      · rw [zero_sub, norm_neg, norm_div, Complex.norm_natCast, Complex.norm_natCast]
        exact h₁
    · have hfull : (∑ j ∈ range s, hit s r (i+(D-s+j))) = 1 := by
        simp_rw [← add_assoc]
        rw [short_hits r (i+(D-s)) le_rfl, ite_eq_left (ZMod.val_lt _)]
      have hd' : D-s+s = D := by omega
      have he : (∑ j ∈ range D, hit s r (i+j)) =
          (∑ j ∈ range (D-s), hit s r (i+j)) + 1 :=
        calc
          _ = ∑ j ∈ range (D-s+s), hit s r (i+j) := by rw [hd']
          _ = _ := by rw [sum_range_add, hfull]
      have hdv : (D:ℂ)/s = ((D-s:ℕ):ℂ)/s+1 := by
        rw [Nat.cast_sub (by omega : s ≤ D), sub_div, div_self (by exact_mod_cast hs.ne' : (s:ℂ) ≠ 0)]
        ring
      rw [he, hdv, add_sub_add_right_eq_sub]
      exact ih (D-s) (by omega)

private lemma tri_hits (D s r : ℕ) (hD : 0 < D) (hs : 0 < s) :
    ‖tri D (hit s r) - (D:ℂ) / s‖ ≤ 1 := by
  have he : tri D (hit s r) - (D:ℂ) / s =
      (D:ℂ)⁻¹ * ∑ i ∈ range D, ((∑ j ∈ range D, hit s r (i+j)) - (D:ℂ)/s) := by
    rw [tri, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub,
      ← mul_assoc (D:ℂ)⁻¹, inv_mul_cancel₀ (by exact_mod_cast hD.ne' : (D:ℂ) ≠ 0), one_mul]
  rw [he, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ (D:ℝ)⁻¹)).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => row_hits D s r i hs))
    (by positivity : 0 ≤ (D:ℝ)⁻¹)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ (by positivity : (D:ℝ) ≠ 0)]

private lemma center_error {D s t r v : ℕ} (hD : 0 < D) (hs : 0 < s) (ht : 0 < t)
    (f : ℕ → ℂ) (hf : ∀ i, hit s r i * hit t v i = f i) :
    ‖tri D (fun i => center s r i * center t v i) -
      (tri D f - (D:ℂ)/((s:ℂ)*t))‖ ≤ 1/(s:ℝ) + 1/(t:ℝ) := by
  have hex (i : ℕ) : center s r i * center t v i =
      f i - hit t v i * (s:ℂ)⁻¹ - hit s r i * (t:ℂ)⁻¹ + (s:ℂ)⁻¹ * (t:ℂ)⁻¹ := by
    rw [center, center, ← hf]
    ring
  have he : tri D (fun i => center s r i * center t v i) -
      (tri D f - (D:ℂ)/((s:ℂ)*t)) =
      -((tri D (hit t v) - (D:ℂ)/t)/s + (tri D (hit s r) - (D:ℂ)/s)/t) := by
    unfold tri
    simp_rw [hex, sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
    have hd : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    have h₁ : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have h₂ : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
    ring
  rw [he, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact add_le_add (div_le_div_of_nonneg_right (tri_hits D t v hD ht) (by positivity))
    (div_le_div_of_nonneg_right (tri_hits D s r hD hs) (by positivity))

theorem tri_center {D s t r v k : ℕ} (hD : 0 < D) (hs : 0 < s) (ht : 0 < t)
    (hst : s.Coprime t) (hr : Nat.ModEq s k r) (hv : Nat.ModEq t k v) :
    ‖tri D (fun i => center s r i * center t v i) -
      (tri D (hit (s*t) k) - (D:ℂ)/((s:ℂ)*t))‖ ≤ 1/(s:ℝ) + 1/(t:ℝ) := by
  refine center_error hD hs ht _ fun i => ?_
  have h : Nat.ModEq (s*t) i k ↔ Nat.ModEq s i r ∧ Nat.ModEq t i v := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hst]
    exact ⟨fun h => ⟨h.1.trans hr, h.2.trans hv⟩, fun h => ⟨h.1.trans hr.symm, h.2.trans hv.symm⟩⟩
  by_cases h₁ : Nat.ModEq s i r <;> by_cases h₂ : Nat.ModEq t i v <;> simp [hit, h, h₁, h₂]

theorem tri_same {D s r v : ℕ} (hD : 0 < D) (hs : 0 < s)
    (hne : ¬ Nat.ModEq s r v) :
    ‖tri D (fun i => center s r i * center s v i)‖ ≤ (D:ℝ)/(s:ℝ)^2 + 2/(s:ℝ) := by
  have he : ∀ i, hit s r i * hit s v i = 0 := by
    intro i
    by_cases h : Nat.ModEq s i r
    · have hv : ¬ Nat.ModEq s i v := fun hi => hne (h.symm.trans hi)
      simp [hit, hv]
    · simp [hit, h]
  have h := center_error hD hs hs (fun _ => 0) he
  have hz : tri D (fun _ => 0) = 0 := by simp [tri]
  rw [hz, zero_sub] at h
  refine (norm_le_norm_sub_add _ (-((D:ℂ)/((s:ℂ)*s)))).trans ?_
  rw [norm_neg, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  exact (add_le_add_left h _).trans (by apply le_of_eq; ring)

end Slope
end
