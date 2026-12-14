import Conjectures.Goldbach.Anon03Single.AsCombineDefs

/-!
Filter the argument of the weight by coprimality with the shift. A common
rotation converts the desired norm to a single signed real sum, with no
loss in the bound. The shifted argument vanishes throughout the initial
segment where natural subtraction truncates.
-/

open Finset Filter ArithmeticFunction
open scoped Classical ComplexConjugate
noncomputable section
namespace ASingle.TI

private lemma rotation (z : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ (c*z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨0,by simp,by simp [hz]⟩
  have hp := norm_pos_iff.mpr hz
  refine ⟨conj z / (‖z‖:ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hp.le,
      div_self hp.ne']
  · rw [div_mul_eq_mul_div, mul_comm (conj z), Complex.mul_conj, Complex.div_ofReal_re,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq, sq, mul_div_cancel_right₀ _ hp.ne']

private def restrictWeight (h : ℕ) (c : ℂ) (F : ℕ → ℂ) (v : ℕ) : ℂ :=
  if v.Coprime h then c * F v else 0

private lemma restrict_good {ε : ℝ} {H : ℕ} (h : ℕ) {F σ : ℕ → ℂ} (hF : Good ε H F σ)
    {c : ℂ} (hc : ‖c‖ ≤ 1) :
    Good ε H (restrictWeight h c F) (fun p => if p.Coprime h then σ p else 0) := by
  constructor
  · simp [restrictWeight,hF.zero]
  · intro v
    unfold restrictWeight
    split
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hF.bd v)
    · simp
  · intro p
    split
    · exact hF.weight p
    · simp
  · intro j hj p hp t hpt
    unfold restrictWeight
    by_cases hph : p.Coprime h
    · rw [ite_eq_left hph]
      by_cases hth : t.Coprime h
      · rw [ite_eq_left (hph.mul_left hth), ite_eq_left hth, hF.mul j hj p hp t hpt,
          mul_left_comm]
      · rw [ite_eq_right (mt (fun hv => (Nat.coprime_mul_iff_left.mp hv).2) hth),
          ite_eq_right hth, mul_zero]
    · rw [ite_eq_right (mt (fun hv => (Nat.coprime_mul_iff_left.mp hv).1) hph),
        ite_eq_right hph, zero_mul]

private lemma restrict_cop (h : ℕ) (c : ℂ) (F : ℕ → ℂ) (v : ℕ)
    (hv : restrictWeight h c F v ≠ 0) : v.Coprime h := by
  by_contra hn
  exact hv (ite_eq_right hn)

private lemma realSum_rotate {ε : ℝ} {H k X h : ℕ} {F σ : ℕ → ℂ}
    (hF : Good ε H F σ) (c : ℂ) :
    realSum ε H k X h (restrictWeight h c F) =
      (c * ∑ n ∈ (Ioo 0 X).filter (fun n => n.Coprime h ∧ Typical ε H k (n-h)),
        (liouville n : ℂ) * F (n-h)).re := by
  rw [realSum,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun n hn => ?_
  have he : restrictWeight h c F (n-h) = c * F (n-h) := by
    by_cases hle : h ≤ n
    · exact ite_eq_left ((Nat.coprime_sub_self_left hle).mpr (mem_filter.mp hn).2.1)
    · simp [restrictWeight,Nat.sub_eq_zero_of_le (le_of_not_ge hle),hF.zero]
  rw [he,mul_left_comm c (liouville n : ℂ),← Complex.ofReal_intCast,Complex.mul_re (↑(liouville n : ℝ)) _,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma inner_lift (hreal : ∀ {ε B A : ℝ}, 0 < ε → ε < 1 → 0 < B → 0 < A →
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, Valid B H X h →
      ∀ F σ : ℕ → ℂ, Good ε H F σ → (∀ v, F v ≠ 0 → v.Coprime h) →
      |realSum ε H k X h F| ≤ (X:ℝ)/(Real.log H)^A) : ASingle.Core := by
  intro ε B A he he1 hB hA
  obtain ⟨k,hk,hk'⟩ := hreal he he1 hB hA
  refine ⟨k,hk,?_⟩
  filter_upwards [hk'] with H hbound
  intro X h hh hd hb hl hx F σ hF
  obtain ⟨c,hc,heq⟩ := rotation (∑ n ∈ (Ioo 0 X).filter
    (fun n => n.Coprime h ∧ Typical ε H k (n-h)), (liouville n : ℂ) * F (n-h))
  have hr := hbound X h ⟨hh,hd,hb,hl,hx⟩ _ _ (restrict_good h hF hc) (restrict_cop h c F)
  rw [realSum_rotate hF c,heq,abs_of_nonneg (norm_nonneg _)] at hr
  exact hr

end ASingle.TI
end
