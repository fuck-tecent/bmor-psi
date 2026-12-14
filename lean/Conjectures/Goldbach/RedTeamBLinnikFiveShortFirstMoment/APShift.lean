import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APShiftTail
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APShiftFree
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APBox

/-! Adapted from GBLin's BlueLinnikSubpowerTripleVariance.ShiftedForms
(ShiftSum), allowing an additional congruence in the first variable. -/

noncomputable section
open Filter MeasureTheory Finset Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap
namespace Five.AP

private theorem tail_err (M s : ℕ) (hM : 1 ≤ M) (w : 𝓢(ℝ, ℂ)) (X : ℕ) (h : ℤ) (L R J : ℕ) :
    tail (err M s w X h) L R J ≤ tail (actual M s w X h) L R J +
      (X:ℝ) * ‖∫ t : ℝ, w t‖ * tail (fun q v => (density h q v : ℂ)) L R J := by
  unfold tail
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => sum_le_sum fun q _ => sum_le_sum fun a _ =>
    sum_le_sum fun l _ => ?_
  unfold err
  split
  · apply (norm_sub_le _ _).trans
    apply add_le_add le_rfl
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_right (div_le_self (by positivity)
      (by exact_mod_cast hM : 1 ≤ (M:ℝ))) (norm_nonneg _)).trans_eq ?_
    ring
  · rw [norm_zero]
    positivity

private theorem combine {X A B C M : ℝ} (hx : 1 ≤ X)
    (ha : 0 < A) {J : ℕ} (hj : (J:ℝ) ≤ X^(0.000004:ℝ)) :
    J*(A * X^(0.99999:ℝ)) + (B * X^(0.999997:ℝ) + X*M*(C*X^(-(0.000003:ℝ)))) ≤
      (A+B+M*C)*X^(0.999997:ℝ) := by
  have hp : 0 < X := by linarith
  have hd : X*M*(C*X^(-(0.000003:ℝ))) = M*C*X^(0.999997:ℝ) := by
    rw [show (0.999997:ℝ) = -0.000003 + 1 by norm_num,Real.rpow_add_one hp.ne']
    ring
  rw [hd,add_mul,add_mul,add_assoc]
  refine add_le_add_left ?_ _
  calc
    _ ≤ X^(0.000004:ℝ) * (A * X^(0.99999:ℝ)) := by gcongr
    _ = A * X^(0.999994:ℝ) := by
      rw [mul_left_comm,← Real.rpow_add hp]
      norm_num
    _ ≤ A * X^(0.999997:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) ha.le

theorem unrestricted (M s : ℕ) (hM : 1 ≤ M) (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R : ℕ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      (L:ℝ)*M ≤ (X:ℝ)^(0.5714:ℝ) → (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      TotalBound (err M s w X h) L R (C * (X:ℝ)^(0.99999:ℝ)) :=
  unrestricted_of_boxed M s hM w (boxed M s hM w)

theorem shifted_unit (M s : ℕ) (hM : 1 ≤ M) (w : 𝓢(ℝ, ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R : ℕ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      (L:ℝ)*M ≤ (X:ℝ)^(0.5714:ℝ) → (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      ∀ α β γ : ℕ → ℂ,
      (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
      ‖restricted (err M s w X h) L R α β γ‖ ≤ C * (X:ℝ)^(0.999997:ℝ) := by
  obtain ⟨A,hA,hf'⟩ := unrestricted M s hM w
  obtain ⟨B,hB,ht'⟩ := tail_actual M s w hw
  obtain ⟨C,hC,hd'⟩ := tail_density
  refine ⟨A+B+‖∫ t : ℝ, w t‖*C, by positivity, ?_⟩
  filter_upwards [hf',ht',hd',eventually_ge_atTop 1] with X hF hT hD hX
  intro h L R hh hsize hL hR α β γ hα hβ hγ
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have h₁ : h.natAbs ≤ X := by
    exact_mod_cast hsize.trans (Real.rpow_le_self_of_one_le hx (by norm_num))
  have hL' : (L:ℝ) ≤ (X:ℝ)^(0.5714:ℝ) :=
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hM : 1 ≤ (M:ℝ))).trans hL
  have h₂ : L ≤ X := by
    exact_mod_cast hL'.trans (Real.rpow_le_self_of_one_le hx (by norm_num))
  have h₃ : R ≤ X := by
    exact_mod_cast hR.trans (Real.rpow_le_self_of_one_le hx (by norm_num))
  let J := ⌊(X:ℝ)^(0.000004:ℝ)⌋₊
  have hfree := hF hh hsize hL hR
  refine (mobius_bound (J := J) (by positivity) hfree α β γ hα hβ hγ).trans ?_
  have htail := (tail_err M s hM w X h L R J).trans (add_le_add (hT hh h₁ hL' hR)
    (mul_le_mul_of_nonneg_left (hD hh h₁ h₂ h₃) (by positivity)))
  exact (add_le_add_right htail _).trans (combine hx hA (Nat.floor_le (by positivity)))

theorem shifted_bound (M s : ℕ) (hM : 1 ≤ M) (w : 𝓢(ℝ, ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R : ℕ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      (L:ℝ)*M ≤ (X:ℝ)^(0.5714:ℝ) → (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      ∀ {A B C : ℝ}, 0 ≤ A → 0 ≤ B → 0 ≤ C →
      ∀ α β γ : ℕ → ℂ, (∀ q ∈ Icc 1 L, ‖α q‖ ≤ A) →
      (∀ a ∈ Icc 1 R, ‖β a‖ ≤ B) → (∀ l ∈ Icc 1 R, ‖γ l‖ ≤ C) →
      ‖restricted (err M s w X h) L R α β γ‖ ≤ A*B*C*(K * (X:ℝ)^(0.999997:ℝ)) := by
  obtain ⟨K,hK,hk⟩ := shifted_unit M s hM w hw
  refine ⟨K,hK,?_⟩
  filter_upwards [hk] with X hx
  intro h L R hh hhx hl hr A B C hA hB hC
  exact amplify (hx hh hhx hl hr) hA hB hC

end Five.AP
