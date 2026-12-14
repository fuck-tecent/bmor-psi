import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith

open Finset

theorem Conjectures.Goldbach.ExploreB53CoprimeResidueAveragePigeonholeMaxMin : (letI := Classical.propDecidable;
∀ {α : Type} (R : Finset α) (pi : α → ℝ) (U gamma : ℝ),
  R.Nonempty → 0 ≤ gamma → gamma < 1 →
  let pi_bar : ℝ := R.sum pi / (R.card : ℝ)
  0 < pi_bar → pi_bar < U → (∀ a ∈ R, pi a ≤ U) →
  let R_rich : Finset α := R.filter (fun a => gamma * pi_bar ≤ pi a)
  ((1 - gamma) / (U / pi_bar - gamma)) * (R.card : ℝ) ≤ (R_rich.card : ℝ)) := by
  classical
  intro α R pi U gamma hR _hg hg1 m hm hU hPi S
  let T := R.filter (fun a => ¬ gamma*m ≤ pi a)
  have hc : (R.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (card_pos.mpr hR))
  have hMean : m*(R.card : ℝ) = R.sum pi := div_mul_cancel₀ _ hc
  have hCard : (S.card : ℝ)+(T.card : ℝ) = (R.card : ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := R) (fun a => gamma*m ≤ pi a))
  have hSum : R.sum pi ≤ (S.card : ℝ)*U+(T.card : ℝ)*(gamma*m) := by
    calc
      R.sum pi ≤ ∑ a ∈ R, if gamma*m ≤ pi a then U else gamma*m := by
        apply sum_le_sum
        intro a ha
        split_ifs with h
        · exact hPi a ha
        · exact (lt_of_not_ge h).le
      _ = _ := by
        rw [sum_ite]
        simp only [sum_const,nsmul_eq_mul,S,T]
  let D := U/m-gamma
  have hDiv : 1 < U/m := (lt_div_iff₀ hm).mpr (by simpa only [one_mul] using hU)
  have hD : 0 < D := by dsimp only [D]; linarith only [hDiv,hg1]
  have hDM : D*m = U-gamma*m := by
    dsimp only [D]
    rw [sub_mul,div_mul_cancel₀ U (ne_of_gt hm)]
  change (1-gamma)/D*(R.card : ℝ) ≤ (S.card : ℝ)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hD).mpr
  apply le_of_mul_le_mul_right (a := m) _ hm
  rw [mul_assoc (S.card : ℝ) D m,hDM]
  rw [←hCard] at hMean ⊢
  nlinarith only [hSum,hMean]
