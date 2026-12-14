import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.SplitLocal

noncomputable section
namespace Goldbach.Splits
open Filter Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open MvPolynomial

lemma log_half {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ 2*b) :
    log (a : ℝ) ≤ log 2 + log (b : ℝ) := by
  rw [← log_mul (by norm_num) (by positivity)]
  exact log_le_log (by positivity) (by exact_mod_cast h)

lemma spacing {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P : MvPolynomial (Fin 4) ℚ) (C : ℝ), P ≠ 0 ∧ (∃ d, P.IsHomogeneous d) ∧
      ∀ {N x y : ℕ}, Good N x → Good N y → x < y → 2*y ≤ N →
        eval ![(N : ℚ), (x : ℚ), (y : ℚ), 1] P ≠ 0 →
        log (y : ℝ) ≤ δ * log (N : ℝ) + log ((y-x : ℕ) : ℝ) + C := by
  obtain ⟨E, hE⟩ := exists_nat_gt (max 40 (11200 / δ))
  obtain ⟨he, he'⟩ := max_lt_iff.mp hE
  have he₀ : 0 < (E : ℝ) := by linarith
  have he₁ : 10 * Fintype.card (Fin 4) ≤ E := by
    rw [Fintype.card_fin]
    exact_mod_cast (show (10 : ℝ) * 4 ≤ (E : ℝ) by linarith)
  have hfac : factor (Fin 4) (Fin 7) E ≤ 4 + δ := by
    norm_num [factor]
    rw [div_le_iff₀ he₀]
    linarith [(div_lt_iff₀ hδ).mp he']
  obtain ⟨P, hp, hom, h⟩ :=
    (uniformFormsBound (Fin 4) (Fin 6)).2 (Fin 7) idx 0 units E he₁
  obtain ⟨B, hb⟩ := h 1 one_pos
  refine ⟨P, B * cost 1 ℚ + 3 * log 2, hp, ⟨_, hom⟩, ?_⟩
  intro N x y hx hy hxy half heval
  have hv : aeval (point N x y ∘ idx 0) P ≠ 0 := by
    rw [aeval_eq_eval, show point N x y ∘ idx 0 = ![(N : ℚ), (x : ℚ), (y : ℚ), 1] from by
      funext i; fin_cases i <;> norm_num [idx, point, forms]]
    exact heval
  have ha : ∀ i, point N x y i ≠ 0 := fun i => by
    unfold point
    exact_mod_cast (forms_pos hx hy i).ne'
  have hs := (total_mean hx hy).trans
    (hb ℚ (point N x y) hv ha (basis_eq hxy hy.lt) (chooseBasis x y))
  rw [height_point hx hy] at hs
  have hn := hy.pos.trans hy.lt
  have hlog : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hn)
  have hn₁ := log_half hn (Nat.sub_pos_of_lt hx.lt) (by omega)
  have hn₂ := log_half hn (Nat.sub_pos_of_lt hy.lt) (by omega)
  have hd := log_half (Nat.succ_pos (y-x)) (Nat.sub_pos_of_lt hxy) (by omega)
  linarith only [hs, hn₁, hn₂, hd, radical_point hx hy, mul_le_mul_of_nonneg_right hfac hlog]

end Goldbach.Splits
