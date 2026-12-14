import Mathlib

theorem Conjectures.Goldbach.SynthB47SquarefreeErdosKacIntersectionFloor : (letI := Classical.propDecidable;
∀ (N : ℕ) (L C_TK lam eps : ℝ),
  1 ≤ N → 0 < L → 0 < C_TK → 0 < lam → 0 ≤ eps →
  let sqf : Finset ℕ := (Finset.Icc 1 N).filter (fun n => Squarefree n);
  let tail : Finset ℕ := (Finset.Icc 1 N).filter (fun n => lam * Real.sqrt L ≤ |(n.primeFactors.card : ℝ) - L|);
  let good : Finset ℕ := (Finset.Icc 1 N).filter (fun n => Squarefree n ∧ |(n.primeFactors.card : ℝ) - L| < lam * Real.sqrt L);
  ((6 / Real.pi ^ 2 - eps) * (N : ℝ) ≤ (sqf.card : ℝ)) →
  ((tail.card : ℝ) ≤ (C_TK / lam ^ 2) * (N : ℝ)) →
  ((6 / Real.pi ^ 2 - eps - C_TK / lam ^ 2) * (N : ℝ) ≤ (good.card : ℝ)) ∧
  ((eps < (1 : ℝ) / 10 ∧ 2 * C_TK < lam ^ 2) → 0 < (6 / Real.pi ^ 2 - (3 : ℝ) / 5) * (N : ℝ) ∧ (6 / Real.pi ^ 2 - (3 : ℝ) / 5) * (N : ℝ) < (good.card : ℝ))) := by
  intro N L C l e hN hL hC hl he S T G hS hT
  have hsub : S ⊆ G ∪ T := by
    intro n hn
    dsimp only [S] at hn; simp only [Finset.mem_filter] at hn; obtain ⟨hn,hs⟩ := hn
    by_cases h : l * Real.sqrt L ≤ |(n.primeFactors.card : ℝ)-L|
    · apply Finset.mem_union_right; dsimp only [T]; simp only [Finset.mem_filter]; exact ⟨hn,h⟩
    · apply Finset.mem_union_left; dsimp only [G]; simp only [Finset.mem_filter]; exact ⟨hn,hs,lt_of_not_ge h⟩
  have hc : (S.card : ℝ) ≤ G.card + T.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  constructor
  · linarith only [hc,hS,hT]
  · rintro ⟨he',hl'⟩
    have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0<N)
    have hp : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2,Real.pi_pos, sq_nonneg (Real.pi - 3.15), mul_pos (show 0 < 3.15 - Real.pi by linarith [Real.pi_lt_d2]) (show 0 < 3.15 + Real.pi by linarith [Real.pi_pos])]
    have ha : 3/5 < 6/Real.pi^2 := (lt_div_iff₀ (by positivity)).2 (by linarith)
    have hb : C/l^2 < 1/2 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    exact ⟨mul_pos (sub_pos.mpr ha) hn, by nlinarith only [hc,hS,hT,mul_pos (show 0 < 3/5-e-C/l^2 by linarith) hn]⟩
