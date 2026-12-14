import Mathlib

theorem Conjectures.Goldbach.LiuPcAcollapse : (by
  classical
  exact
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    let Good := fun W : ℝ → ℂ => ContDiff ℝ ⊤ W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let H := fun (W : ℝ → ℂ) (X : ℝ) (N : ℕ) => ∑' k : ℕ, if k=0 then (0:ℂ) else
      (S (k*N):ℂ)*(2*((J W (k*N/X)).re:ℂ)-D W (k*N/X))
    ∀ W, Small W → ∀ n : ℕ, 0<n → H W n n = -(S n:ℂ)*D W 1) := by
  dsimp only
  rintro W ⟨hw, _⟩ n hn
  have hz : W = fun _ => (0 : ℂ) := by
    apply (hw.1.analyticOnNhd (s := Set.univ)).eq_of_eventuallyEq
      analyticOnNhd_const (z₀ := -1)
    filter_upwards [gt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with x hx
    exact image_eq_zero_of_notMem_tsupport fun h => (not_lt_of_ge hx.le) (hw.2.2 h)
  subst W
  simp
