import Mathlib

theorem Conjectures.Tfc.Q4IsolatingWeightedTriple : (by
  classical
  exact
    let norm3 : (Fin 3 → ℝ) → ℝ := fun z => Real.sqrt ((z 0)^2 + 2*(z 1)^2 + 3*(z 2)^2)
    ∀ (ref center x : Fin 3 → ℝ) (H E L : ℝ),
      0 ≤ H → 0 < E → E^2 = norm3 (x-ref)^2+H^2 →
      E/10 ≤ L → L ≤ 5*E^2 →
      H^2/41 ≤ norm3 (x-ref)^2 →
      norm3 (center-ref) ≤ 4/(10:ℝ)^14 →
      3/1000 < norm3 (x-center)) := by
  intro N r c x H E L _ he heq hl hu hh hc
  have ns (z : Fin 3 → ℝ) : N z ^ 2 = (z 0)^2 + 2*(z 1)^2 + 3*(z 2)^2 :=
    Real.sq_sqrt (by positivity)
  have np (z : Fin 3 → ℝ) : 0 ≤ N z := Real.sqrt_nonneg _
  have el : 1/50 ≤ E := by
    by_contra! h
    linarith only [hl, hu, mul_pos he (sub_pos.mpr h)]
  have er : (1/50 : ℝ)^2 ≤ E^2 := pow_le_pow_left₀ (by norm_num) el 2
  have h1 : (1/50 : ℝ)^2 ≤ 42 * N (x-r)^2 := by linarith only [er, heq, hh]
  have h2 : N (c-r)^2 ≤ (4/(10:ℝ)^14)^2 := pow_le_pow_left₀ (np _) hc 2
  by_contra! hx
  have h3 : N (x-c)^2 ≤ (3/1000:ℝ)^2 := pow_le_pow_left₀ (np _) hx 2
  have aux (i : Fin 3) :
      (x i - r i)^2 ≤ (51/50)*(x i - c i)^2 + 51*(c i - r i)^2 := by
    linarith only [sq_nonneg ((x i - c i) - 50*(c i - r i))]
  rw [ns] at h1 h2 h3
  simp only [Pi.sub_apply] at h1 h2 h3
  linarith only [h1, h2, h3, aux 0, aux 1, aux 2]
