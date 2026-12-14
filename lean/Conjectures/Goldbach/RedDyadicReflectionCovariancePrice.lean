import Mathlib

theorem Conjectures.Goldbach.RedDyadicReflectionCovariancePrice : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p:ℝ) else 0
    ∀ k : ℕ, 12 ≤ k → ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
    let n : ℕ := 2^k
    let H : ℕ := 2^(k-k/4)
    let B : ℕ := 2^(k/4-3)
    let a := fun j t : ℕ => w (n/2+j*H+t)
    let b := fun j t : ℕ => w (n-(n/2+j*H+t))
    let D := ∑ j ∈ Finset.range B, (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H,
      (a j s-a j t)*(b j s-b j t)) / (2*(H:ℝ))
    let W := ∑ j ∈ Finset.range B, ∑ t ∈ Finset.range H, a j t*b j t
    (∀ j ∈ Finset.range B, (1-ε)*H ≤ ∑ t ∈ Finset.range H, a j t) →
    (∀ j ∈ Finset.range B, (1-ε)*H ≤ ∑ t ∈ Finset.range H, b j t) →
      (W = 0 → D ≤ -(1-ε)^2*n/8) ∧
      (-(n:ℝ)/64 ≤ D → (1-ε)^2*n/8 - (n:ℝ)/64 ≤ W)) := by
  intro w k hk ε hε0 hε1 n H B a b D W hA hB
  have key : ∀ (f g : ℕ → ℝ) (m : ℕ), ∑ s ∈ Finset.range m, ∑ t ∈ Finset.range m, (f s - f t)*(g s - g t) = 2*(m:ℝ)*∑ t ∈ Finset.range m, f t * g t - 2*((∑ t ∈ Finset.range m, f t)*(∑ t ∈ Finset.range m, g t)) := by
    intro f g m
    have h1 : ∀ s, ∑ t ∈ Finset.range m, (f s - f t)*(g s - g t) = (m:ℝ)*(f s*g s) - f s * (∑ t ∈ Finset.range m, g t) - g s * (∑ t ∈ Finset.range m, f t) + ∑ t ∈ Finset.range m, f t * g t := by
      intro s
      have e : ∀ t, (f s - f t)*(g s - g t) = f s * g s - f s * g t - g s * f t + f t * g t := fun t => by ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun s _ => h1 s)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hHpos : (0:ℝ) < (H:ℝ) := by
    simp only [H]
    positivity
  have hnat : n = 8*(B*H) := by
    simp only [n, B, H]
    rw [show (8:ℕ) = 2^3 by norm_num, ← pow_add, ← pow_add]
    congr 1
    omega
  have hn : (n:ℝ) = 8*((B:ℝ)*(H:ℝ)) := by exact_mod_cast hnat
  have hDj : ∀ j, (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, (a j s - a j t)*(b j s - b j t))/(2*(H:ℝ)) = ∑ t ∈ Finset.range H, a j t * b j t - (∑ t ∈ Finset.range H, a j t)*(∑ t ∈ Finset.range H, b j t)/(H:ℝ) := by
    intro j
    rw [key (a j) (b j) H]
    field_simp
  have hlow : ∀ j ∈ Finset.range B, (1-ε)^2*(H:ℝ) ≤ (∑ t ∈ Finset.range H, a j t)*(∑ t ∈ Finset.range H, b j t)/(H:ℝ) := by
    intro j hj
    rw [le_div_iff₀ hHpos]
    have h1 := hA j hj
    have h2 := hB j hj
    have h0 : 0 ≤ (1-ε)*(H:ℝ) := by nlinarith
    nlinarith [mul_le_mul h1 h2 h0 (le_trans h0 h1)]
  have hDeq : D = W - ∑ j ∈ Finset.range B, (∑ t ∈ Finset.range H, a j t)*(∑ t ∈ Finset.range H, b j t)/(H:ℝ) := by
    simp only [D, W]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => hDj j)
  have hsum := Finset.sum_le_sum hlow
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hD : D ≤ W - (1-ε)^2*(n:ℝ)/8 := by
    rw [hDeq, hn]
    nlinarith
  constructor
  · intro hW
    rw [hW] at hD
    linarith
  · intro h
    linarith
