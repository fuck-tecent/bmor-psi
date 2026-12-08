import Mathlib

theorem Conjectures.Goldbach.LiLiuBumpTotalWeightedPairMass : (by
  classical
  exact
    let rho : ℝ → ℝ := fun u =>
      if 0 < u ∧ u < 1 then Real.exp (-1 / (u * (1 - u))) else 0
    let k : ℕ → ℕ := fun N => max 1 ⌊(Real.log N) ^ 2⌋₊
    let mass : ℝ := ∫ u : ℝ, rho u ^ 2
    let energy : ℝ := ∫ u : ℝ, deriv rho u ^ 2
    let U : ℕ → ℝ := fun l =>
      Real.exp 2 / (2 * Real.pi) * (1 + 256 * (l : ℝ) ^ 2 * energy / mass)
    let width : ℕ → ℝ := fun l => 1 / (16 * (l : ℝ))
    let bump : (l : ℕ) → Fin (2 * l) → ℝ → ℝ := fun l i u =>
      let w := width l
      let a : ℝ := 3 / 8 + (i.val : ℝ) * w
      (rho ((u - a) / w) + rho ((1 - u - a) / w)) / Real.sqrt (2 * w * mass)
    let test : (l : ℕ) → (Fin (2 * l) → ℝ) → ℝ → ℝ := fun l a u =>
      ∑ i : Fin (2 * l), a i * bump l i u
    let bumpMass : (N l : ℕ) → Fin (2 * l) → ℝ := fun N l i =>
      (∑ m ∈ Finset.range N,
        if Nat.Coprime m N then
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - m) *
            bump l i ((m : ℝ) / N) ^ 2
        else 0) / N

    ∀ (N l : ℕ), 0 < l → 0 < mass →
      (∑ i : Fin (2*l), bumpMass N l i) =
        (∑ m ∈ Finset.range N, if Nat.Coprime m N then
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N-m) *
            (∑ i : Fin (2*l),
              let a : ℝ := 3/8 + (i.val : ℝ)*width l
              let u : ℝ := (m : ℝ)/N
              (rho ((u-a)/width l)^2 + rho ((1-u-a)/width l)^2)/(2*width l*mass))
          else 0) / N) := by
  classical
  dsimp only
  intro N l hl hm
  let rho : ℝ → ℝ := fun u =>
    if 0 < u ∧ u < 1 then Real.exp (-1 / (u * (1-u))) else 0
  let mass : ℝ := ∫ u : ℝ, rho u ^ 2
  let w : ℝ := 1 / (16*(l : ℝ))
  change 0 < mass at hm
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl
  have hw : 0 < w := by dsimp [w]; positivity
  have hscale : 16*(l : ℝ)*w = 1 := by dsimp [w]; field_simp
  have hpoint (i : Fin (2*l)) (u : ℝ) :
      ((rho ((u-(3/8+(i.val : ℝ)*w))/w) +
        rho ((1-u-(3/8+(i.val : ℝ)*w))/w))/Real.sqrt (2*w*mass))^2 =
      (rho ((u-(3/8+(i.val : ℝ)*w))/w)^2 +
        rho ((1-u-(3/8+(i.val : ℝ)*w))/w)^2)/(2*w*mass) := by
    let a : ℝ := 3/8+(i.val : ℝ)*w
    have hi : (i.val : ℝ)+1 ≤ 2*(l : ℝ) := by
      exact_mod_cast (show i.val+1 ≤ 2*l by omega)
    have hiw := mul_le_mul_of_nonneg_right hi hw.le
    have ha : a+w ≤ 1/2 := by dsimp [a]; nlinarith
    have hcross : rho ((u-a)/w) * rho ((1-u-a)/w) = 0 := by
      by_cases hleft : 0 < (u-a)/w ∧ (u-a)/w < 1
      · by_cases hright : 0 < (1-u-a)/w ∧ (1-u-a)/w < 1
        · have h1 := (div_lt_iff₀ hw).mp hleft.2
          have h2 := (div_lt_iff₀ hw).mp hright.2
          exfalso
          linarith
        · simp [rho, hright]
      · simp [rho, hleft]
    change ((rho ((u-a)/w)+rho ((1-u-a)/w))/Real.sqrt (2*w*mass))^2 = _
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*w*mass)]
    congr 1
    nlinarith
  change (∑ i : Fin (2*l), (∑ m ∈ Finset.range N,
    if Nat.Coprime m N then
      ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N-m) *
      ((rho (((m : ℝ)/N-(3/8+(i.val : ℝ)*w))/w) +
        rho ((1-(m : ℝ)/N-(3/8+(i.val : ℝ)*w))/w))/Real.sqrt (2*w*mass))^2
    else 0)/N) = _
  simp_rw [hpoint]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro m hmN
  by_cases hc : Nat.Coprime m N
  · simp only [if_pos hc]
    rw [Finset.mul_sum]
  · simp only [if_neg hc, Finset.sum_const_zero]
