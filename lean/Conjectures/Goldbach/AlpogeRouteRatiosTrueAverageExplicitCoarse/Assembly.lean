import Mathlib
namespace CoarseTrueAverage
set_option maxHeartbeats 1100000 in
theorem assemble (numer : ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ s : ℂ, 3/8 ≤ s.re → s.re ≤ 5/8 →
        ‖χ.LFunction s‖ ≤ 6*(q : ℝ)^(1-s.re)*(1+|s.im|)) (inverse : (by
  classical
  exact
    ∀ (η r : ℝ), 0 < η → η ≤ 1/16 → 1/2 < r → r ≤ 3/2 →
    let j := (3/2 : ℝ)*Real.log (r/η)-(r-η)
    let h := 2*(r-η)+5*((3/2)*(r-η)-(r^2-η^2)/2)
    let D := (1+1/(r-1/2))*Real.exp (h+4*j)
    0 ≤ j ∧ 0 < D ∧
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        ∀ s : ℂ, s.re = 1/2+η →
          max ‖χ.LFunction s‖ ‖(χ.LFunction s)⁻¹‖ ≤
            D*((q : ℝ)*(2+|s.im|))^(j/2))) : (by
  classical
  exact
    ∀ (η r T : ℝ), 0 < η → η ≤ 1/16 → 1/2 < r → r ≤ 3/2 → 0 ≤ T →
    let j := (3/2 : ℝ)*Real.log (r/η)-(r-η)
    let h := 2*(r-η)+5*((3/2)*(r-η)-(r^2-η^2)/2)
    let D := (1+1/(r-1/2))*Real.exp (h+4*j)
    ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ a b s t : ℂ,
      3/8 ≤ a.re → a.re ≤ 5/8 → 3/8 ≤ b.re → b.re ≤ 5/8 →
      s.re = 1/2+η → t.re = 1/2+η →
      |a.im| ≤ T → |b.im| ≤ T → |s.im| ≤ T → |t.im| ≤ T →
      ‖∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ.LFunction a*(star χ).LFunction b/(χ.LFunction s*(star χ).LFunction t)‖ ≤
        36*D^2*(q : ℝ)^(3-a.re-b.re+j)*(2+T)^j*(1+T)^2) := by
  classical
  intro η r T hη hη' hr hr' hT j h D q _ hq a b s t ha₀ ha₁ hb₀ hb₁ hs ht ha hb hsT htT
  let S := Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
  have hj := (inverse η r hη hη' hr hr').1
  change 0 ≤ j at hj
  have hD := (inverse η r hη hη' hr hr').2.1
  change 0 < D at hD
  have hqR : (0:ℝ) < q := by positivity
  have hT2 : 0 < 2+T := by linarith
  let U := (q:ℝ)^(j/2)*(2+T)^(j/2)
  have hU : 0 ≤ U := mul_nonneg (Real.rpow_nonneg hqR.le _) (Real.rpow_nonneg hT2.le _)
  have den (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (z : ℂ)
      (hz : z.re = 1/2+η) (hzT : |z.im| ≤ T) :
      ‖(χ.LFunction z)⁻¹‖ ≤ D*U := by
    have hh := (inverse η r hη hη' hr hr').2.2 q hq χ hp z hz
    change max _ _ ≤ D*((q:ℝ)*(2+|z.im|))^(j/2) at hh
    apply (le_max_right _ _ |>.trans hh).trans
    apply mul_le_mul_of_nonneg_left _ hD.le
    rw [Real.mul_rpow hqR.le (by positivity : 0 ≤ 2+|z.im|)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
      (Real.rpow_nonneg hqR.le _)
  have num (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (z : ℂ)
      (hz₀ : 3/8 ≤ z.re) (hz₁ : z.re ≤ 5/8) (hzT : |z.im| ≤ T) :
      ‖χ.LFunction z‖ ≤ 6*(q:ℝ)^(1-z.re)*(1+T) :=
    (numer q hq χ hp z hz₀ hz₁).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  let B := (6*(q:ℝ)^(1-a.re)*(1+T))*(6*(q:ℝ)^(1-b.re)*(1+T))*(D*U)*(D*U)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have oneTerm (χ : DirichletCharacter ℂ q) (hp : χ ∈ S) :
      ‖χ.LFunction a*(star χ).LFunction b/(χ.LFunction s*(star χ).LFunction t)‖ ≤ B := by
    have hp' := (Finset.mem_filter.mp hp).2
    have hpstar : (star χ).IsPrimitive := by rw [MulChar.star_eq_inv]; exact hp'.inv
    rw [div_eq_mul_inv,mul_inv,norm_mul,norm_mul,norm_mul]
    change _ ≤ _*_*_*_
    rw [mul_assoc (_*_) (D*U) (D*U)]
    exact mul_le_mul (mul_le_mul (num χ hp' a ha₀ ha₁ ha) (num (star χ) hpstar b hb₀ hb₁ hb)
      (norm_nonneg _) (by positivity)) (mul_le_mul (den χ hp' s hs hsT) (den (star χ) hpstar t ht htT)
      (norm_nonneg _) (mul_nonneg hD.le hU)) (by positivity) (by positivity)
  have hcard : (S.card : ℝ) ≤ q := by
    have hc := Finset.card_le_univ S
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at hc
    exact_mod_cast hc.trans q.totient_le
  have hcount (x : ℝ) (hx : 0<x) : x^(j/2)*x^(j/2) = x^j := by
    rw [← Real.rpow_add hx]; congr 1; ring
  calc
    _ ≤ ∑ χ ∈ S, ‖χ.LFunction a*(star χ).LFunction b/(χ.LFunction s*(star χ).LFunction t)‖ := norm_sum_le _ _
    _ ≤ ∑ _χ ∈ S, B := Finset.sum_le_sum oneTerm
    _ = (S.card:ℝ)*B := by simp
    _ ≤ (q:ℝ)*B := mul_le_mul_of_nonneg_right hcard hB
    _ = _ := by
      have hpow : (q:ℝ)^(3-a.re-b.re+j) = q*(q:ℝ)^(1-a.re)*(q:ℝ)^(1-b.re)*(q:ℝ)^j := by
        rw [show 3-a.re-b.re+j = ((1+(1-a.re))+(1-b.re))+j by ring]
        rw [Real.rpow_add hqR,Real.rpow_add hqR,Real.rpow_add hqR,Real.rpow_one]
      dsimp only [B,U]
      rw [hpow,← hcount (q:ℝ) hqR,← hcount (2+T) hT2]
      ring

end CoarseTrueAverage
