import Conjectures.Goldbach.AlpogeRouteRatiosAnchoredInverseLEnvelope.Variation
namespace ResidualCoarse
set_option maxHeartbeats 1100000 in
theorem assemble (modelInput : (by
  classical
  exact let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let invq : ℕ → ℂ → ℂ := fun q z => if z=1 then 0 else (ζq q z)⁻¹
    let Bq := fun (q : ℕ) (a b s t : ℂ) =>
      ζq q (s+t) * invq q (a+t) * invq q (b+s) * Aq q a b s t
    let g : ℂ → ℂ := fun z => if z=1 then 1 else (z-1)*riemannZeta z
    let Zreg := fun (q : ℕ) (z : ℂ) =>
      g z * ∏ p ∈ q.primeFactors, (1-(p : ℂ)^(-z))
    let U := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ)*Zreg q (a+b)*Bq q a b s t -
        Hq q a b*Zreg q (2-a-b)*Bq q (1-b) (1-a) s t
    let model := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      let v := a+b-1
      if v=0 then deriv (fun z : ℂ => U q (a+z/2) (b+z/2) s t) 0 else U q a b s t/v
    let C := fun η : ℝ =>
      1152*(1+2*72^2)*(120 : ℝ)^28*Real.exp 50*(1+1/(2*η))
    RiemannHypothesis → ∀ (η T : ℝ), 0 < η → η ≤ 1/16 → 0 ≤ T →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ a b s t : ℂ,
      3/8 ≤ a.re → a.re ≤ 5/8 → 3/8 ≤ b.re → b.re ≤ 5/8 →
      s.re = 1/2+η → t.re = 1/2+η →
      |a.im| ≤ T → |b.im| ≤ T → |s.im| ≤ T → |t.im| ≤ T →
      ‖model q a b s t‖ ≤ C η*(q : ℝ)^6*(4+4*T)^32)) (avgInput : (by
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
        36*D^2*(q : ℝ)^(3-a.re-b.re+j)*(2+T)^j*(1+T)^2)) : (by
  classical
  exact let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let invq : ℕ → ℂ → ℂ := fun q z => if z=1 then 0 else (ζq q z)⁻¹
    let Bq := fun (q : ℕ) (a b s t : ℂ) =>
      ζq q (s+t) * invq q (a+t) * invq q (b+s) * Aq q a b s t
    let g : ℂ → ℂ := fun z => if z=1 then 1 else (z-1)*riemannZeta z
    let Zreg := fun (q : ℕ) (z : ℂ) =>
      g z * ∏ p ∈ q.primeFactors, (1-(p : ℂ)^(-z))
    let U := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ)*Zreg q (a+b)*Bq q a b s t -
        Hq q a b*Zreg q (2-a-b)*Bq q (1-b) (1-a) s t
    let model := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      let v := a+b-1
      if v=0 then deriv (fun z : ℂ => U q (a+z/2) (b+z/2) s t) 0 else U q a b s t/v
    let C := fun η : ℝ =>
      1152*(1+2*72^2)*(120 : ℝ)^28*Real.exp 50*(1+1/(2*η))
    let R := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ.LFunction a*(star χ).LFunction b/(χ.LFunction s*(star χ).LFunction t)
    RiemannHypothesis → ∀ (η r T : ℝ), 0 < η → η ≤ 1/16 → 1/2 < r → r ≤ 3/2 → 0 ≤ T →
      let j := (3/2 : ℝ)*Real.log (r/η)-(r-η)
      let h := 2*(r-η)+5*((3/2)*(r-η)-(r^2-η^2)/2)
      let D := (1+1/(r-1/2))*Real.exp (h+4*j)
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ a b s t : ℂ,
      3/8 ≤ a.re → a.re ≤ 5/8 → 3/8 ≤ b.re → b.re ≤ 5/8 →
      s.re = 1/2+η → t.re = 1/2+η →
      |a.im| ≤ T → |b.im| ≤ T → |s.im| ≤ T → |t.im| ≤ T →
      ‖R q a b s t-model q a b s t‖ ≤
        (36*D^2+C η)*(q : ℝ)^(max 6 (9/4+j))*(4+4*T)^(max 32 (j+2))) := by
  classical
  intro ζq Aq Zq prim Me Xqe Hq invq Bq g Zreg U model C R rh η r T hη hη' hr hr' hT
    j h D q _ hq a b s t ha₀ ha₁ hb₀ hb₁ hs ht ha hb hsT htT
  have hmain := modelInput rh η T hη hη' hT q hq a b s t ha₀ ha₁ hb₀ hb₁ hs ht ha hb hsT htT
  have hav := avgInput η r T hη hη' hr hr' hT q hq a b s t ha₀ ha₁ hb₀ hb₁ hs ht ha hb hsT htT
  let Y := 4+4*T
  let p := max 6 (9/4+j)
  let k := max 32 (j+2)
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast (by omega : 1≤q)
  have hY1 : 1≤Y := by dsimp only [Y]; linarith
  have hj : 0≤j := AnchoredInverse.exponent_nonneg hη (by linarith) hr'
  have hC : 0 ≤ C η := by dsimp only [C]; positivity
  have hqp : (q:ℝ)^(3-a.re-b.re+j) ≤ (q:ℝ)^p :=
    Real.rpow_le_rpow_of_exponent_le hq1 (le_trans (by linarith : 3-a.re-b.re+j ≤ 9/4+j) (le_max_right _ _))
  have hY : (2+T)^j*(1+T)^2 ≤ Y^k := by
    calc
      _ ≤ Y^j*Y^2 := mul_le_mul
        (Real.rpow_le_rpow (by linarith) (by dsimp [Y]; linarith) hj)
        (pow_le_pow_left₀ (by linarith) (by dsimp [Y]; linarith) 2) (by positivity)
        (Real.rpow_nonneg (by linarith) _)
      _ = Y^(j+2) := by rw [Real.rpow_add (by linarith : 0<Y),Real.rpow_two]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY1 (le_max_right _ _)
  have h6 : (q:ℝ)^6 ≤ (q:ℝ)^p := by
    simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hq1 (show (6:ℝ) ≤ p from le_max_left _ _)
  have h32 : Y^32 ≤ Y^k := by
    simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hY1 (show (32:ℝ) ≤ k from le_max_left _ _)
  have hav' : ‖R q a b s t‖ ≤ 36*D^2*((q:ℝ)^p*Y^k) := by
    apply hav.trans
    change 36*D^2*(q:ℝ)^(3-a.re-b.re+j)*(2+T)^j*(1+T)^2 ≤ _
    rw [mul_assoc (36*D^2*(q:ℝ)^_)]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hqp hY (by positivity) (by positivity)) (by positivity)
  have hm' : ‖model q a b s t‖ ≤ C η*((q:ℝ)^p*Y^k) := by
    apply hmain.trans
    change C η*(q:ℝ)^6*Y^32 ≤ _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h6 h32 (by positivity) (by positivity)) hC
  apply (norm_sub_le _ _).trans ((add_le_add hav' hm').trans_eq ?_)
  change _ = (36*D^2+C η)*(q:ℝ)^p*Y^k
  ring

end ResidualCoarse
