import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLargeConductorExplicitCoarseBudget.Affine
import Conjectures.Goldbach.AlpogeRouteWeightedConductorAdjustableLoss

open Finset
namespace LargeConductorBudget

/- 归一化求和引理取自 c8e0006f 的 AlpogeRouteRatiosSqrtMellinTotalInterior.Normalize。 -/
theorem normalize {N : ℕ} (hN : 0 < N) (a s τ C K : ℝ) (hC : 0 ≤ C)
    (f : ℕ → ℝ) (Q : Finset ℕ) (hQ : Q ⊆ N.divisors)
    (hf : ∀ q ∈ Q, f q ≤ C*(q:ℝ)^s)
    (hb : ((N:ℝ)/(N.totient:ℝ))*(∑ q ∈ N.divisors, ((q:ℝ)/N)^s) ≤ K*(N:ℝ)^τ) :
    (N:ℝ)^a/(N.totient:ℝ)*(∑ q ∈ Q, f q) ≤ C*K*(N:ℝ)^(s+a+τ-1) := by
  let V := ∑ q ∈ N.divisors, ((q:ℝ)/N)^s
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hns := Real.rpow_pos_of_pos hn s
  have he : (∑ q ∈ N.divisors, (q:ℝ)^s) = (N:ℝ)^s*V := by
    rw [show V=∑ q ∈ N.divisors, ((q:ℝ)/N)^s from rfl,mul_sum]
    apply sum_congr rfl
    intro q _
    rw [Real.div_rpow (Nat.cast_nonneg q) hn.le]
    field_simp
  have hsum : (∑ q ∈ Q, f q) ≤ C*((N:ℝ)^s*V) := by
    rw [← he]
    calc
      _ ≤ ∑ q ∈ Q, C*(q:ℝ)^s := sum_le_sum hf
      _ = C*∑ q ∈ Q, (q:ℝ)^s := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hQ
        (fun q _ _ => Real.rpow_nonneg (Nat.cast_nonneg q) _)) hC
  have he₁ : (N:ℝ)^(s+a-1)*N=(N:ℝ)^s*(N:ℝ)^a := by
    rw [← Real.rpow_add_one hn.ne',← Real.rpow_add hn]
    congr 1
    ring
  have he₂ : (N:ℝ)^(s+a-1)*(N:ℝ)^τ=(N:ℝ)^(s+a+τ-1) := by
    rw [← Real.rpow_add hn]
    congr 1
    ring
  calc
    _ ≤ (N:ℝ)^a/(N.totient:ℝ)*(C*((N:ℝ)^s*V)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (C*(N:ℝ)^(s+a-1))*(((N:ℝ)/(N.totient:ℝ))*V) := by
      calc
        _ = C*((N:ℝ)^s*(N:ℝ)^a)*V/(N.totient:ℝ) := by ring
        _ = _ := by rw [← he₁];ring
    _ ≤ (C*(N:ℝ)^(s+a-1))*(K*(N:ℝ)^τ) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by rw [← he₂];ring

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem assemble (coarse : by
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
        (36*D^2+C η)*(q : ℝ)^(max 6 (9/4+j))*(4+4*T)^(max 32 (j+2))) (boxes : by
  classical
  exact let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let raw := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * Zq q a b s t + Hq q a b * Zq q (1-b) (1-a) s t
    let box := fun (q : ℕ) (η : ℝ) (a b s t : ℂ) =>
      a.re = 1/2 ∧ b.re = 1/2 ∧ s.re = 1/2+η ∧ t.re = 1/2+η ∧
      max (max |a.im| |b.im|) (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ))
    let M := fun (q : ℕ) [NeZero q] (a b s t V : ℂ) =>
      if a+b=1 then Filter.Tendsto (fun z : ℂ => raw q z b s t)
        (nhdsWithin a {a}ᶜ) (nhds V) else V = raw q a b s t
    let RC := fun (ω : ℝ) =>
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℕ) [NeZero q], 1 < q → ∀ a b s t : ℂ, box q η a b s t → ∃ V : ℂ,
          M q a b s t V ∧
          ‖(∑ χ ∈ prim q, DirichletCharacter.LFunction χ a * DirichletCharacter.LFunction (star χ) b /
              (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction (star χ) t)) - V‖ ≤
            C * (q : ℝ) ^ (1 - ω + ε) * (1 + max (max |a.im| |b.im|) (max |s.im| |t.im|)) ^ B
    let invq : ℕ → ℂ → ℂ := fun q z => if z=1 then 0 else (ζq q z)⁻¹
    let Bq := fun (q : ℕ) (a b s t : ℂ) =>
      ζq q (s+t) * invq q (a+t) * invq q (b+s) * Aq q a b s t
    let regularMain := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * ζq q (a+b) * Bq q a b s t +
        Hq q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let R := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ.LFunction a * (star χ).LFunction b /
        (χ.LFunction s * (star χ).LFunction t)
    let E := fun (q : ℕ) [NeZero q] (a b s t : ℂ) => R q a b s t-regularMain q a b s t
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
      Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let signedH := fun (q : ℕ) [NeZero q] (a b : ℂ) =>
      (Me q 0 : ℂ)*Xqe q 0 a*Xqe q 0 b-(Me q 1 : ℂ)*Xqe q 1 a*Xqe q 1 b
    let signedR := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ (-1 : ZMod q) *
        (χ.LFunction a * (star χ).LFunction b / (χ.LFunction s * (star χ).LFunction t))
    let F := fun (q : ℕ) [NeZero q] (s t u v : ℂ) =>
      let a := s+u
      let b := t+v
      W s t * (signedR q a b s t -
        ((Me q 0 : ℂ)-(Me q 1 : ℂ))*ζq q (a+b)*Bq q a b s t -
        signedH q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t)
    GRH → ∀ (η C₀ C₁ B ω ε : ℝ), 0 < η → η ≤ 1/16 → 0 < C₀ → 0 < C₁ →
      0 ≤ B → 0 < ω → ω ≤ 1/2 → 0 < ε → ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      let L := Real.log (2*(q : ℝ))
      let A := C₀*(q : ℝ)^(1-ω+ε)*(1+100*L)^B
      let U := C₁*(q : ℝ)^11*(4+400*L)^10
      let point : ℝ → ℂ := fun y => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
      ∀ Height : ℝ, 0 ≤ Height → Height ≤ 90*L →
      let Box : Set (ℝ × ℝ) := {p | |p.1| ≤ Height ∧ |p.2| ≤ Height}
      (∀ s t : ℂ, s.re = 1/2+η → t.re = 1/2+η → |s.im| ≤ Height → |t.im| ≤ Height →
        ∀ a b : ℂ, a.re = 1/2 → b.re = 1/2 → |a.im| ≤ 100*L → |b.im| ≤ 100*L →
          a+b ≠ 1 → ‖E q a b s t‖ ≤ A) →
      (∀ s t : ℂ, s.re = 1/2+η → t.re = 1/2+η → |s.im| ≤ Height → |t.im| ≤ Height →
        ∀ a b : ℂ, |a.re-1/2| ≤ 1/8 → |b.re-1/2| ≤ 1/8 →
          |a.im| ≤ 100*L → |b.im| ≤ 100*L → a+b ≠ 1 → ‖E q a b s t‖ ≤ U) →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ η/4 →
        let δ := η+ρ
        let I := A^(1-8*δ)*U^(8*δ)*(max 1 (U/A))^(Real.sqrt 2/Real.cosh (36*Real.pi*L))
        let G := fun p : ℝ × ℝ =>
          ‖deriv (fun v : ℂ => deriv (fun u : ℂ => F q (point p.1) (point p.2) u v) 0) 0‖
        MeasureTheory.IntegrableOn G Box ∧
          (∫ p in Box, G p) ≤ Real.exp 21/η * (64*(q : ℝ)^(-(3/2)*η)+1/8) *
            I/ρ^2 * (16/25) * ((1+Height)^5-1)) : (by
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
    let regularMain := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * ζq q (a+b) * Bq q a b s t +
        Hq q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let R := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ.LFunction a * (star χ).LFunction b /
        (χ.LFunction s * (star χ).LFunction t)
    let E := fun (q : ℕ) [NeZero q] (a b s t : ℂ) => R q a b s t-regularMain q a b s t
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
      Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let signedH := fun (q : ℕ) [NeZero q] (a b : ℂ) =>
      (Me q 0 : ℂ)*Xqe q 0 a*Xqe q 0 b-(Me q 1 : ℂ)*Xqe q 1 a*Xqe q 1 b
    let signedR := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ (-1 : ZMod q) *
        (χ.LFunction a * (star χ).LFunction b / (χ.LFunction s * (star χ).LFunction t))
    let F := fun (q : ℕ) [NeZero q] (s t u v : ℂ) =>
      let a := s+u
      let b := t+v
      W s t * (signedR q a b s t -
        ((Me q 0 : ℂ)-(Me q 1 : ℂ))*ζq q (a+b)*Bq q a b s t -
        signedH q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t)
    GRH → ∀ (η ρ r C₀ B ω ε τ : ℝ),
      0 < η → η ≤ 1/16 → 0 < ρ → ρ ≤ η/4 →
      1/2 < r → r ≤ 3/2 → 0 < C₀ → 0 ≤ B → 0 < ω → ω ≤ 1/2 → 0 < ε → 0 < τ →
      ∀ P : ℕ, 4 ≤ P → 4 ≤ τ*Real.sqrt P →
    let K := fun P : ℕ => ∏ p ∈ (Finset.range P).filter Nat.Prime,
      (((p : ℝ)/(p-1))/(1-1/Real.sqrt p))
    let θ := 8*(η+ρ)
    let A := fun (q : ℕ) (L : ℝ) => C₀*(q : ℝ)^(1-ω+ε)*(1+100*L)^B
    let C := fun η : ℝ =>
      1152*(1+2*72^2)*(120 : ℝ)^28*Real.exp 50*(1+1/(2*η))
    let j := (3/2 : ℝ)*Real.log (r/η)-(r-η)
    let h := 2*(r-η)+5*((3/2)*(r-η)-(r^2-η^2)/2)
    let Danchor := (1+1/(r-1/2))*Real.exp (h+4*j)
    let C₁ := 36*Danchor^2+C η
    let pCoarse := max 6 (9/4+j)
    let kCoarse := max 32 (j+2)
    let s := (1-θ)*(1-ω+ε)+θ*pCoarse
    let b := (1-θ)*B+θ*kCoarse
    let D := Real.exp ((pCoarse+100*kCoarse)/2916) *
      (max 1 ((4 : ℝ)^kCoarse*C₁/C₀))^(Real.sqrt 2/Real.cosh (36*Real.pi*Real.log 26)) *
      C₀^(1-θ)*((4 : ℝ)^kCoarse*C₁)^θ
    let H := fun q : ℕ => 30*Real.log (2*(q : ℝ))+60
    let spectrum := fun y : ℝ => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let term := fun (q : ℕ) [NeZero q] =>
      ∫ p : ℝ × ℝ in {p | |p.1| ≤ H q ∧ |p.2| ≤ H q},
        ‖deriv (fun v : ℂ => deriv (fun u : ℂ => F q (spectrum p.1) (spectrum p.2) u v) 0) 0‖
    ∀ N : ℕ, 4000000000000000000 ≤ N →
      let Q := N.divisors.filter (fun q => 13 ≤ q)
      (∀ (q : ℕ) [NeZero q], q ∈ Q →
        let L := Real.log (2*(q : ℝ))
        ∀ z w : ℂ, z.re = 1/2+η → w.re = 1/2+η → |z.im| ≤ H q → |w.im| ≤ H q →
          ∀ a b : ℂ, a.re = 1/2 → b.re = 1/2 → |a.im| ≤ 100*L → |b.im| ≤ 100*L →
            a+b ≠ 1 → ‖E q a b z w‖ ≤ A q L) →
      (N : ℝ)^(2*η)/(N.totient : ℝ) *
        (∑ q ∈ Q, if hq : q = 0 then 0 else @term q ⟨hq⟩) ≤
        (65*Real.exp 21)/(η*ρ^2) * D * K P *
          (N : ℝ)^(s+2*η+τ-1) * (1+100*Real.log (2*(N : ℝ)))^b *
          (16/25) * ((1+H N)^5-1)) := by
  classical
  intro ζq Aq Zq prim Me Xqe Hq invq Bq regularMain GRH R E sinc w W signedH signedR F
    grh η ρ r C₀ B ω ε τ hη hη1 hρ hρη hr hr1 hC₀ hB hω hω1 hε hτ P hP hPτ K θ A C j h Danchor C₁ pCoarse kCoarse s b D H spectrum term N hN Q input
  have hθ : 0 ≤ θ := by dsimp only [θ];positivity
  have hθ1 : θ ≤ 1 := by dsimp only [θ];linarith
  have hC : 0 < C η := by dsimp only [C]; positivity
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  have hp : 6 ≤ pCoarse := le_max_left _ _
  have hk : 32 ≤ kCoarse := le_max_left _ _
  have hAff := LargeConductorBudget.affine θ C₀ C₁ B ω ε pCoarse kCoarse hθ hθ1 hC₀ hC₁ hB hω hω1 hε.le hp hk
  dsimp only at hAff
  rw [mul_comm pCoarse θ, mul_comm kCoarse θ] at hAff
  let U := fun (q : ℕ) (L : ℝ) => C₁*(q:ℝ)^pCoarse*(4+400*L)^kCoarse
  have rh : RiemannHypothesis := by
    intro z hz htriv hz1
    have hpz : 0 < z.re := by
      by_contra hn
      exact htriv ((riemannZeta_eq_zero_iff_of_re_nonpos (le_of_not_gt hn)).mp hz)
    have h1z : z.re < 1 := by
      by_contra hn
      exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hn) hz
    exact grh 1 (1 : DirichletCharacter ℂ 1) z hpz h1z (by simpa using hz)

  have hs : (1/2:ℝ) ≤ s := hAff.1
  have hb : 0 ≤ b := hAff.2.1
  have hD : 0 ≤ D := by dsimp only [D];positivity
  let Z := fun q : ℕ => (1+100*Real.log (2*(q:ℝ)))^b
  let Y := fun q : ℕ => (1+H q)^5-1
  let c := (65*Real.exp 21)/(η*ρ^2)*D*Z N*(16/25)*Y N
  have hN3 : 3 ≤ N := by omega
  have hlog (q : ℕ) (hq : 3 ≤ q) : 1 ≤ Real.log (2*(q:ℝ)) := by
    have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  have hpH (q : ℕ) (hq : 3 ≤ q) : 0 ≤ H q := by
    dsimp only [H]; linarith only [hlog q hq]
  have hpZ (q : ℕ) (hq : 3 ≤ q) : 0 ≤ Z q := by
    dsimp only [Z]
    exact Real.rpow_nonneg (by linarith only [hlog q hq]) _
  have hpY (q : ℕ) (hq : 3 ≤ q) : 0 ≤ Y q :=
    sub_nonneg.mpr (one_le_pow₀ (show 1 ≤ 1+H q by linarith only [hpH q hq]))
  have hc0 : 0 ≤ c := by dsimp only [c]; have := hpZ N hN3; have := hpY N hN3; positivity
  let f := fun q : ℕ => if hq : q=0 then 0 else @term q ⟨hq⟩
  have hQ : Q ⊆ N.divisors := filter_subset _ _
  have hf (q : ℕ) (hqQ : q ∈ Q) : f q ≤ c*(q:ℝ)^s := by
    have hq13 : 13 ≤ q := (mem_filter.mp hqQ).2
    have hq : 3 ≤ q := by omega
    have hq0 : q ≠ 0 := by omega
    letI : NeZero q := ⟨hq0⟩
    have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
    have hqN : (q:ℝ) ≤ N := by exact_mod_cast Nat.divisor_le (hQ hqQ)
    let L := Real.log (2*(q:ℝ))
    have hL : 1 ≤ L := hlog q hq
    have hLup : L ≤ Real.log (2*(N:ℝ)) := Real.log_le_log (by positivity) (by linarith)
    have hHup : H q ≤ H N := by dsimp only [H];linarith only [hLup]
    have hHcap : H q ≤ 90*L := by change 30*L+60 ≤ _;linarith only [hL]
    have hZup : Z q ≤ Z N := Real.rpow_le_rpow
      (by change 0 ≤ 1+100*L;linarith only [hL]) (by linarith only [hLup]) hb
    have hYup : Y q ≤ Y N := sub_le_sub_right
      (pow_le_pow_left₀ (by linarith only [hpH q hq]) (by linarith only [hHup]) 5) _
    let V := (A q L)^(1-θ)*(U q L)^θ*(max 1 (U q L/A q L))^(Real.sqrt 2/Real.cosh (36*Real.pi*L))
    have hA : 0 < A q L := by dsimp only [A];positivity
    have hU : 0 < U q L := by dsimp only [U];positivity
    have hV0 : 0 ≤ V := by dsimp only [V];positivity
    have hV : V ≤ D*(q:ℝ)^s*Z N := (hAff.2.2 q hq13).trans (mul_le_mul_of_nonneg_left hZup (by positivity))
    have hpow := Real.rpow_le_one_of_one_le_of_nonpos (show (1:ℝ) ≤ q by linarith)
      (show -(3/2:ℝ)*η ≤ 0 by linarith)
    have h65 : 64*(q:ℝ)^(-(3/2:ℝ)*η)+1/8 ≤ 65 := by linarith only [hpow]
    have hcrit := input q hqQ
    have hcoarse (z w : ℂ) (hz : z.re = 1/2+η) (hw : w.re = 1/2+η)
        (hzi : |z.im| ≤ H q) (hwi : |w.im| ≤ H q) (a b : ℂ)
        (ha : |a.re-1/2| ≤ 1/8) (hb : |b.re-1/2| ≤ 1/8)
        (hai : |a.im| ≤ 100*L) (hbi : |b.im| ≤ 100*L) (hab : a+b ≠ 1) :
        ‖E q a b z w‖ ≤ U q L := by
      have ha' := abs_le.mp ha
      have hb' := abs_le.mp hb
      have hbound := coarse rh η r (100*L) hη hη1 hr hr1 (by positivity) q hq a b z w
        (by linarith) (by linarith) (by linarith) (by linarith) hz hw hai hbi
        (hzi.trans (by linarith only [hHcap,hL])) (hwi.trans (by linarith only [hHcap,hL]))
      have hne : a+b-1 ≠ 0 := sub_ne_zero.mpr hab
      have hne' : 2-a-b ≠ 1 := by intro eq; apply hab; linear_combination -eq
      have hmodel : ((prim q).card : ℂ) * (((a+b-1)*riemannZeta (a+b)) *
          ∏ p ∈ q.primeFactors, (1-(p:ℂ)^(-(a+b)))) * Bq q a b z w -
          Hq q a b * (((2-a-b-1)*riemannZeta (2-a-b)) *
          ∏ p ∈ q.primeFactors, (1-(p:ℂ)^(-(2-a-b)))) * Bq q (1-b) (1-a) z w =
          regularMain q a b z w * (a+b-1) := by dsimp only [regularMain,ζq]; ring
      change ‖R q a b z w - (if a+b-1=0 then _ else _ / (a+b-1))‖ ≤ _ at hbound
      simp only [if_neg hne,if_neg hab,if_neg hne'] at hbound
      rw [hmodel, mul_div_cancel_right₀ _ hne] at hbound
      convert hbound using 1 <;> first | rfl | dsimp only [U]; congr 2 <;> ring
    let V₀ := A q L/(q:ℝ)
    let V₁ := U q L/((q:ℝ)^11*(4+400*L)^10)
    have hbaseA : V₀ * (q:ℝ)^(1-(1/2:ℝ)+1/2) * (1+100*L)^(0:ℝ) = A q L := by
      norm_num [V₀,div_mul_cancel₀ _ (show (q:ℝ) ≠ 0 by positivity)]
    have hbaseU : V₁ * (q:ℝ)^11 * (4+400*L)^10 = U q L := by
      dsimp only [V₁]; field_simp
    have hi := boxes grh η V₀ V₁ 0 (1/2) (1/2) hη hη1 (by dsimp [V₀]; positivity)
      (by dsimp [V₁]; positivity) le_rfl (by norm_num) le_rfl (by norm_num)
      q hq (H q) (hpH q hq) hHcap
    dsimp only at hi
    rw [hbaseA, hbaseU] at hi
    have hpre := (hi hcrit hcoarse ρ hρ hρη).2
    change term q ≤ Real.exp 21/η*(64*(q:ℝ)^(-(3/2:ℝ)*η)+1/8)*V/ρ^2*(16/25)*Y q at hpre
    simp only [f,dite_eq_right hq0]
    calc
      _ ≤ _ := hpre
      _ ≤ Real.exp 21/η*65*(D*(q:ℝ)^s*Z N)/ρ^2*(16/25)*Y N := by
        have hy := hpY q hq
        have hz := hpZ N hN3
        gcongr
      _ = c*(q:ℝ)^s := by dsimp only [c];ring
  have hcnd := Conjectures.Goldbach.AlpogeRouteWeightedConductorAdjustableLoss τ hτ P hP hPτ N (by omega) s hs
  have hresult := LargeConductorBudget.normalize (N:=N) (by omega) (2*η) s τ c (K P) hc0 f Q hQ hf hcnd
  exact hresult.trans_eq (by dsimp only [c,Z,Y]; ring)



end LargeConductorBudget
