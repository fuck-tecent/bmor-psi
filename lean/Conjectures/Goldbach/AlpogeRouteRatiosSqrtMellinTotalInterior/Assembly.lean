import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinTotalInterior.Normalize

open MeasureTheory Set Finset
namespace TotalInterior
set_option maxHeartbeats 1500000 in
theorem assemble (boxes : by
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
        (∫ p in Box, G p) ≤ Real.exp 21/η * (64*(q : ℝ)^(-(3/2)*η)+1/8) *
            I/ρ^2 * (16/25) * ((1+Height)^5-1))
    (keep : by
  exact
    ∀ (θ C₀ C₁ B ω ε : ℝ), 0 ≤ θ → θ ≤ 1 → 0 < C₀ → 0 < C₁ →
    0 ≤ B → 0 < ω → ω ≤ 1/2 → 0 ≤ ε →
    let A := fun (q : ℕ) (L : ℝ) => C₀*(q : ℝ)^(1-ω+ε)*(1+100*L)^B
    let U := fun (q : ℕ) (L : ℝ) => C₁*(q : ℝ)^11*(4+400*L)^10
    let s := (1-θ)*(1-ω+ε)+11*θ
    let b := (1-θ)*B+10*θ
    let D := Real.exp 1 * (max 1 (4^10*C₁/C₀))^(Real.sqrt 2/Real.cosh (36*Real.pi*Real.log 6)) * C₀^(1-θ)*(4^10*C₁)^θ
    1/2 ≤ s ∧ 0 ≤ b ∧ ∀ q : ℕ, 3 ≤ q →
      let L := Real.log (2*(q : ℝ))
      (A q L)^(1-θ)*(U q L)^θ *
        (max 1 (U q L/A q L))^(Real.sqrt 2/Real.cosh (36*Real.pi*L)) ≤
          D*(q : ℝ)^s*(1+100*L)^b)
    (budget : (by
  classical
  exact
    let K := fun P : ℕ => ∏ p ∈ (Finset.range P).filter Nat.Prime,
      (((p : ℝ)/(p-1))/(1-1/Real.sqrt p))
    ∀ (τ : ℝ), 0 < τ → ∀ P : ℕ, 4 ≤ P → 4 ≤ τ*Real.sqrt P →
      ∀ N : ℕ, 2 ≤ N → ∀ s : ℝ, 1/2 ≤ s →
        (N : ℝ)/(N.totient : ℝ) * (∑ q ∈ N.divisors, ((q : ℝ)/N)^s) ≤ K P * (N : ℝ)^τ)) : (by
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
    GRH → ∀ (η ρ C₀ C₁ B ω ε τ : ℝ),
      0 < η → η ≤ 1/16 → 0 < ρ → ρ ≤ η/4 →
      0 < C₀ → 0 < C₁ → 0 ≤ B → 0 < ω → ω ≤ 1/2 → 0 < ε → 0 < τ →
      ∀ P : ℕ, 4 ≤ P → 4 ≤ τ*Real.sqrt P →
    let K := fun P : ℕ => ∏ p ∈ (Finset.range P).filter Nat.Prime,
      (((p : ℝ)/(p-1))/(1-1/Real.sqrt p))
    let θ := 8*(η+ρ)
    let A := fun (q : ℕ) (L : ℝ) => C₀*(q : ℝ)^(1-ω+ε)*(1+100*L)^B
    let U := fun (q : ℕ) (L : ℝ) => C₁*(q : ℝ)^11*(4+400*L)^10
    let s := (1-θ)*(1-ω+ε)+11*θ
    let b := (1-θ)*B+10*θ
    let D := Real.exp 1 * (max 1 (4^10*C₁/C₀))^(Real.sqrt 2/Real.cosh (36*Real.pi*Real.log 6)) * C₀^(1-θ)*(4^10*C₁)^θ
    let H := fun q : ℕ => 30*Real.log (2*(q : ℝ))+60
    let spectrum := fun y : ℝ => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let term := fun (q : ℕ) [NeZero q] =>
      ∫ p : ℝ × ℝ in {p | |p.1| ≤ H q ∧ |p.2| ≤ H q},
        ‖deriv (fun v : ℂ => deriv (fun u : ℂ => F q (spectrum p.1) (spectrum p.2) u v) 0) 0‖
    ∀ N : ℕ, 4000000000000000000 ≤ N →
      let Q := N.divisors.filter (fun q => 3 ≤ q)
      (∀ (q : ℕ) [NeZero q], q ∈ Q →
        let L := Real.log (2*(q : ℝ))
        ∀ z w : ℂ, z.re = 1/2+η → w.re = 1/2+η → |z.im| ≤ H q → |w.im| ≤ H q →
          (∀ a b : ℂ, a.re = 1/2 → b.re = 1/2 → |a.im| ≤ 100*L → |b.im| ≤ 100*L →
            a+b ≠ 1 → ‖E q a b z w‖ ≤ A q L) ∧
          (∀ a b : ℂ, |a.re-1/2| ≤ 1/8 → |b.re-1/2| ≤ 1/8 →
            |a.im| ≤ 100*L → |b.im| ≤ 100*L → a+b ≠ 1 → ‖E q a b z w‖ ≤ U q L)) →
      (N : ℝ)^(2*η)/(N.totient : ℝ) *
        (∑ q ∈ Q, if hq : q = 0 then 0 else @term q ⟨hq⟩) ≤
        (65*Real.exp 21)/(η*ρ^2) * D * K P *
          (N : ℝ)^(s+2*η+τ-1) * (1+100*Real.log (2*(N : ℝ)))^b *
          (16/25) * ((1+H N)^5-1)) := by
  classical
  intro ζq Aq Zq prim Me Xqe Hq raw box M RC invq Bq regularMain GRH R E sinc w W signedH signedR F
    grh η ρ C₀ C₁ B ω ε τ hη hη1 hρ hρη hC₀ hC₁ hB hω hω1 hε hτ P hP hPτ K θ A U s b D H spectrum term N hN Q input
  have hθ : 0 ≤ θ := by dsimp only [θ];positivity
  have hθ1 : θ ≤ 1 := by dsimp only [θ];linarith
  have hAff := keep θ C₀ C₁ B ω ε hθ hθ1 hC₀ hC₁ hB hω hω1 hε.le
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
  have hC : 0 ≤ c := by dsimp only [c]; have := hpZ N hN3; have := hpY N hN3; positivity
  let f := fun q : ℕ => if hq : q=0 then 0 else @term q ⟨hq⟩
  have hQ : Q ⊆ N.divisors := filter_subset _ _
  have hf (q : ℕ) (hqQ : q ∈ Q) : f q ≤ c*(q:ℝ)^s := by
    have hq : 3 ≤ q := (mem_filter.mp hqQ).2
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
    have hV : V ≤ D*(q:ℝ)^s*Z N := (hAff.2.2 q hq).trans (mul_le_mul_of_nonneg_left hZup (by positivity))
    have hpow := Real.rpow_le_one_of_one_le_of_nonpos (show (1:ℝ) ≤ q by linarith)
      (show -(3/2:ℝ)*η ≤ 0 by linarith)
    have h65 : 64*(q:ℝ)^(-(3/2:ℝ)*η)+1/8 ≤ 65 := by linarith only [hpow]
    have hpre := boxes grh η C₀ C₁ B ω ε hη hη1 hC₀ hC₁ hB hω hω1 hε q hq (H q) (hpH q hq) hHcap
      (fun z w hz hw zi wi => (input q hqQ z w hz hw zi wi).1)
      (fun z w hz hw zi wi => (input q hqQ z w hz hw zi wi).2) ρ hρ hρη
    change term q ≤ Real.exp 21/η*(64*(q:ℝ)^(-(3/2:ℝ)*η)+1/8)*V/ρ^2*(16/25)*Y q at hpre
    simp only [f,dite_eq_right hq0]
    calc
      _ ≤ _ := hpre
      _ ≤ Real.exp 21/η*65*(D*(q:ℝ)^s*Z N)/ρ^2*(16/25)*Y N := by
        have hy := hpY q hq
        have hz := hpZ N hN3
        gcongr
      _ = c*(q:ℝ)^s := by dsimp only [c];ring
  have hcnd := budget τ hτ P hP hPτ N (by omega) s hs
  have hresult := normalize (N:=N) (by omega) (2*η) s τ c (K P) hC f Q hQ hf hcnd
  exact hresult.trans_eq (by dsimp only [c,Z,Y]; ring)


end TotalInterior
