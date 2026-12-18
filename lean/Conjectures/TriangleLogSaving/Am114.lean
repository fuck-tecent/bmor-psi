import Conjectures.TriangleLogSaving.Am114.Finish

/- Montgomery's form-factor argument, with a compact logarithmic cutoff.
We keep the pole as an O(x) energy error rather than assuming AM113.
The registered AM110a kernel, PC04 zero-block estimates and AM112
sieve bounds are used as libraries. The prime mean is sandwiched by
averages of shifted intervals; the positive diagonal uses the weak PNT. -/
theorem Conjectures.TriangleLogSaving.Am114 : (
open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y

let P : Finset ℝ → ℝ → ℝ := fun Γ x => ∑ y ∈ Γ, ∑ z ∈ Γ,
 (m y:ℝ)*m z * (4/(4+(y-z)^2))*Real.cos ((y-z)*Real.log x)

∀ δ ε : ℝ, 0 < δ → δ < 1 → 0 < ε →
 ∃ U : ℝ, 3 ≤ U ∧ ∀ T : ℝ, U ≤ T →
 ∃ Γ : Finset ℝ, full Γ (Set.Ioc 0 T) ∧
 ∀ x : ℝ, T ≤ x → x ≤ T*(Real.log T)^(1-δ) →
 |2*Real.pi*P Γ x/(T*Real.log T)-1| ≤ ε
) := by
  intro rh ρ m full P δ ε hδ _ hε
  have hm : m = AM110Seed.ord := by
    funext y
    dsimp only [m,ρ,AM110Seed.ord,AM110Seed.critPt]
    rw [mul_comm Complex.I]
  dsimp only [full,P]
  rw [hm]
  exact MEdge.uniform_limit rh δ ε hδ hε

