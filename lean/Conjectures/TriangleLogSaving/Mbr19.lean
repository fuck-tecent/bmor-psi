import Conjectures.TriangleLogSaving.Mbr19.Weights

/- Mean-square Landau residual at the height scale, conditional on RH.
Modulation of our compact logarithmic cutoff evaluates the zero window
up to a uniform O(√X) error. In the remaining double shift expansion,
the AM112 sieve controls each fixed off-diagonal, the weak PNT gives
the diagonal law, and two integrations by parts supply domination. -/
theorem Conjectures.TriangleLogSaving.Mbr19 : (
open scoped Classical in
RiemannHypothesis →
let ρ := fun y : ℝ => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult := fun y : ℝ => analyticOrderNatAt riemannZeta (ρ y)
let full := fun (I : Set ℝ) (Z : Finset ℝ) => ∀ y, y ∈ Z ↔ y ∈ I ∧ 0 < mult y
let E := fun x : ℝ => Complex.exp (Complex.I * (x:ℂ))
let w := fun u : ℝ => 30*(u-1)^2*(2-u)^2
∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ t : ℕ, 2 ≤ t ∧ ∀ X : ℕ, t ≤ X →
∃ Z : Finset ℝ, full (Set.Icc (X:ℝ) (2*X)) Z ∧
let R := fun n : ℕ =>
 (∑ y ∈ Z, (mult y:ℂ)*Complex.ofReal (w (y/(X:ℝ)))*E (y*Real.log n)) +
 Complex.ofReal ((X:ℝ)*ArithmeticFunction.vonMangoldt n/(2*Real.pi*Real.sqrt n))
|(∑ n ∈ Finset.Ioc X (2*X), ‖R n‖^2)/((X:ℝ)^2*Real.log X)-c| < ε
) := by
  intro rh ρ mult full E w
  refine ⟨MBar.lim,MBar.lim_pos,?_⟩
  intro ε hε
  obtain ⟨t,ht⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop (2:ℕ)).and (Metric.tendsto_nhds.mp (MBar.score_limit rh) ε hε))
  refine ⟨t,(ht t le_rfl).1,?_⟩
  intro X hx
  have hX := (ht X hx).1
  refine ⟨MBar.table rh X,MBar.table_iff rh (by positivity),?_⟩
  have hm := (ht X hx).2
  rw [Real.dist_eq] at hm
  have hphase (y : ℝ) (n : ℕ) : E (y*Real.log n) = MBarLog.wave (Real.log n) y := by
    dsimp only [E,MBarLog.wave]
    rw [mul_comm Complex.I,mul_comm y]
  dsimp only
  simp_rw [hphase]
  exact hm

