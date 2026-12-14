import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Defs

noncomputable section
namespace ProbeSieve
open Finset Filter

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)
def U (N x : ℕ) := x * (N - x)
def quad (N : ℕ) : Finset Quad :=
  ((pairs N ×ˢ pairs N) ×ˢ (pairs N ×ˢ pairs N)).filter
    fun t => U N t.1.1 + U N t.1.2 = U N t.2.1 + U N t.2.2
def edges (N x y : ℕ) : ℕ × ℕ :=
  (((x:ℤ) - y).natAbs, ((N:ℤ) - x - y).natAbs)
def frame (N : ℕ) (t : Quad) : Quad :=
  (edges N t.1.1 t.2.1, edges N t.1.2 t.2.2)
def Regular (q : Quad) : Prop :=
  0 < q.1.1 ∧ 0 < q.1.2 ∧ q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2
def off (N : ℕ) : Finset Quad := by
  classical
  exact (quad N).filter fun t => Regular (frame N t)

def TwicePrime (x : ℤ) : Prop := ∃ p : ℕ, Nat.Prime p ∧ x = 2 * p
def Gate (N A B : ℕ) : Prop :=
  ∀ s t : ℤ, |s| = 1 → |t| = 1 → TwicePrime ((N:ℤ) + s*A + t*B)
def Width (N u : ℕ) := N / u + 1
def ValidBase (N u v h : ℕ) : Prop :=
  0 < v ∧ v < u ∧ u^2 ≤ N ∧ 0 < h ∧ h*u < N
def rays (N u v h : ℕ) : Finset ℕ := by
  classical
  exact (range (Width N u)).filter fun g =>
    Gate N (g*u) (h*v) ∧ Gate N (g*v) (h*u)
def params (N : ℕ) : Finset Quad := by
  classical
  exact ((Icc 2 (Nat.sqrt N)).biUnion fun u =>
    (Icc 1 (u-1)).biUnion fun v =>
    ((range (Width N u)).filter (ValidBase N u v)).biUnion fun h =>
    (rays N u v h).image fun g => ((u,v),(h,g)))
def forms (u v h g : ℕ) : Finset Quad :=
  {((g*u,h*v),(g*v,h*u)), ((g*v,h*u),(g*u,h*v)),
   ((g*u,h*v),(h*u,g*v)), ((h*u,g*v),(g*u,h*v)),
   ((h*v,g*u),(g*v,h*u)), ((g*v,h*u),(h*v,g*u)),
   ((h*v,g*u),(h*u,g*v)), ((h*u,g*v),(h*v,g*u))}

def RayBound : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop, ∀ u v h, ValidBase N u v h →
    ((rays N u v h).card:ℝ) * Real.log (N:ℝ)^6 ≤
      (Width N u:ℝ) * Real.log (N:ℝ) ^ (1/4:ℝ)

end ProbeSieve
