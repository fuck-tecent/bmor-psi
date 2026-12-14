import Conjectures.Goldbach.Anon13Eventual.ApModel

noncomputable section
namespace OG
open Polynomial Finset

abbrev Data := List (List ℤ)
abbrev Input := List ℤ × ℤ × ℤ × ℕ × Data × Data

def val (α : ℂ) (u : List ℤ) : ℂ :=
  ∑ i ∈ range u.length, ((u.getD i 0 : ℤ) : ℂ) * α^i
def poly (u : List ℤ) : Polynomial ℚ :=
  ∑ i ∈ range u.length, C ((u.getD i 0 : ℤ) : ℚ) * X^i
def Root (P : List ℤ) (l r : ℤ) (d : ℕ) (x : ℝ) : Prop :=
  val x P = 0 ∧ l < x*d ∧ x*d < r
def Rec (α : ℝ) (d : ℕ) (c v : Data) (u : ℕ → ℝ) : Prop :=
  (∀ i < c.length, (d : ℂ)*u i = val α (v.getD i [])) ∧
  (∀ n, (d : ℂ)*u (n+c.length) = ∑ i ∈ range c.length, val α (c.getD i []) * u (n+i))

def width (P : List ℤ) (c : Data) : ℕ := (P.length+1) * c.length
def seq (u : ℕ → ℝ) (K r n : ℕ) : ℂ := u (K+r+AP.period K*n)
def expSum {ι : Type} [Fintype ι] (z : ι → ℂ) (Q : ι → Polynomial ℂ) (n : ℕ) : ℂ :=
  ∑ i, (Q i).eval (n : ℂ) * z i ^ n

def SimpleTop {ι : Type} (z : ι → ℂ) (Q : ι → Polynomial ℂ) : Prop :=
  ∀ i, (∀ j, ‖z j‖ ≤ ‖z i‖) → (Q i).natDegree = 0

def Promise (u : ℕ → ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ b < m, ∃ (S : Finset ℂ) (Q : ℂ → Polynomial ℂ),
    (∀ x ∈ S, x ≠ 0 ∧ Q x ≠ 0) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ j : ℕ, 0 < j → x^j ≠ y^j) ∧
    (∀ x ∈ S, (∀ y ∈ S, ‖y‖ ≤ ‖x‖) → (Q x).natDegree = 0) ∧
    ∃ N : ℕ, ∀ n ≥ N, (u (m*n+b) : ℂ) = ∑ x ∈ S, (Q x).eval (n : ℂ)*x^n

def Canon {s : ℕ} (u : ℕ → ℝ) (K r : ℕ) (z : Fin s → ℂ)
    (Q : Fin s → Polynomial ℂ) : Prop :=
  s ≤ K ∧ AP.Sep z ∧ (∀ i, IsAlgebraic ℚ (z i)) ∧
    (∀ i, Q i ≠ 0 ∧ (Q i).natDegree < K) ∧ ∀ n, seq u K r n = expSum z Q n

end OG
