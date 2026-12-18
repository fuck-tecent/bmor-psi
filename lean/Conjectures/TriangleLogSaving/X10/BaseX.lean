import Mathlib

noncomputable section
namespace X10
open Finset Polynomial
open scoped Classical

def quad (n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ := ∑ x ∈ range n, ∑ y ∈ range n, f x y

def tr (n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  quad n fun x y => if x+y<n then f x y else 0

def cyl (A B : Finset ℕ) (u v : ℕ → Bool) (x y : ℕ) : ℝ :=
  if (∀ i ∈ A, x.testBit i = u i) ∧ (∀ j ∈ B, y.testBit j = v j) then 1 else 0

def W (d : ℕ) : Submodule ℝ (ℕ → ℕ → ℝ) :=
  Submodule.span ℝ {f | ∃ A B : Finset ℕ, A.card+B.card ≤ d ∧
    ∃ u v : ℕ → Bool, f = cyl A B u v}

def CoreWitness (m t h : ℕ) (E : ℕ → ℕ → ℝ) : Prop :=
  (∀ x < m, ∀ y < m, |E x y| ≤ 1) ∧ quad m E = 0 ∧
  (m:ℝ)*h/4 ≤ tr m E ∧
  ∀ F : ℕ → ℕ → ℝ, ∀ δ : ℝ, 0 ≤ δ →
    (∀ x < m, ∀ y < m, x+t*h < m → y+t*h < m →
      ∃ p : ℝ[X], p.natDegree < t ∧ ∀ i ≤ t, |F (x+i*h) (y+i*h) - p.eval (i:ℝ)| ≤ δ) →
    |quad m (fun x y => E x y * F x y)| ≤ (m:ℝ)^2*δ

def ArrayWitness (L d t h : ℕ) (E : ℕ → ℕ → ℝ) : Prop :=
  (∀ x < L, ∀ y < L, |E x y| ≤ 1) ∧
  (∀ f ∈ W d, quad L (fun x y => E x y * f x y) = 0) ∧
  (L:ℝ)*h/16 ≤ tr L E ∧
  ∀ F : ℕ → ℕ → ℝ, ∀ δ : ℝ, 0 ≤ δ →
    (∀ x y : ℕ, L/4 ≤ x → L/4 ≤ y → x+t*h < 3*L/4 → y+t*h < 3*L/4 →
      ∃ p : ℝ[X], p.natDegree < t ∧ ∀ i ≤ t, |F (x+i*h) (y+i*h) - p.eval (i:ℝ)| ≤ δ) →
    |quad L (fun x y => E x y * F x y)| ≤ (L:ℝ)^2*δ

def Bits (M d : ℕ) (E : ℕ → ℕ → ℝ) : Prop :=
  ∀ A B : Finset ℕ, A.card+B.card ≤ d → ∀ u v : ℕ → Bool,
    quad M (fun x y => if (∀ i ∈ A, x.testBit i = u i) ∧
      (∀ j ∈ B, y.testBit j = v j) then E x y else 0) = 0

def Moments (M q : ℕ) (E : ℕ → ℕ → ℝ) : Prop :=
  ∀ k : ℤ, ∀ p : ℝ[X], p.natDegree ≤ q →
    quad M (fun x y => if (x:ℤ)-y=k then E x y * p.eval ((x:ℝ)+y) else 0) = 0

def Inner (L d q : ℕ) (E : ℕ → ℕ → ℝ) : Prop :=
  (∀ x < L, ∀ y < L, |E x y| ≤ 1) ∧ Bits L d E ∧ Moments L q E ∧
  (L:ℝ)^2 / (2:ℝ)^d < tr L E

def Lifted (M d q : ℕ) (E : ℕ → ℕ → ℝ) : Prop :=
  (∀ x < M, ∀ y < M, |E x y| ≤ 1) ∧
  (∀ x < M, (∑ y ∈ range M, E x y) = 0 ∧ (∑ y ∈ range M, E y x) = 0) ∧
  Bits M d E ∧ Moments M q E ∧
  (M:ℝ)^2 / (2*(2:ℝ)^d) < tr M E

end X10
end
