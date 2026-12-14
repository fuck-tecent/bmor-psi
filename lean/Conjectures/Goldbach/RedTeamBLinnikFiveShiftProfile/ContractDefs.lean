import Mathlib

noncomputable section
open Classical Finset
open scoped BigOperators
namespace Five.Contract
variable {X ι A B J : Type} [AddCommGroup X] [Fintype ι]
  [Fintype A] [Fintype B]
abbrev Tri (A : Type) := A × A × A
def d2 (Z : X → ℝ) (v : ι → X) (t : X) := 𝔼 a, Z (t - v a)
def d3 (Z : X → ℝ) (v : ι → X) (t : X) := 𝔼 b, 𝔼 c, Z (t - v b - v c)
def ok (Z : X → ℝ) (G : Tri A → Prop) (x : X) (r : Tri A) : Prop := 0.00000001 ≤ Z x ∧ G r
-- use classical decidability internally
def weight (Z : X → ℝ) (v : ι → X) (n : X) (GA : Tri A → Prop) (GB : Tri B → Prop)
    (t : X) (a b c : ι) (s : Tri A) (r : Tri B) : ℝ :=
  let x := t - v a
  let y := n - t - v b - v c
  if ok Z GB x r ∧ ok Z GA y s then
    Z x * Z y / Real.sqrt (d2 Z v t * d3 Z v (n-t))
  else 0
def level (z : ι → A → B → J → ℝ) (j : J) := 𝔼 a, 𝔼 s, 𝔼 r, z a s r j ^ 2
def piece (z : ι → A → B → J → ℝ) (a b c : ι) (s : Tri A) (r : Tri B) (j : J) :=
  z a s.1 r.1 j * z b s.2.1 r.2.1 j * z c s.2.2 r.2.2 j
def Energy (Z : X → ℝ) (G : Tri B → Prop) (S : Finset J) (l : J → ℝ)
    (g : X → Tri B → J → ℝ) : Prop :=
  ∀ x r, ok Z G x r →
    (∑ j ∈ S, g x r j ^ 2) ≤ 2.502 ∧
    (∑ j ∈ S.filter (fun j => 0.5221 < l j), g x r j ^ 2) ≤ 0.00001

variable {Z : X → ℝ} {v : ι → X} {n : X} {GA : Tri A → Prop} {GB : Tri B → Prop}
omit [Fintype A] [Fintype B] in
theorem weight_nonneg (hZ : ∀ x, 0 ≤ Z x) (t : X) (a b c : ι) (s : Tri A) (r : Tri B) :
    0 ≤ weight Z v n GA GB t a b c s r
  := by
  unfold weight
  dsimp only
  split
  · exact div_nonneg (mul_nonneg (hZ _) (hZ _)) (Real.sqrt_nonneg _)
  · exact le_rfl

omit [Fintype A] [Fintype B] in
theorem weight_ok {t : X} {a b c : ι} {s : Tri A} {r : Tri B}
    (hw : weight Z v n GA GB t a b c s r ≠ 0) :
    ok Z GB (t - v a) r ∧ ok Z GA (n - t - v b - v c) s
  := by
  by_contra h
  exact hw (ite_eq_right h)

def prob (G : Tri A → Prop) : ℝ := 𝔼 s, if G s then (1:ℝ) else 0

end Five.Contract
