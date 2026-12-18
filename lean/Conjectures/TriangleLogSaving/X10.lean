import Conjectures.TriangleLogSaving.X10.LowerX
import Conjectures.TriangleLogSaving.X10.X10Upper
import Conjectures.TriangleLogSaving.X10.X10Finish

theorem Conjectures.TriangleLogSaving.X10 :
open scoped Classical in
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
let d := 10*r
let val := fun x : Fin d → Bool => ∑ i : Fin d, if x i = true then (2:ℕ)^i.val else 0
let ok := fun P : (Fin d → Bool) → (Fin d → Bool) → ℝ =>
 (∀ x y, 0 ≤ P x y ∧ P x y ≤ 2/((2:ℝ)^d)^2) ∧
 (∀ x, (∑ y, P x y) = 1/(2:ℝ)^d ∧ (∑ y, P y x) = 1/(2:ℝ)^d) ∧
 ∀ A B : Finset (Fin d), A.card+B.card ≤ 2*r → ∀ u v : Fin d → Bool,
 (∑ x, ∑ y, if (∀ i ∈ A, x i = u i) ∧ (∀ j ∈ B, y j = v j) then P x y else 0) =
  1/(2:ℝ)^(A.card+B.card)
let F := fun P : (Fin d → Bool) → (Fin d → Bool) → ℝ =>
 ∑ x, ∑ y, if val x + val y < 2^d then P x y else 0
let moment := fun (P : (Fin d → Bool) → (Fin d → Bool) → ℝ) (k : ℤ) (j : ℕ) =>
 ∑ x, ∑ y, if (val x:ℤ)-val y=k then P x y * (((val x:ℝ)+val y)/(2*2^d))^j else 0
let good := fun s : ℕ => ∀ P Q, ok P → ok Q →
 (∀ k, ∀ j ≤ s, moment P k j = moment Q k j) → |F P-F Q| ≤ 1/(2:ℝ)^(2*r)
(∀ s, good s → c*2^(2*r) ≤ (s:ℝ)) ∧ ∃ s, good s ∧ (s:ℝ) ≤ C*2^(2*r) :=
  X10.exact_frozen X10.lower X10.upper
