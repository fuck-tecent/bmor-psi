import Mathlib
import Conjectures.Erdos.Ms19PortraitGap.Table

/-!
The search depth plus one gives a positive denominator. Below this
height threshold the intercept D times the threshold suffices.
There is no exceptional parameter.
-/

open Portrait

theorem Conjectures.Erdos.Ms19PortraitGap : (by
  classical
  exact
    let P := fun l : List ℤ => l.foldr (fun a p => Polynomial.C (a : ℚ) + Polynomial.X * p) (0 : Polynomial ℚ)
    let long := fun D m n : ℕ =>
      1 ≤ n ∧ (2*D+2 ≤ n ∨ 2*D+3+(if n=2 then 1 else 0) ≤ m+n)
    ∃ U H : ℕ × ℕ × ℕ → ℕ, ∃ Q : ℕ × ℕ × ℕ → List ℤ,
    Computable U ∧ Computable H ∧ Computable Q ∧
    ∀ D m n : ℕ, 1 ≤ D → long D m n →
    let b := (D,m,n)
    0 < U b ∧ P (Q b) ≠ 0 ∧
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
    ∀ c z : K, IntermediateField.adjoin ℚ ({c,z} : Set K) = ⊤ →
    let a := fun i : ℕ => (fun w : K => w^2+c)^[i] z
    a (m+n) = a m → Set.InjOn a (Set.Iio (m+n)) →
    Polynomial.aeval c (P (Q b)) ≠ 0 →
    let e := (Module.finrank ℚ K : ℝ)
    ((D : ℝ)-1+1/(U b : ℝ)) * (Height.logHeight₁ c / e) ≤
      Real.log |(NumberField.discr K : ℝ)| / e + (H b : ℝ)) := by
  let U := fun b : ℕ × ℕ × ℕ => depth b + 1
  have hu : Computable U := Primrec.nat_add.to_comp.comp computable_depth (Computable.const 1)
  refine ⟨U,fun b => b.1 * U b,fun _ => [1],hu,
    Primrec.nat_mul.to_comp.comp Computable.fst hu,Computable.const _,?_⟩
  intro D m n hd hl
  have hp : 0 < U (D,m,n) := Nat.succ_pos _
  refine ⟨hp,by simp,?_⟩
  intro K _ _ hK c z _ _ hr hi _
  exact standard_gap hp hd hl (sufficient consistent D m n) K hK c z hr hi
