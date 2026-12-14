import Mathlib
import Conjectures.Erdos.Ms19VojtaProductCount
import Conjectures.Erdos.Ms19SmallPoints.Assemble

theorem Conjectures.Erdos.Ms19SmallPoints : (by
  classical
  exact
  ∃ c B : ℕ × ℕ → ℕ, Computable c ∧ Computable B ∧
  ∀ d D : ℕ, 2 ≤ d → 1 ≤ D → 1 ≤ c (d,D) ∧ 1 ≤ B (d,D) ∧
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
  let C := Fin 2 × Fin (d+1) → K
  let lift : Option K → Fin 2 → K := fun x => Option.elim x ![1,0] (fun z => ![z,1])
  let proj := fun v : Fin 2 → K => if v 1 = 0 then (none : Option K) else some (v 0 / v 1)
  let eval := fun (A : C) (v : Fin 2 → K) (i : Fin 2) =>
    ∑ j : Fin (d+1), A (i,j) * v 0 ^ j.val * v 1 ^ (d-j.val)
  let good := fun A : C => ∀ x y : AlgebraicClosure K, x ≠ 0 ∨ y ≠ 0 →
    ∃ i : Fin 2, (∑ j : Fin (d+1), algebraMap K (AlgebraicClosure K) (A (i,j)) *
      x ^ j.val * y ^ (d-j.val)) ≠ 0
  let act := fun (A : C) (x : Option K) => proj (eval A (lift x))
  let h := fun x : Option K => Height.logHeight (lift x) / (Module.finrank ℚ K : ℝ)
  let ht := fun A : C => Height.logHeight A / (Module.finrank ℚ K : ℝ)
  ∀ F : C, good F →
  let f := act F
  let H := 1 + sInf {r : ℝ | ∃ G : C, good G ∧ ht G = r ∧
    ∃ M : Matrix (Fin 2) (Fin 2) K, M.det ≠ 0 ∧
    ∀ x : Option K, act G (proj (M.mulVec (lift x))) = proj (M.mulVec (lift (f x)))}
  let a := H / (c (d,D) : ℝ)
  ∃ u : Option K → ℝ, (∀ x, Filter.Tendsto
    (fun n : ℕ => h (f^[n] x) / (d : ℝ)^n) Filter.atTop (nhds (u x))) ∧
  {x : Option K | u x ≤ a}.encard ≤ (B (d,D) : ENat)) :=
  Ms19SmallPointsProof.small_points_of_vojta Conjectures.Erdos.Ms19VojtaProductCount
    (fun E K _ _ _ _ _ ι _ v => by
      rw [← OAI.NumberTheory.Transcendence.Arith.projectiveHeight_eq (Set.finite_range _),
        ← OAI.NumberTheory.Transcendence.Arith.projectiveHeight_eq (Set.finite_range _)]
      exact OAI.NumberTheory.Transcendence.Arith.projectiveHeight_map (algebraMap E K) v)
