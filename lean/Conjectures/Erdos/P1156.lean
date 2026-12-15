import Mathlib
import Conjectures.Erdos.P1156.Encoding
import Conjectures.Erdos.P1156.Concentration

-- Adapted from lefttosolve2/open-math-agents PR #282481 (Apache-2.0),
-- commit 75e5643db769f895498610f91d154f9da51101fc.

theorem Conjectures.Erdos.P1156 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
open scoped Topology in
let prob (n : ℕ) (accept : ℕ → Prop) : ℝ :=
  let Ω := ((Finset.univ : Finset (Fin n)).powersetCard 2).powerset;
  let χ (E : Finset (Finset (Fin n))) := sInf {k : ℕ | ∃ c : Fin n → Fin k,
    ∀ x y : Fin n, ({x,y} : Finset (Fin n)) ∈ E → c x ≠ c y};
  ((Ω.filter (fun E => accept (χ E))).card : ℝ)/Ω.card;
(¬ ∃ (C : ℕ) (S : ℕ → Finset ℕ), (∀ n, (S n).card ≤ C) ∧
  Tendsto (fun n : ℕ => prob n (fun k => k ∈ S n)) atTop (𝓝 1)) ∧
  ∃ ω : ℕ → ℝ, Tendsto ω atTop atTop ∧ ∀ f : ℕ → ℝ, ∀ᶠ n : ℕ in atTop,
    prob n (fun k => |(k : ℝ) - f n| < ω n) < 1/2
)) := by
  intro prob
  have same : prob = OMA.S_erdos_1156.sampleProb1156 := by
    funext count accept
    dsimp only [prob, OMA.S_erdos_1156.sampleProb1156, OMA.S_erdos_1156.sampleSpace,
      OMA.S_erdos_1156.edgeChi]
    congr!
    have sameFilter {α : Type} {first second : α → Prop}
        {left : DecidablePred first} {right : DecidablePred second} (heq : first = second) :
        @Finset.filter α first left = @Finset.filter α second right := by
      subst second
      rw [Subsingleton.elim left right]
    refine sameFilter ?_
    funext edges
    apply congrArg accept
    apply congrArg sInf
    ext colors
    apply exists_congr
    intro coloring
    refine forall_congr' fun first => forall_congr' fun second => ?_
    apply imp_congr_left
    apply iff_of_eq
    apply congrArg (fun pair : Finset (Fin count) => pair ∈ edges)
    ext vertex
    simp <;> grind
  rw [same]
  exact OMA.S_erdos_1156.both
