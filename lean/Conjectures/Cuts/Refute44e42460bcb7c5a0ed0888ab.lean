import Mathlib
import Conjectures.Cuts.Refute44e42460bcb7c5a0ed0888ab.Part009

/- Refutation of the platform statement for Erdos problem 713 (part i). The helper parts vendor the merged
   disproof proofs/Erdos713.erdos_713.parts.i.lean of the open-math-agents registry (Apache-2.0,
   github.com/lefttosolve2/open-math-agents, PR 266490 by jsk1004ha, head 894b82023a149da3f5fe50ded2ecc17828eb83ea,
   merge 349cb6593b810f34beb1ed69f1a1ff8c1073db11), which formalizes Wang and Zhao, A Turan number with no
   asymptotic leading coefficient (hexagonmath 2612.00389). Changes for this bundle: comments removed, the final
   wrapper over the formal-conjectures statement removed, identifiers renamed for the static guard, limit options
   added, the proof of walk_clean_word split into three lemmas with the same statement, split into parts.
   The bridge below: a Colorable-2 counterexample graph with at least two edges violates the second conjunct. -/

theorem Conjectures.Cuts.Refute44e42460bcb7c5a0ed0888ab : ¬ ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.Colorable 2 →
  let edges := G.edgeFinset.card;
  let growth (α c : ℝ) := Asymptotics.IsEquivalent atTop
    (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ)) (fun n : ℕ => c * (n : ℝ) ^ α);
  (edges ≤ 1 → ∀ᶠ n : ℕ in atTop, SimpleGraph.extremalNumber n G = 0) ∧
  (2 ≤ edges → (∃ α ∈ Set.Ico (1 : ℝ) 2, ∃ c > (0 : ℝ), growth α c) ∧
    ∀ α ∈ Set.Ico (1 : ℝ) 2, ∀ c > (0 : ℝ), growth α c → ∃ r : ℚ, (r : ℝ) = α)
)) := by
  intro h
  apply Long713.disproof
  unfold Long713.Statement
  intro q G hbip hedge
  obtain ⟨-, h2⟩ := h q G hbip
  obtain ⟨⟨α, hα, c, hc, hg⟩, -⟩ := h2 (by convert hedge using 2)
  exact ⟨α, c, hα, hc, hg⟩
