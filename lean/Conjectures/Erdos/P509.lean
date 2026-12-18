import Mathlib
import Conjectures.Erdos.P509.Part5
/-
Erdős 509, ported to Goldbach (toolchain v4.36.0, Mathlib fc4f59e5).
Source: lefttosolve2/open-math-agents pull request 298833, author ksepehr,
file proofs/Erdos509.erdos_509.lean at commit 20df56514ddfece41847a827cc3bfc15aedffc86.
https://github.com/lefttosolve2/open-math-agents/pull/298833
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Changes: the statement of Erdos509.BoundedDiscCover is inlined as ECover.Goal,
the file is split into modules, and the final theorem is named for the task.
-/

theorem Conjectures.Erdos.P509 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
∀ f : Polynomial ℂ, f.Monic → f.natDegree ≠ 0 →
  ∃ (I : Type) (c : I → ℂ) (r : I → ℝ), (∀ i, 0 < r i) ∧ Summable r ∧
    (∑' i, r i) ≤ 2 ∧ {z : ℂ | ‖f.eval z‖ ≤ 1} ⊆ ⋃ i, Metric.closedBall (c i) (r i)
)) := by
  exact ECover.covering
