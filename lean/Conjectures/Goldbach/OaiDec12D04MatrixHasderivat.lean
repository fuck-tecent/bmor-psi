import Mathlib

/- Adapted for the frozen statement from OpenAI math, 0a7d702ba75db81ba09de7600adeefcd637588c1,
OAI/NumberTheory/Transcendence/MumfordTate/M/RHMatrix.lean (matrix_hasDerivAt).
Apache-2.0. -/

theorem Conjectures.Goldbach.OaiDec12D04MatrixHasderivat : (by
  classical
  exact
    ∀ {m n : Type}, ∀ [Fintype n] {f : ℂ → Matrix m n ℂ} {f' : Matrix m n ℂ} {a : ℂ}, (HasDerivAt f f' a ↔ ∀ i j, HasDerivAt (fun z => f z i j) (f' i j) a)) := by
  intro m n _ f f' a
  exact hasDerivAt_pi.trans (forall_congr' fun _ => hasDerivAt_pi)
