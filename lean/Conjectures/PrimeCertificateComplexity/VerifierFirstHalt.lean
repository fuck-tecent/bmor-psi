import Mathlib

private theorem no_later_halt {α : Type} (f : α → Option α) (x y z : α)
    {i j : ℕ} (hi : (flip bind f)^[i] (some x) = some y)
    (hj : (flip bind f)^[j] (some x) = some z) (hy : f y = none) : j ≤ i := by
  by_contra! h
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j by omega)
  have he : j = k + 1 + i := by omega
  have hnone : ∀ m : ℕ, (flip bind f)^[m] (none : Option α) = none := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply']; exact congrArg (flip bind f) ih
  rw [he, Function.iterate_add_apply, hi, Function.iterate_succ_apply] at hj
  change (flip bind f)^[k] (f y) = some z at hj
  rw [hy, hnone] at hj
  contradiction

theorem Conjectures.PrimeCertificateComplexity.VerifierFirstHalt : (by
  classical
  exact
    ∀ (a f : Turing.TM2ComputableAux Bool Bool) (x y : List Bool) (v : Bool)
      (ta tf : ℕ)
      (ha : Turing.TM2OutputsInTime a.tm (x.map a.inputAlphabet.invFun)
        (some ([v].map a.outputAlphabet.invFun)) ta)
      (hf : Turing.TM2OutputsInTime f.tm (y.map f.inputAlphabet.invFun)
        (some ([v].map f.outputAlphabet.invFun)) tf),
     (ha.steps < hf.steps) ↔
       ∃ t < hf.steps, Nonempty (Turing.TM2OutputsInTime a.tm (x.map a.inputAlphabet.invFun)
         (some ([v].map a.outputAlphabet.invFun)) t)) := by
  intro a f x y v ta tf ha hf
  constructor
  · intro h
    exact ⟨ha.steps, h, ⟨⟨ha.toEvalsTo, le_rfl⟩⟩⟩
  · rintro ⟨t, h, ⟨earlier⟩⟩
    have bound := no_later_halt a.tm.step _ _ _ earlier.evals_in_steps ha.evals_in_steps rfl
    exact lt_of_le_of_lt (bound.trans earlier.steps_le_m) h
