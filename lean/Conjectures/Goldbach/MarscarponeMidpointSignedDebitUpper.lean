import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Completion

theorem Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper : (∀ B : ℝ, 0 < B → MidpointRows.DebitUpper B) := by
  intro B hB
  exact SignedDebit.Sieve.complete hB
