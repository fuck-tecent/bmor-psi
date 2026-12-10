import Conjectures.Goldbach.FqMonicThreeIrreducibles.ClosingGeometryPart2

theorem Conjectures.Goldbach.FqMonicThreeIrreducibles : (
by
    classical
    exact ∀ (q : ℕ) [Fact q.Prime] (f : Polynomial (ZMod q)), q ≠ 2 → f.Monic →
      2 ≤ f.natDegree →
      ∃ g h k : Polynomial (ZMod q), g.Monic ∧ h.Monic ∧ k.Monic ∧
        Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ f = g + h + k
) :=
  GoldbachDesk.Hayes.ternaryMonicOriginal
