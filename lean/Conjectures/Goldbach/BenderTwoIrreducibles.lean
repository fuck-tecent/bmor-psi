import Conjectures.Goldbach.BenderTwoIrreducibles.Track1
import Conjectures.Goldbach.BenderTwoIrreducibles.Track2B
import Conjectures.Goldbach.BenderTwoIrreducibles.Track3
import Conjectures.Goldbach.BenderTwoIrreducibles.Track4

theorem Conjectures.Goldbach.BenderTwoIrreducibles : (by
    classical
    exact ∀ n : ℕ, 2 ≤ n → ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q < q → q ≠ 2 →
      ∀ f : Polynomial (ZMod q), f.Monic → f.natDegree = n →
        ∃ g h : Polynomial (ZMod q), g.Monic ∧ h.Monic ∧ g.natDegree = n ∧
          h.natDegree = n - 1 ∧ Irreducible g ∧ Irreducible h ∧ f = g + h) :=
  BenderTrack4.assembly_from_tracks
    BenderTrack1.stepanov_upper_bound
    BenderTrack2.exists_good_pencil_with_full_galois
    BenderTrack3.exists_moore_twist_poly
