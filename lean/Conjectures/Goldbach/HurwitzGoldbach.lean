import Conjectures.Goldbach.HurwitzGoldbach.Track1
import Conjectures.Goldbach.HurwitzGoldbach.Track2
import Conjectures.Goldbach.HurwitzGoldbach.Track3
import Conjectures.Goldbach.HurwitzGoldbach.Track4

theorem Conjectures.Goldbach.HurwitzGoldbach : (by
    classical
    exact ∀ w : Quaternion ℤ, 0 < w.re → 0 < w.imI → 0 < w.imJ → 0 < w.imK →
      ∃ (p q : Quaternion ℚ) (m n : ℕ),
        ((∃ a b c d : ℤ, p = ⟨a, b, c, d⟩) ∨
          (∃ a b c d : ℤ, p = ⟨(a : ℚ) + 1/2, (b : ℚ) + 1/2, (c : ℚ) + 1/2, (d : ℚ) + 1/2⟩)) ∧
        ((∃ a b c d : ℤ, q = ⟨a, b, c, d⟩) ∨
          (∃ a b c d : ℤ, q = ⟨(a : ℚ) + 1/2, (b : ℚ) + 1/2, (c : ℚ) + 1/2, (d : ℚ) + 1/2⟩)) ∧
        p.normSq = (m : ℚ) ∧ q.normSq = (n : ℚ) ∧ m.Prime ∧ n.Prime ∧
        ((w.re : ℚ) = p.re + q.re) ∧ ((w.imI : ℚ) = p.imI + q.imI) ∧
        ((w.imJ : ℚ) = p.imJ + q.imJ) ∧ ((w.imK : ℚ) = p.imK + q.imK)) :=
  HurwitzTrack4.assembly_from_tracks
    HurwitzTrack1.exists_quadParams_and_witness
    HurwitzTrack1.prime_value_of_rcount_pos
    HurwitzTrack1.archMain_real_and_lower
    HurwitzTrack2.minor_arc_integral_bound
    HurwitzTrack3.singular_series_trunc_real_and_lower
