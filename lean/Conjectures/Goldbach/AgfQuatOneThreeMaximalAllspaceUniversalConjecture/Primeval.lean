import Conjectures.Goldbach.AgfQuatOneThreeMaximalAllspaceUniversalConjecture.Track1
import Conjectures.Goldbach.AgfQuatOneThreeMaximalAllspaceUniversalConjecture.Track2
import Conjectures.Goldbach.AgfQuatOneThreeMaximalAllspaceUniversalConjecture.Track3
import Conjectures.Goldbach.AgfQuatOneThreeMaximalAllspaceUniversalConjecture.Track4

/-!
The analysis in Core and Track1 through Track4 adapts the public proof in
Conjectures.Goldbach.HurwitzGoldbach at 0f6bbfcfb. The last two quadratic
coefficients are tripled. At primes away from 6D the symmetric matrix with
rows (l,m) and (m,-l), for l² + m² = 3, reduces this pair of coefficients
to the ordinary sum of two squares. At primes dividing 6D all three
quadratic terms vanish together and the constant term is a unit.
-/

theorem MaxCore.primeval (P : MaxCore.QuadParams) :
    ∃ r s t : ℤ, (P.FInt r s t).natAbs.Prime := by
  obtain ⟨r, s, t, _, hp⟩ := MaxTrack4.assembly_from_tracks
    MaxTrack1.prime_value_of_rcount_pos MaxTrack1.archMain_real_and_lower
    MaxTrack2.minor_arc_integral_bound MaxTrack3.singular_series_trunc_real_and_lower P
  exact ⟨r, s, t, hp⟩
