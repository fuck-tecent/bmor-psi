import Conjectures.Goldbach.Ogp12ErdosDistinct.HalfWeighted
import Conjectures.Goldbach.Ogp12ErdosDistinct.PrimesFromHalf
import Conjectures.Goldbach.Ogp12ErdosDistinct.EkInterface

/- Based on Theorem A of OurGoldbachProofs/fouvry-iwaniec-bv-and-artin,
   commit c2efbcab55bc9a58e7d257318d7dfa0e8a12113e, licensed under Apache-2.0. -/

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_aux

theorem fi_primes_bound : FiPrimesBound :=
  Conjectures.Goldbach.Ogp12ErdosDistinct_fi.primes_of_half Conjectures.Goldbach.Ogp12ErdosDistinct_fi.half_weighted

end Conjectures.Goldbach.Ogp12ErdosDistinct_aux
