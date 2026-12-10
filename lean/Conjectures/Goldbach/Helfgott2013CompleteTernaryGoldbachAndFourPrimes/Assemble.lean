import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Upper10
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Rows02
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Close
import Statements

/- Analytic estimates and the four finite profiles below are adaptations of
   Elliot Glazer and contributors' ternary Goldbach research archive
   https://github.com/elliotglazer/ternary-goldbach
   revision 3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b, Apache License 2.0.
   The archive builds on the formalization of Harald Andrés Helfgott's
   The ternary Goldbach problem (arXiv:1501.05438) by Charlie Reams,
   Copyright 2026 Charlie Reams, https://github.com/calr3/ternary-goldbach.
   See the repository LICENSE for the Apache 2.0 terms.

   This version uses only the analytic argument for odd inputs from 2·10^19.
   It regroups the modules, adapts the analysis to version 4.36, verifies
   new compact totient tables and decodes the profile data arithmetically.
   The argument for smaller inputs uses a different adjacent-even certificate
   and a prime window from the verified Schoenfeld estimate. The two
   hypotheses below are discharged by the pinned results of Levent Alpöge
   with Claude in the entry module. -/

namespace FourPrime

theorem upper_triples (rh : RiemannHypothesis) (grh : PrimitiveDirichletLZerosOnLine)
    (n : ℕ) (hn : 20000000000000000000 ≤ n) (ho : Odd n) : Triple n := by
  have large : 2 * 10^19 ≤ n := hn
  by_cases h : Real.log n < 56
  · have hreal : (2 : ℝ) * 10^19 ≤ n := by exact_mod_cast large
    exact GoldbachFinite.large_from_numeric rh grh ho large
      (GoldbachEnergy.Profile.bounded_minor ProfileGroup0.rows ProfileGroup1.rows
        ProfileGroup2.rows ProfileGroup3.rows hreal h.le)
      (GoldbachEnergy.major_budget_bounded hreal h.le)
  · exact GoldbachFinite.large_from_log56 rh grh ho large (le_of_not_gt h)

end FourPrime
