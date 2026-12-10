import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Order.LiminfLimsup
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.LargeSieve
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.SelbergProgressionTranslations

/- Adapted from the analytic number theory library of lixiang90 at project revision 0851ae8f, AnalyticNumberTheory.SieveMethods.SelbergMonotonicity, Apache License 2.0. -/
open Finset

open AnalyticNumberTheory.PrimeDistribution

namespace AnalyticNumberTheory.SieveMethods

 

theorem selberg_progression_to_rough {q a : ℕ} [NeZero q] (A : Finset ℕ) (z : ℝ)
    (hprime : ∀k∈A, (q*k+a).Prime ∧ z<(q*k+a:ℕ)) :
    ∃ r : ℕ, ∃ T : Finset ℕ, 1≤ r ∧ T⊆A.image (·+r) ∧
      A.card*q.totient≤ q*T.card ∧ ∀ n∈T, ∀ d : ℕ, 1<d → (d:ℝ)≤ z → ¬d∣n := by
  classical
  let P := ((⌊z⌋₊+1).primesBelow).filter (fun p => p.Coprime q)
  let M := ∏p∈P,p
  have hM : 0<M := Finset.prod_pos fun p hp => (Nat.mem_primesBelow.mp (mem_filter.mp hp).1).2.pos
  have hcop : M.Coprime q := Nat.coprime_prod_left_iff.mpr (fun _ hp => (mem_filter.mp hp).2)
  obtain ⟨j,hj⟩ := exists_selberg_unit_translate A (q:=q)
  obtain ⟨r,hr,hMr,hqr⟩ := exists_selberg_crt_translate (NeZero.pos q) hM hcop a j
  let S := A.filter (fun k : ℕ => IsUnit ((k:ZMod q)+j))
  let T := S.image (·+r)
  have hc : T.card=S.card := card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)
  refine ⟨r,T,hr,image_subset_image (filter_subset _ _),by simpa only [hc] using hj,?_⟩
  intro n hn d hd hz hdn
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
  have hk' := mem_filter.mp hk
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  have hpk := hpd.trans hdn
  have hpz : (p:ℝ)≤ z := (show (p:ℝ)≤ d by exact_mod_cast Nat.le_of_dvd (by omega : 0<d) hpd).trans hz
  by_cases hpq : p∣q
  · have hu : IsUnit ((k+r:ℕ):ZMod q) := by push_cast; rw [hqr]; exact hk'.2
    exact (Nat.not_coprime_of_dvd_of_dvd (by exact hp.one_lt) hpk hpq) ((ZMod.isUnit_iff_coprime ..).mp hu)
  · have hpP : p∈P := mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨by have := Nat.le_floor hpz; omega,hp⟩,
      hp.coprime_iff_not_dvd.mpr hpq⟩
    have hpm : p∣M := Finset.dvd_prod_of_mem _ hpP
    have hh : q*(k+r) ≡ q*k+a [MOD p] := by
      rw [Nat.mul_add]; exact (hMr.of_dvd hpm).add_left _
    have hpd' : p∣q*k+a := Nat.modEq_zero_iff_dvd.mp
      (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hpk q)))
    have hp' := hprime k hk'.1
    rcases (Nat.dvd_prime hp'.1).mp hpd' with h|h
    · exact hp.ne_one h
    · rw [h] at hpz; linarith [hp'.2]

 

end AnalyticNumberTheory.SieveMethods
