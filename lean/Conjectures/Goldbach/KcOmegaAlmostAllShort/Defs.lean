import Mathlib
import Main
import Conjectures.Goldbach.KcOmegaSingularSeriesV2
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff
import Conjectures.Goldbach.KcOmegaEulerProductBounds
import Conjectures.Goldbach.KcOmegaEulerProductHolomorphic
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.MertensAbelBridge

namespace KcAAS

noncomputable section

open Finset Filter MeasureTheory
open scoped BigOperators Interval Classical

def C2 : ℝ :=
  ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

def Sstar (N : ℕ) : ℝ :=
  2 * C2 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

def sN (N : ℕ) : ℝ :=
  ∑ p ∈ N.primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)

def varpi (N : ℕ) : ℕ :=
  if Even N then 0 else 1

def piJ (j N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card

def piJb (j N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun p =>
    Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card

def Phib (N : ℕ) (ξ : ℝ) (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p ∧ ¬ (p ∣ N) then 1 + ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * (p : ℝ))
  else if p = 2 then (if Even N then 1 else 1 / 2) else 1

def Phi (N : ℕ) (ξ : ℝ) (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p ∧ ¬ (p ∣ N) then 1 + ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * ((p : ℝ) - ξ))
  else if p = 2 then (if Even N then 1 else 1 / (2 - ξ)) else 1

def Gb (N : ℕ) (ξ : ℝ) (y : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phib N ξ p

def G (N : ℕ) (ξ : ℝ) (y : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phi N ξ p

def rhoFn (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

def rN (N n : ℕ) : ℝ :=
  if Nat.Coprime n N ∧ Even (N * n) then rhoFn n else 0

def maxPrimeFac (n : ℕ) : ℕ :=
  if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 1

def ePart (n : ℕ) : ℕ :=
  n / maxPrimeFac n

structure Statistic where
  cstar : ℕ → ℝ
  hc_bound : ∀ e : ℕ, |cstar e| ≤ 1
  qLo : ℕ → ℝ
  qHi : ℕ → ℝ
  qUpperUnbdd : ℕ → Prop

def inQ (w : Statistic) (e : ℕ) (t : ℝ) : Prop :=
  w.qLo e < t ∧ (w.qUpperUnbdd e ∨ t ≤ w.qHi e)

def evalStat (w : Statistic) (n : ℕ) : ℝ :=
  if 2 ≤ n then
    if inQ w (ePart n) (maxPrimeFac n : ℝ) then w.cstar (ePart n) else 0
  else 0

def Mset (X' U V : ℝ) : Set ℝ :=
  {ϑ : ℝ | ∃ (a : ℤ) (d : ℕ), 1 ≤ d ∧ (d : ℝ) ≤ (Real.log X') ^ U ∧
    Nat.Coprime (Int.natAbs a) d ∧ |ϑ - (a : ℝ) / (d : ℝ)| ≤ (Real.log X') ^ V / X'}

def fBlock (X' : ℝ) (n : ℤ) : ℂ :=
  if X' < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X' then (ArithmeticFunction.vonMangoldt (Int.toNat n) : ℂ) else 0

def expSum (c : ℤ → ℂ) (ϑ : ℝ) : ℂ :=
  ∑' n : ℤ, c n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (ϑ : ℂ))

lemma grh_all :
    ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 :=
  LFunction_eq_zero_re

lemma grh_ap_error :
    ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
          (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 :=
  Conjectures.Goldbach.GrhProgressionError grh_all

lemma rh_psi_error :
    ∀ x : ℝ, (73.2 : ℝ) ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - x| ≤
        Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) := by
  apply Conjectures.Goldbach.RhSchoenfeldPsi
  intro s hs hne1 hzero
  have hnot_triv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    linarith
  have hre := riemannZeta_eq_zero_re s hzero hnot_triv hne1
  linarith

end
end KcAAS
