import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P005

/- Original component Conjectures.Goldbach.KcOmegaSatheTarget.Prop118.
Source SHA256 087c6d50c6eab7f7818c28cbe8010332439cf466e61da2af329edd99384f2214; Git blob 557e9470c217b90210103f780147439b5204d7a2.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Proposition 11.8 at a target (KOM, statement layer)

Setting of Section 2 with `b = N`, `x = N`, `σ = -1`, `I = [ηN, (1-η)N]`, `w = N - v`.
`Aset` is the set `A_J` of a chain (squarefree products of marks); only the properties used in
the proof are assumed. The bilinear hypothesis is `HypHT` (the form (2.8) without the factor
`ς(c) + 1/L`, which the proof of Prop 11.8 bounds by `2`; the KOC block `BlkHypH` gives it with
`N L^(-A-1)`).

Proof plan (paper, proof of Prop 11.8 / Prop 3.1):
* `Vaughan` : the identity with cuts `U0 = V0 = N^(λ/10)`, multiplied by `R_z(v) F(v)`
               (from the generic `Conjectures.Goldbach.VaughanCutoffIdentity`), plus the
               `O(N^(2/3))` change from `Λ R_z` on `I` to `log p` on primes of `I`.
* `TypeII`  : `T3(F) ≪ N L^(1 - AH) + N^(1 - λ/2)` from `HypHT` on `O_η(L)` dyadic pairs.
* `TypeI`   : `T1(F) - T2(F) = Σ_a Σ_d c*(d) S(N;ad) π^λ_{ad}(I) + O_A(N L^(-A))`;
               steps 1--5 of Prop 3.3, with the pointwise GRH error of
               `Conjectures.Goldbach.GrhProgressionError` in place of Bombieri--Vinogradov and
               `Conjectures.Goldbach.KcOmegaFundamentalSieve` for Lemma 3.4.
-/

namespace KcSatheTarget

noncomputable section

open Finset Filter
open scoped BigOperators Classical

/-- largest prime factor (`1` for `n ≤ 1`) -/
def Pplus (n : ℕ) : ℕ := if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 1

/-- `z = exp(L^ζ)` and the rough Möbius function `ν = μ R_z` -/
def zcut (ζ : ℝ) (N : ℕ) : ℝ := Real.exp (Real.log (N:ℝ) ^ ζ)

def nuz (ζ : ℝ) (N : ℕ) (m : ℕ) : ℝ :=
  if m = 1 ∨ zcut ζ N < (m.minFac : ℝ) then (ArithmeticFunction.moebius m : ℝ) else 0

/-- `ρ(e)` and `S(N;e) = S*(N) ρ(e)` if `(e,N) = 1` and `2 ∣ N e`, else `0` -/
def rhoFn (e : ℕ) : ℝ := ∏ p ∈ e.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)

def SNe (N e : ℕ) : ℝ := if Nat.Coprime e N ∧ Even (N * e) then Sstar N * rhoFn e else 0

/-- `π^λ_e(I) = #{q prime : N - e q ∈ I, q > N^λ, q ≥ P⁺(e)}` -/
def piLam (lam η : ℝ) (N e : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun q => Nat.Prime q ∧ e * q < N ∧
    η * (N:ℝ) ≤ ((N - e * q : ℕ) : ℝ) ∧ ((N - e * q : ℕ) : ℝ) ≤ (1 - η) * (N:ℝ) ∧
    (N:ℝ) ^ lam < (q:ℝ) ∧ Pplus e ≤ q)).card

/-- the cofactor weight of Prop 11.8: `c(n) = c*(n / P⁺(n))` if `P⁺(n) > N^λ`, else `0` -/
def cLam (lam : ℝ) (N : ℕ) (cs : ℕ → ℝ) (n : ℕ) : ℝ :=
  if (N:ℝ) ^ lam < (Pplus n : ℝ) then cs (n / Pplus n) else 0

/-- the multiplier sets admitted: squarefree, prime to `N`, prime factors in `(L, z]`,
`Σ 1/a ≤ 1` (so that (11.10) holds). -/
def AdmA (ζ : ℝ) (N : ℕ) (Aset : Finset ℕ) : Prop :=
  (∀ a ∈ Aset, 1 ≤ a ∧ Squarefree a ∧ Nat.Coprime a N ∧
    ∀ p ∈ a.primeFactors, Real.log (N:ℝ) < (p:ℝ) ∧ (p:ℝ) ≤ zcut ζ N) ∧
  (∑ a ∈ Aset, (1:ℝ) / (a:ℝ)) ≤ 1

/-- Hypothesis H(δ, AH) at the target `N` for the multiplier set `Aset` ((2.8), weakened). -/
def HypHT (ζ δ AH η : ℝ) (N : ℕ) (Aset : Finset ℕ) : Prop :=
  ∀ M₁ M₂ : ℕ, (N:ℝ) ^ δ ≤ (M₁:ℝ) → (N:ℝ) ^ δ ≤ (M₂:ℝ) →
  ∀ u v : ℕ, η * (N:ℝ) ≤ (u:ℝ) → (v:ℝ) ≤ (1 - η) * (N:ℝ) →
  ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ 2 * Real.log (N:ℝ)) →
    (∀ n, β n ≠ 0 → M₂ < n ∧ n ≤ 2 * M₂ ∧ (n = 1 ∨ zcut ζ N < (n.minFac : ℝ)) ∧ Nat.Coprime n N) →
  ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) →
    ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), ((nuz ζ N m : ℝ) : ℂ) * (if Nat.Coprime m N then (1:ℂ) else 0) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => u ≤ m * n ∧ m * n ≤ v),
          β n * ∑ a ∈ Aset.filter (fun a => a ∣ N - m * n), c ((N - m * n) / a)‖
      ≤ (N:ℝ) * Real.log (N:ℝ) ^ (-AH)

/-- the primes of `I`, weighted by `log p`, against the multiplier sum (left side of (11.8)) -/
def lhs118 (lam η : ℝ) (N : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) : ℝ :=
  ∑ p ∈ primesI η N, Real.log (p:ℝ) *
    ∑ a ∈ Aset.filter (fun a => a ∣ N - p), cLam lam N cs ((N - p) / a)

/-- the main term of (11.8) (`d` ranges up to `N`; `π^λ_{ad}` vanishes beyond) -/
def rhs118 (lam η : ℝ) (N : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Aset, ∑ d ∈ Finset.Icc 1 N, cs d * SNe N (a * d) * (piLam lam η N (a * d) : ℝ)

/-- **Proposition 11.8** at the target. Constants depend only on `η, ζ, λ, AH, A`. -/
def Prop118Stmt : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1/2 → ∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ lam : ℝ, 0 < lam → lam ≤ 1/8 →
  ∀ AH : ℝ, 0 < AH → ∀ A : ℝ, 0 < A →
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  ∀ Aset : Finset ℕ, AdmA ζ N Aset → HypHT ζ (lam / 11) AH η N Aset →
  ∀ cs : ℕ → ℝ, (∀ d, |cs d| ≤ 1) → (∀ d, cs d ≠ 0 → Nat.Coprime d N) →
    |lhs118 lam η N Aset cs - rhs118 lam η N Aset cs|
      ≤ C * (N:ℝ) * Real.log (N:ℝ) ^ (1 - AH) + C * (N:ℝ) * Real.log (N:ℝ) ^ (-A)

/-! ## Sub-blocks of Proposition 11.8 -/

/-- the function `F(v) = 1_I(v) Σ_{a ∈ A, a ∣ N - v} c((N - v)/a)` of the proof -/
def Fv (lam η : ℝ) (N : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) (v : ℕ) : ℂ :=
  if η * (N:ℝ) ≤ (v:ℝ) ∧ (v:ℝ) ≤ (1 - η) * (N:ℝ) then
    ((∑ a ∈ Aset.filter (fun a => a ∣ N - v), cLam lam N cs ((N - v) / a) : ℝ) : ℂ)
  else 0

/-- `R_z` in the form used by `Vaughan.vaughan_core` -/
def Rzf (z : ℝ) (n : ℕ) : ℂ := if ∀ p ∈ n.primeFactors, z < (p:ℝ) then (1:ℂ) else 0

/-- the cut `U0 = V0 = ⌊N^(λ/10)⌋` -/
def Ucut (lam : ℝ) (N : ℕ) : ℕ := Nat.floor ((N:ℝ) ^ (lam / 10))

def T1 (ζ lam η : ℝ) (N : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) : ℂ :=
  ∑ d ∈ Icc 1 (Ucut lam N), ∑ g ∈ Icc 1 N,
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) * Rzf (zcut ζ N) d * Rzf (zcut ζ N) g *
      ((Real.log (g:ℝ)) : ℂ) * Fv lam η N Aset cs (d * g)

def T2 (ζ lam η : ℝ) (N : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) : ℂ :=
  ∑ d ∈ Icc 1 (Ucut lam N), ∑ l ∈ Icc 1 (Ucut lam N), ∑ g ∈ Icc 1 N,
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
      Rzf (zcut ζ N) (d * l) * Rzf (zcut ζ N) g * Fv lam η N Aset cs (d * l * g)

def T3 (ζ lam η : ℝ) (N : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) : ℂ :=
  ∑ d ∈ Icc (Ucut lam N + 1) N, ∑ r ∈ Icc (Ucut lam N + 1) N,
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) * Rzf (zcut ζ N) d *
      (∑ l ∈ r.divisors.filter (fun l : ℕ => (N:ℝ) ^ (lam / 10) < (l:ℝ)),
        ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ)) *
      Rzf (zcut ζ N) r * Fv lam η N Aset cs (d * r)

/-- (a) from `Σ Λ R_z F` to the left side of (11.8): prime powers and primes `≤ z` are negligible. -/
def Blk118Prime : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1/2 → ∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ lam : ℝ, 0 < lam → lam ≤ 1/8 →
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  ∀ Aset : Finset ℕ, AdmA ζ N Aset →
  ∀ cs : ℕ → ℝ, (∀ d, |cs d| ≤ 1) → (∀ d, cs d ≠ 0 → Nat.Coprime d N) →
    ‖(∑ v ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt v : ℝ) : ℂ) * Rzf (zcut ζ N) v *
        Fv lam η N Aset cs v) - ((lhs118 lam η N Aset cs : ℝ) : ℂ)‖ ≤ C * (N:ℝ) ^ ((3:ℝ)/4)

/-- (b) Type II: `T3(F) ≪ N L^(1-AH) + N^(1-λ/2)` (proof of Lemma 3.2 / Prop 11.8). -/
def Blk118TypeII : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1/2 → ∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ lam : ℝ, 0 < lam → lam ≤ 1/8 →
  ∀ AH : ℝ, 0 < AH →
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  ∀ Aset : Finset ℕ, AdmA ζ N Aset → HypHT ζ (lam / 11) AH η N Aset →
  ∀ cs : ℕ → ℝ, (∀ d, |cs d| ≤ 1) → (∀ d, cs d ≠ 0 → Nat.Coprime d N) →
    ‖T3 ζ lam η N Aset cs‖ ≤
      C * (N:ℝ) * Real.log (N:ℝ) ^ (1 - AH) + C * (N:ℝ) ^ (1 - lam / 2)

/-- (c) Type I: `T1(F) - T2(F) = Σ_a Σ_d c*(d) S(N;ad) π^λ_{ad}(I) + O_A(N L^(-A))`
(steps 1--5 of Prop 3.3; GRH pointwise in progressions, fundamental lemma for Lemma 3.4). -/
def Blk118TypeI : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1/2 → ∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ lam : ℝ, 0 < lam → lam ≤ 1/8 →
  ∀ A : ℝ, 0 < A →
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  ∀ Aset : Finset ℕ, AdmA ζ N Aset →
  ∀ cs : ℕ → ℝ, (∀ d, |cs d| ≤ 1) → (∀ d, cs d ≠ 0 → Nat.Coprime d N) →
    ‖T1 ζ lam η N Aset cs - T2 ζ lam η N Aset cs - ((rhs118 lam η N Aset cs : ℝ) : ℂ)‖ ≤
      C * (N:ℝ) * Real.log (N:ℝ) ^ (-A)

end

end KcSatheTarget

end SourcePart001

