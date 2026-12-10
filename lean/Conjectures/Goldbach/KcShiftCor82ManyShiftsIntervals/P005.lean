import Mathlib

/- Original component Conjectures.Goldbach.KcOmegaSatheTarget.Spec.
Source SHA256 85feb345446bfea7238a446d200c3391948e7cc511d29651dc8fff551e296636; Git blob d546244e0dead9016862d14025b94eeea05dda71.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Spec skeleton for L-goldbach-kc-omega-sathe-target (Karalis--Cleveland v4, Theorem 1.11)

Blocks are stated as `Prop`s; the assembly lemmas live in sibling files.
Paper route (Section 11.9, the target part):

* `BlkEuler`   : Lemma 11.1 at base point `b = N` (bounds and a Lipschitz bound for `A_N`).
                 Source on main: KcOmegaEulerProductBounds (+ Cauchy estimate).
* `BlkDecomp`  : the weight `W` of (11.12) for a dyadic system with `k` marks (k from Lemma 11.7),
                 with (11.20) (Proposition 11.10) and the case split (1)--(5) of Section 11.9.
                 Sources: KcTargetCor28Bilinear (Lemma 11.7(ii), GRH from the Main package),
                 KcOmegaChainPattern (Lemma 2.3 / 11.9), KcOmegaSelbergDelangeCoeff (11.2/11.3),
                 KcOmegaSieveMoment (11.4), KcOmegaMertensSmooth (11.5), KcOmegaWeightTail (11.6),
                 KcOmegaTwoLinearSieve (11.11). Missing: Proposition 11.8 (one chain, Vaughan + Type I/II).
* `BlkMain`    : (11.21), the additive form with `m = L2 - s_N` and `alpha = r'/m`.
* `convert`    : (11.21) to the frozen form (end of Section 11.9).
-/

namespace KcSatheTarget

noncomputable section

open Finset Filter
open scoped BigOperators Classical

/-! ## Objects (copied from the frozen statement) -/

def C2 : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1

def Sstar (N : ℕ) : ℝ :=
  2 * C2 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)

def sN (N : ℕ) : ℝ := ∑ p ∈ N.primeFactors.filter (fun p => 2 < p), 1/(p:ℝ)

def varpi (N : ℕ) : ℕ := if Even N then 0 else 1

def piJ (j N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card

def piJb (j N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun p =>
    Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card

def Phi (N : ℕ) (ξ : ℝ) (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p ∧ ¬ (p ∣ N) then 1 + ((p:ℝ)-1)*ξ/(((p:ℝ)-2)*((p:ℝ)-ξ))
  else if p = 2 then (if Even N then 1 else 1/(2-ξ)) else 1

def Phib (N : ℕ) (ξ : ℝ) (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p ∧ ¬ (p ∣ N) then 1 + ((p:ℝ)-1)*ξ/(((p:ℝ)-2)*(p:ℝ))
  else if p = 2 then (if Even N then 1 else 1/2) else 1

def Gpart (N : ℕ) (ξ : ℝ) (y : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (ξ * Real.log (1 - 1/(p:ℝ))) * Phi N ξ p

def Gbpart (N : ℕ) (ξ : ℝ) (y : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (ξ * Real.log (1 - 1/(p:ℝ))) * Phib N ξ p

/-! ## The two cases together (`flat = false`: general, `flat = true`: squarefree) -/

def piSel (flat : Bool) (j N : ℕ) : ℕ := if flat then piJb j N else piJ j N

def GpSel (flat : Bool) (N : ℕ) (ξ : ℝ) (y : ℕ) : ℝ := if flat then Gbpart N ξ y else Gpart N ξ y

/-- In the general case every prime up to `R` divides `N`; no condition in the squarefree case. -/
def DivCond (flat : Bool) (R : ℝ) (N : ℕ) : Prop :=
  flat = true ∨ ∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ R → p ∣ N

/-- the least prime exceeding `R` -/
def pR (R : ℝ) : ℕ := sInf {p : ℕ | Nat.Prime p ∧ R < (p:ℝ)}

/-- the radius on which `A_N` is controlled (`R⁺` of Section 11.1) -/
def Rq (flat : Bool) (R : ℝ) : ℝ := if flat then R + 1 else (R + (pR R : ℝ)) / 2

/-- the value of the Euler product (a limit; junk if it diverges) -/
def Glim (flat : Bool) (N : ℕ) (ξ : ℝ) : ℝ := limUnder atTop (fun y : ℕ => GpSel flat N ξ y)

/-- `A_N(ξ) = e^{s_N ξ} G_N(ξ) / Γ(1+ξ)`, (11.1) -/
def Afun (flat : Bool) (N : ℕ) (ξ : ℝ) : ℝ :=
  Real.exp (sN N * ξ) * Glim flat N ξ / Real.Gamma (1 + ξ)

/-- `m = log log N - s_N` -/
def mN (N : ℕ) : ℝ := Real.log (Real.log (N:ℝ)) - sN N

/-- `H⋆ = S*(N) N m^{r'} / (r'! (log N)^2)` -/
def Hstar (N r' : ℕ) : ℝ :=
  Sstar N * (N:ℝ) * (mN N)^r' / ((Nat.factorial r' : ℝ) * (Real.log (N:ℝ))^2)

/-- the primes of `I = [ηN, (1-η)N]` -/
def primesI (η : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p => Nat.Prime p ∧ η * (N:ℝ) ≤ (p:ℝ) ∧ (p:ℝ) ≤ (1 - η) * (N:ℝ))

/-! ## The frozen statement (verbatim) -/

def FrozenStmt : Prop := by
  classical
  exact
    (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re ≤ β₀) →
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sstar : ℕ → ℝ := fun N => 2 * C₂ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let varpi : ℕ → ℕ := fun N => if Even N then 0 else 1
    let piJ : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card
    let piJb : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card
    let Phi : ℕ → ℝ → ℕ → ℝ := fun N ξ p => if Nat.Prime p ∧ 2 < p ∧ ¬ (p ∣ N) then 1 + ((p:ℝ)-1)*ξ/(((p:ℝ)-2)*((p:ℝ)-ξ)) else if p = 2 then (if Even N then 1 else 1/(2-ξ)) else 1
    let Phib : ℕ → ℝ → ℕ → ℝ := fun N ξ p => if Nat.Prime p ∧ 2 < p ∧ ¬ (p ∣ N) then 1 + ((p:ℝ)-1)*ξ/(((p:ℝ)-2)*(p:ℝ)) else if p = 2 then (if Even N then 1 else 1/2) else 1
    ∀ R : ℝ, 0 < R → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∀ j : ℕ, 1 ≤ j - 1 - varpi N → ((j : ℝ) - 1 - (varpi N : ℝ)) ≤ R * Real.log (Real.log (N:ℝ)) → (∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ R → p ∣ N) →
        let L2 : ℝ := Real.log (Real.log (N:ℝ))
        let r' : ℕ := j - 1 - varpi N
        let ξ : ℝ := (r' : ℝ) / L2
        let M : ℝ := (N:ℝ) * L2^(r') / (((Nat.factorial r' : ℝ)) * (Real.log (N:ℝ))^2)
        ∃ G : ℝ, Filter.Tendsto (fun y : ℕ => ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (ξ * Real.log (1 - 1/(p:ℝ))) * Phi N ξ p) Filter.atTop (nhds G) ∧
          |(piJ j N : ℝ) - Sstar N / Real.Gamma (1 + ξ) * G * M| ≤ (K * Real.exp (-c * (r' : ℝ)) + ε) * (Sstar N / Real.Gamma (1 + ξ) * G * M)) ∧
      (∀ j : ℕ, 1 ≤ j - 1 - varpi N → ((j : ℝ) - 1 - (varpi N : ℝ)) ≤ R * Real.log (Real.log (N:ℝ)) →
        let L2 : ℝ := Real.log (Real.log (N:ℝ))
        let r' : ℕ := j - 1 - varpi N
        let ξ : ℝ := (r' : ℝ) / L2
        let M : ℝ := (N:ℝ) * L2^(r') / (((Nat.factorial r' : ℝ)) * (Real.log (N:ℝ))^2)
        ∃ G : ℝ, Filter.Tendsto (fun y : ℕ => ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (ξ * Real.log (1 - 1/(p:ℝ))) * Phib N ξ p) Filter.atTop (nhds G) ∧
          |(piJb j N : ℝ) - Sstar N / Real.Gamma (1 + ξ) * G * M| ≤ (K * Real.exp (-c * (r' : ℝ)) + ε) * (Sstar N / Real.Gamma (1 + ξ) * G * M))

/-! ## Blocks -/

/-- Lemma 11.1 at `b = N`: on `[0, Rq]` the Euler product converges, `A_N` is bounded above and
below, and Lipschitz (Cauchy's inequality on a slightly larger disc). -/
def BlkEuler : Prop :=
  ∀ R : ℝ, 0 < R → ∃ K1 : ℝ, 1 ≤ K1 ∧
    ∀ (flat : Bool) (N : ℕ), 1 ≤ N → DivCond flat R N →
      (∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ Rq flat R →
        Tendsto (fun y : ℕ => GpSel flat N ξ y) atTop (nhds (Glim flat N ξ)) ∧
        1 / K1 ≤ Afun flat N ξ ∧ Afun flat N ξ ≤ K1) ∧
      (∀ ξ ξ' : ℝ, 0 ≤ ξ → ξ ≤ Rq flat R → 0 ≤ ξ' → ξ' ≤ Rq flat R →
        |Afun flat N ξ - Afun flat N ξ'| ≤ K1 * |ξ - ξ'|)

/-- (11.21): the local law in the normalisation of Section 11 (`m = L2 - s_N`, `α = r'/m`). -/
def BlkMain : Prop :=
  ∀ R : ℝ, 0 < R → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (flat : Bool), DivCond flat R N →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi N → ((j : ℝ) - 1 - (varpi N : ℝ)) ≤ R * Real.log (Real.log (N:ℝ)) →
      |(piSel flat j N : ℝ) - Hstar N (j - 1 - varpi N) * Afun flat N (((j - 1 - varpi N : ℕ) : ℝ) / mN N)|
        ≤ (K * Real.exp (-c * ((j - 1 - varpi N : ℕ) : ℝ)) + ε) * Hstar N (j - 1 - varpi N)

/-- The decomposition of Section 11.9 for fixed `η` and `λ`: a weight `W` with values in `[0,1]`,
whose sum over `I` is (11.20), which is (up to negligible terms) at most the count, and which
misses only the primes of cases (2)--(5). The constants `γ, K` depend only on `R`. -/
def BlkDecomp : Prop :=
  ∀ R : ℝ, 0 < R → ∃ γ : ℝ, 0 < γ ∧ ∃ K : ℝ, 1 ≤ K ∧
    ∀ η : ℝ, 0 < η → η ≤ 1/4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1/8 →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (flat : Bool), DivCond flat R N →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi N → ((j : ℝ) - 1 - (varpi N : ℝ)) ≤ R * Real.log (Real.log (N:ℝ)) →
      let r' : ℕ := j - 1 - varpi N
      let H : ℝ := Hstar N r'
      let α : ℝ := (r' : ℝ) / mN N
      let err : ℝ := K * Real.exp (-γ * (r' : ℝ) / 3) + K * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam))
      ∃ W : ℕ → ℝ, (∀ n, 0 ≤ W n ∧ W n ≤ 1) ∧
        -- (11.20)
        |(∑ p ∈ primesI η N, W (N - p)) - H * ((1 - 2 * η) * Afun flat N α)| ≤ (err + ε) * H ∧
        -- the weight counts only primes with the right `N - p` (squarefree case: up to flawed ones)
        (∑ p ∈ primesI η N, W (N - p)) ≤ (piSel flat j N : ℝ) + ε * H ∧
        -- cases (1)--(5)
        (piSel flat j N : ℝ) ≤ (∑ p ∈ primesI η N, W (N - p)) + (err + K * η + ε) * H

/-! ## Assembly targets (proved in sibling files)

* Convert.lean : `convert_proof (hE : BlkEuler) (hM : BlkMain) : FrozenStmt` and
                 `main_of_decomp_proof (hE : BlkEuler) (hD : BlkDecomp) : BlkMain`  (KOA)
* Euler.lean   : `blkEuler_proof : BlkEuler`  (KOB)
* HypH.lean    : Lemma 11.7(ii) from KcTargetCor28Bilinear  (KOC)
* Sieve.lean   : Lemma 11.11 and Lemma 5.3(ii)  (KOD)
* Prop118.lean, Prop1110.lean, Decomp.lean : `blkDecomp_proof : BlkDecomp`  (KOM)
-/

end

end KcSatheTarget

end SourcePart001

