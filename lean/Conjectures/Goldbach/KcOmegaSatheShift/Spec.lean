import Mathlib

/-!
# Spec skeleton for L-goldbach-kc-omega-sathe-shift (Karalis--Cleveland v4, Theorem 1.10)

All shared definitions, frozen statement, and block contracts for the shifted Sathe--Selberg law.
-/

namespace KcSatheShift

noncomputable section

open Finset Filter
open scoped BigOperators Classical

/-! ## Objects (copied from the frozen statement) -/

def C2 : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

def Sb (b : ℤ) : ℝ :=
  2 * C2 * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p),
    ((p : ℝ) - 1) / ((p : ℝ) - 2)

def sb (b : ℤ) : ℝ :=
  ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)

def varpi (b : ℤ) : ℕ := if Even b then 0 else 1

def Pb (b : ℤ) : ℕ := sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}

def shiftNat (b : ℤ) (n : ℕ) : ℕ := Int.natAbs ((n : ℤ) - b)

def pib (b : ℤ) (j x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun p =>
    Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = j)).card

def pibb (b : ℤ) (j x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun p =>
    Nat.Prime p ∧ Squarefree (Int.natAbs ((p : ℤ) - b)) ∧
      (Int.natAbs ((p : ℤ) - b)).primeFactors.card = j)).card

def Phi (b : ℤ) (ξ : ℝ) (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ b) then 1 + ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * ((p : ℝ) - ξ))
  else if p = 2 then (if Even b then 1 else 1 / (2 - ξ)) else 1

def Phib (b : ℤ) (ξ : ℝ) (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ b) then 1 + ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * (p : ℝ))
  else if p = 2 then (if Even b then 1 else 1 / 2) else 1

def Gpart (b : ℤ) (ξ : ℝ) (y : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phi b ξ p

def Gbpart (b : ℤ) (ξ : ℝ) (y : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phib b ξ p

/-! ## Unified form for general (`flat = false`) and squarefree (`flat = true`) cases -/

def piSel (flat : Bool) (b : ℤ) (j x : ℕ) : ℕ := if flat then pibb b j x else pib b j x

def GpSel (flat : Bool) (b : ℤ) (ξ : ℝ) (y : ℕ) : ℝ := if flat then Gbpart b ξ y else Gpart b ξ y

/-- Admissible range condition on `R`: `R < Pb b` in the general case, unconditional if squarefree. -/
def RCond (flat : Bool) (b : ℤ) (R : ℝ) : Prop :=
  flat = true ∨ R < (Pb b : ℝ)

/-- Least prime strictly exceeding `R`. -/
def pR (R : ℝ) : ℕ := sInf {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}

/-- Radius on which `A_b` is controlled (`R+` of Section 11.1). -/
def Rq (flat : Bool) (R : ℝ) : ℝ := if flat then R + 1 else (R + (pR R : ℝ)) / 2

/-- Limit value of the Euler product. -/
def Glim (flat : Bool) (b : ℤ) (ξ : ℝ) : ℝ := limUnder atTop (fun y : ℕ => GpSel flat b ξ y)

/-- `A_b(ξ) = exp(s_b ξ) G_b(ξ) / Γ(1 + ξ)`. -/
def Afun (flat : Bool) (b : ℤ) (ξ : ℝ) : ℝ :=
  Real.exp (sb b * ξ) * Glim flat b ξ / Real.Gamma (1 + ξ)

/-- `m_b(x) = log log x - s_b`. -/
def mb (b : ℤ) (x : ℕ) : ℝ := Real.log (Real.log (x : ℝ)) - sb b

/-- `Hstar(b, x, r') = Sb(b) * x * (m_b(x))^r' / (r'! * (log x)^2)`. -/
def Hstar (b : ℤ) (x r' : ℕ) : ℝ :=
  Sb b * (x : ℝ) * (mb b x) ^ r' / ((Nat.factorial r' : ℝ) * (Real.log (x : ℝ)) ^ 2)

/-- Primes in `[η x, x]`. -/
def primesI (η : ℝ) (x : ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧ η * (x : ℝ) ≤ (p : ℝ))

/-! ## Chain system and Prop 11.8 / 11.10 shared definitions -/

/-- Largest prime factor (`1` for `n ≤ 1`). -/
def Pplus (n : ℕ) : ℕ := if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 1

/-- Rough cutoff `z = exp(L^(3/10))`, aligned with `GoldbachTypeI.q1n`. -/
def zcut (x : ℕ) : ℝ := Real.exp (Real.log (x : ℝ) ^ ((3 : ℝ) / 10))

/-- Base mark scale `lam0(x) = (log x)^(1/10)`, aligned with `LargeShift.q12 x 0`. -/
def lam0Of (x : ℕ) : ℝ := (Real.log (x : ℝ)) ^ ((1 : ℝ) / 10)

/-- Number of mark blocks `B(x) = floor((1/10) * log(log x) / log 2) - 2 = q6j x - 2`. -/
def BOf (x : ℕ) : ℕ :=
  Nat.floor ((1 / 10 : ℝ) * Real.log (Real.log (x : ℝ)) / Real.log 2) - 2

/-- Marks of the `i`-th dyadic-exponential block (`1 ≤ i ≤ B`), coprime to `b`. -/
def markP (lam0 : ℝ) (b : ℤ) (i : ℕ) : Finset ℕ :=
  (Finset.range (Nat.floor (Real.exp (((2 : ℕ) ^ i : ℝ) * lam0)) + 1)).filter (fun p =>
    Nat.Prime p ∧ Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * lam0) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * lam0) ∧ ¬ ((p : ℤ) ∣ b))

/-- Count of distinct prime divisors of `n` lying in the `i`-th mark block. -/
def omegaI (lam0 : ℝ) (b : ℤ) (i n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧
    Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * lam0) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * lam0) ∧
      ¬ ((p : ℤ) ∣ b) ∧ p ∣ n)).card

/-- Chains of `k` indices in `[1, B]` pairwise separated by at least `3`. -/
def chains (k B : ℕ) : Finset (Finset ℕ) :=
  (Finset.powersetCard k (Finset.Icc 1 B)).filter
    (fun J => ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 3 ≤ i - j ∨ 3 ≤ j - i)

/-- Multiplier set `A_J`: products picking one mark from each block `j ∈ J`. -/
def AJ (lam0 : ℝ) (b : ℤ) (J : Finset ℕ) : Finset ℕ :=
  (Fintype.piFinset (fun j : J => markP lam0 b j)).image (fun f => ∏ j : J, f j)

/-- Excluded block indices preceding elements of `J`. -/
def ZJ (B : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 B).filter (fun i => (∀ j ∈ J, i < j ∨ j + 3 ≤ i) ∧ ∃ j ∈ J, i < j)

/-- Chain weight `g_J` of (2.6). -/
def gJ (lam0 : ℝ) (b : ℤ) (B : ℕ) (J : Finset ℕ) (h : ℕ) : ℝ :=
  (∏ i ∈ ZJ B J, if omegaI lam0 b i h = 0 then (1 : ℝ) else 0) *
    ∏ j ∈ J, 1 / ((omegaI lam0 b j h : ℝ) + 1)

/-- `rho(e)` and singular factor `S(b; e) = Sb(b) * rho(e)` when `(e, |b|) = 1` and `2 ∣ b e`. -/
def rhoFn (e : ℕ) : ℝ :=
  ∏ p ∈ e.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

def Sbe (b : ℤ) (e : ℕ) : ℝ :=
  if Nat.Coprime e (Int.natAbs b) ∧ Even (b * (e : ℤ)) then Sb b * rhoFn e else 0

/-- `pi^lam_e(I) = #{q prime : η x ≤ e q + b ≤ x, q > x^lam, q ≥ P+(e)}`. -/
def piLam (lam η : ℝ) (b : ℤ) (x e : ℕ) : ℕ :=
  ((Finset.range (x + Int.natAbs b + 1)).filter (fun q =>
    Nat.Prime q ∧
    η * (x : ℝ) ≤ ((e * q : ℕ) : ℝ) + (b : ℝ) ∧
    ((e * q : ℕ) : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧
    (x : ℝ) ^ lam < (q : ℝ) ∧ Pplus e ≤ q)).card

/-- Cofactor weight `c(n) = cs(n / P+(n))` if `P+(n) > x^lam`, else `0`. -/
def cLam (lam : ℝ) (x : ℕ) (cs : ℕ → ℝ) (n : ℕ) : ℝ :=
  if (x : ℝ) ^ lam < (Pplus n : ℝ) then cs (n / Pplus n) else 0

/-- Chain cofactor weight `c*_J` of (11.11), with `r = j - 1`. -/
def cStar (flat : Bool) (lam0 : ℝ) (b : ℤ) (B k r : ℕ) (J : Finset ℕ) (d : ℕ) : ℝ :=
  if ArithmeticFunction.cardFactors d + k = r ∧ Nat.Coprime d (Int.natAbs b) then
    gJ lam0 b B J d * (if flat then (if Squarefree d then (1 : ℝ) else 0) else 1)
  else 0

/-- Full weight `W` of (11.12). -/
def Wfun (flat : Bool) (lam lam0 : ℝ) (b : ℤ) (B k r x : ℕ) (n : ℕ) : ℝ :=
  ∑ J ∈ chains k B, ∑ a ∈ (AJ lam0 b J).filter (fun a => a ∣ n),
    cLam lam x (cStar flat lam0 b B k r J) (n / a)

/-- Left side of Prop 11.8 for the shift `b`. -/
def lhs118 (lam η : ℝ) (b : ℤ) (x : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) : ℝ :=
  ∑ p ∈ primesI η x, Real.log (p : ℝ) *
    ∑ a ∈ Aset.filter (fun a => a ∣ shiftNat b p), cLam lam x cs (shiftNat b p / a)

/-- Main term of Prop 11.8 for the shift `b`. -/
def rhs118 (lam η : ℝ) (b : ℤ) (x : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Aset, ∑ d ∈ Finset.Icc 1 (x + Int.natAbs b),
    cs d * Sbe b (a * d) * (piLam lam η b x (a * d) : ℝ)

/-- Combined error term in (11.20) and case split. -/
def errOf (K γ lam : ℝ) (r' : ℕ) : ℝ :=
  K * Real.exp (-γ * (r' : ℝ) / 3) + K * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam))

/-! ## Frozen statement (verbatim from prepare) -/

def FrozenStmt : Prop := by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sb : ℤ → ℝ := fun b => 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let varpi : ℤ → ℕ := fun b => if Even b then 0 else 1
    let Pb : ℤ → ℕ := fun b => sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}
    let Phi : ℤ → ℝ → ℕ → ℝ := fun b ξ p => if Nat.Prime p ∧ 2 < p ∧ ¬ ((p:ℤ) ∣ b) then 1 + ((p:ℝ)-1)*ξ/(((p:ℝ)-2)*((p:ℝ)-ξ)) else if p = 2 then (if Even b then 1 else 1/(2-ξ)) else 1
    let Phib : ℤ → ℝ → ℕ → ℝ := fun b ξ p => if Nat.Prime p ∧ 2 < p ∧ ¬ ((p:ℤ) ∣ b) then 1 + ((p:ℝ)-1)*ξ/(((p:ℝ)-2)*(p:ℝ)) else if p = 2 then (if Even b then 1 else 1/2) else 1
    let pib : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = j)).card
    let pibb : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ Squarefree (Int.natAbs ((p:ℤ)-b)) ∧ (Int.natAbs ((p:ℤ)-b)).primeFactors.card = j)).card
    ∀ b : ℤ, b ≠ 0 →
      (∀ R : ℝ, 0 < R → R < (Pb b : ℝ) → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 ≤ j - 1 - varpi b → ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x:ℝ)) →
        let L2 : ℝ := Real.log (Real.log (x:ℝ))
        let r' : ℕ := j - 1 - varpi b
        let ξ : ℝ := (r' : ℝ) / L2
        let M : ℝ := (x:ℝ) * L2^(r') / (((Nat.factorial r' : ℝ)) * (Real.log (x:ℝ))^2)
        ∃ G : ℝ, Filter.Tendsto (fun y : ℕ => ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (ξ * Real.log (1 - 1/(p:ℝ))) * Phi b ξ p) Filter.atTop (nhds G) ∧
          |(pib b j x : ℝ) - Sb b / Real.Gamma (1 + ξ) * G * M| ≤ (K * Real.exp (-c * (r' : ℝ)) + ε) * M) ∧
      (∀ R : ℝ, 0 < R → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 ≤ j - 1 - varpi b → ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x:ℝ)) →
        let L2 : ℝ := Real.log (Real.log (x:ℝ))
        let r' : ℕ := j - 1 - varpi b
        let ξ : ℝ := (r' : ℝ) / L2
        let M : ℝ := (x:ℝ) * L2^(r') / (((Nat.factorial r' : ℝ)) * (Real.log (x:ℝ))^2)
        ∃ G : ℝ, Filter.Tendsto (fun y : ℕ => ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (ξ * Real.log (1 - 1/(p:ℝ))) * Phib b ξ p) Filter.atTop (nhds G) ∧
          |(pibb b j x : ℝ) - Sb b / Real.Gamma (1 + ξ) * G * M| ≤ (K * Real.exp (-c * (r' : ℝ)) + ε) * M)

/-! ## Block contracts -/

/-- Lemma 11.1 at fixed nonzero shift `b`: convergence, two-sided bounds, and Lipschitz bound. -/
def BlkEuler : Prop :=
  ∀ R : ℝ, 0 < R → ∃ K1 : ℝ, 1 ≤ K1 ∧
    ∀ (flat : Bool) (b : ℤ), b ≠ 0 → RCond flat b R →
      (∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ Rq flat R →
        Tendsto (fun y : ℕ => GpSel flat b ξ y) atTop (nhds (Glim flat b ξ)) ∧
        1 / K1 ≤ Afun flat b ξ ∧ Afun flat b ξ ≤ K1) ∧
      (∀ ξ ξ' : ℝ, 0 ≤ ξ → ξ ≤ Rq flat R → 0 ≤ ξ' → ξ' ≤ Rq flat R →
        |Afun flat b ξ - Afun flat b ξ'| ≤ K1 * |ξ - ξ'|)

/-- Local law in the Section 11 normalisation (`m = L2 - s_b`, `α = r' / m`). -/
def BlkMain : Prop :=
  ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (R : ℝ), 0 < R → RCond flat b R →
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi b → ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x : ℝ)) →
      |(piSel flat b j x : ℝ) -
          Hstar b x (j - 1 - varpi b) * Afun flat b (((j - 1 - varpi b : ℕ) : ℝ) / mb b x)|
        ≤ (K * Real.exp (-c * ((j - 1 - varpi b : ℕ) : ℝ)) + ε) * Hstar b x (j - 1 - varpi b)

/-- Decomposition of Section 11.9 on `[η x, x]` with main-term factor `(1 - η)`. -/
def BlkDecomp : Prop :=
  ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (R : ℝ), 0 < R → RCond flat b R →
    ∃ γ : ℝ, 0 < γ ∧ ∃ K : ℝ, 1 ≤ K ∧
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi b → ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x : ℝ)) →
      let r' : ℕ := j - 1 - varpi b
      let H : ℝ := Hstar b x r'
      let α : ℝ := (r' : ℝ) / mb b x
      let err : ℝ := errOf K γ lam r'
      ∃ W : ℕ → ℝ, (∀ n, 0 ≤ W n ∧ W n ≤ 1) ∧
        |(∑ p ∈ primesI η x, W (shiftNat b p)) - H * ((1 - η) * Afun flat b α)| ≤ (err + ε) * H ∧
        (∑ p ∈ primesI η x, W (shiftNat b p)) ≤ (piSel flat b j x : ℝ) + ε * H ∧
        (piSel flat b j x : ℝ) ≤ (∑ p ∈ primesI η x, W (shiftNat b p)) + (err + K * η + ε) * H

/-- Single-chain shifted Proposition 11.8 contract (delivered by `Prop118`). -/
def Prop118Stmt : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ k : ℕ, 1 ≤ k ∧
    ∀ b : ℤ, b ≠ 0 →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ J ∈ chains k (BOf x),
    ∀ cs : ℕ → ℝ, (∀ d, |cs d| ≤ 1) → (∀ d, cs d ≠ 0 → Nat.Coprime d (Int.natAbs b)) →
      |lhs118 lam η b x (AJ (lam0Of x) b J) cs - rhs118 lam η b x (AJ (lam0Of x) b J) cs|
        ≤ C * (x : ℝ) * Real.log (x : ℝ) ^ (-A)

/-- (W)+(L): weight bounds in `[0, 1]`, `Hstar ≥ 0`, and upper bound by `piSel + ε H`. -/
def Blk1110W : Prop :=
  ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (R : ℝ), 0 < R → RCond flat b R →
    ∀ k : ℕ, 1 ≤ k →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi b → ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x : ℝ)) →
      let W : ℕ → ℝ := Wfun flat lam (lam0Of x) b (BOf x) k (j - 1) x
      0 ≤ Hstar b x (j - 1 - varpi b) ∧ (∀ n, 0 ≤ W n ∧ W n ≤ 1) ∧
      (∑ p ∈ primesI η x, W (shiftNat b p)) ≤ (piSel flat b j x : ℝ) + ε * Hstar b x (j - 1 - varpi b)

/-- (A): marked-part asymptotic (11.20) on `[η x, x]`. -/
def Blk1110A : Prop :=
  ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (R : ℝ), 0 < R → RCond flat b R →
    ∃ k : ℕ, 1 ≤ k ∧ ∃ γ : ℝ, 0 < γ ∧ ∃ K : ℝ, 1 ≤ K ∧
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi b → ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x : ℝ)) →
      let r' : ℕ := j - 1 - varpi b
      let W : ℕ → ℝ := Wfun flat lam (lam0Of x) b (BOf x) k (j - 1) x
      |(∑ p ∈ primesI η x, W (shiftNat b p)) - Hstar b x r' * ((1 - η) * Afun flat b ((r' : ℝ) / mb b x))|
        ≤ (errOf K γ lam r' + ε) * Hstar b x r'

/-- (U): tail cases on `[0, x]` outside the marked bulk. -/
def Blk1110U : Prop :=
  ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (R : ℝ), 0 < R → RCond flat b R →
    ∀ k : ℕ, 1 ≤ k → ∃ γ : ℝ, 0 < γ ∧ ∃ K : ℝ, 1 ≤ K ∧
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi b → ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x : ℝ)) →
      let r' : ℕ := j - 1 - varpi b
      let W : ℕ → ℝ := Wfun flat lam (lam0Of x) b (BOf x) k (j - 1) x
      (piSel flat b j x : ℝ) ≤ (∑ p ∈ primesI η x, W (shiftNat b p)) + (errOf K γ lam r' + K * η + ε) * Hstar b x r'

/-! ## Combining (W), (A), (U) into `BlkDecomp` -/

lemma errOf_mono {K K' γ γ' lam : ℝ} (r' : ℕ) (hK : K ≤ K') (hK0 : 0 ≤ K) (hγ : γ' ≤ γ) :
    errOf K γ lam r' ≤ errOf K' γ' lam r' := by
  unfold errOf
  have hr : (0 : ℝ) ≤ r' := Nat.cast_nonneg _
  have e1 : Real.exp (-γ * (r' : ℝ) / 3) ≤ Real.exp (-γ' * (r' : ℝ) / 3) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have e2 : 0 ≤ lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) := by positivity
  have h1 := mul_le_mul hK e1 (Real.exp_pos _).le (le_trans hK0 hK)
  have h2 := mul_le_mul_of_nonneg_right hK e2
  nlinarith

theorem blkDecomp_of_parts (hW : Blk1110W) (hA : Blk1110A) (hU : Blk1110U) : BlkDecomp := by
  intro b hb flat R hR hRC
  obtain ⟨k, hk, γA, hγA, KA, hKA, hA'⟩ := hA b hb flat R hR hRC
  obtain ⟨γU, hγU, KU, hKU, hU'⟩ := hU b hb flat R hR hRC k hk
  refine ⟨min γA γU, lt_min hγA hγU, max KA KU, le_trans hKA (le_max_left _ _), ?_⟩
  intro η hη hη4 lam hl hl8 ε hε
  obtain ⟨x1, hx1⟩ := hW b hb flat R hR hRC k hk η hη hη4 lam hl hl8 ε hε
  obtain ⟨x2, hx2⟩ := hA' η hη hη4 lam hl hl8 ε hε
  obtain ⟨x3, hx3⟩ := hU' η hη hη4 lam hl hl8 ε hε
  refine ⟨max x1 (max x2 x3), ?_⟩
  intro x hx j hj1 hjR
  have hx1' : x1 ≤ x := le_of_max_le_left hx
  have hx2' : x2 ≤ x := le_of_max_le_left (le_of_max_le_right hx)
  have hx3' : x3 ≤ x := le_of_max_le_right (le_of_max_le_right hx)
  obtain ⟨hH0, hWb, hWL⟩ := hx1 x hx1' j hj1 hjR
  have hAA := hx2 x hx2' j hj1 hjR
  have hUU := hx3 x hx3' j hj1 hjR
  set r' : ℕ := j - 1 - varpi b
  have hK0A : 0 ≤ KA := by linarith
  have hK0U : 0 ≤ KU := by linarith
  have heA : errOf KA γA lam r' ≤ errOf (max KA KU) (min γA γU) lam r' :=
    errOf_mono r' (le_max_left _ _) hK0A (min_le_left _ _)
  have heU : errOf KU γU lam r' ≤ errOf (max KA KU) (min γA γU) lam r' :=
    errOf_mono r' (le_max_right _ _) hK0U (min_le_right _ _)
  have hKUle : KU * η ≤ max KA KU * η := mul_le_mul_of_nonneg_right (le_max_right _ _) hη.le
  refine ⟨Wfun flat lam (lam0Of x) b (BOf x) k (j - 1) x, hWb, ?_, hWL, ?_⟩
  · exact hAA.trans (mul_le_mul_of_nonneg_right (by linarith) hH0)
  · have hmul : (errOf KU γU lam r' + KU * η + ε) * Hstar b x r' ≤
        (errOf (max KA KU) (min γA γU) lam r' + max KA KU * η + ε) * Hstar b x r' :=
      mul_le_mul_of_nonneg_right (by linarith) hH0
    linarith

end

end KcSatheShift
