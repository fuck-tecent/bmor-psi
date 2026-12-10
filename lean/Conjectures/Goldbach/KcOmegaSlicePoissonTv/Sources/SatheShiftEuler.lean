import Mathlib
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.EulerProductBounds
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.EulerProductHolomorphic

-- Source: KcOmegaSatheShift.Spec by whyself.
section
namespace KcSatheShift

noncomputable section

open Finset Filter
open scoped BigOperators Classical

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

def piSel (flat : Bool) (b : ℤ) (j x : ℕ) : ℕ := if flat then pibb b j x else pib b j x

def GpSel (flat : Bool) (b : ℤ) (ξ : ℝ) (y : ℕ) : ℝ := if flat then Gbpart b ξ y else Gpart b ξ y

def RCond (flat : Bool) (b : ℤ) (R : ℝ) : Prop :=
  flat = true ∨ R < (Pb b : ℝ)

def pR (R : ℝ) : ℕ := sInf {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}

def Rq (flat : Bool) (R : ℝ) : ℝ := if flat then R + 1 else (R + (pR R : ℝ)) / 2

def Glim (flat : Bool) (b : ℤ) (ξ : ℝ) : ℝ := limUnder atTop (fun y : ℕ => GpSel flat b ξ y)

def Afun (flat : Bool) (b : ℤ) (ξ : ℝ) : ℝ :=
  Real.exp (sb b * ξ) * Glim flat b ξ / Real.Gamma (1 + ξ)

def mb (b : ℤ) (x : ℕ) : ℝ := Real.log (Real.log (x : ℝ)) - sb b

def Hstar (b : ℤ) (x r' : ℕ) : ℝ :=
  Sb b * (x : ℝ) * (mb b x) ^ r' / ((Nat.factorial r' : ℝ) * (Real.log (x : ℝ)) ^ 2)

def primesI (η : ℝ) (x : ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧ η * (x : ℝ) ≤ (p : ℝ))

def Pplus (n : ℕ) : ℕ := if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 1

def zcut (x : ℕ) : ℝ := Real.exp (Real.log (x : ℝ) ^ ((3 : ℝ) / 10))

def lam0Of (x : ℕ) : ℝ := (Real.log (x : ℝ)) ^ ((1 : ℝ) / 10)

def BOf (x : ℕ) : ℕ :=
  Nat.floor ((1 / 10 : ℝ) * Real.log (Real.log (x : ℝ)) / Real.log 2) - 2

def markP (lam0 : ℝ) (b : ℤ) (i : ℕ) : Finset ℕ :=
  (Finset.range (Nat.floor (Real.exp (((2 : ℕ) ^ i : ℝ) * lam0)) + 1)).filter (fun p =>
    Nat.Prime p ∧ Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * lam0) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * lam0) ∧ ¬ ((p : ℤ) ∣ b))

def omegaI (lam0 : ℝ) (b : ℤ) (i n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧
    Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * lam0) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * lam0) ∧
      ¬ ((p : ℤ) ∣ b) ∧ p ∣ n)).card

def chains (k B : ℕ) : Finset (Finset ℕ) :=
  (Finset.powersetCard k (Finset.Icc 1 B)).filter
    (fun J => ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 3 ≤ i - j ∨ 3 ≤ j - i)

def AJ (lam0 : ℝ) (b : ℤ) (J : Finset ℕ) : Finset ℕ :=
  (Fintype.piFinset (fun j : J => markP lam0 b j)).image (fun f => ∏ j : J, f j)

def ZJ (B : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 B).filter (fun i => (∀ j ∈ J, i < j ∨ j + 3 ≤ i) ∧ ∃ j ∈ J, i < j)

def gJ (lam0 : ℝ) (b : ℤ) (B : ℕ) (J : Finset ℕ) (h : ℕ) : ℝ :=
  (∏ i ∈ ZJ B J, if omegaI lam0 b i h = 0 then (1 : ℝ) else 0) *
    ∏ j ∈ J, 1 / ((omegaI lam0 b j h : ℝ) + 1)

def rhoFn (e : ℕ) : ℝ :=
  ∏ p ∈ e.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

def Sbe (b : ℤ) (e : ℕ) : ℝ :=
  if Nat.Coprime e (Int.natAbs b) ∧ Even (b * (e : ℤ)) then Sb b * rhoFn e else 0

def piLam (lam η : ℝ) (b : ℤ) (x e : ℕ) : ℕ :=
  ((Finset.range (x + Int.natAbs b + 1)).filter (fun q =>
    Nat.Prime q ∧
    η * (x : ℝ) ≤ ((e * q : ℕ) : ℝ) + (b : ℝ) ∧
    ((e * q : ℕ) : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧
    (x : ℝ) ^ lam < (q : ℝ) ∧ Pplus e ≤ q)).card

def cLam (lam : ℝ) (x : ℕ) (cs : ℕ → ℝ) (n : ℕ) : ℝ :=
  if (x : ℝ) ^ lam < (Pplus n : ℝ) then cs (n / Pplus n) else 0

def cStar (flat : Bool) (lam0 : ℝ) (b : ℤ) (B k r : ℕ) (J : Finset ℕ) (d : ℕ) : ℝ :=
  if ArithmeticFunction.cardFactors d + k = r ∧ Nat.Coprime d (Int.natAbs b) then
    gJ lam0 b B J d * (if flat then (if Squarefree d then (1 : ℝ) else 0) else 1)
  else 0

def Wfun (flat : Bool) (lam lam0 : ℝ) (b : ℤ) (B k r x : ℕ) (n : ℕ) : ℝ :=
  ∑ J ∈ chains k B, ∑ a ∈ (AJ lam0 b J).filter (fun a => a ∣ n),
    cLam lam x (cStar flat lam0 b B k r J) (n / a)

def lhs118 (lam η : ℝ) (b : ℤ) (x : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) : ℝ :=
  ∑ p ∈ primesI η x, Real.log (p : ℝ) *
    ∑ a ∈ Aset.filter (fun a => a ∣ shiftNat b p), cLam lam x cs (shiftNat b p / a)

def rhs118 (lam η : ℝ) (b : ℤ) (x : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Aset, ∑ d ∈ Finset.Icc 1 (x + Int.natAbs b),
    cs d * Sbe b (a * d) * (piLam lam η b x (a * d) : ℝ)

def errOf (K γ lam : ℝ) (r' : ℕ) : ℝ :=
  K * Real.exp (-γ * (r' : ℝ) / 3) + K * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam))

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

def BlkEuler : Prop :=
  ∀ R : ℝ, 0 < R → ∃ K1 : ℝ, 1 ≤ K1 ∧
    ∀ (flat : Bool) (b : ℤ), b ≠ 0 → RCond flat b R →
      (∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ Rq flat R →
        Tendsto (fun y : ℕ => GpSel flat b ξ y) atTop (nhds (Glim flat b ξ)) ∧
        1 / K1 ≤ Afun flat b ξ ∧ Afun flat b ξ ≤ K1) ∧
      (∀ ξ ξ' : ℝ, 0 ≤ ξ → ξ ≤ Rq flat R → 0 ≤ ξ' → ξ' ≤ Rq flat R →
        |Afun flat b ξ - Afun flat b ξ'| ≤ K1 * |ξ - ξ'|)

def BlkMain : Prop :=
  ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (R : ℝ), 0 < R → RCond flat b R →
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi b → ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x : ℝ)) →
      |(piSel flat b j x : ℝ) -
          Hstar b x (j - 1 - varpi b) * Afun flat b (((j - 1 - varpi b : ℕ) : ℝ) / mb b x)|
        ≤ (K * Real.exp (-c * ((j - 1 - varpi b : ℕ) : ℝ)) + ε) * Hstar b x (j - 1 - varpi b)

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

def Blk1110W : Prop :=
  ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (R : ℝ), 0 < R → RCond flat b R →
    ∀ k : ℕ, 1 ≤ k →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi b → ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x : ℝ)) →
      let W : ℕ → ℝ := Wfun flat lam (lam0Of x) b (BOf x) k (j - 1) x
      0 ≤ Hstar b x (j - 1 - varpi b) ∧ (∀ n, 0 ≤ W n ∧ W n ≤ 1) ∧
      (∑ p ∈ primesI η x, W (shiftNat b p)) ≤ (piSel flat b j x : ℝ) + ε * Hstar b x (j - 1 - varpi b)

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

def Blk1110U : Prop :=
  ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (R : ℝ), 0 < R → RCond flat b R →
    ∀ k : ℕ, 1 ≤ k → ∃ γ : ℝ, 0 < γ ∧ ∃ K : ℝ, 1 ≤ K ∧
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi b → ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x : ℝ)) →
      let r' : ℕ := j - 1 - varpi b
      let W : ℕ → ℝ := Wfun flat lam (lam0Of x) b (BOf x) k (j - 1) x
      (piSel flat b j x : ℝ) ≤ (∑ p ∈ primesI η x, W (shiftNat b p)) + (errOf K γ lam r' + K * η + ε) * Hstar b x r'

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

end

-- Source: KcOmegaSatheShift.Euler by whyself.
section
namespace KcSatheShift

noncomputable section

open Finset Filter Metric
open scoped BigOperators Classical

def CPhi (b : ℤ) (z : ℂ) (p : ℕ) : ℂ :=
  if Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ b) then 1 + ((p : ℂ) - 1) * z / (((p : ℂ) - 2) * ((p : ℂ) - z))
  else if p = 2 then (if Even b then 1 else 1 / (2 - z)) else 1

def CPhib (b : ℤ) (z : ℂ) (p : ℕ) : ℂ :=
  if Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ b) then 1 + ((p : ℂ) - 1) * z / (((p : ℂ) - 2) * (p : ℂ))
  else if p = 2 then (if Even b then 1 else 1 / 2) else 1

def CG (flat : Bool) (b : ℤ) (z : ℂ) (y : ℕ) : ℂ :=
  if flat then ∏ p ∈ (Finset.range y).filter Nat.Prime,
      Complex.exp (z * (Real.log (1 - 1 / (p : ℝ)) : ℂ)) * CPhib b z p
  else ∏ p ∈ (Finset.range y).filter Nat.Prime,
      Complex.exp (z * (Real.log (1 - 1 / (p : ℝ)) : ℂ)) * CPhi b z p

lemma cast_Phi (b : ℤ) (ξ : ℝ) (p : ℕ) : ((Phi b ξ p : ℝ) : ℂ) = CPhi b (ξ : ℂ) p := by
  unfold Phi CPhi
  split_ifs <;> push_cast <;> rfl

lemma cast_Phib (b : ℤ) (ξ : ℝ) (p : ℕ) : ((Phib b ξ p : ℝ) : ℂ) = CPhib b (ξ : ℂ) p := by
  unfold Phib CPhib
  split_ifs <;> push_cast <;> rfl

lemma cast_GpSel (flat : Bool) (b : ℤ) (ξ : ℝ) (y : ℕ) :
    ((GpSel flat b ξ y : ℝ) : ℂ) = CG flat b (ξ : ℂ) y := by
  cases flat
  · simp only [GpSel, CG, Gpart, Bool.false_eq_true, ite_false, Complex.ofReal_prod,
      Complex.ofReal_mul, Complex.ofReal_exp, cast_Phi]
  · simp only [GpSel, CG, Gbpart, ite_true, Complex.ofReal_prod,
      Complex.ofReal_mul, Complex.ofReal_exp, cast_Phib]

lemma lip_of_bound (F : ℂ → ℂ) (ρ δ r K : ℝ) (hδ : 0 < δ) (hr : ρ + δ < r)
    (hF : DifferentiableOn ℂ F (ball 0 r)) (hb : ∀ z : ℂ, ‖z‖ ≤ ρ + δ → ‖F z‖ ≤ K)
    (x y : ℂ) (hx : x ∈ closedBall (0 : ℂ) ρ) (hy : y ∈ closedBall (0 : ℂ) ρ) :
    ‖F y - F x‖ ≤ K / δ * ‖y - x‖ := by
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := closedBall (0 : ℂ) ρ) ?_ ?_
    (convex_closedBall 0 ρ) hx hy
  · intro z hz
    apply hF.differentiableAt
    apply isOpen_ball.mem_nhds
    rw [mem_ball_zero_iff]
    rw [mem_closedBall_zero_iff] at hz
    linarith
  · intro z hz
    rw [mem_closedBall_zero_iff] at hz
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball z hδ.ne']
      apply hF.mono
      intro w hw
      rw [mem_closedBall] at hw
      rw [mem_ball_zero_iff]
      have h1 := norm_le_norm_add_norm_sub' w z
      rw [dist_eq_norm] at hw
      have h2 : ‖w - z‖ = ‖z - w‖ := norm_sub_rev w z
      linarith [norm_sub_norm_le w z]
    · intro w hw
      apply hb
      rw [mem_sphere, dist_eq_norm] at hw
      linarith [norm_le_norm_add_norm_sub' w z, norm_sub_rev w z]

lemma pkg (flat : Bool) (b : ℤ) (ρ δ r K0 K1 : ℝ) (hδ : 0 < δ) (hr : ρ + δ < r)
    (hK0 : 1 ≤ K0) (hK1a : K0 ≤ K1) (hK1b : K0 / δ ≤ K1) (G : ℂ → ℂ)
    (hdiff : DifferentiableOn ℂ
      (fun z => Complex.exp (z * (sb b : ℂ)) * G z / Complex.Gamma (1 + z)) (ball 0 r))
    (htend : ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ρ →
      Tendsto (fun y => CG flat b (ξ : ℂ) y) atTop (nhds (G ξ)))
    (hbd : ∀ z : ℂ, ‖z‖ ≤ ρ + δ →
      ‖Complex.exp (z * (sb b : ℂ)) * G z / Complex.Gamma (1 + z)‖ ≤ K0)
    (hlow : ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ρ →
      1 / K0 ≤ (Complex.exp ((ξ : ℂ) * (sb b : ℂ)) * G ξ / Complex.Gamma (1 + (ξ : ℂ))).re) :
    (∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ρ →
        Tendsto (fun y : ℕ => GpSel flat b ξ y) atTop (nhds (Glim flat b ξ)) ∧
        1 / K1 ≤ Afun flat b ξ ∧ Afun flat b ξ ≤ K1) ∧
      (∀ ξ ξ' : ℝ, 0 ≤ ξ → ξ ≤ ρ → 0 ≤ ξ' → ξ' ≤ ρ →
        |Afun flat b ξ - Afun flat b ξ'| ≤ K1 * |ξ - ξ'|) := by
  set F : ℂ → ℂ := fun z => Complex.exp (z * (sb b : ℂ)) * G z / Complex.Gamma (1 + z) with hFdef
  have key : ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ρ →
      Tendsto (fun y : ℕ => GpSel flat b ξ y) atTop (nhds (Glim flat b ξ)) ∧
        F ξ = ((Afun flat b ξ : ℝ) : ℂ) := by
    intro ξ h0 h1
    have ht := htend ξ h0 h1
    have hc : ∀ y, CG flat b (ξ : ℂ) y = ((GpSel flat b ξ y : ℝ) : ℂ) :=
      fun y => (cast_GpSel flat b ξ y).symm
    simp_rw [hc] at ht
    have hre : Tendsto (fun y => GpSel flat b ξ y) atTop (nhds (G ξ).re) := by
      have := (Complex.continuous_re.tendsto _).comp ht
      simpa [Function.comp_def] using this
    have hlim : Glim flat b ξ = (G ξ).re := hre.limUnder_eq
    have hG : G ξ = (((G ξ).re : ℝ) : ℂ) :=
      tendsto_nhds_unique ht ((Complex.continuous_ofReal.tendsto _).comp hre)
    refine ⟨hlim ▸ hre, ?_⟩
    rw [Afun, hlim, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_exp, ← hG,
      ← Complex.Gamma_ofReal]
    simp only [hFdef]
    push_cast
    ring_nf
  have hK0pos : 0 < K0 := by linarith
  have hnormξ : ∀ ξ : ℝ, 0 ≤ ξ → ‖(ξ : ℂ)‖ = ξ := by
    intro ξ h0; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  refine ⟨?_, ?_⟩
  · intro ξ h0 h1
    obtain ⟨ht, hF⟩ := key ξ h0 h1
    refine ⟨ht, ?_, ?_⟩
    · have hl := hlow ξ h0 h1
      have hre : (F ξ).re = Afun flat b ξ := by rw [hF, Complex.ofReal_re]
      calc 1 / K1 ≤ 1 / K0 := one_div_le_one_div_of_le hK0pos hK1a
        _ ≤ Afun flat b ξ := by rw [← hre]; exact hl
    · have hb := hbd ξ (by rw [hnormξ ξ h0]; linarith)
      have hn : ‖F ξ‖ = |Afun flat b ξ| := by rw [hF, Complex.norm_real, Real.norm_eq_abs]
      calc Afun flat b ξ ≤ |Afun flat b ξ| := le_abs_self _
        _ = ‖F ξ‖ := hn.symm
        _ ≤ K0 := hb
        _ ≤ K1 := hK1a
  · intro ξ ξ' h0 h1 h0' h1'
    have hmem : ∀ t : ℝ, 0 ≤ t → t ≤ ρ → (t : ℂ) ∈ closedBall (0 : ℂ) ρ := by
      intro t ht0 ht1; rw [mem_closedBall_zero_iff, hnormξ t ht0]; exact ht1
    have hL := lip_of_bound F ρ δ r K0 hδ hr hdiff hbd (ξ' : ℂ) (ξ : ℂ)
      (hmem ξ' h0' h1') (hmem ξ h0 h1)
    rw [(key ξ h0 h1).2, (key ξ' h0' h1').2, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hL
    calc |Afun flat b ξ - Afun flat b ξ'| ≤ K0 / δ * |ξ - ξ'| := hL
      _ ≤ K1 * |ξ - ξ'| := mul_le_mul_of_nonneg_right hK1b (abs_nonneg _)

lemma Pb_mem {b : ℤ} (hb : b ≠ 0) : Nat.Prime (Pb b) ∧ ¬ ((Pb b : ℤ) ∣ b) := by
  have hne : {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}.Nonempty := by
    obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (Int.natAbs b + 1)
    refine ⟨q, hq, ?_⟩
    intro hd
    have h1 : q ∣ Int.natAbs b := Int.natCast_dvd.mp hd
    have h2 : q ≤ Int.natAbs b := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) h1
    omega
  exact Nat.sInf_mem hne

lemma dvd_of_lt_Pb {b : ℤ} {p : ℕ} (hp : Nat.Prime p) (hlt : (p : ℝ) < (Pb b : ℝ)) :
    (p : ℤ) ∣ b := by
  by_contra hnd
  have hle : Pb b ≤ p := Nat.sInf_le (show p ∈ {q : ℕ | Nat.Prime q ∧ ¬ ((q : ℤ) ∣ b)} from ⟨hp, hnd⟩)
  have hleR : (Pb b : ℝ) ≤ (p : ℝ) := by exact_mod_cast hle
  linarith

theorem blkEuler_proof : BlkEuler := by
  intro R hR
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (Nat.ceil R + 1)
  have hne : {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}.Nonempty := by
    refine ⟨q, hq, ?_⟩
    have h1 := Nat.le_ceil R
    have h2 : ((Nat.ceil R + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hqge
    push_cast at h2
    linarith
  have hPmem : Nat.Prime (pR R) ∧ R < (pR R : ℝ) := Nat.sInf_mem hne
  have hPmin : ∀ p : ℕ, Nat.Prime p → R < (p : ℝ) → pR R ≤ p :=
    fun p hp h => Nat.sInf_le (show p ∈ {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)} from ⟨hp, h⟩)
  set P : ℝ := (pR R : ℝ) with hPdef
  set R' : ℝ := (R + P) / 2 with hR'def
  have hRR' : R < R' := by rw [hR'def]; linarith [hPmem.2]
  have hR'P : R' < P := by rw [hR'def]; linarith [hPmem.2]
  have hpR' : pR R' = pR R := by
    apply le_antisymm
    · exact Nat.sInf_le (show pR R ∈ {p : ℕ | Nat.Prime p ∧ R' < (p : ℝ)} from ⟨hPmem.1, hR'P⟩)
    · have hm : Nat.Prime (pR R') ∧ R' < (pR R' : ℝ) :=
        Nat.sInf_mem (show {p : ℕ | Nat.Prime p ∧ R' < (p : ℝ)}.Nonempty from ⟨pR R, hPmem.1, hR'P⟩)
      exact hPmin _ hm.1 (by linarith [hm.2])
  have hsmall : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℝ) ≤ R := by
    intro p hp h
    by_contra h'
    replace h' := not_le.mp h'
    have h3 : (pR R : ℝ) ≤ p := by exact_mod_cast hPmin p hp h'
    linarith
  obtain ⟨K0, hK0, hnf, hfl⟩ := Conjectures.Goldbach.KcOmegaEulerProductBounds R' (by linarith)
  set δ : ℝ := (P - R) / 4 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith [hPmem.2]
  refine ⟨max K0 (K0 / δ), le_max_of_le_left hK0, ?_⟩
  intro flat b hb hRC
  obtain ⟨⟨G, hGt, -, hGd, -⟩, ⟨Gb, hGbt, -, hGbd, -⟩⟩ :=
    Conjectures.Goldbach.KcOmegaEulerProductHolomorphic b hb
  cases flat with
  | false =>
    have hRPb : R < (Pb b : ℝ) := by
      rcases hRC with h | h
      · exact absurd h (by decide)
      · exact h
    have hdivZ : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ b := fun p hp h =>
      dvd_of_lt_Pb hp (lt_of_le_of_lt (hsmall p hp h) hRPb)
    have hPb : P ≤ (Pb b : ℝ) := by
      have hm := Pb_mem hb
      rw [hPdef]
      exact_mod_cast hPmin (Pb b) hm.1 hRPb
    have hrad : Rq false R + δ = (R' + (pR R' : ℝ)) / 2 := by
      rw [hpR', Rq, hR'def, hδdef, hPdef]; simp; ring
    refine pkg false b (Rq false R) δ (Pb b : ℝ) K0 (max K0 (K0 / δ))
      hδ ?_ hK0 (le_max_left _ _) (le_max_right _ _) G ?_ ?_ ?_ ?_
    · rw [hrad, hpR']; linarith
    · exact hGd.mono (fun z hz => by simpa [Pb] using hz)
    · intro ξ h0 h1
      exact hGt (ξ : ℂ) (by
        change ‖(ξ : ℂ)‖ < (Pb b : ℝ)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
        have : Rq false R + δ < P := by rw [hrad, hpR']; linarith
        linarith)
    · intro z hz
      obtain ⟨G', hG't, hG'b⟩ := (hnf b hb hdivZ).1 z (hz.trans hrad.le)
      have hz' : ‖z‖ < (Pb b : ℝ) := by
        have : Rq false R + δ < P := by rw [hrad, hpR']; linarith
        linarith
      have hGG : G' = G z := tendsto_nhds_unique hG't (hGt z (by exact hz'))
      rw [hGG] at hG'b
      exact hG'b
    · intro ξ h0 h1
      have hξ' := h1.trans (le_add_of_nonneg_right hδ.le) |>.trans hrad.le
      obtain ⟨G', hG't, hG'b, -⟩ := (hnf b hb hdivZ).2 ξ h0 hξ'
      have hz' : ‖(ξ : ℂ)‖ < (Pb b : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
        have : Rq false R + δ < P := by rw [hrad, hpR']; linarith
        linarith
      have hGG : G' = G ξ := tendsto_nhds_unique hG't (hGt (ξ : ℂ) (by exact hz'))
      rw [hGG] at hG'b
      exact hG'b
  | true =>
    have hrad : Rq true R + δ ≤ R' + 1 := by
      rw [Rq, hR'def, hδdef]; simp; linarith [hPmem.2]
    refine pkg true b (Rq true R) δ (Rq true R + δ + 1) K0 (max K0 (K0 / δ))
      hδ (by linarith) hK0 (le_max_left _ _) (le_max_right _ _) Gb ?_ ?_ ?_ ?_
    · exact hGbd.differentiableOn
    · intro ξ h0 h1
      exact hGbt (ξ : ℂ)
    · intro z hz
      obtain ⟨G', hG't, hG'b⟩ := (hfl b hb).1 z (by linarith)
      have hGG : G' = Gb z := tendsto_nhds_unique hG't (hGbt z)
      rw [hGG] at hG'b
      exact hG'b
    · intro ξ h0 h1
      obtain ⟨G', hG't, hG'b, -⟩ := (hfl b hb).2 ξ h0 (by linarith)
      have hGG : G' = Gb ξ := tendsto_nhds_unique hG't (hGbt (ξ : ℂ))
      rw [hGG] at hG'b
      exact hG'b

end

end KcSatheShift

end
