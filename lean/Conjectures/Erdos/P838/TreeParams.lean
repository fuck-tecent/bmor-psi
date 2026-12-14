import Conjectures.Erdos.P838.PosetDense
import Conjectures.Erdos.P838.TreeLaw
import Conjectures.Erdos.P838.TransferData
import Conjectures.Erdos.P838.BandSummary
import Conjectures.Erdos.P838.SelectDeviation

noncomputable section
open Finset
open scoped Classical
namespace Erdos838.Tree

def varianceCoeff (p η L : ℝ) := 4 * (L / (η/4) + 1) * p / (p * (η/4))^2

def leak (p η L : ℝ) := 2 * Real.exp (-6*η + 2*p*L)

def risk (p η L : ℝ) (m T : ℕ) (u : ℝ) :=
  2 * p^2 * (2 * m * T * u + 2 * m / u) +
    (2 * (m : ℝ) * T + 1)^2 * ((m : ℝ)^2 * leak p η L)

def sparseK (q : ℕ) := ((q+1)*(24*(q+1))+1)^2

def initTime (L τ : ℝ) (m q H : ℕ) : ℝ :=
  (m : ℝ)^2 + 4/τ * L + 16 * Real.sqrt τ * q * H

def initExtra (L τ κ : ℝ) (m q H : ℕ) : ℝ :=
  (m : ℝ)^2 + κ * L + 16 * Real.sqrt τ * Real.log (sparseK q) * q * H

def initError (p η L τ κ : ℝ) (m T q H : ℕ) :=
  initTime L τ m q H / T + 2/η * initExtra L τ κ m q H +
    varianceCoeff p η L * ((q : ℝ) * H)

structure Small (p η L τ κ cap : ℝ) (m T q H : ℕ) (u : ℝ) : Prop where
  pos : 0 < p
  prob : p ≤ 1
  scale : 0 < L
  ep : 0 < η
  el : η ≤ L
  large : Real.log 2 ≤ p*η
  dense : 0 < τ
  tol : 0 < κ
  grid : 2 ≤ m
  steps : 0 < T
  young : 0 < u
  cap0 : 0 ≤ cap
  budget : p * (cap * (q * cap)) / (p*η*L)^2 ≤ 1/8
  error : initError p η L τ κ m T q H ≤ 1/4
  loss : T * risk p η L m T u ≤ Real.exp (-2*p*η)/8

def DenseScales (H m : ℕ) (τ κ : ℝ) : Prop :=
  ∀ (X : State) (u v : Pt → ℝ), Set.InjOn u (X.s : Set Pt) → Set.InjOn v (X.s : Set Pt) →
    (∀ C ∈ Poset.chains X.s (Poset.reversal u v), C.card ≤ H) →
    (∀ i ∈ X.s, X.μ i ≤ 1 / (m : ℝ)^2) →
    τ ≤ Poset.comparableProb X.s (Poset.reversal u v) X.μ →
    ∃ k : ℕ, 0 < k ∧ k ≤ m ∧
      ∃ D : Poset.DenseTest X.s X.μ u v k,
        τ/4 ≤ D.cellCost ∧ D.supplementEntropy H ≤ κ * D.cellCost

def FiniteSampling : Prop :=
  ∀ {P S : Finset Pt} {step ell w L p η τ κ u : ℝ} {m T : ℕ}
    (_d : BandData P S step ell w)
    (h : Small p η L τ κ (step + 4 * w) m T (bandCount P step)
      (bandHeightBound step ell w) u),
    lnN S.card ≤ L → DenseScales (bandHeightBound step ell w) m τ κ →
    ∃ (B : Finset ℕ), B ⊆ range (bandCount P step) ∧
      ∃ Y ⊆ S, Y.Nonempty ∧
        p * lnN S.card - 4 * p * η ≤ lnN Y.card ∧
        lnN Y.card ≤ 2 * p * L ∧
        Admissible (selectedBandRules P step B p η h.pos h.ep) Y ∧
        (∑ r ∈ B, bandBudget P step w r) ≤
          p * (∑ r ∈ range (bandCount P step), bandBudget P step w r) + p * η * L

end Erdos838.Tree
