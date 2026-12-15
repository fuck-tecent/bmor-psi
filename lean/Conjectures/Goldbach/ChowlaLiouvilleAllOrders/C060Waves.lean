import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C059Direct

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Waves.Detection
/-! # The two independent inputs to ordinary Chowla -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Sieve

theorem MarkedDecay.tests {A : Source} (h : MarkedDecay A) (u : Cut) :
    Sieve.MarkedTests u (fun U => U ∈ A.tests) := h.maximal u

/-- The interval inverse theorem with the harmonic estimate for each fixed witness class. -/
def Detectors : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ δ : ℝ, 0 < δ →
    ∃ (κ : ℝ) (A : Source), 0 < κ ∧
      (∀ᶠ P : ℕ in atTop, InverseOn j P δ κ (fun U => U ∈ A.tests)) ∧ MarkedDecay A

theorem Detectors.waveDetection (hd : Detectors) (u : Cut) (j : ℕ) (hj : 2 ≤ j) :
    Sieve.WaveDetection u j := by
  refine Sieve.waveDetection_of_inverse fun δ hδ => ?_
  obtain ⟨κ,A,hκ,hinv,hm⟩ := hd j hj δ hδ
  exact ⟨κ, (fun U => U ∈ A.tests), hκ, ⟨_,A.zero⟩, fun _ h => A.bound h,hinv,hm.tests u⟩

theorem shifted (hr : ∀ u : Cut, Recovery u) (hd : Detectors) : ShiftChowla :=
  shifted_of_recovery_waves hr hd.waveDetection

end Chowla.Wave
end
end

-- Chowla.Waves.Conclusion
/-! # Ordinary Chowla from the nilsequence estimates -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Sieve Ladder

/-- A single class is used for the inverse theorem, the change of length
and both parts of the unweighted argument. Its parameters can depend on
the order and correlation threshold, independently of the word length. -/
structure Controls (A : Source) : Prop where
  net : Gram.PolyNet A.system
  auxiliary : SmallApprox A.system
  ladder : ∃ (c : ℝ) (N : ℕ), 0 < c ∧ c < 1 ∧
    Early A.system c N ∧ TerminalSupply A.system c

theorem Controls.decay {A : Source} (ha : Controls A) (hθ : Theta) :
    MarkedDecay A := by
  obtain ⟨c,N,hc,hc',he,ht⟩ := ha.ladder
  exact marked_of_plain (plain_of_local (local_of_ladder hc hc' he ht))
    (change hθ ha.net ha.auxiliary)

def Estimates : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ δ : ℝ, 0 < δ →
    ∃ (κ : ℝ) (A : Source), 0 < κ ∧
      (∀ᶠ H : ℕ in atTop, InverseOn j H δ κ (fun U => U ∈ A.tests)) ∧ Controls A

theorem of_estimates (hθ : Theta) (he : Estimates) : ShiftChowla := by
  refine shifted Prefix.ordinary_recovery ?_
  intro j hj δ hδ
  obtain ⟨κ,A,hκ,hi,ha⟩ := he j hj δ hδ
  exact ⟨κ,A,hκ,hi,ha.decay hθ⟩

end Chowla.Wave
end
end

-- Chowla.Waves.Analytic
/-! # Two quantitative estimates for a fixed class of polynomial orbits -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Ladder Sieve

/-- A single exponent works throughout the change-of-length argument. -/
theorem controls {s : ℕ} {A : Source} (hθ : Theta) (hn : Direct.SourceBounds s A)
    (ha : SmallApprox A.system)
    (hl : ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → Raise.LargeApprox A.system c)
    (hm : Marked A.system) : Controls A := by
  obtain ⟨t,ht,h⟩ := hl
  let c := min t (1/2)
  have hc : 0 < c := lt_min ht (by norm_num)
  have hc' : c < 1 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  have hv : Raise.LargeApprox A.system c := h c hc (min_le_left ..)
  obtain ⟨m,he⟩ := early hθ hn.waveNets hv hc hc'
  exact ⟨hn.gram,ha,c,m,hc,hc',he,terminal_supply hθ hn.waveNets hv hm hc hc'⟩

/-- Concrete bounds needed from one roster, with the inverse family G
also allowed to range over the higher orders of the witnesses. -/
structure Ready (s : ℕ) (A : Source) (G : Minimax.TestFamily) : Prop where
  source : Direct.SourceBounds s A
  small : Minimax.SmallLift A.system G
  large : Minimax.LargeLift A.system G
  terminal : Ladder.Marked A.system

theorem Ready.controls {s : ℕ} {A : Source} {G : Minimax.TestFamily}
    (h : Ready s A G) (hs : 1 ≤ s) (hθ : Theta) (hi : Minimax.InverseFamily G)
    (hm : ∀ k : ℕ, ∀ {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ f, G k q f → G k r f) :
    Controls A := by
  obtain ⟨h₁,h₂⟩ := Minimax.approximations hs h.source hi hm h.small h.large
  exact Wave.controls hθ h.source h₁ h₂ h.terminal

theorem ordinary {G : Minimax.TestFamily} (hθ : Theta) (hi : Minimax.InverseFamily G)
    (hm : ∀ k : ℕ, ∀ {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ f, G k q f → G k r f)
    (hs : ∀ s : ℕ, 1 ≤ s → ∀ δ : ℝ, 0 < δ →
      ∃ (A : Source) (κ : ℝ), 0 < κ ∧
      (∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ κ (fun u => u ∈ A.tests)) ∧
      Ready s A G) : ShiftChowla := by
  refine of_estimates hθ ?_
  intro j hj δ hδ
  obtain _|s := j
  · omega

  have hpos : 1 ≤ s := by omega
  obtain ⟨A,κ,hκ,hInv,hb⟩ := hs s hpos δ hδ
  exact ⟨κ,A,hκ,(eventually_gt_atTop 0).mono hInv,hb.controls hpos hθ hi hm⟩

end Chowla.Wave
end
end
