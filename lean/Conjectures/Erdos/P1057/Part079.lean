import Conjectures.Erdos.P1057.Part078

universe u uA uE uF uG uJ uK uP uX uY v w z

section
open scoped Topology BigOperators Classical
section
open Finset
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_fourier_word_norm_le
    (normFn : (PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℂ) → ℝ)
    (hnorm : ∀ f, 0 ≤ normFn f)
    (S : (PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℂ) → Prop)
    {decay excess visit : ℝ} (hdecay : 0 < decay) (hexcess : decay ≤ excess) (hvisit : 0 ≤ visit) :
    let row := physicalRootFourierRow groups e patterns C hC k V q ζ K θ β retention ρ hPs hPb hdis
      code encode ν
    let bad := physicalSelectedAffectedEdges (fun _ : Fin M => J + ell) B (n + 1) code
    (∀ j : Fin (n + 1), ∀ f, S f → S (row none (row (some (.inr j)) (row none f)))) →
    (∀ j : Fin (n + 2), ∀ f, S f → S (row (some (.inl j)) f)) →
    (∀ j : Fin (n + 1), ∀ f, S f →
      normFn (row none (row (some (.inr j)) (row none f))) ≤
        (if j ∈ bad then excess else decay) * normFn f) →
    (∀ j : Fin (n + 2), ∀ f, S f → normFn (row (some (.inl j)) f) ≤ visit * normFn f) →
    ∀ f, S f →
      S (finiteOperatorListAction row
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) f) ∧
      normFn (finiteOperatorListAction row
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) f) ≤
        (visit ^ (n + 2) * decay ^ (n + 1) * (excess / decay) ^ (2 * birthForestRank code)) * normFn f := by
  intro row bad hEpres hGpres hE hG f hf
  exact selected_word_low_rank_norm_le normFn hnorm S row bad (birthForestRank code)
    hdecay hexcess hvisit (physical_selected_affected_edges_card _ _ _ code)
    hEpres hGpres hE hG f hf
end Root
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
variable [∀ g (p : P (e.symm g).val), NeZero p.val]
variable [∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val]
  (hVs : ∀ s : ↥groupsᶜ, 0 < V s.val)
  (v vmax : ℝ)
  (hμ : ∀ g p, 0 < β g p / V (e.symm g).val)
  (hmass : ∀ g, ∑ p, β g p / V (e.symm g).val ≤ 2)
  (hρ : 0 < ρ) (hV : ∀ g : Fin M, 0 ≤ V (e.symm g).val)
  (hVmax : ∀ g : Fin M, V (e.symm g).val ≤ vmax) (hv : 0 < v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hVs hμ hmass hρ hV hVmax hv in
theorem physical_root_fourier_evolution_norm_le
    (hret0 : ∀ j, 0 ≤ retention j) (hret1 : ∀ j, retention j ≤ 1)
    (hD : ∀ j, retention j / ρ ^ 2 + ((1 - retention j) / ρ) / v ≤ 1)
    (hbirth : ∀ j (g : Fin M),
      retention j / ρ ^ 2 + ((1 - retention j) * V (e.symm g).val / ρ) / v ≤ 1)
    {decay excess : ℝ} (hdecay : 0 < decay) (hexcess : decay ≤ excess) :
    let row := physicalRootFourierRow groups e patterns C hC k V q ζ K θ β retention ρ hPs hPb hdis
      code encode ν
    let w : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℝ := physicalSmallBigMeasure (fun s : ↥groupsᶜ => V s.val)
      (productMemoryWeight (fun g p => β g p / V (e.symm g).val)
        (fun g => unrestrictedResidueWeight (fun p => β g p / V (e.symm g).val)))
    let symmetric := fun f : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℂ =>
      ∀ s, ProductMemorySymmetric (fun x => f (s, x))
    (∀ j : Fin (n + 1), ∀ f, symmetric f → symmetric (row none (row (some (.inr j)) (row none f)))) →
    (∀ j : Fin (n + 1), ∀ f, symmetric f →
      cleanActiveNorm w (row none (row (some (.inr j)) (row none f))) ≤
        (if j ∈ physicalSelectedAffectedEdges (fun _ : Fin M => J + ell) B (n + 1) code
          then excess else decay) * cleanActiveNorm w f) →
    ∀ f, symmetric f →
      symmetric (finiteOperatorListAction row
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) f) ∧
      cleanActiveNorm w (finiteOperatorListAction row
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) f) ≤
        (Real.sqrt (physicalGhostUniformEnergyBound ρ vmax v ^ M) ^ (n + 2) *
          decay ^ (n + 1) * (excess / decay) ^ (2 * birthForestRank code)) * cleanActiveNorm w f := by
  intro row w symmetric hEpres hE f hf
  exact physical_root_fourier_word_norm_le groups e patterns C hC k V q ζ K θ β retention ρ
    hPs hPb hdis code encode ν (cleanActiveNorm w) (fun _ => Real.sqrt_nonneg _) symmetric
    hdecay hexcess (Real.sqrt_nonneg _)
    hEpres
    (fun j u hu => physical_root_fourier_ghost_row_symmetric groups e patterns C hC k V q ζ K θ β retention ρ
      hPs hPb hdis code encode ν j u hu)
    hE
    (fun j u hu => physical_root_fourier_ghost_row_norm_le groups e patterns C hC k V q ζ K θ β retention ρ
      hPs hPb hdis code encode ν hVs v vmax hμ hmass hρ hV hVmax hv j (hret0 j) (hret1 j) (hD j)
      (hbirth j) u hu) f hf
end Root
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
variable [∀ g (p : P (e.symm g).val), NeZero p.val]
variable [∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val]
  (hVs : ∀ s : ↥groupsᶜ, 0 < V s.val)
  (v vmax : ℝ)
  (hμ : ∀ g p, 0 < β g p / V (e.symm g).val)
  (hmass : ∀ g, ∑ p, β g p / V (e.symm g).val ≤ 2)
  (hρ : 0 < ρ) (hV : ∀ g : Fin M, 0 ≤ V (e.symm g).val)
  (hVmax : ∀ g : Fin M, V (e.symm g).val ≤ vmax) (hv : 0 < v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hVs hμ hmass hρ hV hVmax hv in
theorem physical_root_fourier_low_rank_readout_le
    (hMass : ∀ s : ↥groupsᶜ, ∑ p ∈ P s.val, 1 / (p : ℝ) = V s.val)
    (hret0 : ∀ j, 0 ≤ retention j) (hret1 : ∀ j, retention j ≤ 1)
    (hD : ∀ j, retention j / ρ ^ 2 + ((1 - retention j) / ρ) / v ≤ 1)
    (hbirth : ∀ j (g : Fin M),
      retention j / ρ ^ 2 + ((1 - retention j) * V (e.symm g).val / ρ) / v ≤ 1)
    {decay excess : ℝ} (hdecay : 0 < decay) (hexcess : decay ≤ excess) :
    let row := physicalRootFourierRow groups e patterns C hC k V q ζ K θ β retention ρ hPs hPb hdis
      code encode ν
    let w : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℝ := physicalSmallBigMeasure (fun s : ↥groupsᶜ => V s.val)
      (productMemoryWeight (fun g p => β g p / V (e.symm g).val)
        (fun g => unrestrictedResidueWeight (fun p => β g p / V (e.symm g).val)))
    let symmetric := fun f : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℂ =>
      ∀ s, ProductMemorySymmetric (fun x => f (s, x))
    (∀ j : Fin (n + 1), ∀ f, symmetric f → symmetric (row none (row (some (.inr j)) (row none f)))) →
    (∀ j : Fin (n + 1), ∀ f, symmetric f →
      cleanActiveNorm w (row none (row (some (.inr j)) (row none f))) ≤
        (if j ∈ physicalSelectedAffectedEdges (fun _ : Fin M => J + ell) B (n + 1) code
          then excess else decay) * cleanActiveNorm w f) →
    ‖physicalRootFourierReadout groups e patterns C hC k V q ζ K θ β retention ρ
      hPs hPb hdis code encode ν‖ ≤
        (Real.sqrt (physicalGhostUniformEnergyBound ρ vmax v ^ M) ^ (n + 2) *
          decay ^ (n + 1) * (excess / decay) ^ (2 * birthForestRank code)) *
          ∏ g, (∑ p, β g p / V (e.symm g).val) ^ (J + ell) := by
  intro row w symmetric hEpres hE
  have hEv := physical_root_fourier_evolution_norm_le groups e patterns C hC k V q ζ K θ β retention ρ
    hPs hPb hdis code encode ν hVs v vmax hμ hmass hρ hV hVmax hv
    hret0 hret1 hD hbirth hdecay hexcess hEpres hE
    (fun s => fullMemoryVacuum s.2) (fun _ => fullMemoryVacuum_symmetric)
  apply physical_root_fourier_readout_norm_le groups e patterns C hC k V q ζ K θ β retention ρ
    hPs hPb hdis code encode ν hVs hMass (fun g p => (hμ g p).le)
  · exact mul_nonneg
      (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (pow_nonneg hdecay.le _))
      (pow_nonneg (div_nonneg (hdecay.le.trans hexcess) hdecay.le) _)
  · exact hEv.2
end Root
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
variable [∀ g (p : P (e.symm g).val), NeZero p.val]
variable [∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val]
  (hVs : ∀ s : ↥groupsᶜ, 0 < V s.val)
  (v vmax : ℝ)
  (hμ : ∀ g p, 0 < β g p / V (e.symm g).val)
  (hmass : ∀ g, ∑ p, β g p / V (e.symm g).val ≤ 2)
  (hρ : 0 < ρ) (hV : ∀ g : Fin M, 0 ≤ V (e.symm g).val)
  (hVmax : ∀ g : Fin M, V (e.symm g).val ≤ vmax) (hv : 0 < v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hVs hμ hmass hρ hV hVmax hv in
theorem physical_root_low_rank_forest_contribution_le
    (hinj : Function.Injective encode)
    (hMass : ∀ s : ↥groupsᶜ, ∑ p ∈ P s.val, 1 / (p : ℝ) = V s.val)
    (hret0 : ∀ j, 0 ≤ retention j) (hret1 : ∀ j, retention j ≤ 1)
    (hD : ∀ j, retention j / ρ ^ 2 + ((1 - retention j) / ρ) / v ≤ 1)
    (hbirth : ∀ j (g : Fin M),
      retention j / ρ ^ 2 + ((1 - retention j) * V (e.symm g).val / ρ) / v ≤ 1)
    {decay excess : ℝ} (hdecay : 0 < decay) (hexcess : decay ≤ excess) :
    let row := physicalRootFourierRow groups e patterns C hC k V q ζ K θ β retention ρ hPs hPb hdis
      code encode
    let w : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℝ := physicalSmallBigMeasure (fun s : ↥groupsᶜ => V s.val)
      (productMemoryWeight (fun g p => β g p / V (e.symm g).val)
        (fun g => unrestrictedResidueWeight (fun p => β g p / V (e.symm g).val)))
    let symmetric := fun f : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℂ =>
      ∀ s, ProductMemorySymmetric (fun x => f (s, x))
    (∀ ν, ∀ j : Fin (n + 1), ∀ f, symmetric f → symmetric (row ν none (row ν (some (.inr j)) (row ν none f)))) →
    (∀ ν, ∀ j : Fin (n + 1), ∀ f, symmetric f →
      cleanActiveNorm w (row ν none (row ν (some (.inr j)) (row ν none f))) ≤
        (if j ∈ physicalSelectedAffectedEdges (fun _ : Fin M => J + ell) B (n + 1) code
          then excess else decay) * cleanActiveNorm w f) →
    ‖physicalRootForestContribution groups e patterns C hC k V q ζ K θ β retention ρ code‖ ≤
        (Real.sqrt (physicalGhostUniformEnergyBound ρ vmax v ^ M) ^ (n + 2) *
          decay ^ (n + 1) * (excess / decay) ^ (2 * birthForestRank code)) *
          ∏ g, (∑ p, β g p / V (e.symm g).val) ^ (J + ell) := by
  intro row w symmetric hEpres hE
  apply physical_root_forest_contribution_norm_le groups e patterns C hC k V q ζ K θ β retention ρ
    hPs hPb hdis code encode hinj
  intro ν
  exact physical_root_fourier_low_rank_readout_le groups e patterns C hC k V q ζ K θ β retention ρ
    hPs hPb hdis code encode ν hVs v vmax hμ hmass hρ hV hVmax hv
    hMass hret0 hret1 hD hbirth hdecay hexcess (hEpres ν) (hE ν)
end Root
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_low_rank_cost_power_le
    {L visit mass H G Ca Cv : ℝ} (N r : ℕ)
    (hL : 0 < L) (hvisit : 0 ≤ visit) (hv : visit ≤ L ^ Cv)
    (hmass : 0 ≤ mass) (hM : mass ≤ H) :
    (visit ^ (N + 1) * (L ^ (-G)) ^ N *
      (L ^ Ca / L ^ (-G)) ^ (2 * r)) * mass ≤
        H * L ^ ((-G + Cv) * N + Cv + 2 * r * (G + Ca)) := by
  have hq : 0 ≤ (L ^ (-G)) ^ N := pow_nonneg (Real.rpow_pos_of_pos hL _).le _
  have ha : 0 ≤ (L ^ Ca / L ^ (-G)) ^ (2 * r) :=
    pow_nonneg (div_nonneg (Real.rpow_pos_of_pos hL _).le
      (Real.rpow_pos_of_pos hL _).le) _
  have hc : visit ^ (N + 1) * (L ^ (-G)) ^ N * (L ^ Ca / L ^ (-G)) ^ (2 * r) ≤
      (L ^ Cv) ^ (N + 1) * (L ^ (-G)) ^ N * (L ^ Ca / L ^ (-G)) ^ (2 * r) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hvisit hv _) hq) ha
  have hp (a : ℝ) (k : ℕ) : (L ^ a) ^ k = L ^ (a * k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
  calc
    _ ≤ ((L ^ Cv) ^ (N + 1) * (L ^ (-G)) ^ N *
        (L ^ Ca / L ^ (-G)) ^ (2 * r)) * H :=
      mul_le_mul hc hM hmass
        (mul_nonneg (mul_nonneg (pow_nonneg (Real.rpow_pos_of_pos hL _).le _) hq) ha)
    _ = L ^ (Cv * (N + 1 : ℕ) + (-G) * N + (Ca - (-G)) * (2 * r : ℕ)) * H := by
      rw [← Real.rpow_sub hL, hp, hp, hp, ← Real.rpow_add hL, ← Real.rpow_add hL]
    _ = _ := by
      rw [mul_comm]
      congr 2
      push_cast
      ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
variable [∀ g (p : P (e.symm g).val), NeZero p.val]
variable [∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val]
  (hVs : ∀ s : ↥groupsᶜ, 0 < V s.val)
  (v vmax : ℝ)
  (hμ : ∀ g p, 0 < β g p / V (e.symm g).val)
  (hmass : ∀ g, ∑ p, β g p / V (e.symm g).val ≤ 2)
  (hρ : 0 < ρ) (hV : ∀ g : Fin M, 0 ≤ V (e.symm g).val)
  (hVmax : ∀ g : Fin M, V (e.symm g).val ≤ vmax) (hv : 0 < v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hVs hμ hmass hρ hV hVmax hv in
theorem physical_root_low_rank_forest_contribution_power_le
    (hinj : Function.Injective encode)
    (hMass : ∀ s : ↥groupsᶜ, ∑ p ∈ P s.val, 1 / (p : ℝ) = V s.val)
    (hret0 : ∀ j, 0 ≤ retention j) (hret1 : ∀ j, retention j ≤ 1)
    (hD : ∀ j, retention j / ρ ^ 2 + ((1 - retention j) / ρ) / v ≤ 1)
    (hbirth : ∀ j (g : Fin M),
      retention j / ρ ^ 2 + ((1 - retention j) * V (e.symm g).val / ρ) / v ≤ 1)
    {L G Ca Cv H decay excess : ℝ} (hL : 1 ≤ L) (hexponent : 0 ≤ G + Ca)
    (hdecay : decay ≤ L ^ (-G)) (hexcess : excess ≤ L ^ Ca)
    (hvisit : Real.sqrt (physicalGhostUniformEnergyBound ρ vmax v ^ M) ≤ L ^ Cv)
    (hinitial : (∏ g, (∑ p, β g p / V (e.symm g).val) ^ (J + ell)) ≤ H) :
    let row := physicalRootFourierRow groups e patterns C hC k V q ζ K θ β retention ρ hPs hPb hdis
      code encode
    let w : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℝ :=
      physicalSmallBigMeasure (fun s : ↥groupsᶜ => V s.val)
        (productMemoryWeight (fun g p => β g p / V (e.symm g).val)
          (fun g => unrestrictedResidueWeight (fun p => β g p / V (e.symm g).val)))
    let symmetric := fun f : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℂ =>
      ∀ s, ProductMemorySymmetric (fun x => f (s, x))
    (∀ ν, ∀ j : Fin (n + 1), ∀ f, symmetric f →
      symmetric (row ν none (row ν (some (.inr j)) (row ν none f)))) →
    (∀ ν, ∀ j : Fin (n + 1), ∀ f, symmetric f →
      cleanActiveNorm w (row ν none (row ν (some (.inr j)) (row ν none f))) ≤
        (if j ∈ physicalSelectedAffectedEdges (fun _ : Fin M => J + ell) B (n + 1) code
          then excess else decay) * cleanActiveNorm w f) →
    ‖physicalRootForestContribution groups e patterns C hC k V q ζ K θ β retention ρ code‖ ≤
      H * L ^ ((-G + Cv) * ((n + 1 : ℕ) : ℝ) + Cv + 2 * birthForestRank code * (G + Ca)) := by
  intro row w symmetric hEpres hE
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have horder : L ^ (-G) ≤ L ^ Ca :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hword := physical_root_low_rank_forest_contribution_le groups e patterns C hC k V q ζ K θ
    β retention ρ hPs hPb hdis code encode hVs v vmax hμ hmass hρ hV hVmax hv hinj
    hMass hret0 hret1 hD hbirth (Real.rpow_pos_of_pos hL0 (-G)) horder hEpres
    (fun ν j f hf => (hE ν j f hf).trans (mul_le_mul_of_nonneg_right (by
      by_cases hj : j ∈ physicalSelectedAffectedEdges (fun _ : Fin M => J + ell) B (n + 1) code
      · simpa only [if_pos hj] using hexcess
      · simpa only [if_neg hj] using hdecay) (Real.sqrt_nonneg _)))
  have hm0 : 0 ≤ ∏ g, (∑ p, β g p / V (e.symm g).val) ^ (J + ell) :=
    prod_nonneg (fun g _ => pow_nonneg (sum_nonneg (fun p _ => (hμ g p).le)) _)
  exact hword.trans (root_low_rank_cost_power_le (n + 1) (birthForestRank code)
    hL0 (Real.sqrt_nonneg _) hvisit hm0 hinitial)
end Root
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_physical_root_residue_of_edge_costs
    {budget E G Cv Ca Ch : ℝ}
    (hbudget : 0 ≤ budget) (hE : 0 ≤ E)
    (hD : 0 ≤ G + Ca + 6) (hgain : E + 1 + Cv + 2 ≤ G) :
    ∀ᶠ L : ℝ in atTop,
    ∀ (I : Type) (N M J ell n b B : ℕ) (P : Fin N → Finset ℕ)
      [∀ z : PhysicalPrime P, NeZero z.2.val]
      (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
      (V : Fin N → ℝ) (patterns : Finset I)
      (C : I → Fin N → Finset (Fin J))
      (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
      (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
      (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
        PhysicalAuxLabels P (C i) → ℂ)
      (_hV : ∀ g, 0 < V g) (hP : ∀ g p, p ∈ P g → Nat.Prime p)
      (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
      (_hk : ∀ time < n + 1, ∀ i ∈ patterns, ∀ g p, p ∈ P g → ¬ (p : ℤ) ∣ k time i)
      (baseline : PhysicalPrime P → ℝ)
      (_hb : ∀ p : PhysicalPrime P, p.1 ∈ groups →
        baseline p = 1 - (∑ j ∈ range (n + 2), (1 - physicalEndpointSchedule q (n + 1) j)) / p.2.val)
      (_hB : (physicalPrimeGroups P groups).card ≤ B)
      (ρ : ℝ) (_hρ : ρ ≠ 0)
      (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
      (_hinj : Function.Injective encode),
      let beta := fun p : PhysicalPrime P => ((p.2.val : ℝ) * baseline p)⁻¹
      let m := Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) b
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))
      let F := fun (θ : ℝ) (code : BirthForestCode m) =>
        physicalRootForestContribution groups e patterns C hC k V q ζ K θ
          (fun (g : Fin M) (p : P (e.symm g).val) => beta ⟨(e.symm g).val, p⟩)
          (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ code
      let err := L ^ (-((E + 1) * ((n + 1 : ℕ) : ℝ)))
      0 ≤ q → q ≤ 1 →
      (∀ p : PhysicalPrime P, p.1 ∈ groups → 2 * (n + 2) ≤ p.2.val) →
      L ^ (1/2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) → (m : ℝ) ≤ L ^ (6 : ℝ) →
      ∀ H A ε : ℝ,
        0 ≤ H → H ≤ L ^ Ch → 0 ≤ A →
        A ≤ L ^ (budget * (((n + 1 : ℕ) : ℝ) + 1)) →
        0 ≤ ε → (m : ℝ) ^ 2 * ε ≤ Real.exp (-(L ^ (1/4 : ℝ))) →
        let cutoff := Nat.ceil (((2 * budget + ((E + 1) + 1) + 1) *
          ((n + 1 : ℕ) : ℝ) * Real.log L) / L ^ (1/4 : ℝ))
        ∀ v vmax decay excess : ℝ,
        (∀ g p, 0 < beta ⟨(e.symm g).val, p⟩ / V (e.symm g).val) →
        (∀ g, ∑ p, beta ⟨(e.symm g).val, p⟩ / V (e.symm g).val ≤ 2) →
        0 < ρ → 0 < v → (∀ g : Fin M, V (e.symm g).val ≤ vmax) →
        (∀ s : ↥groupsᶜ, ∑ p ∈ P s.val, 1 / (p : ℝ) = V s.val) →
        (∀ j : Fin (n + 2), 0 ≤ physicalEndpointSchedule q (n + 1) j.val) →
        (∀ j : Fin (n + 2), physicalEndpointSchedule q (n + 1) j.val ≤ 1) →
        (∀ j : Fin (n + 2), physicalEndpointSchedule q (n + 1) j.val / ρ ^ 2 +
          ((1 - physicalEndpointSchedule q (n + 1) j.val) / ρ) / v ≤ 1) →
        (∀ (j : Fin (n + 2)) (g : Fin M), physicalEndpointSchedule q (n + 1) j.val / ρ ^ 2 +
          ((1 - physicalEndpointSchedule q (n + 1) j.val) * V (e.symm g).val / ρ) / v ≤ 1) →
        0 ≤ G + Ca → decay ≤ L ^ (-G) → excess ≤ L ^ Ca →
        Real.sqrt (physicalGhostUniformEnergyBound ρ vmax v ^ M) ≤ L ^ Cv →
        (∏ g, (∑ p, beta ⟨(e.symm g).val, p⟩ / V (e.symm g).val) ^ (J + ell)) ≤ H →
        let : ∀ g (p : P (e.symm g).val), NeZero p.val :=
          fun g p => inferInstanceAs (NeZero (⟨(e.symm g).val, p⟩ : PhysicalPrime P).2.val)
        let : ∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val :=
          fun z => inferInstanceAs (NeZero (⟨z.1.val, z.2⟩ : PhysicalPrime P).2.val)
        let hPs := fun (s : ↥groupsᶜ) p hp => hP s.val p hp
        let hPb := fun (g : Fin M) p hp => hP (e.symm g).val p hp
        let hcross : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val) :=
          fun s g => hdis (by intro he; exact (e.symm g).property (he ▸ s.property))
        let row := fun θ (code : BirthForestCode m) =>
          physicalRootFourierRow groups e patterns C hC k V q ζ K θ
            (fun (g : Fin M) (p : P (e.symm g).val) => beta ⟨(e.symm g).val, p⟩)
            (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ hPs hPb hcross code encode
        let w := physicalSmallBigMeasure (fun s : ↥groupsᶜ => V s.val)
          (productMemoryWeight (fun g p => beta ⟨(e.symm g).val, p⟩ / V (e.symm g).val)
            (fun g => unrestrictedResidueWeight
              (fun p => beta ⟨(e.symm g).val, p⟩ / V (e.symm g).val)))
        let symmetric := fun f : PhysicalRootMixedState
            (P := P) (J := J) (ell := ell) (B := b) groups e → ℂ =>
          ∀ s, ProductMemorySymmetric (fun x => f (s, x))
        (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ code ν, ∀ j : Fin (n + 1), ∀ f, symmetric f →
          symmetric (row θ code ν none (row θ code ν (some (.inr j)) (row θ code ν none f)))) →
        (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ code ν, ∀ j : Fin (n + 1), ∀ f, symmetric f →
          cleanActiveNorm w (row θ code ν none (row θ code ν (some (.inr j)) (row θ code ν none f))) ≤
            (if j ∈ physicalSelectedAffectedEdges (fun _ : Fin M => J + ell) b (n + 1) code
              then excess else decay) * cleanActiveNorm w f) →
        (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ code, cutoff ≤ birthForestRank code →
          ‖F θ code‖ ≤ A * ε ^ birthForestRank code) →
        (∀ θ ∈ Set.Icc (0 : ℝ) 1,
          ‖physicalRootNormalizedMixedScalar (n := n) (B := B)
              groups e patterns C hC V q ζ k K θ beta ρ hP hdis -
            physicalRootNormalizedMixedScalar (n := n) (B := b)
              groups e patterns C hC V q ζ k K θ beta ρ hP hdis‖ ≤ err) →
        ‖physicalRootResidueModel V patterns C q ζ k K n‖ ≤ 2 * err := by
  filter_upwards [eventually_physical_root_residue_two_regime
    (Ch := Ch) hbudget hE hD hgain, eventually_ge_atTop (1 : ℝ)] with L hmodel hL
  intro I N M J ell n b B P _ groups e V patterns C hC q ζ k K hV hP hdis hk
    baseline hb hB ρ hρ encode hinj beta m F err hq0 hq1 hsize hN hm H A ε
    hH hHb hA hAb hε hεb cutoff v vmax decay excess hμ hmass hρ0 hv hVmax hSmallMass
    hret0 hret1 hDghost hbirth hexponent hdecay hexcess hvisit hinitial
    instBig instSmall hPs hPb hcross row w symmetric hEpres hEdge hhigh hcap
  let : ∀ g (p : P (e.symm g).val), NeZero p.val :=
    fun g p => inferInstanceAs (NeZero (⟨(e.symm g).val, p⟩ : PhysicalPrime P).2.val)
  let : ∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val :=
    fun z => inferInstanceAs (NeZero (⟨z.1.val, z.2⟩ : PhysicalPrime P).2.val)
  apply hmodel I N M J ell n b B P groups e V patterns C hC q ζ k K hV hP hdis hk
    baseline hb hB ρ hρ encode hinj hq0 hq1 hsize hN hm H A ε hH hHb hA hAb hε hεb
    _ hhigh hcap
  intro θ hθ code _
  exact physical_root_low_rank_forest_contribution_power_le groups e patterns C hC k V q ζ K θ
    (fun (g : Fin M) (p : P (e.symm g).val) => beta ⟨(e.symm g).val, p⟩)
    (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ hPs hPb hcross code encode
    (fun s => hV s.val) v vmax hμ hmass hρ0 (fun g => (hV (e.symm g).val).le) hVmax hv
    hinj hSmallMass hret0 hret1 hDghost hbirth hL hexponent hdecay hexcess hvisit hinitial
    (hEpres θ hθ code) (hEdge θ hθ code)
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_physical_root_residue_of_edge_costs_and_cap
    {budget E G Cv Ca Ch q vs ρ v vmin vmax CG PG HG : ℝ}
    (hbudget : 0 ≤ budget) (hE : 0 ≤ E)
    (hD : 0 ≤ G + Ca + 6) (hgain : E + 1 + Cv + 2 ≤ G)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v) (hvmin : 0 < vmin)
    (hCG : 0 ≤ CG) (hPG : 0 ≤ PG) (hHG : 0 ≤ HG) (J ell T : ℕ) :
    ∀ᶠ L : ℝ in atTop,
    let n := 2 * Nat.ceil (L ^ (13/25 : ℝ)) - 1
    ∀ (I : Type) (N M b B : ℕ) (P : Fin N → Finset ℕ)
      [∀ z : PhysicalPrime P, NeZero z.2.val]
      (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
      (V : Fin N → ℝ) (patterns : Finset I)
      (C : I → Fin N → Finset (Fin J))
      (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
      (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
      (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
        PhysicalAuxLabels P (C i) → ℂ)
      (_hV : ∀ g, 0 < V g) (hP : ∀ g p, p ∈ P g → Nat.Prime p)
      (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
      (_hk : ∀ time < n + 1, ∀ i ∈ patterns, ∀ g p, p ∈ P g → ¬ (p : ℤ) ∣ k time i)
      (baseline : PhysicalPrime P → ℝ)
      (_hb : ∀ p : PhysicalPrime P, p.1 ∈ groups →
        baseline p = 1 - (∑ j ∈ range (n + 2), (1 - physicalEndpointSchedule q (n + 1) j)) / p.2.val)
      (_hB : (physicalPrimeGroups P groups).card ≤ B)
      (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
      (_hinj : Function.Injective encode),
      let beta := fun p : PhysicalPrime P => ((p.2.val : ℝ) * baseline p)⁻¹
      let m := Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) b
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))
      let F := fun (θ : ℝ) (code : BirthForestCode m) =>
        physicalRootForestContribution groups e patterns C hC k V q ζ K θ
          (fun (g : Fin M) (p : P (e.symm g).val) => beta ⟨(e.symm g).val, p⟩)
          (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ code
      let err := L ^ (-((E + 1) * ((n + 1 : ℕ) : ℝ)))
      (∀ p : PhysicalPrime P, p.1 ∈ groups → 2 * (n + 2) ≤ p.2.val) →
      L ^ (1/2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) → (m : ℝ) ≤ L ^ (6 : ℝ) →
      ∀ H A ε : ℝ,
        0 ≤ H → H ≤ L ^ Ch → 0 ≤ A →
        A ≤ L ^ (budget * (((n + 1 : ℕ) : ℝ) + 1)) →
        0 ≤ ε → (m : ℝ) ^ 2 * ε ≤ Real.exp (-(L ^ (1/4 : ℝ))) →
        let cutoff := Nat.ceil (((2 * budget + ((E + 1) + 1) + 1) *
          ((n + 1 : ℕ) : ℝ) * Real.log L) / L ^ (1/4 : ℝ))
        ∀ decay excess : ℝ,
        (∀ g p, 0 < beta ⟨(e.symm g).val, p⟩ / V (e.symm g).val) →
        (∀ g, ∑ p, beta ⟨(e.symm g).val, p⟩ / V (e.symm g).val ≤ 2) →
        (∀ g : Fin M, V (e.symm g).val ≤ vmax) →
        (∀ s : ↥groupsᶜ, ∑ p ∈ P s.val, 1 / (p : ℝ) = V s.val) →
        (∀ j : Fin (n + 2), 0 ≤ physicalEndpointSchedule q (n + 1) j.val) →
        (∀ j : Fin (n + 2), physicalEndpointSchedule q (n + 1) j.val ≤ 1) →
        (∀ j : Fin (n + 2), physicalEndpointSchedule q (n + 1) j.val / ρ ^ 2 +
          ((1 - physicalEndpointSchedule q (n + 1) j.val) / ρ) / v ≤ 1) →
        (∀ (j : Fin (n + 2)) (g : Fin M), physicalEndpointSchedule q (n + 1) j.val / ρ ^ 2 +
          ((1 - physicalEndpointSchedule q (n + 1) j.val) * V (e.symm g).val / ρ) / v ≤ 1) →
        0 ≤ G + Ca → decay ≤ L ^ (-G) → excess ≤ L ^ Ca →
        Real.sqrt (physicalGhostUniformEnergyBound ρ vmax v ^ M) ≤ L ^ Cv →
        (∏ g, (∑ p, beta ⟨(e.symm g).val, p⟩ / V (e.symm g).val) ^ (J + ell)) ≤ H →
        let : ∀ g (p : P (e.symm g).val), NeZero p.val :=
          fun g p => inferInstanceAs (NeZero (⟨(e.symm g).val, p⟩ : PhysicalPrime P).2.val)
        let : ∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val :=
          fun z => inferInstanceAs (NeZero (⟨z.1.val, z.2⟩ : PhysicalPrime P).2.val)
        let hPs := fun (s : ↥groupsᶜ) p hp => hP s.val p hp
        let hPb := fun (g : Fin M) p hp => hP (e.symm g).val p hp
        let hcross : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val) :=
          fun s g => hdis (by intro he; exact (e.symm g).property (he ▸ s.property))
        let row := fun θ (code : BirthForestCode m) =>
          physicalRootFourierRow groups e patterns C hC k V q ζ K θ
            (fun (g : Fin M) (p : P (e.symm g).val) => beta ⟨(e.symm g).val, p⟩)
            (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ hPs hPb hcross code encode
        let w := physicalSmallBigMeasure (fun s : ↥groupsᶜ => V s.val)
          (productMemoryWeight (fun g p => beta ⟨(e.symm g).val, p⟩ / V (e.symm g).val)
            (fun g => unrestrictedResidueWeight
              (fun p => beta ⟨(e.symm g).val, p⟩ / V (e.symm g).val)))
        let symmetric := fun f : PhysicalRootMixedState
            (P := P) (J := J) (ell := ell) (B := b) groups e → ℂ =>
          ∀ s, ProductMemorySymmetric (fun x => f (s, x))
        (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ code ν, ∀ j : Fin (n + 1), ∀ f, symmetric f →
          symmetric (row θ code ν none (row θ code ν (some (.inr j)) (row θ code ν none f)))) →
        (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ code ν, ∀ j : Fin (n + 1), ∀ f, symmetric f →
          cleanActiveNorm w (row θ code ν none (row θ code ν (some (.inr j)) (row θ code ν none f))) ≤
            (if j ∈ physicalSelectedAffectedEdges (fun _ : Fin M => J + ell) b (n + 1) code
              then excess else decay) * cleanActiveNorm w f) →
        (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ code, cutoff ≤ birthForestRank code →
          ‖F θ code‖ ≤ A * ε ^ birthForestRank code) →
        L ≤ (b : ℝ) → b ≤ B →
        (Fintype.card ↥groupsᶜ : ℝ) ≤ CG * Real.log L →
        (M : ℝ) ≤ CG * Real.log L → (Fintype.card ↥patterns : ℝ) ≤ L ^ PG →
        (∀ s : ↥groupsᶜ, vs ≤ V s.val) →
        (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
        (∀ g : Fin M, vmin ≤ V (e.symm g).val) →
        (∀ (j : Fin (n + 2)) (g : Fin M), physicalEndpointSchedule q (n + 1) j.val / ρ ^ 2 +
          ((1 - physicalEndpointSchedule q (n + 1) j.val) * (2 * V (e.symm g).val) / ρ) / v ≤ 1) →
        (∀ (i : patterns) (g : Fin M),
          (physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))ᶜ.card ≤ T) →
        ∀ Hkernel : ℝ, 1 ≤ Hkernel → Hkernel ≤ L ^ HG →
        (∀ time < n + 1, ∀ i ∈ patterns, ∀ U W aux, ‖K time i U W aux‖ ≤ Hkernel) →
        ‖physicalRootResidueModel V patterns C q ζ k K n‖ ≤ 2 * err := by
  filter_upwards [eventually_physical_root_residue_of_edge_costs
    (Ch := Ch) hbudget hE hD hgain,
    eventually_original_root_scalar_cap_error (ρ := ρ) (v := v) (vmin := vmin) (vmax := vmax)
      hq0 hq1 hvs hCG hPG hHG (by linarith : 0 ≤ E + 1) J ell T,
    eventually_ge_atTop (1 : ℝ)] with L hmodel hcap hL
  intro n I N M b B P _ groups e V patterns C hC ζ k K hV hP hdis hk
    baseline hb hB encode hinj beta m F err hsize hN hm H A ε
    hH hHb hA hAb hε hεb cutoff decay excess hμ hmass hVmax hSmallMass
    hret0 hret1 hDghost hbirth hexponent hdecay hexcess hvisit hinitial
    instBig instSmall hPs hPb hcross row w symmetric hEpres hEdge hhigh
    hbL hbB hsmallLog hbigLog hpatterns hVs hMass hVmin hCghost hT Hkernel hHkernel hHkernelPow hK
  have hceil : 1 ≤ Nat.ceil (L ^ (13/25 : ℝ)) := by
    have hpow : 1 ≤ L ^ (13/25 : ℝ) := Real.one_le_rpow hL (by norm_num)
    have hh := hpow.trans (Nat.le_ceil (L ^ (13/25 : ℝ)))
    exact_mod_cast hh
  have hn : n + 1 = 2 * Nat.ceil (L ^ (13/25 : ℝ)) := by dsimp only [n]; omega
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hpower : (L ^ (-(E + 1))) ^ (2 * Nat.ceil (L ^ (13/25 : ℝ))) = err := by
    dsimp only [err]
    rw [hn, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 1
    ring
  apply hmodel I N M J ell n b B P groups e V patterns C hC q ζ k K hV hP hdis hk
    baseline hb hB ρ hρ0.ne' encode hinj hq0 hq1.le hsize hN hm H A ε hH hHb hA hAb hε hεb
    v vmax decay excess hμ hmass hρ0 (zero_lt_one.trans hv) hVmax hSmallMass
    hret0 hret1 hDghost hbirth hexponent hdecay hexcess hvisit hinitial
    hEpres hEdge hhigh
  intro θ _
  exact (hcap I N M b B P groups e patterns C hC V ζ k K θ beta hP hdis
    hbL hbB hsmallLog hbigLog hpatterns hVs hV hMass hρ0 hρ1 hv hvmin hVmin hVmax
    hμ hmass hret0 hret1 hDghost hCghost hT Hkernel hHkernel hHkernelPow hK).trans_eq hpower
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_vertex_le_one {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (L : PhysicalMarkLists P J ell)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (r : PhysicalResidues P) :
    physicalResidueVertexWeight L q r ≤ 1 := by
  unfold physicalResidueVertexWeight
  split_ifs
  · exact prod_le_one₀ (fun _ _ => pow_nonneg hq0 _)
      (fun _ _ => pow_le_one₀ hq0 hq1)
  · exact zero_le_one
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_small_completion_row_bound {qmax v : ℝ}
    (hqmax0 : 0 ≤ qmax) (hqmax1 : qmax < 1) (hv : 0 < v) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (G : Type) [Fintype G]
      (P : G → Finset ℕ) (J : ℕ) (V : G → ℝ), (∀ g, v ≤ V g) →
      ∀ (q : ℝ), 0 ≤ q → q ≤ qmax →
      ∀ (r r' : PhysicalResidues P) (L : PhysicalMarkLists P J ell),
      (∑ R : PhysicalMarkLists P J ell,
        if physicalSharedPrefix L = physicalSharedPrefix R then
          physicalCompletionMass V (fun _ => (∅ : Finset (Fin J))) ell *
            (physicalResidueVertexWeight L q r * physicalResidueVertexWeight R q r')
        else 0) ≤ A ^ Fintype.card G := by
  obtain ⟨A, hA, hbound⟩ := exists_small_completion_energy_bound hqmax0 hqmax1 hv ell
  refine ⟨A, hA, ?_⟩
  intro G _ P J V hV q hq0 hqmax r r' L
  let C := physicalCompletionMass V (fun _ => (∅ : Finset (Fin J))) ell
  let d := physicalSharedPrefix L
  let F := (univ : Finset (PhysicalMarkLists P J ell)).filter
    (fun R => physicalResidueMarksValid r' R ∧ physicalSharedPrefix R = d)
  let w := ∏ g, q ^ (physicalResidueOmega P g r' - (J + ell))
  have hC : 0 ≤ C := (physical_completion_mass_pos V _ ell
    (fun g => hv.trans_le (hV g))).le
  have hleft1 : physicalResidueVertexWeight L q r ≤ 1 :=
    physical_small_vertex_le_one L hq0 (hqmax.trans hqmax1.le) r
  have hsum : (∑ R : PhysicalMarkLists P J ell,
        if physicalSharedPrefix L = physicalSharedPrefix R then
          C * (physicalResidueVertexWeight L q r * physicalResidueVertexWeight R q r')
        else 0) = C * physicalResidueVertexWeight L q r * w * (F.card : ℝ) := by
    calc
      _ = ∑ R ∈ F, C * physicalResidueVertexWeight L q r * w := by
        rw [sum_filter]
        apply sum_congr rfl
        intro R _
        simp only [physicalResidueVertexWeight, d, w]
        by_cases hp : physicalSharedPrefix L = physicalSharedPrefix R
        · by_cases hr : physicalResidueMarksValid r' R
          · simp only [hp, hr, if_true, and_self, mul_assoc]
          · simp only [hp, hr, if_true, if_false, false_and, mul_zero]
        · have hp' : ¬physicalSharedPrefix R = physicalSharedPrefix L := Ne.symm hp
          simp only [hp, hp', if_false, and_false]
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  rw [show (∑ R : PhysicalMarkLists P J ell,
        if physicalSharedPrefix L = physicalSharedPrefix R then
          physicalCompletionMass V (fun _ => (∅ : Finset (Fin J))) ell *
            (physicalResidueVertexWeight L q r * physicalResidueVertexWeight R q r')
        else 0) = C * physicalResidueVertexWeight L q r * w * (F.card : ℝ) from hsum]
  by_cases hF : F.Nonempty
  · obtain ⟨R, hR⟩ := hF
    have hvalid : physicalResidueMarksValid r' R := (mem_filter.mp hR).2.1
    have hd : physicalResidueSharedValid r' d := by
      rw [← (mem_filter.mp hR).2.2]
      exact physical_shared_prefix_valid r' ⟨R, hvalid⟩
    have hc : (F.card : ℝ) = ∏ g, ((physicalResidueOmega P g r' - J).descFactorial ell : ℝ) := by
      have hc := physical_residue_shared_filter_card P J ell r' d
      rw [if_pos hd] at hc
      exact_mod_cast hc
    have hw : w ≤ ∏ g, qmax ^ (physicalResidueOmega P g r' - (J + ell)) := by
      apply prod_le_prod₀
      · intro g _
        exact pow_nonneg hq0 _
      · intro g _
        exact pow_le_pow_left₀ hq0 hqmax _
    calc
      _ ≤ C * 1 * (∏ g, qmax ^ (physicalResidueOmega P g r' - (J + ell))) * (F.card : ℝ) := by
        gcongr
      _ = C * (∏ g, qmax ^ (physicalResidueOmega P g r' - (J + ell))) *
          (∏ g, ((physicalResidueOmega P g r' - J).descFactorial ell : ℝ)) := by rw [hc, mul_one]
      _ ≤ _ := hbound G J V hV (fun g => physicalResidueOmega P g r')
        (physical_residue_slots_le_omega P J ell r' ⟨R, hvalid⟩)
  · rw [not_nonempty_iff_eq_empty.mp hF, card_empty, Nat.cast_zero, mul_zero]
    exact pow_nonneg (zero_le_one.trans hA) _
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_small_selected_row_bound {qmax v : ℝ}
    (hqmax0 : 0 ≤ qmax) (hqmax1 : qmax < 1) (hv : 0 < v) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (G : Type) [Fintype G]
      (P : G → Finset ℕ) (J : ℕ) (V : G → ℝ), (∀ g, v ≤ V g) →
      ∀ (q : ℝ), 0 ≤ q → q ≤ qmax →
      ∀ (E : Type) [Fintype E] (r : PhysicalResidues P)
        (r' : E → PhysicalResidues P) (L : PhysicalMarkLists P J ell)
        (selector : E → ℝ), (∀ e, 0 ≤ selector e) →
      (∑ e : E, ∑ R : PhysicalMarkLists P J ell,
        (if physicalSharedPrefix L = physicalSharedPrefix R then
          physicalCompletionMass V (fun _ => (∅ : Finset (Fin J))) ell *
            (physicalResidueVertexWeight L q r * physicalResidueVertexWeight R q (r' e))
        else 0) * selector e) ≤ A ^ Fintype.card G * ∑ e : E, selector e := by
  obtain ⟨A, hA, hrow⟩ := exists_physical_small_completion_row_bound hqmax0 hqmax1 hv ell
  refine ⟨A, hA, ?_⟩
  intro G _ P J V hV q hq0 hqmax E _ r r' L selector hselector
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right
    (hrow G P J V hV q hq0 hqmax r (r' e) L) (hselector e)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_small_big_selected_row_bound {qmax v : ℝ}
    (hqmax0 : 0 ≤ qmax) (hqmax1 : qmax < 1) (hv : 0 < v) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (S X : Type) [Fintype S]
      (Ps : S → Finset ℕ) (J : ℕ) (Vs : S → ℝ), (∀ g, v ≤ Vs g) →
      ∀ (q : ℝ), Real.sqrt q ≤ qmax →
      ∀ (E : PhysicalSharedLists Ps J → X → Type) [∀ d x, Fintype (E d x)]
        (a : PhysicalResidues Ps → ∀ d x, E d x → ℝ) (k : X → ℤ)
        (s : PhysicalSmallBigState Ps J ell X)
        (selector : E (physicalSharedPrefix s.1.2) s.2 → ℝ),
      (∀ e, 0 ≤ selector e) →
      (∑ e : PhysicalSmallBigEvent E s,
        |physicalSmallBigPositiveWeight Vs q E a k s e| * selector e.2) ≤
      A ^ Fintype.card S * ∑ e : E (physicalSharedPrefix s.1.2) s.2,
        |a s.1.1 (physicalSharedPrefix s.1.2) s.2 e| * selector e := by
  obtain ⟨A, hA, hrow⟩ := exists_physical_small_selected_row_bound hqmax0 hqmax1 hv ell
  refine ⟨A, hA, ?_⟩
  intro S X _ Ps J Vs hVs q hq E _ a k s selector hselector
  have hVs0 : ∀ g, 0 < Vs g := fun g => hv.trans_le (hVs g)
  have hC : 0 ≤ physicalCompletionMass Vs (fun _ => (∅ : Finset (Fin J))) ell :=
    (physical_completion_mass_pos Vs _ ell hVs0).le
  have hnonneg (R : PhysicalMarkLists Ps J ell) :
      0 ≤ physicalCompletionMass Vs (fun _ => (∅ : Finset (Fin J))) ell *
        (physicalResidueVertexWeight s.1.2 (Real.sqrt q) s.1.1 *
          physicalResidueVertexWeight R (Real.sqrt q)
            (physicalTranslateResidues s.1.1
              (k s.2 * (physicalSharedProduct (physicalSharedPrefix s.1.2) : ℕ)))) :=
    mul_nonneg hC (mul_nonneg
      (physical_residue_vertex_weight_nonneg _ (Real.sqrt_nonneg q) _)
      (physical_residue_vertex_weight_nonneg _ (Real.sqrt_nonneg q) _))
  have hb := hrow S Ps J Vs hVs (Real.sqrt q) (Real.sqrt_nonneg q) hq
    (E (physicalSharedPrefix s.1.2) s.2) s.1.1
    (fun _ => physicalTranslateResidues s.1.1
      (k s.2 * (physicalSharedProduct (physicalSharedPrefix s.1.2) : ℕ))) s.1.2
    (fun e => |a s.1.1 (physicalSharedPrefix s.1.2) s.2 e| * selector e)
    (fun e => mul_nonneg (abs_nonneg _) (hselector e))
  refine le_trans (le_of_eq ?_) hb
  rw [show (∑ e : PhysicalSmallBigEvent E s,
      |physicalSmallBigPositiveWeight Vs q E a k s e| * selector e.2) =
      ∑ R : PhysicalMarkLists Ps J ell,
        ∑ e : E (physicalSharedPrefix s.1.2) s.2,
          |physicalSmallBigPositiveWeight Vs q E a k s (R, e)| * selector e by
    exact Fintype.sum_prod_type _]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro R _
  unfold physicalSmallBigPositiveWeight
  split_ifs
  · rw [abs_mul, abs_of_nonneg (hnonneg R), mul_assoc]
  · simp only [abs_zero, zero_mul]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_mixed_selected_edge_row_bound {qmax vs : ℝ}
    (hqmax0 : 0 ≤ qmax) (hqmax1 : qmax < 1) (hvs : 0 < vs) (ell : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (S G I V K : Type) [Fintype S] [Fintype G] [DecidableEq G]
      [Fintype I] (Ps : S → Finset ℕ) (P : G → Type) [∀ g, Fintype (P g)]
      (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] (J : ℕ) (M : G → ℕ)
      (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
      (A : I → Type) [∀ i, Fintype (A i)]
      (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
      (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
      (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ)
      (μ : ∀ g, P g → ℝ) (qghost : V → ℝ) (ρ : ℝ) (Vb : G → ℝ)
      (Vs : S → ℝ) (qedge : K → ℝ), (∀ s, vs ≤ Vs s) →
      ∀ (k : K), Real.sqrt (qedge k) ≤ qmax →
      ∀ (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
      (selector : ∀ i a, PhysicalSmallBigFullEvent n (shared i) B
        (fun d c => Δ k i d c a) (fun d c => D k i d c a)
        (physicalSharedPrefix s.1.2) s.2 → ℝ),
      (∀ i a e, 0 ≤ selector i a e) →
      (∑ e : PhysicalMixedWordEdge n shared B A Δ D k s,
        |physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge
          (some (.inr k)) s e| * selector e.1 e.2.1 e.2.2.2) ≤
      C ^ Fintype.card S * ∑ i, ∑ a,
        |ω i (productActiveMemorySplit (shared i) B s.2).1 a| *
        ∑ e : PhysicalSmallBigFullEvent n (shared i) B
          (fun d c => Δ k i d c a) (fun d c => D k i d c a)
          (physicalSharedPrefix s.1.2) s.2,
          |physicalSmallBigFullWeight n (shared i) B
            (fun d c => Δ k i d c a) (fun d c => D k i d c a) μ ρ Vb
            s.1.1 (physicalSharedPrefix s.1.2) s.2 e| * selector i a e := by
  obtain ⟨C, hC, hrow⟩ := exists_physical_small_big_selected_row_bound hqmax0 hqmax1 hvs ell
  refine ⟨C, hC, ?_⟩
  intro S G I V K _ _ _ _ Ps P _ n _ J M shared B A _ Δ D kbig ω μ qghost ρ Vb Vs qedge hVs k hq s selector hselector
  rw [show (∑ e : PhysicalMixedWordEdge n shared B A Δ D k s,
      |physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge
        (some (.inr k)) s e| * selector e.1 e.2.1 e.2.2.2) =
      ∑ i, ∑ a, ∑ e : PhysicalSmallBigEvent
        (PhysicalSmallBigFullEvent n (shared i) B
          (fun d c => Δ k i d c a) (fun d c => D k i d c a)) s,
        |physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge
          (some (.inr k)) s ⟨i,a,e⟩| * selector i a e.2 by
    exact (Fintype.sum_sigma _).trans (sum_congr rfl fun _ _ => Fintype.sum_sigma _)]
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  have hb := hrow S
    (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    Ps J Vs hVs (qedge k) hq
    (PhysicalSmallBigFullEvent n (shared i) B
      (fun d c => Δ k i d c a) (fun d c => D k i d c a))
    (physicalSmallBigFullWeight n (shared i) B
      (fun d c => Δ k i d c a) (fun d c => D k i d c a) μ ρ Vb)
    (fun x => kbig k i (productActiveMemorySplit (shared i) B x).1 a)
    s (selector i a) (hselector i a)
  calc
    _ = |ω i (productActiveMemorySplit (shared i) B s.2).1 a| *
        ∑ e : PhysicalSmallBigEvent (PhysicalSmallBigFullEvent n (shared i) B
          (fun d c => Δ k i d c a) (fun d c => D k i d c a)) s,
          |physicalSmallBigPositiveWeight Vs (qedge k) _
            (physicalSmallBigFullWeight n (shared i) B
              (fun d c => Δ k i d c a) (fun d c => D k i d c a) μ ρ Vb)
            (fun x => kbig k i (productActiveMemorySplit (shared i) B x).1 a) s e| *
            selector i a e.2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      simp only [physicalMixedWordWeight, abs_mul, mul_assoc]
    _ ≤ |ω i (productActiveMemorySplit (shared i) B s.2).1 a| *
        (C ^ Fintype.card S * _) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = _ := by ring
end Bounty
end
section
open scoped Classical
namespace Bounty
section Shape
variable {Z : Type*} {N : ℕ} (M : Fin N → ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedShapeHistoryWrite (s : FullMixedCommonShapeData N)
    (u : Fin s.1) (label : FullMixedShapeLocalAddress s u → Option Z)
    (history : Fin (Fintype.card (FullMixedCommonShapeAddress M s)) → Option Z)
    (i : Fin (Fintype.card (FullMixedCommonShapeAddress M s))) : Option Z :=
  match fullMixedCommonShapeOrder M s i with
  | .inl _ => history i
  | .inr a => if h : a.1 = u then
      label (cast (congrArg (FullMixedShapeLocalAddress s) h) a.2)
    else history i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedShapeHistoryGain (s : FullMixedCommonShapeData N)
    (code : BirthForestCode (Fintype.card (FullMixedCommonShapeAddress M s)))
    (u : Fin s.1) (label : FullMixedShapeLocalAddress s u → Option Z)
    (history : Fin (Fintype.card (FullMixedCommonShapeAddress M s)) → Option Z) : ℝ :=
  if birthForestStageCondition (fullMixedShapeIndexStage M s) u.succ
    (fullMixedShapeHistoryWrite M s u label history) code then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_shape_history_write_heq
    {s t : FullMixedCommonShapeData N} (h : s = t)
    {u : Fin s.1} {v : Fin t.1} (huv : HEq u v)
    {label : FullMixedShapeLocalAddress s u → Option Z}
    {label' : FullMixedShapeLocalAddress t v → Option Z} (hl : HEq label label')
    {history : Fin (Fintype.card (FullMixedCommonShapeAddress M s)) → Option Z}
    {history' : Fin (Fintype.card (FullMixedCommonShapeAddress M t)) → Option Z}
    (hh : HEq history history') :
    HEq (fullMixedShapeHistoryWrite M s u label history)
      (fullMixedShapeHistoryWrite M t v label' history') := by
  cases h
  cases eq_of_heq huv
  cases eq_of_heq hl
  cases eq_of_heq hh
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_shape_history_gain_eq
    {s t : FullMixedCommonShapeData N} (h : s = t)
    {code : BirthForestCode (Fintype.card (FullMixedCommonShapeAddress M s))}
    {code' : BirthForestCode (Fintype.card (FullMixedCommonShapeAddress M t))}
    (hc : HEq code code')
    {u : Fin s.1} {v : Fin t.1} (huv : HEq u v)
    {label : FullMixedShapeLocalAddress s u → Option Z}
    {label' : FullMixedShapeLocalAddress t v → Option Z} (hl : HEq label label')
    {history : Fin (Fintype.card (FullMixedCommonShapeAddress M s)) → Option Z}
    {history' : Fin (Fintype.card (FullMixedCommonShapeAddress M t)) → Option Z}
    (hh : HEq history history') :
    fullMixedShapeHistoryGain M s code u label history =
      fullMixedShapeHistoryGain M t code' v label' history' := by
  cases h
  cases eq_of_heq hc
  cases eq_of_heq huv
  cases eq_of_heq hl
  cases eq_of_heq hh
  rfl
end Shape
section Original
variable {I K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
  (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ) (steps : List (Option (I ⊕ K)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_history_write_shape (u : Fin steps.length)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D (steps.get u) x)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) :
    fullMixedCommonHistoryWrite n S B A Δ D steps u x e history =
      fullMixedShapeHistoryWrite M (fullMixedCommonShape M B steps) u
        (fullMixedCommonEventBirthLabel n S B A Δ D (steps.get u) x e) history := by
  funext i
  unfold fullMixedCommonHistoryWrite fullMixedCommonAddressWrite fullMixedShapeHistoryWrite
  rw [full_mixed_common_order_shape]
  cases h : fullMixedCommonShapeOrder M (fullMixedCommonShape M B steps) i with
  | inl a =>
    dsimp only
    have hi : (fullMixedCommonShapeOrder M (fullMixedCommonShape M B steps)).symm (.inl a) = i := by
      rw [← h]
      exact (fullMixedCommonShapeOrder M (fullMixedCommonShape M B steps)).symm_apply_apply i
    exact congrArg history hi
  | inr a =>
    dsimp only
    have hi : (fullMixedCommonShapeOrder M (fullMixedCommonShape M B steps)).symm (.inr a) = i := by
      rw [← h]
      exact (fullMixedCommonShapeOrder M (fullMixedCommonShape M B steps)).symm_apply_apply i
    split_ifs <;> first | rfl | contradiction | exact congrArg history hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_history_gain_shape
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (u : Fin steps.length)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D (steps.get u) x)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) :
    fullMixedCommonForestHistoryGain n S B A Δ D steps code u.val (steps.get u) x e history =
      fullMixedShapeHistoryGain M (fullMixedCommonShape M B steps) code u
        (fullMixedCommonEventBirthLabel n S B A Δ D (steps.get u) x e) history := by
  rw [full_mixed_common_forest_history_gain_owner,
    full_mixed_common_history_write_shape, full_mixed_index_stage_shape]
  rfl
end Original
end Bounty
end
section
open scoped Classical
namespace Bounty
section History
variable {S I V K : Type} {N : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : Fin N → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J →
    SharedActiveLabels P (shared i) → A i → Fin N → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalDecoratedCommonLocalLabel
    (tag : Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K)))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : PhysicalMixedDecoratedBigEvent n shared B A Δ D tag x) :
    FullMixedCommonLocalAddress M B (physicalMixedBigTagErase tag) → Option (Sigma P) :=
  fun a => fullMixedCommonEventBirthLabel n
    (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => shared key.2.1) B
    (fun key _ => A key.2.1)
    (fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
    (fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
    tag x e (physicalMixedTagBirthAddressEquiv M B tag a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalDecoratedCommonHistoryWrite
    (steps : List (Option (V ⊕ K))) (t : ℕ)
    (tag : Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K)))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : PhysicalMixedDecoratedBigEvent n shared B A Δ D tag x)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) :
    Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P) :=
  if ht : t < steps.length then
    if htag : physicalMixedBigTagErase tag = steps.get ⟨t, ht⟩ then
      fullMixedShapeHistoryWrite M (fullMixedCommonShape M B steps) ⟨t, ht⟩
        (fun a => physicalDecoratedCommonLocalLabel n shared B A Δ D tag x e
          (cast (congrArg (FullMixedCommonLocalAddress M B) htag.symm) a)) history
    else history
  else history
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalDecoratedCommonHistoryGain
    (steps : List (Option (V ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (t : ℕ)
    (tag : Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K)))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : PhysicalMixedDecoratedBigEvent n shared B A Δ D tag x)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) : ℝ :=
  if ht : t < steps.length then
    if physicalMixedBigTagErase tag = steps.get ⟨t, ht⟩ then
      if birthForestStageCondition (fullMixedCommonIndexStage M B steps) (Fin.succ ⟨t, ht⟩)
        (physicalDecoratedCommonHistoryWrite n shared B A Δ D steps t tag x e history) code
      then 1 else 0
    else 0
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_decorated_common_history_write_owner
    (steps : List (Option (V ⊕ K)))
    (u : Fin steps.length)
    (tag : Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K)))
    (htag : physicalMixedBigTagErase tag = steps.get u)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : PhysicalMixedDecoratedBigEvent n shared B A Δ D tag x)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) :
    physicalDecoratedCommonHistoryWrite n shared B A Δ D steps u.val tag x e history =
      fullMixedShapeHistoryWrite M (fullMixedCommonShape M B steps) u
        (fun a => physicalDecoratedCommonLocalLabel n shared B A Δ D tag x e
          (cast (congrArg (FullMixedCommonLocalAddress M B) htag.symm) a)) history := by
  unfold physicalDecoratedCommonHistoryWrite
  rw [dif_pos u.isLt]
  exact dif_pos htag
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_decorated_common_history_gain_owner
    (steps : List (Option (V ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (u : Fin steps.length)
    (tag : Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K)))
    (htag : physicalMixedBigTagErase tag = steps.get u)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : PhysicalMixedDecoratedBigEvent n shared B A Δ D tag x)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) :
    physicalDecoratedCommonHistoryGain n shared B A Δ D steps code u.val tag x e history =
      fullMixedShapeHistoryGain M (fullMixedCommonShape M B steps) code u
        (fun a => physicalDecoratedCommonLocalLabel n shared B A Δ D tag x e
          (cast (congrArg (FullMixedCommonLocalAddress M B) htag.symm) a)) history := by
  unfold physicalDecoratedCommonHistoryGain
  rw [dif_pos u.isLt, if_pos htag,
    physical_decorated_common_history_write_owner n shared B A Δ D steps u tag htag,
    full_mixed_index_stage_shape]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_decorated_common_history_gain_nonneg
    (steps : List (Option (V ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (t : ℕ)
    (tag : Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K)))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : PhysicalMixedDecoratedBigEvent n shared B A Δ D tag x)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) :
    0 ≤ physicalDecoratedCommonHistoryGain n shared B A Δ D steps code t tag x e history := by
  unfold physicalDecoratedCommonHistoryGain
  split_ifs <;> norm_num
end History
end Bounty
end
section
namespace Bounty
section Seed
variable {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
  (n : ∀ g, P g → ℕ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedShapeHistorySeed (shape : FullMixedCommonShapeData N)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (history : Fin (Fintype.card (FullMixedCommonShapeAddress M shape)) → Option (Sigma P))
    (i : Fin (Fintype.card (FullMixedCommonShapeAddress M shape))) : Option (Sigma P) :=
  match fullMixedCommonShapeOrder M shape i with
  | .inl a => some (fullMixedCommonInitialPrime x a)
  | .inr _ => history i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_shape_history_seed_heq
    {shape shape' : FullMixedCommonShapeData N} (h : shape = shape')
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    {history : Fin (Fintype.card (FullMixedCommonShapeAddress M shape)) → Option (Sigma P)}
    {history' : Fin (Fintype.card (FullMixedCommonShapeAddress M shape')) → Option (Sigma P)}
    (hh : HEq history history') :
    HEq (fullMixedShapeHistorySeed n B shape x history)
      (fullMixedShapeHistorySeed n B shape' x history') := by
  cases h
  cases eq_of_heq hh
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_history_seed_shape {I K : Type*}
    (steps : List (Option (I ⊕ K)))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) :
    fullMixedCommonHistorySeed n B steps x history =
      fullMixedShapeHistorySeed n B (fullMixedCommonShape M B steps) x history := by
  funext i
  unfold fullMixedCommonHistorySeed fullMixedShapeHistorySeed
  rw [full_mixed_common_order_shape]
  cases fullMixedCommonShapeOrder M (fullMixedCommonShape M B steps) i <;> rfl
end Seed
end Bounty
end
section
namespace Bounty
section Transport
variable {S I V K : Type} {N : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : Fin N → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J →
    SharedActiveLabels P (shared i) → A i → Fin N → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalDecoratedPlanHistoryUpdate
    (tags : List (Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K)))) :=
  fullMixedCommonStepHistoryUpdate n
    (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => shared key.2.1) B
    (fun key _ => A key.2.1)
    (fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
    (fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a) tags
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalDecoratedPlanHistoryGain
    (tags : List (Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K))))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B tags))) :=
  fullMixedCommonForestHistoryGain n
    (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => shared key.2.1) B
    (fun key _ => A key.2.1)
    (fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
    (fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a) tags code
variable (tags : List (Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K))))
  (steps : List (Option (V ⊕ K)))
  (hshape : fullMixedCommonShape M B tags = fullMixedCommonShape M B steps)
  (u : Fin tags.length) (v : Fin steps.length) (huv : HEq u v)
  (htag : physicalMixedBigTagErase (tags.get u) = steps.get v)
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
  (e : PhysicalMixedDecoratedBigEvent n shared B A Δ D (tags.get u) x)
  (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B tags)) → Option (Sigma P))
  (history' : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
  (hh : HEq history history')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hshape huv htag hh in
theorem physical_plan_history_update_heq :
    HEq (physicalDecoratedPlanHistoryUpdate n shared B A Δ D tags u.val (tags.get u) x e history)
      (physicalDecoratedCommonHistoryWrite n shared B A Δ D steps v.val (tags.get u) x e history') := by
  unfold physicalDecoratedPlanHistoryUpdate
  rw [full_mixed_common_step_history_update_owner, full_mixed_common_history_write_shape,
    physical_decorated_common_history_write_owner n shared B A Δ D steps v (tags.get u) htag]
  apply full_mixed_shape_history_write_heq M hshape huv _ hh
  exact (physical_mixed_erased_birth_label_heq M B (tags.get u) _).trans
    (birth_label_precomp_cast_heq _ (physicalDecoratedCommonLocalLabel n shared B A Δ D (tags.get u) x e)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hshape huv htag hh in
theorem physical_plan_history_gain_eq
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B tags)))
    (code' : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (hc : HEq code code') :
    physicalDecoratedPlanHistoryGain n shared B A Δ D tags code u.val (tags.get u) x e history =
      physicalDecoratedCommonHistoryGain n shared B A Δ D steps code' v.val (tags.get u) x e history' := by
  unfold physicalDecoratedPlanHistoryGain
  rw [full_mixed_common_history_gain_shape,
    physical_decorated_common_history_gain_owner n shared B A Δ D steps code' v (tags.get u) htag]
  apply full_mixed_shape_history_gain_eq M hshape hc huv _ hh
  exact (physical_mixed_erased_birth_label_heq M B (tags.get u) _).trans
    (birth_label_precomp_cast_heq _ (physicalDecoratedCommonLocalLabel n shared B A Δ D (tags.get u) x e)).symm
end Transport
end Bounty
end
section
open scoped Classical
namespace Bounty
section Count
variable {N : ℕ} (M : Fin N → ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fullMixedShapeBirthGroup (shape : FullMixedCommonShapeData N) :
    FullMixedCommonShapeAddress M shape → Fin N
  | .inl a => a.1
  | .inr a => a.2.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedShapeSelectedCount (shape : FullMixedCommonShapeData N)
    (code : BirthForestCode (Fintype.card (FullMixedCommonShapeAddress M shape)))
    (u : Fin shape.1) (g : Fin N) : ℕ :=
  (Finset.univ.filter (fun i => fullMixedShapeIndexStage M shape i = u.succ ∧
    fullMixedShapeBirthGroup M shape (fullMixedCommonShapeOrder M shape i) = g ∧
    code i ≠ none)).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_shape_selected_count_heq
    {shape shape' : FullMixedCommonShapeData N} (h : shape = shape')
    {code : BirthForestCode (Fintype.card (FullMixedCommonShapeAddress M shape))}
    {code' : BirthForestCode (Fintype.card (FullMixedCommonShapeAddress M shape'))}
    (hc : HEq code code') {u : Fin shape.1} {v : Fin shape'.1} (huv : HEq u v) (g : Fin N) :
    fullMixedShapeSelectedCount M shape code u g =
      fullMixedShapeSelectedCount M shape' code' v g := by
  cases h
  cases eq_of_heq hc
  cases eq_of_heq huv
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_selected_count_shape {I K : Type*} (B : ℕ)
    (steps : List (Option (I ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (u : Fin steps.length) (g : Fin N) :
    fullMixedCommonSelectedCount M B steps code u g =
      fullMixedShapeSelectedCount M (fullMixedCommonShape M B steps) code u g := by
  unfold fullMixedCommonSelectedCount fullMixedShapeSelectedCount
  congr 2
  funext i
  rw [full_mixed_index_stage_shape, full_mixed_common_order_shape]
  cases fullMixedCommonShapeOrder M (fullMixedCommonShape M B steps) i <;> rfl
end Count
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Row
variable {S I V K : Type} {N : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Type} [∀ g, Fintype (P g)] [∀ g, DecidableEq (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {J ell : ℕ} {M : Fin N → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type) [∀ i, Fintype (A i)]
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J →
    SharedActiveLabels P (shared i) → A i → Fin N → ℤ)
  (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ)
  (μ : ∀ g, P g → ℝ) (q : V → ℝ) (ρ v vmin : ℝ) (Vb η : Fin N → ℝ) (β : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev physicalDecoratedBigEventFintype :=
  fullPermutationMixedEventFintype (J := V) n
    (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => shared key.2.1) B
    (fun key _ => A key.2.1)
    (fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
    (fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalDecoratedBigWeight :=
  fullPermutationMixedEventWeight (J := V) n
    (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => shared key.2.1) B
    (fun key _ => A key.2.1)
    (fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
    (fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
    (fun key c a => ω key.2.1 c a) μ q ρ Vb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, DecidableEq (P g)] in
theorem physical_decorated_length_row_factor
    (T : ℕ) (tag : Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K))) :
    fullMixedLengthRowFactor μ q ρ v vmin Vb T tag =
      fullMixedLengthRowFactor μ q ρ v vmin Vb T (physicalMixedBigTagErase tag) := by
  cases tag with
  | none => rfl
  | some tag => cases tag <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_decorated_common_owner_row_le
    (hω : ∀ i c a, 0 ≤ ω i c a) (hωmass : ∀ i c, ∑ a, ω i c a ≤ 1)
    (hμ : ∀ g p, 0 ≤ μ g p) (hmass : ∀ g, ∑ p, μ g p ≤ 2)
    (hη : ∀ g, 0 ≤ η g) (hμatom : ∀ g p, μ g p ≤ η g)
    (hghostAtom : ∀ j g, (|(1 - q j) * Vb g / ρ| * η g) * v ≤ β)
    (hedgeAtom : ∀ g, η g ≤ β)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v) (hvmin : 0 < vmin)
    (hV : ∀ g, vmin ≤ Vb g)
    (hD : ∀ j, q j / ρ ^ 2 + ((1 - q j) / ρ) / v ≤ 1)
    (T : ℕ) (ht : ∀ i g, (shared i g)ᶜ.card ≤ T)
    (tags : List (Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K))))
    (steps : List (Option (V ⊕ K)))
    (hshape : fullMixedCommonShape M B tags = fullMixedCommonShape M B steps)
    (u : Fin tags.length) (u' : Fin steps.length) (huu' : HEq u u')
    (htag : physicalMixedBigTagErase (tags.get u) = steps.get u')
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B tags)))
    (code' : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps))) (hc : HEq code code')
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B tags)) → Option (Sigma P))
    (history' : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
    (hh : HEq history history') :
    let _ := physicalDecoratedBigEventFintype (V := V) (ell := ell) n shared B A Δ D
    (∑ e : PhysicalMixedDecoratedBigEvent n shared B A Δ D (tags.get u) x,
      |physicalDecoratedBigWeight n shared B A Δ D ω μ q ρ Vb (tags.get u) x e| *
        physicalDecoratedCommonHistoryGain n shared B A Δ D steps code' u'.val (tags.get u) x e history' *
        productLengthLyapunov v (physicalMixedDecoratedBigTarget n shared B A Δ D (tags.get u) x e)) ≤
      (β ^ (∑ g, fullMixedCommonSelectedCount M B steps code' u' g) *
        fullMixedLengthRowFactor μ q ρ v vmin Vb T (steps.get u')) * productLengthLyapunov v x := by
  let _ := physicalDecoratedBigEventFintype (V := V) (ell := ell) n shared B A Δ D
  have hb := full_mixed_common_owner_stage_row_le n
    (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => shared key.2.1) B
    (fun key _ => A key.2.1)
    (fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
    (fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
    (fun key c a => ω key.2.1 c a) μ q ρ v vmin Vb η β tags code
    (fun key => hω key.2.1) (fun key => hωmass key.2.1)
    hμ hmass hη hμatom hghostAtom hedgeAtom hq0 hq1 hρ0 hρ1 hv hvmin hV hD T
    (fun key => ht key.2.1) u (tags.get u) rfl x history
  have hg : ∀ e, physicalDecoratedPlanHistoryGain n shared B A Δ D tags code u.val (tags.get u) x e history =
      physicalDecoratedCommonHistoryGain n shared B A Δ D steps code' u'.val (tags.get u) x e history' :=
    fun e => physical_plan_history_gain_eq n shared B A Δ D tags steps hshape u u' huu' htag x e history history' hh code code' hc
  have hcount : ∀ g, fullMixedCommonSelectedCount M B tags code u g =
      fullMixedCommonSelectedCount M B steps code' u' g := by
    intro g
    rw [full_mixed_common_selected_count_shape, full_mixed_common_selected_count_shape]
    exact full_mixed_shape_selected_count_heq M hshape hc huu' g
  change (∑ e, |physicalDecoratedBigWeight n shared B A Δ D ω μ q ρ Vb (tags.get u) x e| *
      physicalDecoratedPlanHistoryGain n shared B A Δ D tags code u.val (tags.get u) x e history *
      productLengthLyapunov v (physicalMixedDecoratedBigTarget n shared B A Δ D (tags.get u) x e)) ≤ _ at hb
  simp_rw [hg] at hb
  simpa only [hcount, physical_decorated_length_row_factor μ q ρ v vmin Vb, htag] using hb
end Row
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_sum_sigma_any {A : Type*} {E : A → Type*}
    [Fintype A] [∀ a, Fintype (E a)] (inst : Fintype (Sigma E)) (f : Sigma E → ℝ) :
    @Finset.sum (Sigma E) ℝ _ (@Finset.univ _ inst) f = ∑ a, ∑ e : E a, f ⟨a,e⟩ := by
  have hi : inst = (Sigma.instFintype : Fintype (Sigma E)) := Subsingleton.elim _ _
  rw [hi]
  exact Fintype.sum_sigma f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_sum_ulift_any {A : Type*} [Fintype A]
    (inst : Fintype (ULift A)) (f : ULift A → ℝ) :
    (∑ a : A, f (ULift.up a)) = @Finset.sum (ULift A) ℝ _ (@Finset.univ _ inst) f := by
  let _ := inst
  exact (Equiv.ulift.symm.sum_comp f)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_abs_aux_unit_row {A : Type*} {E : A → Type*}
    [Fintype A] [∀ a, Fintype (E a)]
    (inst : Fintype (Sigma E)) (w : A → ℝ) (v : ∀ a, E a → ℝ) (f : Sigma E → ℝ) :
    @Finset.sum (Sigma E) ℝ _ (@Finset.univ _ inst) (fun e => |w e.1 * v e.1 e.2| * f e) =
      ∑ a : A, |w a| * ∑ e : (Σ _u : Unit, E a), |1 * v a e.2| * f ⟨a,e.2⟩ := by
  rw [finite_sum_sigma_any]
  simp only [Fintype.sum_sigma, Fintype.sum_unique, one_mul, abs_mul, mul_sum, mul_assoc]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Reindex
variable {S I V K : Type} {N : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Type} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {J ell : ℕ} {M : Fin N → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type) [∀ i, Fintype (A i)]
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J →
    SharedActiveLabels P (shared i) → A i → Fin N → ℤ)
  (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ)
  (μ : ∀ g, P g → ℝ) (q : V → ℝ) (ρ : ℝ) (Vb : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_decorated_edge_row_reindex
    (k : K) (i : I) (L : PhysicalMarkLists Ps J ell)
    (r : PhysicalResidues Ps)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (selector : PhysicalMixedDecoratedBigEvent (V := V) n shared B A Δ D (some (.inr (k, i, L, L))) x → ℝ) :
    let _ := physicalDecoratedBigEventFintype (V := V) (ell := ell) n shared B A Δ D
    (∑ e : PhysicalMixedDecoratedBigEvent (V := V) n shared B A Δ D (some (.inr (k, i, L, L))) x,
      |physicalDecoratedBigWeight n shared B A Δ D ω μ q ρ Vb (some (.inr (k, i, L, L))) x e| * selector e) =
      ∑ a : A i, |ω i (productActiveMemorySplit (shared i) B x).1 a| *
        ∑ e : PhysicalSmallBigFullEvent n (shared i) B
          (fun d c => Δ k i d c a) (fun d c => D k i d c a) (physicalSharedPrefix L) x,
          |physicalSmallBigFullWeight n (shared i) B
            (fun d c => Δ k i d c a) (fun d c => D k i d c a) μ ρ Vb r (physicalSharedPrefix L) x e| *
              selector ⟨a, e.2⟩ := by
  let _ := physicalDecoratedBigEventFintype (V := V) (ell := ell) n shared B A Δ D
  exact finite_abs_aux_unit_row _ (fun a => ω i (productActiveMemorySplit (shared i) B x).1 a)
    (fun a e => unrestrictedJointCutoffEventWeight n
      (Δ k i (physicalSharedPrefix L) (productActiveMemorySplit (shared i) B x).1 a)
      (D k i (physicalSharedPrefix L) (productActiveMemorySplit (shared i) B x).1 a)
      μ ρ Vb (fun g => (shared i g)ᶜ.card) B (productActiveMemorySplit (shared i) B x).2 e) selector
end Reindex
end Bounty
end
section
namespace Bounty
section Gain
variable {S I V K : Type} {N : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : Fin N → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J →
    SharedActiveLabels P (shared i) → A i → Fin N → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedCommonHistoryGain
    (steps : List (Option (V ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (t : ℕ) (tag : Option (V ⊕ K))
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
    (e : PhysicalMixedWordEvent n shared B A Δ D tag s)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) : ℝ :=
  physicalMixedBigEventPullback n shared B A Δ D
    (fun tag history x e => physicalDecoratedCommonHistoryGain n shared B A Δ D steps code t tag x e history)
    tag history s e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_common_history_gain_nonneg
    (steps : List (Option (V ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (t : ℕ) (tag : Option (V ⊕ K))
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
    (e : PhysicalMixedWordEvent n shared B A Δ D tag s)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) :
    0 ≤ physicalMixedCommonHistoryGain n shared B A Δ D steps code t tag s e history :=
  physical_decorated_common_history_gain_nonneg n shared B A Δ D steps code t _ _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_common_history_gain_edge
    (steps : List (Option (V ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (t : ℕ) (k : K)
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
    (e : PhysicalMixedWordEdge n shared B A Δ D k s)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) :
    physicalMixedCommonHistoryGain n shared B A Δ D steps code t (some (.inr k)) s e history =
      physicalDecoratedCommonHistoryGain n shared B A Δ D steps code t
        (some (.inr (k, e.1, s.1.2, s.1.2))) s.2 ⟨e.2.1, e.2.2.2.2⟩ history := by
  rfl
end Gain
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_mixed_history_edge_bound {qmax vs : ℝ}
    (hqmax0 : 0 ≤ qmax) (hqmax1 : qmax < 1) (hvs : 0 < vs) (ell : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (S I V K : Type) (N : ℕ) [Fintype S]
      [Fintype I] (Ps : S → Finset ℕ) (P : Fin N → Type) [∀ g, Fintype (P g)]
      (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] (J : ℕ) (M : Fin N → ℕ)
      (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
      (A : I → Type) [∀ i, Fintype (A i)]
      (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → Fin N → ℤ)
      (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
      (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ)
      (μ : ∀ g, P g → ℝ) (qghost : V → ℝ) (ρ : ℝ) (Vb : Fin N → ℝ)
      (Vs : S → ℝ) (qedge : K → ℝ), (∀ s, vs ≤ Vs s) →
      ∀ (k : K), Real.sqrt (qedge k) ≤ qmax →
      ∀ (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
      (steps : List (Option (V ⊕ K)))
      (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
      (t : ℕ) (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
      (v : ℝ), 0 ≤ v → ∀ bound : ℝ,
      (let _ := physicalDecoratedBigEventFintype (V := V) (ell := ell) n shared B A Δ D
      ∀ i : I, (∑ e : PhysicalMixedDecoratedBigEvent (V := V) n shared B A Δ D (some (.inr (k, i, s.1.2, s.1.2))) s.2,
        |physicalDecoratedBigWeight n shared B A Δ D ω μ qghost ρ Vb (some (.inr (k, i, s.1.2, s.1.2))) s.2 e| *
          physicalDecoratedCommonHistoryGain n shared B A Δ D steps code t (some (.inr (k, i, s.1.2, s.1.2))) s.2 e history *
          productLengthLyapunov v (physicalMixedDecoratedBigTarget (V := V) n shared B A Δ D (some (.inr (k, i, s.1.2, s.1.2))) s.2 e)) ≤ bound) →
      (∑ e : PhysicalMixedWordEdge n shared B A Δ D k s,
        |physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge (some (.inr k)) s e| *
          physicalMixedCommonHistoryGain n shared B A Δ D steps code t (some (.inr k)) s e history *
          productLengthLyapunov v (physicalMixedWordTarget (V := V) n shared B A Δ D kbig (some (.inr k)) s e).2) ≤
        C ^ Fintype.card S * ((Fintype.card I : ℝ) * bound) := by
  obtain ⟨C, hC, hrow⟩ := exists_physical_mixed_selected_edge_row_bound hqmax0 hqmax1 hvs ell
  refine ⟨C, hC, ?_⟩
  intro S I V K N _ _ Ps P _ n _ J M shared B A _ Δ D kbig ω μ qghost ρ Vb Vs qedge hVs k hq s steps code t history v hv bound hbig
  let _ := physicalDecoratedBigEventFintype (V := V) (ell := ell) n shared B A Δ D
  let selector := fun (i : I) (a : A i) (e : PhysicalSmallBigFullEvent n (shared i) B
      (fun d c => Δ k i d c a) (fun d c => D k i d c a) (physicalSharedPrefix s.1.2) s.2) =>
    physicalDecoratedCommonHistoryGain n shared B A Δ D steps code t
      (some (.inr (k, i, s.1.2, s.1.2))) s.2 ⟨a, e.2⟩ history *
    productLengthLyapunov v (physicalMixedDecoratedBigTarget (V := V) n shared B A Δ D
      (some (.inr (k, i, s.1.2, s.1.2))) s.2 ⟨a, e.2⟩)
  have hsel : ∀ i a e, 0 ≤ selector i a e := by
    intro i a e
    exact mul_nonneg (physical_decorated_common_history_gain_nonneg n shared B A Δ D steps code t _ _ _ _)
      (productLengthLyapunov_nonneg hv _)
  have hs := hrow S (Fin N) I V K Ps P n J M shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge
    hVs k hq s selector hsel
  have hleft : (∑ e : PhysicalMixedWordEdge n shared B A Δ D k s,
      |physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge (some (.inr k)) s e| *
        physicalMixedCommonHistoryGain n shared B A Δ D steps code t (some (.inr k)) s e history *
        productLengthLyapunov v (physicalMixedWordTarget (V := V) n shared B A Δ D kbig (some (.inr k)) s e).2) =
      ∑ e : PhysicalMixedWordEdge n shared B A Δ D k s,
        |physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge (some (.inr k)) s e| * selector e.1 e.2.1 e.2.2.2 := by
    apply sum_congr rfl
    intro e _
    rw [physical_mixed_common_history_gain_edge]
    exact mul_assoc _ _ _
  rw [hleft]
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_trans (by norm_num) hC) _))
  calc
    _ = ∑ i : I, ∑ e : PhysicalMixedDecoratedBigEvent (V := V) n shared B A Δ D (some (.inr (k, i, s.1.2, s.1.2))) s.2,
        |physicalDecoratedBigWeight n shared B A Δ D ω μ qghost ρ Vb (some (.inr (k, i, s.1.2, s.1.2))) s.2 e| *
          physicalDecoratedCommonHistoryGain n shared B A Δ D steps code t (some (.inr (k, i, s.1.2, s.1.2))) s.2 e history *
          productLengthLyapunov v (physicalMixedDecoratedBigTarget (V := V) n shared B A Δ D (some (.inr (k, i, s.1.2, s.1.2))) s.2 e) := by
      apply sum_congr rfl
      intro i _
      symm
      simp_rw [mul_assoc]
      exact physical_decorated_edge_row_reindex n shared B A Δ D ω μ qghost ρ Vb k i s.1.2 s.1.1 s.2 _
    _ ≤ ∑ _i : I, bound := sum_le_sum (fun i _ => hbig i)
    _ = _ := by simp
end Bounty
end
section
namespace Bounty
section Map
variable {I K I' K' : Type*} {N : ℕ} (M : Fin N → ℕ) (B : ℕ)
  (f : I → I') (g : K → K')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_shape_map (steps : List (Option (I ⊕ K))) :
    fullMixedCommonShape M B (steps.map (Option.map (Sum.map f g))) =
      fullMixedCommonShape M B steps := by
  induction steps with
  | nil =>
    apply congrArg (Sigma.mk 0)
    funext u
    exact Fin.elim0 u
  | cons tag steps ih =>
    simp only [List.map_cons, full_mixed_common_shape_cons, ih]
    cases tag with
    | none => rfl
    | some tag => cases tag <;> rfl
end Map
end Bounty
end
section
namespace Bounty
section Template
variable {S I V K : Type} {Ps : S → Finset ℕ} {J ell N : ℕ}
  (M : Fin N → ℕ) (B : ℕ) (i : I) (L : PhysicalMarkLists Ps J ell)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalHistoryTemplateTag : Option (V ⊕ K) →
    Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K)) :=
  Option.map (Sum.map id (fun k => (k, i, L, L)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_history_template_tag_erase (tag : Option (V ⊕ K)) :
    physicalMixedBigTagErase (physicalHistoryTemplateTag i L tag) = tag := by
  cases tag with
  | none => rfl
  | some tag => cases tag <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalHistoryTemplateSteps (steps : List (Option (V ⊕ K))) :=
  steps.map (physicalHistoryTemplateTag i L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_history_template_shape (steps : List (Option (V ⊕ K))) :
    fullMixedCommonShape M B (physicalHistoryTemplateSteps i L steps) =
      fullMixedCommonShape M B steps :=
  full_mixed_common_shape_map M B id (fun k => (k, i, L, L)) steps
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_history_template_length (steps : List (Option (V ⊕ K))) :
    (physicalHistoryTemplateSteps i L steps).length = steps.length := List.length_map _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_history_template_position (steps : List (Option (V ⊕ K)))
    (u : Fin steps.length) :
    (physicalHistoryTemplateSteps i L steps).get
      (Fin.cast (physical_history_template_length i L steps).symm u) =
      physicalHistoryTemplateTag i L (steps.get u) := by
  simp only [physicalHistoryTemplateSteps, List.get_eq_getElem, List.getElem_map]
  rfl
end Template
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section TemplateRow
variable {S I V K : Type} {N : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Type} [∀ g, Fintype (P g)] [∀ g, DecidableEq (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {J ell : ℕ} {M : Fin N → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type) [∀ i, Fintype (A i)]
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J →
    SharedActiveLabels P (shared i) → A i → Fin N → ℤ)
  (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ)
  (μ : ∀ g, P g → ℝ) (q : V → ℝ) (ρ v vmin : ℝ) (Vb η : Fin N → ℝ) (β : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_history_template_owner_row_le
    (hω : ∀ i c a, 0 ≤ ω i c a) (hωmass : ∀ i c, ∑ a, ω i c a ≤ 1)
    (hμ : ∀ g p, 0 ≤ μ g p) (hmass : ∀ g, ∑ p, μ g p ≤ 2)
    (hη : ∀ g, 0 ≤ η g) (hμatom : ∀ g p, μ g p ≤ η g)
    (hghostAtom : ∀ j g, (|(1 - q j) * Vb g / ρ| * η g) * v ≤ β)
    (hedgeAtom : ∀ g, η g ≤ β)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v) (hvmin : 0 < vmin)
    (hV : ∀ g, vmin ≤ Vb g)
    (hD : ∀ j, q j / ρ ^ 2 + ((1 - q j) / ρ) / v ≤ 1)
    (T : ℕ) (ht : ∀ i g, (shared i g)ᶜ.card ≤ T)
    (i : I) (L : PhysicalMarkLists Ps J ell)
    (steps : List (Option (V ⊕ K))) (u : Fin steps.length)
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) :
    let _ := physicalDecoratedBigEventFintype (V := V) (ell := ell) n shared B A Δ D
    (∑ e : PhysicalMixedDecoratedBigEvent n shared B A Δ D (physicalHistoryTemplateTag i L (steps.get u)) x,
      |physicalDecoratedBigWeight n shared B A Δ D ω μ q ρ Vb (physicalHistoryTemplateTag i L (steps.get u)) x e| *
        physicalDecoratedCommonHistoryGain n shared B A Δ D steps code u.val (physicalHistoryTemplateTag i L (steps.get u)) x e history *
        productLengthLyapunov v (physicalMixedDecoratedBigTarget n shared B A Δ D (physicalHistoryTemplateTag i L (steps.get u)) x e)) ≤
      (β ^ (∑ g, fullMixedCommonSelectedCount M B steps code u g) *
        fullMixedLengthRowFactor μ q ρ v vmin Vb T (steps.get u)) * productLengthLyapunov v x := by
  let _ := physicalDecoratedBigEventFintype (V := V) (ell := ell) n shared B A Δ D
  let tags := physicalHistoryTemplateSteps i L steps
  have hs := physical_history_template_shape M B i L steps
  have hlen := physical_history_template_length i L steps
  let uold := Fin.cast hlen.symm u
  have hu : HEq uold u := (Fin.heq_ext_iff hlen).2 rfl
  have htag : physicalMixedBigTagErase (tags.get uold) = steps.get u := by
    rw [physical_history_template_position, physical_history_template_tag_erase]
  let oldcode := cast (congrArg (fun s => BirthForestCode (Fintype.card (FullMixedCommonShapeAddress M s))) hs.symm) code
  let oldhistory := cast (congrArg (fun s => Fin (Fintype.card (FullMixedCommonShapeAddress M s)) → Option (Sigma P)) hs.symm) history
  have hc : HEq oldcode code := cast_heq _ _
  have hh : HEq oldhistory history := cast_heq _ _
  have hb := physical_decorated_common_owner_row_le n shared B A Δ D ω μ q ρ v vmin Vb η β
    hω hωmass hμ hmass hη hμatom hghostAtom hedgeAtom hq0 hq1 hρ0 hρ1 hv hvmin hV hD T ht
    tags steps hs uold u hu htag oldcode code hc x oldhistory history hh
  let row (tag : Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K))) : ℝ :=
    ∑ e : PhysicalMixedDecoratedBigEvent n shared B A Δ D tag x,
      |physicalDecoratedBigWeight n shared B A Δ D ω μ q ρ Vb tag x e| *
        physicalDecoratedCommonHistoryGain n shared B A Δ D steps code u.val tag x e history *
        productLengthLyapunov v (physicalMixedDecoratedBigTarget n shared B A Δ D tag x e)
  change row (tags.get uold) ≤ _ at hb
  change row (physicalHistoryTemplateTag i L (steps.get u)) ≤ _
  have htag' : tags.get uold = physicalHistoryTemplateTag i L (steps.get u) :=
    physical_history_template_position i L steps u
  rwa [htag'] at hb
end TemplateRow
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Nonedge
variable {S I V K : Type} [Fintype S] {N : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Type} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {J ell : ℕ} {M : Fin N → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type) [∀ i, Fintype (A i)]
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J →
    SharedActiveLabels P (shared i) → A i → Fin N → ℤ)
  (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ)
  (μ : ∀ g, P g → ℝ) (q : V → ℝ) (ρ : ℝ) (Vb : Fin N → ℝ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (Vs : S → ℝ) (qedge : K → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_ghost_selected_row_eq
    (j : V) (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
    (selector : PhysicalMixedDecoratedBigEvent (Ps := Ps) (J := J) (ell := ell) n shared B A Δ D (some (.inl j)) s.2 → ℝ) :
    let _ := physicalDecoratedBigEventFintype (V := V) (ell := ell) n shared B A Δ D
    (∑ e : CoupledGhostEvent M B s.2,
      |physicalMixedWordWeight n shared B A Δ D kbig ω μ q ρ Vb Vs qedge (some (.inl j)) s e| * selector (ULift.up e)) =
      ∑ e : PhysicalMixedDecoratedBigEvent (Ps := Ps) (J := J) (ell := ell) n shared B A Δ D (some (.inl j)) s.2,
        |physicalDecoratedBigWeight n shared B A Δ D ω μ q ρ Vb (some (.inl j)) s.2 e| * selector e := by
  let _ := physicalDecoratedBigEventFintype (V := V) (ell := ell) n shared B A Δ D
  simp only [physicalMixedWordWeight, physicalDecoratedBigWeight, fullPermutationMixedEventWeight,
    fullMixedMemoryEventWeight]
  exact finite_sum_ulift_any (A := CoupledGhostEvent M B s.2) _
    (fun e => |coupledGhostJointEventWeight
      (fun g => physicalGhostRetention (n g) (q j) ρ)
      (fun g => physicalGhostTermination (n g) (q j) ρ)
      (fun g => physicalGhostBirth (n g) (q j) ρ (Vb g))
      (fun g => unrestrictedResidueWeight (μ g)) M B s.2 e.down| * selector e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_permutation_selected_row_eq
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
    (selector : PhysicalMixedDecoratedBigEvent (V := V) (Ps := Ps) (J := J) (ell := ell) n shared B A Δ D none s.2 → ℝ) :
    let _ := physicalDecoratedBigEventFintype (V := V) (ell := ell) n shared B A Δ D
    (∑ e : PhysicalPermutations S J ell × FullActiveSlotPermutations M,
      |physicalMixedWordWeight n shared B A Δ D kbig ω μ q ρ Vb Vs qedge none s e| * selector (ULift.up e.2)) =
      ∑ e : PhysicalMixedDecoratedBigEvent (V := V) (Ps := Ps) (J := J) (ell := ell) n shared B A Δ D none s.2,
        |physicalDecoratedBigWeight n shared B A Δ D ω μ q ρ Vb none s.2 e| * selector e := by
  let _ := physicalDecoratedBigEventFintype (V := V) (ell := ell) n shared B A Δ D
  have hc : (Fintype.card (PhysicalPermutations S J ell) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [physicalMixedWordWeight, physicalDecoratedBigWeight, fullPermutationMixedEventWeight,
    Fintype.sum_prod_type, abs_mul, abs_inv, Nat.abs_cast, mul_assoc,
    ← mul_sum, sum_const, nsmul_eq_mul, card_univ]
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  exact finite_sum_ulift_any (A := FullActiveSlotPermutations M) _
    (fun e => |fullActivePermutationWeight M e.down| * selector e)
end Nonedge
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalMixedSmallRowFactor {V K : Type*} (C : ℝ) (smallGroups patterns : ℕ) :
    Option (V ⊕ K) → ℝ
  | none => 1
  | some (.inl _) => 1
  | some (.inr _) => C ^ smallGroups * patterns
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_small_row_factor_nonneg {V K : Type*} {C : ℝ}
    (hC : 0 ≤ C) (smallGroups patterns : ℕ) (tag : Option (V ⊕ K)) :
    0 ≤ physicalMixedSmallRowFactor C smallGroups patterns tag := by
  cases tag with
  | none => exact zero_le_one
  | some tag =>
    cases tag with
    | inl _ => exact zero_le_one
    | inr _ => exact mul_nonneg (pow_nonneg hC _) (Nat.cast_nonneg _)
section Product
variable {V K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  (M : Fin N → ℕ) (B : ℕ) (steps : List (Option (V ⊕ K)))
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
  (μ : ∀ g, P g → ℝ) (q : V → ℝ) (ρ v vmin : ℝ) (Vb : Fin N → ℝ)
  (T : ℕ) (β C : ℝ) (smallGroups patterns : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedCommonForestRowFactor (t : ℕ) (tag : Option (V ⊕ K)) : ℝ :=
  physicalMixedSmallRowFactor C smallGroups patterns tag *
    fullMixedCommonForestRowFactor M B steps code μ q ρ v vmin Vb T β t tag
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_common_forest_row_factor_nonneg
    (hβ : 0 ≤ β) (hC : 0 ≤ C) (hρ : ρ < 1) (hv : 0 ≤ v)
    (t : ℕ) (tag : Option (V ⊕ K)) :
    0 ≤ physicalMixedCommonForestRowFactor M B steps code μ q ρ v vmin Vb T β C smallGroups patterns t tag :=
  mul_nonneg (physical_mixed_small_row_factor_nonneg hC _ _ _)
    (full_mixed_common_forest_row_factor_nonneg M B steps code μ q ρ v vmin Vb T β hβ hρ hv t tag)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_common_forest_row_factor_product
    (hcode : ∀ i, fullMixedCommonIndexStage M B steps i = 0 → code i = none) :
    finiteEventIndexedProduct
      (physicalMixedCommonForestRowFactor M B steps code μ q ρ v vmin Vb T β C smallGroups patterns) 0 steps =
      β ^ birthForestRank code *
        (steps.map (physicalMixedSmallRowFactor C smallGroups patterns)).prod *
        (steps.map (fullMixedLengthRowFactor μ q ρ v vmin Vb T)).prod := by
  rw [finite_event_indexed_product_eq_prod]
  simp only [Nat.zero_add, physicalMixedCommonForestRowFactor, fullMixedCommonForestRowFactor,
    prod_mul_distrib, prod_pow_eq_pow_sum,
    full_mixed_common_selected_at_sum M B steps code hcode]
  rw [← List.prod_ofFn, ← List.prod_ofFn]
  have hs : (List.ofFn fun x => physicalMixedSmallRowFactor C smallGroups patterns (steps.get x)) =
      steps.map (physicalMixedSmallRowFactor C smallGroups patterns) := by
    apply List.ext_get
    · simp
    · intro n hn hm
      simp
  have hb : (List.ofFn fun x => fullMixedLengthRowFactor μ q ρ v vmin Vb T (steps.get x)) =
      steps.map (fullMixedLengthRowFactor μ q ρ v vmin Vb T) := by
    apply List.ext_get
    · simp
    · intro n hn hm
      simp
  rw [hs, hb]
  ring
end Product
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_mixed_owner_row_bound {qmax vs : ℝ}
    (hqmax0 : 0 ≤ qmax) (hqmax1 : qmax < 1) (hvs : 0 < vs) (ell : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (S I V K : Type) (N : ℕ) [Fintype S]
      [Fintype I] (Ps : S → Finset ℕ) (P : Fin N → Type) [∀ g, Fintype (P g)] [∀ g, DecidableEq (P g)]
      (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] (J : ℕ) (M : Fin N → ℕ)
      (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
      (A : I → Type) [∀ i, Fintype (A i)]
      (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → Fin N → ℤ)
      (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
      (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ)
      (μ : ∀ g, P g → ℝ) (qghost : V → ℝ) (ρ : ℝ) (Vb : Fin N → ℝ)
      (Vs : S → ℝ) (qedge : K → ℝ), (∀ s, vs ≤ Vs s) →
      (∀ k, Real.sqrt (qedge k) ≤ qmax) →
      ∀ (_i0 : I) (v vmin : ℝ) (η : Fin N → ℝ) (β : ℝ) (T : ℕ),
      (∀ i c a, 0 ≤ ω i c a) → (∀ i c, ∑ a, ω i c a ≤ 1) →
      (∀ g p, 0 ≤ μ g p) → (∀ g, ∑ p, μ g p ≤ 2) →
      (∀ g, 0 ≤ η g) → (∀ g p, μ g p ≤ η g) →
      (∀ j g, (|(1 - qghost j) * Vb g / ρ| * η g) * v ≤ β) →
      (∀ g, η g ≤ β) →
      (∀ j, 0 ≤ qghost j) → (∀ j, qghost j ≤ 1) →
      0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ Vb g) →
      (∀ j, qghost j / ρ ^ 2 + ((1 - qghost j) / ρ) / v ≤ 1) →
      (∀ i g, (shared i g)ᶜ.card ≤ T) →
      ∀ (steps : List (Option (V ⊕ K)))
      (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
      (u : Fin steps.length) (tag : Option (V ⊕ K)), steps.get u = tag →
      ∀ (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
      (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)),
      let _ := physicalMixedWordEventFintype (V := V) (ell := ell) n shared B A Δ D
      (∑ e : PhysicalMixedWordEvent n shared B A Δ D tag s,
        |physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge tag s e| *
          physicalMixedCommonHistoryGain n shared B A Δ D steps code u.val tag s e history *
          productLengthLyapunov v (physicalMixedWordTarget n shared B A Δ D kbig tag s e).2) ≤
        physicalMixedCommonForestRowFactor M B steps code μ qghost ρ v vmin Vb T β C
          (Fintype.card S) (Fintype.card I) u.val tag * productLengthLyapunov v s.2 := by
  obtain ⟨C, hC, hmix⟩ := exists_physical_mixed_history_edge_bound hqmax0 hqmax1 hvs ell
  refine ⟨C, hC, ?_⟩
  intro S I V K N _ _ Ps P _ _ n _ J M shared B A _ Δ D kbig ω μ qghost ρ Vb Vs qedge hVs hqedge
    i0 v vmin η β T hω hωmass hμ hmass hη hμatom hghost hedge hq0 hq1 hρ0 hρ1 hv hvmin hV hD ht
    steps code u tag htag s history
  let _ := physicalMixedWordEventFintype (V := V) (ell := ell) n shared B A Δ D
  let _ := physicalDecoratedBigEventFintype (V := V) (ell := ell) n shared B A Δ D
  let bigrow (tag : Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K))) : ℝ :=
    ∑ e : PhysicalMixedDecoratedBigEvent n shared B A Δ D tag s.2,
      |physicalDecoratedBigWeight n shared B A Δ D ω μ qghost ρ Vb tag s.2 e| *
        physicalDecoratedCommonHistoryGain n shared B A Δ D steps code u.val tag s.2 e history *
        productLengthLyapunov v (physicalMixedDecoratedBigTarget n shared B A Δ D tag s.2 e)
  have hbig (i : I) :
      (∑ e : PhysicalMixedDecoratedBigEvent n shared B A Δ D (physicalHistoryTemplateTag i s.1.2 tag) s.2,
        |physicalDecoratedBigWeight n shared B A Δ D ω μ qghost ρ Vb (physicalHistoryTemplateTag i s.1.2 tag) s.2 e| *
          physicalDecoratedCommonHistoryGain n shared B A Δ D steps code u.val (physicalHistoryTemplateTag i s.1.2 tag) s.2 e history *
          productLengthLyapunov v (physicalMixedDecoratedBigTarget n shared B A Δ D (physicalHistoryTemplateTag i s.1.2 tag) s.2 e)) ≤
        (β ^ (∑ g, fullMixedCommonSelectedCount M B steps code u g) *
          fullMixedLengthRowFactor μ qghost ρ v vmin Vb T tag) * productLengthLyapunov v s.2 := by
    subst tag
    exact physical_history_template_owner_row_le n shared B A Δ D ω μ qghost ρ v vmin Vb η β
      hω hωmass hμ hmass hη hμatom hghost hedge hq0 hq1 hρ0 hρ1 hv hvmin hV hD T ht
      i s.1.2 steps u code s.2 history
  cases tag with
  | none =>
    have hb := hbig i0
    change bigrow none ≤ _ at hb
    have heq := physical_mixed_permutation_selected_row_eq n shared B A Δ D ω μ qghost ρ Vb
      kbig Vs qedge s (fun e =>
        physicalDecoratedCommonHistoryGain n shared B A Δ D steps code u.val none s.2 e history *
          productLengthLyapunov v (physicalMixedDecoratedBigTarget n shared B A Δ D none s.2 e))
    simp only [← mul_assoc] at heq
    change _ = bigrow none at heq
    exact heq.le.trans (by
      simpa only [physicalMixedCommonForestRowFactor, physicalMixedSmallRowFactor,
        fullMixedCommonForestRowFactor, full_mixed_common_selected_at_owner, one_mul] using hb)
  | some tag =>
    cases tag with
    | inl j =>
      have hb := hbig i0
      change bigrow (some (.inl j)) ≤ _ at hb
      have heq := physical_mixed_ghost_selected_row_eq n shared B A Δ D ω μ qghost ρ Vb
        kbig Vs qedge j s (fun e =>
          physicalDecoratedCommonHistoryGain n shared B A Δ D steps code u.val (some (.inl j)) s.2 e history *
            productLengthLyapunov v (physicalMixedDecoratedBigTarget n shared B A Δ D (some (.inl j)) s.2 e))
      simp only [← mul_assoc] at heq
      change _ = bigrow (some (.inl j)) at heq
      exact heq.le.trans (by
        simpa only [physicalMixedCommonForestRowFactor, physicalMixedSmallRowFactor,
          fullMixedCommonForestRowFactor, full_mixed_common_selected_at_owner, one_mul] using hb)
    | inr k =>
      have hb := hmix S I V K N Ps P n J M shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge
        hVs k (hqedge k) s steps code u.val history v (zero_lt_one.trans hv).le
        ((β ^ (∑ g, fullMixedCommonSelectedCount M B steps code u g) *
          fullMixedLengthRowFactor μ qghost ρ v vmin Vb T (some (.inr k))) * productLengthLyapunov v s.2)
        (fun i => hbig i)
      refine hb.trans_eq ?_
      simp only [physicalMixedCommonForestRowFactor, physicalMixedSmallRowFactor,
        fullMixedCommonForestRowFactor, full_mixed_common_selected_at_owner]
      ring
end Bounty
end
section
namespace Bounty
section Schedule
variable {S I V K : Type} {N : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : Fin N → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J →
    SharedActiveLabels P (shared i) → A i → Fin N → ℤ)
  (steps : List (Option (V ⊕ K)))
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
  (t : ℕ) (tag : Option (V ⊕ K))
  (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
  (e : PhysicalMixedWordEvent n shared B A Δ D tag s)
  (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_common_history_gain_after (ht : ¬t < steps.length) :
    physicalMixedCommonHistoryGain n shared B A Δ D steps code t tag s e history = 0 := by
  unfold physicalMixedCommonHistoryGain physicalMixedBigEventPullback physicalDecoratedCommonHistoryGain
  dsimp only
  rw [dif_neg ht]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_common_history_gain_other (ht : t < steps.length)
    (htag : tag ≠ steps.get ⟨t, ht⟩) :
    physicalMixedCommonHistoryGain n shared B A Δ D steps code t tag s e history = 0 := by
  unfold physicalMixedCommonHistoryGain physicalMixedBigEventPullback physicalDecoratedCommonHistoryGain
  dsimp only
  rw [dif_pos ht, physical_mixed_big_event_tag_erase, if_neg htag]
end Schedule
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Integral
variable {S I V K : Type} [Fintype S] [Fintype I] {N : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Type} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {J ell : ℕ} {M : Fin N → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type) [∀ i, Fintype (A i)]
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → Fin N → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ)
  (μ : ∀ g, P g → ℝ) (qghost : V → ℝ) (ρ : ℝ) (Vb : Fin N → ℝ)
  (Vs : S → ℝ) (qedge : K → ℝ)
  (steps : List (Option (V ⊕ K)))
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedCommonHistoryUpdate
    (t : ℕ) (tag : Option (V ⊕ K))
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
    (e : PhysicalMixedWordEvent n shared B A Δ D tag s)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) :=
  physicalMixedBigEventPullback n shared B A Δ D
    (fun tag history x e => physicalDecoratedCommonHistoryWrite n shared B A Δ D steps t tag x e history)
    tag history s e
variable (v vmin β C : ℝ) (T : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedHistoryRow (t : ℕ) (tag : Option (V ⊕ K))
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) : ℝ :=
  let _ := physicalMixedWordEventFintype (V := V) (ell := ell) n shared B A Δ D
  ∑ e : PhysicalMixedWordEvent n shared B A Δ D tag s,
    |physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge tag s e| *
      physicalMixedCommonHistoryGain n shared B A Δ D steps code t tag s e history *
      productLengthLyapunov v (physicalMixedWordTarget n shared B A Δ D kbig tag s e).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_history_integral_le_rank
    (hβ : 0 ≤ β) (hC : 0 ≤ C) (hρ : ρ < 1) (hv : 0 ≤ v)
    (hcode : ∀ i, fullMixedCommonIndexStage M B steps i = 0 → code i = none)
    (howner : ∀ (u : Fin steps.length) (tag : Option (V ⊕ K)), steps.get u = tag →
      ∀ s history,
      physicalMixedHistoryRow (ell := ell) n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge steps code v u.val tag s history ≤
        physicalMixedCommonForestRowFactor M B steps code μ qghost ρ v vmin Vb T β C
          (Fintype.card S) (Fintype.card I) u.val tag * productLengthLyapunov v s.2)
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
    (F : FiniteEventPath (PhysicalMixedWordEvent n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig) steps s → ℝ)
    {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ p, F p ≤ L * productLengthLyapunov v
      (finiteEventPathTerminal (PhysicalMixedWordEvent n shared B A Δ D)
        (physicalMixedWordTarget n shared B A Δ D kbig) steps s p).2) :
    let _ := physicalMixedWordEventFintype (V := V) (ell := ell) n shared B A Δ D
    finiteEventPathIntegral (PhysicalMixedWordEvent n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig)
      (fun tag s e => |physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge tag s e|)
      steps s (fun p => finiteEventHistoryFactor
        (PhysicalMixedWordEvent n shared B A Δ D) (physicalMixedWordTarget n shared B A Δ D kbig)
        (physicalMixedCommonHistoryUpdate n shared B A Δ D steps)
        (physicalMixedCommonHistoryGain n shared B A Δ D steps code) 0 steps s p history * F p) ≤
      β ^ birthForestRank code *
        (steps.map (physicalMixedSmallRowFactor C (Fintype.card S) (Fintype.card I))).prod *
        (steps.map (fullMixedLengthRowFactor μ qghost ρ v vmin Vb T)).prod *
        (L * productLengthLyapunov v s.2) := by
  let _ := physicalMixedWordEventFintype (V := V) (ell := ell) n shared B A Δ D
  have hfactor := physical_mixed_common_forest_row_factor_nonneg M B steps code μ qghost ρ v vmin Vb T β C
    (Fintype.card S) (Fintype.card I) hβ hC hρ hv
  have hrow : ∀ t tag s history,
      physicalMixedHistoryRow (ell := ell) n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge steps code v t tag s history ≤
        physicalMixedCommonForestRowFactor M B steps code μ qghost ρ v vmin Vb T β C
          (Fintype.card S) (Fintype.card I) t tag * productLengthLyapunov v s.2 := by
    intro t tag s history
    have hn := mul_nonneg (hfactor t tag) (productLengthLyapunov_nonneg hv s.2)
    by_cases ht : t < steps.length
    · by_cases htag : steps.get ⟨t, ht⟩ = tag
      · exact howner ⟨t, ht⟩ tag htag s history
      · have hz : ∀ e, physicalMixedCommonHistoryGain n shared B A Δ D steps code t tag s e history = 0 :=
          fun e => physical_mixed_common_history_gain_other n shared B A Δ D steps code t tag s e history ht (Ne.symm htag)
        simpa only [physicalMixedHistoryRow, hz, mul_zero, zero_mul, sum_const_zero] using hn
    · have hz : ∀ e, physicalMixedCommonHistoryGain n shared B A Δ D steps code t tag s e history = 0 :=
        fun e => physical_mixed_common_history_gain_after n shared B A Δ D steps code t tag s e history ht
      simpa only [physicalMixedHistoryRow, hz, mul_zero, zero_mul, sum_const_zero] using hn
  have hb := finite_event_history_integral_le_rows
    (PhysicalMixedWordEvent n shared B A Δ D) (physicalMixedWordTarget n shared B A Δ D kbig)
    (fun tag s e => |physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge tag s e|)
    (physicalMixedCommonHistoryUpdate n shared B A Δ D steps)
    (physicalMixedCommonHistoryGain n shared B A Δ D steps code)
    (fun _ _ _ => abs_nonneg _) (physical_mixed_common_history_gain_nonneg n shared B A Δ D steps code)
    (fun s => productLengthLyapunov v s.2)
    (physicalMixedCommonForestRowFactor M B steps code μ qghost ρ v vmin Vb T β C (Fintype.card S) (Fintype.card I))
    hfactor hrow 0 steps s history F hL hF
  rw [physical_mixed_common_forest_row_factor_product M B steps code μ qghost ρ v vmin Vb T β C
    (Fintype.card S) (Fintype.card I) hcode] at hb
  exact hb
end Integral
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
end
