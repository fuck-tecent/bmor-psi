import Conjectures.Erdos.P1057.Part079

universe u uA uE uF uG uJ uK uP uX uY v w z

section
open scoped Topology BigOperators Classical
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_mixed_history_integral_bound {qmax vs : ℝ}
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
      0 ≤ β →
      ∀ (steps : List (Option (V ⊕ K)))
      (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
      (_hcode : ∀ i, fullMixedCommonIndexStage M B steps i = 0 → code i = none)
      (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
      (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
      (F : FiniteEventPath (PhysicalMixedWordEvent n shared B A Δ D)
        (physicalMixedWordTarget n shared B A Δ D kbig) steps s → ℝ)
      (Lbound : ℝ), 0 ≤ Lbound →
      (∀ p, F p ≤ Lbound * productLengthLyapunov v
        (finiteEventPathTerminal (PhysicalMixedWordEvent n shared B A Δ D)
          (physicalMixedWordTarget n shared B A Δ D kbig) steps s p).2) →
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
          (Lbound * productLengthLyapunov v s.2) := by
  obtain ⟨C, hC, howner⟩ := exists_physical_mixed_owner_row_bound hqmax0 hqmax1 hvs ell
  refine ⟨C, hC, ?_⟩
  intro S I V K N _ _ Ps P _ _ n _ J M shared B A _ Δ D kbig ω μ qghost ρ Vb Vs qedge hVs hqedge
    i0 v vmin η β T hω hωmass hμ hmass hη hμatom hghost hedge hq0 hq1 hρ0 hρ1 hv hvmin hV hD ht
    hβ steps code hcode s history F Lbound hL hF
  exact physical_mixed_history_integral_le_rank n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge
    steps code v vmin β C T hβ (le_trans zero_le_one hC) hρ1 (zero_lt_one.trans hv).le hcode
    (fun u tag htag s history => howner S I V K N Ps P n J M shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge
      hVs hqedge i0 v vmin η β T hω hωmass hμ hmass hη hμatom hghost hedge hq0 hq1 hρ0 hρ1 hv hvmin hV hD ht
      steps code u tag htag s history)
    s history F hL hF
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Integral
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  [∀ g (p : P (e.symm g).val), NeZero p.val]
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J)) (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootHistoryIntegral
    (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) →
      Option ((g : Fin M) × P (e.symm g).val))
    (F : PhysicalRootMixedPath (n := n) groups e patterns C k s → ℝ) : ℝ :=
  @finiteEventPathIntegral _ _ (PhysicalRootMixedEvent groups e patterns C k)
    (physicalMixedWordEventFintype
      (fun g (p : P (e.symm g).val) => p.val)
      (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
      (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val)))
    (physicalRootMixedTarget groups e patterns C k)
    (fun tag s ev => |physicalMixedWordWeight
      (fun g (p : P (e.symm g).val) => p.val)
      (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
      (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      (fun (i : patterns) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) aux)
      (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val)
      (fun s : ↥groupsᶜ => V s.val) (fun _ => q) tag s ev|)
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) s
    (fun p => finiteEventHistoryFactor (PhysicalRootMixedEvent groups e patterns C k)
      (physicalRootMixedTarget groups e patterns C k)
      (physicalMixedCommonHistoryUpdate
        (fun g (p : P (e.symm g).val) => p.val)
        (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
        (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
        (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
        (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))
      (physicalMixedCommonHistoryGain
        (fun g (p : P (e.symm g).val) => p.val)
        (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
        (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
        (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
        (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) code)
      0 ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) s p history * F p)
end Integral
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_root_scaled_history_integral_bound {qmax vs : ℝ}
    (hqmax0 : 0 ≤ qmax) (hqmax1 : qmax < 1) (hvs : 0 < vs) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧
    ∀ (I : Type) (N M J n B : ℕ) (P : Fin N → Finset ℕ)
      (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
      [∀ g (p : P (e.symm g).val), NeZero p.val]
      (patterns : Finset I) (C : I → Fin N → Finset (Fin J)) (k : ℕ → I → ℤ)
      (V : Fin N → ℝ) (q : ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ)
      (retention : Fin (n + 2) → ℝ) (ρ : ℝ),
      (∀ s : ↥groupsᶜ, vs ≤ V s.val) → Real.sqrt q ≤ qmax →
      ∀ (_i0 : patterns) (v vmin : ℝ) (η : Fin M → ℝ) (τ : ℝ) (T : ℕ),
      (∀ g, ∑ p ∈ P (e.symm g).val, 1 / (p : ℝ) = V (e.symm g).val) →
      (∀ g p, 0 ≤ β g p / V (e.symm g).val) →
      (∀ g, ∑ p, β g p / V (e.symm g).val ≤ 2) →
      (∀ g, 0 ≤ η g) → (∀ g p, β g p / V (e.symm g).val ≤ η g) →
      (∀ j g, (|(1 - retention j) * V (e.symm g).val / ρ| * η g) * v ≤ τ) →
      (∀ g, η g ≤ τ) → (∀ j, 0 ≤ retention j) → (∀ j, retention j ≤ 1) →
      0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ V (e.symm g).val) →
      (∀ j, retention j / ρ ^ 2 + ((1 - retention j) / ρ) / v ≤ 1) →
      (∀ (i : patterns) g, (physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))ᶜ.card ≤ T) →
      0 ≤ τ →
      ∀ (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B)),
      (∀ i, fullMixedCommonIndexStage (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) i = 0 → code i = none) →
      ∀ (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e)
      (history : Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) →
        Option ((g : Fin M) × P (e.symm g).val))
      (F : PhysicalRootMixedPath (n := n) groups e patterns C k s → ℝ)
      (Lbound : ℝ), 0 ≤ Lbound →
      (∀ p, F p ≤ Lbound) →
      physicalRootHistoryIntegral groups e patterns C k V q β retention ρ code s history F ≤
        τ ^ birthForestRank code *
          (((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))).map
            (physicalMixedSmallRowFactor A groupsᶜ.card patterns.card)).prod *
          (((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))).map
            (fullMixedLengthRowFactor (fun g p => β g p / V (e.symm g).val)
              retention ρ v vmin (fun g => V (e.symm g).val) T)).prod *
          (Lbound * productLengthLyapunov v s.2) := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_mixed_history_integral_bound hqmax0 hqmax1 hvs ell
  refine ⟨A, hA, ?_⟩
  intro I N M J n B P groups e _ patterns C k V q β retention ρ hVs hq i0 v vmin η τ T
    hMass hμ hmass hη hμatom hghost hedge hq0 hq1 hρ0 hρ1 hv hvmin hV hD ht hτ
    code hcode s history F Lbound hL hF
  have hVpos : ∀ g, 0 < V (e.symm g).val := fun g => hvmin.trans_le (hV g)
  have h := hbound ↥groupsᶜ ↥patterns (Fin (n + 2)) (Fin (n + 1)) M
    (fun s => P s.val) (fun g => ↥(P (e.symm g).val))
    (fun g (p : P (e.symm g).val) => p.val) J (fun _ => J + ell)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (i : patterns) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) aux)
    (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val)
    (fun s : ↥groupsᶜ => V s.val) (fun _ => q) hVs (fun _ => hq) i0 v vmin η τ T
    (fun i _ a => physical_aux_mass_nonneg _ _ (fun g => (hVpos g).le) a)
    (fun i _ => (physical_aux_mass_sum _ _ hVpos hMass).le)
    hμ hmass hη hμatom hghost hedge hq0 hq1 hρ0 hρ1 hv hvmin hV hD ht hτ
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) code hcode s history F Lbound
    hL (fun p => (hF p).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (productLengthLyapunov_one_le hv.le _) hL))
  simp only [Fintype.card_coe] at h
  convert h using 1
  rfl
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootEffectiveForestResidual
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (path : PhysicalEffectivePlannedBigPath
      (fun (i : patterns) g => C i.val (e.symm g).val)
      (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
      pl.1 pl.2 x) : ℂ :=
  let Cb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      fun g => C key.2.1.val (e.symm g).val
  let kb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      k (n - key.1.val) key.2.1.val * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
  let steps := physicalMixedBigSteps
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2
  let sizes := fun g (p : P (e.symm g).val) => p.val
  let shared := fun key g => physicalFullSharedIndices (ell := ell) (Cb key g)
  let aux := fun key (_ : SharedActiveLabels (fun g => ↥(P (e.symm g).val)) (shared key)) =>
    PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key)
  let delta := fun key => physicalFullEdgeDelta (P := fun g => P (e.symm g).val) (ell := ell) (Cb key) (kb key)
  let displacement := fun key => physicalFullEdgeD (P := fun g => P (e.symm g).val) (ell := ell) (Cb key)
  let omega := fun key (_ : SharedActiveLabels (fun g => ↥(P (e.symm g).val)) (shared key)) (a : PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key)) =>
    physicalAuxMass (fun g => V (e.symm g).val) (Cb key) a
  finiteEventLocalPhase (FullPermutationMixedEvent sizes shared B aux delta displacement)
    (fullPermutationMixedEventTarget sizes shared B aux delta displacement)
    (fullMixedBirthResidualPhase sizes shared B aux delta displacement
      (physicalFullCombinedEdgePhase Cb kb omega β ρ (fun g => V (e.symm g).val) (fun _ => 0)
        (physicalRootKeyCoefficient groups e patterns C hC ζ k K θ))) steps x path
variable
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootForestResidual
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e)
    (path : PhysicalRootMixedPath (n := n) groups e patterns C k s) : ℂ :=
  let z := physicalRootMixedPackingEquiv groups e patterns C k s.1.1 s.1.2 s.2 path
  physicalRootEffectiveForestResidual groups e patterns C hC k (s.1.2, z.1)
    V ζ K θ β ρ s.2
    (physicalRootPlannedEffectiveEquiv groups e patterns C k hPs hPb hdis
      (s.1.2, z.1) s.2 z.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootForestHistoryFactor
    (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e)
    (path : PhysicalRootMixedPath (n := n) groups e patterns C k s) : ℝ :=
  let sizes := fun g (p : P (e.symm g).val) => p.val
  let shared := fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)
  let aux := fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val)
    (fun g => C i.val (e.symm g).val)
  let delta := fun (j : Fin (n + 1)) (i : patterns) =>
    physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val)
  let displacement := fun (_ : Fin (n + 1)) (i : patterns) =>
    physicalMixedEdgeD (fun g => C i.val (e.symm g).val)
  let steps := (List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))
  finiteEventHistoryFactor (PhysicalRootMixedEvent groups e patterns C k)
    (physicalRootMixedTarget groups e patterns C k)
    (physicalMixedCommonHistoryUpdate sizes shared B aux delta displacement steps)
    (physicalMixedCommonHistoryGain sizes shared B aux delta displacement steps code)
    0 steps s path (fullMixedCommonHistorySeed sizes B steps s.2 (fun _ => none))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootForestOriginalWeight
    (tag : Option (Fin (n + 2) ⊕ Fin (n + 1)))
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e)
    (event : PhysicalRootMixedEvent groups e patterns C k tag s) : ℝ :=
  physicalMixedWordWeight (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (i : patterns) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) aux)
    (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val)
    (fun s : ↥groupsᶜ => V s.val) (fun _ => q) tag s event
end Root
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_history_factor_rel_on
    {K X H H' : Type*} (E : K → X → Type*) (target : ∀ k x, E k x → X)
    (update : ∀ (_t : ℕ) k x, E k x → H → H)
    (update' : ∀ (_t : ℕ) k x, E k x → H' → H')
    (gain : ∀ (_t : ℕ) k x, E k x → H → ℝ)
    (gain' : ∀ (_t : ℕ) k x, E k x → H' → ℝ)
    (R : H → H' → Prop) (Good : ℕ → K → Prop)
    (hupdate : ∀ t k x e h h', Good t k → R h h' →
      R (update t k x e h) (update' t k x e h'))
    (hgain : ∀ t k x e h h', Good t k → R h h' →
      gain t k x e h = gain' t k x e h')
    (t : ℕ) (ks : List K)
    (hks : ∀ u : Fin ks.length, Good (t + u.val) (ks.get u))
    (x : X) (p : FiniteEventPath E target ks x) (h : H) (h' : H') (hh : R h h') :
    finiteEventHistoryFactor E target update gain t ks x p h =
      finiteEventHistoryFactor E target update' gain' t ks x p h' := by
  induction ks generalizing t x h h' with
  | nil => rfl
  | cons k ks ih =>
    rcases p with ⟨e,p⟩
    have hk : Good t k := by simpa using hks ⟨0, by simp⟩
    have htail : ∀ u : Fin ks.length, Good (t + 1 + u.val) (ks.get u) := by
      intro u
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hks u.succ
    simp only [finiteEventHistoryFactor]
    rw [hgain t k x e h h' hk hh]
    exact congrArg (gain' t k x e h' * ·)
      (ih (t + 1) htail _ p _ _ (hupdate t k x e h h' hk hh))
end Bounty
end
section
namespace Bounty
section Factor
variable {S I V K : Type} {N : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : Fin N → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J →
    SharedActiveLabels P (shared i) → A i → Fin N → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_plan_common_history_factor
    (tags : List (Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K))))
    (steps : List (Option (V ⊕ K)))
    (hshape : fullMixedCommonShape M B tags = fullMixedCommonShape M B steps)
    (htags : ∀ u : Fin tags.length, physicalMixedBigTagErase (tags.get u) =
      steps.get (Fin.cast (congrArg Sigma.fst hshape) u))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B tags)))
    (code' : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (hc : HEq code code')
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FiniteEventPath (PhysicalMixedDecoratedBigEvent n shared B A Δ D)
      (physicalMixedDecoratedBigTarget n shared B A Δ D) tags x)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B tags)) → Option (Sigma P))
    (history' : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
    (hh : HEq history history') :
    finiteEventHistoryFactor (PhysicalMixedDecoratedBigEvent n shared B A Δ D)
      (physicalMixedDecoratedBigTarget n shared B A Δ D)
      (physicalDecoratedPlanHistoryUpdate n shared B A Δ D tags)
      (physicalDecoratedPlanHistoryGain n shared B A Δ D tags code)
      0 tags x p history =
    finiteEventHistoryFactor (PhysicalMixedDecoratedBigEvent n shared B A Δ D)
      (physicalMixedDecoratedBigTarget n shared B A Δ D)
      (physicalDecoratedCommonHistoryWrite n shared B A Δ D steps)
      (physicalDecoratedCommonHistoryGain n shared B A Δ D steps code')
      0 tags x p history' := by
  refine finite_event_history_factor_rel_on
    (PhysicalMixedDecoratedBigEvent n shared B A Δ D)
    (physicalMixedDecoratedBigTarget n shared B A Δ D)
    (physicalDecoratedPlanHistoryUpdate n shared B A Δ D tags)
    (physicalDecoratedCommonHistoryWrite n shared B A Δ D steps)
    (physicalDecoratedPlanHistoryGain n shared B A Δ D tags code)
    (physicalDecoratedCommonHistoryGain n shared B A Δ D steps code')
    (fun h h' => HEq h h') (fun t tag => ∃ u : Fin tags.length, u.val = t ∧ tags.get u = tag)
    ?_ ?_ 0 tags ?_ x p history history' hh
  · intro t tag x e h h' ht hh
    rcases ht with ⟨u, rfl, rfl⟩
    have huv : HEq u (Fin.cast (congrArg Sigma.fst hshape) u) :=
      (Fin.heq_ext_iff (congrArg Sigma.fst hshape)).2 rfl
    exact physical_plan_history_update_heq n shared B A Δ D tags steps hshape u
      (Fin.cast (congrArg Sigma.fst hshape) u) huv (htags u) x e h h' hh
  · intro t tag x e h h' ht hh
    rcases ht with ⟨u, rfl, rfl⟩
    have huv : HEq u (Fin.cast (congrArg Sigma.fst hshape) u) :=
      (Fin.heq_ext_iff (congrArg Sigma.fst hshape)).2 rfl
    exact physical_plan_history_gain_eq n shared B A Δ D tags steps hshape u
      (Fin.cast (congrArg Sigma.fst hshape) u) huv (htags u) x e h h' hh code code' hc
  · intro u
    exact ⟨u, (Nat.zero_add _).symm, rfl⟩
end Factor
end Bounty
end
section
open scoped Classical
namespace Bounty
section Mask
variable {S I V K : Type} {N : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : Fin N → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J →
    SharedActiveLabels P (shared i) → A i → Fin N → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_plan_common_history_mask
    (steps : List (Option (V ⊕ K))) (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (I := I) steps)
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (hcode : ∀ i, fullMixedCommonIndexStage M B (physicalMixedBigSteps steps L pl) i = 0 →
      (physicalMixedCommonForestEquiv M B steps L pl).symm code i = none)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FiniteEventPath (PhysicalMixedDecoratedBigEvent n shared B A Δ D)
      (physicalMixedDecoratedBigTarget n shared B A Δ D) (physicalMixedBigSteps steps L pl) x)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B (physicalMixedBigSteps steps L pl))) → Option (Sigma P))
    (history' : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
    (hh : HEq history history') :
    finiteEventHistoryFactor (PhysicalMixedDecoratedBigEvent n shared B A Δ D)
      (physicalMixedDecoratedBigTarget n shared B A Δ D)
      (physicalDecoratedCommonHistoryWrite n shared B A Δ D steps)
      (physicalDecoratedCommonHistoryGain n shared B A Δ D steps code)
      0 (physicalMixedBigSteps steps L pl) x p
      (fullMixedCommonHistorySeed n B steps x history') =
    if birthForestCompatible
      (fun i => fullMixedCommonBirthPerformed n
        (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => shared key.2.1) B
        (fun key _ => A key.2.1)
        (fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
        (fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
        (physicalMixedBigSteps steps L pl) x p
        (fullMixedCommonBirthOrder M B (physicalMixedBigSteps steps L pl) i))
      (fun i => fullMixedCommonBirthLabel n
        (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => shared key.2.1) B
        (fun key _ => A key.2.1)
        (fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
        (fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
        (physicalMixedBigSteps steps L pl) x p
        (fullMixedCommonBirthOrder M B (physicalMixedBigSteps steps L pl) i))
      ((physicalMixedCommonForestEquiv M B steps L pl).symm code)
    then 1 else 0 := by
  have hs := physical_mixed_big_common_shape M B steps L pl
  have hc : HEq ((physicalMixedCommonForestEquiv M B steps L pl).symm code) code :=
    cast_heq _ code
  have hhseed : HEq
      (fullMixedCommonHistorySeed n B (physicalMixedBigSteps steps L pl) x history)
      (fullMixedCommonHistorySeed n B steps x history') := by
    rw [full_mixed_common_history_seed_shape, full_mixed_common_history_seed_shape]
    exact full_mixed_shape_history_seed_heq n B hs x hh
  have hfactor := physical_plan_common_history_factor n shared B A Δ D
    (physicalMixedBigSteps steps L pl) steps hs
    (physical_mixed_big_tag_at_position M B steps L pl)
    ((physicalMixedCommonForestEquiv M B steps L pl).symm code) code hc x p
    (fullMixedCommonHistorySeed n B (physicalMixedBigSteps steps L pl) x history)
    (fullMixedCommonHistorySeed n B steps x history') hhseed
  rw [← hfactor]
  exact full_mixed_common_forest_history_factor n _ B _ _ _
    (physicalMixedBigSteps steps L pl) _ hcode x p history
end Mask
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_history_factor_eq_complex_ledger
    {K X H : Type*} (E : K → X → Type*)
    (target : ∀ k x, E k x → X)
    (update : ∀ (_t : ℕ) k x, E k x → H → H)
    (gain : ∀ (_t : ℕ) k x, E k x → H → ℝ)
    (t : ℕ) (steps : List K) (x : X) (p : FiniteEventPath E target steps x) (h : H) :
    (finiteEventHistoryFactor E target update gain t steps x p h : ℂ) =
      deterministicLedgerPhase E target
        (fun k (th : ℕ × H) x e => (th.1 + 1, update th.1 k x e th.2))
        (fun k (th : ℕ × H) x e => (gain th.1 k x e th.2 : ℂ)) steps (t, h) x p := by
  induction steps generalizing t x h with
  | nil => rfl
  | cons k steps ih =>
    rcases p with ⟨e, p⟩
    simp only [finiteEventHistoryFactor, deterministicLedgerPhase, Complex.ofReal_mul]
    exact congrArg ((gain t k x e h : ℂ) * ·) (ih (t + 1) _ p _)
section Packing
variable {S G I V K H : Type} [Fintype S]
  {Ps : S → Finset ℕ} {P : G → Type}
  (n : ∀ g, P g → ℕ)
  {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J →
    SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (update : ∀ (_t : ℕ) tag,
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    PhysicalMixedDecoratedBigEvent (V := V) (ell := ell) n shared B A Δ D tag x → H → H)
  (gain : ∀ (_t : ℕ) tag,
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    PhysicalMixedDecoratedBigEvent (V := V) (ell := ell) n shared B A Δ D tag x → H → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_indexed_history_pack
    (t : ℕ) (ks : List (Option (V ⊕ K))) (h : H)
    (r : PhysicalResidues Ps) (L : PhysicalMarkLists Ps J ell)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (z : Σ pl : PhysicalMixedSmallPlan (I := I) ks,
      PhysicalMixedPlannedBigPath n shared B A Δ D ks L pl x) :
    finiteEventHistoryFactor
      (PhysicalMixedWordEvent n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig)
      (fun t tag s e h => physicalMixedBigEventPullback n shared B A Δ D
        (fun tag h x e => update t tag x e h) tag h s e)
      (fun t tag s e h => physicalMixedBigEventPullback n shared B A Δ D
        (fun tag h x e => gain t tag x e h) tag h s e)
      t ks ((r, L), x) (physicalMixedPathPack n shared B A Δ D kbig ks r L x z) h =
    finiteEventHistoryFactor
      (PhysicalMixedDecoratedBigEvent n shared B A Δ D)
      (physicalMixedDecoratedBigTarget n shared B A Δ D)
      update gain t (physicalMixedBigSteps ks L z.1) x z.2 h := by
  apply Complex.ofReal_injective
  rw [finite_event_history_factor_eq_complex_ledger]
  exact (physical_mixed_projected_history_pack n shared B A Δ D kbig
    (fun tag (th : ℕ × H) x e => (th.1 + 1, update th.1 tag x e th.2))
    (fun tag (th : ℕ × H) x e => (gain th.1 tag x e th.2 : ℂ)) ks (t, h) r L x z).trans
    (finite_event_history_factor_eq_complex_ledger
      (PhysicalMixedDecoratedBigEvent n shared B A Δ D)
      (physicalMixedDecoratedBigTarget n shared B A Δ D) update gain t
      (physicalMixedBigSteps ks L z.1) x z.2 h).symm
end Packing
end Bounty
end
section
namespace Bounty
section Packing
variable {S I V K : Type} [Fintype S] {N : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : Fin N → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J →
    SharedActiveLabels P (shared i) → A i → Fin N → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
end Packing
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_shape_initial_condition_iff {N : ℕ} (M : Fin N → ℕ)
    {shape shape' : FullMixedCommonShapeData N} (hs : shape = shape')
    {code : BirthForestCode (Fintype.card (FullMixedCommonShapeAddress M shape))}
    {code' : BirthForestCode (Fintype.card (FullMixedCommonShapeAddress M shape'))}
    (hc : HEq code code') :
    (∀ i, fullMixedShapeIndexStage M shape i = 0 → code i = none) ↔
      (∀ i, fullMixedShapeIndexStage M shape' i = 0 → code' i = none) := by
  cases hs
  cases eq_of_heq hc
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_plan_initial_condition_iff
    {S I V K : Type} {Ps : S → Finset ℕ} {J ell N : ℕ}
    (M : Fin N → ℕ) (B : ℕ) (steps : List (Option (V ⊕ K)))
    (L : PhysicalMarkLists Ps J ell) (pl : PhysicalMixedSmallPlan (I := I) steps)
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps))) :
    (∀ i, fullMixedCommonIndexStage M B (physicalMixedBigSteps steps L pl) i = 0 →
      ((physicalMixedCommonForestEquiv M B steps L pl).symm code) i = none) ↔
      (∀ i, fullMixedCommonIndexStage M B steps i = 0 → code i = none) := by
  rw [full_mixed_index_stage_shape, full_mixed_index_stage_shape]
  exact full_mixed_shape_initial_condition_iff M
    (physical_mixed_big_common_shape M B steps L pl) (cast_heq _ code)
end Bounty
end
section
open scoped Classical
namespace Bounty
section PackedMask
variable {S I V K : Type} [Fintype S] {N : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : Fin N → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J →
    SharedActiveLabels P (shared i) → A i → Fin N → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_packed_history_mask
    (steps : List (Option (V ⊕ K)))
    (r : PhysicalResidues Ps) (L : PhysicalMarkLists Ps J ell)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (z : Σ pl : PhysicalMixedSmallPlan (I := I) steps,
      PhysicalMixedPlannedBigPath n shared B A Δ D steps L pl x)
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (hcode : ∀ i, fullMixedCommonIndexStage M B steps i = 0 → code i = none)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B
      (physicalMixedBigSteps steps L z.1))) → Option (Sigma P))
    (history' : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
    (hh : HEq history history') :
    finiteEventHistoryFactor
      (PhysicalMixedWordEvent n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig)
      (fun t tag s e h => physicalMixedBigEventPullback n shared B A Δ D
        (fun tag h x e => physicalDecoratedCommonHistoryWrite n shared B A Δ D
          steps t tag x e h) tag h s e)
      (physicalMixedCommonHistoryGain n shared B A Δ D steps code)
      0 steps ((r, L), x) (physicalMixedPathPack n shared B A Δ D kbig steps r L x z)
      (fullMixedCommonHistorySeed n B steps x history') =
    if birthForestCompatible
      (fun i => fullMixedCommonBirthPerformed n
        (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell)
          (I := I) (K := K) => shared key.2.1) B
        (fun key _ => A key.2.1)
        (fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
        (fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
        (physicalMixedBigSteps steps L z.1) x z.2
        (fullMixedCommonBirthOrder M B (physicalMixedBigSteps steps L z.1) i))
      (fun i => fullMixedCommonBirthLabel n
        (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell)
          (I := I) (K := K) => shared key.2.1) B
        (fun key _ => A key.2.1)
        (fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
        (fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
        (physicalMixedBigSteps steps L z.1) x z.2
        (fullMixedCommonBirthOrder M B (physicalMixedBigSteps steps L z.1) i))
      ((physicalMixedCommonForestEquiv M B steps L z.1).symm code)
    then 1 else 0 := by
  have hplan := (physical_mixed_plan_initial_condition_iff M B steps L z.1 code).2 hcode
  have hpack := physical_mixed_indexed_history_pack n shared B A Δ D kbig
    (physicalDecoratedCommonHistoryWrite n shared B A Δ D steps)
    (physicalDecoratedCommonHistoryGain n shared B A Δ D steps code)
    0 steps (fullMixedCommonHistorySeed n B steps x history') r L x z
  exact hpack.trans (physical_plan_common_history_mask n shared B A Δ D
    steps L z.1 code hplan x z.2 history history' hh)
end PackedMask
end Bounty
end
section
open scoped Classical
namespace Bounty
section ZeroSeed
variable {S I V K : Type} [Fintype S] {N : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : Fin N → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J →
    SharedActiveLabels P (shared i) → A i → Fin N → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (steps : List (Option (V ⊕ K)))
  (r : PhysicalResidues Ps) (L : PhysicalMarkLists Ps J ell)
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
  (z : Σ pl : PhysicalMixedSmallPlan (I := I) steps,
    PhysicalMixedPlannedBigPath n shared B A Δ D steps L pl x)
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_packed_history_zero_seed
    (hcode : ∀ i, fullMixedCommonIndexStage M B steps i = 0 → code i = none) :
    finiteEventHistoryFactor
      (PhysicalMixedWordEvent n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig)
      (fun t tag s e h => physicalMixedBigEventPullback n shared B A Δ D
        (fun tag h x e => physicalDecoratedCommonHistoryWrite n shared B A Δ D
          steps t tag x e h) tag h s e)
      (physicalMixedCommonHistoryGain n shared B A Δ D steps code)
      0 steps ((r, L), x) (physicalMixedPathPack n shared B A Δ D kbig steps r L x z)
      (fullMixedCommonHistorySeed n B steps x (fun _ => none)) =
    if birthForestCompatible
      (fun i => fullMixedCommonBirthPerformed n
        (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell)
          (I := I) (K := K) => shared key.2.1) B
        (fun key _ => A key.2.1)
        (fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
        (fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
        (physicalMixedBigSteps steps L z.1) x z.2
        (fullMixedCommonBirthOrder M B (physicalMixedBigSteps steps L z.1) i))
      (fun i => fullMixedCommonBirthLabel n
        (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell)
          (I := I) (K := K) => shared key.2.1) B
        (fun key _ => A key.2.1)
        (fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
        (fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
        (physicalMixedBigSteps steps L z.1) x z.2
        (fullMixedCommonBirthOrder M B (physicalMixedBigSteps steps L z.1) i))
      ((physicalMixedCommonForestEquiv M B steps L z.1).symm code)
    then 1 else 0 := by
  have hnone (a b : ℕ) (h : a = b) :
      HEq (fun _ : Fin a => (none : Option (Sigma P)))
        (fun _ : Fin b => (none : Option (Sigma P))) := by
    subst b
    rfl
  exact physical_mixed_packed_history_mask n shared B A Δ D kbig steps r L x z code
    hcode (fun _ => none) (fun _ => none)
    (hnone _ _ (physical_mixed_big_common_card M B steps L z.1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_packed_history_zero_seed_nonneg
    (hcode : ∀ i, fullMixedCommonIndexStage M B steps i = 0 → code i = none) :
    0 ≤ finiteEventHistoryFactor
      (PhysicalMixedWordEvent n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig)
      (fun t tag s e h => physicalMixedBigEventPullback n shared B A Δ D
        (fun tag h x e => physicalDecoratedCommonHistoryWrite n shared B A Δ D
          steps t tag x e h) tag h s e)
      (physicalMixedCommonHistoryGain n shared B A Δ D steps code)
      0 steps ((r, L), x) (physicalMixedPathPack n shared B A Δ D kbig steps r L x z)
      (fullMixedCommonHistorySeed n B steps x (fun _ => none)) := by
  rw [physical_mixed_packed_history_zero_seed n shared B A Δ D kbig steps r L x z code hcode]
  split_ifs <;> norm_num
end ZeroSeed
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
variable
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_forest_residual_pack
    (r0 : PhysicalResidues (fun t : ↥groupsᶜ => P t.val))
    (L : PhysicalMarkLists (fun t : ↥groupsᶜ => P t.val) J ell)
    (sp : PhysicalMixedSmallPlan (Ps := fun t : ↥groupsᶜ => P t.val)
      (J := J) (ell := ell) (I := patterns)
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (path : PhysicalRootPlannedPath groups e patterns C k (L, sp) x) :
    physicalRootForestResidual groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis
      ((r0, L), x) ((physicalRootMixedPackingEquiv groups e patterns C k r0 L x).symm ⟨sp, path⟩) =
    physicalRootEffectiveForestResidual groups e patterns C hC k (L, sp) V ζ K θ β ρ x
      (physicalRootPlannedEffectiveEquiv groups e patterns C k hPs hPb hdis (L, sp) x path) := by
  unfold physicalRootForestResidual
  have h := (physicalRootMixedPackingEquiv groups e patterns C k r0 L x).apply_symm_apply ⟨sp, path⟩
  exact congrArg (fun z : Σ sp : PhysicalMixedSmallPlan
      (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns)
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))),
      PhysicalRootPlannedPath groups e patterns C k (L, sp) x =>
    physicalRootEffectiveForestResidual groups e patterns C hC k (L, z.1) V ζ K θ β ρ x
      (physicalRootPlannedEffectiveEquiv groups e patterns C k hPs hPb hdis (L, z.1) x z.2)) h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_forest_history_nonneg
    (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (hcode : ∀ i, fullMixedCommonIndexStage (fun _ : Fin M => J + ell) B
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) i = 0 → code i = none)
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e)
    (path : PhysicalRootMixedPath (n := n) groups e patterns C k s) :
    0 ≤ physicalRootForestHistoryFactor groups e patterns C k code s path := by
  let z := physicalRootMixedPackingEquiv groups e patterns C k s.1.1 s.1.2 s.2 path
  have h := physical_mixed_packed_history_zero_seed_nonneg
    (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
    s.1.1 s.1.2 s.2 z code hcode
  change 0 ≤ physicalRootForestHistoryFactor groups e patterns C k code s
    ((physicalRootMixedPackingEquiv groups e patterns C k s.1.1 s.1.2 s.2).symm z) at h
  have hz : (physicalRootMixedPackingEquiv groups e patterns C k s.1.1 s.1.2 s.2).symm z = path :=
    (physicalRootMixedPackingEquiv groups e patterns C k s.1.1 s.1.2 s.2).symm_apply_apply path
  rw [hz] at h
  exact h
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
section Birth
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  (n : ∀ g, P g → ℕ) {M : Fin N → ℕ}
  (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ Δ' D D' : ∀ k c, A k c → Fin N → ℤ)
  (hΔ : ∀ k, Δ k = Δ' k)
  (hD : ∀ k c a g p, ((n g p : ℤ) ∣ D k c a g ↔ (n g p : ℤ) ∣ D' k c a g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_parameter_common_path_label
    (steps : List (Option (J ⊕ K)))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps x)
    (a : FullMixedCommonStepAddress M B steps) :
    fullMixedCommonPathBirthLabel n S B A Δ' D' steps x
      (fullPermutationParameterPathEquiv n S B A Δ Δ' D D' hΔ hD steps x p) a =
      fullMixedCommonPathBirthLabel n S B A Δ D steps x p a := by
  rcases a with ⟨i, a⟩
  rw [full_mixed_common_path_label_occurrence, full_mixed_common_path_label_occurrence]
  have hh := finite_event_path_equiv_occurrence
    (FullPermutationMixedEvent n S B A Δ D) (FullPermutationMixedEvent n S B A Δ' D')
    (fullPermutationMixedEventTarget n S B A Δ D) (fullPermutationMixedEventTarget n S B A Δ' D')
    id (fullPermutationParameterEventEquiv n S B A Δ Δ' D D' hΔ hD)
    (fun tag x e => (full_permutation_parameter_target n S B A Δ Δ' D D' hΔ hD tag x e).symm)
    steps x p i
  change finiteEventPathOccurrence _ _ steps x
    (fullPermutationParameterPathEquiv n S B A Δ Δ' D D' hΔ hD steps x p) i = _ at hh
  rw [hh]
  dsimp only
  exact full_permutation_parameter_common_birth_label n S B A Δ Δ' D D' hΔ hD _ _ _ a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_parameter_common_total_label
    (steps : List (Option (J ⊕ K)))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps x)
    (a : FullMixedCommonBirthAddress M B steps) :
    fullMixedCommonBirthLabel n S B A Δ' D' steps x
      (fullPermutationParameterPathEquiv n S B A Δ Δ' D D' hΔ hD steps x p) a =
      fullMixedCommonBirthLabel n S B A Δ D steps x p a := by
  cases a with
  | inl a => rfl
  | inr a =>
    exact full_permutation_parameter_common_path_label n S B A Δ Δ' D D' hΔ hD steps x p a
end Birth
end Bounty
end
section
namespace Bounty
section Parameters
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  (n : ∀ g, P g → ℕ) {M : Fin N → ℕ}
  (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ Δ' D D' : ∀ k c, A k c → Fin N → ℤ)
  (hΔ : ∀ k, Δ k = Δ' k)
  (hD : ∀ k c a g p, ((n g p : ℤ) ∣ D k c a g ↔ (n g p : ℤ) ∣ D' k c a g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_parameter_forest_compatible
    (steps : List (Option (J ⊕ K)))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps x)
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps))) :
    birthForestCompatible
      (fullMixedCommonIndexedPerformed n S B A Δ' D' steps x
        (fullPermutationParameterPathEquiv n S B A Δ Δ' D D' hΔ hD steps x p))
      (fun i => fullMixedCommonBirthLabel n S B A Δ' D' steps x
        (fullPermutationParameterPathEquiv n S B A Δ Δ' D D' hΔ hD steps x p)
        (fullMixedCommonBirthOrder M B steps i)) code ↔
    birthForestCompatible
      (fullMixedCommonIndexedPerformed n S B A Δ D steps x p)
      (fun i => fullMixedCommonBirthLabel n S B A Δ D steps x p
        (fullMixedCommonBirthOrder M B steps i)) code := by
  have hl :
      (fun i => fullMixedCommonBirthLabel n S B A Δ' D' steps x
        (fullPermutationParameterPathEquiv n S B A Δ Δ' D D' hΔ hD steps x p)
        (fullMixedCommonBirthOrder M B steps i)) =
      (fun i => fullMixedCommonBirthLabel n S B A Δ D steps x p
        (fullMixedCommonBirthOrder M B steps i)) := by
    funext i
    exact full_permutation_parameter_common_total_label n S B A Δ Δ' D D' hΔ hD
      steps x p (fullMixedCommonBirthOrder M B steps i)
  have hp :
      fullMixedCommonIndexedPerformed n S B A Δ' D' steps x
        (fullPermutationParameterPathEquiv n S B A Δ Δ' D D' hΔ hD steps x p) =
      fullMixedCommonIndexedPerformed n S B A Δ D steps x p := by
    funext i
    exact congrArg (fun z : Option (Sigma P) => z.isSome = true) (congrFun hl i)
  rw [hl, hp]
end Parameters
section Physical
variable {S K V : Type*} [Fintype S] {N J ell : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Finset ℕ}
  (hPs : ∀ s p, p ∈ Ps s → Nat.Prime p)
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : ∀ s g, Disjoint (Ps s) (P g))
  (C : K → Fin N → Finset (Fin J)) (d : K → PhysicalSharedLists Ps J)
  (k : K → ℤ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_effective_forest_compatible
    (steps : List (Option (V ⊕ K)))
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
      (fun key _ => PhysicalAuxLabels P (C key))
      (fun key => physicalMixedEdgeDelta (C key) (k key) (d key))
      (fun key => physicalMixedEdgeD (C key) (d key)) steps x)
    (code : BirthForestCode (Fintype.card
      (FullMixedCommonBirthAddress (fun _ : Fin N => J + ell) B steps))) :
    birthForestCompatible
      (fullMixedCommonIndexedPerformed (fun g (p : P g) => p.val)
        (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
        (fun key _ => PhysicalAuxLabels P (C key))
        (fun key => physicalFullEdgeDelta (C key) (k key * (physicalSharedProduct (d key) : ℕ)))
        (fun key => physicalFullEdgeD (C key)) steps x
        (physicalMixedEffectiveBigPathEquiv hPs hP hdis C d k B steps x p))
      (fun i => fullMixedCommonBirthLabel (fun g (p : P g) => p.val)
        (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
        (fun key _ => PhysicalAuxLabels P (C key))
        (fun key => physicalFullEdgeDelta (C key) (k key * (physicalSharedProduct (d key) : ℕ)))
        (fun key => physicalFullEdgeD (C key)) steps x
        (physicalMixedEffectiveBigPathEquiv hPs hP hdis C d k B steps x p)
        (fullMixedCommonBirthOrder (fun _ : Fin N => J + ell) B steps i)) code ↔
    birthForestCompatible
      (fullMixedCommonIndexedPerformed (fun g (p : P g) => p.val)
        (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
        (fun key _ => PhysicalAuxLabels P (C key))
        (fun key => physicalMixedEdgeDelta (C key) (k key) (d key))
        (fun key => physicalMixedEdgeD (C key) (d key)) steps x p)
      (fun i => fullMixedCommonBirthLabel (fun g (p : P g) => p.val)
        (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
        (fun key _ => PhysicalAuxLabels P (C key))
        (fun key => physicalMixedEdgeDelta (C key) (k key) (d key))
        (fun key => physicalMixedEdgeD (C key) (d key)) steps x p
        (fullMixedCommonBirthOrder (fun _ : Fin N => J + ell) B steps i)) code := by
  exact full_permutation_parameter_forest_compatible _ _ B _ _ _ _ _
    (fun key => funext fun c => funext fun a => funext fun g =>
      physical_mixed_delta_effective_big_step (C key) (d key) (k key) c a g)
    (fun key c a g p => physical_mixed_dilation_divisibility hPs hP hdis (C key) (d key) c a g p)
    steps x p code
end Physical
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootPlannedForestCompatible
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
      (physicalMixedBigSteps ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2))))
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (path : PhysicalRootPlannedPath groups e patterns C k pl x) : Prop :=
  let Cb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      fun g => C key.2.1.val (e.symm g).val
  let db := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      physicalSharedPrefix key.2.2.1
  let kb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      k (n - key.1.val) key.2.1.val
  let steps := physicalMixedBigSteps
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2
  let sizes := fun g (p : P (e.symm g).val) => p.val
  let shared := fun key g => physicalFullSharedIndices (ell := ell) (Cb key g)
  let aux := fun key (_ : SharedActiveLabels (fun g => ↥(P (e.symm g).val)) (shared key)) =>
    PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key)
  let delta := fun key => physicalMixedEdgeDelta (Cb key) (kb key) (db key)
  let displacement := fun key => physicalMixedEdgeD (Cb key) (db key)
  birthForestCompatible
    (fullMixedCommonIndexedPerformed sizes shared B aux delta displacement steps x path)
    (fun i => fullMixedCommonBirthLabel sizes shared B aux delta displacement steps x path
      (fullMixedCommonBirthOrder (fun _ : Fin M => J + ell) B steps i)) code
variable [∀ z : PhysicalPrime P, NeZero z.2.val]
  [∀ g (p : P (e.symm g).val), NeZero p.val]
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_effective_forest_eq_planned_action
    (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
    (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
    (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
      (physicalMixedBigSteps ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2))))
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :
    physicalRootEffectiveForestAction groups e patterns C hC k pl V q ζ K r θ β retention ρ code f x =
    physicalMixedPlannedBigAction (fun g (p : P (e.symm g).val) => p.val)
      (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
      (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
      (fun (i : patterns) _ a => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) a)
      (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val)
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2
      (fun y path =>
        (physicalMixedPlanSmallFactor (fun g (p : P (e.symm g).val) => p.val)
          (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
          (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
          (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
          (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
          (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
          (fun s : ↥groupsᶜ => V s.val) (fun _ => q)
          ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
          (physicalGroupResidueVector r) pl.1 pl.2 y path : ℂ) *
        (if physicalRootPlannedForestCompatible groups e patterns C k pl code y path then 1 else 0) *
        physicalRootEffectiveForestResidual groups e patterns C hC k pl V ζ K θ β ρ y
          (physicalRootPlannedEffectiveEquiv groups e patterns C k hPs hPb hdis pl y path)) f x := by
  rw [physical_mixed_planned_effective_action hPs hPb hdis]
  dsimp only
  unfold physicalRootEffectiveForestAction fullPermutationMixedPathAction finiteEventPathAction
    birthForestPathSum
  dsimp only
  apply Finset.sum_congr
  · exact congrArg (fun inst : Fintype _ => @Finset.univ _ inst) (Subsingleton.elim _ _)
  · intro path _
    rw [physical_mixed_plan_small_factor_effective_pullback]
    have hmask := physical_mixed_effective_forest_compatible hPs hPb hdis
      (fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
        (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
          fun g => C key.2.1.val (e.symm g).val)
      (fun key => physicalSharedPrefix key.2.2.1)
      (fun key => k (n - key.1.val) key.2.1.val) B
      (physicalMixedBigSteps ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2)
      x ((physicalRootPlannedEffectiveEquiv groups e patterns C k hPs hPb hdis pl x).symm path) code
    simp only [physicalRootPlannedEffectiveEquiv, Equiv.apply_symm_apply] at hmask ⊢
    unfold physicalRootPlannedForestCompatible
    dsimp only
    rw [← hmask]
    unfold fullMixedCommonResidualWeight physicalRootEffectiveForestResidual
    dsimp only
    split_ifs <;> ring
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_action_mask_norm_le
    {K X : Type} (E : K → X → Type) [∀ k x, Fintype (E k x)]
    (target : ∀ k x, E k x → X) (weight : ∀ k x, E k x → ℝ)
    (steps : List K) (mask : ∀ x, FiniteEventPath E target steps x → ℝ)
    (residual : ∀ x, FiniteEventPath E target steps x → ℂ)
    (f : X → ℂ) (x : X) (hmask : ∀ p, 0 ≤ mask x p) :
    ‖finiteEventPathAction E target weight steps
      (fun x p => (mask x p : ℂ) * residual x p) f x‖ ≤
    finiteEventPathIntegral E target (fun k x e => |weight k x e|) steps x
      (fun p => mask x p * (‖residual x p‖ * ‖f (finiteEventPathTerminal E target steps x p)‖)) := by
  unfold finiteEventPathAction finiteEventPathIntegral
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro p _
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hmask p), ← finite_event_path_weight_abs]
  exact le_of_eq (by ring)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  [∀ g (p : P (e.symm g).val), NeZero p.val]
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
variable
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_forest_eq_history_action
    (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (hcode : ∀ i, fullMixedCommonIndexStage (fun _ : Fin M => J + ell) B
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) i = 0 → code i = none)
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :
    physicalRootMixedForestAction groups e patterns C hC k V q ζ K r θ β retention ρ code f L x =
    @finiteEventPathAction _ _ (PhysicalRootMixedEvent groups e patterns C k)
      (physicalMixedWordEventFintype (fun g (p : P (e.symm g).val) => p.val)
      (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
      (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val)))
      (physicalRootMixedTarget groups e patterns C k)
      (physicalRootForestOriginalWeight groups e patterns C k V q β retention ρ)
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) (fun s p => (physicalRootForestHistoryFactor groups e patterns C k code s p : ℂ) *
        physicalRootForestResidual groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis s p) (fun s => f s.2) ((physicalGroupResidueVector r, L), x) := by
  symm
  unfold physicalRootMixedForestAction
  change physicalMixedWordPathAction (fun g (p : P (e.symm g).val) => p.val)
      (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
      (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      (fun (i : patterns) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) aux)
      (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val)
      (fun s : ↥groupsᶜ => V s.val) (fun _ => q) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) (fun s p => (physicalRootForestHistoryFactor groups e patterns C k code s p : ℂ) *
        physicalRootForestResidual groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis s p) (fun s => f s.2) ((physicalGroupResidueVector r, L), x) = _
  rw [physical_mixed_paths_eq_original_big_paths]
  apply Finset.sum_congr rfl
  intro sp _
  unfold physicalRootCommonForestAction
  rw [physical_root_effective_forest_eq_planned_action groups e patterns C hC k (L, sp)
    V q ζ K r θ β retention ρ hPs hPb hdis]
  unfold physicalMixedPlannedBigAction fullPermutationMixedPathAction finiteEventPathAction
  apply Finset.sum_congr
  · exact congrArg (fun inst : Fintype _ => @Finset.univ _ inst) (Subsingleton.elim _ _)
  · intro path _
    dsimp only
    have hm := physical_mixed_packed_history_zero_seed
      (fun g (p : P (e.symm g).val) => p.val)
      (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
      (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) (physicalGroupResidueVector r) L x ⟨sp, path⟩ code hcode
    change physicalRootForestHistoryFactor groups e patterns C k code ((physicalGroupResidueVector r, L), x)
      ((physicalRootMixedPackingEquiv groups e patterns C k (physicalGroupResidueVector r) L x).symm ⟨sp, path⟩) =
      if physicalRootPlannedForestCompatible groups e patterns C k (L, sp)
        ((physicalMixedCommonForestEquiv (fun _ : Fin M => J + ell) B ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) L sp).symm code) x path
      then 1 else 0 at hm
    have hr := physical_root_forest_residual_pack groups e patterns C hC k V ζ K θ β ρ
      hPs hPb hdis (physicalGroupResidueVector r) L sp x path
    have ht := physical_mixed_planned_big_terminal
      (fun g (p : P (e.symm g).val) => p.val)
      (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
      (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) (physicalGroupResidueVector r) L sp x path
    change _ = _ at hr
    erw [hm, hr, ht]
    dsimp only [physicalMixedPlannedBigTerminal]
    split_ifs <;> simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, zero_mul]
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_forest_norm_le_history_integral
    (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (hcode : ∀ i, fullMixedCommonIndexStage (fun _ : Fin M => J + ell) B
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) i = 0 → code i = none)
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :
    ‖physicalRootMixedForestAction groups e patterns C hC k V q ζ K r θ β retention ρ code f L x‖ ≤
    physicalRootHistoryIntegral groups e patterns C k V q β retention ρ code
      ((physicalGroupResidueVector r, L), x)
      (fullMixedCommonHistorySeed (fun g (p : P (e.symm g).val) => p.val) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) x (fun _ => none))
      (fun p => ‖physicalRootForestResidual groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis
          ((physicalGroupResidueVector r, L), x) p‖ *
        ‖f (finiteEventPathTerminal (PhysicalRootMixedEvent groups e patterns C k)
          (physicalRootMixedTarget groups e patterns C k) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) ((physicalGroupResidueVector r, L), x) p).2‖) := by
  rw [physical_root_mixed_forest_eq_history_action groups e patterns C hC k V q ζ K r θ β retention ρ
    hPs hPb hdis code hcode]
  exact @finite_event_path_action_mask_norm_le _ _ (PhysicalRootMixedEvent groups e patterns C k)
    (physicalMixedWordEventFintype (fun g (p : P (e.symm g).val) => p.val)
      (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
      (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val)))
    (physicalRootMixedTarget groups e patterns C k)
    (physicalRootForestOriginalWeight groups e patterns C k V q β retention ρ)
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
    (physicalRootForestHistoryFactor groups e patterns C k code)
    (physicalRootForestResidual groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis)
    (fun s => f s.2) ((physicalGroupResidueVector r, L), x)
    (physical_root_forest_history_nonneg groups e patterns C k code hcode ((physicalGroupResidueVector r, L), x))
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_active_coefficient_norm_le_envelope
    {N J ell : ℕ} {P : Fin N → Finset ℕ}
    (before after C : Fin N → Finset (Fin J)) (ζ : ℝ)
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
    (H : ℝ) (hH : 0 ≤ H) (hK : ∀ L R a, ‖K L R a‖ ≤ H)
    (s t : (g : Fin N) → Fin (J + ell) → ↥(P g)) (a : PhysicalAuxLabels P C) :
    ‖physicalActiveCoefficient before after C ζ K s t a‖ ≤ H := by
  unfold physicalActiveCoefficient
  split_ifs
  · rw [norm_mul, physical_phase_norm, mul_one]
    exact hK _ _ _
  all_goals simpa only [norm_zero] using hH
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_combined_edge_phase_norm_le_envelope
    {I : Type} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (C : I → Fin N → Finset (Fin J)) (k : I → ℤ)
    (ω : ∀ i, SharedActiveLabels (fun g => ↥(P g))
      (fun g => physicalFullSharedIndices (ell := ell) (C i g)) →
      PhysicalAuxLabels P (C i) → ℝ)
    (β : (g : Fin N) → P g → ℝ) (ρ : ℝ) (V : Fin N → ℝ) (ζ : I → ℝ)
    (coeff : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (H : ℝ) (hH : 0 ≤ H) (hcoeff : ∀ i L R a, ‖coeff i L R a‖ ≤ H)
    (i : I) (ledger : (g : Fin N) → Finset (P g))
    (x : PhysicalFullBoundedState P J ell B) (ev : PhysicalFullEdgeEvent (C i) (k i) x) :
    ‖physicalFullCombinedEdgePhase C k ω β ρ V ζ coeff i ledger x ev‖ ≤ H := by
  rw [physicalFullCombinedEdgePhase, norm_mul]
  simpa only [one_mul] using
    mul_le_mul (physical_full_global_edge_phase_norm_le _ _ _ _ _ _ _ _ _)
      (physical_active_coefficient_norm_le_envelope _ _ _ _ _ H hH (hcoeff i) _ _ _)
      (norm_nonneg _) (show (0 : ℝ) ≤ 1 by norm_num)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_key_coefficient_norm_le_envelope
    {I : Type} {N M J ell n : ℕ} {P : Fin N → Finset ℕ}
    (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
    (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
    (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
    (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ) (θ : ℝ)
    (H : ℝ)
    (hK : ∀ time < n + 1, ∀ i ∈ patterns, ∀ L R a, ‖K time i L R a‖ ≤ H)
    (key : PhysicalMixedBigKey (Ps := fun g : ↥groupsᶜ => P g.val)
      (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)))
    (L R : PhysicalMarkLists (fun g => P (e.symm g).val) J ell)
    (a : PhysicalAuxLabels (fun g => P (e.symm g).val)
      (fun g => C key.2.1.val (e.symm g).val)) :
    ‖physicalRootKeyCoefficient groups e patterns C hC ζ k K θ key L R a‖ ≤ H := by
  simp only [physicalRootKeyCoefficient, physicalGroupReindexedCoefficient,
    physicalCoupledBigCoefficient, physicalLocalFourierCoefficient,
    norm_mul, physical_phase_norm, physicalReturnPhase_norm, mul_one]
  exact hK _ (Nat.lt_succ_of_le (Nat.sub_le _ _)) _ key.2.1.property _ _ _
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_block_small_row_product {V K : Type}
    (A : ℝ) (smallGroups patterns : ℕ) (bs : List (V × K)) (last : V) :
    ((physicalBlockFineSteps bs last).map
      (physicalMixedSmallRowFactor A smallGroups patterns)).prod =
      (A ^ smallGroups * patterns) ^ bs.length := by
  induction bs with
  | nil => simp [physicalBlockFineSteps, physicalMixedSmallRowFactor]
  | cons b bs ih =>
    simpa [physicalBlockFineSteps, physicalMixedSmallRowFactor, pow_succ, mul_comm]
      using congrArg (fun x : ℝ => (A ^ smallGroups * patterns) * x) ih
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_small_row_product (A : ℝ) (smallGroups patterns n : ℕ) :
    (((List.range (4 * n + 1)).map (physicalSelectedFineTag n)).map
      (physicalMixedSmallRowFactor A smallGroups patterns)).prod =
      (A ^ smallGroups * patterns) ^ n := by
  rw [physical_selected_fine_block_schedule]
  simpa using physical_block_small_row_product A smallGroups patterns
    (List.ofFn (fun j : Fin n => (j.castSucc, j))) (Fin.last n)
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_local_phase_norm_le_product
    {K X : Type} (E : K → X → Type) (target : ∀ k x, E k x → X)
    (phase : ∀ k x, E k x → ℂ) (b : K → ℝ)
    (hb : ∀ k, 0 ≤ b k) (hphase : ∀ k x e, ‖phase k x e‖ ≤ b k)
    (steps : List K) (x : X) (p : FiniteEventPath E target steps x) :
    ‖finiteEventLocalPhase E target phase steps x p‖ ≤ (steps.map b).prod := by
  induction steps generalizing x with
  | nil => simp only [finiteEventLocalPhase, norm_one, List.map_nil, List.prod_nil, le_refl]
  | cons k ks ih =>
    rcases p with ⟨e, p⟩
    simp only [finiteEventLocalPhase, norm_mul, List.map_cons, List.prod_cons]
    exact mul_le_mul (hphase k x e) (ih _ p) (norm_nonneg _) (hb k)
section Residual
variable {J K : Type} {N : ℕ} {P : Fin N → Type}
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) x → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_residual_path_norm_le_envelope
    (H : ℝ) (hH : 0 ≤ H)
    (hphase : ∀ k x e, ‖edgePhase k (fun _ => ∅) x e‖ ≤ H)
    (steps : List (Option (J ⊕ K)))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps x) :
    ‖finiteEventLocalPhase (FullPermutationMixedEvent n S B A Δ D)
      (fullPermutationMixedEventTarget n S B A Δ D)
      (fullMixedBirthResidualPhase n S B A Δ D edgePhase) steps x p‖ ≤
      (steps.map (physicalMixedSmallRowFactor H 1 1)).prod := by
  apply finite_event_local_phase_norm_le_product
  · exact physical_mixed_small_row_factor_nonneg hH 1 1
  · intro tag y e
    cases tag with
    | none => exact le_of_eq (norm_one : ‖(1 : ℂ)‖ = 1)
    | some tag =>
      cases tag with
      | inl j => exact le_of_eq (norm_one : ‖(1 : ℂ)‖ = 1)
      | inr k => simpa only [fullMixedBirthResidualPhase, physicalMixedSmallRowFactor, pow_one, Nat.cast_one, mul_one]
          using hphase k y e
end Residual
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_planned_envelope_product
    {S I V K : Type} {Ps : S → Finset ℕ} {J ell : ℕ}
    (H : ℝ) (steps : List (Option (V ⊕ K)))
    (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) steps) :
    ((physicalMixedBigSteps steps L pl).map (physicalMixedSmallRowFactor H 1 1)).prod =
      (steps.map (physicalMixedSmallRowFactor H 1 1)).prod := by
  have h := congrArg (fun ks : List (Option (V ⊕ K)) =>
      (ks.map (physicalMixedSmallRowFactor H 1 1)).prod)
    (physical_mixed_big_steps_tags steps L pl)
  rw [List.map_map] at h
  convert h using 2
  apply List.map_congr_left
  intro tag _
  cases tag with
  | none => rfl
  | some tag => cases tag <;> rfl
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ) (V : Fin N → ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ) (ρ : ℝ)
  (H : ℝ) (hH : 0 ≤ H)
  (hK : ∀ time < n + 1, ∀ i ∈ patterns, ∀ L R a, ‖K time i L R a‖ ≤ H)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hH hK in
theorem physical_root_effective_forest_residual_norm_le_envelope :
    ∀ pl x path,
      ‖physicalRootEffectiveForestResidual (n := n) (B := B)
        groups e patterns C hC k pl V ζ K θ β ρ x path‖ ≤ H ^ (n + 1) := by
  intro pl x path
  let Cb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      fun g => C key.2.1.val (e.symm g).val
  let kb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      k (n - key.1.val) key.2.1.val * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
  let steps := physicalMixedBigSteps
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2
  let sizes := fun g (p : P (e.symm g).val) => p.val
  let shared := fun key g => physicalFullSharedIndices (ell := ell) (Cb key g)
  let aux := fun key (_ : SharedActiveLabels (fun g => ↥(P (e.symm g).val)) (shared key)) =>
    PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key)
  let delta := fun key => physicalFullEdgeDelta (P := fun g => P (e.symm g).val) (ell := ell) (Cb key) (kb key)
  let displacement := fun key => physicalFullEdgeD (P := fun g => P (e.symm g).val) (ell := ell) (Cb key)
  let omega := fun key (_ : SharedActiveLabels (fun g => ↥(P (e.symm g).val)) (shared key)) (a : PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key)) =>
    physicalAuxMass (fun g => V (e.symm g).val) (Cb key) a
  have hphase : ∀ key y ev,
      ‖physicalFullCombinedEdgePhase (B := B) Cb kb omega β ρ (fun g => V (e.symm g).val) (fun _ => 0)
        (physicalRootKeyCoefficient groups e patterns C hC ζ k K θ) key (fun _ => ∅) y ev‖ ≤ H := by
    intro key y ev
    exact physical_full_combined_edge_phase_norm_le_envelope Cb kb omega β ρ
      (fun g => V (e.symm g).val) (fun _ => 0)
      (physicalRootKeyCoefficient groups e patterns C hC ζ k K θ) H hH
      (physical_root_key_coefficient_norm_le_envelope groups e patterns C hC ζ k K θ H hK)
      key (fun _ => ∅) y ev
  have h := full_mixed_common_residual_path_norm_le_envelope sizes shared B aux delta displacement
    (physicalFullCombinedEdgePhase (B := B) Cb kb omega β ρ (fun g => V (e.symm g).val) (fun _ => 0)
      (physicalRootKeyCoefficient groups e patterns C hC ζ k K θ)) H hH hphase steps x path
  have hp : (steps.map (physicalMixedSmallRowFactor H 1 1)).prod = H ^ (n + 1) := by
    dsimp only [steps]
    rw [physical_mixed_planned_envelope_product, physical_selected_small_row_product]
    simp only [pow_one, Nat.cast_one, mul_one]
  exact h.trans_eq hp
variable
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hH hK in
theorem physical_root_forest_residual_norm_le_envelope :
    ∀ s path,
      ‖physicalRootForestResidual (n := n) (B := B)
        groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis s path‖ ≤ H ^ (n + 1) := by
  intro s path
  unfold physicalRootForestResidual
  exact physical_root_effective_forest_residual_norm_le_envelope
    groups e patterns C hC k V ζ K θ β ρ H hH hK _ _ _
end Root
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_root_forest_envelope_rank_bound {qmax vs : ℝ}
    (hqmax0 : 0 ≤ qmax) (hqmax1 : qmax < 1) (hvs : 0 < vs) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧
    ∀ (I : Type) (N M J n B : ℕ) (P : Fin N → Finset ℕ)
      (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
      [∀ z : PhysicalPrime P, NeZero z.2.val]
      [∀ g (p : P (e.symm g).val), NeZero p.val]
      (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
      (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅) (k : ℕ → I → ℤ)
      (V : Fin N → ℝ) (q : ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ)
      (retention : Fin (n + 2) → ℝ) (ρ : ℝ),
      (∀ s : ↥groupsᶜ, vs ≤ V s.val) → Real.sqrt q ≤ qmax →
      ∀ (_i0 : patterns) (v vmin : ℝ) (η : Fin M → ℝ) (τ : ℝ) (T : ℕ),
      (∀ g, ∑ p ∈ P (e.symm g).val, 1 / (p : ℝ) = V (e.symm g).val) →
      (∀ g p, 0 ≤ β g p / V (e.symm g).val) →
      (∀ g, ∑ p, β g p / V (e.symm g).val ≤ 2) →
      (∀ g, 0 ≤ η g) → (∀ g p, β g p / V (e.symm g).val ≤ η g) →
      (∀ j g, (|(1 - retention j) * V (e.symm g).val / ρ| * η g) * v ≤ τ) →
      (∀ g, η g ≤ τ) → (∀ j, 0 ≤ retention j) → (∀ j, retention j ≤ 1) →
      0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ V (e.symm g).val) →
      (∀ j, retention j / ρ ^ 2 + ((1 - retention j) / ρ) / v ≤ 1) →
      (∀ (i : patterns) g, (physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))ᶜ.card ≤ T) →
      0 ≤ τ →
      ∀ (H : ℝ), 1 ≤ H → ∀ (ζ : ℕ → I → ℝ)
      (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
        PhysicalAuxLabels P (C i) → ℂ) (θ : ℝ),
      (∀ time < n + 1, ∀ i ∈ patterns, ∀ L R a, ‖K time i L R a‖ ≤ H) →
      (∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p) →
      (∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p) →
      (∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val)) →
      ∀ (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B)),
      (∀ i, fullMixedCommonIndexStage (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) i = 0 → code i = none) →
      ∀ (r : PhysicalGroupResidues P groupsᶜ)
      (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
      (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
      (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ),
      (∀ y, ‖f y‖ ≤ 1) →
      ‖physicalRootMixedForestAction groups e patterns C hC k V q ζ K r θ β retention ρ code f L x‖ ≤
        τ ^ birthForestRank code *
          (((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))).map
            (physicalMixedSmallRowFactor A groupsᶜ.card patterns.card)).prod *
          (((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))).map
            (fullMixedLengthRowFactor (fun g p => β g p / V (e.symm g).val)
              retention ρ v vmin (fun g => V (e.symm g).val) T)).prod *
          (H ^ (n + 1) * productLengthLyapunov v x) := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_root_scaled_history_integral_bound hqmax0 hqmax1 hvs ell
  refine ⟨A, hA, ?_⟩
  intro I N M J n B P groups e _ _ patterns C hC k V q β retention ρ hVs hq i0 v vmin η τ T
    hMass hμ hmass hη hμatom hghost hedge hq0 hq1 hρ0 hρ1 hv hvmin hV hD ht hτ
    H hH ζ K θ hK hPs hPb hdis code hcode r L x f hf
  apply (physical_root_mixed_forest_norm_le_history_integral groups e patterns C hC k V q ζ K
    r θ β retention ρ hPs hPb hdis code hcode f L x).trans
  apply hbound I N M J n B P groups e patterns C k V q β retention ρ hVs hq
    i0 v vmin η τ T hMass hμ hmass hη hμatom hghost hedge hq0 hq1 hρ0 hρ1 hv hvmin hV hD ht hτ
    code hcode
  · exact pow_nonneg (zero_le_one.trans hH) _
  · intro path
    simpa only [mul_one] using mul_le_mul
      (physical_root_forest_residual_norm_le_envelope groups e patterns C hC k V ζ K θ β ρ
        H (zero_le_one.trans hH) hK hPs hPb hdis _ path)
      (hf _) (norm_nonneg _) (pow_nonneg (zero_le_one.trans hH) (n + 1))
end Bounty
end
section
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_forest_eq_zero_of_initial_child
    (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (hbad : ¬ ∀ i, fullMixedCommonIndexStage (fun _ : Fin M => J + ell) B
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) i = 0 →
      code i = none)
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (hx : FullActiveInjective x) :
    physicalRootMixedForestAction groups e patterns C hC k V q ζ K r θ β retention ρ
      code f L x = 0 := by
  unfold physicalRootMixedForestAction
  apply Finset.sum_eq_zero
  intro sp _
  unfold physicalRootCommonForestAction physicalRootEffectiveForestAction birthForestPathSum
  dsimp only
  apply Finset.sum_eq_zero
  intro path _
  apply if_neg
  intro hc
  apply hbad
  apply (physical_mixed_plan_initial_condition_iff (fun _ : Fin M => J + ell) B
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) L sp code).mp
  exact full_mixed_common_compatible_initial_child_none
    (fun g (p : P (e.symm g).val) => p.val) _ B _ _ _ _ x path hx _ hc
end Root
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_memory_vacuum_norm_le_one {G : Type*} {P Z : G → Type*}
    {M : G → ℕ} {B : ℕ} (s : ProductBoundedOrderedState P Z M B) :
    ‖fullMemoryVacuum s‖ ≤ 1 := by
  unfold fullMemoryVacuum
  split <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_empty_length_lyapunov {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {Z : G → Type*} {J ell B : ℕ}
    (C : G → Finset (Fin J)) (L : PhysicalMarkLists P J ell) (v : ℝ) :
    productLengthLyapunov v
      (physicalFullMemoryState C L (fun g => fullEmptyBoundedMemory (Z g) B)) = 1 := by
  apply productLengthLyapunov_empty
  simp only [physical_full_memory_state_total, fullEmptyBoundedMemory, sum_const_zero]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_root_empty_forest_envelope_rank_bound {qmax vs : ℝ}
    (hqmax0 : 0 ≤ qmax) (hqmax1 : qmax < 1) (hvs : 0 < vs) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧
    ∀ (I : Type) (N M J n B : ℕ) (P : Fin N → Finset ℕ)
      (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
      [∀ z : PhysicalPrime P, NeZero z.2.val]
      (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
      (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅) (k : ℕ → I → ℤ)
      (V : Fin N → ℝ) (q : ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ)
      (retention : Fin (n + 2) → ℝ) (ρ : ℝ),
      (∀ s : ↥groupsᶜ, vs ≤ V s.val) → Real.sqrt q ≤ qmax →
      ∀ (_i0 : patterns) (v vmin : ℝ) (η : Fin M → ℝ) (τ : ℝ) (T : ℕ),
      (∀ g, ∑ p ∈ P (e.symm g).val, 1 / (p : ℝ) = V (e.symm g).val) →
      (∀ g p, 0 ≤ β g p / V (e.symm g).val) →
      (∀ g, ∑ p, β g p / V (e.symm g).val ≤ 2) →
      (∀ g, 0 ≤ η g) → (∀ g p, β g p / V (e.symm g).val ≤ η g) →
      (∀ j g, (|(1 - retention j) * V (e.symm g).val / ρ| * η g) * v ≤ τ) →
      (∀ g, η g ≤ τ) → (∀ j, 0 ≤ retention j) → (∀ j, retention j ≤ 1) →
      0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ V (e.symm g).val) →
      (∀ j, retention j / ρ ^ 2 + ((1 - retention j) / ρ) / v ≤ 1) →
      (∀ (i : patterns) g, (physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))ᶜ.card ≤ T) →
      0 ≤ τ →
      ∀ (H : ℝ), 1 ≤ H → ∀ (ζ : ℕ → I → ℝ)
      (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
        PhysicalAuxLabels P (C i) → ℂ) (θ : ℝ),
      (∀ time < n + 1, ∀ i ∈ patterns, ∀ L R a, ‖K time i L R a‖ ≤ H) →
      (∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p) →
      (∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p) →
      (∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val)) →
      ∀ (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B)),
      ∀ (r : PhysicalGroupResidues P groupsᶜ)
      (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
      (Lb : PhysicalMarkLists (fun g => P (e.symm g).val) J ell),
      ‖physicalRootMixedForestAction groups e patterns C hC k V q ζ K r θ β retention ρ code
        fullMemoryVacuum L (physicalFullMemoryState (fun _ : Fin M => ∅) Lb
          (fun g => fullEmptyBoundedMemory
            (UnrestrictedResidueParticle (fun p : P (e.symm g).val => p.val)) B))‖ ≤
        τ ^ birthForestRank code *
          (A ^ groupsᶜ.card * (patterns.card : ℝ)) ^ (n + 1) *
          (((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))).map
            (fullMixedLengthRowFactor (fun g p => β g p / V (e.symm g).val)
              retention ρ v vmin (fun g => V (e.symm g).val) T)).prod * H ^ (n + 1) := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_root_forest_envelope_rank_bound hqmax0 hqmax1 hvs ell
  refine ⟨A, hA, ?_⟩
  intro I N M J n B P groups e _ patterns C hC k V q β retention ρ hVs hq i0 v vmin η τ T
    hMass hμ hmass hη hμatom hghost hedge hq0 hq1 hρ0 hρ1 hv hvmin hV hD ht hτ
    H hH ζ K θ hK hPs hPb hdis code r L Lb
  by_cases hcode : ∀ i, fullMixedCommonIndexStage (fun _ : Fin M => J + ell) B
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) i = 0 → code i = none
  · have h := @hbound I N M J n B P groups e inferInstance
      (fun g p => inferInstanceAs (NeZero (⟨(e.symm g).val, p⟩ : PhysicalPrime P).2.val))
      patterns C hC k V q β retention ρ hVs hq
      i0 v vmin η τ T hMass hμ hmass hη hμatom hghost hedge hq0 hq1 hρ0 hρ1 hv hvmin hV hD ht hτ
      H hH ζ K θ hK hPs hPb hdis code hcode r L
      (physicalFullMemoryState (fun _ : Fin M => ∅) Lb
        (fun g => fullEmptyBoundedMemory
          (UnrestrictedResidueParticle (fun p : P (e.symm g).val => p.val)) B))
      fullMemoryVacuum full_memory_vacuum_norm_le_one
    simpa only [physical_full_empty_length_lyapunov, mul_one,
      physical_selected_small_row_product] using h
  · rw [physical_root_mixed_forest_eq_zero_of_initial_child groups e patterns C hC k V q ζ K
      r θ β retention ρ code hcode fullMemoryVacuum L _
        (physical_full_state_injective _ Lb _), norm_zero]
    apply mul_nonneg
    · apply mul_nonneg
      · exact mul_nonneg (pow_nonneg hτ _)
          (pow_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hA) _) (Nat.cast_nonneg _)) _)
      · apply List.prod_nonneg
        intro a ha
        obtain ⟨tag, _, rfl⟩ := List.mem_map.mp ha
        exact fullMixedLengthRowFactor_nonneg _ _ _ _ _ _ _ hρ1 (zero_lt_one.trans hv).le tag
    · exact pow_nonneg (zero_le_one.trans hH) _
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Readout
variable {S G : Type*} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} [∀ p : PhysicalPrime Ps, NeZero p.2.val]
  {P : G → Finset ℕ} {Z : G → Type*} {J ell B : ℕ}
  (Vs : S → ℝ) (C : G → Finset (Fin J))
  (μ : ∀ g, P g → ℝ)
  (empty : ∀ g, BoundedOrderedTuple (Z g) B)
  (boundary : PhysicalBareResidueState Ps J ell →
    ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B → ℂ)
  (F : PhysicalSmallBigState Ps J ell
    (ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_initial_readout_of_pointwise_bound
    (hVs : ∀ s, 0 < Vs s) (hMass : ∀ s, ∑ p ∈ Ps s, 1 / (p : ℝ) = Vs s)
    (hμ : ∀ g p, 0 ≤ μ g p)
    {bound : ℝ} (hbound : 0 ≤ bound)
    (hF : ∀ s L, ‖boundary s (physicalFullMemoryState C L empty) *
      F (s, physicalFullMemoryState C L empty)‖ ≤ bound) :
    ‖physicalSmallBigInitialReadout Vs C μ empty boundary F‖ ≤
      bound * ∏ g, (∑ p, μ g p) ^ (J + ell) := by
  let mass := ∏ g, (∑ p, μ g p) ^ (J + ell)
  have hm : 0 ≤ mass := prod_nonneg fun g _ => pow_nonneg (sum_nonneg fun p _ => hμ g p) _
  have hb (s : PhysicalBareResidueState Ps J ell) :
      ‖∑ L : PhysicalMarkLists P J ell,
        ((∏ g, ∏ i : PhysicalSlots J ell, μ g (L g i) : ℝ) : ℂ) *
          (boundary s (physicalFullMemoryState C L empty) *
            F (s, physicalFullMemoryState C L empty))‖ ≤ bound * mass := by
    calc
      _ ≤ ∑ L : PhysicalMarkLists P J ell,
          (∏ g, ∏ i : PhysicalSlots J ell, μ g (L g i)) * bound := by
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro L _
        have hw : 0 ≤ ∏ g, ∏ i : PhysicalSlots J ell, μ g (L g i) :=
          prod_nonneg fun g _ => prod_nonneg fun i _ => hμ g (L g i)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (hF s L) hw
      _ = bound * physicalMarkMass (J := J) (ell := ell) μ := by
        rw [← sum_mul]
        exact mul_comm _ _
      _ ≤ bound * mass := mul_le_mul_of_nonneg_left (physical_mark_mass_le μ hμ) hbound
  unfold physicalSmallBigInitialReadout
  calc
    _ ≤ ∑ s : PhysicalBareResidueState Ps J ell,
        physicalResidueInitialMass Vs s * (bound * mass) := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro s _
      have hs := physical_residue_initial_mass_nonneg Vs hVs s
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (hb s) hs
    _ = (∑ s : PhysicalBareResidueState Ps J ell, physicalResidueInitialMass Vs s) *
        (bound * mass) := (sum_mul _ _ _).symm
    _ ≤ 1 * (bound * mass) := mul_le_mul_of_nonneg_right
      (physical_residue_initial_mass_total Vs hVs hMass) (mul_nonneg hbound hm)
    _ = bound * mass := one_mul _
end Readout
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Scalar
variable {N M J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (V : Fin N → ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ)
variable [∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_initial_scalar_of_pointwise_bound
    (hVs : ∀ s : ↥groupsᶜ, 0 < V s.val)
    (hMass : ∀ s : ↥groupsᶜ, ∑ p ∈ P s.val, 1 / (p : ℝ) = V s.val)
    (hμ : ∀ g p, 0 ≤ β g p / V (e.symm g).val)
    (boundary : PhysicalBareResidueState (fun s : ↥groupsᶜ => P s.val) J ell →
      PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (F : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℂ)
    (hF : ∀ r L x, ¬ physicalResidueMarksValid r L → F ((r, L), x) = 0)
    {bound : ℝ} (hbound : 0 ≤ bound)
    (hpoint : ∀ s L,
      ‖boundary s (physicalFullMemoryState (fun _ : Fin M => ∅) L
        (fun g => fullEmptyBoundedMemory
          (UnrestrictedResidueParticle (fun z : P (e.symm g).val => z.val)) B)) *
        F (s, physicalFullMemoryState (fun _ : Fin M => ∅) L
          (fun g => fullEmptyBoundedMemory
            (UnrestrictedResidueParticle (fun z : P (e.symm g).val => z.val)) B))‖ ≤ bound) :
    ‖physicalRootInitialScalar groups e V β
      (fun r L x => boundary (physicalGroupResidueVector r, L) x *
        F ((physicalGroupResidueVector r, L), x))‖ ≤
      bound * ∏ g, (∑ p, β g p / V (e.symm g).val) ^ (J + ell) := by
  rw [physical_root_initial_scalar_eq_readout groups e V β boundary F hF]
  exact physical_small_big_initial_readout_of_pointwise_bound
    (fun s : ↥groupsᶜ => V s.val) (fun _ : Fin M => ∅)
    (fun g p => β g p / V (e.symm g).val) _ boundary F hVs hMass hμ hbound hpoint
end Scalar
end Bounty
end
section
open Finset MeasureTheory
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
variable [∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hPs hPb hdis in
theorem physical_root_forest_contribution_of_pointwise_bound
    (hinj : Function.Injective encode)
    (hVs : ∀ s : ↥groupsᶜ, 0 < V s.val)
    (hMass : ∀ s : ↥groupsᶜ, ∑ p ∈ P s.val, 1 / (p : ℝ) = V s.val)
    (hμ : ∀ g p, 0 ≤ β g p / V (e.symm g).val)
    {bound : ℝ} (hbound : 0 ≤ bound)
    (hpoint : ∀ r Ls Lb,
      ‖physicalRootMixedForestAction groups e patterns C hC k V q ζ K r θ β retention ρ
        code fullMemoryVacuum Ls (physicalFullMemoryState (fun _ : Fin M => ∅) Lb
          (fun g => fullEmptyBoundedMemory
            (UnrestrictedResidueParticle (fun z : P (e.symm g).val => z.val)) B))‖ ≤ bound) :
    ‖physicalRootForestContribution groups e patterns C hC k V q ζ K θ β retention ρ code‖ ≤
      bound * ∏ g, (∑ p, β g p / V (e.symm g).val) ^ (J + ell) := by
  let F : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℂ :=
    fun s => physicalRootMixedForestAction groups e patterns C hC k V q ζ K
      ((physicalGroupResidueVectorEquiv P groupsᶜ).symm s.1.1) θ β retention ρ
      code fullMemoryVacuum s.1.2 s.2
  have hF : ∀ r L x, ¬ physicalResidueMarksValid r L → F ((r, L), x) = 0 := by
    intro r L x hr
    have hv : physicalGroupResidueVector ((physicalGroupResidueVectorEquiv P groupsᶜ).symm r) = r :=
      (physicalGroupResidueVectorEquiv P groupsᶜ).apply_symm_apply r
    exact physical_root_mixed_forest_invalid groups e patterns C hC k V q ζ K θ β retention ρ
      hPs hPb hdis code encode hinj fullMemoryVacuum
      ((physicalGroupResidueVectorEquiv P groupsᶜ).symm r) L x
      (by simpa only [hv] using hr)
  have h := physical_root_initial_scalar_of_pointwise_bound groups e V β hVs hMass hμ
    (fun _ _ => 1) F hF hbound (fun s L => by
      simpa only [one_mul] using hpoint ((physicalGroupResidueVectorEquiv P groupsᶜ).symm s.1) s.2 L)
  have hr (r : PhysicalGroupResidues P groupsᶜ) :
      (physicalGroupResidueVectorEquiv P groupsᶜ).symm (physicalGroupResidueVector r) = r :=
    (physicalGroupResidueVectorEquiv P groupsᶜ).symm_apply_apply r
  simpa only [physicalRootForestContribution, F, one_mul, hr] using h
end Root
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_root_high_rank_contribution_bound {qmax vs : ℝ}
    (hqmax0 : 0 ≤ qmax) (hqmax1 : qmax < 1) (hvs : 0 < vs) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧
    ∀ (I : Type) (N M J n B : ℕ) (P : Fin N → Finset ℕ)
      (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
      [∀ z : PhysicalPrime P, NeZero z.2.val]
      (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
      (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅) (k : ℕ → I → ℤ)
      (V : Fin N → ℝ) (q : ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ)
      (retention : Fin (n + 2) → ℝ) (ρ : ℝ),
      (∀ s : ↥groupsᶜ, vs ≤ V s.val) → Real.sqrt q ≤ qmax →
      ∀ (_i0 : patterns) (v vmin : ℝ) (η : Fin M → ℝ) (τ : ℝ) (T : ℕ),
      (∀ g, ∑ p ∈ P (e.symm g).val, 1 / (p : ℝ) = V (e.symm g).val) →
      (∀ g p, 0 ≤ β g p / V (e.symm g).val) →
      (∀ g, ∑ p, β g p / V (e.symm g).val ≤ 2) →
      (∀ g, 0 ≤ η g) → (∀ g p, β g p / V (e.symm g).val ≤ η g) →
      (∀ j g, (|(1 - retention j) * V (e.symm g).val / ρ| * η g) * v ≤ τ) →
      (∀ g, η g ≤ τ) → (∀ j, 0 ≤ retention j) → (∀ j, retention j ≤ 1) →
      0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ V (e.symm g).val) →
      (∀ j, retention j / ρ ^ 2 + ((1 - retention j) / ρ) / v ≤ 1) →
      (∀ (i : patterns) g, (physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))ᶜ.card ≤ T) →
      0 ≤ τ →
      ∀ (H : ℝ), 1 ≤ H → ∀ (ζ : ℕ → I → ℝ)
      (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
        PhysicalAuxLabels P (C i) → ℂ) (θ : ℝ),
      (∀ time < n + 1, ∀ i ∈ patterns, ∀ L R a, ‖K time i L R a‖ ≤ H) →
      (∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p) →
      (∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p) →
      (∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val)) →
      (∀ s : ↥groupsᶜ, ∑ p ∈ P s.val, 1 / (p : ℝ) = V s.val) →
      ∀ (encode : ((g : Fin M) × P (e.symm g).val) → ℤ), Function.Injective encode →
      ∀ (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B)),
      ‖physicalRootForestContribution groups e patterns C hC k V q ζ K θ β retention ρ code‖ ≤
        (τ ^ birthForestRank code *
          (A ^ groupsᶜ.card * (patterns.card : ℝ)) ^ (n + 1) *
          (((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))).map
            (fullMixedLengthRowFactor (fun g p => β g p / V (e.symm g).val)
              retention ρ v vmin (fun g => V (e.symm g).val) T)).prod * H ^ (n + 1)) *
          ∏ g, (∑ p, β g p / V (e.symm g).val) ^ (J + ell) := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_root_empty_forest_envelope_rank_bound
    hqmax0 hqmax1 hvs ell
  refine ⟨A, hA, ?_⟩
  intro I N M J n B P groups e _ patterns C hC k V q β retention ρ hVs hq i0 v vmin η τ T
    hMass hμ hmass hη hμatom hghost hedge hq0 hq1 hρ0 hρ1 hv hvmin hV hD ht hτ
    H hH ζ K θ hK hPs hPb hdis hSmallMass encode hinj code
  let : ∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val :=
    fun z => inferInstanceAs (NeZero (⟨z.1.val, z.2⟩ : PhysicalPrime P).2.val)
  have hpoint := @hbound I N M J n B P groups e inferInstance patterns C hC k V q β
    retention ρ hVs hq i0 v vmin η τ T hMass hμ hmass hη hμatom hghost hedge
    hq0 hq1 hρ0 hρ1 hv hvmin hV hD ht hτ H hH ζ K θ hK hPs hPb hdis code
  apply physical_root_forest_contribution_of_pointwise_bound groups e patterns C hC k V q ζ K
    θ β retention ρ hPs hPb hdis code encode hinj
    (fun s => hvs.trans_le (hVs s)) hSmallMass hμ _ hpoint
  apply mul_nonneg
  · apply mul_nonneg
    · exact mul_nonneg (pow_nonneg hτ _)
        (pow_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hA) _) (Nat.cast_nonneg _)) _)
    · apply List.prod_nonneg
      intro a ha
      obtain ⟨tag, _, rfl⟩ := List.mem_map.mp ha
      exact fullMixedLengthRowFactor_nonneg _ _ _ _ _ _ _ hρ1 (zero_lt_one.trans hv).le tag
  · exact pow_nonneg (zero_le_one.trans hH) _
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_length_row_factor_le_uniform
    {J K G : Type*} [Fintype G] {P : G → Type*} [∀ g, Fintype (P g)]
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ v vmin vmax : ℝ) (V : G → ℝ) (T : ℕ)
    (hmass : ∀ g, ∑ p, μ g p ≤ 2) (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 0 ≤ v)
    (hV0 : ∀ g, 0 ≤ V g) (hVmax : ∀ g, V g ≤ vmax)
    {A : ℝ} (hA : 1 ≤ A) (hghost : Real.exp (2 * vmax * v / ρ) ≤ A)
    (hedge : unrestrictedEdgeRowBound ρ v vmin T ≤ A)
    (tag : Option (J ⊕ K)) :
    fullMixedLengthRowFactor μ q ρ v vmin V T tag ≤ A ^ Fintype.card G := by
  cases tag with
  | none => exact one_le_pow₀ hA
  | some tag =>
    cases tag with
    | inl j =>
      change (∏ g, Real.exp ((|(1 - q j) * V g / ρ| * ∑ p, μ g p) * v)) ≤ _
      calc
        _ ≤ ∏ _g : G, A := by
          apply prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
          intro g _
          apply le_trans (Real.exp_le_exp.mpr ?_) hghost
          have hbase0 : 0 ≤ (1 - q j) * V g / ρ :=
            div_nonneg (mul_nonneg (sub_nonneg.mpr (hq1 j)) (hV0 g)) hρ0.le
          have hbase : |(1 - q j) * V g / ρ| ≤ vmax / ρ := by
            rw [abs_of_nonneg hbase0]
            apply div_le_div_of_nonneg_right _ hρ0.le
            calc
              (1 - q j) * V g ≤ 1 * V g :=
                mul_le_mul_of_nonneg_right (by linarith [hq0 j]) (hV0 g)
              _ ≤ vmax := by simpa only [one_mul] using hVmax g
          calc
            _ ≤ (|(1 - q j) * V g / ρ| * 2) * v :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hmass g) (abs_nonneg _)) hv
            _ ≤ ((vmax / ρ) * 2) * v := by gcongr
            _ = _ := by ring
        _ = A ^ Fintype.card G := by simp
    | inr k =>
      exact pow_le_pow_left₀ (unrestricted_edge_row_bound_nonneg hρ1 hv T) hedge _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_length_row_product_le_uniform
    {J K G : Type*} [Fintype G] {P : G → Type*} [∀ g, Fintype (P g)]
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ v vmin vmax : ℝ) (V : G → ℝ) (T : ℕ)
    (hmass : ∀ g, ∑ p, μ g p ≤ 2) (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 0 ≤ v)
    (hV0 : ∀ g, 0 ≤ V g) (hVmax : ∀ g, V g ≤ vmax)
    {A : ℝ} (hA : 1 ≤ A) (hghost : Real.exp (2 * vmax * v / ρ) ≤ A)
    (hedge : unrestrictedEdgeRowBound ρ v vmin T ≤ A)
    (steps : List (Option (J ⊕ K))) :
    (steps.map (fullMixedLengthRowFactor μ q ρ v vmin V T)).prod ≤
      (A ^ Fintype.card G) ^ steps.length := by
  induction steps with
  | nil => simp
  | cons tag steps ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    rw [mul_comm ((A ^ Fintype.card G) ^ steps.length)]
    apply mul_le_mul
      (full_mixed_length_row_factor_le_uniform μ q ρ v vmin vmax V T
        hmass hq0 hq1 hρ0 hρ1 hv hV0 hVmax hA hghost hedge tag) ih
    · exact List.prod_nonneg (fun x hx => by
        obtain ⟨tag, _, rfl⟩ := List.mem_map.mp hx
        exact fullMixedLengthRowFactor_nonneg μ q ρ v vmin V T hρ1 hv tag)
    · exact pow_nonneg (zero_le_one.trans hA) _
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_high_rank_row_power_le {L C A : ℝ} (M N : ℕ)
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hA : 1 ≤ A)
    (hM : (M : ℝ) ≤ C * Real.log L) :
    (A ^ M) ^ (4 * N + 1) ≤ L ^ ((4 * C * Real.log A) * ((N : ℝ) + 1)) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hb := repeated_big_group_energy_cost_le M hL0 hA0 hM
  rw [max_eq_right hA] at hb
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  calc
    _ ≤ (L ^ (C * Real.log A)) ^ (4 * N + 1) :=
      pow_le_pow_left₀ (pow_nonneg hA0 M) hb _
    _ = L ^ ((C * Real.log A) * (4 * N + 1 : ℕ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hL
      push_cast
      nlinarith [mul_nonneg hC hlogA]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_high_rank_total_cost_power_le {L C D E coeff rows mass : ℝ} (N : ℕ)
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hcoeff0 : 0 ≤ coeff) (hrows0 : 0 ≤ rows) (hmass0 : 0 ≤ mass)
    (hcoeff : coeff ≤ L ^ C)
    (hrows : rows ≤ L ^ (D * ((N : ℝ) + 1))) (hmass : mass ≤ L ^ E) :
    (coeff ^ N * rows) * mass ≤ L ^ ((C + D + E) * ((N : ℝ) + 1)) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  calc
    _ ≤ ((L ^ C) ^ N * L ^ (D * ((N : ℝ) + 1))) * L ^ E :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ hcoeff0 hcoeff N) hrows hrows0
        (pow_nonneg (Real.rpow_nonneg hL0.le _) N)) hmass hmass0
          (mul_nonneg (pow_nonneg (Real.rpow_nonneg hL0.le _) N) (Real.rpow_nonneg hL0.le _))
    _ = L ^ (C * N + D * ((N : ℝ) + 1) + E) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le,
        ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hL
      nlinarith [mul_nonneg hE (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_high_rank_envelope_cost_power_le
    {L C D E coeff envelope rows mass tau : ℝ} (N rank : ℕ)
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hcoeff0 : 0 ≤ coeff) (henvelope0 : 0 ≤ envelope)
    (hrows0 : 0 ≤ rows) (hmass0 : 0 ≤ mass) (htau : 0 ≤ tau)
    (hcoeff : coeff * envelope ≤ L ^ C)
    (hrows : rows ≤ L ^ (D * ((N : ℝ) + 1))) (hmass : mass ≤ L ^ E) :
    (tau ^ rank * coeff ^ N * rows * envelope ^ N) * mass ≤
      L ^ ((C + D + E) * ((N : ℝ) + 1)) * tau ^ rank := by
  calc
    _ = (((coeff * envelope) ^ N * rows) * mass) * tau ^ rank := by
      rw [mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (root_high_rank_total_cost_power_le N hL hC hE
        (mul_nonneg hcoeff0 henvelope0) hrows0 hmass0 hcoeff hrows hmass)
      (pow_nonneg htau rank)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_root_high_rank_contribution_power_le {qmax vs : ℝ}
    (hqmax0 : 0 ≤ qmax) (hqmax1 : qmax < 1) (hvs : 0 < vs) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧
    ∀ (I : Type) (N M J n B : ℕ) (P : Fin N → Finset ℕ)
      (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
      [∀ z : PhysicalPrime P, NeZero z.2.val]
      (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
      (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅) (k : ℕ → I → ℤ)
      (V : Fin N → ℝ) (q : ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ)
      (retention : Fin (n + 2) → ℝ) (ρ : ℝ),
      (∀ s : ↥groupsᶜ, vs ≤ V s.val) → Real.sqrt q ≤ qmax →
      ∀ (_i0 : patterns) (v vmin : ℝ) (η : Fin M → ℝ) (τ : ℝ) (T : ℕ),
      (∀ g, ∑ p ∈ P (e.symm g).val, 1 / (p : ℝ) = V (e.symm g).val) →
      (∀ g p, 0 ≤ β g p / V (e.symm g).val) →
      (∀ g, ∑ p, β g p / V (e.symm g).val ≤ 2) →
      (∀ g, 0 ≤ η g) → (∀ g p, β g p / V (e.symm g).val ≤ η g) →
      (∀ j g, (|(1 - retention j) * V (e.symm g).val / ρ| * η g) * v ≤ τ) →
      (∀ g, η g ≤ τ) → (∀ j, 0 ≤ retention j) → (∀ j, retention j ≤ 1) →
      0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ V (e.symm g).val) →
      (∀ j, retention j / ρ ^ 2 + ((1 - retention j) / ρ) / v ≤ 1) →
      (∀ (i : patterns) g, (physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))ᶜ.card ≤ T) →
      0 ≤ τ →
      ∀ (H : ℝ), 1 ≤ H → ∀ (ζ : ℕ → I → ℝ)
      (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
        PhysicalAuxLabels P (C i) → ℂ) (θ : ℝ),
      (∀ time < n + 1, ∀ i ∈ patterns, ∀ L R a, ‖K time i L R a‖ ≤ H) →
      (∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p) →
      (∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p) →
      (∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val)) →
      (∀ s : ↥groupsᶜ, ∑ p ∈ P s.val, 1 / (p : ℝ) = V s.val) →
      ∀ (encode : ((g : Fin M) × P (e.symm g).val) → ℤ), Function.Injective encode →
      ∀ (L Cgroup Ccoeff Ch Arow vmax : ℝ),
      1 ≤ L → 0 ≤ Cgroup → 0 ≤ Ccoeff → 0 ≤ Ch → 1 ≤ Arow →
      Real.exp (2 * vmax * v / ρ) ≤ Arow → unrestrictedEdgeRowBound ρ v vmin T ≤ Arow →
      (∀ g : Fin M, V (e.symm g).val ≤ vmax) → (M : ℝ) ≤ Cgroup * Real.log L →
      (A ^ groupsᶜ.card * (patterns.card : ℝ)) * H ≤ L ^ Ccoeff →
      (∏ g, (∑ p, β g p / V (e.symm g).val) ^ (J + ell)) ≤ L ^ Ch →
      ∀ (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B)),
      ‖physicalRootForestContribution groups e patterns C hC k V q ζ K θ β retention ρ code‖ ≤
        L ^ ((Ccoeff + 4 * Cgroup * Real.log Arow + Ch) * (((n + 1 : ℕ) : ℝ) + 1)) *
          τ ^ birthForestRank code := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_root_high_rank_contribution_bound
    hqmax0 hqmax1 hvs ell
  refine ⟨A, hA, ?_⟩
  intro I N M J n B P groups e _ patterns C hC k V q β retention ρ hVs hq i0 v vmin η τ T
    hMass hμ hmass hη hμatom hghost hedge hq0 hq1 hρ0 hρ1 hv hvmin hV hD ht hτ
    H hH ζ K θ hK hPs hPb hdis hSmallMass encode hinj
    L Cgroup Ccoeff Ch Arow vmax hL hCgroup hCcoeff hCh hArow hrowghost hrowedge hVmax
    hM hcoeff hInitial code
  let steps := (List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))
  let rows := (steps.map (fullMixedLengthRowFactor
    (fun g p => β g p / V (e.symm g).val) retention ρ v vmin
      (fun g => V (e.symm g).val) T)).prod
  have hrows0 : 0 ≤ rows := by
    apply List.prod_nonneg
    intro a ha
    obtain ⟨tag, _, rfl⟩ := List.mem_map.mp ha
    exact fullMixedLengthRowFactor_nonneg _ _ _ _ _ _ _ hρ1 (zero_lt_one.trans hv).le tag
  have hrow1 : rows ≤ (Arow ^ M) ^ (4 * (n + 1) + 1) := by
    have hh := full_mixed_length_row_product_le_uniform
      (fun g p => β g p / V (e.symm g).val) retention ρ v vmin vmax
      (fun g => V (e.symm g).val) T hmass hq0 hq1 hρ0 hρ1 (zero_lt_one.trans hv).le
      (fun g => (hvmin.trans_le (hV g)).le) hVmax hArow hrowghost hrowedge steps
    simpa only [steps, List.length_map, List.length_range, Fintype.card_fin] using hh
  have hrows := hrow1.trans (root_high_rank_row_power_le M (n + 1) hL hCgroup hArow hM)
  have hcost := root_high_rank_envelope_cost_power_le (n + 1) (birthForestRank code)
    hL hCcoeff hCh
    (mul_nonneg (pow_nonneg (zero_le_one.trans hA) _) (Nat.cast_nonneg _))
    (zero_le_one.trans hH) hrows0
    (prod_nonneg (fun g _ => pow_nonneg (sum_nonneg (fun p _ => hμ g p)) _))
    hτ hcoeff hrows hInitial
  exact (@hbound I N M J n B P groups e inferInstance patterns C hC k V q β
    retention ρ hVs hq i0 v vmin η τ T hMass hμ hmass hη hμatom hghost hedge
    hq0 hq1 hρ0 hρ1 hv hvmin hV hD ht hτ H hH ζ K θ hK hPs hPb hdis
    hSmallMass encode hinj code).trans hcost
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
end
