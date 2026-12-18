import Conjectures.Erdos.P1057.Part075

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset Filter
open scoped Topology BigOperators Classical
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actual_exists_realized_root_projected_edge_costs
    {qsmall vsmall scale : ℝ} (hq0 : 0 ≤ qsmall) (hq1 : qsmall < 1)
    (hvs : 0 < vsmall) (hscale : 0 < scale) (ell : ℕ) (C₂ : ℝ) :
    ∃ A Cbad : ℝ, 1 ≤ A ∧ 1 ≤ Cbad ∧ ∀
    (c s z a v D ε E beta tau : ℝ)
    (m J : ℕ)
    (_hc : 0 < c) (_hs : 0 ≤ s) (_hz : 0 ≤ z) (_ha : 0 ≤ a)
    (_hv : 0 < v) (_hD : 0 ≤ D) (_hε : 0 < ε) (_htau : 0 ≤ tau)
    (_hell : 0 < ell) (_hml : ell ≤ m)
    (_hgap : beta * Real.log ((ell : ℝ) ^ ell / (m : ℝ) ^ ell) / 2 ≤ -(E + 2))
    (_hDgap : (m : ℝ) * a * Real.log 3 + E + 2 ≤ D),
    let κ := a * Real.log (primeFiberFactorBound v m)
    let s' := s + ε
    let A₀ := D + 2 * (s' + 1)
    let q := 2 * κ + (s' + 1) + 2 * A₀ + 3
    let w := 4 * q + max z q + A₀ + 2
    let x := (s' + w + 2) + 2 * A₀ + 2
    ∀ᶠ L : ℝ in atTop,
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ {N M n B : ℕ} (P : Fin N → Finset ℕ)
      [∀ z : PhysicalPrime P, NeZero z.2.val]
      (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
      [∀ z : PhysicalPrime (fun a : ↥groupsᶜ => P a.val), NeZero z.2.val]
      [∀ g (p : P (reindex.symm g).val), NeZero p.val]
      (hPs : ∀ (a : ↥groupsᶜ) p, p ∈ P a.val → Nat.Prime p)
      (hPb : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → Nat.Prime p)
      (hcross : ∀ (a : ↥groupsᶜ) (g : Fin M), Disjoint (P a.val) (P (reindex.symm g).val))
      (_R : CandidateMixedPoolRealization scale L (fun a : ↥groupsᶜ => P a.val)
        (fun g : Fin M => P (reindex.symm g).val)) (V : Fin N → ℝ),
    Pairwise (fun g h : Fin M => Disjoint (P (reindex.symm g).val) (P (reindex.symm h).val)) →
    (∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → p.Prime ∧ Q < p) →
    (∀ g : Fin M, ∑ p ∈ P (reindex.symm g).val, 1 / (p : ℝ) = V (reindex.symm g).val) →
    (∀ g : Fin M, v ≤ V (reindex.symm g).val) →
    (∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → Real.log p ≤ L ^ s) →
    (M : ℝ) ≤ a * Real.log L →
    (∀ g : Fin M, ∃ a b : ℝ, P (reindex.symm g).val = primeBand a b ∧
      Real.exp (L ^ c) ≤ a ∧ 0 ≤ b) →
    ∀ probes : Fin N → Finset (Fin J), (∀ g : Fin M, (probes (reindex.symm g).val).card = m) →
    ∀ r t : Finset (Fin M), ∀ hrt : Disjoint r t,
    beta * Real.log L ≤ (r.card : ℝ) → beta * Real.log L ≤ (t.card : ℝ) →
    ∀ (ζ : ℕ → ℝ) (k : ℕ → ℤ) (θ : ℝ),
    (∀ j : Fin (n + 1), |ζ (n-j.val)| ≤ L ^ z) →
    (∀ j : Fin (n + 1), k (n-j.val) ≠ 0) →
    (∀ j : Fin (n + 1), ((k (n-j.val)).natAbs : ℝ) ≤ L ^ C₂) →
    ∀ baseline : (g : Fin M) → P (reindex.symm g).val → ℝ,
    ∀ T Pmin : ℝ, 0 ≤ T → T ≤ L ^ tau → Real.exp (L ^ c) ≤ Pmin →
    (∀ (g : Fin M) (p : P (reindex.symm g).val), Pmin ≤ (p.val : ℝ)) →
    (∀ (g : Fin M) (p : P (reindex.symm g).val), baseline g p = 1 - T / (p.val : ℝ)) →
    (∀ g p, 1 / 2 ≤ baseline g p ∧ baseline g p ≤ 1) →
    (∀ a : ↥groupsᶜ, vsmall ≤ V a.val) →
    ∀ ρ u vmax : ℝ, 0 < ρ → ρ < 1 → 1 < u → (∀ g : Fin M, V (reindex.symm g).val ≤ vmax) →
    ∀ (retention : Fin (n + 2) → ℝ)
      (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
      (encode : ((g : Fin M) × P (reindex.symm g).val) → ℤ)
      (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
          ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
        Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
          ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ),
    let f := physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex
    let patterns := (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell)
      probes (r.map f) (t.map f)))
    let C := repeatedBigPrimePatternCut (ell := ell) probes (r.map f) (t.map f)
    let ζroot := fun time (_ : RepeatedBigPrimePatternIndex (ell := ell)
      probes (r.map f) (t.map f)) => ζ time
    let kroot := fun time (_ : RepeatedBigPrimePatternIndex (ell := ell)
      probes (r.map f) (t.map f)) => k time
    let β := fun (g : Fin M) (p : P (reindex.symm g).val) =>
      ((p.val : ℝ)*baseline g p)⁻¹
    let hC : ∀ i : patterns, ∀ a : ↥groupsᶜ, C i.val a.val = ∅ :=
      fun i a => physical_root_prime_full_pattern_small_cut groups reindex probes r t i.val a
    let K := fun (time : ℕ)
      (i : RepeatedBigPrimePatternIndex (ell := ell) probes (r.map f) (t.map f))
      (L R : PhysicalMarkLists P J ell) (aux : PhysicalAuxLabels P (C i)) =>
      if time % 2 = 0 then
        (starRingEnd ℂ) (physicalRootPrimeKernel P V probes (r.map f) (t.map f)
          ((Finset.disjoint_map f).mpr hrt) Q h ξ i R L aux)
      else physicalRootPrimeKernel P V probes (r.map f) (t.map f)
        ((Finset.disjoint_map f).mpr hrt) Q h ξ i L R aux
    let row := physicalRootFourierRow groups reindex patterns C hC kroot V qsmall ζroot K θ β retention ρ
      hPs hPb hcross code encode ν
    let Wroot := physicalSmallBigMeasure (fun a : ↥groupsᶜ => V a.val)
      (productMemoryWeight (fun g p => β g p / V (reindex.symm g).val)
        (fun g => unrestrictedResidueWeight (fun p => β g p / V (reindex.symm g).val)))
    let decay := A ^ groupsᶜ.card *
      (L ^ (-E) + 2 * repeatedBigFamilyEnvelope M m Q ξ *
        Real.sqrt ((B : ℝ) / (((J + ell).choose ell) ^ groupsᶜ.card : ℕ)) *
        Real.sqrt (unrestrictedEdgeEnergyBound ρ u v vmax (ell + m) ^ M))
    let excess := max decay (repeatedBigFamilyEnvelope M m Q ξ * Cbad ^ groupsᶜ.card *
      Real.sqrt (unrestrictedEdgeEnergyBound ρ u v vmax (ell + m) ^ M))
    0 < decay ∧ decay ≤ excess ∧
      ∀ (j : Fin (n + 1))
        (F : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex → ℂ),
      (∀ d, ProductMemorySymmetric (fun x => F (d,x))) →
      cleanActiveNorm Wroot (row none (row (some (.inr j)) (row none F))) ≤
        (if j ∈ physicalSelectedAffectedEdges (fun _ : Fin M => J + ell) B (n + 1) code
          then excess else decay) * cleanActiveNorm Wroot F := by
  obtain ⟨A, hA, hgood⟩ := actual_exists_realized_root_projected_good_norm_bound
    hq0 hq1 hvs hscale ell C₂
  obtain ⟨Cbad, hCbad, hbad⟩ := exists_physical_root_projected_prime_edge_norm_bound
    hq0 hq1 hvs ell
  refine ⟨A, Cbad, hA, hCbad, ?_⟩
  intro c s z a v D ε E beta tau m J hc hs hz ha hv hD hε htau hell hml hgap hDgap
    κ s' A₀ q w x
  filter_upwards [hgood c s z a v D ε E beta tau m J hc hs hz ha hv hD hε htau
    hell hml hgap hDgap, eventually_gt_atTop (0 : ℝ)] with L hL hLpos
  intro Q h ξ N M n B P _ groups reindex _ _ hPs hPb hcross R V hbdis hprime hmass hV
    hlog hcard hband probes hprobes r t hrt hr ht ζ k θ hζ hk hkmax baseline T Pmin
    hT hTmax hPmin hPlow hbaseline hbaselineBounds hVs ρ u vmax hρ0 hρ1 hu hVhi
    retention code encode ν f patterns C ζroot kroot β hC K row Wroot decay excess
  have hdecay : 0 < decay := by
    apply mul_pos (pow_pos (lt_of_lt_of_le zero_lt_one hA) _)
    apply add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hLpos _)
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (repeated_big_family_envelope_nonneg M m Q ξ))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  refine ⟨hdecay, le_max_left _ _, ?_⟩
  intro j F hF
  by_cases hj : j ∈ physicalSelectedAffectedEdges (fun _ : Fin M => J + ell) B (n + 1) code
  · rw [if_pos hj]
    have hb := hbad groups reindex V probes r t hrt Q h ξ ζ k θ baseline ρ
      hPs hPb hcross retention code encode ν m (fun g => (hprobes g).le)
      (Real.rpow_pos_of_pos hLpos _) hVs hmass hbaselineBounds
      u v vmax hρ0 hρ1 hu hv hV hVhi j F hF
    change cleanActiveNorm Wroot (row none (row (some (.inr j)) (row none F))) ≤
      (repeatedBigFamilyEnvelope M m Q ξ * Cbad ^ groupsᶜ.card *
        Real.sqrt (unrestrictedEdgeEnergyBound ρ u v vmax (ell + m) ^ M)) *
        cleanActiveNorm Wroot F at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  · rw [if_neg hj]
    exact hL P groups reindex hPs hPb hcross R V hbdis hprime hmass hV hlog hcard hband
      probes hprobes r t hrt hr ht ζ k θ j (hζ j) (hk j) (hkmax j) baseline T Pmin
      hT hTmax hPmin hPlow hbaseline hbaselineBounds hVs ρ u vmax hρ0 hρ1 hu hVhi
      retention code encode ν hj F hF
end Bounty.WeakZeroFree
end
end
section
end
section
open scoped Topology BigOperators Classical
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_mixed_full_scalar_budget {scale : ℝ} (hs : 0 < scale)
    (ell : ℕ) (hell : 0 < ell) (J₀ : ℕ) (A C K G : ℝ)
    (hA : 0 ≤ A) (hK : 0 ≤ K) :
    ∃ J : ℕ, J₀ ≤ J ∧ ∀ᶠ L : ℝ in atTop, ∀ F : ℝ, F ≤ L^C →
      A^(candidateSmallPIndices scale L).card *
        (L^(-(G+candidateMixedRareCostExponent A 1+1)) +
          2*F*Real.sqrt ((⌈L^2⌉₊ : ℝ)/
            (((J+ell).choose ell)^(candidateSmallPIndices scale L).card : ℕ))*
            Real.sqrt (K^(candidateBigPIndices scale L).card)) ≤ L^(-G) := by
  obtain ⟨J,hJ,_,hrare⟩ := exists_candidate_mixed_rare_parameter hs ell hell J₀ A K C G hA hK
  refine ⟨J,hJ,?_⟩
  filter_upwards [hrare,eventually_candidate_mixed_conditioning_cost_le hs,
    eventually_gt_atTop (0 : ℝ)] with L hr hc hL
  intro F hF
  have hAcost : A^(candidateSmallPIndices scale L).card ≤
      L^candidateMixedRareCostExponent A 1 := by
    simpa only [one_pow, Real.sqrt_one, mul_one] using hc A 1 hA (by norm_num)
  have hclean : A^(candidateSmallPIndices scale L).card *
      L^(-(G+candidateMixedRareCostExponent A 1+1)) ≤ L^(-(G+1)) := by
    calc
      _ ≤ L^candidateMixedRareCostExponent A 1 *
          L^(-(G+candidateMixedRareCostExponent A 1+1)) :=
        mul_le_mul_of_nonneg_right hAcost (Real.rpow_nonneg hL.le _)
      _ = _ := by rw [← Real.rpow_add hL]; congr 1; ring
  have hdirty : A^(candidateSmallPIndices scale L).card *
      (2*F*Real.sqrt ((⌈L^2⌉₊ : ℝ)/
        (((J+ell).choose ell)^(candidateSmallPIndices scale L).card : ℕ))*
        Real.sqrt (K^(candidateBigPIndices scale L).card)) ≤
      2*L^C*(A^(candidateSmallPIndices scale L).card*
        Real.sqrt (K^(candidateBigPIndices scale L).card))*
        Real.sqrt ((⌈L^2⌉₊ : ℝ)/
          (((J+ell).choose ell)^(candidateSmallPIndices scale L).card : ℕ)) := by
    calc
      _ ≤ A^(candidateSmallPIndices scale L).card *
          (2*L^C*Real.sqrt ((⌈L^2⌉₊ : ℝ)/
            (((J+ell).choose ell)^(candidateSmallPIndices scale L).card : ℕ))*
            Real.sqrt (K^(candidateBigPIndices scale L).card)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF (by norm_num))
              (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (pow_nonneg hA _)
      _ = _ := by ring
  rw [mul_add]
  exact (add_le_add hclean hdirty).trans hr.2
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_root_low_rank_budget {scale : ℝ} (hs : 0 < scale)
    (ell : ℕ) (hell : 0 < ell) (J₀ : ℕ) (A Cbad C K Kghost G : ℝ)
    (hA : 0 ≤ A) (hCbad : 0 ≤ Cbad) (hK : 0 ≤ K) (hKghost : 0 ≤ Kghost) (hG : 0 ≤ G) :
    ∃ J : ℕ, J₀ ≤ J ∧ ∀ᶠ L : ℝ in atTop,
      ∀ F : ℝ, 0 ≤ F → F ≤ L^C → ∀ cap : ℕ, cap ≤ Nat.ceil (L^2) →
      let small := (candidateSmallPIndices scale L).card
      let big := (candidateBigPIndices scale L).card
      let decay := A^small * (L^(-(G+candidateMixedRareCostExponent A 1+1)) +
        2*F*Real.sqrt ((cap : ℝ)/(((J+ell).choose ell)^small : ℕ))*Real.sqrt (K^big))
      decay ≤ L^(-G) ∧
      max decay (F*Cbad^small*Real.sqrt (K^big)) ≤
        L^(max 0 (C+candidateMixedRareCostExponent Cbad K)) ∧
      Real.sqrt (Kghost^big) ≤ L^(max 0 (candidateMixedRareCostExponent 1 Kghost)) ∧
      (2 : ℝ)^((J+ell)*big) ≤
        L^(max 0 (candidateMixedRareCostExponent 1 ((2 : ℝ)^(2*(J+ell))))) := by
  obtain ⟨J,hJ,hbudget⟩ := exists_candidate_mixed_full_scalar_budget hs ell hell J₀ A C K G hA hK
  refine ⟨J,hJ,?_⟩
  filter_upwards [hbudget, eventually_candidate_mixed_conditioning_cost_le hs,
    eventually_ge_atTop (1 : ℝ)] with L hbudget hcost hL
  intro F hF0 hF cap hcap small big decay
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hsqrt : Real.sqrt ((cap : ℝ)/(((J+ell).choose ell)^small : ℕ)) ≤
      Real.sqrt ((Nat.ceil (L^2) : ℝ)/(((J+ell).choose ell)^small : ℕ)) := by
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcap) (Nat.cast_nonneg _))
  have hdecay : decay ≤ L^(-G) := by
    apply le_trans ?_ (hbudget F hF)
    apply mul_le_mul_of_nonneg_left ?_ (pow_nonneg hA _)
    apply add_le_add (le_refl _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt (by positivity)) (Real.sqrt_nonneg _)
  have hbad : F*Cbad^small*Real.sqrt (K^big) ≤
      L^(C+candidateMixedRareCostExponent Cbad K) := by
    calc
      _ = F*(Cbad^small*Real.sqrt (K^big)) := by ring
      _ ≤ L^C*L^(candidateMixedRareCostExponent Cbad K) :=
        mul_le_mul hF (hcost Cbad K hCbad hK)
          (mul_nonneg (pow_nonneg hCbad _) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hL0.le _)
      _ = _ := (Real.rpow_add hL0 _ _).symm
  have hghost : Real.sqrt (Kghost^big) ≤ L^(candidateMixedRareCostExponent 1 Kghost) := by
    simpa only [one_pow, one_mul] using hcost 1 Kghost (by norm_num) hKghost
  have hmass : (2 : ℝ)^((J+ell)*big) ≤
      L^(candidateMixedRareCostExponent 1 ((2 : ℝ)^(2*(J+ell)))) := by
    have hm := hcost 1 ((2 : ℝ)^(2*(J+ell))) (by norm_num) (by positivity)
    simp only [one_pow, one_mul] at hm
    have heq : Real.sqrt (((2 : ℝ)^(2*(J+ell)))^big) = (2 : ℝ)^((J+ell)*big) := by
      rw [← pow_mul, show 2*(J+ell)*big = ((J+ell)*big)*2 by ring, pow_mul,
        Real.sqrt_sq (by positivity)]
    rwa [heq] at hm
  refine ⟨hdecay, max_le ?_ ?_, ?_, ?_⟩
  · exact hdecay.trans (Real.rpow_le_rpow_of_exponent_le hL
      ((neg_nonpos.mpr hG).trans (le_max_left _ _)))
  · exact hbad.trans (Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _))
  · exact hghost.trans (Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _))
  · exact hmass.trans (Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _))
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_big_family_envelope {scale q x : ℝ}
    (hs : 0 < scale) (hq : 0 ≤ q) (hx : 0 ≤ x) (m : ℕ) :
    let a : ℝ := 2 / (5 * Real.log 2)
    let C : ℝ := (m : ℝ) * a * Real.log 2 + 4*q + 2*x + 1
    ∀ᶠ L : ℝ in atTop, ∀ (Q : ℕ) (ξ : ℝ),
      (Q : ℝ) ≤ L^q → L^(-x) ≤ ξ →
      0 ≤ repeatedBigFamilyEnvelope (candidateBigPIndices scale L).card m Q ξ ∧
      repeatedBigFamilyEnvelope (candidateBigPIndices scale L).card m Q ξ ≤ L^C := by
  intro a C
  obtain ⟨v, V, _, _, hpools⟩ := exists_candidate_P_pool_bounds hs
  filter_upwards [hpools, eventually_ge_atTop (2 : ℝ)] with L hpools hL
  intro Q ξ hQ hξ
  have hL0 : 0 < L := by linarith
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hcard : ((candidateBigPIndices scale L).card : ℝ) ≤ a * Real.log L := by
    apply (Nat.cast_le.mpr (card_le_card
      (show candidateBigPIndices scale L ⊆ candidatePIndices scale L from subset_union_right))).trans
    exact hpools.2.2.2.1
  refine ⟨repeated_big_family_envelope_nonneg _ _ _ _, ?_⟩
  calc
    _ ≤ 2 * L^((m : ℝ)*a*Real.log 2 + 4*q + 2*x) :=
      repeated_big_family_envelope_le _ m Q (by linarith) ha hq hx hcard hQ hξ
    _ ≤ L * L^((m : ℝ)*a*Real.log 2 + 4*q + 2*x) :=
      mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le _)
    _ = L^C := by rw [mul_comm, ← Real.rpow_add_one hL0.ne']
end Bounty
end
section
open Finset Filter
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_selected_parameter_order {scale beta : ℝ}
    (hs : 0 < scale) (hbeta : 0 < beta) (ell : ℕ) (hell : 0 < ell)
    (A Cbad Ework s z ε ρ u v vmax Kghost : ℝ)
    (hA : 0 ≤ A) (hCbad : 0 ≤ Cbad) (hEwork : 0 ≤ Ework)
    (hs' : 0 ≤ s) (hz : 0 ≤ z) (hε : 0 < ε) (hKghost : 0 ≤ Kghost) :
    let a : ℝ := 2 / (5 * Real.log 2)
    let Cv := max 0 (candidateMixedRareCostExponent 1 Kghost)
    let G := Ework + Cv + 2
    0 ≤ G ∧ Ework + Cv + 2 ≤ G ∧
    ∃ (E : ℝ) (m : ℕ) (D : ℝ),
      E = G + candidateMixedRareCostExponent A 1 + 1 ∧
      ell ≤ m ∧ 0 ≤ D ∧
      beta * Real.log ((ell : ℝ)^ell / (m : ℝ)^ell) / 2 ≤ -(E+2) ∧
      (m : ℝ)*a*Real.log 3 + E+2 ≤ D ∧
      let κ := a * Real.log (primeFiberFactorBound v m)
      let s₁ := s + ε
      let A₀ := D + 2*(s₁+1)
      let q := 2*κ + (s₁+1) + 2*A₀ + 3
      let w := 4*q + max z q + A₀ + 2
      let x := (s₁+w+2) + 2*A₀ + 2
      let C := (m : ℝ)*a*Real.log 2 + 4*q + 2*x + 1
      let Kedge := unrestrictedEdgeEnergyBound ρ u v vmax (ell+m)
      let Ca := max 0 (C + candidateMixedRareCostExponent Cbad Kedge)
      0 ≤ q ∧ 0 ≤ w ∧ 0 ≤ x ∧ 0 ≤ C ∧ 0 ≤ Ca ∧ 0 ≤ Cv ∧
      ∀ J₀ : ℕ, ∃ J : ℕ, max m J₀ ≤ J ∧
        let Ch := max 0 (candidateMixedRareCostExponent 1 ((2 : ℝ)^(2*(J+ell))))
        0 ≤ Ch ∧ ∀ᶠ L : ℝ in atTop,
          let Q := ⌊L^q⌋₊
          let ξ := L^(-x)
          let small := (candidateSmallPIndices scale L).card
          let big := (candidateBigPIndices scale L).card
          let F := repeatedBigFamilyEnvelope big m Q ξ
          0 ≤ F ∧ F ≤ L^C ∧ ∀ cap : ℕ, cap ≤ Nat.ceil (L^2) →
            let decay := A^small * (L^(-E) +
              2*F*Real.sqrt ((cap : ℝ)/(((J+ell).choose ell)^small : ℕ))*Real.sqrt (Kedge^big))
            decay ≤ L^(-G) ∧ max decay (F*Cbad^small*Real.sqrt (Kedge^big)) ≤ L^Ca ∧
              Real.sqrt (Kghost^big) ≤ L^Cv ∧ (2 : ℝ)^((J+ell)*big) ≤ L^Ch := by
  intro a Cv G
  have hG : 0 ≤ G := by dsimp [G]; positivity
  refine ⟨hG,le_rfl,?_⟩
  let E := G + candidateMixedRareCostExponent A 1 + 1
  have ha : 0 ≤ a := by dsimp [a]; positivity
  obtain ⟨m,D,hm,hD,hgap,hDgap⟩ := exists_repeated_big_clean_parameters ell hell a E hbeta
  refine ⟨E,m,D,rfl,hm,hD,hgap,hDgap,?_⟩
  intro κ s₁ A₀ q w x C Kedge Ca
  have hexp := repeated_big_prime_kernel_exponents_nonneg s z a v D ε m hs' hz ha hD hε.le
  have hq : 0 ≤ q := hexp.2.2.2.1
  have hw : 0 ≤ w := hexp.2.2.2.2.1
  have hx : 0 ≤ x := hexp.2.2.2.2.2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨hq,hw,hx,hC,le_max_left _ _,le_max_left _ _,?_⟩
  intro J₀
  have hKedge : 0 ≤ Kedge := unrestrictedEdgeEnergyBound_nonneg ρ u v vmax (ell+m)
  obtain ⟨J,hJ,hbudget⟩ := exists_candidate_root_low_rank_budget hs ell hell (max m J₀)
    A Cbad C Kedge Kghost G hA hCbad hKedge hKghost hG
  refine ⟨J,hJ,?_⟩
  intro Ch
  refine ⟨le_max_left _ _,?_⟩
  filter_upwards [hbudget, eventually_candidate_big_family_envelope hs hq hx m,
    eventually_gt_atTop (0 : ℝ)] with L hbudget hfamily hL
  intro Q ξ small big F
  have hF := hfamily Q ξ (Nat.floor_le (Real.rpow_nonneg hL.le _)) le_rfl
  refine ⟨hF.1,hF.2,?_⟩
  intro cap hcap
  exact hbudget F hF.1 hF.2 cap hcap
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_ghost_scalar_budget {q W vmax : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 3/4)
    (hvmax : 0 ≤ vmax) (hW0 : 0 ≤ W) (hW : W ≤ 2*vmax+1) :
    q/(9/10 : ℝ)^2 + (((1-q)*W)/(9/10 : ℝ))/(100*(vmax+1)) ≤ 1 := by
  have hq : q/(9/10 : ℝ)^2 ≤ 25/27 := by
    apply (div_le_iff₀ (by norm_num)).2
    nlinarith
  have hmul : (1-q)*W ≤ W := by nlinarith
  have hterm : (((1-q)*W)/(9/10 : ℝ))/(100*(vmax+1)) ≤ 1/45 := by
    rw [div_div]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_endpoint_half_schedule_le_three_quarters (edges j : ℕ) :
    physicalEndpointSchedule (1/2) edges j ≤ (3/4 : ℝ) := by
  have hs : Real.sqrt (1/2 : ℝ) ≤ 3/4 := by
    apply (Real.sqrt_le_iff).2
    norm_num
  unfold physicalEndpointSchedule
  split_ifs
  · exact hs
  · norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_endpoint_half_ghost_budgets {vmax : ℝ} (hvmax : 0 ≤ vmax)
    (edges : ℕ) :
    1 < 100*(vmax+1) ∧ ∀ j : ℕ,
      physicalEndpointSchedule (1/2) edges j/(9/10 : ℝ)^2 +
        ((1-physicalEndpointSchedule (1/2) edges j)/(9/10 : ℝ))/(100*(vmax+1)) ≤ 1 ∧
      ∀ V : ℝ, 0 ≤ V → V ≤ vmax →
        physicalEndpointSchedule (1/2) edges j/(9/10 : ℝ)^2 +
          (((1-physicalEndpointSchedule (1/2) edges j)*(2*V))/(9/10 : ℝ))/(100*(vmax+1)) ≤ 1 := by
  refine ⟨by linarith, fun j => ?_⟩
  have hq0 := (physical_endpoint_schedule_unit (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) ≤ 1) edges j).1
  have hq1 := physical_endpoint_half_schedule_le_three_quarters edges j
  constructor
  · simpa only [mul_one] using root_ghost_scalar_budget hq0 hq1 hvmax
      (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 2*vmax+1 by linarith)
  · intro V hV0 hV
    exact root_ghost_scalar_budget hq0 hq1 hvmax (by positivity) (by linarith)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_disjoint_quarter_subsets {G : Type*} [DecidableEq G]
    (s : Finset G) (hs : 2 ≤ s.card) :
    ∃ r t : Finset G, r ⊆ s ∧ t ⊆ s ∧ Disjoint r t ∧
      s.card ≤ 4 * r.card ∧ s.card ≤ 4 * t.card := by
  obtain ⟨r, hrs, hr⟩ := exists_subset_card_eq (Nat.div_le_self s.card 2)
  refine ⟨r, s \ r, hrs, sdiff_subset, ?_, ?_, ?_⟩
  · exact disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hj).2 hi)
  · omega
  · rw [card_sdiff_of_subset hrs, hr]
    omega
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_uniform_card_probes (G : Type*) {m J : ℕ} (hmJ : m ≤ J) :
    ∃ probes : G → Finset (Fin J), (∀ g, (probes g).card = m) ∧
      ∀ g h, probes g = probes h := by
  refine ⟨fun _ => Finset.univ.map (Fin.castLEEmb hmJ), ?_, ?_⟩
  · intro g
    simp
  · intro g h
    rfl
end Bounty
end
section
open Filter Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_selection_beta_pos : 0 < (1 / (80 * Real.log 2) : ℝ) := by
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_disjoint_big_selections {scale : ℝ} (hscale : 0 < scale) :
    ∀ᶠ L : ℝ in atTop,
      ∃ r t : Finset (candidatePIndices scale L), Disjoint r t ∧
        (∀ g ∈ r ∪ t, g.val ∈ candidateBigPIndices scale L) ∧
        (1 / (80 * Real.log 2)) * Real.log L ≤ (r.card : ℝ) ∧
        (1 / (80 * Real.log 2)) * Real.log L ≤ (t.card : ℝ) := by
  obtain ⟨v, V, _, _, hpool⟩ := exists_candidate_P_pool_bounds hscale
  filter_upwards [hpool, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (40 * Real.log 2))] with L hpool hlog
  let emb : (candidateBigPIndices scale L) ↪ (candidatePIndices scale L) :=
    ⟨fun i => ⟨i.val, mem_union_right _ i.property⟩,
      fun a b h => Subtype.ext (congrArg (fun x : candidatePIndices scale L => x.val) h)⟩
  let pool := (candidateBigPIndices scale L).attach.map emb
  have hcard : pool.card = (candidateBigPIndices scale L).card := by
    simp [pool]
  have hmem : ∀ g ∈ pool, g.val ∈ candidateBigPIndices scale L := by
    intro g hg
    obtain ⟨i, _, rfl⟩ := mem_map.mp hg
    exact i.property
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbig := hpool.2.2.1
  have htwo : (2 : ℝ) ≤ (pool.card : ℝ) := by
    rw [hcard]
    calc
      2 = (1 / (20 * Real.log 2)) * (40 * Real.log 2) := by field_simp; ring
      _ ≤ (1 / (20 * Real.log 2)) * Real.log L :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ _ := hbig
  obtain ⟨r, t, hr, ht, hrt, hrc, htc⟩ :=
    exists_disjoint_quarter_subsets pool (by exact_mod_cast htwo)
  have hrc' : (pool.card : ℝ) ≤ 4 * (r.card : ℝ) := by exact_mod_cast hrc
  have htc' : (pool.card : ℝ) ≤ 4 * (t.card : ℝ) := by exact_mod_cast htc
  have hcoef : (1 / (20 * Real.log 2) : ℝ) = 4 * (1 / (80 * Real.log 2)) := by ring
  rw [← hcard, hcoef] at hbig
  refine ⟨r, t, hrt, ?_, ?_, ?_⟩
  · intro g hg
    exact hmem g ((mem_union.mp hg).elim (hr ·) (ht ·))
  · nlinarith
  · nlinarith
end Bounty
end
section
open Filter Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_big_band_endpoints {scale : ℝ} (hscale : 0 < scale) :
    ∀ᶠ L : ℝ in atTop, ∀ j ∈ candidateBigPIndices scale L,
      ∃ a b : ℝ, candidatePBand (scale * L) j = primeBand a b ∧
        Real.exp (L ^ (3/10 : ℝ)) ≤ a ∧ b ≤ Real.exp (L ^ (2/5 : ℝ)) ∧ 0 ≤ b := by
  have hind := eventually_geometric_log_indices_nonneg
    (α := (3/10 : ℝ)) (β := (2/5 : ℝ)) (c₃ := (3/2 : ℝ)) (c₄ := (9/5 : ℝ))
    (by norm_num) (by norm_num) hscale (by norm_num) (by norm_num)
  filter_upwards [hind, eventually_gt_atTop (0 : ℝ)] with L hind hL
  intro j hj
  obtain ⟨hlo, hhi⟩ := dyadic_scale_bounds_of_mem (mul_pos hscale hL)
    (by norm_num : (0 : ℝ) < 3/2) (by norm_num : (0 : ℝ) < 9/5)
    (Real.rpow_pos_of_pos hL (3/10 : ℝ)) (Real.rpow_pos_of_pos hL (2/5 : ℝ)) hind.2 hj
  exact ⟨Real.exp ((3/2) * (scale * L) / 2^j), Real.exp ((9/5) * (scale * L) / 2^j),
    rfl, Real.exp_le_exp.mpr hlo, Real.exp_le_exp.mpr hhi, (Real.exp_pos _).le⟩
end Bounty
end
section
open Filter Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_root_cap_moment_bound {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∀ᶠ L : ℝ in atTop, ∀ b lost : ℕ, L ≤ (b : ℝ) →
      (lost : ℝ) ≤ A*L^(13/25 : ℝ)*Real.log L →
      ((2 : ℝ)^(b+1-lost))⁻¹ * Real.exp (A*L^(13/25 : ℝ)*Real.log L) ≤
        (L^(-D))^(2*Nat.ceil (L^(13/25 : ℝ))) := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hC : 0 ≤ A*(1+Real.log 2)+4*D := by positivity
  filter_upwards [eventually_scaled_log_power hC
    (by norm_num : (13/25 : ℝ) < 1) hlog, eventually_ge_atTop (1 : ℝ)] with L hbudget hL
  intro b lost hb hlost
  rw [Real.rpow_one] at hbudget
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hP : 1 ≤ L^(13/25 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hceil : (Nat.ceil (L^(13/25 : ℝ)) : ℝ) ≤ 2*L^(13/25 : ℝ) := by
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg hL0.le (13/25 : ℝ))
    linarith
  have hAge : A ≤ A*(1+Real.log 2)+4*D := by nlinarith
  have hAX : A*L^(13/25 : ℝ)*Real.log L ≤ L := by
    calc
      _ ≤ (A*(1+Real.log 2)+4*D)*L^(13/25 : ℝ)*Real.log L := by gcongr
      _ ≤ Real.log 2*L := hbudget
      _ ≤ L := by
        have htwo : Real.log 2 ≤ 1 := by
          have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        nlinarith
  have hlb : lost ≤ b+1 := by
    have hle : (lost : ℝ) ≤ b := hlost.trans (hAX.trans hb)
    exact Nat.le_succ_of_le (by exact_mod_cast hle)
  have hsub : ((b+1-lost : ℕ) : ℝ) = (b : ℝ)+1-lost := by
    rw [Nat.cast_sub hlb, Nat.cast_add, Nat.cast_one]
  have hexp : -(Real.log 2*((b : ℝ)+1-lost)) +
      A*L^(13/25 : ℝ)*Real.log L ≤
      Real.log L*(-D*(2*(Nat.ceil (L^(13/25 : ℝ)) : ℝ))) := by
    have hneg : -D*(2*(Nat.ceil (L^(13/25 : ℝ)) : ℝ))*Real.log L ≥
        -4*D*L^(13/25 : ℝ)*Real.log L := by
      have hmul := mul_le_mul_of_nonneg_right hceil (mul_nonneg hD hlogL)
      nlinarith
    have hbl := mul_le_mul_of_nonneg_left hb hlog.le
    have hll := mul_le_mul_of_nonneg_left hlost hlog.le
    nlinarith
  rw [← Real.rpow_natCast (2 : ℝ) (b+1-lost), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Real.exp_neg, ← Real.exp_add, hsub]
  have hright : (L^(-D))^(2*Nat.ceil (L^(13/25 : ℝ))) =
      Real.exp (Real.log L*(-D*(2*(Nat.ceil (L^(13/25 : ℝ)) : ℝ)))) := by
    rw [← Real.rpow_natCast (L^(-D)) (2*Nat.ceil (L^(13/25 : ℝ))),
      ← Real.rpow_mul hL0.le]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Real.rpow_def_of_pos hL0 (-D*((2*Nat.ceil (L^(13/25 : ℝ)) : ℕ) : ℝ)))
  rw [hright]
  apply Real.exp_le_exp.mpr
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hexp
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem constant_pow_le_rpow_of_log_bound {a L C : ℝ} (ha : 1 ≤ a)
    (hL : 0 < L) (n : ℕ) (hn : (n : ℝ) ≤ C*Real.log L) :
    a^n ≤ L^(C*Real.log a) := by
  calc
    _ = Real.exp (Real.log a*(n : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (zero_lt_one.trans_le ha)]
    _ ≤ Real.exp (Real.log a*(C*Real.log L)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn (Real.log_nonneg ha))
    _ = _ := by rw [Real.rpow_def_of_pos hL]; congr 1; ring
end Bounty
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_root_cap_polynomial_moment_bound {A C H D : ℝ}
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hD : 0 ≤ D) :
    ∀ᶠ L : ℝ in atTop, ∀ b lost n : ℕ, L ≤ (b : ℝ) →
      (lost : ℝ) ≤ A*L^(13/25 : ℝ)*Real.log L →
      (n : ℝ) ≤ C*L^(13/25 : ℝ) →
      ((2 : ℝ)^(b+1-lost))⁻¹ * L^(H*((n : ℝ)+1)) ≤
        (L^(-D))^(2*Nat.ceil (L^(13/25 : ℝ))) := by
  let K := max A (H*(C+1))
  have hK : 0 ≤ K := hA.trans (le_max_left _ _)
  filter_upwards [eventually_root_cap_moment_bound hK hD,
    eventually_ge_atTop (1 : ℝ)] with L hmain hL
  intro b lost n hb hlost hn
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hP : 1 ≤ L^(13/25 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hlost' : (lost : ℝ) ≤ K*L^(13/25 : ℝ)*Real.log L := by
    apply hlost.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hL0.le _)) hlog
  have hexponent : H*((n : ℝ)+1) ≤ K*L^(13/25 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left (show (n : ℝ)+1 ≤ (C+1)*L^(13/25 : ℝ) by nlinarith) hH
    have hk := mul_le_mul_of_nonneg_right (le_max_right A (H*(C+1))) (Real.rpow_nonneg hL0.le (13/25 : ℝ))
    dsimp only [K]
    nlinarith
  have hpower : L^(H*((n : ℝ)+1)) ≤ Real.exp (K*L^(13/25 : ℝ)*Real.log L) := by
    calc
      _ = Real.exp (Real.log L*(H*((n : ℝ)+1))) := Real.rpow_def_of_pos hL0 _
      _ ≤ Real.exp (Real.log L*(K*L^(13/25 : ℝ))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hexponent hlog)
      _ = _ := by congr 1; ring
  exact (mul_le_mul_of_nonneg_left hpower (by positivity)).trans (hmain b lost hb hlost')
end Bounty
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonnegative_list_product_le_rpow {α : Type*} {L E : ℝ} (hL : 0 < L)
    (steps : List α) (f : α → ℝ)
    (hf : ∀ x ∈ steps, 0 ≤ f x ∧ f x ≤ L^E) :
    (steps.map f).prod ≤ L^(E*(steps.length : ℝ)) := by
  induction steps with
  | nil => simp
  | cons x xs ih =>
    have hx := hf x (by simp)
    have hxs : ∀ y ∈ xs, 0 ≤ f y ∧ f y ≤ L^E := fun y hy => hf y (by simp [hy])
    have hp : 0 ≤ (xs.map f).prod := by
      apply List.prod_nonneg
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact (hxs z hz).1
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ L^E * L^(E*(xs.length : ℝ)) :=
        mul_le_mul hx.2 (ih hxs) hp (Real.rpow_nonneg hL.le E)
      _ = _ := by rw [← Real.rpow_add hL]; congr 1; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_polynomial_energy_envelope {α : Type*} {L B E M H mass : ℝ}
    (hL : 1 ≤ L) (hB : 0 ≤ B) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hH : 0 ≤ H) (hHpow : H ≤ L^B) (hmass : 0 ≤ mass) (hmasspow : mass ≤ L^M)
    (steps : List α) (f : α → ℝ)
    (hf : ∀ x ∈ steps, 0 ≤ f x ∧ f x ≤ L^E) :
    H^steps.length * Real.sqrt (steps.map f).prod * mass ≤
      L^((B+E+M)*((steps.length : ℝ)+1)) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hpow : H^steps.length ≤ L^(B*(steps.length : ℝ)) := by
    calc
      _ ≤ (L^B)^steps.length := pow_le_pow_left₀ hH hHpow _
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
  have hprod := nonnegative_list_product_le_rpow hL0 steps f hf
  have hone : 1 ≤ L^(E*(steps.length : ℝ)) :=
    Real.one_le_rpow hL (mul_nonneg hE (Nat.cast_nonneg _))
  have hsqrt : Real.sqrt (steps.map f).prod ≤ L^(E*(steps.length : ℝ)) :=
    (Real.sqrt_le_sqrt hprod).trans (Real.sqrt_le_self_iff.mpr (Or.inr hone))
  calc
    _ ≤ L^(B*(steps.length : ℝ))*L^(E*(steps.length : ℝ))*L^M :=
      mul_le_mul (mul_le_mul hpow hsqrt (Real.sqrt_nonneg _) (Real.rpow_nonneg hL0.le _))
        hmasspow hmass (mul_nonneg (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _))
    _ = L^(B*(steps.length : ℝ)+E*(steps.length : ℝ)+M) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hL
      have hn : 0 ≤ (steps.length : ℝ) := Nat.cast_nonneg _
      nlinarith
end Bounty
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_root_cap_weighted_moment_bound {A C B E M D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) (hM : 0 ≤ M) (hD : 0 ≤ D) :
    ∀ᶠ L : ℝ in atTop, ∀ (b lost : ℕ), L ≤ (b : ℝ) →
      (lost : ℝ) ≤ A*L^(13/25 : ℝ)*Real.log L →
      ∀ (α : Type) (steps : List α) (f : α → ℝ),
      (steps.length : ℝ) ≤ C*L^(13/25 : ℝ) →
      (∀ x ∈ steps, 0 ≤ f x ∧ f x ≤ L^E) →
      ∀ H mass : ℝ, 0 ≤ H → H ≤ L^B → 0 ≤ mass → mass ≤ L^M →
      H^steps.length * ((2 : ℝ)^(b+1-lost))⁻¹ * Real.sqrt (steps.map f).prod * mass ≤
        (L^(-D))^(2*Nat.ceil (L^(13/25 : ℝ))) := by
  filter_upwards [eventually_root_cap_polynomial_moment_bound (C := C) hA
    (show 0 ≤ B+E+M by positivity) hD, eventually_ge_atTop (1 : ℝ)] with L hbound hL
  intro b lost hb hlost α steps f hn hf H mass hH hHpow hmass hmasspow
  have he := root_polynomial_energy_envelope hL hB hE hM hH hHpow hmass hmasspow steps f hf
  calc
    _ = ((2 : ℝ)^(b+1-lost))⁻¹ * (H^steps.length * Real.sqrt (steps.map f).prod * mass) := by ring
    _ ≤ ((2 : ℝ)^(b+1-lost))⁻¹ * L^((B+E+M)*((steps.length : ℝ)+1)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ _ := hbound b lost steps.length hb hlost hn
end Bounty
end
section
namespace Bounty
section
variable {H K S G I : Type} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Type} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalMixedWordPath (steps : List (Option (H ⊕ K)))
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B) :=
  FiniteEventPath (PhysicalMixedWordEvent (V := H) (J := J) (ell := ell) n shared B A Δ D)
    (physicalMixedWordTarget n shared B A Δ D kbig) steps s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedWordPeak (steps : List (Option (H ⊕ K)))
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
    (p : PhysicalMixedWordPath n shared B A Δ D kbig steps s) : ℕ :=
  finiteEventPathMaximum (PhysicalMixedWordEvent (V := H) (J := J) (ell := ell) n shared B A Δ D)
    (physicalMixedWordTarget n shared B A Δ D kbig)
    (fun s => productTotalMemory s.2) steps s p
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {H K S G I : Type} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Type} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (ω : ∀ i, A i → ℝ) (μ : ∀ g, P g → ℝ)
  (qghost : H → ℝ) (ρ : ℝ) (Vedge Vghost : G → ℝ) (Vs : S → ℝ) (qsmall : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedWordPositiveWeight (tag : Option (H ⊕ K))
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
    (e : PhysicalMixedWordEvent n shared B A Δ D tag s) : ℝ :=
  |physicalMixedWordWeight n shared B A Δ D kbig (fun i _ => ω i) μ qghost ρ
    (match tag with | some (.inl _) => Vghost | _ => Vedge) Vs (fun _ => qsmall) tag s e|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, Fintype (P g)] in
theorem physical_mixed_word_edge_weight_nonneg
    (hVs : ∀ s, 0 < Vs s) (hω : ∀ i a, 0 ≤ ω i a)
    (hμ : ∀ g p, 0 ≤ μ g p) (hρ : 0 ≤ ρ) (hV : ∀ g, 0 ≤ Vedge g)
    (k : K) (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
    (e : PhysicalMixedWordEvent n shared B A Δ D (some (.inr k) : Option (H ⊕ K)) s) :
    0 ≤ physicalMixedWordWeight n shared B A Δ D kbig (fun i _ => ω i) μ qghost ρ
      Vedge Vs (fun _ => qsmall) (some (.inr k)) s e := by
  apply mul_nonneg (hω e.1 e.2.1)
  apply physical_small_big_positive_weight_nonneg Vs hVs
  intro r d x ev
  exact physical_small_big_full_weight_nonneg n (shared e.1) B
    (fun d c => Δ k e.1 d c e.2.1) (fun d c => D k e.1 d c e.2.1)
    μ ρ Vedge hμ hρ hV r d x ev
variable [Fintype I] [∀ i, Fintype (A i)] [∀ g p, NeZero (n g p)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedWordPositiveAction (tag : Option (H ⊕ K))
    (F : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B → ℂ) :=
  let _ : ∀ tag s, Fintype (PhysicalMixedWordEvent (V := H) (ell := ell) n shared B A Δ D tag s) :=
    physicalMixedWordEventFintype n shared B A Δ D
  finiteLocalEventAction (PhysicalMixedWordEvent (ell := ell) n shared B A Δ D)
    (physicalMixedWordPositiveWeight n shared B A Δ D kbig ω μ qghost ρ Vedge Vghost Vs qsmall)
    (physicalMixedWordTarget n shared B A Δ D kbig) tag F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_positive_edge_eq
    (hVs : ∀ s, 0 < Vs s) (hω : ∀ i a, 0 ≤ ω i a)
    (hμ : ∀ g p, 0 ≤ μ g p) (hρ : 0 ≤ ρ) (hV : ∀ g, 0 ≤ Vedge g)
    (k : K) (F : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B → ℂ) :
    physicalMixedWordPositiveAction n shared B A Δ D kbig ω μ qghost ρ Vedge Vghost Vs qsmall
      (some (.inr k)) F =
    fun s => ∑ i, physicalSmallBigPathPositiveAction n shared B A (Δ k) (D k) (kbig k)
      ω μ qghost ρ Vedge Vghost Vs qsmall (some (.inr i)) F s := by
  funext s
  simp_rw [physical_small_big_path_positive_edge_eq n shared B A (Δ k) (D k) (kbig k)
    ω μ qghost ρ Vedge Vghost Vs qsmall hVs hω hμ hρ hV]
  unfold physicalMixedWordPositiveAction finiteLocalEventAction
  dsimp only [physicalMixedWordEventFintype, PhysicalMixedWordEvent, PhysicalMixedWordEdge]
  simp only [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro a _
  unfold physicalSmallBigFullPhasedAction physicalSmallBigPhasedAction
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  have hw := physical_mixed_word_edge_weight_nonneg n shared B A Δ D kbig ω μ qghost ρ
    Vedge Vs qsmall hVs hω hμ hρ hV k s ⟨i, a, e⟩
  dsimp only [physicalMixedWordPositiveWeight]
  rw [abs_of_nonneg hw]
  simp only [physicalMixedWordWeight, physicalMixedWordTarget, Complex.ofReal_mul, mul_one]
  ring
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {H K S G I : Type} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Type} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (ω : ∀ i, A i → ℝ) (μ : ∀ g, P g → ℝ)
  (qghost : H → ℝ) (ρ : ℝ) (Vedge Vghost : G → ℝ) (Vs : S → ℝ) (qsmall : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedWordVaryingGhostWeight (tag : Option (H ⊕ K))
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
    (e : PhysicalMixedWordEvent (V := H) (J := J) (ell := ell) n shared B A Δ D tag s) : ℝ :=
  physicalMixedWordWeight n shared B A Δ D kbig (fun i _ => ω i) μ qghost ρ
    (match tag with | some (.inl _) => Vghost | _ => Vedge) Vs (fun _ => qsmall) tag s e
variable [Fintype I] [∀ g p, NeZero (n g p)] [∀ i, Fintype (A i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedWordVaryingGhostAction (steps : List (Option (H ⊕ K)))
    (phase : ∀ s, PhysicalMixedWordPath n shared B A Δ D kbig steps s → ℂ)
    (f : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ) :=
  let _ : ∀ (tag : Option (H ⊕ K)) s,
      Fintype (PhysicalMixedWordEvent (V := H) (J := J) (ell := ell) n shared B A Δ D tag s) :=
    physicalMixedWordEventFintype (V := H) (J := J) (ell := ell) n shared B A Δ D
  finiteEventPathAction (PhysicalMixedWordEvent (V := H) (J := J) (ell := ell) n shared B A Δ D)
    (physicalMixedWordTarget n shared B A Δ D kbig)
    (physicalMixedWordVaryingGhostWeight n shared B A Δ D kbig ω μ qghost ρ
      Vedge Vghost Vs qsmall) steps phase f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_varying_ghost_path_norm_le_positive_list
    (steps : List (Option (H ⊕ K)))
    (phase : ∀ s, PhysicalMixedWordPath n shared B A Δ D kbig steps s → ℂ)
    (hphase : ∀ s p, ‖phase s p‖ ≤ 1)
    (f : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)) :
    ‖physicalMixedWordVaryingGhostAction n shared B A Δ D kbig ω μ qghost ρ
      Vedge Vghost Vs qsmall steps phase f s‖ ≤
    (finiteOperatorListAction
      (physicalMixedWordPositiveAction n shared B A Δ D kbig ω μ qghost ρ
        Vedge Vghost Vs qsmall) steps (complexNormEnvelope f) s).re := by
  let _ : ∀ (tag : Option (H ⊕ K)) s,
      Fintype (PhysicalMixedWordEvent (V := H) (J := J) (ell := ell) n shared B A Δ D tag s) :=
    physicalMixedWordEventFintype (V := H) (J := J) (ell := ell) n shared B A Δ D
  exact finite_event_path_norm_le_abs_list_re (PhysicalMixedWordEvent (V := H) (J := J) (ell := ell) n shared B A Δ D)
    (physicalMixedWordTarget n shared B A Δ D kbig)
    (physicalMixedWordVaryingGhostWeight n shared B A Δ D kbig ω μ qghost ρ
      Vedge Vghost Vs qsmall) steps phase hphase f s
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_varying_ghost_path_energy_of_local
    {H K S G I : Type} [Fintype S] [Fintype G] [DecidableEq G] [Fintype I]
    {Ps : S → Finset ℕ} [∀ p : PhysicalPrime Ps, NeZero p.2.val]
    {P : G → Type} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {J ell : ℕ} {M : G → ℕ}
    (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : I → Type) [∀ i, Fintype (A i)]
    (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
    (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
    (ω : ∀ i, A i → ℝ) (μ : ∀ g, P g → ℝ)
    (qghost : H → ℝ) (ρ : ℝ) (Vedge Vghost : G → ℝ) (Vs : S → ℝ) (qsmall : ℝ)
    (hVs : ∀ s, 0 < Vs s) (hμ : ∀ g p, 0 ≤ μ g p)
    (C : Option (H ⊕ K) → ℝ) (hC : ∀ tag, 0 ≤ C tag)
    (hpreserve : ∀ tag (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ), (∀ s, ProductMemorySymmetric (fun x => F (s, x))) →
      ∀ s, ProductMemorySymmetric (fun x =>
        physicalMixedWordPositiveAction n shared B A Δ D kbig ω μ qghost ρ
          Vedge Vghost Vs qsmall tag F (s, x)))
    (hlocal : ∀ tag (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ), (∀ s, ProductMemorySymmetric (fun x => F (s, x))) →
      physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
        (physicalMixedWordPositiveAction n shared B A Δ D kbig ω μ qghost ρ
          Vedge Vghost Vs qsmall tag F) ≤ C tag *
      physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) F)
    (steps : List (Option (H ⊕ K)))
    (phase : ∀ s, PhysicalMixedWordPath n shared B A Δ D kbig steps s → ℂ)
    (hphase : ∀ s p, ‖phase s p‖ ≤ 1)
    (f : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (hf : ∀ s, ProductMemorySymmetric (fun x => f (s, x))) :
    physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
      (physicalMixedWordVaryingGhostAction n shared B A Δ D kbig ω μ qghost ρ
        Vedge Vghost Vs qsmall steps phase f) ≤
      (steps.map C).prod *
        physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) f := by
  rw [← physical_small_big_energy_eq, ← physical_small_big_energy_eq]
  apply finiteWeightedEnergy_le_of_envelope_domination
    (physicalSmallBigMeasure Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))))
    (physical_small_big_measure_nonneg Vs hVs _
      (productMemoryWeight_nonneg μ _ hμ (fun g z => hμ g z.1))) f _
    (finiteOperatorListAction
      (physicalMixedWordPositiveAction n shared B A Δ D kbig ω μ qghost ρ
        Vedge Vghost Vs qsmall) steps)
  · intro s
    exact (physical_mixed_word_varying_ghost_path_norm_le_positive_list n shared B A Δ D
      kbig ω μ qghost ρ Vedge Vghost Vs qsmall steps phase hphase f s).trans (Complex.re_le_norm _)
  · apply finite_operator_list_energy_le _
      (fun F => ∀ s, ProductMemorySymmetric (fun x => F (s, x))) _ hpreserve C hC
    · intro tag F hF
      simpa only [physical_small_big_energy_eq] using hlocal tag F hF
    · intro s
      exact complexNormEnvelope_memory_symmetric (fun x => f (s, x)) (hf s)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {H K S G I : Type} [Fintype S] [Fintype G] [dG : DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Type} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (ω : ∀ i, A i → ℝ) (μ : ∀ g, P g → ℝ)
  (qghost : H → ℝ) (ρ : ℝ) (Vedge Vghost : G → ℝ) (Vs : S → ℝ) (qsmall : ℝ)
variable [Fintype I] [∀ i, Fintype (A i)] [∀ g p, NeZero (n g p)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_positive_ghost_eq
    (hμ : ∀ g p, 0 ≤ μ g p) (j : H) (hq : 0 ≤ qghost j)
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ) :
    physicalMixedWordPositiveAction n shared B A Δ D kbig ω μ qghost ρ
      Vedge Vghost Vs qsmall (some (.inl j)) F =
    physicalSmallBigGhostAction (fun g => physicalGhostRetention (n g) (qghost j) ρ)
      (fun g z => |physicalGhostTermination (n g) (qghost j) ρ z|)
      (fun g z => |physicalGhostBirth (n g) (qghost j) ρ (Vghost g) z|)
      (fun g => unrestrictedResidueWeight (μ g)) M B (fun _ _ => 1) F := by
  funext s
  rw [physical_small_big_ghost_eq_event_sum]
  unfold physicalMixedWordPositiveAction finiteLocalEventAction
  apply sum_congr
  · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
  · intro e _
    change CoupledGhostEvent M B s.2 at e
    simp only [physicalMixedWordPositiveWeight, physicalMixedWordWeight,
      physicalMixedWordTarget, mul_one]
    rw [coupledGhostJointEventWeight_abs]
    · intro g z
      unfold physicalGhostRetention
      split_ifs
      · exact div_nonneg hq (sq_nonneg ρ)
      · exact zero_le_one
    · intro g z
      exact hμ g z.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_positive_permutation_eq [dS : DecidableEq S]
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ) :
    physicalMixedWordPositiveAction n shared B A Δ D kbig ω μ qghost ρ
      Vedge Vghost Vs qsmall none F = physicalSmallBigJointAverage F := by
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  funext s
  rw [physical_small_big_joint_average_eq_sum]
  unfold physicalMixedWordPositiveAction finiteLocalEventAction
  apply sum_congr
  · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
  · intro e _
    change PhysicalPermutations S J ell × FullActiveSlotPermutations M at e
    dsimp only [physicalMixedWordPositiveWeight, physicalMixedWordWeight,
      physicalMixedWordTarget]
    erw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card (PhysicalPermutations S J ell))))
      (fullActivePermutationWeight_nonneg M e.2))]
    congr 3
end
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_weighted_energy_sum_le {X I : Type*} [Fintype X] [Fintype I]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (F : I → X → ℂ) :
    finiteWeightedEnergy w (fun x => ∑ i, F i x) ≤
      (Fintype.card I : ℝ) * ∑ i, finiteWeightedEnergy w (F i) := by
  unfold finiteWeightedEnergy
  calc
    _ ≤ ∑ x, w x * ((Fintype.card I : ℝ) * ∑ i, ‖F i x‖ ^ 2) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      simpa only [card_univ] using finite_complex_sum_norm_sq_le_card univ (fun i => F i x)
    _ = _ := by
      simp_rw [mul_left_comm (w _) (Fintype.card I : ℝ), mul_sum]
      rw [sum_comm]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_mixed_word_edge_energy_bound
    {qsmall vs : ℝ} (hq0 : 0 ≤ qsmall) (hq1 : qsmall < 1) (hvs : 0 < vs) (ell : ℕ) :
    ∃ Ccond : ℝ, 1 ≤ Ccond ∧ ∀ (H K S G I : Type) [Fintype I] [Fintype S] [DecidableEq S]
      [Fintype G] [DecidableEq G]
      (Ps : S → Finset ℕ) [∀ p : PhysicalPrime Ps, NeZero p.2.val]
      (P : G → Type) [∀ g, Fintype (P g)] (n : ∀ g, P g → ℕ)
      [∀ g p, NeZero (n g p)] (J : ℕ) (M : G → ℕ)
      (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : I → Type) [∀ i, Fintype (A i)]
      (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
      (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
      (ω : ∀ i, A i → ℝ) (μ : ∀ g, P g → ℝ) (qghost : H → ℝ) (ρ : ℝ)
      (Vedge Vghost : G → ℝ) (Vs : S → ℝ), (∀ s, vs ≤ Vs s) →
      (∀ k a, 0 ≤ ω k a) → (∀ k, ∑ a, ω k a ≤ 1) →
      ∀ (v vmin vmax : ℝ), 0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ Vedge g) → (∀ g, Vedge g ≤ vmax) →
      (∀ g p, 0 ≤ μ g p) → (∀ g, ∑ p, μ g p ≤ 2) →
      ∀ (T : ℕ), (∀ i g, (shared i g)ᶜ.card ≤ T) →
      ∀ (k : K) (F : PhysicalSmallBigState Ps J ell
        (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ),
      (∀ s, ProductMemorySymmetric (fun x => F (s, x))) →
      physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
        (physicalMixedWordPositiveAction n shared B A Δ D kbig ω μ qghost ρ
          Vedge Vghost Vs qsmall (some (.inr k)) F) ≤
        (Fintype.card I : ℝ) ^ 2 *
          (Ccond ^ (2 * Fintype.card S) * unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G) *
          physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) F := by
  obtain ⟨Ccond, hCcond, hbound⟩ := exists_physical_small_big_path_edge_energy_bound hq0 hq1 hvs ell
  refine ⟨Ccond, hCcond, ?_⟩
  intro H K S G I _ _ dS _ dG
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro Ps _ P _ n _ J M shared B A _ Δ D kbig ω μ qghost ρ Vedge Vghost Vs hVs
    hω hωmass v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht k F hF
  have hVs' : ∀ s, 0 < Vs s := fun s => hvs.trans_le (hVs s)
  erw [physical_mixed_word_positive_edge_eq n shared B A Δ D kbig ω μ qghost ρ
    Vedge Vghost Vs qsmall hVs' hω hμ hρ0.le (fun g => (hvmin.trans_le (hVlo g)).le) k F]
  have hs := finite_weighted_energy_sum_le
    (physicalSmallBigMeasure Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))))
    (physical_small_big_measure_nonneg Vs hVs' _
      (productMemoryWeight_nonneg μ _ hμ (fun g z => hμ g z.1)))
    (fun i => physicalSmallBigPathPositiveAction n shared B A (Δ k) (D k) (kbig k)
      ω μ qghost ρ Vedge Vghost Vs qsmall (some (.inr i)) F)
  simp only [physical_small_big_energy_eq] at hs
  refine hs.trans ?_
  calc
    _ ≤ (Fintype.card I : ℝ) * ∑ _i : I,
        (Ccond ^ (2 * Fintype.card S) * unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G) *
          physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) F := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro i _
      exact hbound H I S G Ps P n J M shared B A (Δ k) (D k) (kbig k)
        ω μ qghost ρ Vedge Vghost Vs hVs hω hωmass v vmin vmax hρ0 hρ1 hv hvmin
        hVlo hVhi hμ hmass T ht i F hF
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      ring_nf
      rfl
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedWordStepEnergy {H K : Type}
    (A ρ v vmin vmaxEdge vmaxGhost : ℝ) (T smallGroups bigGroups patternCount : ℕ) : Option (H ⊕ K) → ℝ
  | none => 1
  | some (.inl _) => physicalGhostUniformEnergyBound ρ vmaxGhost v ^ bigGroups
  | some (.inr _) => (patternCount : ℝ) ^ 2 *
      (A ^ (2 * smallGroups) * unrestrictedEdgeEnergyBound ρ v vmin vmaxEdge T ^ bigGroups)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_step_energy_nonneg {H K : Type}
    (A ρ v vmin vmaxEdge vmaxGhost : ℝ) (T smallGroups bigGroups patternCount : ℕ) (hA : 0 ≤ A)
    (tag : Option (H ⊕ K)) :
    0 ≤ physicalMixedWordStepEnergy A ρ v vmin vmaxEdge vmaxGhost T smallGroups bigGroups patternCount tag := by
  cases tag with
  | none => exact zero_le_one
  | some tag =>
    cases tag with
    | inl j => exact pow_nonneg (Real.exp_pos _).le _
    | inr k => exact mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hA _)
        (pow_nonneg (unrestrictedEdgeEnergyBound_nonneg ρ v vmin vmaxEdge T) _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_mixed_word_path_energy_bound
    {qsmall vs : ℝ} (hq0 : 0 ≤ qsmall) (hq1 : qsmall < 1) (hvs : 0 < vs) (ell : ℕ) :
    ∃ Ccond : ℝ, 1 ≤ Ccond ∧ ∀ (H K S G I : Type) [Fintype I] [Fintype S] [DecidableEq S]
      [Fintype G] [DecidableEq G]
      (Ps : S → Finset ℕ) [∀ p : PhysicalPrime Ps, NeZero p.2.val]
      (P : G → Type) [∀ g, Fintype (P g)] (n : ∀ g, P g → ℕ)
      [∀ g p, NeZero (n g p)] (J : ℕ) (M : G → ℕ)
      (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : I → Type) [∀ i, Fintype (A i)]
      (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
      (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
      (ω : ∀ i, A i → ℝ) (μ : ∀ g, P g → ℝ) (qghost : H → ℝ) (ρ : ℝ)
      (Vedge Vghost : G → ℝ) (Vs : S → ℝ), (∀ s, vs ≤ Vs s) →
      (∀ k a, 0 ≤ ω k a) → (∀ k, ∑ a, ω k a ≤ 1) →
      ∀ (v vmin vmaxEdge vmaxGhost : ℝ), 0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ Vedge g) → (∀ g, Vedge g ≤ vmaxEdge) →
      (∀ g, 0 ≤ Vghost g) → (∀ g, Vghost g ≤ vmaxGhost) →
      (∀ g p, 0 < μ g p) → (∀ g, ∑ p, μ g p ≤ 2) →
      (∀ j, 0 ≤ qghost j) → (∀ j, qghost j ≤ 1) →
      (∀ j, qghost j / ρ ^ 2 + ((1 - qghost j) / ρ) / v ≤ 1) →
      (∀ j g, qghost j / ρ ^ 2 + ((1 - qghost j) * Vghost g / ρ) / v ≤ 1) →
      ∀ (T : ℕ), (∀ k g, (shared k g)ᶜ.card ≤ T) →
      ∀ (steps : List (Option (H ⊕ K)))
        (phase : ∀ s, PhysicalMixedWordPath n shared B A Δ D kbig steps s → ℂ),
      (∀ s p, ‖phase s p‖ ≤ 1) →
      ∀ (f : PhysicalSmallBigState Ps J ell
        (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ),
      (∀ s, ProductMemorySymmetric (fun x => f (s, x))) →
      physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
        (physicalMixedWordVaryingGhostAction n shared B A Δ D kbig ω μ qghost ρ
          Vedge Vghost Vs qsmall steps phase f) ≤
        (steps.map (physicalMixedWordStepEnergy Ccond ρ v vmin vmaxEdge vmaxGhost
          T (Fintype.card S) (Fintype.card G) (Fintype.card I))).prod *
        physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) f := by
  obtain ⟨Ccond, hCcond, hedge⟩ := exists_physical_mixed_word_edge_energy_bound hq0 hq1 hvs ell
  refine ⟨Ccond, hCcond, ?_⟩
  intro H K S G I _ _ dS _ dG
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro Ps _ P _ n _ J M shared B A _ Δ D kbig ω μ qghost ρ Vedge Vghost Vs hVs
    hω hωmass v vmin vmaxEdge vmaxGhost hρ0 hρ1 hv hvmin hVlo hVhi hVg0 hVghi hμ hmass
    hqg0 hqg1 hD hC T ht steps phase hphase f hf
  have hVs0 : ∀ s, 0 < Vs s := fun s => hvs.trans_le (hVs s)
  have hμ0 : ∀ g p, 0 ≤ μ g p := fun g p => (hμ g p).le
  have hVe0 : ∀ g, 0 ≤ Vedge g := fun g => (hvmin.trans_le (hVlo g)).le
  apply physical_mixed_word_varying_ghost_path_energy_of_local n shared B A Δ D kbig
    ω μ qghost ρ Vedge Vghost Vs qsmall hVs0 hμ0
    (physicalMixedWordStepEnergy Ccond ρ v vmin vmaxEdge vmaxGhost T (Fintype.card S) (Fintype.card G) (Fintype.card I))
    (physical_mixed_word_step_energy_nonneg Ccond ρ v vmin vmaxEdge vmaxGhost T
      (Fintype.card S) (Fintype.card G) (Fintype.card I) (zero_le_one.trans hCcond))
    ?_ ?_ steps phase hphase f hf
  · intro tag F hF
    cases tag with
    | none =>
      erw [physical_mixed_word_positive_permutation_eq]
      exact physical_small_big_joint_average_memory_symmetric F hF
    | some tag =>
      cases tag with
      | inl j =>
        erw [physical_mixed_word_positive_ghost_eq n shared B A Δ D kbig
          ω μ qghost ρ Vedge Vghost Vs qsmall hμ0 j (hqg0 j) F]
        exact physical_small_big_ghost_one_memory_symmetric _ _ _ _ M B F hF
      | inr k =>
        erw [physical_mixed_word_positive_edge_eq n shared B A Δ D kbig
          ω μ qghost ρ Vedge Vghost Vs qsmall hVs0 hω hμ0 hρ0.le hVe0 k F]
        intro small x g σ
        dsimp only
        apply sum_congr rfl
        intro i _
        exact physical_small_big_path_positive_edge_symmetric n shared B A (Δ k) (D k) (kbig k)
          ω μ qghost ρ Vedge Vghost Vs qsmall hVs0 hω hμ0 hρ0.le hVe0 i F hF small x g σ
  · intro tag F hF
    cases tag with
    | none =>
      erw [physical_mixed_word_positive_permutation_eq]
      simp only [physicalMixedWordStepEnergy, one_mul]
      convert physical_small_big_joint_average_energy_le Vs hVs0 μ
          (fun g => unrestrictedResidueWeight (μ g)) hμ0 (fun g z => hμ0 g z.1) F using 1 <;> rfl
    | some tag =>
      cases tag with
      | inl j =>
        erw [physical_mixed_word_positive_ghost_eq n shared B A Δ D kbig
          ω μ qghost ρ Vedge Vghost Vs qsmall hμ0 j (hqg0 j) F]
        exact physical_small_big_absolute_ghost_energy_le_uniform n Vs hVs0 μ (qghost j) ρ Vghost v vmaxGhost
          M B hμ hmass (hqg0 j) (hqg1 j) hρ0 hVg0 hVghi (zero_lt_one.trans hv) (hD j) (hC j) F hF
      | inr k =>
        exact hedge H K S G I Ps P n J M shared B A Δ D kbig ω μ qghost ρ
          Vedge Vghost Vs hVs hω hωmass v vmin vmaxEdge hρ0 hρ1 hv hvmin hVlo hVhi
          hμ0 hmass T ht k F hF
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_group_energy_polynomial {L D C P a e g : ℝ}
    (hL : 1 ≤ L) (hD : 1 ≤ D) (hP : 0 ≤ P)
    (ha : 0 ≤ a) (haD : a ≤ D) (he : 0 ≤ e) (heD : e ≤ D)
    (hg : 0 ≤ g) (hgD : g ≤ D) (s m p : ℕ)
    (hs : (s : ℝ) ≤ C*Real.log L) (hm : (m : ℝ) ≤ C*Real.log L)
    (hp : (p : ℝ) ≤ L^P) :
    g^m ≤ L^(2*P+3*C*Real.log D) ∧
      (p : ℝ)^2*(a^(2*s)*e^m) ≤ L^(2*P+3*C*Real.log D) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hCm : 0 ≤ C*Real.log L := (Nat.cast_nonneg m).trans hm
  have hthree : (m : ℝ) ≤ (3*C)*Real.log L := by nlinarith
  have htotal : ((2*s+m : ℕ) : ℝ) ≤ (3*C)*Real.log L := by
    push_cast
    nlinarith
  have hbase := constant_pow_le_rpow_of_log_bound hD hL0 (2*s+m) htotal
  have hgm := constant_pow_le_rpow_of_log_bound hD hL0 m hthree
  have hplain : L^((3*C)*Real.log D) ≤ L^(2*P+3*C*Real.log D) :=
    Real.rpow_le_rpow_of_exponent_le hL (by nlinarith)
  constructor
  · exact (pow_le_pow_left₀ hg hgD m).trans (hgm.trans hplain)
  · have hp2 : (p : ℝ)^2 ≤ L^(2*P) := by
      calc
        _ ≤ (L^P)^2 := pow_le_pow_left₀ (Nat.cast_nonneg p) hp 2
        _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; ring
    have hprod : a^(2*s)*e^m ≤ D^(2*s+m) := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ ha haD _) (pow_le_pow_left₀ he heD _)
        (pow_nonneg he _) (pow_nonneg (zero_le_one.trans hD) _)
    calc
      _ ≤ L^(2*P)*L^((3*C)*Real.log D) :=
        mul_le_mul hp2 (hprod.trans hbase) (mul_nonneg (pow_nonneg ha _) (pow_nonneg he _))
          (Real.rpow_nonneg hL0.le _)
      _ = _ := by rw [← Real.rpow_add hL0]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_initial_mass_polynomial {G : Type*} [Fintype G] {L C : ℝ}
    (hL : 0 < L) (k : ℕ) (mass : G → ℝ)
    (hmass : ∀ g, 0 ≤ mass g ∧ mass g ≤ 2)
    (hgroups : (Fintype.card G : ℝ) ≤ C*Real.log L) :
    (∏ g, mass g^k) ≤ L^((C*(k : ℝ))*Real.log 2) := by
  have hexp : ((k*Fintype.card G : ℕ) : ℝ) ≤ (C*(k : ℝ))*Real.log L := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hgroups (Nat.cast_nonneg k)]
  calc
    _ ≤ ∏ _g : G, (2 : ℝ)^k := by
      apply Finset.prod_le_prod₀
      · intro g _; exact pow_nonneg (hmass g).1 k
      · intro g _; exact pow_le_pow_left₀ (hmass g).1 (hmass g).2 k
    _ = (2 : ℝ)^(k*Fintype.card G) := by simp [← pow_mul]
    _ ≤ _ := constant_pow_le_rpow_of_log_bound (by norm_num) hL _ hexp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_moment_length_and_loss {L C : ℝ} (hL : 1 ≤ L)
    (M T : ℕ) (hM : (M : ℝ) ≤ C*Real.log L) :
    (4*(2*Nat.ceil (L^(13/25 : ℝ)))+1 : ℕ) ≤ 17*L^(13/25 : ℝ) ∧
    ((2*Nat.ceil (L^(13/25 : ℝ))*(T*M) : ℕ) : ℝ) ≤
      (4*(T : ℝ)*C)*L^(13/25 : ℝ)*Real.log L := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hP : 1 ≤ L^(13/25 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hceil : (Nat.ceil (L^(13/25 : ℝ)) : ℝ) ≤ 2*L^(13/25 : ℝ) := by
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg hL0.le (13/25 : ℝ))
    linarith
  constructor
  · push_cast
    nlinarith
  · push_cast
    have hTm := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg T)
    have hfirst := mul_le_mul_of_nonneg_right hceil
      (mul_nonneg (Nat.cast_nonneg T) (Nat.cast_nonneg M))
    have hsecond := mul_le_mul_of_nonneg_left hTm (Real.rpow_nonneg hL0.le (13/25 : ℝ))
    nlinarith
end Bounty
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_step_energy_polynomial {H K : Type}
    {L D C P A ρ v vmin vmaxEdge vmaxGhost : ℝ}
    (hL : 1 ≤ L) (hD : 1 ≤ D) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hA : 0 ≤ A) (hAD : A ≤ D)
    (hghost : physicalGhostUniformEnergyBound ρ vmaxGhost v ≤ D)
    (T s m p : ℕ) (hedge : unrestrictedEdgeEnergyBound ρ v vmin vmaxEdge T ≤ D)
    (hs : (s : ℝ) ≤ C*Real.log L) (hm : (m : ℝ) ≤ C*Real.log L)
    (hp : (p : ℝ) ≤ L^P) (tag : Option (H ⊕ K)) :
    0 ≤ physicalMixedWordStepEnergy A ρ v vmin vmaxEdge vmaxGhost T s m p tag ∧
    physicalMixedWordStepEnergy A ρ v vmin vmaxEdge vmaxGhost T s m p tag ≤
      L^(2*P+3*C*Real.log D) := by
  refine ⟨physical_mixed_word_step_energy_nonneg A ρ v vmin vmaxEdge vmaxGhost T s m p hA tag, ?_⟩
  have hcost := root_group_energy_polynomial hL hD hP hA hAD
    (unrestrictedEdgeEnergyBound_nonneg ρ v vmin vmaxEdge T) hedge
    (Real.exp_pos _).le hghost s m p hs hm hp
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  cases tag with
  | none => exact Real.one_le_rpow hL (by positivity)
  | some tag =>
    cases tag with
    | inl j => exact hcost.1
    | inr k => exact hcost.2
end Bounty
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_memory_edge_count_le_length {H K : Type*}
    (steps : List (Option (H ⊕ K))) : fullMemoryEdgeCount steps ≤ steps.length := by
  induction steps with
  | nil => simp [fullMemoryEdgeCount]
  | cons x xs ih =>
    have hx : fullMemoryEdgeIndicator x ≤ 1 := by
      cases x with
      | none => simp [fullMemoryEdgeIndicator]
      | some x => cases x <;> simp [fullMemoryEdgeIndicator]
    simpa [fullMemoryEdgeCount, List.length_cons, Nat.add_comm] using Nat.add_le_add hx ih
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_root_mixed_cap_cost_bound
    {D C P B F A ρ v vmin vmaxEdge vmaxGhost : ℝ}
    (hD : 1 ≤ D) (hC : 0 ≤ C) (hP : 0 ≤ P) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hA : 0 ≤ A) (hAD : A ≤ D)
    (hghost : physicalGhostUniformEnergyBound ρ vmaxGhost v ≤ D)
    (T k : ℕ) (hedge : unrestrictedEdgeEnergyBound ρ v vmin vmaxEdge T ≤ D) :
    ∀ᶠ L : ℝ in atTop, ∀ b s m p : ℕ, L ≤ (b : ℝ) →
      (s : ℝ) ≤ C*Real.log L → (m : ℝ) ≤ C*Real.log L → (p : ℝ) ≤ L^P →
      ∀ (H K : Type) (steps : List (Option (H ⊕ K))),
      (steps.length : ℝ) ≤ 17*L^(13/25 : ℝ) →
      ∀ phaseBound : ℝ, 0 ≤ phaseBound → phaseBound ≤ L^B →
      ∀ mass : Fin m → ℝ, (∀ g, 0 ≤ mass g ∧ mass g ≤ 2) →
      phaseBound^steps.length * ((2 : ℝ)^(b+1-fullMemoryEdgeCount steps*(T*m)))⁻¹ *
        Real.sqrt (steps.map (physicalMixedWordStepEnergy A ρ v vmin vmaxEdge vmaxGhost T s m p)).prod *
        (∏ g, mass g^k) ≤ (L^(-F))^(2*Nat.ceil (L^(13/25 : ℝ))) := by
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  have hE : 0 ≤ 2*P+3*C*Real.log D := by positivity
  have hM : 0 ≤ (C*(k : ℝ))*Real.log 2 := by positivity
  have hLoss : 0 ≤ 17*(T : ℝ)*C := by positivity
  filter_upwards [eventually_root_cap_weighted_moment_bound
    (C := 17) hLoss hB hE hM hF, eventually_ge_atTop (1 : ℝ)] with L hmain hL
  intro b s m p hb hs hm hp H K steps hlen phaseBound hphase hphasepow mass hmass
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hmasspow : (∏ g, mass g^k) ≤ L^((C*(k : ℝ))*Real.log 2) :=
    root_initial_mass_polynomial hL0 k mass hmass (by simpa using hm)
  have hmass0 : 0 ≤ ∏ g, mass g^k := Finset.prod_nonneg fun g _ => pow_nonneg (hmass g).1 k
  have hcount : (fullMemoryEdgeCount steps : ℝ) ≤ 17*L^(13/25 : ℝ) :=
    (Nat.cast_le.mpr (full_memory_edge_count_le_length steps)).trans hlen
  have hloss : ((fullMemoryEdgeCount steps*(T*m) : ℕ) : ℝ) ≤
      (17*(T : ℝ)*C)*L^(13/25 : ℝ)*Real.log L := by
    push_cast
    have hTm := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg T)
    have hfirst := mul_le_mul_of_nonneg_right hcount
      (mul_nonneg (Nat.cast_nonneg T) (Nat.cast_nonneg m))
    have hsecond := mul_le_mul_of_nonneg_left hTm
      (show 0 ≤ 17*L^(13/25 : ℝ) by positivity)
    nlinarith
  exact hmain b (fullMemoryEdgeCount steps*(T*m)) hb hloss _ steps _ hlen
    (fun x _ => physical_mixed_word_step_energy_polynomial hL hD hC hP hA hAD
      hghost T s m p hedge hs hm hp x) phaseBound (∏ g, mass g^k) hphase hphasepow hmass0 hmasspow
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalGroupResidueVectorEquiv
    {G : Type*} [Fintype G] (P : G → Finset ℕ) (groups : Finset G) :
    PhysicalGroupResidues P groups ≃ PhysicalResidues (fun g : ↥groups => P g.val) where
  toFun := physicalGroupResidueVector
  invFun r a := r ((physicalPrimeGroupEquiv P groups).symm a)
  left_inv r := by funext a; rfl
  right_inv r := by funext a; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_residue_vector_sum
    {G : Type*} [Fintype G] (P : G → Finset ℕ) (groups : Finset G)
    [Fintype (PhysicalGroupResidues P groups)]
    [Fintype (PhysicalResidues (fun g : ↥groups => P g.val))]
    (F : PhysicalResidues (fun g : ↥groups => P g.val) → ℂ) :
    (∑ r : PhysicalGroupResidues P groups, F (physicalGroupResidueVector r)) = ∑ r, F r :=
  (physicalGroupResidueVectorEquiv P groups).sum_comp F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_residue_factor_eq
    {G : Type*} [Fintype G] (P : G → Finset ℕ) (groups : Finset G) :
    (∏ a : ↥(physicalPrimeGroups P groups), 1 / (a.val.2.val : ℝ)) =
      ∏ p : PhysicalPrime (fun g : ↥groups => P g.val), 1 / (p.2.val : ℝ) :=
  ((physicalPrimeGroupEquiv P groups).prod_comp (fun a => 1 / (a.val.2.val : ℝ))).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_residue_weighted_sum
    {G : Type*} [Fintype G] (P : G → Finset ℕ) (groups : Finset G)
    [Fintype (PhysicalGroupResidues P groups)]
    [Fintype (PhysicalResidues (fun g : ↥groups => P g.val))]
    (F : PhysicalResidues (fun g : ↥groups => P g.val) → ℂ) :
    (∑ r : PhysicalGroupResidues P groups,
      ((∏ a : ↥(physicalPrimeGroups P groups), 1 / (a.val.2.val : ℝ) : ℝ) : ℂ) *
        F (physicalGroupResidueVector r)) =
    ∑ r : PhysicalResidues (fun g : ↥groups => P g.val),
      ((∏ p : PhysicalPrime (fun g : ↥groups => P g.val), 1 / (p.2.val : ℝ) : ℝ) : ℂ) * F r := by
  rw [physical_group_residue_factor_eq, ← mul_sum, physical_group_residue_vector_sum, mul_sum]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mixed_initial_vacuum_pairing_le
    {T G : Type*} [Fintype T] [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {Z : G → Type*} [∀ g, Fintype (Z g)] {J ell B : ℕ}
    (C : G → Finset (Fin J)) (ω : T → ℝ)
    (hω : ∀ t, 0 ≤ ω t) (hωsum : ∑ t, ω t ≤ 1)
    (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ)
    (hμ : ∀ g p, 0 ≤ μ g p) (hν : ∀ g z, 0 ≤ ν g z)
    (empty : ∀ g, BoundedOrderedTuple (Z g) B) (hempty : ∀ g, (empty g).1.val = 0)
    (boundary : T → ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B → ℂ)
    (hb : ∀ t x, ‖boundary t x‖ ≤ 1)
    (F : T × ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B → ℂ) :
    ‖∑ t, (ω t : ℂ) * ∑ L : PhysicalMarkLists P J ell,
      ((∏ g, ∏ i : PhysicalSlots J ell, μ g (L g i) : ℝ) : ℂ) *
        (boundary t (physicalFullMemoryState C L empty) * F (t, physicalFullMemoryState C L empty))‖ ≤
      Real.sqrt (∏ g, (∑ p, μ g p) ^ (J + ell)) *
        cleanActiveNorm (fun s => ω s.1 * productMemoryWeight μ ν s.2) F := by
  let mass := ∏ g, (∑ p, μ g p) ^ (J + ell)
  have hm : 0 ≤ mass := prod_nonneg fun g _ => pow_nonneg (sum_nonneg fun p _ => hμ g p) _
  let value := fun t => ∑ L : PhysicalMarkLists P J ell,
    ((∏ g, ∏ i : PhysicalSlots J ell, μ g (L g i) : ℝ) : ℂ) *
      (boundary t (physicalFullMemoryState C L empty) * F (t, physicalFullMemoryState C L empty))
  have he (t : T) : 0 ≤ finiteWeightedEnergy (productMemoryWeight μ ν) (fun x => F (t, x)) :=
    sum_nonneg fun x _ => mul_nonneg (productMemoryWeight_nonneg μ ν hμ hν x) (sq_nonneg _)
  have hlocal (t : T) : ‖value t‖ ^ 2 ≤
      mass * finiteWeightedEnergy (productMemoryWeight μ ν) (fun x => F (t, x)) := by
    have henergy := (physical_full_state_energy_le C μ ν hμ hν
      (fun x => boundary t x * F (t, x))).trans
      (finiteWeightedEnergy_le_of_norm_le (productMemoryWeight μ ν)
        (productMemoryWeight_nonneg μ ν hμ hν)
        (fun x => boundary t x * F (t, x)) (fun x => F (t, x))
        (fun x => by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (hb t x) (norm_nonneg _)).trans_eq (one_mul _)))
    exact (physical_mark_vacuum_pairing_energy_le μ ν hμ hν empty hempty
      (fun L q => boundary t (physicalFullMemoryState C L q) * F (t, physicalFullMemoryState C L q))).trans
      ((mul_le_mul_of_nonneg_left henergy (physical_mark_mass_nonneg μ hμ)).trans
        (mul_le_mul_of_nonneg_right (physical_mark_mass_le μ hμ) (he t)))
  have henergy : finiteWeightedEnergy (fun s => ω s.1 * productMemoryWeight μ ν s.2) F =
      ∑ t, ω t * finiteWeightedEnergy (productMemoryWeight μ ν) (fun x => F (t, x)) := by
    unfold finiteWeightedEnergy
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, mul_sum]
  have hsq : ‖∑ t, (ω t : ℂ) * value t‖ ^ 2 ≤
      mass * finiteWeightedEnergy (fun s => ω s.1 * productMemoryWeight μ ν s.2) F := by
    refine (finite_weighted_sum_cauchy univ ω (fun t _ => hω t) value).trans ?_
    calc
      (∑ t, ω t) * ∑ t, ω t * ‖value t‖ ^ 2 ≤ ∑ t, ω t * ‖value t‖ ^ 2 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hωsum
          (sum_nonneg fun t _ => mul_nonneg (hω t) (sq_nonneg _))
      _ ≤ ∑ t, ω t * (mass * finiteWeightedEnergy (productMemoryWeight μ ν) (fun x => F (t, x))) :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hlocal t) (hω t)
      _ = _ := by rw [henergy, mul_sum]; apply sum_congr rfl; intro t _; ring
  have hs := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hm] at hs
  exact hs
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_vacuum_norm
    {T G : Type*} [Fintype T] [Fintype G] [DecidableEq G]
    {P Z : G → Type*} [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)]
    (ω : T → ℝ) (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ) (M : G → ℕ) (B : ℕ) :
    cleanActiveNorm (fun s : T × ProductBoundedOrderedState P Z M B =>
      ω s.1 * productMemoryWeight μ ν s.2) (fun s => fullMemoryVacuum s.2) =
      Real.sqrt ((∑ t, ω t) * ∏ g, (∑ p, μ g p) ^ M g) := by
  unfold cleanActiveNorm
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc, ← mul_sum]
  change (∑ t, ω t * finiteWeightedEnergy (productMemoryWeight μ ν)
    (fullMemoryVacuum (M := M) (B := B))) = _
  rw [fullMemoryVacuum_energy, sum_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_normalized_vacuum_norm_le
    {S G : Type*} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} [∀ p : PhysicalPrime Ps, NeZero p.2.val]
    {P Z : G → Type*} [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)]
    {J ell : ℕ} (Vs : S → ℝ) (hVs : ∀ s, 0 < Vs s)
    (hMass : ∀ s, ∑ p ∈ Ps s, 1 / (p : ℝ) = Vs s)
    (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ) (hμ : ∀ g p, 0 ≤ μ g p)
    (M : G → ℕ) (B : ℕ) :
    cleanActiveNorm (physicalSmallBigNormalizedMeasure (P := Ps) (J := J) (ell := ell) Vs
      (productMemoryWeight μ ν)) (fun s => fullMemoryVacuum (M := M) (B := B) s.2) ≤
      Real.sqrt (∏ g, (∑ p, μ g p) ^ M g) := by
  change cleanActiveNorm (fun s : PhysicalBareResidueState Ps J ell ×
    ProductBoundedOrderedState P Z M B => physicalResidueInitialMass Vs s.1 *
      productMemoryWeight μ ν s.2) (fun s => fullMemoryVacuum s.2) ≤ _
  rw [finite_product_vacuum_norm (fun s : PhysicalBareResidueState Ps J ell =>
    physicalResidueInitialMass Vs s) μ ν M B]
  apply Real.sqrt_le_sqrt
  exact (mul_le_mul_of_nonneg_right (physical_residue_initial_mass_total Vs hVs hMass)
    (prod_nonneg fun g _ => pow_nonneg (sum_nonneg fun p _ => hμ g p) _)).trans_eq (one_mul _)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Readout
variable {S G : Type*} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} [∀ p : PhysicalPrime Ps, NeZero p.2.val]
  {P : G → Finset ℕ} {Z : G → Type*} [∀ g, Fintype (Z g)] {J ell B : ℕ}
  (Vs : S → ℝ) (C : G → Finset (Fin J))
  (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ)
  (empty : ∀ g, BoundedOrderedTuple (Z g) B)
  (boundary : PhysicalBareResidueState Ps J ell →
    ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B → ℂ)
  (F : PhysicalSmallBigState Ps J ell
    (ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigInitialReadout : ℂ :=
  ∑ s : PhysicalBareResidueState Ps J ell, (physicalResidueInitialMass Vs s : ℂ) *
    ∑ L : PhysicalMarkLists P J ell,
      ((∏ g, ∏ i : PhysicalSlots J ell, μ g (L g i) : ℝ) : ℂ) *
        (boundary s (physicalFullMemoryState C L empty) * F (s, physicalFullMemoryState C L empty))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_initial_readout_norm_le
    (hVs : ∀ s, 0 < Vs s) (hMass : ∀ s, ∑ p ∈ Ps s, 1 / (p : ℝ) = Vs s)
    (hμ : ∀ g p, 0 ≤ μ g p) (hν : ∀ g z, 0 ≤ ν g z)
    (hempty : ∀ g, (empty g).1.val = 0) (hb : ∀ s x, ‖boundary s x‖ ≤ 1) :
    ‖physicalSmallBigInitialReadout Vs C μ empty boundary F‖ ≤
      Real.sqrt (∏ g, (∑ p, μ g p) ^ (J + ell)) *
        cleanActiveNorm (physicalSmallBigNormalizedMeasure Vs (productMemoryWeight μ ν)) F :=
  mixed_initial_vacuum_pairing_le C (fun s : PhysicalBareResidueState Ps J ell => physicalResidueInitialMass Vs s)
    (physical_residue_initial_mass_nonneg Vs hVs) (physical_residue_initial_mass_total Vs hVs hMass)
    μ ν hμ hν empty hempty boundary hb F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_initial_readout_operator_bound
    (hVs : ∀ s, 0 < Vs s) (hMass : ∀ s, ∑ p ∈ Ps s, 1 / (p : ℝ) = Vs s)
    (hμ : ∀ g p, 0 ≤ μ g p) (hν : ∀ g z, 0 ≤ ν g z)
    (hempty : ∀ g, (empty g).1.val = 0) (hb : ∀ s x, ‖boundary s x‖ ≤ 1)
    {K : ℝ} (hK : 0 ≤ K)
    (hF : cleanActiveNorm (physicalSmallBigNormalizedMeasure Vs (productMemoryWeight μ ν)) F ≤
      K * cleanActiveNorm (physicalSmallBigNormalizedMeasure (P := Ps) (J := J) (ell := ell)
        Vs (productMemoryWeight μ ν)) (fun s => fullMemoryVacuum (M := fun _ => J + ell) (B := B) s.2)) :
    ‖physicalSmallBigInitialReadout Vs C μ empty boundary F‖ ≤
      K * ∏ g, (∑ p, μ g p) ^ (J + ell) := by
  let mass := ∏ g, (∑ p, μ g p) ^ (J + ell)
  have hm : 0 ≤ mass := prod_nonneg fun g _ => pow_nonneg (sum_nonneg fun p _ => hμ g p) _
  have hv := physical_small_big_normalized_vacuum_norm_le (J := J) (ell := ell) Vs hVs hMass μ ν hμ (fun _ => J + ell) B
  have h := physical_small_big_initial_readout_norm_le Vs C μ ν empty boundary F hVs hMass hμ hν hempty hb
  refine h.trans ((mul_le_mul_of_nonneg_left hF (Real.sqrt_nonneg _)).trans ?_)
  calc
    _ ≤ Real.sqrt mass * (K * Real.sqrt mass) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hK) (Real.sqrt_nonneg _)
    _ = K * mass := by nlinarith [Real.sq_sqrt hm]
end Readout
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_complex_sum_of_supported
    {S : Type*} [Fintype S] [DecidableEq S]
    {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : S → ℝ) (F : PhysicalResidues P → PhysicalMarkLists P J ell → ℂ)
    (hF : ∀ r L, ¬ physicalResidueMarksValid r L → F r L = 0) :
    (∑ s : PhysicalBareResidueState P J ell, (physicalResidueInitialMass V s : ℂ) * F s.1 s.2) =
      (physicalStateMass V J ell : ℂ) * ∑ r : PhysicalResidues P,
        ((∏ p : PhysicalPrime P, 1 / (p.2.val : ℝ) : ℝ) : ℂ) * ∑ L : PhysicalMarkLists P J ell, F r L := by
  have hpoint (r : PhysicalResidues P) (L : PhysicalMarkLists P J ell) :
      (physicalResidueInitialMass V (r, L) : ℂ) * F r L =
        (physicalStateMass V J ell : ℂ) *
          (((∏ p : PhysicalPrime P, 1 / (p.2.val : ℝ) : ℝ) : ℂ) * F r L) := by
    by_cases h : physicalResidueMarksValid r L
    · rw [physical_residue_initial_mass_of_valid V r L h, Complex.ofReal_mul, mul_assoc]
    · rw [hF r L h, mul_zero, mul_zero, mul_zero]
  rw [Fintype.sum_prod_type]
  simp only [hpoint, mul_sum]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Readout
variable {S G : Type*} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} [∀ p : PhysicalPrime Ps, NeZero p.2.val]
  {P : G → Finset ℕ} {Z : G → Type*} [∀ g, Fintype (Z g)] {J ell B : ℕ}
  (Vs : S → ℝ) (C : G → Finset (Fin J))
  (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ)
  (empty : ∀ g, BoundedOrderedTuple (Z g) B)
  (boundary : PhysicalBareResidueState Ps J ell →
    ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B → ℂ)
  (F : PhysicalSmallBigState Ps J ell
    (ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, Fintype (Z g)] in
theorem physical_small_big_initial_readout_eq_raw
    (hF : ∀ r L x, ¬ physicalResidueMarksValid r L → F ((r, L), x) = 0) :
    physicalSmallBigInitialReadout Vs C μ empty boundary F =
      (physicalStateMass Vs J ell : ℂ) * ∑ r : PhysicalResidues Ps,
        ((∏ p : PhysicalPrime Ps, 1 / (p.2.val : ℝ) : ℝ) : ℂ) *
        ∑ Ls : PhysicalMarkLists Ps J ell, ∑ Lb : PhysicalMarkLists P J ell,
          ((∏ g, ∏ i : PhysicalSlots J ell, μ g (Lb g i) : ℝ) : ℂ) *
            (boundary (r, Ls) (physicalFullMemoryState C Lb empty) *
              F ((r, Ls), physicalFullMemoryState C Lb empty)) := by
  unfold physicalSmallBigInitialReadout
  refine physical_residue_complex_sum_of_supported Vs
    (fun r Ls => ∑ Lb : PhysicalMarkLists P J ell,
      ((∏ g, ∏ i : PhysicalSlots J ell, μ g (Lb g i) : ℝ) : ℂ) *
        (boundary (r, Ls) (physicalFullMemoryState C Lb empty) *
          F ((r, Ls), physicalFullMemoryState C Lb empty))) ?_
  intro r L h
  apply sum_eq_zero
  intro Lb _
  rw [hF r L _ h, mul_zero, mul_zero]
end Readout
end Bounty
end
section
open Finset Classical
namespace Bounty
section Scalar
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ)
  (β : PhysicalPrime P → ℝ) (ρ : ℝ)
  (hP : ∀ g a, a ∈ P g → Nat.Prime a)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootScalarVectorAction
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e) : ℂ :=
  physicalRootMixedAction (n := n) groups e patterns C hC k V q ζ K
    ((physicalGroupResidueVectorEquiv P groupsᶜ).symm s.1.1) θ
    (fun (g : Fin M) (z : P (e.symm g).val) => β ⟨(e.symm g).val, z⟩)
    (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ
    (fun (s : ↥groupsᶜ) => hP s.val) (fun (g : Fin M) => hP (e.symm g).val)
    (physical_root_group_pools_disjoint groups e hdis)
    fullMemoryVacuum s.1.2 s.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_scalar_average_eq_readout
    (hF : ∀ r L x, ¬ physicalResidueMarksValid r L →
      physicalRootScalarVectorAction (n := n) (B := B)
        groups e patterns C hC V q ζ k K θ β ρ hP hdis ((r, L), x) = 0) :
    letI : ∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val :=
      fun z => inferInstanceAs (NeZero (⟨z.1.val, z.2⟩ : PhysicalPrime P).2.val)
    (∑ r : PhysicalGroupResidues P groupsᶜ,
      ((∏ a : ↥(physicalPrimeGroups P groupsᶜ), 1 / (a.val.2.val : ℝ) : ℝ) : ℂ) *
        physicalRootMixedScalar (n := n) (B := B)
          groups e patterns C hC V q ζ k K r θ β ρ hP hdis) =
      physicalSmallBigInitialReadout
        (fun s : ↥groupsᶜ => V s.val) (fun _ : Fin M => ∅)
        (fun (g : Fin M) (z : P (e.symm g).val) => β ⟨(e.symm g).val, z⟩ / V (e.symm g).val)
        (fun g => fullEmptyBoundedMemory
          (UnrestrictedResidueParticle (fun z : P (e.symm g).val => z.val)) B)
        (fun _ _ => 1)
        (physicalRootScalarVectorAction (n := n) (B := B)
          groups e patterns C hC V q ζ k K θ β ρ hP hdis) := by
  let : ∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val :=
    fun z => inferInstanceAs (NeZero (⟨z.1.val, z.2⟩ : PhysicalPrime P).2.val)
  let ψ : PhysicalResidues (fun s : ↥groupsᶜ => P s.val) → ℂ := fun r =>
    (physicalStateMass (fun s : ↥groupsᶜ => V s.val) J ell : ℂ) *
      ∑ Ls : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell,
        ∑ Lb : PhysicalMarkLists (fun g : Fin M => P (e.symm g).val) J ell,
          ((∏ g, ∏ i : PhysicalSlots J ell,
            β ⟨(e.symm g).val, Lb g i⟩ / V (e.symm g).val : ℝ) : ℂ) *
            physicalRootScalarVectorAction (n := n) (B := B)
              groups e patterns C hC V q ζ k K θ β ρ hP hdis
              ((r, Ls), physicalFullMemoryState (fun _ : Fin M => ∅) Lb
                (fun g => fullEmptyBoundedMemory
                  (UnrestrictedResidueParticle (fun z : P (e.symm g).val => z.val)) B))
  calc
    _ = ∑ r : PhysicalResidues (fun s : ↥groupsᶜ => P s.val),
        ((∏ p : PhysicalPrime (fun s : ↥groupsᶜ => P s.val),
          1 / (p.2.val : ℝ) : ℝ) : ℂ) * ψ r :=
      physical_group_residue_weighted_sum P groupsᶜ ψ
    _ = _ := by
      rw [physical_small_big_initial_readout_eq_raw _ _ _ _ _ _ hF]
      dsimp only [ψ]
      simp only [one_mul]
      conv_rhs => rw [mul_sum]
      apply sum_congr rfl
      intro r _
      exact mul_left_comm _ _ _
end Scalar
end Bounty
end
section
open Finset Classical
namespace Bounty
section Scalar
variable {I : Type} {N M J ell n b B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ)
  (β : PhysicalPrime P → ℝ) (ρ : ℝ)
  (hP : ∀ g a, a ∈ P g → Nat.Prime a)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_scalar_vector_action_unfold
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e) :
    letI : ∀ g (z : P (e.symm g).val), NeZero z.val :=
      fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
    physicalRootScalarVectorAction (n := n) (B := B)
      groups e patterns C hC V q ζ k K θ β ρ hP hdis s =
    physicalMixedWordPathAction (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (i : patterns) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) aux)
    (fun g p => β ⟨(e.symm g).val, p⟩ / V (e.symm g).val)
    (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ (fun g => V (e.symm g).val)
    (fun s : ↥groupsᶜ => V s.val) (fun _ => q) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
    (physicalRootMixedPhase groups e patterns C hC k V ζ K θ
      (fun g p => β ⟨(e.symm g).val, p⟩) ρ
      (fun s => hP s.val) (fun g => hP (e.symm g).val)
      (physical_root_group_pools_disjoint groups e hdis))
    (fun s => fullMemoryVacuum s.2) s := by
  let : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  unfold physicalRootScalarVectorAction physicalRootMixedAction
  dsimp only
  have hr : physicalGroupResidueVector ((physicalGroupResidueVectorEquiv P groupsᶜ).symm s.1.1) = s.1.1 :=
    (physicalGroupResidueVectorEquiv P groupsᶜ).apply_symm_apply s.1.1
  rw [hr]
end Scalar
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Edge
variable {N J ell b B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin N → Finset (Fin J)) (k : ℤ) (h : b ≤ B)
  (L R : PhysicalMarkLists P J ell) (H : (g : Fin N) → Finset (P g))
  (q : (g : Fin N) → BoundedOrderedTuple (UnrestrictedResidueParticle (fun p : P g => p.val)) b)
variable (ω : ∀ _c : SharedActiveLabels (fun g => P g)
    (fun g => physicalFullSharedIndices (ell := ell) (C g)), PhysicalAuxLabels P C → ℝ)
  (μ : (g : Fin N) → P g → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_endpoint_phase_cap
    (a : PhysicalFullEdgeEvent C k (physicalFullMemoryState C L q))
    (hw : fullActiveEdgeEventWeight (fun g (p : P g) => p.val)
      (fun g => physicalFullSharedIndices (ell := ell) (C g)) b (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C) ω μ ρ V
      (physicalFullMemoryState C L q) a ≠ 0) :
    physicalFullEndpointPhase C k L H (fun g => boundedMemoryCapEmbed h (q g)) ω μ ρ V a =
      physicalFullEndpointPhase C k L H q ω μ ρ V a := by
  have hb := fullActiveEdgeEventWeight_cap_of_ne_zero (fun g (p : P g) => p.val)
    (fun g => physicalFullSharedIndices (ell := ell) (C g)) (fun _ => PhysicalAuxLabels P C)
    (physicalFullEdgeDelta C k) (physicalFullEdgeD C) h
    (physicalFullMemoryState C L q) ω μ ρ V a hw
  have hwB := ne_of_eq_of_ne hb.symm hw
  unfold physicalFullEndpointPhase
  erw [if_neg hwB, if_neg hw]
  rfl
end Edge
section Global
variable {N J ell b B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin N → Finset (Fin J)) (k : ℤ) (h : b ≤ B)
  (H : (g : Fin N) → Finset (P g))
  (ω : ∀ _c : SharedActiveLabels (fun g => P g)
    (fun g => physicalFullSharedIndices (ell := ell) (C g)), PhysicalAuxLabels P C → ℝ)
  (μ : (g : Fin N) → P g → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_global_edge_phase_cap
    (x : PhysicalFullBoundedState P J ell b) (a : PhysicalFullEdgeEvent C k x)
    (hw : fullActiveEdgeEventWeight (fun g (p : P g) => p.val)
      (fun g => physicalFullSharedIndices (ell := ell) (C g)) b (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C) ω μ ρ V x a ≠ 0) :
    physicalFullGlobalEdgePhase C k H ω μ ρ V (productStateCapEmbed h x) a =
      physicalFullGlobalEdgePhase C k H ω μ ρ V x a := by
  by_cases hx : FullActiveInjective x
  · obtain ⟨⟨L, q⟩, hL⟩ := (physicalFullStateEquiv C).surjective ⟨x, hx⟩
    have he : physicalFullMemoryState C L q = x := congrArg Subtype.val hL
    subst x
    change physicalFullGlobalEdgePhase C k H ω μ ρ V
      (physicalFullMemoryState C L (fun g => boundedMemoryCapEmbed h (q g))) a = _
    exact (physical_full_global_edge_phase_encode (B := B) C k H ω μ ρ V L
      (fun g => boundedMemoryCapEmbed h (q g)) a).trans
      ((physical_full_endpoint_phase_cap C k h L H q ω μ ρ V a hw).trans
        (physical_full_global_edge_phase_encode (B := b) C k H ω μ ρ V L q a).symm)
  · have hxB : ¬ FullActiveInjective (productStateCapEmbed h x) := hx
    unfold physicalFullGlobalEdgePhase
    erw [dif_neg hxB, dif_neg hx]
end Global
section Combined
variable {I K : Type} {N J ell b B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ) (h : b ≤ B)
  (ω : ∀ j, SharedActiveLabels (fun g => P g)
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → P g → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (ζ : K → ℝ)
  (coeff : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
  (retention : I → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_key_coefficient_phase_cap
    (tag : Option (I ⊕ K)) (x : PhysicalFullBoundedState P J ell b)
    (a : PhysicalFullLedgerEvent C k tag ((fun _ => ∅), x))
    (hw : fullPermutationMixedEventWeight (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) b
      (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
      ω (fun g p => β g p / V g) retention ρ V tag x a ≠ 0) :
    physicalFullKeyCoefficientPhase C k ζ coeff tag (productStateCapEmbed h x)
      (fullPermutationMixedEventCapEmbed (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C j g))
        (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) h tag x a) =
      physicalFullKeyCoefficientPhase C k ζ coeff tag x a := by
  cases tag with
  | none => rfl
  | some tag =>
    cases tag with
    | inl j => rfl
    | inr j =>
      dsimp only [physicalFullKeyCoefficientPhase, fullPermutationMixedEventCapEmbed]
      have ht := fullActiveEdgeEventTarget_cap_of_weight_ne_zero (fun g (p : P g) => p.val)
        (fun g => physicalFullSharedIndices (ell := ell) (C j g))
        (fun _ => PhysicalAuxLabels P (C j)) (physicalFullEdgeDelta (C j) (k j))
        (physicalFullEdgeD (C j)) h x (ω j) (fun g p => β g p / V g) ρ V a hw
      exact congrArg (fun y : PhysicalFullBoundedState P J ell B =>
        physicalActiveCoefficient (C j) (C j) (C j) (ζ j) (coeff j)
          (fun g => (x g).1) (fun g => (y g).1) a.1) ht.symm
end Combined
end Bounty
end
section
open scoped Classical
namespace Bounty
section Ledger
variable {I K : Type} {N J ell b B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ) (h : b ≤ B)
  (ω : ∀ j, SharedActiveLabels (fun g => P g)
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → P g → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (retention : I → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_ledger_event_phase_cap
    (tag : Option (I ⊕ K)) (H : (g : Fin N) → Finset (P g))
    (x : PhysicalFullBoundedState P J ell b)
    (a : PhysicalFullLedgerEvent C k tag (H, x))
    (hw : fullPermutationMixedEventWeight (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) b
      (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
      ω (fun g p => β g p / V g) retention ρ V tag x a ≠ 0) :
    physicalFullLedgerEventPhase C k ω β ρ V tag (H, productStateCapEmbed h x)
      (fullPermutationMixedEventCapEmbed (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C j g))
        (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) h tag x a) =
      physicalFullLedgerEventPhase C k ω β ρ V tag (H, x) a := by
  cases tag with
  | none => rfl
  | some tag =>
    cases tag with
    | inl j => rfl
    | inr j =>
      exact physical_full_global_edge_phase_cap (C j) (k j) h H (ω j)
        (fun g p => β g p / V g) ρ V x a hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_combined_phase_cap
    (ζ : K → ℝ)
    (coeff : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
    (tag : Option (I ⊕ K)) (H : (g : Fin N) → Finset (P g))
    (x : PhysicalFullBoundedState P J ell b)
    (a : PhysicalFullLedgerEvent C k tag (H, x))
    (hw : fullPermutationMixedEventWeight (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) b
      (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
      ω (fun g p => β g p / V g) retention ρ V tag x a ≠ 0) :
    physicalFullCombinedPhase C k ω β ρ V ζ coeff tag H (productStateCapEmbed h x)
      (fullPermutationMixedEventCapEmbed (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C j g))
        (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) h tag x a) =
      physicalFullCombinedPhase C k ω β ρ V ζ coeff tag H x a := by
  unfold physicalFullCombinedPhase
  rw [physical_full_ledger_event_phase_cap C k h ω β ρ V retention tag H x a hw,
    physical_full_key_coefficient_phase_cap C k h ω β ρ V ζ coeff retention tag x a hw]
end Ledger
section Update
variable {I K : Type} {N b B : ℕ} {P : Fin N → Type}
  [∀ g, DecidableEq (P g)]
  (n : ∀ g, P g → ℕ) {M : Fin N → ℕ}
  (S : K → ∀ g, Finset (Fin (M g)))
  (A : ∀ k, SharedActiveLabels P (S k) → Type)
  (Δ D : ∀ k c, A k c → Fin N → ℤ) (h : b ≤ B)
  (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ)
  (q : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ledger_update_cap
    (tag : Option (I ⊕ K)) (H : (g : Fin N) → Finset (P g))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b)
    (a : FullPermutationMixedEvent n S b A Δ D tag x)
    (hw : fullPermutationMixedEventWeight n S b A Δ D ω μ q ρ V tag x a ≠ 0) :
    fullMixedLedgerUpdate n S B A Δ D tag H (productStateCapEmbed h x)
      (fullPermutationMixedEventCapEmbed n S A Δ D h tag x a) =
      fullMixedLedgerUpdate n S b A Δ D tag H x a := by
  cases tag with
  | none => rfl
  | some tag =>
    cases tag with
    | inl j => rfl
    | inr j =>
      dsimp only [fullMixedLedgerUpdate, fullPermutationMixedEventCapEmbed]
      unfold fullEdgeLedgerUpdate
      rw [← fullActiveEdgeEventTarget_cap_of_weight_ne_zero n (S j) (A j) (Δ j) (D j)
        h x (ω j) μ ρ V a hw]
      rfl
end Update
end Bounty
end
section
open scoped Classical
namespace Bounty
section Parameter
variable {I K G : Type*} {P : G → Type*}
  (n : ∀ g, P g → ℕ) {M : G → ℕ}
  (S : K → ∀ g, Finset (Fin (M g)))
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ Δ' D D' : ∀ k c, A k c → G → ℤ)
  (hΔ : ∀ k, Δ k = Δ' k)
  (hD : ∀ k c a g p, ((n g p : ℤ) ∣ D k c a g ↔ (n g p : ℤ) ∣ D' k c a g))
  {b B : ℕ} (h : b ≤ B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_parameter_event_cap
    (tag : Option (I ⊕ K))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b)
    (a : FullPermutationMixedEvent n S b A Δ D tag x) :
    fullPermutationParameterEventEquiv n S B A Δ Δ' D D' hΔ hD tag (productStateCapEmbed h x)
      (fullPermutationMixedEventCapEmbed n S A Δ D h tag x a) =
    fullPermutationMixedEventCapEmbed n S A Δ' D' h tag x
      (fullPermutationParameterEventEquiv n S b A Δ Δ' D D' hΔ hD tag x a) := by
  have he : Δ = Δ' := funext hΔ
  subst Δ'
  cases tag with
  | none => rfl
  | some tag =>
    cases tag with
    | inl j => rfl
    | inr j =>
      rfl
end Parameter
end Bounty
end
section
open scoped Classical
namespace Bounty
section Effective
variable {S K I : Type} [Fintype S] {N J ell b B : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Finset ℕ}
  (hPs : ∀ s p, p ∈ Ps s → Nat.Prime p)
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : ∀ s g, Disjoint (Ps s) (P g))
  (C : K → Fin N → Finset (Fin J)) (d : K → PhysicalSharedLists Ps J)
  (k : K → ℤ) (h : b ≤ B)
  (ω : ∀ j, SharedActiveLabels (fun g => P g)
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → P g → ℝ) (ρ : ℝ) (V : Fin N → ℝ) (retention : I → ℝ)
  (ζ : K → ℝ)
  (coeff : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_effective_combined_phase_cap
    (tag : Option (I ⊕ K)) (H : (g : Fin N) → Finset (P g))
    (x : PhysicalFullBoundedState P J ell b)
    (a : FullPermutationMixedEvent (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) b
      (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalMixedEdgeDelta (C j) (k j) (d j))
      (fun j => physicalMixedEdgeD (C j) (d j)) tag x)
    (hw : fullPermutationMixedEventWeight (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) b
      (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalMixedEdgeDelta (C j) (k j) (d j))
      (fun j => physicalMixedEdgeD (C j) (d j))
      ω (fun g p => β g p / V g) retention ρ V tag x a ≠ 0) :
    physicalFullCombinedPhase C (fun j => k j * (physicalSharedProduct (d j) : ℕ))
      ω β ρ V ζ coeff tag H (productStateCapEmbed h x)
      (physicalMixedEffectiveBigEventEquiv hPs hP hdis C d k B tag (productStateCapEmbed h x)
        (fullPermutationMixedEventCapEmbed (fun g (p : P g) => p.val)
          (fun j g => physicalFullSharedIndices (ell := ell) (C j g))
          (fun j _ => PhysicalAuxLabels P (C j))
          (fun j => physicalMixedEdgeDelta (C j) (k j) (d j))
          (fun j => physicalMixedEdgeD (C j) (d j)) h tag x a)) =
    physicalFullCombinedPhase C (fun j => k j * (physicalSharedProduct (d j) : ℕ))
      ω β ρ V ζ coeff tag H x
      (physicalMixedEffectiveBigEventEquiv hPs hP hdis C d k b tag x a) := by
  unfold physicalMixedEffectiveBigEventEquiv
  rw [full_permutation_parameter_event_cap]
  apply physical_full_combined_phase_cap C (fun j => k j * (physicalSharedProduct (d j) : ℕ))
    h ω β ρ V retention ζ coeff tag H x
  rw [full_permutation_parameter_weight]
  exact hw
end Effective
end Bounty
end
section
open scoped Classical
namespace Bounty
section Projection
variable {S G I V K : Type} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ)
  (μ : ∀ g, P g → ℝ) (qghost : V → ℝ) (ρ : ℝ) (Vb : G → ℝ)
  (Vs : S → ℝ) (qedge : K → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_big_projection_weight_ne_zero
    (tag : Option (V ⊕ K))
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
    (a : PhysicalMixedWordEvent n shared B A Δ D tag s)
    (hw : physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge tag s a ≠ 0) :
    fullPermutationMixedEventWeight n
      (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => shared key.2.1) B
      (fun key _ => A key.2.1)
      (fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
      (fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
      (fun key => ω key.2.1) μ qghost ρ Vb
      (physicalMixedBigEventTag n shared B A Δ D tag s a) s.2
      (physicalMixedBigEventProjection n shared B A Δ D tag s a) ≠ 0 := by
  cases tag with
  | none => exact (mul_ne_zero_iff.mp hw).2
  | some tag =>
    cases tag with
    | inl j => exact hw
    | inr k =>
      erw [physical_mixed_word_edge_weight_factor] at hw
      exact (mul_ne_zero_iff.mp hw).2
end Projection
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {H K S G I : Type} [Fintype S] [Fintype G] [DecidableEq G] {Ps : S → Finset ℕ} {P : G → Type} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  {b B : ℕ} (h : b ≤ B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalMixedWordCapEmbed (tag : Option (H ⊕ K))
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b)) :
    PhysicalMixedWordEvent n shared b A Δ D tag s →
      PhysicalMixedWordEvent n shared B A Δ D tag (physicalSmallBigCapEmbed h s) :=
  match tag with
  | none => id
  | some (.inl _) => coupledGhostEventCapEmbed h s.2
  | some (.inr k) => fun e => ⟨e.1, e.2.1, (e.2.2.1,
      fullActiveEdgeEventCapEquiv n (shared e.1) (fun _ => Unit)
        (fun c _ => Δ k e.1 (physicalSharedPrefix s.1.2) c e.2.1)
        (fun c _ => D k e.1 (physicalSharedPrefix s.1.2) c e.2.1) h s.2 e.2.2.2)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [Fintype S] [Fintype G] [DecidableEq G] [∀ g, Fintype (P g)] in
theorem physicalMixedWordCapEmbed_injective (tag : Option (H ⊕ K))
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b)) :
    Function.Injective (physicalMixedWordCapEmbed n shared A Δ D h tag s) := by
  cases tag with
  | none => exact Function.injective_id
  | some tag =>
    cases tag with
    | inl j => exact coupledGhostEventCapEmbed_injective h s.2
    | inr k =>
      intro e f he
      exact he
variable (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ) (μ : ∀ g, P g → ℝ)
  (qghost : H → ℝ) (ρ : ℝ) (V : G → ℝ) (Vs : S → ℝ) (qedge : K → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, Fintype (P g)] in
theorem physicalMixedWordCapEmbed_target (tag : Option (H ⊕ K))
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b))
    (e : PhysicalMixedWordEvent n shared b A Δ D tag s)
    (hw : physicalMixedWordWeight n shared b A Δ D kbig ω μ qghost ρ V Vs qedge tag s e ≠ 0) :
    physicalMixedWordTarget n shared B A Δ D kbig tag (physicalSmallBigCapEmbed h s)
        (physicalMixedWordCapEmbed n shared A Δ D h tag s e) =
      physicalSmallBigCapEmbed h (physicalMixedWordTarget n shared b A Δ D kbig tag s e) := by
  cases tag with
  | none => rfl
  | some tag =>
    cases tag with
    | inl j =>
      exact Prod.ext rfl (coupledGhostEventCapEmbed_target_of_ne_zero h
        (fun g => physicalGhostRetention (n g) (qghost j) ρ)
        (fun g => physicalGhostTermination (n g) (qghost j) ρ)
        (fun g => physicalGhostBirth (n g) (qghost j) ρ (V g))
        (fun g => unrestrictedResidueWeight (μ g)) s.2 e hw)
    | inr k =>
      have hb : fullActiveEdgeEventWeight n (shared e.1) b (fun _ => Unit)
          (fun c _ => Δ k e.1 (physicalSharedPrefix s.1.2) c e.2.1)
          (fun c _ => D k e.1 (physicalSharedPrefix s.1.2) c e.2.1)
          (fun _ _ => 1) μ ρ V s.2 e.2.2.2 ≠ 0 := by
        intro hz
        apply hw
        simp only [physicalMixedWordWeight, physicalSmallBigPositiveWeight,
          physicalSmallBigFullWeight, hz, mul_zero, ite_self]
      exact Prod.ext rfl ((fullActiveEdgeEventTarget_cap_of_weight_ne_zero n (shared e.1) (fun _ => Unit)
        (fun c _ => Δ k e.1 (physicalSharedPrefix s.1.2) c e.2.1)
        (fun c _ => D k e.1 (physicalSharedPrefix s.1.2) c e.2.1) h s.2
        (fun _ _ => 1) μ ρ V e.2.2.2 hb).symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, Fintype (P g)] in
theorem physicalMixedWordCapEmbed_weight (tag : Option (H ⊕ K))
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b))
    (hs : productTotalMemory s.2 ≤ b) (e : PhysicalMixedWordEvent n shared b A Δ D tag s) :
    physicalMixedWordWeight n shared b A Δ D kbig ω μ qghost ρ V Vs qedge tag s e =
      if productTotalMemory (physicalMixedWordTarget n shared B A Δ D kbig tag
          (physicalSmallBigCapEmbed h s) (physicalMixedWordCapEmbed n shared A Δ D h tag s e)).2 ≤ b
      then physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ V Vs qedge tag
        (physicalSmallBigCapEmbed h s) (physicalMixedWordCapEmbed n shared A Δ D h tag s e)
      else 0 := by
  cases tag with
  | none =>
      change _ = if productTotalMemory (fullActivePermutation e.2 (productStateCapEmbed h s.2)) ≤ b then _ else _
      rw [fullActivePermutation_total_memory, productStateCapEmbed_totalMemory, if_pos hs]
      rfl
  | some tag =>
    cases tag with
    | inl j =>
      exact coupledGhostEventCapEmbed_weight h
        (fun g => physicalGhostRetention (n g) (qghost j) ρ)
        (fun g => physicalGhostTermination (n g) (qghost j) ρ)
        (fun g => physicalGhostBirth (n g) (qghost j) ρ (V g))
        (fun g => unrestrictedResidueWeight (μ g)) s.2 hs e
    | inr k =>
      have he := fullActiveEdgeEventWeight_cap n (shared e.1) (fun _ => Unit)
        (fun c _ => Δ k e.1 (physicalSharedPrefix s.1.2) c e.2.1)
        (fun c _ => D k e.1 (physicalSharedPrefix s.1.2) c e.2.1) h s.2
        (fun _ _ => 1) μ ρ V hs e.2.2.2
      dsimp only [physicalMixedWordWeight, physicalMixedWordTarget, physicalSmallBigTarget,
        physicalSmallBigFullTarget, physicalSmallBigPositiveWeight, physicalSmallBigFullWeight,
        physicalMixedWordCapEmbed, physicalSmallBigCapEmbed]
      rw [he]
      (split_ifs <;> simp_all only [mul_zero]); rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, Fintype (P g)] in
theorem physicalMixedWordCapEmbed_surjective_of_ne_zero (tag : Option (H ⊕ K))
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b))
    (e : PhysicalMixedWordEvent n shared B A Δ D tag (physicalSmallBigCapEmbed h s))
    (hw : physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ V Vs qedge tag
      (physicalSmallBigCapEmbed h s) e ≠ 0)
    (ht : productTotalMemory (physicalMixedWordTarget n shared B A Δ D kbig tag
      (physicalSmallBigCapEmbed h s) e).2 ≤ b) :
    ∃ d : PhysicalMixedWordEvent n shared b A Δ D tag s,
      physicalMixedWordCapEmbed n shared A Δ D h tag s d = e := by
  cases tag with
  | none => exact ⟨e, rfl⟩
  | some tag =>
    cases tag with
    | inl j =>
      exact coupledGhostEventCapEmbed_surjective_of_ne_zero h
        (fun g => physicalGhostRetention (n g) (qghost j) ρ)
        (fun g => physicalGhostTermination (n g) (qghost j) ρ)
        (fun g => physicalGhostBirth (n g) (qghost j) ρ (V g))
        (fun g => unrestrictedResidueWeight (μ g)) s.2 e hw ht
    | inr k => exact ⟨e, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, Fintype (P g)] in
theorem physicalMixedWord_supported_target (tag : Option (H ⊕ K))
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b))
    (hs : productTotalMemory s.2 ≤ b) (e : PhysicalMixedWordEvent n shared b A Δ D tag s)
    (hw : physicalMixedWordWeight n shared b A Δ D kbig ω μ qghost ρ V Vs qedge tag s e ≠ 0) :
    productTotalMemory (physicalMixedWordTarget n shared b A Δ D kbig tag s e).2 ≤ b := by
  cases tag with
  | none => exact (fullActivePermutation_total_memory e.2 s.2).le.trans hs
  | some tag =>
    cases tag with
    | inl j =>
      exact (coupledGhostJointEventWeight_support
        (fun g => physicalGhostRetention (n g) (qghost j) ρ)
        (fun g => physicalGhostTermination (n g) (qghost j) ρ)
        (fun g => physicalGhostBirth (n g) (qghost j) ρ (V g))
        (fun g => unrestrictedResidueWeight (μ g)) s.2 e hw).1.2
    | inr k =>
      have hb : fullActiveEdgeEventWeight n (shared e.1) b (fun _ => Unit)
          (fun c _ => Δ k e.1 (physicalSharedPrefix s.1.2) c e.2.1)
          (fun c _ => D k e.1 (physicalSharedPrefix s.1.2) c e.2.1)
          (fun _ _ => 1) μ ρ V s.2 e.2.2.2 ≠ 0 := by
        intro hz
        apply hw
        simp only [physicalMixedWordWeight, physicalSmallBigPositiveWeight,
          physicalSmallBigFullWeight, hz, mul_zero, ite_self]
      rw [fullActiveEdgeEventWeight_full_caps] at hb
      by_contra ht
      exact hb (if_neg (fun hc => ht hc.2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, Fintype (P g)] in
theorem physicalMixedWordCapEmbed_support (k : Option (H ⊕ K))
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b))
    (hs : productTotalMemory s.2 ≤ b) (e : PhysicalMixedWordEvent n shared b A Δ D k s) :
    physicalMixedWordWeight n shared b A Δ D kbig ω μ qghost ρ V Vs qedge k s e ≠ 0 ↔
      physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ V Vs qedge k (physicalSmallBigCapEmbed h s)
        (physicalMixedWordCapEmbed n shared A Δ D h k s e) ≠ 0 ∧
      productTotalMemory (physicalMixedWordTarget n shared B A Δ D kbig k (physicalSmallBigCapEmbed h s)
        (physicalMixedWordCapEmbed n shared A Δ D h k s e)).2 ≤ b := by
  rw [physicalMixedWordCapEmbed_weight n shared A Δ D h kbig ω μ qghost ρ V Vs qedge k s hs e]
  split_ifs <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, Fintype (P g)] in
theorem physicalMixedWordCapEmbed_weight_of_ne_zero (k : Option (H ⊕ K))
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b))
    (hs : productTotalMemory s.2 ≤ b) (e : PhysicalMixedWordEvent n shared b A Δ D k s)
    (hw : physicalMixedWordWeight n shared b A Δ D kbig ω μ qghost ρ V Vs qedge k s e ≠ 0) :
    physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ V Vs qedge k (physicalSmallBigCapEmbed h s)
      (physicalMixedWordCapEmbed n shared A Δ D h k s e) =
      physicalMixedWordWeight n shared b A Δ D kbig ω μ qghost ρ V Vs qedge k s e := by
  have ht := ((physicalMixedWordCapEmbed_support n shared A Δ D h kbig ω μ qghost ρ V Vs qedge k s hs e).mp hw).2
  exact ((physicalMixedWordCapEmbed_weight n shared A Δ D h kbig ω μ qghost ρ V Vs qedge k s hs e).trans (if_pos ht)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedWordCapSupportEquiv (k : Option (H ⊕ K))
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b))
    (hs : productTotalMemory s.2 ≤ b) :
    {e : PhysicalMixedWordEvent n shared b A Δ D k s //
      physicalMixedWordWeight n shared b A Δ D kbig ω μ qghost ρ V Vs qedge k s e ≠ 0} ≃
    {e : PhysicalMixedWordEvent n shared B A Δ D k (physicalSmallBigCapEmbed h s) //
      physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ V Vs qedge k (physicalSmallBigCapEmbed h s) e ≠ 0 ∧
      productTotalMemory (physicalMixedWordTarget n shared B A Δ D kbig k (physicalSmallBigCapEmbed h s) e).2 ≤ b} :=
  Equiv.ofBijective (fun e => ⟨physicalMixedWordCapEmbed n shared A Δ D h k s e.val,
    (physicalMixedWordCapEmbed_support n shared A Δ D h kbig ω μ qghost ρ V Vs qedge k s hs e.val).mp e.property⟩) ⟨by
      intro e f hef
      apply Subtype.ext
      exact physicalMixedWordCapEmbed_injective n shared A Δ D h k s (congrArg Subtype.val hef), by
    intro e
    obtain ⟨d, hd⟩ := physicalMixedWordCapEmbed_surjective_of_ne_zero n shared A Δ D h kbig ω μ qghost ρ V Vs qedge k s e.val
      e.property.1 e.property.2
    have hw := (physicalMixedWordCapEmbed_support n shared A Δ D h kbig ω μ qghost ρ V Vs qedge k s hs d).mpr
      (by simpa only [hd] using e.property)
    exact ⟨⟨d, hw⟩, Subtype.ext hd⟩⟩
end
end Bounty
end
end
