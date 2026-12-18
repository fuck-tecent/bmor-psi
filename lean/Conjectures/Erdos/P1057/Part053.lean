import Conjectures.Erdos.P1057.Part052

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_pair_card_le_groups {G : Type*}
    [Fintype G] [DecidableEq G] {J ell m : ℕ}
    (probes : G → Finset (Fin J)) (r t : Finset G) (hrt : Disjoint r t)
    (hp : ∀ g, (probes g).card ≤ m) :
    Fintype.card (RepeatedBigPrimePatternPair (ell := ell) probes r t) ≤
      2 ^ (m * Fintype.card G) := by
  apply (repeated_big_prime_pattern_pair_card_le (ell := ell) probes r t hp).trans
  apply Nat.pow_le_pow_right (by decide : 1 ≤ 2)
  apply Nat.mul_le_mul_left
  rw [← card_union_of_disjoint hrt]
  exact card_le_univ _
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_odd_masked_pair_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (γ q : ℝ), 0 < γ → 0 ≤ q → q ≤ 1 →
      ∀ᶠ L : ℝ in atTop, ∀ (a b c d m : ℕ) [NeZero m] (W z : ℝ) (P : Finset ℕ),
        (m : ℝ) ≤ Real.exp L → (∀ p ∈ m.primeFactors, L^2 ≤ (p : ℝ)) →
        a ≤ b → c ≤ d → 0 ≤ W → W ≤ z → 1 < z →
        P ⊆ (candidatePIndices γ L).biUnion (candidatePBand (γ*L)) →
        (∑ S ∈ P.powerset, bernoulliSubsetWeight q P S *
          ((oddMaskedPairBox a b c d m W z S).card : ℝ)) ≤
          K * (((b : ℝ)-a)*((d : ℝ)-c)/(m : ℝ)) *
            (∏ p ∈ primeBand 0 W, (1 - 1/(p : ℝ)))^2 *
            (∏ p ∈ primeBand 0 z, (1 - 1/(p : ℝ))) *
            candidateOneMarkedHarmonicMass γ L q +
          ((m : ℝ)*(z^(10 : ℝ))^3 + (((b : ℝ)-a)+((d : ℝ)-c))*(z^(10 : ℝ))^2) := by
  obtain ⟨K, hK, hb⟩ := exists_odd_masked_pair_average_upper
  refine ⟨K, hK, ?_⟩
  intro γ q hγ hq0 hq1
  obtain ⟨v, V, hv, _, hpool⟩ := exists_candidate_P_pool_bounds hγ
  filter_upwards [eventually_candidate_mask_inverse_bound hγ hq0 hq1, hpool,
    eventually_ge_atTop (1 : ℝ)] with L hmask hp hL
  rcases hp with ⟨_, _, _, _, _, hdata⟩
  intro a b c d m hm W z P hmL hmin hab hcd hW hWz hz hP
  have hP2 : ∀ p ∈ P, 2 ≤ p := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp (hP hp)
    exact (((hdata j hj).2.2 p hpj).1).two_le
  have h := hb L a b c d m W z q P hL hmL hmin hab hcd hW hWz hz hq0 hq1 hP2
  have he := hmask P hP
  rw [bernoulli_mask_inverse_avoidance P q hP2] at he
  have hX : 0 ≤ (b : ℝ)-a := sub_nonneg.mpr (Nat.cast_le.mpr hab)
  have hY : 0 ≤ (d : ℝ)-c := sub_nonneg.mpr (Nat.cast_le.mpr hcd)
  have hV : 0 ≤ ∏ p ∈ primeBand 0 z, (1 - 1/(p : ℝ)) := Finset.prod_nonneg (fun p hp =>
    (avoidance_factor_bounds ((mem_primeBand_iff le_rfl (zero_lt_one.trans hz).le p).mp hp).1.two_le).1.le)
  apply h.trans
  exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) le_rfl
end Bounty
end
section
open scoped Classical
open Finset
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, DecidableEq (P g)]
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) x → ℂ)
  (hedge : ∀ k H x e,
    edgePhase k H x e =
      (if FullMixedLocalBirthAvoids (J := J) n S B A Δ D H (some (.inr k)) x e ∧
          FullMixedLocalBirthDistinct (J := J) n S B A Δ D (some (.inr k)) x e then 1 else 0) *
        edgePhase k (fun _ => ∅) x e)
  (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (steps : List (Option (J ⊕ K)))
  (initial : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B →
    (g : Fin N) → Finset (P g))
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
end Full
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
variable (tags : ℕ → Option (I ⊕ K)) (cut : ℕ → Fin N → Finset (Fin J)) (steps : ℕ)
  (initialTrace : FullMixedLedgerState (fun g (p : {p // p ∈ P g}) => Subtype.val p) (M := fun _ => J + ell) B →
    List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C))
  (Φ : List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C) →
    FullMixedLedgerState (fun g (p : {p // p ∈ P g}) => Subtype.val p) (M := fun _ => J + ell) B → ℂ)
  (f : PhysicalFullBoundedState P J ell B → ℂ)
end Physical
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (hcompat : ∀ j : Fin n, ∀ g s t,
    ((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val =
      ((physicalPermuteLabels (τ j) (L j.succ)) g t).val →
    (((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val : ℤ) ∣
      k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0) (B : ℕ)
variable
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hstep in
theorem physical_selected_coarse_adjacent_extension (i : ℕ) (hi : i < 2 * n + 1)
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    physicalMarkRawExtension
      (physicalSelectedCoarseRow (B := B) C aux k L σ τ β V ρ hV ω retention i F)
      (physicalMarkAtCut L i) =
      fun s => physicalSelectedCoarseScalar C aux L σ ω i *
        globalBirthJointCutRawRow
          (physicalJointAdjacentStep C aux k L a σ τ hcompat hlist hP hdis hk β
            (fun _ j => 1 - retention j) V (fun _ => ρ) hV B i) B B
          (physicalMarkRawExtension F (physicalMarkAtCut L (i + 1))) s := by
  by_cases he : i % 2 = 0
  · let j : Fin (n + 1) := ⟨i / 2, by omega⟩
    have hiEq : i = 2 * j.val := by dsimp [j]; omega
    rw [hiEq, physical_selected_coarse_row_even,
      physical_mark_at_cut_even, physical_mark_at_cut_odd, physical_selected_coarse_scalar_even]
    simp only [one_mul]
    exact physical_selected_adjacent_visit_extension C aux k L a σ τ hcompat
      hlist hP hdis hk β V ρ hV B ω retention j F
  · let j : Fin n := ⟨i / 2, by omega⟩
    have hiEq : i = 2 * j.val + 1 := by dsimp [j]; omega
    have hnext : 2 * j.val + 1 + 1 = 2 * j.succ.val := by simp only [Fin.val_succ]; omega
    have hsource : physicalMarkAtCut L (2 * j.val + 1) = L j.castSucc :=
      physical_mark_at_cut_odd L j.castSucc
    have htarget : physicalMarkAtCut L (2 * j.val + 1 + 1) = L j.succ := by
      rw [hnext, physical_mark_at_cut_even]
    rw [hiEq, physical_selected_coarse_row_odd, hsource, htarget,
      physical_selected_coarse_scalar_odd]
    exact physical_selected_adjacent_edge_extension C aux k L a σ τ hstep hcompat
      hlist hP hdis hk β (fun _ j => 1 - retention j) V ρ hV B ω retention j F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hstep in
theorem physical_selected_coarse_adjacent_composition
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    physicalMarkRawExtension
      (finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
        (physicalSelectedCoarseRow (B := B) C aux k L σ τ β V ρ hV ω retention) (2 * n + 1) F)
      (L 0) =
      finiteRowComposition (S := fun _ => GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val))
        (fun i G s => physicalSelectedCoarseScalar C aux L σ ω i *
          globalBirthJointCutRawRow
            (physicalJointAdjacentStep C aux k L a σ τ hcompat hlist hP hdis hk β
              (fun _ j => 1 - retention j) V (fun _ => ρ) hV B i) B B G s)
        (2 * n + 1) (physicalMarkRawExtension F (L (Fin.last n))) := by
  have h := finite_row_composition_test_maps
    (S := fun _ => GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val))
    (T := fun _ => PhysicalBoundedMarkState P J ell B)
    (fun i G s => physicalSelectedCoarseScalar C aux L σ ω i *
      globalBirthJointCutRawRow
        (physicalJointAdjacentStep C aux k L a σ τ hcompat hlist hP hdis hk β
          (fun _ j => 1 - retention j) V (fun _ => ρ) hV B i) B B G s)
    (physicalSelectedCoarseRow (B := B) C aux k L σ τ β V ρ hV ω retention)
    (fun i G => physicalMarkRawExtension G (physicalMarkAtCut L i)) (2 * n + 1)
    (fun i hi G => physical_selected_coarse_adjacent_extension C aux k L a σ τ hstep hcompat
      hlist hP hdis hk β V ρ hV B ω retention i hi G) F
  have hfirst : physicalMarkAtCut L 0 = L 0 := by
    simpa using physical_mark_at_cut_even L (0 : Fin (n + 1))
  have hlast : physicalMarkAtCut L (2 * n + 1) = L (Fin.last n) := by
    simpa using physical_mark_at_cut_odd L (Fin.last n)
  simpa only [hfirst, hlast] using h
end ResiduePath
end Bounty
end
section
open Finset Classical MeasureTheory
namespace Bounty
section Fourier
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
    [∀ g, Fintype (P g)] [∀ g, DecidableEq (P g)]
    (n : (g : Fin N) → P g → ℕ) [∀ g p, NeZero (n g p)]
    {M : Fin N → ℕ} (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
      (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
      FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) s → ℂ)
    (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
    (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
    (steps : List (Option (J ⊕ K))) (initial : (g : Fin N) → Finset (P g))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
    (encode : ((g : Fin N) × P g) → ℤ)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → ℂ)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
end Fourier
end Bounty
end
section
open Finset Classical
namespace Bounty
section Support
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (β : (g : Fin N) → ↥(P g) → ℝ) (V : Fin N → ℝ) (ρ : ℝ)
  (hV : ∀ g, V g ≠ 0)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_coarse_marks_congr (i : ℕ) (hi : i < 2 * n + 1)
    (F G : PhysicalBoundedMarkState P J ell B → ℂ)
    (hFG : ∀ t, t.1 = physicalMarkAtCut L (i + 1) → F t = G t)
    (s : PhysicalBoundedMarkState P J ell B) :
    physicalSelectedCoarseRow C aux k L σ τ β V ρ hV ω retention i F s =
      physicalSelectedCoarseRow C aux k L σ τ β V ρ hV ω retention i G s := by
  by_cases he : i % 2 = 0
  · let j : Fin (n + 1) := ⟨i / 2, by omega⟩
    have hij : i = 2 * j.val := by dsimp [j]; omega
    rw [hij] at hFG ⊢
    rw [physical_selected_coarse_row_even, physical_selected_coarse_row_even]
    apply physical_selected_visit_marks_congr C k ω β retention ρ V hV j (L j) F G
    simpa only [physical_mark_at_cut_odd] using hFG
  · let j : Fin n := ⟨i / 2, by omega⟩
    have hij : i = 2 * j.val + 1 := by dsimp [j]; omega
    have hnext : 2 * j.val + 1 + 1 = 2 * j.succ.val := by simp only [Fin.val_succ]; omega
    rw [hij] at hFG ⊢
    rw [physical_selected_coarse_row_odd, physical_selected_coarse_row_odd]
    apply physical_selected_edge_marks_congr C k ω β retention ρ V hV j (aux j)
      (σ j) (τ j) (L j.succ) F G
    simpa only [hnext, physical_mark_at_cut_even] using hFG
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_coarse_marks_zero (i : ℕ) (hi : i < 2 * n + 1)
    (s : PhysicalBoundedMarkState P J ell B) (hs : s.1 = physicalMarkAtCut L i) :
    physicalSelectedCoarseRow C aux k L σ τ β V ρ hV ω retention i (fun _ => 0) s = 0 := by
  by_cases he : i % 2 = 0
  · let j : Fin (n + 1) := ⟨i / 2, by omega⟩
    have hij : i = 2 * j.val := by dsimp [j]; omega
    rw [hij] at hs ⊢
    rw [physical_selected_coarse_row_even]
    apply physical_selected_visit_zero C k ω β retention ρ V hV j (L j) s
    simpa only [physical_mark_at_cut_even] using hs
  · let j : Fin n := ⟨i / 2, by omega⟩
    have hij : i = 2 * j.val + 1 := by dsimp [j]; omega
    rw [hij, physical_selected_coarse_row_odd]
    exact physical_selected_edge_zero C k ω β retention ρ V hV j (aux j)
      (σ j) (τ j) (L j.succ) s
end Support
end Bounty
end
section
namespace Bounty
open Filter Real
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_rough_depth_approx (n : ℕ) {S : ℝ} (hS : 0 ≤ S) :
    UniformRoughDepthApprox n S := by
  induction n with
  | zero => exact uniform_rough_depth_approx_zero hS
  | succ n ih =>
    exact uniform_rough_depth_approx_succ_of_prime_error hS ih
      (fun a ε ha hε => eventually_normalized_prime_cell_error ha hS hε)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_normalized_rough_buchstab_error
    {S a b γ₀ gap ε : ℝ} (hS : 0 ≤ S) (ha : 0 < a) (hγ₀ : 0 < γ₀)
    (hgap : 0 < gap) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ w γ : ℝ,
      a ≤ w → w ≤ b → γ₀ ≤ γ → gap ≤ w-γ →
      |normalizedRoughCellCount L S (exp (w*L)) (exp (γ*L))-
        buchstabDensity γ w| ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b+1)/γ₀)
  have htop0 : b+1 ≤ ((n : ℝ)+2)*γ₀ := by
    have hh := (div_lt_iff₀ hγ₀).mp hn
    nlinarith
  filter_upwards [(uniform_rough_depth_approx n hS) a b γ₀ gap ha hγ₀ hgap ε hε,
    eventually_logarithmic_cell_width_div_le hS (show (0:ℝ)<1 by norm_num),
    eventually_gt_atTop (0 : ℝ)] with L hN hδ hL
  intro w γ haw hwb hγ hsep
  have htop : w+L^(-S)/L ≤ ((n : ℝ)+2)*γ := by
    have hm := mul_le_mul_of_nonneg_left hγ (show 0 ≤ (n : ℝ)+2 by positivity)
    linarith
  have hwtop : w ≤ ((n : ℝ)+2)*γ := by
    have hδ0 : 0 ≤ L^(-S)/L := by positivity
    linarith
  have hh := hN w γ haw hwb hγ hsep htop
  rwa [buchstab_depth_density_eq_density (hγ₀.trans_le hγ) n hwtop] at hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalized_exponential_rough_cell_tendsto
    {S γ w : ℝ} (hS : 0 ≤ S) (hγ : 0 < γ) (hγw : γ < w) :
    Tendsto (fun L : ℝ => normalizedRoughCellCount L S (exp (w*L)) (exp (γ*L)))
      atTop (nhds (buchstabDensity γ w)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hh := eventually_normalized_rough_buchstab_error
    (a := w) (b := w) (γ₀ := γ) (gap := w-γ) hS (hγ.trans hγw) hγ
    (sub_pos.mpr hγw) (show 0 < ε/2 by positivity)
  filter_upwards [hh] with L hL
  rw [Real.dist_eq]
  exact (hL w γ le_rfl le_rfl le_rfl le_rfl).trans_lt (by linarith)
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_prime_band_sqrt_rough_mass_estimate (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c q a v : ℝ) (r : ℕ),
      0 < c → 0 < r → 0 ≤ q → q < 1 →
      (11/5 : ℝ)*(r : ℝ)*c = 1 →
      0 < a → a ≤ v → v < 1/2 →
      ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∀ᶠ L : ℝ in atTop,
        |candidatePrimeBandRoughMass c L q r jStar
            (Real.exp (a*L)) (Real.exp (v*L)) (Real.exp (Real.sqrt L)) -
          candidateCoefficientWindowMass c L q r jStar *
            shiftedPrimeAvoidanceProduct (Real.exp (Real.sqrt L)) *
              (∑ p ∈ primeBand (Real.exp (a*L)) (Real.exp (v*L)),
                1 / ((p : ℝ)-1))| ≤
          candidateCoefficientWindowMass c L q r jStar *
            shiftedPrimeAvoidanceProduct (Real.exp (Real.sqrt L)) *
              (∑ p ∈ primeBand (Real.exp (a*L)) (Real.exp (v*L)),
                1 / ((p : ℝ)-1)) * K * Real.exp (-(roughCellSieveOrder L : ℝ)) +
          candidateCoefficientWindowMass c L q r jStar *
            ((1+16*primeEulerProductUpperConstant)*L^(-18 : ℝ)) := by
  classical
  obtain ⟨K, hK, hsieve⟩ := exists_summed_aimeBeyond_odd_prime_shifted_sieve
  refine ⟨K, hK, ?_⟩
  intro c q a v r hc hr hq0 hq1 hcenter ha hav hvhalf
  let theta : ℝ := (v+1/2)/2
  have htheta : theta < 1/2 := by dsimp [theta]; linarith only [hvhalf]
  have hv : 0 < v := ha.trans_le hav
  have hgap : 0 < theta-v := by dsimp [theta]; linarith only [hvhalf]
  have hmid : v+(theta-v)/2 < theta := by linarith
  have hbase : 0 ≤ v+(theta-v)/2 := by positivity
  obtain ⟨J, hdist⟩ := exists_candidate_relative_typeI_remainder_power_bound
    hZ hc hr hq0 hq1 hcenter htheta (18 : ℝ)
  refine ⟨J, ?_⟩
  intro jStar hj
  filter_upwards [hdist jStar hj, eventually_exp_le_floor_exp hbase hmid,
    eventually_rough_cell_sieve_parameters hgap, eventually_rough_test_proxy_cutoff ha,
    eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (Real.log 2/a)]
    with L hd hscale hpar hcut hL hLa
  let N : ℕ := ⌊Real.exp (theta*L)⌋₊
  let P : Finset ℕ := (primeBand 0 (Real.exp (Real.sqrt L))).erase 2
  let Q : Finset ℕ := primeBand (Real.exp (a*L)) (Real.exp (v*L))
  have hz : 1 < Real.exp (Real.sqrt L) := hpar.2.2.1
  have hP : ∀ p ∈ P, p.Prime := fun p hp => small_prime_pool_prime (mem_of_mem_erase hp)
  have hQ : ∀ p ∈ Q, p.Prime := by
    intro p hp
    exact ((mem_primeBand_iff (Real.exp_pos _).le (Real.exp_pos _).le p).mp hp).1
  have hQlower : ∀ p ∈ Q, Real.exp (a*L) < (p : ℝ) := by
    intro p hp
    exact ((mem_primeBand_iff (Real.exp_pos _).le (Real.exp_pos _).le p).mp hp).2.1
  have hQupper : ∀ p ∈ Q, (p : ℝ) ≤ Real.exp (v*L) := by
    intro p hp
    exact ((mem_primeBand_iff (Real.exp_pos _).le (Real.exp_pos _).le p).mp hp).2.2
  have hQodd : ∀ p ∈ Q, p ≠ 2 := by
    have hexp : 2 ≤ Real.exp (a*L) := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ)<2)]
      apply Real.exp_le_exp.mpr
      have := (div_le_iff₀ ha).mp hLa
      nlinarith only [this]
    intro p hp heq
    have hp' := hQlower p hp
    norm_num [heq] at hp'
    linarith
  have hout : ∀ p ∈ Q, p ∉ P := by
    intro p hp hpP
    have hpmax := small_prime_pool_le (Real.exp_pos (Real.sqrt L)).le (mem_of_mem_erase hpP)
    have hcutexp : Real.exp (Real.sqrt L) ≤ Real.exp (a*L) :=
      Real.exp_le_exp.mpr hcut
    exact (not_lt_of_ge (hpmax.trans hcutexp)) (hQlower p hp)
  have hprodlevel : ∀ p ∈ Q, ∀ d ∈ blockSieveModuli P
      ((Real.exp (Real.sqrt L))^(4*(roughCellSieveOrder L : ℝ)+2)), p*d ≤ N := by
    intro p hp d hd
    have hdmax := (block_sieve_modulus_properties P hP _ hd).2.1
    have hprod : (p : ℝ)*(d : ℝ) ≤ Real.exp ((v+(theta-v)/2)*L) := by
      calc
        _ ≤ Real.exp (v*L)*((Real.exp (Real.sqrt L))^(4*(roughCellSieveOrder L : ℝ)+2)) :=
          mul_le_mul (hQupper p hp) hdmax (Nat.cast_nonneg d) (Real.exp_pos _).le
        _ ≤ Real.exp (v*L)*Real.exp (((theta-v)/2)*L) :=
          mul_le_mul_of_nonneg_left hpar.2.2.2.1 (Real.exp_pos _).le
        _ = _ := by
          rw [← Real.exp_add]
          congr 1
          ring
    exact_mod_cast hprod.trans hscale
  have hs := hsieve P Q (arithmeticProductWindow 1 (Real.exp L))
    (candidateCoefficient c L q r jStar) N hz hpar.1 hpar.2.1 hP
    (fun p hp => (mem_erase.mp hp).1)
    (fun p hp => small_prime_pool_le (Real.exp_pos _).le (mem_of_mem_erase hp))
    hQ hQodd hout (fun u _ => candidate_coefficient_nonneg c L hq0 r jStar u) hprodlevel
  have hmass : (∑ p ∈ Q, ∑ u ∈ (arithmeticProductWindow 1 (Real.exp L)).filter
      (fun u => p ∣ 2*u+1 ∧ ∀ q ∈ P, ¬q ∣ 2*u+1),
      candidateCoefficient c L q r jStar u) =
      candidatePrimeBandRoughMass c L q r jStar
        (Real.exp (a*L)) (Real.exp (v*L)) (Real.exp (Real.sqrt L)) := by
    unfold candidatePrimeBandRoughMass
    apply sum_congr rfl
    intro p hp
    rw [shifted_rough_prime_filter_eq _ (Real.exp_pos _).le]
  rw [hmass] at hs
  have hN : (N : ℝ) ≤ Real.exp (theta*L) := Nat.floor_le (Real.exp_pos _).le
  have herr := hd N hN
  have herr' : (∑ m ∈ oddSquarefreeModuli N,
      |shiftedTotientSieveRemainder (arithmeticProductWindow 1 (Real.exp L))
        (candidateCoefficient c L q r jStar) m|) ≤
      candidateCoefficientWindowMass c L q r jStar *
        ((1+16*primeEulerProductUpperConstant)*L^(-18 : ℝ)) := by
    convert herr using 1 <;> ring
  exact hs.trans (add_le_add le_rfl herr')
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_cofactor_rough_product {W : ℝ} {p m u : ℕ}
    (hp : p.Prime) (hpW : W < (p : ℝ)) (hprod : p * m = 2 * u + 1)
    (hm : ∀ q ∈ m.primeFactors, W < (q : ℝ)) :
    ∀ q ∈ (2 * u + 1).primeFactors, W < (q : ℝ) := by
  have hm0 : m ≠ 0 := by intro hzero; simp only [hzero, mul_zero] at hprod; omega
  rw [← hprod, Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors]
  intro q hq
  rcases mem_union.mp hq with hqp | hqm
  · simpa only [mem_singleton.mp hqp] using hpW
  · exact hm q hqm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_cofactor_to_shifted_index_injective (F : Finset (ℕ × ℕ))
    (u : ℕ × ℕ → ℕ) (hpos : ∀ v ∈ F, 0 < v.1)
    (hprod : ∀ v ∈ F, v.1 * v.2 = 2 * u v + 1) :
    Set.InjOn (fun v : ℕ × ℕ => (v.1, u v)) F := by
  intro x hx y hy hxy
  have hpair : (x.1, u x) = (y.1, u y) := hxy
  have hp := congrArg (fun z : ℕ × ℕ => z.1) hpair
  have hu := congrArg (fun z : ℕ × ℕ => z.2) hpair
  change x.1 = y.1 at hp
  change u x = u y at hu
  have hmul : x.1 * x.2 = x.1 * y.2 := by rw [hprod x hx, hp, hprod y hy, hu]
  exact Prod.ext hp (Nat.eq_of_mul_eq_mul_left (hpos x hx) hmul)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_prime_factor_proxy_bound (T Q : Finset ℕ) (F : Finset (ℕ × ℕ))
    (μ f : ℕ → ℝ) (u : ℕ × ℕ → ℕ) {W C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ v ∈ T, 0 ≤ μ v)
    (hQ : ∀ p ∈ Q, p.Prime ∧ W < (p : ℝ))
    (hdata : ∀ v ∈ F, u v ∈ T ∧ v.1 ∈ Q ∧ v.1 * v.2 = 2 * u v + 1)
    (hf : ∀ v ∈ F, 0 ≤ f v.2 ∧ f v.2 ≤ C)
    (hrough : ∀ v ∈ F, f v.2 ≠ 0 → ∀ p ∈ v.2.primeFactors, W < (p : ℝ)) :
    (∑ v ∈ F, μ (u v) * f v.2) ≤
      C * ∑ p ∈ Q, ∑ v ∈ (shiftedRoughSet T W).filter (fun v => p ∣ 2 * v + 1), μ v := by
  classical
  let G := F.filter (fun v => f v.2 ≠ 0)
  let H := (Q ×ˢ shiftedRoughSet T W).filter (fun v => v.1 ∣ 2 * v.2 + 1)
  let φ := fun v : ℕ × ℕ => (v.1, u v)
  have hinj : Set.InjOn φ G :=
    (prime_cofactor_to_shifted_index_injective F u
      (fun v hv => (hQ v.1 (hdata v hv).2.1).1.pos)
      (fun v hv => (hdata v hv).2.2)).mono (filter_subset _ _)
  have hmap : G.image φ ⊆ H := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    obtain ⟨hvF, hvf⟩ := mem_filter.mp hv
    obtain ⟨huT, hpQ, hprod⟩ := hdata v hvF
    obtain ⟨hpp, hpW⟩ := hQ v.1 hpQ
    have huR : u v ∈ shiftedRoughSet T W := (mem_shifted_rough_set_iff T W (u v)).mpr
      ⟨huT, prime_cofactor_rough_product hpp hpW hprod (hrough v hvF hvf)⟩
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨hpQ, huR⟩, ?_⟩
    change v.1 ∣ 2 * u v + 1
    rw [← hprod]
    exact dvd_mul_right _ _
  have hsum : (∑ v ∈ F, μ (u v) * f v.2) = ∑ v ∈ G, μ (u v) * f v.2 := by
    symm
    apply sum_subset (filter_subset _ _)
    intro v hv hnot
    have hz : f v.2 = 0 := by
      by_contra hn
      exact hnot (mem_filter.mpr ⟨hv, hn⟩)
    rw [hz, mul_zero]
  have hμsum : (∑ v ∈ G, μ (u v)) ≤ ∑ x ∈ H, μ x.2 := by
    change (∑ v ∈ G, (fun x : ℕ × ℕ => μ x.2) (φ v)) ≤ _
    rw [← sum_image (f := fun x : ℕ × ℕ => μ x.2) hinj]
    apply sum_le_sum_of_subset_of_nonneg hmap
    intro x hx hnot
    have hxR : x.2 ∈ shiftedRoughSet T W := (mem_product.mp (mem_filter.mp hx).1).2
    exact hμ x.2 ((mem_shifted_rough_set_iff T W x.2).mp hxR).1
  have hH : (∑ x ∈ H, μ x.2) =
      ∑ p ∈ Q, ∑ v ∈ (shiftedRoughSet T W).filter (fun v => p ∣ 2 * v + 1), μ v := by
    simp only [H, sum_filter, sum_product]
  rw [hsum]
  calc
    _ ≤ ∑ v ∈ G, μ (u v) * C := by
      apply sum_le_sum
      intro v hv
      have hvF := (mem_filter.mp hv).1
      exact mul_le_mul_of_nonneg_left (hf v hvF).2 (hμ (u v) (hdata v hvF).1)
    _ = C * ∑ v ∈ G, μ (u v) := by rw [← sum_mul, mul_comm]
    _ ≤ C * ∑ x ∈ H, μ x.2 := mul_le_mul_of_nonneg_left hμsum hC
    _ = _ := by rw [hH]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_test_logarithmic_proxy_nonneg (γ L S : ℝ) (n : ℕ) :
    0 ≤ roughTestLogarithmicProxy γ L S n :=
  rough_test_cell_proxy_nonneg γ L S
    (logarithmicCellBase (L ^ (-S)) (logarithmicCellIndex (L ^ (-S)) n)) n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_test_logarithmic_proxy_le_coefficient {γ L S C : ℝ} (hC : 0 ≤ C) {n : ℕ}
    (hcoef : roughTestCellProxyCoefficient γ L S
      (logarithmicCellBase (L ^ (-S)) (logarithmicCellIndex (L ^ (-S)) n)) ≤ C) :
    roughTestLogarithmicProxy γ L S n ≤ C := by
  unfold roughTestLogarithmicProxy roughTestCellProxy
  split
  · exact hcoef
  · exact hC
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_test_logarithmic_proxy_support {γ L S : ℝ} {n : ℕ}
    (hn : roughTestLogarithmicProxy γ L S n ≠ 0) :
    ∀ p ∈ n.primeFactors, Real.exp (Real.sqrt L) < (p : ℝ) := by
  have hmem := rough_test_cell_proxy_ne_zero_mem
    (show roughTestCellProxy γ L S
      (logarithmicCellBase (L ^ (-S)) (logarithmicCellIndex (L ^ (-S)) n)) n ≠ 0 from hn)
  exact (mem_filter.mp hmem).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_prime_factor_proxy_bound {c L q A B W C : ℝ} (r jStar : ℕ)
    (hq : 0 ≤ q) (hA : 0 ≤ A) (hB : 0 ≤ B) (hWA : W ≤ A) (hC : 0 ≤ C)
    (F : Finset (ℕ × ℕ)) (f : ℕ → ℝ) (u : ℕ × ℕ → ℕ)
    (hdata : ∀ v ∈ F, u v ∈ arithmeticProductWindow 1 (Real.exp L) ∧
      v.1 ∈ primeBand A B ∧ v.1 * v.2 = 2 * u v + 1)
    (hf : ∀ v ∈ F, 0 ≤ f v.2 ∧ f v.2 ≤ C)
    (hrough : ∀ v ∈ F, f v.2 ≠ 0 → ∀ p ∈ v.2.primeFactors, W < (p : ℝ)) :
    (∑ v ∈ F, candidateCoefficient c L q r jStar (u v) * f v.2) ≤
      C * candidatePrimeBandRoughMass c L q r jStar A B W := by
  apply finite_prime_factor_proxy_bound (arithmeticProductWindow 1 (Real.exp L))
    (primeBand A B) F (candidateCoefficient c L q r jStar) f u hC
    (fun n hn => candidate_coefficient_nonneg c L hq r jStar n) _ hdata hf hrough
  intro p hp
  obtain ⟨hpp, hAp, _⟩ := (mem_primeBand_iff hA hB p).mp hp
  exact ⟨hpp, hWA.trans_lt hAp⟩
end Bounty
end
section
open Finset Classical
namespace Bounty
section Rows
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    [∀ g, DecidableEq (P g)] {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ v : ℝ) (V : Fin N → ℝ)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (history : Fin (Fintype.card (FullMixedBirthAddress S B steps)) → Option (Sigma P))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
end Rows
end Bounty
end
section
namespace Bounty
section
variable
  {S G : Type*}
  [sharedInstance1 : Fintype S]
  [sharedInstance2 : Fintype G]
  {Ps : S → Finset ℕ}
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (C : G → Finset (Fin J))
include S G sharedInstance1 sharedInstance2 Ps P J ell C
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_edge_D_big_first
     (d : PhysicalSharedLists Ps J)
    (c : SharedActiveLabels (fun g => ↥(P g))
      (fun g => physicalFullSharedIndices (ell := ell) (C g)))
    (aux : PhysicalAuxLabels P C) (g : G) :
    physicalMixedEdgeD C d c aux g =
      (physicalFullSharedD C c aux * physicalSharedProduct d : ℕ) := by
  unfold physicalMixedEdgeD physicalMixedSharedD
  rw [Nat.mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_edge_delta_big_first
     (k : ℤ) (d : PhysicalSharedLists Ps J)
    (c : SharedActiveLabels (fun g => ↥(P g))
      (fun g => physicalFullSharedIndices (ell := ell) (C g)))
    (aux : PhysicalAuxLabels P C) (g : G) :
    physicalMixedEdgeDelta C k d c aux g =
      -(k * (physicalFullSharedD C c aux * physicalSharedProduct d : ℕ)) := by
  rw [physicalMixedEdgeDelta, physical_mixed_edge_D_big_first, neg_mul]
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_clean_initial_projected_reencode {S G : Type*}
    [Fintype S] [Fintype G] [dG : DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
    [∀ g (p : P g), NeZero p.val]
    (initial : ∀ g, Finset (P g)) (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : G → Finset (Fin J)) (ζ θ ρ : ℝ) (k : ℤ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (d : PhysicalSharedLists Ps J)
    (f : CleanFullMemoryState P J ell B → PhysicalResidues Ps → ℂ)
    (hf : ∀ r, ProductMemorySymmetric (fun x => f x r))
    (hPs : ∀ s p, p ∈ Ps s → 0 < p) (hP : ∀ g p, p ∈ P g → 0 < p) :
    cleanFullMemoryActiveMap (physicalMixedCleanInitialAction initial V b C ζ θ ρ k K d
      (cleanFullMemoryActiveMap f)) =
    cleanFullMemoryActiveMap (cleanFullMemoryInitialEventAction initial V b C ζ θ ρ k
      (canonicalMixedEdgeD C d) K d (cleanFullMemoryActiveMap f)) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  have hin : (fun y r => cleanFullMemoryActiveMap f
      ((fullActivePermutation (cleanPhysicalSlotChange C)).symm y) r) =
      cleanFullMemoryActiveMap f := by
    funext y r
    exact fullActiveAverage_invariant (fun z => f z r)
      (fun g => (cleanPhysicalSlotChange C g).symm) y
  have hs : ∀ r, ProductMemorySymmetric (fun x => cleanFullMemoryActiveMap f x r) :=
    fun r => fullActiveAverage_symmetric (fun x => f x r) (hf r)
  have he (r : PhysicalResidues Ps) :
      (fun x => physicalMixedCleanInitialAction initial V b C ζ θ ρ k K d
        (cleanFullMemoryActiveMap f) (fullActivePermutation (cleanPhysicalSlotChange C) x) r) =
      (fun x => cleanFullMemoryInitialEventAction initial V b C ζ θ ρ k
        (canonicalMixedEdgeD C d) K d (cleanFullMemoryActiveMap f) x r) := by
    funext x
    have h := physical_mixed_clean_initial_action_reencode initial V b C ζ θ ρ k K d
      (cleanFullMemoryActiveMap f) hs hPs hP x r
    rw [hin] at h
    exact h
  funext x r
  have ha := fullActiveAverage_absorb_input_permutation
    (fun y => physicalMixedCleanInitialAction initial V b C ζ θ ρ k K d
      (cleanFullMemoryActiveMap f) y r) (cleanPhysicalSlotChange C)
  rw [he r] at ha
  exact (congrFun ha x).symm
end Bounty
end
section
open Finset Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, DecidableEq (P g)]
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) x → ℂ)
  (steps : List (Option (J ⊕ K)))
  (initial : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B →
    (g : Fin N) → Finset (P g))
end Full
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIRealCharacterAverage (M H Z : Finset ℕ)
    (k : ℤ) [NeZero (2 * k.natAbs)] (η : ℝ → ℝ → ℝ) (α aH : ℕ → ℂ) : ℂ :=
  (1 / ((2 * k.natAbs).totient : ℂ)) *
    ∑ χ : DirichletCharacter ℂ (2 * k.natAbs),
      ∑ y ∈ typeIICrossSlice M H Z k,
        typeIIRealShiftWeight η α aH y * χ (y.2.1.1 : ZMod (2 * k.natAbs)) *
          conj (χ (y.2.2.1 : ZMod (2 * k.natAbs)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIRealCharacterSlice (M H Z : Finset ℕ)
    (k : ℤ) (η : ℝ → ℝ → ℝ) (α aH : ℕ → ℂ) : ℂ :=
  if hk : k = 0 then 0 else
    @typeIIRealCharacterAverage M H Z k
      ⟨by simpa only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
        Int.natAbs_eq_zero] using hk⟩ η α aH
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_character_slice_eq (E N M H Z : Finset ℕ)
    (k : ℤ) (η : ℝ → ℝ → ℝ) (α aH : ℕ → ℂ)
    {W : ℝ} (hW : 2 ≤ W) (hM : ∀ m ∈ M, 0 < m)
    (hrough : ∀ m ∈ M, ∀ p ∈ m.primeFactors, W < (p : ℝ))
    (hsmall : (k.natAbs : ℝ) ≤ W)
    (hpos : ∀ e n, η e n ≠ 0 → 0 < e)
    (hmem : ∀ e n : ℕ, η e n ≠ 0 → e ∈ E ∧ n ∈ N) :
    (∑ y ∈ typeIIDeterminantDomain E N M H {k} Z,
      typeIIShiftWeight (fun e n => η e n) α aH y) =
      (typeIIRealCharacterSlice M H Z k η α aH).re := by
  classical
  by_cases hk : k = 0
  · subst k
    rw [typeII_zero_determinant_slice]
    simp [typeIIRealCharacterSlice]
  · rw [typeIIRealCharacterSlice, dif_neg hk]
    have hs := @typeII_smooth_determinant_character_sum E N M H Z k
      ⟨by simpa only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
        Int.natAbs_eq_zero] using hk⟩ η α aH W hW hM hrough hsmall hpos hmem
    have hr := congrArg Complex.re hs
    simpa only [Complex.re_sum, typeII_shift_complex_weight_re,
      typeIIRealCharacterAverage] using hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_off_diagonal_bounded (E N M H : Finset ℕ)
    (η : ℝ → ℝ → ℝ) (α aH : ℕ → ℂ) {Elo U W : ℝ} {B : ℕ}
    (hElo : 0 < Elo) (hE : ∀ e ∈ E, Elo ≤ (e : ℝ))
    (hMpos : ∀ m ∈ M, 0 < m) (hM : ∀ m ∈ M, (m : ℝ) ≤ U)
    (hB : U / (2 * Elo) ≤ B) (hBW : (B : ℝ) ≤ W) (hW : 2 ≤ W)
    (hrough : ∀ m ∈ M, α m ≠ 0 → ∀ p ∈ m.primeFactors, W < (p : ℝ))
    (hpos : ∀ e n, η e n ≠ 0 → 0 < e)
    (hmem : ∀ e n : ℕ, η e n ≠ 0 → e ∈ E ∧ n ∈ N) :
    typeIIOffDiagonalEnergy E N M H (fun e n => η e n) α aH =
      ∑ k ∈ Icc (-(B : ℤ)) B,
        (typeIIRealCharacterSlice (M.filter (fun m => α m ≠ 0)) H
          (Icc 0 ((M.filter (fun m => α m ≠ 0)).sup id * H.sup id)) k η α aH).re := by
  classical
  rw [typeII_off_diagonal_energy_eq_supported_determinant_sum E N M H
    (fun e n => η e n) α aH hElo hE hM hB hBW hrough,
    typeII_determinant_sum_slices]
  apply sum_congr rfl
  intro k hk
  apply typeII_smooth_character_slice_eq _ _ _ _ _ _ _ _ _ hW
  · intro m hm
    exact hMpos m (mem_filter.mp hm).1
  · intro m hm
    exact hrough m (mem_filter.mp hm).1 (mem_filter.mp hm).2
  · have hi : |k| ≤ (B : ℤ) := abs_le.mpr (mem_Icc.mp hk)
    rw [← Int.natCast_natAbs] at hi
    have hr : (k.natAbs : ℝ) ≤ B := by exact_mod_cast hi
    exact hr.trans hBW
  · exact hpos
  · exact hmem
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_majorant_off_diagonal_bounded (M H : Finset ℕ) (α aH : ℕ → ℂ)
    {L E V U W : ℝ} {B : ℕ} (hL : 0 < L) (hE : 0 < E) (hV : 0 < V)
    (hMpos : ∀ m ∈ M, 0 < m) (hM : ∀ m ∈ M, (m : ℝ) ≤ U)
    (hB : U / (2 * (E / (2 * L ^ 88))) ≤ B) (hBW : (B : ℝ) ≤ W) (hW : 2 ≤ W)
    (hrough : ∀ m ∈ M, α m ≠ 0 → ∀ p ∈ m.primeFactors, W < (p : ℝ)) :
    typeIIOffDiagonalEnergy (Icc ⌈E / (2 * L ^ 88)⌉₊ ⌊2 * E⌋₊)
      (Icc ⌈V / 2⌉₊ ⌊3 * V⌋₊) M H
      (fun e n => typeIIEMajorant (L ^ 88) ((e : ℝ) / E) *
        typeIINMajorant ((n : ℝ) / V)) α aH =
      ∑ k ∈ Icc (-(B : ℤ)) B,
        (typeIIRealCharacterSlice (M.filter (fun m => α m ≠ 0)) H
          (Icc 0 ((M.filter (fun m => α m ≠ 0)).sup id * H.sup id)) k
          (fun e n => typeIIEMajorant (L ^ 88) (e / E) * typeIINMajorant (n / V)) α aH).re := by
  have hlo : ∀ e ∈ Icc ⌈E / (2 * L ^ 88)⌉₊ ⌊2 * E⌋₊,
      E / (2 * L ^ 88) ≤ (e : ℝ) := by
    intro e he
    exact (Nat.le_ceil _).trans (by exact_mod_cast (mem_Icc.mp he).1)
  apply typeII_smooth_off_diagonal_bounded _ _ M H
    (fun e n => typeIIEMajorant (L ^ 88) (e / E) * typeIINMajorant (n / V)) α aH
    (by positivity) hlo hMpos hM hB hBW hW hrough
  · intro e n hne
    exact (typeII_majorant_real_support hL hE hV hne).1
  · exact typeII_majorant_integer_support hL hE hV
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_real_cross_equation {m m' h z k : ℝ}
    (hm : m ≠ 0) (hm' : m' ≠ 0) (hk : k ≠ 0) (hz : z = m' * h) :
    m * ((m' - m) * z / (k * m * m') + 1 / m) =
      2 * ((m' - m) / (2 * k)) * h + 1 := by
  rw [hz]
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_cross_scale_range {U V E P m m' e n h z : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hE : 0 < E) (hP : 0 < P)
    (hUV : 4 ≤ U * V) (hm : m ∈ Set.Icc U (2 * U))
    (hm' : m' ∈ Set.Icc U (2 * U))
    (he : e ∈ Set.Ioo (E / (2 * P)) (2 * E))
    (hn : n ∈ Set.Ioo (V / 2) (3 * V))
    (heq : m * n = 2 * e * h + 1) (hz : z = m' * h) :
    U ^ 2 * V / (16 * E) < z ∧ z < 12 * U ^ 2 * V * P / E := by
  have hm0 : 0 < m := hU.trans_le hm.1
  have he0 : 0 < e := lt_trans (by positivity) he.1
  have hmnlo : U * V / 2 < m * n := by
    calc
      U * V / 2 = U * (V / 2) := by ring
      _ ≤ m * (V / 2) := mul_le_mul_of_nonneg_right hm.1 (by positivity)
      _ < m * n := mul_lt_mul_of_pos_left hn.1 hm0
  have hmnhi : m * n < 6 * U * V := by
    calc
      m * n < m * (3 * V) := mul_lt_mul_of_pos_left hn.2 hm0
      _ ≤ (2 * U) * (3 * V) := mul_le_mul_of_nonneg_right hm.2 (by positivity)
      _ = 6 * U * V := by ring
  have hehpos : 0 < e * h := by nlinarith
  have hh : 0 < h := (mul_pos_iff_of_pos_left he0).mp hehpos
  have hlo : U * V / 16 < E * h := by
    have hbound := mul_lt_mul_of_pos_right he.2 hh
    nlinarith
  have hhi : E * h < 6 * U * V * P := by
    have helow : E < 2 * P * e := by
      have hh := (div_lt_iff₀ (by positivity : 0 < 2 * P)).mp he.1
      nlinarith
    have hbound := mul_lt_mul_of_pos_right helow hh
    have hproduct := mul_lt_mul_of_pos_right hmnhi hP
    nlinarith [heq]
  have hElow : U ^ 2 * V / 16 < E * z := by
    have ha := mul_lt_mul_of_pos_left hlo hU
    have hb := mul_le_mul_of_nonneg_right hm'.1 (mul_nonneg hE.le hh.le)
    rw [hz]
    nlinarith
  have hEhigh : E * z < 12 * U ^ 2 * V * P := by
    have ha := mul_lt_mul_of_pos_left hhi (by positivity : 0 < 2 * U)
    have hb := mul_le_mul_of_nonneg_right hm'.2 (mul_nonneg hE.le hh.le)
    rw [hz]
    nlinarith
  constructor
  · apply (div_lt_iff₀ (by positivity : 0 < 16 * E)).mpr
    nlinarith
  · apply (lt_div_iff₀ hE).mpr
    nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_majorant_cross_scale_range {y : TypeIIShiftIndex} {L U V E : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hV : 0 < V) (hE : 0 < E)
    (hUV : 4 ≤ U * V) (hk : y.1.1 ≠ 0)
    (hm : (y.2.1.1 : ℝ) ∈ Set.Icc U (2 * U))
    (hm' : (y.2.2.1 : ℝ) ∈ Set.Icc U (2 * U))
    (hz : y.1.2 = y.2.2.1 * y.2.1.2)
    (hne : typeIIEMajorant (L ^ 88) (typeIIRealE y / E) *
      typeIINMajorant (typeIIRealN y / V) ≠ 0) :
    U ^ 2 * V / (16 * E) < (y.1.2 : ℝ) ∧
      (y.1.2 : ℝ) < 12 * U ^ 2 * V * L ^ 88 / E := by
  obtain ⟨he, he', hn, hn'⟩ := typeII_majorant_real_box hL hE hV hne
  have hzr : (y.1.2 : ℝ) = (y.2.2.1 : ℝ) * y.2.1.2 := by exact_mod_cast hz
  have heq := typeII_real_cross_equation (k := (y.1.1 : ℝ)) (hU.trans_le hm.1).ne'
    (hU.trans_le hm'.1).ne' (by exact_mod_cast hk) hzr
  exact typeII_cross_scale_range hU hV hE (pow_pos hL _) hUV hm hm'
    ⟨he, he'⟩ ⟨hn, hn'⟩ heq hzr
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
section
variable
  (c L : ℝ)
  (r jStar : ℕ)
  (R T : ℝ)
  (take : Fin ((candidateQIndices c L).card*r) → Bool)
  (F : ℕ → ℕ → ℂ)
include c L r jStar R T take F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_separated_allocation_box_integrable  :
    Integrable (candidateSeparatedAllocationIntegrand c L r jStar R take F)
      (activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) T) := by
  have h := (integrable_finsetSum (s := (univ : Finset (∀ slot,
      candidateQSlotChoices c L r jStar slot))) (fun x hx =>
    (active_allocation_box_integrable (candidateAllocationRadius r) R T
      (fun i => Real.log (candidateAllocationValue c L r jStar x i))
      (fun i => c*L/2^(candidateAllocationOrder c L r i).1.val)
      (candidateAllocationActive c L r jStar) take).mul_const
        (F (candidateAllocatedFactor c L r jStar x take)
          (candidateRetainedFactor c L r jStar 1 x take)))).div_const
      (((r.factorial : ℝ)^(candidateQIndices c L).card : ℝ) : ℂ)
  exact h.congr (Filter.Eventually.of_forall
    (candidate_separated_allocation_integrand_eq c L r jStar R take F))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_slot_box_integral  :
    ((∑ x : ∀ slot, candidateQSlotChoices c L r jStar slot,
      (∫ ξ, activeAllocationFourierIntegrand (candidateAllocationRadius r) R
        (fun i => Real.log (candidateAllocationValue c L r jStar x i))
        (fun i => c*L/2^(candidateAllocationOrder c L r i).1.val)
        (candidateAllocationActive c L r jStar) take ξ
          ∂activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) T) *
      F (candidateAllocatedFactor c L r jStar x take)
        (candidateRetainedFactor c L r jStar 1 x take)) /
      (((r.factorial : ℝ)^(candidateQIndices c L).card : ℝ) : ℂ)) =
      ∫ ξ, candidateSeparatedAllocationIntegrand c L r jStar R take F ξ
        ∂activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) T := by
  symm
  calc
    _ = ∫ ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ,
      (∑ x : ∀ slot, candidateQSlotChoices c L r jStar slot,
        activeAllocationFourierIntegrand (candidateAllocationRadius r) R
          (fun i => Real.log (candidateAllocationValue c L r jStar x i))
          (fun i => c*L/2^(candidateAllocationOrder c L r i).1.val)
          (candidateAllocationActive c L r jStar) take ξ *
        F (candidateAllocatedFactor c L r jStar x take)
          (candidateRetainedFactor c L r jStar 1 x take)) /
        (((r.factorial : ℝ)^(candidateQIndices c L).card : ℝ) : ℂ)
        ∂activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) T :=
      integral_congr_ae (Filter.Eventually.of_forall (fun ξ =>
        (candidate_separated_allocation_integrand_eq c L r jStar R take F ξ).symm))
    _ = _ := by
      rw [integral_div, integral_finsetSum]
      · simp only [integral_mul_const]
      · intro x hx
        exact (active_allocation_box_integrable _ _ _ _ _ _ _).mul_const _
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_retained_box_integral {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ) (r jStar : ℕ) (R T : ℝ) (S : Finset ℕ)
      (take : Fin ((candidateQIndices c L).card*r) → Bool),
      (∀ p ∈ S, p ∈ Nat.factoredNumbers
        ((candidatePIndices c L).biUnion (candidatePBand (c*L)))) →
      ∀ F : ℕ → ℕ → ℂ,
      Integrable (candidateRetainedAllocationIntegrand c L q r jStar R S take F)
        (activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) T) ∧
      (∑ p ∈ S, (candidatePWeight c L q p : ℂ) *
        ((∑ x : ∀ slot, candidateQSlotChoices c L r jStar slot,
          (∫ ξ, activeAllocationFourierIntegrand (candidateAllocationRadius r) R
            (fun i => Real.log (candidateAllocationValue c L r jStar x i))
            (fun i => c*L/2^(candidateAllocationOrder c L r i).1.val)
            (candidateAllocationActive c L r jStar) take ξ
              ∂activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) T) *
          F (candidateAllocatedFactor c L r jStar x take)
            (candidateRetainedFactor c L r jStar p x take)) /
          (((r.factorial : ℝ)^(candidateQIndices c L).card : ℝ) : ℂ))) =
        ∫ ξ, candidateRetainedAllocationIntegrand c L q r jStar R S take F ξ
          ∂activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) T := by
  filter_upwards [eventually_candidate_retained_allocation_integrand_eq hc] with L heq
  intro q r jStar R T S take hS F
  have hint : Integrable (candidateFullPAllocationIntegrand c L q r jStar R S take F)
      (activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) T) := by
    apply integrable_finsetSum
    intro p hp
    exact (candidate_separated_allocation_box_integrable c L r jStar R T take
      (fun e n => F e (p*n))).const_mul _
  refine ⟨hint.congr (Filter.Eventually.of_forall (heq q r jStar R S take hS F)), ?_⟩
  calc
    _ = ∫ ξ, candidateFullPAllocationIntegrand c L q r jStar R S take F ξ
        ∂activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) T := by
      unfold candidateFullPAllocationIntegrand
      rw [integral_finsetSum]
      · apply sum_congr rfl
        intro p hp
        rw [integral_const_mul]
        congr 1
        simp_rw [candidate_retained_factor_eq_mul_one c L r jStar p]
        exact candidate_slot_box_integral c L r jStar R T take (fun e n => F e (p*n))
      · intro p hp
        exact (candidate_separated_allocation_box_integrable c L r jStar R T take
          (fun e n => F e (p*n))).const_mul _
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (heq q r jStar R S take hS F))
end Bounty
end
section
open Finset Filter MeasureTheory Real
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, DecidableEq (P g)]
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) x → ℂ)
  (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ) (steps : List (Option (J ⊕ K)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_ledger_forest_expansion {Ω : Type*}
    (hedge : ∀ k H x e, edgePhase k H x e =
      (if FullMixedLocalBirthAvoids (J := J) n S B A Δ D H (some (.inr k)) x e ∧
          FullMixedLocalBirthDistinct (J := J) n S B A Δ D (some (.inr k)) x e then 1 else 0) *
        edgePhase k (fun _ => ∅) x e)
    (paths : Finset Ω)
    (x : Ω → ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : ∀ a, FullPermutationMixedPath n S B A Δ D steps (x a))
    (hx : ∀ a ∈ paths, FullActiveInjective (x a))
    (hcover : ∀ a ∈ paths, FullMixedLedgerCovers n B (fullActiveInitialLedger (x a), x a))
    (F : Ω → ℂ) (encode : ((g : Fin N) × P g) → ℤ) (hencode : Function.Injective encode) :
    (∑ a ∈ paths, F a *
      (finiteEventPathWeight (FullPermutationMixedEvent n S B A Δ D)
        (fullPermutationMixedEventTarget n S B A Δ D)
        (fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V) steps (x a) (p a) : ℂ) *
      fullMixedLedgerInducedPhase n S B A Δ D steps fullActiveInitialLedger
        (finiteEventLocalPhase
          (fun tag (s : FullMixedLedgerState n (M := M) B) =>
            FullPermutationMixedEvent n S B A Δ D tag s.2)
          (fullMixedLedgerTarget n S B A Δ D) (fullMixedLedgerPhase n S B A Δ D edgePhase) steps) (x a) (p a)) =
    ∑ code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)),
      (-1 : ℂ) ^ birthForestRank code * birthForestPathSum paths
        (fun a => F a * fullMixedCommonResidualWeight n S B A Δ D edgePhase ω μ q ρ V steps (x a) (p a))
        (fun a => fullMixedCommonIndexedPerformed n S B A Δ D steps (x a) (p a))
        (fun a => fullMixedCommonIndexedValue n S B A Δ D steps encode (x a) (p a)) code := by
  rw [← full_mixed_common_path_forest_expansion n S B A Δ D steps paths x p hx encode hencode
    (fun a => F a * fullMixedCommonResidualWeight n S B A Δ D edgePhase ω μ q ρ V steps (x a) (p a))]
  apply sum_congr rfl
  intro a ha
  rw [mul_assoc, full_mixed_physical_weighted_phase_factor n S B A Δ D edgePhase hedge
    ω μ q ρ V steps fullActiveInitialLedger (x a) (p a) (hcover a ha)]
  unfold fullMixedCommonResidualWeight
  ring
end Full
end Bounty
end
section
open Finset Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] (n : (g : Fin N) → P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : Fin N → ℕ} (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) x → ℂ)
  (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ) (steps : List (Option (J ⊕ K)))
end Full
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {S G : Type*} [Fintype S] [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedCleanPrefixPhase
    (C : G → Finset (Fin J)) (ζ θ : ℝ) (k : ℤ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (a : PhysicalAuxLabels P C) (d : PhysicalSharedLists Ps J)
    (x : CleanFullMemoryState P J ell B) (_r : PhysicalResidues Ps)
    (e : PhysicalSmallBigFullEvent (fun g (p : P g) => p.val)
      (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
      (fun d c => physicalMixedEdgeDelta C k d c a)
      (fun d c => physicalMixedEdgeD C d c a) d x) : ℂ :=
  let source := (cleanFullMemoryEquiv P J ell B
    ((fullActivePermutation (cleanPhysicalSlotChange C)).symm x)).2.2.1
  let Sp := fun g => physicalFullSharedIndices (ell := ell) (C g)
  let cp := (productActiveMemorySplit Sp B x).1
  let sp := (productActiveMemorySplit Sp B x).2
  let fresh := physicalCleanFreshEquiv (fun g => ↥(P g)) C (fun g =>
    (unrestrictedJointEventTarget (fun g (p : P g) => p.val)
      (physicalMixedEdgeDelta C k d cp a) (physicalMixedEdgeD C d cp a)
      (fun g => (Sp g)ᶜ.card) B sp e.2 g).1)
  let target := repeatedBigFill C source (cleanFullFreshEquiv P C fresh)
  if repeatedBigAuxAvoids C a source ∧ repeatedBigAuxAvoids C a target then
    K source target a * physicalPhase ζ (physicalMixedSharedD C d cp a) *
      physicalReturnPhase θ (physicalMixedBigStep C k cp a * (physicalSharedProduct d : ℕ))
  else 0
variable [∀ g (p : P g), NeZero p.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_clean_aux_sum_eq_action
    (initial : ∀ g, Finset (P g)) (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : G → Finset (Fin J)) (ζ θ ρ : ℝ) (k : ℤ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (d : PhysicalSharedLists Ps J)
    (f : CleanFullMemoryState P J ell B → PhysicalResidues Ps → ℂ)
    (x : CleanFullMemoryState P J ell B) (r : PhysicalResidues Ps) :
    (∑ a : PhysicalAuxLabels P C, (physicalAuxMass V C a : ℂ) *
      fullActiveExternalCoefficientAction (fun g (p : P g) => p.val)
        (fun g => physicalFullSharedIndices (ell := ell) (C g)) B (fun _ => Unit)
        (fun c _ => physicalMixedEdgeDelta C k d c a)
        (fun c _ => physicalMixedEdgeD C d c a) (fun _ _ => 1)
        (fun g => tiltedPhysicalBirthLaw V g (b g)) ρ V
        (fun c _ => physicalResidueTranslationEquiv (P := Ps)
          (physicalMixedBigStep C k c a * (physicalSharedProduct d : ℕ)))
        (physicalSmallBigCleanInitialPhase (fun g (p : P g) => p.val)
          (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
          (fun d c => physicalMixedEdgeDelta C k d c a)
          (fun d c => physicalMixedEdgeD C d c a) initial
          (physicalMixedCleanPrefixPhase C ζ θ k K a) d) f x r) =
      physicalMixedCleanInitialAction initial V b C ζ θ ρ k K d f x r := by
  unfold physicalMixedCleanInitialAction fullActiveExternalCoefficientAction
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_unique, mul_sum]
  apply sum_congr
  · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
  · intro e _
    simp only [fullActiveEdgeEventWeight, one_mul, Complex.ofReal_mul,
      physicalSmallBigCleanInitialPhase, physicalMixedCleanPrefixPhase,
      fullActiveEdgeEventTarget, physicalResidueTranslationEquiv, Equiv.coe_fn_mk]
    split_ifs <;> ring
end
end Bounty
end
section
open Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_diagonal_scalar_saving {L K U V aE aN aM aH D : ℝ}
    (hL : 2 ≤ L) (hK : 2*aE+2*aN+2*aM+2*aH+17+D ≤ K) :
    (2*(U*L^(-K))*V*(L^aE)^2*(L^aN)^2) *
      ((L^aM)^2*(L^aH)^2*((U*V)*L^(16 : ℝ))) ≤ (U*V)^2*L^(-D) := by
  have hL0 : 0 < L := by linarith
  let s : ℝ := -K+aE*2+aN*2+aM*2+aH*2+16
  have heq : (2*(U*L^(-K))*V*(L^aE)^2*(L^aN)^2) *
      ((L^aM)^2*(L^aH)^2*((U*V)*L^(16 : ℝ))) = 2*(U*V)^2*L^s := by
    dsimp [s]
    have hs (a : ℝ) : L^(a*2) = (L^a)^2 := by
      simpa only [Nat.cast_ofNat] using rpow_mul_natCast hL0.le a 2
    simp only [rpow_add hL0, hs]
    ring
  rw [heq]
  calc
    _ ≤ L*(U*V)^2*L^s := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hL (sq_nonneg _)) (rpow_nonneg hL0.le _)
    _ = (U*V)^2*L^(1+s) := by rw [rpow_add hL0 1 s, rpow_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [s]; linarith)) (sq_nonneg _)
end Bounty
end
section
open Finset Filter MeasureTheory Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_original_finite_mellin_reduction {c b q : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hq0 : 0 ≤ q) (hq1 : q < 1) (R : ℝ) (hR : 1 ≤ R) {r : ℕ} (hr : 6 ≤ r) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∀ A D : ℝ,
      ∃ B : ℝ, 1 ≤ B ∧ ∃ K : ℝ, 0 < K ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (E : ℝ) (S : Finset ℕ) (F : ℕ → ℕ → ℂ),
        (∀ u ∈ S, 0 < u ∧ (u : ℝ) ≤ R*exp L) →
        arithmeticProductWindow 1 (exp L) ⊆ S →
        1 ≤ E → log E ≤ (1-b)*L →
        (∀ u, ∀ m ∈ (2*u+1).divisors, ‖F u m‖ ≤ L^A) →
        (∀ u ∈ arithmeticProductWindow 1 (exp L), ∀ m ∈ (2*u+1).divisors,
          ¬(∀ p ∈ m.primeFactors, exp (sqrt L) ≤ (p : ℝ)) → F u m = 0) →
        Integrable (candidateFiniteMellinIntegrand c L q r jStar E B S F) ∧
        ‖(∑ u ∈ arithmeticProductWindow 1 (exp L),
            (candidateCoefficient c L q r jStar u : ℂ)*∑ m ∈ (2*u+1).divisors, F u m) -
          (∫ ξ in {ξ : ℝ | ‖ξ‖ ≤ L^K},
            candidateFiniteMellinIntegrand c L q r jStar E B S F ξ)‖ ≤ exp L*L^(-D) := by
  obtain ⟨J,hJ⟩ := exists_candidate_original_box_reduction hc hb hq0 hq1 hr
  refine ⟨J,fun jStar hj A D => ?_⟩
  have hr0 : 0 < r := by omega
  obtain ⟨B,hB,hsmooth⟩ := exists_candidate_actual_window_smoothing_error_bound
    hc hr0 hq0 hq1 A (D+1)
  obtain ⟨K,hK,htrunc⟩ := exists_candidate_finite_smooth_mellin_bound
    hc hr0 hq0 hq1 R hR B (by linarith) A (D+1)
  refine ⟨B,hB,K,hK,?_⟩
  filter_upwards [hJ jStar hj A (D+1), hsmooth, htrunc,
    eventually_ge_atTop (3 : ℝ)] with L hboxL hsL htL hL
  intro E S F hS hSW hE hlogE hF hsupp
  have hL0 : 0 < L := by linarith
  let Fψ : ℕ → ℕ → ℂ := fun u m =>
    (typeIIWindowSmooth (L^(-B)) ((u : ℝ)/exp L) : ℂ)*F u m
  have hψF : ∀ u ∈ arithmeticProductWindow 1 (exp L),
      ∀ m ∈ (2*u+1).divisors, ‖Fψ u m‖ ≤ L^A := by
    intro u hu m hm
    dsimp only [Fψ]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (typeII_window_smooth_bounds _ _).1]
    exact (mul_le_mul_of_nonneg_right (typeII_window_smooth_bounds _ _).2
      (norm_nonneg _)).trans (by simpa only [one_mul] using hF u m hm)
  have hψsupp : ∀ u ∈ arithmeticProductWindow 1 (exp L), ∀ m ∈ (2*u+1).divisors,
      ¬(∀ p ∈ m.primeFactors, exp (sqrt L) ≤ (p : ℝ)) → Fψ u m = 0 := by
    intro u hu m hm hp
    simp only [Fψ, hsupp u hu m hm hp, mul_zero]
  have hs := hsL jStar (S) F hSW hF
  have ha := hboxL E Fψ hE hlogE hψF hψsupp
  change ‖(∑ u ∈ arithmeticProductWindow 1 (exp L),
      (candidateCoefficient c L q r jStar u : ℂ) *
        ∑ m ∈ (2*u+1).divisors,
          (typeIIWindowSmooth (L^(-B)) ((u : ℝ)/exp L) : ℂ)*F u m) -
    (∑ u ∈ arithmeticProductWindow 1 (exp L),
      candidateBoxRangeCoefficient c L q r jStar E L u *
        ∑ m ∈ (2*u+1).divisors,
          (typeIIWindowSmooth (L^(-B)) ((u : ℝ)/exp L) : ℂ)*F u m)‖ ≤ _ at ha
  rw [← typeII_finite_smooth_divisor_sum_restrict hL0 S hSW, ← typeII_finite_smooth_divisor_sum_restrict hL0 S hSW] at ha
  have ht := htL jStar E S F hS (fun u hu m hm => hF u m hm)
  refine ⟨candidate_finite_mellin_integrable c L q r jStar E B S F (fun u hu => (hS u hu).1), ?_⟩
  let s₁ : ℂ := ∑ u ∈ S,
    (candidateCoefficient c L q r jStar u : ℂ) *
      (typeIIWindowSmooth (L^(-B)) ((u : ℝ)/exp L) : ℂ) *
        ∑ m ∈ (2*u+1).divisors, F u m
  let s₂ : ℂ := ∑ u ∈ S,
    candidateBoxRangeCoefficient c L q r jStar E L u *
      (typeIIWindowSmooth (L^(-B)) ((u : ℝ)/exp L) : ℂ) *
        ∑ m ∈ (2*u+1).divisors, F u m
  calc
    _ ≤ ‖(∑ u ∈ arithmeticProductWindow 1 (exp L),
          (candidateCoefficient c L q r jStar u : ℂ)*∑ m ∈ (2*u+1).divisors, F u m)-s₁‖ +
        ‖s₁-(∫ ξ in {ξ : ℝ | ‖ξ‖ ≤ L^K},
          candidateFiniteMellinIntegrand c L q r jStar E B S F ξ)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ s₁ _
    _ ≤ exp L*L^(-(D+1)) + (‖s₁-s₂‖ +
        ‖s₂-(∫ ξ in {ξ : ℝ | ‖ξ‖ ≤ L^K},
          candidateFiniteMellinIntegrand c L q r jStar E B S F ξ)‖) :=
      (add_le_add) hs (norm_sub_le_norm_sub_add_norm_sub _ s₂ _)
    _ ≤ exp L*L^(-(D+1)) + (exp L*L^(-(D+1)) + exp L*L^(-(D+1))) :=
      (add_le_add) le_rfl (add_le_add ha ht)
    _ = 3*(exp L*L^(-(D+1))) := by ring
    _ ≤ L*(exp L*L^(-(D+1))) := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = exp L*(L^(1:ℝ)*L^(-(D+1))) := by rw [rpow_one]; ring
    _ = exp L*L^(-D) := by rw [← rpow_add hL0]; congr 2; ring
end Bounty
end
section
namespace Bounty
section Index
variable {J K : Type*} {N : ℕ} (M : Fin N → ℕ) (B : ℕ)
  (steps : List (Option (J ⊕ K))) (u : Fin steps.length)
  (i : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_index_stage_succ_iff :
    fullMixedCommonIndexStage M B steps i = u.succ ↔
      ∃ a, fullMixedCommonBirthOrder M B steps i = .inr ⟨u, a⟩ := by
  unfold fullMixedCommonIndexStage
  cases h : fullMixedCommonBirthOrder M B steps i with
  | inl a =>
    constructor
    · intro he
      exact ((Fin.succ_ne_zero u) he.symm).elim
    · rintro ⟨b, hb⟩
      cases hb
  | inr a =>
    rcases a with ⟨v, a⟩
    constructor
    · intro hv
      have hv' : v = u := Fin.succ_injective _ hv
      subst v
      exact ⟨a, rfl⟩
    · rintro ⟨b, hb⟩
      have hv : v = u := congrArg Sigma.fst (Sum.inr.inj hb)
      subst v
      rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_history_owner_ne
    (h : fullMixedCommonIndexStage M B steps i ≠ u.succ) :
    fullMixedCommonOwner M B steps (fullMixedCommonBirthOrder M B steps i) ≠ some u := by
  intro he
  apply h
  unfold fullMixedCommonIndexStage
  cases ha : fullMixedCommonBirthOrder M B steps i with
  | inl a => simp [ha, fullMixedCommonOwner] at he
  | inr a =>
    have hv : a.1 = u := by simpa only [ha, fullMixedCommonOwner, Option.some.injEq] using he
    exact congrArg Fin.succ hv
end Index
section Local
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length)
    (tag : Option (J ⊕ K)) (htag : steps.get u = tag)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D tag s)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_tagged_history_write_here (a : FullMixedLocalBirthAddress S B tag) :
    fullMixedCommonHistoryWrite n S B A Δ D steps u s
      (fullMixedTaggedOwnerEvent n S B A Δ D steps u tag htag s e) history
      (fullMixedCommonOldIndexEmbedding S B steps (fullMixedTaggedOccurrenceEmbedding S B steps u tag htag a)) =
      fullMixedEventBirthLabel n S B A Δ D tag s e a := by
  subst tag
  change fullMixedCommonHistoryWrite n S B A Δ D steps u s e history
    ((fullMixedCommonBirthOrder M B steps).symm (.inr (fullMixedCommonStepEmbedding S B steps
      (fullMixedBirthOrder S B steps ((fullMixedBirthOrder S B steps).symm ⟨u, a⟩))))) = _
  rw [Equiv.apply_symm_apply]
  exact (full_mixed_common_history_write_here n S B A Δ D steps u s e history
    (fullMixedCommonLocalEmbedding S B (steps.get u) a)).trans
      (full_mixed_common_event_label_embed n S B A Δ D (steps.get u) s e a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_tagged_history_write_coverage
    (i : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) :
    ((fullMixedCommonHistoryWrite n S B A Δ D steps u s
      (fullMixedTaggedOwnerEvent n S B A Δ D steps u tag htag s e) history i).isSome = true ∧
      fullMixedCommonIndexStage M B steps i = u.succ) ↔
    ∃ c : FullMixedEventBirthCoordinate n S B A Δ D tag s e,
      fullMixedCommonOldIndexEmbedding S B steps (fullMixedTaggedOccurrenceEmbedding S B steps u tag htag
        (fullMixedBirthCoordinateEquiv n S B A Δ D tag s e c).val) = i := by
  constructor
  · rintro ⟨hi, hu⟩
    subst tag
    obtain ⟨a, ha⟩ := (full_mixed_common_index_stage_succ_iff M B steps u i).mp hu
    have hi' : i = (fullMixedCommonBirthOrder M B steps).symm (.inr ⟨u, a⟩) := by
      rw [← ha, Equiv.symm_apply_apply]
    rw [hi', full_mixed_common_history_write_here] at hi
    have hp : fullMixedCommonEventBirthPerformed n S B A Δ D (steps.get u) s e a :=
      (full_mixed_common_event_label_present n S B A Δ D (steps.get u) s e a).mpr hi
    obtain ⟨b, hb, hp⟩ := (full_mixed_common_event_performed_iff n S B A Δ D (steps.get u) s e a).mp hp
    refine ⟨(fullMixedBirthCoordinateEquiv n S B A Δ D (steps.get u) s e).symm ⟨b, hp⟩, ?_⟩
    rw [Equiv.apply_symm_apply]
    apply (fullMixedCommonBirthOrder M B steps).injective
    rw [full_mixed_common_old_index_address, ha]
    change Sum.inr (fullMixedCommonStepEmbedding S B steps
      (fullMixedBirthOrder S B steps ((fullMixedBirthOrder S B steps).symm ⟨u, b⟩))) = _
    rw [Equiv.apply_symm_apply]
    exact congrArg (fun a => Sum.inr (⟨u, a⟩ : FullMixedCommonStepAddress M B steps)) hb
  · rintro ⟨c, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [full_mixed_common_tagged_history_write_here]
      simp only [fullMixedEventBirthLabel, Option.isSome_map]
      exact (fullMixedBirthCoordinateEquiv n S B A Δ D tag s e c).property
    · rw [full_mixed_common_old_index_stage, full_mixed_tagged_occurrence_owner]
end Local
end Bounty
end
section
open Filter Finset Set MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_dyadic_family_mean_energy {c C k : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ L : ℝ in atTop, ∀ (K : ℕ) (lo hi : Fin K → ℕ)
      (w : Fin K → ℕ → ℂ) (U : Fin K → ℝ) (R : ℝ),
      (K : ℝ) ≤ L ^ k → 0 ≤ R →
      (∀ j, 1 ≤ U j ∧ R ≤ U j ∧ Real.log (U j) ≤ c * L ∧
        U j ≤ (lo j : ℝ) ∧ (hi j : ℝ) ≤ 2 * U j ∧
        (∑ n ∈ Finset.Icc (lo j) (hi j), ‖w j n‖ ^ 2) ≤ L ^ C / U j) →
      (∫ t in Set.Icc (-R) R,
        ‖∑ j : Fin K, ∑ n ∈ Finset.Icc (lo j) (hi j), w j n *
          Complex.exp ((Real.log (n : ℝ) * t : ℝ) * Complex.I)‖ ^ 2) ≤ L ^ (C + 2 + 2 * k) := by
  filter_upwards [eventually_dyadic_polynomial_mean_square_power (C := C) hc,
    eventually_gt_atTop (0 : ℝ)] with L hmean hL
  intro K lo hi w U R hcard hR hdata
  apply finite_sum_integral_energy_power Finset.univ _ (by intro j; fun_prop)
    measurableSet_Icc (by exact fun _ ht => ht) hL
  · simpa only [Finset.card_univ, Fintype.card_fin] using hcard
  · intro j _
    obtain ⟨hU, hRU, hlog, hlo, hhi, henergy⟩ := hdata j
    apply hmean (Finset.Icc (lo j) (hi j)) (w j) (U j) R hU hR hRU hlog _ henergy
    intro n hn
    obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hn
    exact ⟨hlo.trans (Nat.cast_le.mpr hnlo), (Nat.cast_le.mpr hnhi).trans hhi⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_exceptional_dyadic_family_energy
    {a beta c A B d C k : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hbeta : beta < 1) (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hB : 1 ≤ B) (hd : 0 < d) :
    ∀ᶠ L : ℝ in atTop, ∀ (s : Finset ℕ), (∀ p ∈ s, Nat.Prime p) →
      ∀ (coeff : s → ℂ) (Y P R : ℝ),
      1 ≤ Y → d * L ≤ Real.log Y → Real.log Y ≤ c * L →
      Real.exp (L ^ a) / 2 ≤ P → P ≤ Real.exp (L ^ beta) →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) →
      (∀ p : s, ‖coeff p‖ ≤ B) →
      ∀ (K : ℕ) (lo hi : Fin K → ℕ) (w : Fin K → ℕ → ℂ) (U : Fin K → ℝ),
      (K : ℝ) ≤ L ^ k →
      (∀ j, Y ^ (3 / 5 : ℝ) ≤ U j ∧ U j ≤ (lo j : ℝ) ∧ (hi j : ℝ) ≤ 2 * U j ∧
        (∑ n ∈ Finset.Icc (lo j) (hi j), ‖w j n‖ ^ 2) ≤ L ^ C / U j) →
      (∫ t in primeExceptionalTimes s coeff (L ^ (-A)) R,
        ‖∑ j : Fin K, ∑ n ∈ Finset.Icc (lo j) (hi j), w j n *
          Complex.exp ((Real.log (n : ℝ) * t : ℝ) * Complex.I)‖ ^ 2) ≤ L ^ (C + 2 + 2 * k) := by
  filter_upwards [eventually_prime_exceptional_residual_energy (C := C)
    ha ha1 hbeta hc hA hB hd, eventually_gt_atTop (0 : ℝ)] with L hsparse hL
  intro s hs coeff Y P R hY hlo hhi hPlo hPhi hR hRY hband hcoeff K lo hi w U hcard hdata
  refine finite_sum_integral_energy_power Finset.univ _ (by intro j; fun_prop)
    (prime_exceptional_times_measurable s coeff (L ^ (-A)) R) (R := R) ?_ hL ?_ ?_
  · intro t ht
    exact abs_le.mp ht.1
  · simpa only [Finset.card_univ, Fintype.card_fin] using hcard
  · intro j _
    obtain ⟨hU, hlow, hhigh, henergy⟩ := hdata j
    exact hsparse s hs coeff Y P R (U j) hY hlo hhi hPlo hPhi hR hRY hband hcoeff
      hU (lo j) (hi j) (w j) hlow hhigh henergy
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rough_logarithmic_sieve_bound (τ : ℝ) (hτ : 0 < τ) :
    ∃ δ C K N0 : ℝ, 0 < δ ∧ 0 < C ∧ 0 < K ∧ 1 ≤ N0 ∧
      ∀ (z : ℝ) (h : ℕ), 1 < z → 1 ≤ h → Even h →
      ∀ (Y x u : ℝ) (a b q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      a ≤ b → Y ≤ (a : ℝ)+1 → (b : ℝ) ≤ 2*Y →
      N0 ≤ Y/(z^(4*(h : ℝ)+2)*(q : ℝ)) →
      1 ≤ x → x^(τ/2) ≤ Y/(z^(4*(h : ℝ)+2)*(q : ℝ)) →
      u ≠ 0 → |u| ≤ x^2 →
      ‖∑ n ∈ (Ioc a b).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, z < (p : ℝ)),
        χ (n : ZMod q)*Complex.exp (((u*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)‖ ≤
        K*(2*Y*Real.exp (-(h : ℝ))+z^(4*(h : ℝ)+2))+
          Y*(C*(1/|u|+(Y/(z^(4*(h : ℝ)+2)*(q : ℝ)))^(-δ)))*(K*Real.log (2*z)) := by
  obtain ⟨δ,C,N0,hδ,hC,hN0,hdiv⟩ := exists_divisor_character_logarithmic_bound τ hτ
  obtain ⟨K,hK,hweights⟩ := exists_rough_integer_polynomial
  refine ⟨δ,C,K,N0,hδ,hC,hK,hN0,?_⟩
  intro z h hz hh heven Y x u a b q hqInst χ hab hYa hbY hN hx hxN hu hux
  obtain ⟨lam,habs,hsupport,hpoint,hmass,hover⟩ := hweights hz h hh heven
  have hz0 : 0 < z := lt_trans zero_lt_one hz
  have hqR : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlevel : 0 < z^(4*(h : ℝ)+2) := Real.rpow_pos_of_pos hz0 _
  have hNpos : 0 < Y/(z^(4*(h : ℝ)+2)*(q : ℝ)) :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hN0) hN
  have hY : 0 < Y := (div_pos_iff.mp hNpos).resolve_right (by
    intro ht
    exact (not_lt_of_ge (mul_pos hlevel hqR).le) ht.2) |>.1
  have hfinite : Summable (fun d : ℕ => |lam d|/(d : ℝ)) := by
    apply summable_of_ne_finset_zero (s := Icc 1 ⌊z^(4*(h : ℝ)+2)⌋₊)
    intro d hd
    have hl : lam d = 0 := by
      by_contra hn
      exact hd (mem_Icc.mpr ⟨(hsupport d hn).1, Nat.le_floor (hsupport d hn).2.1⟩)
    simp only [hl,abs_zero,zero_div]
  have hm : (∑ d ∈ Icc 1 b, |lam d|/(d : ℝ)) ≤ K*Real.log (2*z) :=
    (hfinite.sum_le_tsum (Icc 1 b) (fun d hd => by positivity)).trans hmass
  have ho := (hover (a : ℝ) (b : ℝ) (Nat.cast_nonneg _) (Nat.cast_le.mpr hab)).2
  simp only [Nat.floor_natCast,roughBand] at ho
  apply rough_interval_oscillation_of_divisor_sums a b lam _ hY.le
    (show 0 ≤ C*(1/|u|+(Y/(z^(4*(h : ℝ)+2)*(q : ℝ)))^(-δ)) by positivity)
    (fun n hn => (hpoint n hn).2)
  · intro n hn
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact χ.norm_le_one _
  · apply ho.trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
    linarith
  · exact hm
  · intro d hd hne
    have hdpos := (hsupport d hne).1
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hdpos
    have hscale : Y/(z^(4*(h : ℝ)+2)*(q : ℝ)) ≤ Y/((d : ℝ)*(q : ℝ)) := by
      apply div_le_div_of_nonneg_left hY.le (mul_pos hdR hqR)
      exact mul_le_mul_of_nonneg_right (hsupport d hne).2.1 hqR.le
    have hb := hdiv Y x u a b d q χ hdpos hYa hbY (hN.trans hscale)
      hx (hxN.trans hscale) hu hux
    have hp := Real.rpow_le_rpow_of_nonpos hNpos hscale (neg_nonpos.mpr hδ.le)
    calc
      _ ≤ C*(Y/(d : ℝ))*(1/|u|+(Y/((d : ℝ)*(q : ℝ)))^(-δ)) := hb
      _ ≤ C*(Y/(d : ℝ))*(1/|u|+(Y/(z^(4*(h : ℝ)+2)*(q : ℝ)))^(-δ)) := by
        gcongr
      _ = _ := by ring
end Bounty
end
section
open Finset Classical
namespace Bounty
section Phase
variable {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
  (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
  (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h : ℝ)
  (kept : Finset (RepeatedBigFlatIndex G J ell) → Finset ℤ)
  (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
  (L R : PhysicalMarkLists P J ell)
  (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i))
end Phase
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_avoidance_from_draw {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) (aux : PhysicalAuxLabels P C)
    (hprime : ∀ g p, p ∈ P g → p.Prime) {w z : ℕ} (hw : 0 < w) (hz : 0 < z)
    (havoid : ∀ g j, physicalSharedAux C L g j ∉ physicalSharedForbidden C aux g w z) :
    ∀ p ∈ physicalSharedPrimes C L,
      ¬(p.2.val : ℤ) ∣ (w : ℤ) ∧ ¬(p.2.val : ℤ) ∣ (z : ℤ) := by
  intro p hp
  obtain ⟨s, hs, he⟩ := (mem_physical_shared_primes C L p).mp hp
  obtain ⟨j, hj, rfl⟩ := (physical_mem_shared_slots_iff (C p.1) s).mp hs
  let a : ↥(univ \ C p.1) := ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj⟩⟩
  have hn : ¬((physicalSharedAux C L p.1 a).val ∣ w ∨
      (physicalSharedAux C L p.1 a).val ∣ z ∨ ∃ i, aux p.1 i = physicalSharedAux C L p.1 a) := by
    intro h
    exact havoid p.1 a ((physical_mem_shared_forbidden_iff C aux p.1
      (hprime p.1) hw hz (physicalSharedAux C L p.1 a)).mpr h)
  constructor
  · intro hd
    apply hn
    left
    change (L p.1 (Sum.inl j)).val ∣ w
    rw [he]
    exact_mod_cast hd
  · intro hd
    apply hn
    right
    left
    change (L p.1 (Sum.inl j)).val ∣ z
    rw [he]
    exact_mod_cast hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_vertex_pair_of_draw_avoids {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (L R : PhysicalMarkLists P J ell) (aux : PhysicalAuxLabels P C)
    (hshared : physicalSharedCompatible C L R)
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (q : ℝ) {w z : ℕ} (hw : 0 < w) (hz : 0 < z)
    (havoid : ∀ g j, physicalSharedAux C L g j ∉ physicalSharedForbidden C aux g w z) :
    physicalVertexWeight L q ((physicalSharedFactor C L : ℤ) * (w : ℤ)) *
      physicalVertexWeight R q ((physicalSharedFactor C L : ℤ) * (z : ℤ)) =
        physicalUnsharedVertex C L q (w : ℤ) * physicalUnsharedVertex C R q (z : ℤ) := by
  have ha := physical_shared_avoidance_from_draw C L aux hprime hw hz havoid
  have he := physical_shared_vertex_pair_removal C L R hshared hprime hdis q (w : ℤ) (z : ℤ)
  rw [physical_shared_overlap_eq_one C L q (w : ℤ) (fun p hp => (ha p hp).1),
    physical_shared_overlap_eq_one C L q (z : ℤ) (fun p hp => (ha p hp).2), one_mul, mul_one] at he
  exact he
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_unshared_prime_coefficient_norm_le
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (Q : ℕ) (h ξ : ℝ) (hξ : 0 < ξ)
    (u v : GroupMarkedLists P (fun g => ell + (repeatedBigAuxCut A B g).card))
    (aux : PhysicalAuxLabels P (repeatedBigAuxCut A B)) :
    ‖physicalUnsharedPrimeCoefficient P V A B hU hAB Q h
      (primeProductRetainedCells (fun i : A => P i.val.1) (fun i => V i.val.1) h ξ)
      (primeProductRetainedCells (fun i : B => P i.val.1) (fun i => V i.val.1) h ξ)
      u v aux‖ ≤ ((Q * Q : ℕ) / ξ) ^ 2 := by
  unfold physicalUnsharedPrimeCoefficient
  rw [norm_mul, pow_two]
  apply mul_le_mul
    (prime_ideal_kernel_norm_le _ _ Q h _ hξ
      (fun _ hd => prime_product_retained_cell_mass _ _ h ξ hd) _ _)
    (prime_ideal_kernel_norm_le _ _ Q h _ hξ
      (fun _ hd => prime_product_retained_cell_mass _ _ h ξ hd) _ _)
    (norm_nonneg _)
  positivity
section Pattern
variable {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
  (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
  (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ) (hξ : 0 < ξ)
  (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
  (u v : GroupMarkedLists P (fun g => ell + (repeatedBigPrimePatternCut probes r t i g).card))
  (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i))
include hξ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_unshared_prime_pattern_kernel_norm_le :
    let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) =>
      primeProductRetainedCells (fun j : U => P j.val.1) (fun j => V j.val.1) h ξ
    ‖physicalUnsharedPrimePatternKernel P V probes r t hrt Q h kept i u v aux‖ ≤
      repeatedBigPrimePatternBound probes r t Q ξ i := by
  intro kept
  cases i with
  | inl x => simp only [physicalUnsharedPrimePatternKernel, repeatedBigPrimePatternBound, norm_one, le_refl]
  | inr ab =>
    exact physical_unshared_prime_coefficient_norm_le P V ab.1.val ab.2.val
      _ _ Q h ξ hξ u v aux
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_unshared_weighted_prime_pattern_norm_le :
    let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) =>
      primeProductRetainedCells (fun j : U => P j.val.1) (fun j => V j.val.1) h ξ
    ‖repeatedBigPrimePatternWeight probes r t i *
      physicalUnsharedPrimePatternKernel P V probes r t hrt Q h kept i u v aux‖ ≤
      repeatedBigPrimePatternBound probes r t Q ξ i := by
  intro kept
  rw [norm_mul, repeated_big_prime_pattern_weight_norm, one_mul]
  exact physical_unshared_prime_pattern_kernel_norm_le P V probes r t hrt Q h ξ hξ i u v aux
end Pattern
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable
  {S : Type*}
  [sharedInstance1 : Fintype S]
  (μ : S → ℝ)
  (hμ : ∀ s, 0 ≤ μ s)
  (F : S → ℂ)
  (B : S → ℝ)
  (hB : ∀ s, ‖F s‖ ≤ B s)
include S sharedInstance1 μ hμ F B hB
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_weighted_norm_le_real_majorant  :
    ‖∑ s, (μ s : ℂ) * F s‖ ≤ (∑ s, (μ s : ℂ) * (B s : ℂ)).re := by
  calc
    _ ≤ ∑ s, ‖(μ s : ℂ) * F s‖ := norm_sum_le _ _
    _ ≤ ∑ s, μ s * B s := by
      apply sum_le_sum
      intro s _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ s)]
      exact mul_le_mul_of_nonneg_left (hB s) (hμ s)
    _ = _ := by
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_weighted_norm_le_majorant_norm  :
    ‖∑ s, (μ s : ℂ) * F s‖ ≤ ‖∑ s, (μ s : ℂ) * (B s : ℂ)‖ :=
  (finite_weighted_norm_le_real_majorant μ hμ F B hB).trans (Complex.re_le_norm _)
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullPairCorrelation {G : Type*} [Fintype G]
    (P : G → Finset ℕ) {J ell : ℕ} (C : G → Finset (Fin J))
    (V : G → ℝ) (q : ℝ) (w z : ℕ)
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → ℂ) : ℂ :=
  ∑ L : PhysicalMarkLists P J ell, ∑ R : PhysicalMarkLists P J ell,
    if physicalSharedCompatible C L R then
      ((physicalStateMass V J ell * physicalCompletionMass V C ell /
        (physicalSharedFactor C L : ℝ) : ℝ) : ℂ) *
      (((physicalVertexWeight L q ((physicalSharedFactor C L : ℤ) * (w : ℤ)) *
        physicalVertexWeight R q ((physicalSharedFactor C L : ℤ) * (z : ℤ)) : ℝ) : ℂ) * K L R)
    else 0
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  (P : G → Finset ℕ)
  {J ell : ℕ}
  (C : G → Finset (Fin J))
  (V : G → ℝ)
  (q : ℝ)
  (w z : ℕ)
  (F K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → ℂ)
include G sharedInstance1 P J ell C V q w z F K
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_pair_congr
    (h : ∀ L R, physicalSharedCompatible C L R → F L R = K L R) :
    physicalFullPairCorrelation P C V q w z F = physicalFullPairCorrelation P C V q w z K := by
  unfold physicalFullPairCorrelation
  apply sum_congr rfl
  intro L _
  apply sum_congr rfl
  intro R _
  by_cases hc : physicalSharedCompatible C L R
  · rw [if_pos hc, if_pos hc, h L R hc]
  · rw [if_neg hc, if_neg hc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_pair_add  :
    physicalFullPairCorrelation P C V q w z (fun L R => F L R + K L R) =
      physicalFullPairCorrelation P C V q w z F + physicalFullPairCorrelation P C V q w z K := by
  unfold physicalFullPairCorrelation
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro L _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro R _
  by_cases hc : physicalSharedCompatible C L R
  · simp only [if_pos hc, mul_add]
  · simp only [if_neg hc, zero_add]
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_cell_expansion
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (Q : ℕ) (h : ℝ) (keptA keptB : Finset ℤ)
    (S : Finset G) (hA : ∀ i ∈ A, i.1 ∈ S) (hB : ∀ i ∈ B, i.1 ∈ S)
    (u v : GroupMarkedLists P (fun g => ell + (repeatedBigAuxCut A B g).card))
    (aux : PhysicalAuxLabels P (repeatedBigAuxCut A B)) :
    let PA := fun i : A => P i.val.1
    let PB := fun i : B => P i.val.1
    let VA := fun i : A => V i.val.1
    let VB := fun i : B => V i.val.1
    let a := fun d => ((1 / finiteCellMass (finiteProductWeight (physicalLabelLaw (P := PA) VA))
      (fun z => upperLogCell h (Real.log (∏ i, (z i).val : ℕ))) d : ℝ) : ℂ)
    let b := fun e => ((1 / finiteCellMass (finiteProductWeight (physicalLabelLaw (P := PB) VB))
      (fun z => upperLogCell h (Real.log (∏ i, (z i).val : ℕ))) e : ℝ) : ℂ)
    let split := repeatedBigAuxSplitEquiv P A B hU hAB aux
    physicalUnsharedPrimeCoefficient P V A B hU hAB Q h keptA keptB u v aux =
      ∑ d ∈ keptA, ∑ χ : BoundedPrimitiveCharacter Q,
        ∑ e ∈ keptB, ∑ ψ : BoundedPrimitiveCharacter Q,
          (a d*b e) *
            ((starRingEnd ℂ) (primeProductCellCharacter PA h d χ split.1) *
              (starRingEnd ℂ) (primeProductCellCharacter PB h e ψ split.2)) *
            (primeProductCellCharacter PB h e ψ
                (physicalSelectedPrimeRestriction A B B subset_union_right S hB (fun g : S => u g.val)) *
              primeProductCellCharacter PA h d χ
                (physicalSelectedPrimeRestriction A B A subset_union_left S hA (fun g : S => v g.val))) := by
  dsimp only
  exact prime_ideal_kernel_pair_cell_expansion
    (fun i : A => P i.val.1) (fun i => V i.val.1)
    (fun i : B => P i.val.1) (fun i => V i.val.1) Q h keptA keptB
    (repeatedBigAuxSplitEquiv P A B hU hAB aux).1
    (physicalPrimeUnsharedRestriction A B A subset_union_left v)
    (repeatedBigAuxSplitEquiv P A B hU hAB aux).2
    (physicalPrimeUnsharedRestriction A B B subset_union_right u)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem group_marked_average_sum {G I : Type*} [Fintype G]
    (P : G → Finset ℕ) (t : G → ℕ) (n : ℤ) (s : Finset I)
    (b : I → GroupMarkedLists P t → ℂ) :
    groupMarkedAverage P t n (fun u => ∑ i ∈ s, b i u) =
      ∑ i ∈ s, groupMarkedAverage P t n (b i) := by
  unfold groupMarkedAverage
  rw [sum_comm, mul_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_marked_pair_finite_expansion {G I : Type*} [Fintype G]
    (P : G → Finset ℕ) (q : ℝ) (V : G → ℝ) (t : G → ℕ) (w z : ℤ)
    (big : Finset G) (s : Finset I) (c : I → ℂ)
    (a b : I → GroupMarkedLists (fun g : big => P g.val) (fun g : big => t g.val) → ℂ) :
    let W := fun n => markedDivisorWeight univ P q V t n
    ((W w*W z : ℝ) : ℂ) * groupMarkedAverage P t w (fun u =>
      groupMarkedAverage P t z (fun v =>
        ∑ i ∈ s, c i * (a i (fun g : big => u g.val) * b i (fun g : big => v g.val)))) =
      ∑ i ∈ s, c i *
        (((W w : ℂ) * groupMarkedAverage (fun g : big => P g.val) (fun g : big => t g.val) w (a i)) *
          ((W z : ℂ) * groupMarkedAverage (fun g : big => P g.val) (fun g : big => t g.val) z (b i))) := by
  dsimp only
  simp_rw [group_marked_average_sum]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp_rw [group_marked_average_mul_left]
  rw [group_marked_average_mul_right]
  have he := weighted_group_marked_pair_restrict P q V t w z big (a i) (b i)
  dsimp only at he
  rw [group_marked_pair_average_separate] at he
  calc
    _ = c i * (((markedDivisorWeight univ P q V t w *
        markedDivisorWeight univ P q V t z : ℝ) : ℂ) *
      (groupMarkedAverage P t w (fun u => a i (fun g : big => u g.val)) *
        groupMarkedAverage P t z (fun v => b i (fun g : big => v g.val)))) := by ring
    _ = _ := by rw [he]
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_box_kernel_energy_le {r : ℕ} (hr : 0 < r) (k : ℤ)
    (D A B C : Finset ℕ) (δ α β γ : ℕ → ℂ) (H : ℝ → ℕ → ℂ)
    (hD : ∀ d ∈ D, d.Coprime r) (hA : ∀ a ∈ A, a.Coprime r)
    (hB : ∀ b ∈ B, b.Coprime r) (hH : ∀ n, Continuous (fun t => H t n))
    (a b E : ℝ) (hE : 0 ≤ E)
    (henergy : ∀ d ∈ r.divisors, ∀ ψ : AddChar (Additive (ZMod (r/d))ˣ) ℂ,
      (∫ t in Set.Icc a b, ‖fourBoxKernelSum D A B C
        (fun n => δ n*unitAddCharDirichlet ψ (n : ZMod (r/d)))
        (fun n => α n*unitAddCharDirichlet ψ (n : ZMod (r/d)))
        (fun n => β n*unitAddCharDirichlet ψ (n : ZMod (r/d)))
        (fun n => γ n*rationalResidualGcdMultiplier r d ψ n) (H t)‖^2) ≤ E) :
    (∫ t in Set.Icc a b, ‖rationalFourBoxKernelSum r k D A B C δ α β γ (H t)‖^2) ≤
      (r : ℝ)^3*E := by
  obtain ⟨c,hc,hcard,he⟩ := rational_four_factor_full_gcd_kernel_expansion
    hr (le_refl r) k D A B C hD hA hB
  have hpoint (t : ℝ) : rationalFourBoxKernelSum r k D A B C δ α β γ (H t) =
      ∑ d ∈ r.divisors, ∑ ψ, c d ψ * fourBoxKernelSum D A B C
        (fun n => δ n*unitAddCharDirichlet ψ (n : ZMod (r/d)))
        (fun n => α n*unitAddCharDirichlet ψ (n : ZMod (r/d)))
        (fun n => β n*unitAddCharDirichlet ψ (n : ZMod (r/d)))
        (fun n => γ n*rationalResidualGcdMultiplier r d ψ n) (H t) := by
    simpa only [rationalFourBoxKernelSum,fourBoxKernelSum,Nat.cast_mul,mul_assoc] using he δ α β γ (H t)
  have h := rational_gcd_character_family_energy_le r r c
    (fun d ψ t => fourBoxKernelSum D A B C
      (fun n => δ n*unitAddCharDirichlet ψ (n : ZMod (r/d)))
      (fun n => α n*unitAddCharDirichlet ψ (n : ZMod (r/d)))
      (fun n => β n*unitAddCharDirichlet ψ (n : ZMod (r/d)))
      (fun n => γ n*rationalResidualGcdMultiplier r d ψ n) (H t)) a b E hE
    (fun _ _ _ => (continuous_four_box_kernel_sum D A B C _ _ _ _ H hH).continuousOn)
    henergy (hc.trans hcard)
  simpa only [← hpoint] using h
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (ζ : ∀ p : PhysicalPrime P, ZMod p.2.val)
  (hmarks : ∀ j : Fin (n + 1), ∀ p ∈ physicalMarkedPrimes (L j),
    ζ p = -(a j : ZMod p.2.val))
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0) (B : ℕ)
variable
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
end ResiduePath
end Bounty
end
section
open scoped Classical
namespace Bounty
section Grouping
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (k : Fin n → ℤ) (β : (g : Fin N) → ↥(P g) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_three_rows (j : Fin n)
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    physicalSelectedFineRow C aux L σ τ k β V ρ hV ω retention (4 * j.val + 1)
      (physicalSelectedFineRow C aux L σ τ k β V ρ hV ω retention (4 * j.val + 2)
        (physicalSelectedFineRow C aux L σ τ k β V ρ hV ω retention (4 * j.val + 3) F)) =
      physicalSelectedStateEdgeBlock C k ω β retention ρ V hV j (aux j) (σ j) (τ j)
        (L j.succ) F := by
  rw [physical_selected_fine_row_source_permutation, physical_selected_fine_row_edge,
    physical_selected_fine_row_target_permutation]
  unfold physicalSelectedStateEdgeBlock
  apply congrArg (physicalObservedMarkRow C k ω β retention ρ V hV none)
  funext o t
  split_ifs with ho
  · apply congrArg (fun K => physicalObservedMarkRow C k ω β retention ρ V hV (some (.inr j)) K t)
    funext p u
    split_ifs with hp
    · apply congrArg (fun K => physicalObservedMarkRow C k ω β retention ρ V hV none K u)
      funext q v
      split_ifs <;> rfl
    · rfl
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_grouped_visit (j : Fin (n + 1))
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    finiteRowGrouped (S := fun _ => PhysicalBoundedMarkState P J ell B)
      (physicalSelectedFineRow C aux L σ τ k β V ρ hV ω retention)
      visitThreeBlockLength (2 * j.val) F =
      physicalSelectedCoarseRow C aux k L σ τ β V ρ hV ω retention (2 * j.val) F := by
  unfold finiteRowGrouped
  rw [visit_three_block_cut_even, visit_three_block_length_even, finite_row_segment_one,
    physical_selected_fine_row_visit, physical_selected_coarse_row_even]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_grouped_edge (j : Fin n)
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    finiteRowGrouped (S := fun _ => PhysicalBoundedMarkState P J ell B)
      (physicalSelectedFineRow C aux L σ τ k β V ρ hV ω retention)
      visitThreeBlockLength (2 * j.val + 1) F =
      physicalSelectedCoarseRow C aux k L σ τ β V ρ hV ω retention (2 * j.val + 1) F := by
  unfold finiteRowGrouped
  rw [visit_three_block_cut_odd, visit_three_block_length_odd, finite_row_segment_three]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  rw [physical_selected_fine_three_rows, physical_selected_coarse_row_odd]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_grouped_eq_coarse (i : ℕ) (hi : i < 2 * n + 1)
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    finiteRowGrouped (S := fun _ => PhysicalBoundedMarkState P J ell B)
      (physicalSelectedFineRow C aux L σ τ k β V ρ hV ω retention)
      visitThreeBlockLength i F =
      physicalSelectedCoarseRow C aux k L σ τ β V ρ hV ω retention i F := by
  by_cases h0 : i % 2 = 0
  · let j : Fin (n + 1) := ⟨i / 2, by omega⟩
    have hj : 2 * j.val = i := by dsimp [j]; omega
    have he := physical_selected_fine_grouped_visit C aux L σ τ k β V ρ hV ω retention j F
    simpa only [hj] using he
  · let j : Fin n := ⟨i / 2, by omega⟩
    have hj : 2 * j.val + 1 = i := by dsimp [j]; omega
    have he := physical_selected_fine_grouped_edge C aux L σ τ k β V ρ hV ω retention j F
    simpa only [hj] using he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_composition_eq_coarse
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
      (physicalSelectedFineRow C aux L σ τ k β V ρ hV ω retention) (4 * n + 1) F =
      finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
        (physicalSelectedCoarseRow C aux k L σ τ β V ρ hV ω retention) (2 * n + 1) F := by
  rw [← finite_row_visit_three_grouping_constant]
  apply finite_row_composition_congr_before
  intro i hi K
  exact physical_selected_fine_grouped_eq_coarse C aux L σ τ k β V ρ hV ω retention i hi K
end Grouping
end Bounty
end
section
open scoped Classical
namespace Bounty
section Predicate
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (cut : ℕ → Fin N → Finset (Fin J))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedFineEncodedTest (i : ℕ)
    (o : PhysicalMarkObservation P ell C)
    (y : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B) : Prop :=
  ∃ t : PhysicalBoundedMarkState P J ell B,
    physicalBoundedMarkEncode (cut (i + 1)) t = y ∧
      physicalSelectedFineTest C aux L σ τ i o t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedFineTraceTest (i : ℕ)
    (r : PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C) : Prop :=
  physicalSelectedFineEncodedTest C aux L σ τ cut i r.2.1 r.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_encoded_test_iff (i : ℕ)
    (o : PhysicalMarkObservation P ell C) (t : PhysicalBoundedMarkState P J ell B) :
    physicalSelectedFineEncodedTest C aux L σ τ cut i o
      (physicalBoundedMarkEncode (cut (i + 1)) t) ↔ physicalSelectedFineTest C aux L σ τ i o t := by
  constructor
  · rintro ⟨u, hu, htest⟩
    have he : u = t := physical_bounded_mark_encode_injective (cut (i + 1)) hu
    simpa only [he] using htest
  · intro htest
    exact ⟨t, rfl, htest⟩
end Predicate
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedFineCut {N J n : ℕ}
    (C : Fin n → Fin N → Finset (Fin J)) (i : ℕ) : Fin N → Finset (Fin J) :=
  if hj : i / 4 < n then
    if 2 ≤ i % 4 then C ⟨i / 4, hj⟩ else fun _ => ∅
  else fun _ => ∅
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_cut_encoding {N J n : ℕ}
    (C : Fin n → Fin N → Finset (Fin J)) (i : ℕ) :
    PhysicalMarkRowEncoding C (physicalSelectedFineTag n i)
      (physicalSelectedFineCut C i) (physicalSelectedFineCut C (i + 1)) := by
  by_cases hi : i < 4 * n + 1
  · by_cases h0 : i % 4 = 0
    · have hcur : ¬ 2 ≤ i % 4 := by omega
      have hnext : ¬ 2 ≤ (i + 1) % 4 := by omega
      simp only [physicalSelectedFineTag, dif_pos hi, dif_pos h0, PhysicalMarkRowEncoding]
      unfold physicalSelectedFineCut
      split_ifs <;> simp_all
    · by_cases h2 : i % 4 = 2
      · have hj : i / 4 < n := by omega
        have hj' : (i + 1) / 4 < n := by omega
        have hd : (i + 1) / 4 = i / 4 := by omega
        have hm : 2 ≤ (i + 1) % 4 := by omega
        simp only [physicalSelectedFineTag, dif_pos hi,
          PhysicalMarkRowEncoding, physicalSelectedFineCut, dif_pos hj, dif_pos hj',
          h2, le_refl, if_true, if_pos hm]
        constructor
        · rfl
        · exact congrArg C (Fin.ext hd)
      · simp only [physicalSelectedFineTag, dif_pos hi, dif_neg h0, dif_neg h2,
          PhysicalMarkRowEncoding]
  · simp only [physicalSelectedFineTag, dif_neg hi, PhysicalMarkRowEncoding]
end Bounty
end
section
namespace Bounty
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_row_composition_zero_of_first {S : ℕ → Type*} {V : Type*} [Zero V]
    (row : ∀ i, (S (i + 1) → V) → S i → V) (s : S 0)
    (hzero : ∀ F, row 0 F s = 0) (n : ℕ) (F : S (n + 1) → V) :
    finiteRowComposition row (n + 1) F s = 0 := by
  induction n with
  | zero => exact hzero F
  | succ n ih => exact ih (row (n + 1) F)
section Visit
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (hV : ∀ g, V g ≠ 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_observed_selected_visit_zero_of_marks (j : I)
    (R : PhysicalMarkLists P J ell) (F : PhysicalBoundedMarkState P J ell B → ℂ)
    (s : PhysicalBoundedMarkState P J ell B) (hs : s.1 ≠ R) :
    physicalObservedMarkRow C k ω β retention ρ V hV (some (.inl j))
      (fun o t => if o = .inr none ∧ t.1 = R then F t else 0) s = 0 := by
  unfold physicalObservedMarkRow
  dsimp only
  conv_lhs =>
    arg 4
    equals (fun _ => 0) =>
      funext u
      unfold physicalMarkRawExtension
      split_ifs <;> simp_all
  conv_lhs =>
    arg 4
    equals (fun _ => (0 : ℂ) * 0) =>
      funext u
      simp only [zero_mul]
  rw [global_birth_joint_cut_raw_row_mul, zero_mul]
end Visit
section Support
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (k : Fin n → ℤ) (β : (g : Fin N) → ↥(P g) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_zero_of_initial_marks
    (F : PhysicalBoundedMarkState P J ell B → ℂ)
    (s : PhysicalBoundedMarkState P J ell B) (hs : s.1 ≠ L 0) :
    finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
      (physicalSelectedFineRow C aux L σ τ k β V ρ hV ω retention) (4 * n + 1) F s = 0 := by
  apply finite_row_composition_zero_of_first
  intro G
  have hrow := physical_selected_fine_row_visit C aux L σ τ k β V ρ hV ω retention
    (0 : Fin (n + 1)) G
  simp only [Fin.val_zero, mul_zero] at hrow
  rw [hrow]
  exact physical_observed_selected_visit_zero_of_marks C k ω β retention ρ V hV 0 (L 0) G s hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_initial_mark_indicator
    (F : PhysicalBoundedMarkState P J ell B → ℂ) (M : PhysicalMarkLists P J ell) :
    finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
      (physicalSelectedFineRow C aux L σ τ k β V ρ hV ω retention) (4 * n + 1) F
      (physicalInitialMarkState B M) =
    if M = L 0 then
      finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
        (physicalSelectedFineRow C aux L σ τ k β V ρ hV ω retention) (4 * n + 1) F
        (physicalInitialMarkState B (L 0)) else 0 := by
  by_cases hM : M = L 0
  · subst M
    rw [if_pos rfl]
  · rw [if_neg hM]
    exact physical_selected_fine_zero_of_initial_marks C aux L σ τ k β V ρ hV ω retention
      F (physicalInitialMarkState B M) hM
end Support
end Bounty
end
section
open scoped Classical
namespace Bounty
section Fine
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_test_visit (j : Fin (n + 1))
    (o : PhysicalMarkObservation P ell C) (t : PhysicalBoundedMarkState P J ell B) :
    physicalSelectedFineTest C aux L σ τ (4 * j.val) o t ↔
      o = .inr none ∧ t.1 = L j := by
  have hj := j.isLt
  have hi : 4 * j.val < 4 * n + 1 := by omega
  have h0 : (4 * j.val) % 4 = 0 := by omega
  have hd : (4 * j.val) / 4 = j.val := by omega
  have he (h : (4 * j.val) / 4 < n + 1) : (⟨(4 * j.val) / 4, h⟩ : Fin (n + 1)) = j := Fin.ext hd
  simp only [physicalSelectedFineTest,
    dif_pos hi, dif_pos h0, he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_test_source_permutation (j : Fin n)
    (o : PhysicalMarkObservation P ell C) (t : PhysicalBoundedMarkState P J ell B) :
    physicalSelectedFineTest C aux L σ τ (4 * j.val + 1) o t ↔
      o = .inl (σ j) := by
  have hj := j.isLt
  have hi : 4 * j.val + 1 < 4 * n + 1 := by omega
  have h0 : ¬ (4 * j.val + 1) % 4 = 0 := by omega
  have h1 : (4 * j.val + 1) % 4 = 1 := by omega
  have h2 : ¬ (4 * j.val + 1) % 4 = 2 := by omega
  have hd : (4 * j.val + 1) / 4 = j.val := by omega
  have he (h : (4 * j.val + 1) / 4 < n) : (⟨(4 * j.val + 1) / 4, h⟩ : Fin n) = j := Fin.ext hd
  simp only [physicalSelectedFineTest,
    dif_pos hi, dif_neg h0, if_pos h1, he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_test_edge (j : Fin n)
    (o : PhysicalMarkObservation P ell C) (t : PhysicalBoundedMarkState P J ell B) :
    physicalSelectedFineTest C aux L σ τ (4 * j.val + 2) o t ↔
      o = .inr (some ⟨j, aux j⟩) ∧ t.1 = physicalPermuteLabels (τ j) (L j.succ) := by
  have hj := j.isLt
  have hi : 4 * j.val + 2 < 4 * n + 1 := by omega
  have h0 : ¬ (4 * j.val + 2) % 4 = 0 := by omega
  have h1 : ¬ (4 * j.val + 2) % 4 = 1 := by omega
  have h2 : (4 * j.val + 2) % 4 = 2 := by omega
  have hd : (4 * j.val + 2) / 4 = j.val := by omega
  have he (h : (4 * j.val + 2) / 4 < n) : (⟨(4 * j.val + 2) / 4, h⟩ : Fin n) = j := Fin.ext hd
  simp only [physicalSelectedFineTest,
    dif_pos hi, dif_neg h0, if_neg h1, if_pos h2, he]
  have haux (h : (4 * j.val + 2) / 4 < n) :
      (⟨⟨(4 * j.val + 2) / 4, h⟩, aux ⟨(4 * j.val + 2) / 4, h⟩⟩ :
        Σ j : Fin n, PhysicalAuxLabels P (C j)) = ⟨j, aux j⟩ :=
    congrArg (fun j : Fin n => (⟨j, aux j⟩ : Σ j : Fin n, PhysicalAuxLabels P (C j))) (he h)
  simp only [haux]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_test_target_permutation (j : Fin n)
    (o : PhysicalMarkObservation P ell C) (t : PhysicalBoundedMarkState P J ell B) :
    physicalSelectedFineTest C aux L σ τ (4 * j.val + 3) o t ↔
      o = .inl (physicalInversePermutations (τ j)) := by
  have hj := j.isLt
  have hi : 4 * j.val + 3 < 4 * n + 1 := by omega
  have h0 : ¬ (4 * j.val + 3) % 4 = 0 := by omega
  have h1 : ¬ (4 * j.val + 3) % 4 = 1 := by omega
  have h2 : ¬ (4 * j.val + 3) % 4 = 2 := by omega
  have hd : (4 * j.val + 3) / 4 = j.val := by omega
  have he (h : (4 * j.val + 3) / 4 < n) : (⟨(4 * j.val + 3) / 4, h⟩ : Fin n) = j := Fin.ext hd
  simp only [physicalSelectedFineTest,
    dif_pos hi, dif_neg h0, if_neg h1, if_neg h2, he]
end Fine
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_bound_sum_le {G : Type*} [DecidableEq G]
    {J ell m : ℕ} (probes : G → Finset (Fin J)) (r t : Finset G)
    (hp : ∀ g, (probes g).card ≤ m) (Q : ℕ) (ξ : ℝ) :
    (∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      repeatedBigPrimePatternBound probes r t Q ξ i) ≤
      1 + (2 : ℝ) ^ (m * (r.card + t.card)) * ((Q * Q : ℕ) / ξ) ^ 2 := by
  rw [Fintype.sum_sum_type]
  simp only [repeatedBigPrimePatternBound, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_unit, Nat.cast_one, mul_one]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast repeated_big_prime_pattern_pair_card_le (ell := ell) probes r t hp
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_kernel_exponents_nonneg
    (s z a v D ε : ℝ) (m : ℕ)
    (hs : 0 ≤ s) (hz : 0 ≤ z) (ha : 0 ≤ a) (hD : 0 ≤ D) (hε : 0 ≤ ε) :
    let κ := a * Real.log (primeFiberFactorBound v m)
    let s' := s + ε
    let A₀ := D + 2 * (s' + 1)
    let q := 2 * κ + (s' + 1) + 2 * A₀ + 3
    let w := 4 * q + max z q + A₀ + 2
    let x := (s' + w + 2) + 2 * A₀ + 2
    0 ≤ κ ∧ 0 ≤ s' ∧ 0 ≤ A₀ ∧ 0 ≤ q ∧ 0 ≤ w ∧ 0 ≤ x := by
  intro κ s' A₀ q w x
  have hk : 0 ≤ κ := mul_nonneg ha (Real.log_nonneg (one_le_primeFiberFactorBound v m))
  have hs' : 0 ≤ s' := add_nonneg hs hε
  have hA : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hmz : 0 ≤ max z q := hz.trans (le_max_left _ _)
  have hw : 0 ≤ w := add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (by norm_num) hq) hmz) hA) (by norm_num)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  exact ⟨hk, hs', hA, hq, hw, hx⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_mapped_probe_card_le {G : Type*}
    [Fintype G] [DecidableEq G] {J ell m : ℕ}
    (probes : G → Finset (Fin J)) (r t : Finset G) (hrt : Disjoint r t)
    (hp : ∀ g, (probes g).card ≤ m) :
    (r.sigma (fun g => (probes g).map (Function.Embedding.inl (β := Fin ell)))).card +
      (t.sigma (fun g => (probes g).map (Function.Embedding.inl (β := Fin ell)))).card ≤
        m * Fintype.card G := by
  have hcard : r.card + t.card ≤ Fintype.card G := by
    rw [← card_union_of_disjoint hrt]
    exact card_le_univ _
  calc
    _ ≤ m * r.card + m * t.card := Nat.add_le_add
      (repeated_big_prime_probe_sigma_card_le (ell := ell) probes r hp)
      (repeated_big_prime_probe_sigma_card_le (ell := ell) probes t hp)
    _ = m * (r.card + t.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left m hcard
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_repeated_big_baseline_pos {c tau : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ T P : ℝ,
      0 ≤ T → T ≤ L ^ tau → Real.exp (L ^ c) ≤ P →
      T / P ≤ 1 / 2 ∧ ∀ p : ℝ, P ≤ p → 0 < 1 - T / p := by
  filter_upwards [eventually_exp_neg_rpow_mul_rpow_le hc
    (show (0 : ℝ) < 1 by norm_num) tau 1, eventually_ge_atTop (2 : ℝ)]
    with L hsmall hL
  intro T P hT0 hT hP
  have hP0 : 0 < P := lt_of_lt_of_le (Real.exp_pos _) hP
  have hratio : T / P ≤ 1 / 2 := by
    calc
      _ ≤ L ^ tau / Real.exp (L ^ c) := div_le_div₀
        (Real.rpow_nonneg (by linarith) tau) hT (Real.exp_pos _) hP
      _ = Real.exp (-1 * L ^ c) * L ^ tau := by
        simp only [neg_mul, one_mul, Real.exp_neg]
        ring
      _ ≤ L ^ (-(1 : ℝ)) := hsmall
      _ ≤ 1 / 2 := by
        rw [Real.rpow_neg_one, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hL
  refine ⟨hratio, ?_⟩
  intro p hp
  have hratio' : T / p ≤ 1 / 2 :=
    (div_le_div_of_nonneg_left hT0 hP0 hp).trans hratio
  linarith
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem odd_masked_pair_box_filter (a b c d m : ℕ) (W z : ℝ) (P S : Finset ℕ)
    (hP : P ⊆ primeBand 0 z) (hPm : ∀ p ∈ P, ¬p ∣ m) (hP2 : 2 ∉ P) (hS : S ⊆ P) :
    oddMaskedPairBox a b c d m W z S =
      (oddMaskedPairBox a b c d m W z P).filter (fun v => pairShiftedPrimeSet P v ⊆ S) := by
  classical
  apply Finset.ext
  intro v
  rw [mem_filter]
  simp only [oddMaskedPairBox, mem_filter]
  change _ ↔ _ ∧ P.filter (fun p => (v.1*v.2) % p = 1 % p) ⊆ S
  constructor
  · rintro ⟨hbase, hrough, hban⟩
    refine ⟨⟨hbase, hrough, ?_⟩, ?_⟩
    · intro p hp hp2 hpm hpP
      exact hban p hp hp2 hpm (fun hpS => hpP (hS hpS))
    · intro p hp
      obtain ⟨hpP, hpone⟩ := mem_filter.mp hp
      by_contra hpS
      exact hban p (hP hpP) (fun he => hP2 (he ▸ hpP)) (hPm p hpP) hpS hpone
  · rintro ⟨⟨hbase, hrough, hban⟩, hforced⟩
    refine ⟨hbase, hrough, ?_⟩
    intro p hp hp2 hpm hpS hpone
    by_cases hpP : p ∈ P
    · exact hpS (hforced (mem_filter.mpr ⟨hpP, hpone⟩))
    · exact hban p hp hp2 hpm hpP hpone
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem odd_masked_pair_average_eq_power_weight (a b c d m : ℕ) (W z q : ℝ)
    (P : Finset ℕ) (hP : P ⊆ primeBand 0 z) (hPm : ∀ p ∈ P, ¬p ∣ m) (hP2 : 2 ∉ P) :
    (∑ S ∈ P.powerset, bernoulliSubsetWeight q P S *
      ((oddMaskedPairBox a b c d m W z S).card : ℝ)) =
      ∑ v ∈ oddMaskedPairBox a b c d m W z P, q^(pairShiftedPrimeSet P v).card := by
  classical
  calc
    _ = ∑ S ∈ P.powerset, ∑ v ∈ oddMaskedPairBox a b c d m W z P,
        if pairShiftedPrimeSet P v ⊆ S then bernoulliSubsetWeight q P S else 0 := by
      apply sum_congr rfl
      intro S hS
      rw [odd_masked_pair_box_filter a b c d m W z P S hP hPm hP2 (mem_powerset.mp hS)]
      have hc : (((oddMaskedPairBox a b c d m W z P).filter
          (fun v => pairShiftedPrimeSet P v ⊆ S)).card : ℝ) =
          ∑ v ∈ oddMaskedPairBox a b c d m W z P,
            if pairShiftedPrimeSet P v ⊆ S then (1 : ℝ) else 0 := by simp
      rw [hc, mul_sum]
      apply sum_congr rfl
      intro v _
      split_ifs <;> simp
    _ = ∑ v ∈ oddMaskedPairBox a b c d m W z P,
        ∑ S ∈ P.powerset, if pairShiftedPrimeSet P v ⊆ S then bernoulliSubsetWeight q P S else 0 :=
      sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro v _
      exact bernoulli_mask_contains P (pairShiftedPrimeSet P v) (filter_subset _ _) q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem odd_masked_pair_average_eq_divisor_weight (a b c d m : ℕ) (W z q : ℝ)
    (P : Finset ℕ) (hP : P ⊆ primeBand 0 z) (hPm : ∀ p ∈ P, ¬p ∣ m) (hP2 : 2 ∉ P) :
    (∑ S ∈ P.powerset, bernoulliSubsetWeight q P S *
      ((oddMaskedPairBox a b c d m W z S).card : ℝ)) =
      ∑ v ∈ oddMaskedPairBox a b c d m W z P, q^((P.filter (fun p => p ∣ v.1*v.2-1)).card) := by
  rw [odd_masked_pair_average_eq_power_weight a b c d m W z q P hP hPm hP2]
  apply sum_congr rfl
  intro v hv
  have hbase := (mem_filter.mp hv).1
  simp only [pairSieveBaseBox, Finset.product_eq_sprod, mem_filter, mem_product, mem_Ioc] at hbase
  have hx : 0 < v.1 := lt_of_le_of_lt (Nat.zero_le a) hbase.1.1.1
  have hy : 0 < v.2 := lt_of_le_of_lt (Nat.zero_le c) hbase.1.2.1
  rw [pair_shifted_prime_set_eq_divisors P v (Nat.succ_le_of_lt (mul_pos hx hy))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_odd_shifted_divisor_pair_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (γ q : ℝ), 0 < γ → 0 ≤ q → q ≤ 1 →
      ∀ᶠ L : ℝ in atTop, ∀ (a b c d m : ℕ) [NeZero m] (W z : ℝ) (P : Finset ℕ),
        (m : ℝ) ≤ Real.exp L → (∀ p ∈ m.primeFactors, L^2 ≤ (p : ℝ)) →
        a ≤ b → c ≤ d → 0 ≤ W → W ≤ z → 1 < z →
        P ⊆ (candidatePIndices γ L).biUnion (candidatePBand (γ*L)) →
        P ⊆ primeBand 0 z → (∀ p ∈ P, ¬p ∣ m) → 2 ∉ P →
        (∑ v ∈ oddMaskedPairBox a b c d m W z P,
          q^((P.filter (fun p => p ∣ v.1*v.2-1)).card)) ≤
          K * (((b : ℝ)-a)*((d : ℝ)-c)/(m : ℝ)) *
            (∏ p ∈ primeBand 0 W, (1 - 1/(p : ℝ)))^2 *
            (∏ p ∈ primeBand 0 z, (1 - 1/(p : ℝ))) *
            candidateOneMarkedHarmonicMass γ L q +
          ((m : ℝ)*(z^(10 : ℝ))^3 + (((b : ℝ)-a)+((d : ℝ)-c))*(z^(10 : ℝ))^2) := by
  obtain ⟨K, hK, hb⟩ := exists_candidate_odd_masked_pair_bound
  refine ⟨K, hK, ?_⟩
  intro γ q hγ hq0 hq1
  filter_upwards [hb γ q hγ hq0 hq1] with L h
  intro a b c d m hm W z P hmL hmin hab hcd hW hWz hz hP hPz hPm hP2
  rw [← odd_masked_pair_average_eq_divisor_weight a b c d m W z q P hPz hPm hP2]
  exact h a b c d m W z P hmL hmin hab hcd hW hWz hz hP
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
variable (tags : ℕ → Option (I ⊕ K)) (cut : ℕ → Fin N → Finset (Fin J)) (steps : ℕ)
  (initialTrace : FullMixedLedgerState (fun g (p : {p // p ∈ P g}) => Subtype.val p) (M := fun _ => J + ell) B →
    List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C))
  (Φ : List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C) →
    FullMixedLedgerState (fun g (p : {p // p ∈ P g}) => Subtype.val p) (M := fun _ => J + ell) B → ℂ)
  (f : PhysicalFullBoundedState P J ell B → ℂ)
end Physical
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_fine_tag_visit {n : ℕ} (j : Fin (n + 1)) :
    physicalSelectedFineTag n (4 * j.val) = some (.inl j) := by
  have hj := j.isLt
  have hi : 4 * j.val < 4 * n + 1 := by omega
  have h0 : (4 * j.val) % 4 = 0 := by omega
  have he (h : (4 * j.val) / 4 < n + 1) : (⟨(4 * j.val) / 4, h⟩ : Fin (n + 1)) = j :=
    Fin.ext (show (4 * j.val) / 4 = j.val from by omega)
  simp only [physicalSelectedFineTag, dif_pos hi, dif_pos h0, he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_fine_tag_source_permutation {n : ℕ} (j : Fin n) :
    physicalSelectedFineTag n (4 * j.val + 1) = none := by
  have hj := j.isLt
  have hi : 4 * j.val + 1 < 4 * n + 1 := by omega
  have h0 : ¬ (4 * j.val + 1) % 4 = 0 := by omega
  have h2 : ¬ (4 * j.val + 1) % 4 = 2 := by omega
  simp only [physicalSelectedFineTag, dif_pos hi, dif_neg h0, dif_neg h2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_fine_tag_edge {n : ℕ} (j : Fin n) :
    physicalSelectedFineTag n (4 * j.val + 2) = some (.inr j) := by
  have hj := j.isLt
  have hi : 4 * j.val + 2 < 4 * n + 1 := by omega
  have h0 : ¬ (4 * j.val + 2) % 4 = 0 := by omega
  have h2 : (4 * j.val + 2) % 4 = 2 := by omega
  have he (h : (4 * j.val + 2) / 4 < n) : (⟨(4 * j.val + 2) / 4, h⟩ : Fin n) = j :=
    Fin.ext (show (4 * j.val + 2) / 4 = j.val from by omega)
  simp only [physicalSelectedFineTag, dif_pos hi, dif_neg h0, dif_pos h2, he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_fine_tag_target_permutation {n : ℕ} (j : Fin n) :
    physicalSelectedFineTag n (4 * j.val + 3) = none := by
  have hj := j.isLt
  have hi : 4 * j.val + 3 < 4 * n + 1 := by omega
  have h0 : ¬ (4 * j.val + 3) % 4 = 0 := by omega
  have h2 : ¬ (4 * j.val + 3) % 4 = 2 := by omega
  simp only [physicalSelectedFineTag, dif_pos hi, dif_neg h0, dif_neg h2]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (hcompat : ∀ j : Fin n, ∀ g s t,
    ((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val =
      ((physicalPermuteLabels (τ j) (L j.succ)) g t).val →
    (((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val : ℤ) ∣
      k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0) (B : ℕ)
variable
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
end ResiduePath
end Bounty
end
end
