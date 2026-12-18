import Conjectures.Erdos.P1057.Part036

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_two_values {I : Type*} [Fintype I]
    (selected : I → Prop) [DecidablePred selected] (root atom : ℝ) :
    (∏ i, if selected i then atom else root) =
      atom ^ (univ.filter selected).card * root ^ (Fintype.card I - (univ.filter selected).card) := by
  rw [prod_ite, prod_const, prod_const]
  have hc := univ.card_filter_add_card_filter_not selected
  simp only [card_univ] at hc
  have hn : (univ.filter (fun i => ¬ selected i)).card = Fintype.card I - (univ.filter selected).card := by omega
  rw [hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grouped_forest_cost_eq {G : Type*} [Fintype G] [DecidableEq G]
    (I : G → Type*) [∀ g, Fintype (I g)] {m : ℕ} {α : Type*}
    (ord : Fin m ≃ Sigma I) (code : BirthForestCode m) (anchor : Fin m → Option α)
    (root atom : G → ℝ) (d : G → ℕ)
    (hd : ∀ g, (univ.filter (fun i : I g =>
      code (ord.symm ⟨g, i⟩) ≠ none ∨ anchor (ord.symm ⟨g, i⟩) ≠ none)).card = d g) :
    (∏ j, match code j with
      | some _ => atom (ord j).1
      | none => match anchor j with | none => root (ord j).1 | some _ => atom (ord j).1) =
      ∏ g, atom g ^ d g * root g ^ (Fintype.card (I g) - d g) := by
  rw [← ord.symm.prod_comp]
  calc
    _ = ∏ i : Sigma I, if code (ord.symm i) ≠ none ∨ anchor (ord.symm i) ≠ none then atom i.1 else root i.1 := by
      apply prod_congr rfl
      intro i _
      simp only [Equiv.apply_symm_apply]
      cases code (ord.symm i) <;> cases anchor (ord.symm i) <;> simp
    _ = _ := by
      rw [Fintype.prod_sigma]
      apply prod_congr rfl
      intro g _
      have hh := finite_product_two_values
        (fun y : I g => code (ord.symm ⟨g, y⟩) ≠ none ∨ anchor (ord.symm ⟨g, y⟩) ≠ none)
        (root g) (atom g)
      rw [hd g] at hh
      exact hh
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Edge
variable {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin N → Finset (Fin J)) (aux : PhysicalAuxLabels P C)
  (k : ℤ) (L R : PhysicalMarkLists P J ell)
  (hlist : physicalListAdmissible C aux L R)
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ g s, ¬ ((L g s).val : ℤ) ∣ k)
  (β : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalJointBareEdgeStep
    (hcompat : ∀ g s t, (L g s).val = (R g t).val →
      ((L g s).val : ℤ) ∣ k * (physicalD C L aux : ℤ)) (g : Fin N) :
    GlobalBirthRawStep (R := fun p : ↥(P g) => ZMod p.val)
      (physicalGroupPhaseActivity L g) (physicalGroupPhaseActivity R g) :=
  physicalGroupBareRawEdge C aux k L R 0 hlist hP hdis hcompat g (hk g) (β g) ρ (V g) B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_raw_tensor_eq_bare_step
    (hcompat : ∀ g s t, (L g s).val = (R g t).val →
      ((L g s).val : ℤ) ∣ k * (physicalD C L aux : ℤ))
    (F : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val) → ℂ)
    (s : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val)) :
    jointRawTensorCutoff B (physicalFullEdgeRawRow (B := B) C k L R β ρ V aux) F s =
      globalBirthJointCutRawRow
        (physicalJointBareEdgeStep (B := B) C aux k L R hlist hP hdis hk β ρ V hcompat) B B F s := by
  have hr : (fun g (K : GlobalBirthHistoryState (fun p : ↥(P g) => ZMod p.val) → ℂ)
      (u : GlobalBirthHistoryState (fun p : ↥(P g) => ZMod p.val)) =>
        globalBirthRawStepRow
          (physicalJointBareEdgeStep (B := B) C aux k L R hlist hP hdis hk β ρ V hcompat g)
          (fun H q => K (H, q)) u.1 u.2) =
      physicalFullEdgeRawRow (B := B) C k L R β ρ V aux := by
    funext g K u
    unfold physicalJointBareEdgeStep
    rw [physical_group_bare_raw_edge_row]
    have hd := physical_group_phase_delta_as_integer_step (P := P)
      0 (0 + k * (physicalD C L aux : ℤ)) k (physicalD C L aux : ℤ) rfl g
    rw [hd]
    rfl
  unfold jointRawTensorCutoff globalBirthJointCutRawRow globalBirthJointRawRow
  rw [hr]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hlist in
theorem physical_raw_tensor_zero_of_bad_edge
    (hbad : ¬ ∀ g s t, (L g s).val = (R g t).val →
      ((L g s).val : ℤ) ∣ k * (physicalD C L aux : ℤ))
    (F : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val) → ℂ)
    (s : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val))
    (hs : GlobalBirthJointCoherent (fun g => physicalGroupPhaseActivity L g) s) :
    jointRawTensorCutoff B (physicalFullEdgeRawRow (B := B) C k L R β ρ V aux) F s = 0 := by
  push Not at hbad
  obtain ⟨g, i, j, he, hn⟩ := hbad
  unfold jointRawTensorCutoff globalBirthJointRawCutoff
  split_ifs
  · refine fin_tensor_row_zero_at N _ s ?_ g ?_ _
    · intro h
      simpa only [zero_mul] using
        physical_full_edge_raw_row_mul (B := B) C k L R β ρ V aux h 0 (fun _ => 0) (s h)
    · intro K
      exact physical_full_edge_raw_zero_of_bad_common_mark C aux k L R hlist β ρ V
        g i j he hn (s g) (hs g) K
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hlist hP hdis hk in
theorem physical_raw_tensor_coherent_congr
    [∀ g, ∀ p : ↥(P g), NeZero p.val]
    (F G : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val) → ℂ)
    (hFG : ∀ t, GlobalBirthJointCoherent (fun g => physicalGroupPhaseActivity R g) t → F t = G t)
    (s : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val))
    (hs : GlobalBirthJointCoherent (fun g => physicalGroupPhaseActivity L g) s) :
    jointRawTensorCutoff B (physicalFullEdgeRawRow (B := B) C k L R β ρ V aux) F s =
      jointRawTensorCutoff B (physicalFullEdgeRawRow (B := B) C k L R β ρ V aux) G s := by
  by_cases hc : ∀ g i j, (L g i).val = (R g j).val →
      ((L g i).val : ℤ) ∣ k * (physicalD C L aux : ℤ)
  · rw [physical_raw_tensor_eq_bare_step C aux k L R hlist hP hdis hk β ρ V hc,
      physical_raw_tensor_eq_bare_step C aux k L R hlist hP hdis hk β ρ V hc]
    exact global_birth_joint_cut_raw_row_congr _ B B F G hFG s hs
  · rw [physical_raw_tensor_zero_of_bad_edge C aux k L R hlist β ρ V hc F s hs,
      physical_raw_tensor_zero_of_bad_edge C aux k L R hlist β ρ V hc G s hs]
end Edge
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_band_prime_of_upper_le_cutoff_sq {A B z : ℝ}
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hz : 0 ≤ z) (hBz : B ≤ z ^ 2)
    {n : ℕ} (hn : n ∈ roughBand A B z) : n.Prime := by
  classical
  have hn0 := roughBand_pos hn
  have hAn : A < (n : ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp hn).1).1
  have hn1 : n ≠ 1 := by
    intro he
    subst n
    norm_num at hAn
    linarith
  have hnB : (n : ℝ) ≤ B :=
    (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hn).1).2).trans (Nat.floor_le hB)
  have hmin : z < (n.minFac : ℝ) :=
    (mem_filter.mp hn).2 n.minFac
      (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn1, Nat.minFac_dvd n, hn0.ne'⟩)
  by_contra hprime
  have hsq : (n.minFac : ℝ) ^ 2 ≤ n := by
    exact_mod_cast Nat.minFac_sq_le_self hn0 hprime
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_band_eq_prime_band_of_upper_le_cutoff_sq {A B z : ℝ}
    (hA : 1 ≤ A) (hz : 0 ≤ z) (hBz : B ≤ z ^ 2) :
    roughBand A B z = primeBand (max A z) B := by
  classical
  by_cases hB : 0 ≤ B
  · rw [← prime_part_of_rough_band (by linarith : 0 ≤ A) hB]
    exact (filter_true_of_mem (fun n hn =>
      rough_band_prime_of_upper_le_cutoff_sq hA hB hz hBz hn)).symm
  · have hB0 : ⌊B⌋₊ = 0 := Nat.floor_of_nonpos (le_of_not_ge hB)
    have hzero (m : ℕ) : Ioc m 0 = ∅ := Ioc_eq_empty_of_le (Nat.zero_le m)
    simp only [roughBand, primeBand, hB0, hzero, filter_empty]
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
  {A : SharedActiveLabels P S → Type*} [∀ c, Fintype (A c)]
  (Δ D : ∀ c, A c → G → ℤ) (ω : ∀ c, A c → ℝ)
  (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
end
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  (Δ D : G → ℤ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (t : G → ℕ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_storage_only_product_energy_le
    {v vmin vmax : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v)
    (hvmin : 0 < vmin) (hVlo : ∀ g, vmin ≤ V g) (hVhi : ∀ g, V g ≤ vmax)
    (hμ : ∀ g p, 0 ≤ μ g p) (hmass : ∀ g, ∑ p, μ g p ≤ 2)
    (T : ℕ) (ht : ∀ g, t g ≤ T)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ)
    (hf : ProductMemorySymmetric f) :
    finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
      (unrestrictedStorageOnlyProduct n Δ D μ ρ V t B f) ≤
      unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G *
        finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) f := by
  exact unrestricted_coupled_cutoff_product_energy_le n Δ D μ ρ V t B
    hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht _
    (by intros; split_ifs <;> norm_num) f hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_reverse_promotion_only_product_energy_le
    {v vmin vmax : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v)
    (hvmin : 0 < vmin) (hVlo : ∀ g, vmin ≤ V g) (hVhi : ∀ g, V g ≤ vmax)
    (hμ : ∀ g p, 0 ≤ μ g p) (hmass : ∀ g, ∑ p, μ g p ≤ 2)
    (T : ℕ) (ht : ∀ g, t g ≤ T)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ)
    (hf : ProductMemorySymmetric f) :
    finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
      (unrestrictedReversePromotionOnlyProduct n Δ D μ ρ V t B f) ≤
      unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G *
        finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) f := by
  apply finite_symmetric_transpose_energy_le
    (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
    (productMemoryWeight_nonneg μ (fun g => unrestrictedResidueWeight (μ g))
      hμ (fun g z => hμ g z.1)) ProductMemorySymmetric
    (unrestrictedReversePromotionOnlyProduct n Δ D μ ρ V t B)
    (unrestrictedStorageOnlyProduct n Δ D μ ρ V t B)
  · intro q hq x i τ
    dsimp only
    rw [hq x i τ]
  · exact unrestricted_reverse_promotion_only_product_symmetric n Δ D μ ρ V t B
  · intro q r hq hr
    have hp := unrestricted_storage_only_product_pairing n Δ D μ ρ V t B
      (fun g => (hvmin.trans_le (hVlo g)).ne') r q hr hq
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hp.symm
  · exact pow_nonneg (unrestrictedEdgeEnergyBound_nonneg ρ v vmin vmax T) _
  · exact unrestricted_storage_only_product_energy_le n Δ D μ ρ V t B
      hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht
  · exact hf
end
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev CandidateBigGroup (s L : ℝ) := ↥(candidateBigPIndices s L)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_partial_memory_walk_normalization {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} [∀ a : PhysicalPrime P, NeZero a.2.val] {J ell : ℕ}
    (groups : Finset G) (V : G → ℝ) (patterns : Finset I) (C : I → G → Finset (Fin J))
    (ζ : ℕ → I → ℝ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
    (L : ℕ → PhysicalMarkLists P J ell) (n : ℕ)
    (h : (p : PhysicalPrime P) → ℕ → ZMod p.2.val) (η : ℕ → ℝ) (b : PhysicalPrime P → ℝ)
    (hnew : ∀ j < n, ∀ g ∈ groups,
      (physicalGroupMarks (L (j + 1)) g \ physicalGroupMarks (L j) g).card =
        ell + (C (a j).2.2.1.val g).card)
    (hb : ∀ p : PhysicalPrime P, p.1 ∈ groups →
      b p = 1 - (∑ j ∈ range (n + 1), η j) / p.2.val)
    (hb0 : ∀ p : PhysicalPrime P, p.1 ∈ groups → b p ≠ 0) :
    (physicalStateMass V J ell : ℂ) * physicalBareWalkScalar V patterns C ζ K a L n *
      (poolPathResidueExpectation (fun p : PhysicalPrime P => p.2.val) univ (range (n + 1))
        (fun p => (range (n + 1)).filter (fun j => p ∈ physicalMarkedPrimes (L j))) h η : ℝ) =
    (physicalGroupPathMass V groupsᶜ (fun j => C (a j).2.2.1.val) ell n : ℂ) *
      physicalMemoryWalkScalar V patterns C ζ K a L n *
      (poolPathResidueExpectation (fun p : PhysicalPrime P => p.2.val)
        (physicalPrimeGroups P groupsᶜ) (range (n + 1))
        (fun p => (range (n + 1)).filter (fun j => p ∈ physicalMarkedPrimes (L j))) h η : ℝ) *
      (∏ p ∈ physicalPrimeGroups P groups, b p : ℝ) *
      (∏ p ∈ physicalPrimeGroups P groups,
        ghostPhaseRunHistory (fun j => decide (p ∈ physicalMarkedPrimes (L j)))
          (h p) η ((p.2.val : ℝ) * b p)⁻¹ (V p.1) n : ℝ) := by
  classical
  have hp := physical_prime_groups_split groups (fun p : PhysicalPrime P =>
    (∑ r, activeResidueWeight (range (n + 1))
      ((range (n + 1)).filter (fun j => p ∈ physicalMarkedPrimes (L j))) (h p) η r) /
      (p.2.val : ℝ))
  have hm := physical_group_path_mass_split V groups (fun j => C (a j).2.2.1.val) ell n
  have hr := physical_group_residue_run_normalization groups V L
    (fun j => C (a j).2.2.1.val) n h η b hnew hb hb0
  rw [physical_memory_walk_scalar_factor]
  change _ * _ * (poolPathResidueExpectation _ _ _ _ _ _ : ℂ) = _
  have hp' : poolPathResidueExpectation (fun p : PhysicalPrime P => p.2.val) univ
      (range (n + 1)) (fun p => (range (n + 1)).filter (fun j => p ∈ physicalMarkedPrimes (L j))) h η =
    poolPathResidueExpectation (fun p : PhysicalPrime P => p.2.val) (physicalPrimeGroups P groups)
      (range (n + 1)) (fun p => (range (n + 1)).filter (fun j => p ∈ physicalMarkedPrimes (L j))) h η *
    poolPathResidueExpectation (fun p : PhysicalPrime P => p.2.val) (physicalPrimeGroups P groupsᶜ)
      (range (n + 1)) (fun p => (range (n + 1)).filter (fun j => p ∈ physicalMarkedPrimes (L j))) h η := hp
  rw [hp']
  have hm' := congrArg (fun x : ℝ => (x : ℂ)) hm
  have hr' := congrArg (fun x : ℝ => (x : ℂ)) hr
  push_cast at hm' hr' ⊢
  linear_combination physicalMemoryWalkScalar V patterns C ζ K a L n *
      (poolPathResidueExpectation (fun p : PhysicalPrime P => p.2.val) (physicalPrimeGroups P groups)
        (range (n + 1)) (fun p => (range (n + 1)).filter (fun j => p ∈ physicalMarkedPrimes (L j))) h η : ℝ) *
      (poolPathResidueExpectation (fun p : PhysicalPrime P => p.2.val) (physicalPrimeGroups P groupsᶜ)
        (range (n + 1)) (fun p => (range (n + 1)).filter (fun j => p ∈ physicalMarkedPrimes (L j))) h η : ℝ) * hm' +
    (physicalGroupPathMass V groupsᶜ (fun j => C (a j).2.2.1.val) ell n : ℝ) *
      physicalMemoryWalkScalar V patterns C ζ K a L n *
      (poolPathResidueExpectation (fun p : PhysicalPrime P => p.2.val) (physicalPrimeGroups P groupsᶜ)
        (range (n + 1)) (fun p => (range (n + 1)).filter (fun j => p ∈ physicalMarkedPrimes (L j))) h η : ℝ) * hr'
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Empty
variable {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell : ℕ}
  (V : G → ℝ) (C : G → Finset (Fin J)) (hC : ∀ g, C g = ∅)
  (a : PhysicalAuxLabels P C) (L R : PhysicalMarkLists P J ell)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hC in
theorem physical_bare_neutral_empty_cut :
    physicalBarePatternScalar V C 0 (fun _ _ _ => 1) a L R =
      if physicalSharedPrefix L = physicalSharedPrefix R then ((∏ g, 1 / (V g) ^ ell : ℝ) : ℂ) else 0 := by
  have hCe : C = fun _ => ∅ := funext hC
  subst C
  simpa only [physicalCompletionMass, card_empty, Nat.add_zero, mul_one,
    physical_phase_zero_frequency] using
    (physical_bare_empty_prefix V 0 a (fun _ => 1) L R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hC in
theorem physical_D_empty_cut : physicalD C L a = physicalSharedProduct (physicalSharedPrefix L) := by
  have hCe : C = fun _ => ∅ := funext hC
  subst C
  exact physical_D_empty a L
end Empty
section Groups
variable {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell : ℕ}
  (small : G → Prop) (C : G → Finset (Fin J))
  (hC : ∀ g, small g → C g = ∅) (ζ : ℝ)
  (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
end Groups
end Bounty
end
section
open scoped Classical
namespace Bounty
section Reindex
variable {G H I : Type*} (e : G ≃ H) (P : G → Finset ℕ) (J ell : ℕ)
  (patterns : Finset I) (C : I → G → Finset (Fin J))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalEdgeGroupReindex : PhysicalEdgeLabels P J ell patterns C ≃
    PhysicalEdgeLabels (fun h => P (e.symm h)) J ell patterns (fun i h => C i (e.symm h)) :=
  Equiv.prodCongr (physicalPermutationGroupReindex e J ell)
    (Equiv.prodCongr (physicalPermutationGroupReindex e J ell)
      (Equiv.sigmaCongrRight (fun i : patterns => physicalAuxGroupReindex e P J (C i.val))))
variable [Fintype G] [Fintype H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_step_group_reindex (k : I → ℤ)
    (a : PhysicalEdgeLabels P J ell patterns C) (L : PhysicalMarkLists P J ell) :
    physicalBareStep (fun i h => C i (e.symm h)) k
      (physicalEdgeGroupReindex e P J ell patterns C a) (physicalMarkGroupReindex e P J ell L) =
      physicalBareStep C k a L := by
  change k a.2.2.1.val * (physicalD (fun h => C a.2.2.1.val (e.symm h))
    (physicalPermuteLabels (physicalPermutationGroupReindex e J ell a.1)
      (physicalMarkGroupReindex e P J ell L))
    (physicalAuxGroupReindex e P J (C a.2.2.1.val) a.2.2.2) : ℕ) = _
  rw [← physical_permute_group_reindex, physical_D_group_reindex]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_labeled_group_reindex [DecidableEq G] [DecidableEq H]
    (V : G → ℝ) (ζ : I → ℝ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : PhysicalEdgeLabels P J ell patterns C) (L R : PhysicalMarkLists P J ell) :
    physicalBareLabeledScalar (fun h => V (e.symm h)) patterns (fun i h => C i (e.symm h)) ζ
      (fun i => physicalGroupReindexedCoefficient e (C i) (K i))
      (physicalEdgeGroupReindex e P J ell patterns C a)
      (physicalMarkGroupReindex e P J ell L) (physicalMarkGroupReindex e P J ell R) =
      physicalBareLabeledScalar V patterns C ζ K a L R := by
  unfold physicalBareLabeledScalar
  change (Fintype.card (PhysicalPermutations H J ell) : ℂ)⁻¹ *
    (Fintype.card (PhysicalPermutations H J ell) : ℂ)⁻¹ *
      physicalBarePatternScalar (fun h => V (e.symm h)) (fun h => C a.2.2.1.val (e.symm h))
        (ζ a.2.2.1.val) (physicalGroupReindexedCoefficient e (C a.2.2.1.val) (K a.2.2.1.val))
        (physicalAuxGroupReindex e P J (C a.2.2.1.val) a.2.2.2)
        (physicalPermuteLabels (physicalPermutationGroupReindex e J ell a.1)
          (physicalMarkGroupReindex e P J ell L))
        (physicalPermuteLabels (physicalPermutationGroupReindex e J ell a.2.1)
          (physicalMarkGroupReindex e P J ell R)) = _
  rw [← physical_permute_group_reindex, ← physical_permute_group_reindex,
    physical_bare_pattern_group_reindex]
  have hc := physical_permutation_group_reindex_card (J := J) (ell := ell) e
  simp only [← Nat.card_eq_fintype_card] at hc ⊢
  rw [hc]
end Reindex
end Bounty
end
section
open Set Function Filter Complex Real
open ArithmeticFunction (vonMangoldt)
open scoped Chebyshev
namespace Chebyshev
end Chebyshev
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev SmoothedChebyshevIntegrand
    (SmoothingF : ℝ → ℝ) (ε : ℝ) (X : ℝ) : ℂ → ℂ :=
  fun s ↦ (- deriv riemannZeta s) / riemannZeta s *
    mellin (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) s * (X : ℂ) ^ s
open ComplexConjugate
open MeasureTheory
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def I₁ (SmoothingF : ℝ → ℝ) (ε X T : ℝ) : ℂ :=
  (1 / (2 * π * I)) * (I * (∫ t : ℝ in Iic (-T),
      SmoothedChebyshevIntegrand SmoothingF ε X ((1 + (Real.log X)⁻¹) + t * I)))
open Filter Topology
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def strictBuchstabComposites (A B z : ℝ) : Finset ℕ := by
  classical
  exact (roughBand A B z).filter (fun n => ¬ n.Prime ∧ ¬ n.minFac ∣ n / n.minFac)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def strictBuchstabRemainder (A B z : ℝ) : Finset ℕ := by
  classical
  exact (roughBand A B z).filter (fun n => ¬ n.Prime ∧ n.minFac ∣ n / n.minFac)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem strict_buchstab_fiber_image {A B z : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B)
    {p : ℕ} (hp : p.Prime) (hpz : z < (p : ℝ)) :
    (strictBuchstabComposites A B z).filter (fun n => n.minFac = p) =
      (roughBand (max 1 (A / (p : ℝ))) (B / (p : ℝ)) (p : ℝ)).image (fun m => p * m) := by
  classical
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hA0 : 0 ≤ A := by linarith
  have hmax : 0 ≤ max 1 (A / (p : ℝ)) := le_trans (by norm_num) (le_max_left _ _)
  have hBp : 0 ≤ B / (p : ℝ) := div_nonneg hB hpR.le
  ext n
  constructor
  · intro hn
    obtain ⟨hnC, hnp⟩ := mem_filter.mp hn
    obtain ⟨hnR, hnprime, hndiv⟩ := mem_filter.mp hnC
    have hn0 := roughBand_pos hnR
    have hpdiv : p ∣ n := hnp ▸ Nat.minFac_dvd n
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpdiv
    have hmlo : 2 ≤ n / p := hp.two_le.trans (by simpa only [hnp] using Nat.minFac_le_div hn0 hnprime)
    have hnA : A < (n : ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp hnR).1).1
    have hnB : (n : ℝ) ≤ B :=
      (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hnR).1).2).trans (Nat.floor_le hB)
    have hmulR : (p : ℝ) * (n / p : ℕ) = n := by exact_mod_cast hmul
    apply mem_image.mpr
    refine ⟨n / p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩, hmul⟩
    · apply (Nat.floor_lt hmax).mpr
      apply max_lt_iff.mpr
      constructor
      · exact_mod_cast hmlo
      · apply (div_lt_iff₀ hpR).mpr
        nlinarith
    · apply Nat.le_floor
      apply (le_div_iff₀ hpR).mpr
      nlinarith
    · intro q hq
      have hpq : p ≤ q := by
        simpa only [hnp] using buchstab_cofactor_prime_factors n q (by simpa only [hnp] using hq)
      have hpne : p ≠ q := by
        intro he
        apply hndiv
        simpa only [hnp, he] using Nat.dvd_of_mem_primeFactors hq
      exact_mod_cast lt_of_le_of_ne hpq hpne
  · intro hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    have hm0 := roughBand_pos hm
    have hmlo : max 1 (A / (p : ℝ)) < (m : ℝ) :=
      Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp hm).1).1
    have hm1 : m ≠ 1 := by
      have hh := (le_max_left 1 (A / (p : ℝ))).trans_lt hmlo
      intro he
      simp only [he, Nat.cast_one, lt_self_iff_false] at hh
    have hmB : (m : ℝ) ≤ B / (p : ℝ) :=
      (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hm).1).2).trans (Nat.floor_le hBp)
    have hrough := (mem_filter.mp hm).2
    have hmin : (p * m).minFac = p := buchstab_minFac_mul hp hm0.ne'
      (fun q hq => by exact_mod_cast (hrough q hq).le)
    have hpndiv : ¬ p ∣ m := by
      intro hdiv
      have hh := hrough p (hp.mem_primeFactors hdiv hm0.ne')
      exact lt_irrefl _ hh
    have hquot : p * m / p = m := Nat.mul_div_cancel_left m hp.pos
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨?_, Nat.not_prime_mul hp.ne_one hm1, ?_⟩, hmin⟩
    · apply mem_filter.mpr
      refine ⟨mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩
      · apply (Nat.floor_lt hA0).mpr
        have hh := (div_lt_iff₀ hpR).mp ((le_max_right 1 (A / (p : ℝ))).trans_lt hmlo)
        simpa only [Nat.cast_mul, mul_comm] using hh
      · apply Nat.le_floor
        have hh := (le_div_iff₀ hpR).mp hmB
        simpa only [Nat.cast_mul, mul_comm] using hh
      · intro q hq
        rw [Nat.primeFactors_mul hp.ne_zero hm0.ne', hp.primeFactors] at hq
        rcases mem_union.mp hq with hqp | hqm
        · simpa only [mem_singleton.mp hqp] using hpz
        · exact hpz.trans (hrough q hqm)
    · simpa only [hmin, hquot] using hpndiv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem strict_buchstab_composites_count {A B z : ℝ}
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hz : 0 ≤ z) :
    (strictBuchstabComposites A B z).card =
      ∑ p ∈ primeBand z (Real.sqrt B),
        (roughBand (max 1 (A / (p : ℝ))) (B / (p : ℝ)) (p : ℝ)).card := by
  classical
  have hmap : ∀ n ∈ strictBuchstabComposites A B z,
      n.minFac ∈ primeBand z (Real.sqrt B) := by
    intro n hn
    obtain ⟨hnR, hnprime, _⟩ := mem_filter.mp hn
    have hn0 := roughBand_pos hnR
    have hnA : A < (n : ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp hnR).1).1
    have hn1 : n ≠ 1 := by
      intro he
      simp only [he, Nat.cast_one] at hnA
      linarith
    have hp := Nat.minFac_prime hn1
    have hnB : (n : ℝ) ≤ B :=
      (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hnR).1).2).trans (Nat.floor_le hB)
    apply (mem_primeBand_iff hz (Real.sqrt_nonneg _) _).mpr
    refine ⟨hp, (mem_filter.mp hnR).2 n.minFac
      (Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, hn0.ne'⟩), ?_⟩
    apply Real.le_sqrt_of_sq_le
    have hsq : (n.minFac : ℝ) ^ 2 ≤ n := by exact_mod_cast Nat.minFac_sq_le_self hn0 hnprime
    exact hsq.trans hnB
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hpp, hpz, _⟩ := (mem_primeBand_iff hz (Real.sqrt_nonneg _) p).mp hp
  rw [strict_buchstab_fiber_image hA hB hpp hpz]
  exact card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hpp.pos hab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem strict_buchstab_count_with_remainder {A B z : ℝ}
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hz : 0 ≤ z) :
    (roughBand A B z).card = (primeBand (max A z) B).card +
      (∑ p ∈ primeBand z (Real.sqrt B),
        (roughBand (max 1 (A / (p : ℝ))) (B / (p : ℝ)) (p : ℝ)).card) +
      (strictBuchstabRemainder A B z).card := by
  classical
  have hprime := card_filter_add_card_filter_not (s := roughBand A B z) Nat.Prime
  have hcomp := card_filter_add_card_filter_not
    (s := (roughBand A B z).filter (fun n => ¬ n.Prime))
    (fun n => ¬ n.minFac ∣ n / n.minFac)
  have hgood : ((roughBand A B z).filter (fun n => ¬ n.Prime)).filter
      (fun n => ¬ n.minFac ∣ n / n.minFac) = strictBuchstabComposites A B z := by
    simp only [filter_filter, strictBuchstabComposites]
  have hbad : ((roughBand A B z).filter (fun n => ¬ n.Prime)).filter
      (fun n => ¬ ¬ n.minFac ∣ n / n.minFac) = strictBuchstabRemainder A B z := by
    simp only [not_not, filter_filter, strictBuchstabRemainder]
  rw [hgood, hbad, strict_buchstab_composites_count hA hB hz] at hcomp
  rw [prime_part_of_rough_band (by linarith : 0 ≤ A) hB] at hprime
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem strict_buchstab_remainder_subset_nonsquarefree {A B z : ℝ} (hA : 1 ≤ A) :
    strictBuchstabRemainder A B z ⊆ (roughBand A B z).filter (fun n => ¬ Squarefree n) := by
  classical
  intro n hn
  obtain ⟨hnR, _, hdiv⟩ := mem_filter.mp hn
  have hnA : A < (n : ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp hnR).1).1
  have hn1 : n ≠ 1 := by
    intro he
    simp only [he, Nat.cast_one] at hnA
    linarith
  refine mem_filter.mpr ⟨hnR, ?_⟩
  intro hsq
  exact (Nat.squarefree_iff_prime_squarefree.mp hsq) n.minFac (Nat.minFac_prime hn1)
    (Nat.mul_dvd_of_dvd_div (Nat.minFac_dvd n) hdiv)
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_condition_memory_symmetric
    {S G : Type*} [Fintype S] [DecidableEq S] [DecidableEq G]
    {Ps : S → Finset ℕ} {P Z : G → Type*} {J ell B : ℕ} {M : G → ℕ}
    (V : S → ℝ) (q : ℝ)
    (F : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ)
    (hF : ∀ s, ProductMemorySymmetric (fun x => F (s, x)))
    (d : PhysicalSharedLists Ps J) (r : PhysicalResidues Ps) :
    ProductMemorySymmetric (fun x => physicalSmallBigCondition V q F d x r) := by
  intro x g τ
  unfold physicalSmallBigCondition
  apply congrArg (physicalSmallCondition V q r d)
  funext L
  exact hF (r, L) x g τ
end Bounty
end
section
open Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rpow_next_saving_le_half (E L : ℝ) (hL : 2 ≤ L) :
    L ^ (-(E + 1)) ≤ (1 / 2 : ℝ) * L ^ (-E) := by
  have hL0 : 0 < L := by linarith
  rw [show -(E + 1) = -E - 1 by ring, Real.rpow_sub hL0, Real.rpow_one]
  apply (div_le_iff₀ hL0).mpr
  have h := mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hL0.le (-E))
  nlinarith
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigPrefixAction {S X : Type*} [Fintype S]
    {P : S → Finset ℕ} {J : ℕ}
    (E : PhysicalSharedLists P J → X → Type*) [∀ d x, Fintype (E d x)]
    (target : ∀ d x, E d x → X)
    (a : PhysicalResidues P → ∀ d x, E d x → ℂ) (k : X → ℤ)
    (F : PhysicalSharedLists P J → X → PhysicalResidues P → ℂ)
    (d : PhysicalSharedLists P J) (x : X) (r : PhysicalResidues P) : ℂ :=
  ∑ e : E d x, a r d x e *
    F d (target d x e) (physicalTranslateResidues r (k x * (physicalSharedProduct d : ℕ)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_action_invalid {S X : Type*} [Fintype S]
    {P : S → Finset ℕ} {J ell : ℕ}
    (V : S → ℝ) (q ζ : ℝ)
    (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))))
    (κ : PhysicalSharedLists P J → ℂ)
    (E : PhysicalSharedLists P J → X → Type*) [∀ d x, Fintype (E d x)]
    (target : ∀ d x, E d x → X)
    (a : PhysicalResidues P → ∀ d x, E d x → ℂ) (k : X → ℤ)
    (F : PhysicalSmallBigState P J ell X → ℂ) (s : PhysicalSmallBigState P J ell X)
    (h : ¬physicalResidueMarksValid s.1.1 s.1.2) :
    physicalSmallBigAction V q ζ aux κ E target a k F s = 0 := by
  simp only [physicalSmallBigAction, physicalSmallBigEventWeight,
    physicalResidueVertexWeight, if_neg h, zero_mul, Complex.ofReal_zero,
    mul_zero, sum_const_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_pairing
    {S X : Type*} [Fintype S] [dS : DecidableEq S] [Fintype X]
    {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : S → ℝ) (hV : ∀ s, 0 < V s) (q ζ : ℝ) (W : X → ℝ)
    (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))))
    (κ : PhysicalSharedLists P J → ℂ)
    (E : PhysicalSharedLists P J → X → Type*) [∀ d x, Fintype (E d x)]
    (target : ∀ d x, E d x → X)
    (a : PhysicalResidues P → ∀ d x, E d x → ℂ) (k : X → ℤ)
    (u F : PhysicalSmallBigState P J ell X → ℂ) :
    (∑ s, (physicalSmallBigMeasure V W s : ℂ) * (starRingEnd ℂ) (u s) *
      physicalSmallBigAction V q ζ aux κ E target a k F s) =
      ∑ d, ∑ r, ∑ x, (W x : ℂ) *
        (starRingEnd ℂ) (physicalSmallBigCondition V q u d x r) *
        (κ d * physicalPhase ζ (physicalSharedProduct d) *
          physicalSmallBigPrefixAction E target a k (physicalSmallBigCondition V q F) d x r) := by
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  rw [Fintype.sum_prod_type, sum_comm]
  have hx : (∑ x, ∑ s : PhysicalBareResidueState P J ell,
      (physicalSmallBigMeasure V W (s, x) : ℂ) * (starRingEnd ℂ) (u (s, x)) *
        physicalSmallBigAction V q ζ aux κ E target a k F (s, x)) =
      ∑ x, ∑ r, ∑ d, (W x : ℂ) *
        (starRingEnd ℂ) (physicalSmallBigCondition V q u d x r) *
        (κ d * physicalPhase ζ (physicalSharedProduct d) *
          physicalSmallBigPrefixAction E target a k (physicalSmallBigCondition V q F) d x r) := by
    apply sum_congr rfl
    intro x _
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro r _
    have h := physical_small_big_action_bilinear V hV q ζ aux κ E target a k
      (fun L => u ((r, L), x)) F r x
    change _ = _ at h
    have hleft : (∑ L, (physicalSmallBigMeasure V W ((r, L), x) : ℂ) *
        (starRingEnd ℂ) (u ((r, L), x)) *
        physicalSmallBigAction V q ζ aux κ E target a k F ((r, L), x)) =
        (W x : ℂ) * ∑ L, (physicalStateMass V J ell : ℂ) *
          (starRingEnd ℂ) (u ((r, L), x)) *
          physicalSmallBigAction V q ζ aux κ E target a k F ((r, L), x) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro L _
      by_cases hv : physicalResidueMarksValid r L
      · simp only [physicalSmallBigMeasure, if_pos hv, Complex.ofReal_mul]
        ring
      · rw [physical_small_big_action_invalid V q ζ aux κ E target a k F ((r, L), x) hv]
        simp only [mul_zero]
    rw [hleft]
    erw [h]
    simp only [mul_sum, physicalSmallBigCondition, physicalSmallBigPrefixAction]
    apply sum_congr rfl
    intro d _
    ring_nf
  erw [hx]
  calc
    (∑ x, ∑ r, ∑ d, (W x : ℂ) *
      (starRingEnd ℂ) (physicalSmallBigCondition V q u d x r) *
      (κ d * physicalPhase ζ (physicalSharedProduct d) *
        physicalSmallBigPrefixAction E target a k (physicalSmallBigCondition V q F) d x r)) =
      ∑ x, ∑ d, ∑ r, (W x : ℂ) *
      (starRingEnd ℂ) (physicalSmallBigCondition V q u d x r) *
      (κ d * physicalPhase ζ (physicalSharedProduct d) *
        physicalSmallBigPrefixAction E target a k (physicalSmallBigCondition V q F) d x r) := by
      apply sum_congr rfl
      intro x _
      exact sum_comm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      exact sum_comm
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_marks_valid_permute {S : Type*}
    {P : S → Finset ℕ} {J ell : ℕ} (σ : PhysicalPermutations S J ell)
    (r : PhysicalResidues P) (L : PhysicalMarkLists P J ell) :
    physicalResidueMarksValid r (physicalPermuteLabels σ L) ↔ physicalResidueMarksValid r L := by
  constructor
  · intro h g s
    obtain ⟨t, rfl⟩ := (σ g).surjective s
    exact h g t
  · intro h g s
    exact h g (σ g s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalSmallBigPermutation {S X : Type*} {P : S → Finset ℕ} {J ell : ℕ}
    (σ : PhysicalPermutations S J ell) :
    PhysicalSmallBigState P J ell X ≃ PhysicalSmallBigState P J ell X where
  toFun s := ((s.1.1, physicalPermuteLabels σ s.1.2), s.2)
  invFun s := ((s.1.1, physicalPermuteLabels (fun g => (σ g).symm) s.1.2), s.2)
  left_inv s := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext g
        apply Function.Embedding.ext
        intro i
        change s.1.2 g (σ g ((σ g).symm i)) = s.1.2 g i
        rw [Equiv.apply_symm_apply]
    · rfl
  right_inv s := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext g
        apply Function.Embedding.ext
        intro i
        change s.1.2 g ((σ g).symm (σ g i)) = s.1.2 g i
        rw [Equiv.symm_apply_apply]
    · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_vertex_permutation {S : Type*} [Fintype S]
    {P : S → Finset ℕ} {J ell : ℕ} (σ : PhysicalPermutations S J ell)
    (r : PhysicalResidues P) (L : PhysicalMarkLists P J ell) (q : ℝ) :
    physicalResidueVertexWeight (physicalPermuteLabels σ L) q r =
      physicalResidueVertexWeight L q r := by
  simp only [physicalResidueVertexWeight, physical_residue_marks_valid_permute]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_permutation_measure {S X : Type*} [Fintype S]
    {P : S → Finset ℕ} {J ell : ℕ} (V : S → ℝ) (W : X → ℝ)
    (σ : PhysicalPermutations S J ell) (s : PhysicalSmallBigState P J ell X) :
    physicalSmallBigMeasure V W (physicalSmallBigPermutation σ s) =
      physicalSmallBigMeasure V W s := by
  change (if physicalResidueMarksValid s.1.1 (physicalPermuteLabels σ s.1.2)
    then physicalStateMass V J ell * W s.2 else 0) = _
  rw [physical_residue_marks_valid_permute]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_permutation_energy {S X : Type*} [Fintype S] [Fintype X]
    {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : S → ℝ) (W : X → ℝ) (σ : PhysicalPermutations S J ell)
    (f : PhysicalSmallBigState P J ell X → ℂ) :
    physicalSmallBigEnergy V W (fun s => f (physicalSmallBigPermutation σ s)) =
      physicalSmallBigEnergy V W f := by
  rw [← physical_small_big_energy_eq, ← physical_small_big_energy_eq]
  have h := (physicalSmallBigPermutation (P := P) (X := X) σ).sum_comp
    (fun s => physicalSmallBigMeasure V W s * ‖f s‖ ^ 2)
  simpa only [finiteWeightedEnergy, physical_small_big_permutation_measure] using h
end Bounty
end
section
namespace Bounty
open Finset Filter Real MeasureTheory
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def buchstabDepthExtendedKernel (n : ℕ) (w α : ℝ) : ℝ :=
  buchstabDepthDensity n α (max (w/2) (w-α))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_depth_extended_kernel_continuous (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => buchstabDepthExtendedKernel n p.1 p.2)
      {p | 0 < p.1 ∧ 0 < p.2} := by
  apply (buchstab_depth_density_continuous n).comp
    (show ContinuousOn (fun p : ℝ × ℝ => (p.2, max (p.1/2) (p.1-p.2)))
      {p | 0 < p.1 ∧ 0 < p.2} by fun_prop)
  intro p hp
  exact ⟨hp.2, (half_pos hp.1).trans_le (le_max_left _ _)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_depth_extended_kernel_eq (n : ℕ) {w α : ℝ} (hα : α ≤ w/2) :
    buchstabDepthExtendedKernel n w α = buchstabDepthDensity n α (w-α) := by
  unfold buchstabDepthExtendedKernel
  rw [max_eq_right (by linarith)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_depth_extended_integral (n : ℕ) (γ w : ℝ) :
    (∫ α in γ..max γ (w/2), buchstabDepthExtendedKernel n w α/α) =
      buchstabDepthDensity (n+1) γ w-1/w := by
  rw [buchstabDepthDensity, add_sub_cancel_left]
  by_cases hhalf : w/2 ≤ γ
  · simp only [max_eq_left hhalf, intervalIntegral.integral_same]
  · have hhalf' : γ ≤ w/2 := (lt_of_not_ge hhalf).le
    rw [max_eq_right hhalf']
    apply intervalIntegral.integral_congr
    intro α hα
    have hα' : α ≤ w/2 := (show α ∈ Set.Icc γ (w/2) by
      simpa only [Set.uIcc_of_le hhalf'] using hα).2
    change buchstabDepthExtendedKernel n w α/α = buchstabDepthDensity n α (w-α)/α
    rw [buchstab_depth_extended_kernel_eq n hα']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_depth_prime_kernel_uniform_error (n : ℕ)
    {a b γ₀ : ℝ} (ha : 0 < a) (hγ₀ : 0 < γ₀) (hγb : γ₀ < b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ w γ : ℝ, a ≤ w → w ≤ b → γ₀ ≤ γ → γ ≤ w →
      |(∑ p ∈ primeBand (exp (γ*L)) (exp (max γ (w/2)*L)),
        buchstabDepthExtendedKernel n w (log (p : ℝ)/L)/(p : ℝ)) -
        (buchstabDepthDensity (n+1) γ w-1/w)| < ε := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => buchstabDepthExtendedKernel n p.1 p.2)
      ((Set.Icc a b) ×ˢ (Set.Icc γ₀ b)) := by
    apply (buchstab_depth_extended_kernel_continuous n).mono
    intro p hp
    exact ⟨ha.trans_le hp.1.1, hγ₀.trans_le hp.2.1⟩
  filter_upwards [exponential_prime_weighted_reciprocal_uniform_error hγ₀ hγb
    (fun p : ℝ × ℝ => buchstabDepthExtendedKernel n p.1 p.2) hc hε] with L hL
  intro w γ haw hwb hγ hγw
  have hmax : max γ (w/2) ≤ b := max_le (hγw.trans hwb) (by linarith)
  have hh := hL w ⟨haw,hwb⟩ γ (max γ (w/2)) hγ (le_max_left _ _) hmax
  rw [buchstab_depth_extended_integral] at hh
  exact hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_good_cofactor_domain (n : ℕ)
    {a b γ₀ γ w α η δ : ℝ}
    (hη : 0 ≤ η) (haw : a ≤ w) (hwb : w ≤ b) (hγ₀ : γ₀ ≤ γ)
    (hγα : γ ≤ α) (hα : α ≤ w/2-η)
    (htop : w+δ ≤ ((n : ℝ)+3)*γ) :
    a/2 ≤ w-α ∧ w-α ≤ b-γ₀ ∧ γ₀ ≤ α ∧
      2*η ≤ (w-α)-α ∧ w-α+δ ≤ ((n : ℝ)+2)*α := by
  have hn : 0 ≤ (n : ℝ)+3 := by positivity
  have hm := mul_le_mul_of_nonneg_left hγα hn
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · exact hγ₀.trans hγα
  constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exponential_prime_band_short_interval_bound
    {a η ε : ℝ} (ha : 0 < a) (hη : 0 ≤ η) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ u v : ℝ, a ≤ u → u ≤ v → v-u ≤ η →
      primeBandHarmonic (exp (u*L)) (exp (v*L)) ≤ η/a+ε := by
  filter_upwards [exponential_prime_band_harmonic_uniform_error ha hε] with L hL
  intro u v hau huv hwidth
  have hu := ha.trans_le hau
  have hv := hu.trans_le huv
  have hlog : log (v/u) ≤ (v-u)/u := by
    have h := log_le_sub_one_of_pos (div_pos hv hu)
    convert h using 1; field_simp
  have hr : (v-u)/u ≤ η/a := by
    exact (div_le_div_of_nonneg_right hwidth hu.le).trans
      (div_le_div_of_nonneg_left hη ha hau)
  have he := (abs_lt.mp (hL u v hau huv)).2
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exponential_prime_log_coordinate {L p : ℝ} (hL : L ≠ 0) (hp : 0 < p) :
    exp ((log p/L)*L) = p := by rw [div_mul_cancel₀ _ hL, exp_log hp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exponential_cofactor_log_coordinate (w : ℝ) {L p : ℝ}
    (hL : L ≠ 0) (hp : 0 < p) :
    exp (w*L)/p = exp ((w-log p/L)*L) := by
  rw [sub_mul, exp_sub, exponential_prime_log_coordinate hL hp]
end Bounty
end
section
open Finset Filter MeasureTheory
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_grid_strict_step {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (i : ℕ) :
    reciprocalGrid a b N (i : ℕ) < reciprocalGrid a b N ((i : ℕ) + 1) := by
  have hstep := reciprocal_grid_step a b N (i : ℕ)
  have hp : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_grid_log_weight_sum {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {N : ℕ} (hN : 0 < N) :
    (∑ i ∈ range N, Real.log (reciprocalGrid a b N ((i : ℕ) + 1) / reciprocalGrid a b N (i : ℕ))) =
      Real.log (b / a) := by
  have hlog : ∀ i ∈ range N,
      Real.log (reciprocalGrid a b N ((i : ℕ) + 1) / reciprocalGrid a b N (i : ℕ)) =
        Real.log (reciprocalGrid a b N ((i : ℕ) + 1)) - Real.log (reciprocalGrid a b N (i : ℕ)) := by
    intro i hi
    have hleft := ha.trans_le (reciprocal_grid_mem hab hN (mem_range.mp hi).le).1
    have hright := ha.trans_le (reciprocal_grid_mem hab hN (Nat.succ_le_of_lt (mem_range.mp hi))).1
    exact Real.log_div hright.ne' hleft.ne'
  rw [sum_congr rfl hlog, sum_range_adjacent_real_difference (fun i => Real.log (reciprocalGrid a b N (i : ℕ))) N,
    reciprocal_grid_zero, reciprocal_grid_end a b hN,
    Real.log_div (ha.trans_le hab).ne' ha.ne']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_square_reciprocal_grid_oscillation {a b : ℝ} (hab : a < b)
    (F : ℝ × ℝ → ℝ) (hF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc a b))
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ ∀ i : ℕ, i < N →
      ∀ x ∈ Set.Icc (reciprocalGrid a b N (i : ℕ)) (reciprocalGrid a b N ((i : ℕ) + 1)),
        |F (reciprocalGrid a b N (i : ℕ), x) - F (reciprocalGrid a b N (i : ℕ), reciprocalGrid a b N (i : ℕ))| ≤ η ∧
        |F (x, x) - F (reciprocalGrid a b N (i : ℕ), reciprocalGrid a b N (i : ℕ))| ≤ η := by
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff_le.mp hu η hη
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hN0 : 0 < N := by
    have hh : (0 : ℝ) < N := (div_pos (sub_pos.mpr hab) hδ).trans hN
    exact_mod_cast hh
  have hstep : (b - a) / (N : ℝ) ≤ δ := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hN0)).mpr
    have hh := (div_lt_iff₀ hδ).mp hN
    nlinarith
  refine ⟨N, hN0, ?_⟩
  intro i hi x hx
  have hleft := reciprocal_grid_mem hab.le hN0 hi.le
  have hright := reciprocal_grid_mem hab.le hN0 (Nat.succ_le_of_lt hi)
  have hxmem : x ∈ Set.Icc a b := ⟨hleft.1.trans hx.1, hx.2.trans hright.2⟩
  have hd : dist x (reciprocalGrid a b N (i : ℕ)) ≤ δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    calc
      _ ≤ reciprocalGrid a b N ((i : ℕ) + 1) - reciprocalGrid a b N (i : ℕ) := sub_le_sub_right hx.2 _
      _ = (b - a) / (N : ℝ) := reciprocal_grid_step a b N (i : ℕ)
      _ ≤ δ := hstep
  constructor
  · have hh := hclose (reciprocalGrid a b N (i : ℕ), x) ⟨hleft, hxmem⟩
      (reciprocalGrid a b N (i : ℕ), reciprocalGrid a b N (i : ℕ)) ⟨hleft, hleft⟩
      (by simpa only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)] using hd)
    simpa only [Real.dist_eq] using hh
  · have hh := hclose (x, x) ⟨hxmem, hxmem⟩
      (reciprocalGrid a b N (i : ℕ), reciprocalGrid a b N (i : ℕ)) ⟨hleft, hleft⟩
      (by simpa only [Prod.dist_eq, max_self] using hd)
    simpa only [Real.dist_eq] using hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_bin_density_continuous {b q : ℝ} (hb : 0 < b) (hq : q ≤ 1 / 2) :
    ContinuousOn (fun p : ℝ × ℝ => buchstabDensity p.1 (1 - p.2))
      (Set.Icc b q ×ˢ Set.Icc b q) := by
  apply buchstab_density_continuous.comp
    (show ContinuousOn (fun p : ℝ × ℝ => (p.1, 1 - p.2))
      (Set.Icc b q ×ˢ Set.Icc b q) by fun_prop)
  intro p hp
  exact ⟨hb.trans_le hp.1.1, by linarith [hp.2.2]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_grid_added_sample_bound (f : ℝ → ℝ) {b q η : ℝ}
    (hb : 0 < b) (hbq : b ≤ q) (hη : 0 ≤ η) (hf : ContinuousOn f (Set.Icc b q))
    {N : ℕ} (hN : 0 < N)
    (hosc : ∀ i : ℕ, i < N → ∀ α ∈ Set.Icc (reciprocalGrid b q N i) (reciprocalGrid b q N (i + 1)),
      |f α - f (reciprocalGrid b q N i)| ≤ η) :
    (∑ i ∈ range N, (f (reciprocalGrid b q N i) + η) *
      Real.log (reciprocalGrid b q N (i + 1) / reciprocalGrid b q N i)) ≤
        (∫ α in b..q, f α / α) + (η / b) * (q - b) + η * Real.log (q / b) := by
  have happ := reciprocal_grid_integral_approximation f hb hbq hη hf hN hosc
  simp only [add_mul, sum_add_distrib]
  rw [← mul_sum, reciprocal_grid_log_weight_sum hb hbq hN]
  have hh := (abs_le.mp happ).1
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_mesh_error_budget {b q ε : ℝ} (hb : 0 < b) (hbq : b < q) (hε : 0 < ε) :
    let η := ε / ((q - b) / b + |Real.log (q / b)| + 1)
    0 < η ∧ (η / b) * (q - b) + η * Real.log (q / b) ≤ ε := by
  let C := (q - b) / b + |Real.log (q / b)| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let η := ε / C
  have hη : 0 < η := div_pos hε hC
  refine ⟨hη, ?_⟩
  change (η / b) * (q - b) + η * Real.log (q / b) ≤ ε
  have heq : η * C = ε := by dsimp [η]; field_simp
  calc
    _ ≤ η * C := by
      have hh := mul_le_mul_of_nonneg_left (le_abs_self (Real.log (q / b))) hη.le
      dsimp [C]
      calc
        _ = η * ((q - b) / b) + η * Real.log (q / b) := by ring
        _ ≤ η * ((q - b) / b) + η * |Real.log (q / b)| := add_le_add le_rfl hh
        _ ≤ η * ((q - b) / b + |Real.log (q / b)| + 1) := by nlinarith
    _ = ε := heq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_buchstab_upper_mesh {b q ε : ℝ}
    (hb : 0 < b) (hbq : b < q) (hq : q ≤ 1 / 2) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∃ M : Fin N → ℝ,
      (∀ i : Fin N,
        reciprocalGrid b q N (i : ℕ) < reciprocalGrid b q N ((i : ℕ) + 1) ∧ 0 < M i ∧
        ∀ α ∈ Set.Icc (reciprocalGrid b q N (i : ℕ)) (reciprocalGrid b q N ((i : ℕ) + 1)),
          buchstabDensity (reciprocalGrid b q N (i : ℕ)) (1 - α) ≤ M i) ∧
      (∑ i : Fin N, M i * Real.log (reciprocalGrid b q N ((i : ℕ) + 1) / reciprocalGrid b q N (i : ℕ))) ≤
        (∫ α in b..q, buchstabDensity α (1 - α) / α) + ε := by
  let F : ℝ × ℝ → ℝ := fun p => buchstabDensity p.1 (1 - p.2)
  let f : ℝ → ℝ := fun α => buchstabDensity α (1 - α)
  have hF : ContinuousOn F (Set.Icc b q ×ˢ Set.Icc b q) := buchstab_bin_density_continuous hb hq
  have hf : ContinuousOn f (Set.Icc b q) :=
    hF.comp (f := fun α : ℝ => (α, α))
      (continuousOn_id.prodMk continuousOn_id) (fun α hα => ⟨hα, hα⟩)
  let η : ℝ := ε / ((q - b) / b + |Real.log (q / b)| + 1)
  have hbudget : 0 < η ∧ (η / b) * (q - b) + η * Real.log (q / b) ≤ ε :=
    reciprocal_mesh_error_budget hb hbq hε
  obtain ⟨N, hN, hosc⟩ := exists_square_reciprocal_grid_oscillation hbq F hF hbudget.1
  let M : Fin N → ℝ := fun i => f (reciprocalGrid b q N (i : ℕ)) + η
  refine ⟨N, hN, M, ?_, ?_⟩
  · intro i
    have hi := reciprocal_grid_mem hbq.le hN i.isLt.le
    have hleft0 : 0 < reciprocalGrid b q N (i : ℕ) := hb.trans_le hi.1
    have hlast0 : 0 < 1 - reciprocalGrid b q N (i : ℕ) := by linarith [hi.2]
    refine ⟨reciprocal_grid_strict_step hbq hN (i : ℕ), ?_, ?_⟩
    · change 0 < buchstabDensity (reciprocalGrid b q N (i : ℕ)) (1 - reciprocalGrid b q N (i : ℕ)) + η
      exact add_pos (buchstab_density_pos hleft0 hlast0) hbudget.1
    · intro α hα
      have hh := (abs_le.mp (hosc (i : ℕ) i.isLt α hα).1).2
      change buchstabDensity (reciprocalGrid b q N (i : ℕ)) (1 - α) ≤
        buchstabDensity (reciprocalGrid b q N (i : ℕ)) (1 - reciprocalGrid b q N (i : ℕ)) + η
      change buchstabDensity (reciprocalGrid b q N (i : ℕ)) (1 - α) -
        buchstabDensity (reciprocalGrid b q N (i : ℕ)) (1 - reciprocalGrid b q N (i : ℕ)) ≤ η at hh
      linarith only [hh]
  · have hh := reciprocal_grid_added_sample_bound f hb hbq.le hbudget.1.le hf hN
      (fun i hi α hα => (hosc i hi α hα).2)
    change (∑ i : Fin N, (f (reciprocalGrid b q N (i : ℕ)) + η) *
      Real.log (reciprocalGrid b q N ((i : ℕ) + 1) / reciprocalGrid b q N (i : ℕ))) ≤
      (∫ α in b..q, f α / α) + ε
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
      (f (reciprocalGrid b q N i) + η) * Real.log (reciprocalGrid b q N (i + 1) / reciprocalGrid b q N i)) N]
    linarith [hbudget.2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_partial_kernel_integral_le {b q : ℝ}
    (hb : 0 < b) (hbq : b ≤ q) (hq : q ≤ 1 / 2) :
    (∫ α in b..q, buchstabDensity α (1 - α) / α) ≤ buchstabDensity b 1 - 1 := by
  have hnonneg : ∀ᵐ α ∂volume.restrict (Set.Ioc b (1 / 2 : ℝ)),
      0 ≤ buchstabDensity α (1 - α) / α := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    apply Filter.Eventually.of_forall
    intro α hα
    have hα0 : 0 < α := hb.trans hα.1
    have hlast : 0 < 1 - α := by linarith [hα.2]
    exact div_nonneg (buchstab_density_nonneg hα0 hlast) hα0.le
  have hmono := intervalIntegral.integral_mono_interval (a := b) (b := q)
    (c := b) (d := (1 / 2 : ℝ)) le_rfl hbq hq hnonneg
    (buchstab_density_kernel_intervalIntegrable (w := 1) hb (hbq.trans hq))
  rw [buchstab_density_integral_identity hb (hbq.trans hq)] at hmono
  exact hmono
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_buchstab_upper_mesh_density_bound {b q ε : ℝ}
    (hb : 0 < b) (hbq : b < q) (hq : q ≤ 1 / 2) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∃ M : Fin N → ℝ,
      (∀ i : Fin N,
        reciprocalGrid b q N (i : ℕ) < reciprocalGrid b q N ((i : ℕ) + 1) ∧ 0 < M i ∧
        ∀ α ∈ Set.Icc (reciprocalGrid b q N (i : ℕ)) (reciprocalGrid b q N ((i : ℕ) + 1)),
          buchstabDensity (reciprocalGrid b q N (i : ℕ)) (1 - α) ≤ M i) ∧
      (∑ i : Fin N, M i * Real.log (reciprocalGrid b q N ((i : ℕ) + 1) / reciprocalGrid b q N (i : ℕ))) ≤
        buchstabDensity b 1 - 1 + ε := by
  obtain ⟨N, hN, M, hbins, hsum⟩ := exists_buchstab_upper_mesh hb hbq hq hε
  refine ⟨N, hN, M, hbins, ?_⟩
  exact hsum.trans (add_le_add (buchstab_partial_kernel_integral_le hb hbq.le hq) le_rfl)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {S X : Type*} [Fintype S] [Fintype X]
  {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
  (V : S → ℝ) (W : X → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_sqrt_energy_eq_norm
    (F : PhysicalSmallBigState P J ell X → ℂ) :
    Real.sqrt (physicalSmallBigEnergy V W F) =
      cleanActiveNorm (physicalSmallBigMeasure V W) F := by
  rw [← physical_small_big_energy_eq]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_norm_le_of_energy
    (H K : ℝ) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (F output : PhysicalSmallBigState P J ell X → ℂ)
    (h : physicalSmallBigEnergy V W output ≤ H ^ 2 * K * physicalSmallBigEnergy V W F) :
    cleanActiveNorm (physicalSmallBigMeasure V W) output ≤
      H * Real.sqrt K * cleanActiveNorm (physicalSmallBigMeasure V W) F := by
  have hs := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_mul (mul_nonneg (sq_nonneg H) hK), Real.sqrt_mul (sq_nonneg H),
    Real.sqrt_sq hH, physical_small_big_sqrt_energy_eq_norm,
    physical_small_big_sqrt_energy_eq_norm] at hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_dirty_energy_of_components
    (hV : ∀ s, 0 < V s) (hW : ∀ x, 0 ≤ W x)
    (F output promotion storage : PhysicalSmallBigState P J ell X → ℂ)
    (δ K : ℝ)
    (hdom : ∀ s, ‖output s‖ ≤ ‖promotion s + storage s‖)
    (hprom : physicalSmallBigEnergy V W promotion ≤ δ * K * physicalSmallBigEnergy V W F)
    (hstore : physicalSmallBigEnergy V W storage ≤ δ * K * physicalSmallBigEnergy V W F) :
    physicalSmallBigEnergy V W output ≤ 4 * δ * K * physicalSmallBigEnergy V W F := by
  have h := (finiteWeightedEnergy_le_of_norm_le (physicalSmallBigMeasure V W)
    (physical_small_big_measure_nonneg V hV W hW) output
    (fun s => promotion s + storage s) hdom).trans
      (finite_weighted_energy_add_le_two (physicalSmallBigMeasure V W)
        (physical_small_big_measure_nonneg V hV W hW) promotion storage)
  simp only [physical_small_big_energy_eq] at h
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_clean_rare_norm_le
    (hV : ∀ s, 0 < V s) (hW : ∀ x, 0 ≤ W x)
    (F output clean dirty : PhysicalSmallBigState P J ell X → ℂ)
    (hdecomp : output = clean + dirty) (εclean εdirty : ℝ)
    (hc : cleanActiveNorm (physicalSmallBigMeasure V W) clean ≤
      εclean * cleanActiveNorm (physicalSmallBigMeasure V W) F)
    (hd : cleanActiveNorm (physicalSmallBigMeasure V W) dirty ≤
      εdirty * cleanActiveNorm (physicalSmallBigMeasure V W) F) :
    cleanActiveNorm (physicalSmallBigMeasure V W) output ≤
      (εclean + εdirty) * cleanActiveNorm (physicalSmallBigMeasure V W) F := by
  rw [hdecomp]
  exact (clean_active_norm_add_le (physicalSmallBigMeasure V W)
    (physical_small_big_measure_nonneg V hV W hW) clean dirty).trans
      ((add_le_add hc hd).trans_eq (by ring))
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable
  {S X Q : Type*}
  [sharedInstance1 : Fintype S]
  [sharedInstance2 : Fintype X]
  [sharedInstance3 : Fintype Q]
  {P : S → Finset ℕ}
  [sharedInstance5 : ∀ p : PhysicalPrime P, NeZero p.2.val]
  {J ell : ℕ}
  (V : S → ℝ)
  (hV : ∀ s, 0 < V s)
  (W : X → ℝ)
  (hW : ∀ x, 0 ≤ W x)
  (π : Q → ℝ)
  (hπ : ∀ a, 0 ≤ π a)
  (hmass : ∑ a, π a ≤ 1)
  (output : Q → PhysicalSmallBigState P J ell X → ℂ)
include S X Q sharedInstance1 sharedInstance2 sharedInstance3 P sharedInstance5 J ell V hV W hW π hπ hmass output
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_subprobability_energy_le
     :
    physicalSmallBigEnergy V W (fun s => ∑ a, (π a : ℂ) * output a s) ≤
      ∑ a, π a * physicalSmallBigEnergy V W (output a) := by
  simpa only [physical_small_big_energy_eq] using
    finite_subprobability_average_energy_le π (physicalSmallBigMeasure V W)
      hπ hmass (physical_small_big_measure_nonneg V hV W hW) output
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_auxiliary_energy_bound
    (F : PhysicalSmallBigState P J ell X → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ a, physicalSmallBigEnergy V W (output a) ≤ K * physicalSmallBigEnergy V W F) :
    physicalSmallBigEnergy V W (fun s => ∑ a, (π a : ℂ) * output a s) ≤
      K * physicalSmallBigEnergy V W F := by
  have hEF : 0 ≤ physicalSmallBigEnergy V W F := by
    rw [← physical_small_big_energy_eq]
    exact sum_nonneg fun s _ => mul_nonneg
      (physical_small_big_measure_nonneg V hV W hW s) (sq_nonneg ‖F s‖)
  calc
    _ ≤ ∑ a, π a * physicalSmallBigEnergy V W (output a) :=
      physical_small_big_subprobability_energy_le V hV W hW π hπ hmass output
    _ ≤ ∑ a, π a * (K * physicalSmallBigEnergy V W F) :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hbound a) (hπ a)
    _ = (∑ a, π a) * (K * physicalSmallBigEnergy V W F) := (sum_mul ..).symm
    _ ≤ 1 * (K * physicalSmallBigEnergy V W F) :=
      mul_le_mul_of_nonneg_right hmass (mul_nonneg hK hEF)
    _ = _ := one_mul _
end
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem divisor_square_cross_moment {α : Type*} [DecidableEq α]
    (S : Finset α) (f g : α → ℕ) (M N : ℕ)
    (hf : Set.InjOn f S) (hg : Set.InjOn g S)
    (hM : ∀ x ∈ S, f x ≤ M) (hN : ∀ x ∈ S, g x ≤ N) :
    (∑ x ∈ S, ((f x).divisors.card : ℝ) ^ 2 * ((g x).divisors.card : ℝ) ^ 2) ≤
      Real.sqrt ((M : ℝ) * (1 + Real.log M) ^ 15) *
        Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 15) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt S
    (fun x => ((f x).divisors.card : ℝ) ^ 2) (fun x => ((g x).divisors.card : ℝ) ^ 2)
  simp only [← pow_mul, show 2 * 2 = 4 by omega] at h
  apply h.trans
  apply mul_le_mul
  · exact Real.sqrt_le_sqrt (divisor_fourth_moment_injective S f M hf hM)
  · exact Real.sqrt_le_sqrt (divisor_fourth_moment_injective S g N hg hN)
  · positivity
  · positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonnegative_one_three_le_fourths {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  rcases le_total a b with hab | hba
  · calc
      _ ≤ b * b ^ 3 := mul_le_mul_of_nonneg_right hab (pow_nonneg hb _)
      _ = b ^ 4 := by ring
      _ ≤ _ := le_add_of_nonneg_left (pow_nonneg ha _)
  · calc
      _ ≤ a * a ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hba _) ha
      _ = a ^ 4 := by ring
      _ ≤ _ := le_add_of_nonneg_right (pow_nonneg hb _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem divisor_adjacent_cross_moment (N : ℕ) :
    (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) * ((n - 1).divisors.card : ℝ) ^ 3) ≤
      2 * (N : ℝ) * (1 + Real.log N) ^ 15 := by
  have hshift := divisor_fourth_moment_injective (Icc 1 N) (fun n => n - 1) N
    (by
      intro a ha b hb hab
      simp only [mem_coe, mem_Icc] at ha hb
      change a - 1 = b - 1 at hab
      omega)
    (by intro n hn; exact (Nat.sub_le n 1).trans (mem_Icc.mp hn).2)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) ^ 4 +
        ((n - 1).divisors.card : ℝ) ^ 4) := by
      apply sum_le_sum
      intro n _
      exact nonnegative_one_three_le_fourths (by positivity) (by positivity)
    _ = (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 4) +
        ∑ n ∈ Icc 1 N, ((n - 1).divisors.card : ℝ) ^ 4 := sum_add_distrib
    _ ≤ (N : ℝ) * (1 + Real.log N) ^ 15 + (N : ℝ) * (1 + Real.log N) ^ 15 :=
      (add_le_add) (divisor_fourth_moment N) hshift
    _ = _ := by ring
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def shiftedFactorPairs (T : Finset ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact T.biUnion (fun u => (2*u+1).divisors.image (fun d => (d,(2*u+1)/d)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_shifted_factor_pairs_iff (T : Finset ℕ) (v : ℕ × ℕ) :
    v ∈ shiftedFactorPairs T ↔ ∃ u ∈ T, v.1*v.2=2*u+1 := by
  classical
  constructor
  · intro hv
    obtain ⟨u,hu,hv'⟩ := mem_biUnion.mp hv
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv'
    refine ⟨u,hu,?_⟩
    exact Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  · rintro ⟨u,hu,hprod⟩
    apply mem_biUnion.mpr
    refine ⟨u,hu,mem_image.mpr ⟨v.1,?_,?_⟩⟩
    · exact Nat.mem_divisors.mpr ⟨hprod ▸ dvd_mul_right v.1 v.2,by omega⟩
    · have hp : 0 < v.1 := by nlinarith only [hprod]
      apply Prod.ext
      · rfl
      · change (2*u+1)/v.1=v.2
        rw [← hprod, Nat.mul_div_right _ hp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_factor_pair_properties (T : Finset ℕ) {v : ℕ × ℕ}
    (hv : v ∈ shiftedFactorPairs T) :
    0 < v.1 ∧ 0 < v.2 ∧ shiftedPairIndex v ∈ T ∧
      v.1*v.2=2*shiftedPairIndex v+1 := by
  obtain ⟨u,hu,hprod⟩ := (mem_shifted_factor_pairs_iff T v).mp hv
  have hindex : shiftedPairIndex v=u := by unfold shiftedPairIndex; rw [hprod]; omega
  rw [hindex]
  exact ⟨by nlinarith only [hprod],by nlinarith only [hprod],hu,hprod⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_buchstab_pairs_subset_factor_pairs (T : Finset ℕ) (z : ℝ)
    (hT : ∀ u ∈ T, 0 < u) : shiftedBuchstabPairs T z ⊆ shiftedFactorPairs T := by
  intro v hv
  have h := shifted_buchstab_pair_properties T z hT hv
  exact (mem_shifted_factor_pairs_iff T v).mpr ⟨shiftedPairIndex v,h.2.2.1,h.2.2.2.1⟩
end Bounty
end
section
open Finset Classical
namespace Bounty
section Norm
variable {K X : Type*} (E : K → X → Type*) [∀ k x, Fintype (E k x)]
    (target : ∀ k x, E k x → X) (w : ∀ k x, E k x → ℝ)
    (steps : List K) (Q : ∀ x, FiniteEventPath E target steps x → Prop)
    (phase : ∀ x, FiniteEventPath E target steps x → ℂ)
    (hphase : ∀ x p, ‖phase x p‖ ≤ 1) (f : X → ℂ) (x : X)
include hphase
end Norm
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem natural_log_mono {a b : ℕ} (hab : a ≤ b) : Real.log a ≤ Real.log b := by
  by_cases ha : a = 0
  · simpa [ha] using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha) (by exact_mod_cast hab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem divisor_fourth_moment_quotient (S : Finset ℕ) (d N : ℕ)
    (hdiv : ∀ n ∈ S, d ∣ n) (hN : ∀ n ∈ S, n ≤ N) :
    (∑ n ∈ S, ((n / d).divisors.card : ℝ) ^ 4) ≤
      ((N : ℝ) / d) * (1 + Real.log N) ^ 15 := by
  by_cases hd : d = 0
  · simp [hd]
  have hmoment := divisor_fourth_moment_injective S (fun n => n / d) (N / d)
    (by
      intro a ha b hb hab
      have hae := Nat.mul_div_cancel' (hdiv a ha)
      have hbe := Nat.mul_div_cancel' (hdiv b hb)
      dsimp at hab
      rw [hab, hbe] at hae
      exact hae.symm)
    (by intro n hn; exact Nat.div_le_div_right (hN n hn))
  apply hmoment.trans
  apply mul_le_mul
  · exact Nat.cast_div_le
  · exact pow_le_pow_left₀ (by positivity) (by
      linarith [natural_log_mono (Nat.div_le_self N d)]) 15
  · positivity
  · positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_pool_free_part_divisors_le (P : Finset ℕ) (n : ℕ) :
    (primePoolFreePart P n).divisors.card ≤ n.divisors.card := by
  by_cases hn : n = 0
  · simp [hn, primePoolFreePart]
  · apply card_le_card
    exact Nat.divisors_subset_of_dvd hn
      (Nat.div_dvd_of_dvd (primePoolPart_dvd P n))
section
variable
  (P : Finset ℕ)
  (α β γ : ℕ → ℂ)
  {A B C : ℝ}
  (hA : 0 ≤ A)
  (hB : 0 ≤ B)
  (hC : 0 ≤ C)
  (hα : ∀ m, ‖α m‖ ≤ A)
  (hβ : ∀ p, ‖β p‖ ≤ B)
  (hγ : ∀ r, ‖γ r‖ ≤ C)
include P α β γ A B C hA hB hC hα hβ hγ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_triple_endpoint_norm_divisors
    (n : ℕ) :
    ‖invariantTripleEndpoint P α β γ n‖ ≤
      A * B * C * (n.divisors.card : ℝ) ^ 2 := by
  apply (invariant_triple_endpoint_norm_le P α β γ hA hB hC hα hβ hγ n).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast prime_pool_free_part_divisors_le P n) 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_triple_endpoint_divisible_energy
    (S : Finset ℕ) (d N : ℕ) (hd : d ∈ Nat.factoredNumbers P)
    (hdiv : ∀ n ∈ S, d ∣ n) (hN : ∀ n ∈ S, n ≤ N) :
    (∑ n ∈ S, ‖invariantTripleEndpoint P α β γ n‖ ^ 2) ≤
      (A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15 / d := by
  have hnorm (n : ℕ) (hn : n ∈ S) :
      ‖invariantTripleEndpoint P α β γ n‖ ^ 2 ≤
        (A * B * C) ^ 2 * ((n / d).divisors.card : ℝ) ^ 4 := by
    have he := invariant_triple_endpoint_mul_supported hd α β γ (n / d)
    rw [Nat.mul_div_cancel' (hdiv n hn)] at he
    rw [he]
    have hb := invariant_triple_endpoint_norm_divisors P α β γ hA hB hC hα hβ hγ (n / d)
    calc
      _ ≤ (A * B * C * ((n / d).divisors.card : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = _ := by ring
  calc
    _ ≤ ∑ n ∈ S, (A * B * C) ^ 2 * ((n / d).divisors.card : ℝ) ^ 4 :=
      sum_le_sum hnorm
    _ = (A * B * C) ^ 2 * ∑ n ∈ S, ((n / d).divisors.card : ℝ) ^ 4 :=
      (mul_sum ..).symm
    _ ≤ (A * B * C) ^ 2 * (((N : ℝ) / d) * (1 + Real.log N) ^ 15) :=
      mul_le_mul_of_nonneg_left (divisor_fourth_moment_quotient S d N hdiv hN) (sq_nonneg _)
    _ = _ := by ring
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_energy_by_small
    {S X : Type*} [Fintype S] [Fintype X]
    {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : S → ℝ) (W : X → ℝ) (F : PhysicalSmallBigState P J ell X → ℂ) :
    physicalSmallBigEnergy V W F =
      ∑ s : PhysicalBareResidueState P J ell,
        (if physicalResidueMarksValid s.1 s.2 then physicalStateMass V J ell else 0) *
          finiteWeightedEnergy W (fun x => F (s, x)) := by
  rw [← physical_small_big_energy_eq]
  unfold finiteWeightedEnergy
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  unfold physicalSmallBigMeasure
  split_ifs <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_fiber_energy_le
    {S X : Type*} [Fintype S] [Fintype X]
    {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : S → ℝ) (hV : ∀ s, 0 < V s) (W : X → ℝ)
    (F output : PhysicalSmallBigState P J ell X → ℂ) (K : ℝ)
    (hbound : ∀ s, finiteWeightedEnergy W (fun x => output (s, x)) ≤
      K * finiteWeightedEnergy W (fun x => F (s, x))) :
    physicalSmallBigEnergy V W output ≤ K * physicalSmallBigEnergy V W F := by
  rw [physical_small_big_energy_by_small, physical_small_big_energy_by_small, mul_sum]
  apply sum_le_sum
  intro s _
  have hs : 0 ≤ if physicalResidueMarksValid s.1 s.2 then physicalStateMass V J ell else 0 := by
    split_ifs
    · exact (physical_state_mass_pos V hV J ell).le
    · exact le_rfl
  exact (mul_le_mul_of_nonneg_left (hbound s) hs).trans_eq (by ring)
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_sum_le_of_injective_nonneg {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] (f : I → J) (hf : Function.Injective f)
    (g : J → ℝ) (hg : ∀ j, 0 ≤ g j) : (∑ i, g (f i)) ≤ ∑ j, g j := by
  rw [← sum_image (fun i _ j _ h => hf h)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hg j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_allocation_room {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (hlog : 0 < log L) {r jStar : ℕ} (hr : 6 ≤ r)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot) :
    SmoothAllocationRoom ((candidateQIndices c L).card*r)
      (fun i => log (candidateAllocationValue c L r jStar x i))
      (fun i => c*L/2^(candidateAllocationOrder c L r i).1.val)
      (candidateAllocationActive c L r jStar) (88*log L) := by
  classical
  have hval (i : Fin ((candidateQIndices c L).card*r)) :=
    candidate_Q_slot_log_bounds c L r jStar (candidateAllocationOrder c L r i) (x _).property
  have hv0 (i : Fin ((candidateQIndices c L).card*r)) :
      0 ≤ log (candidateAllocationValue c L r jStar x i) := by
    exact (by positivity : (0 : ℝ) ≤ c*L/2^(candidateAllocationOrder c L r i).1.val).trans
      (hval i).1.le
  have hfuture0 (i : Fin ((candidateQIndices c L).card*r)) :
      0 ≤ smoothAllocationFuture _ (fun k => log (candidateAllocationValue c L r jStar x k))
        (candidateAllocationActive c L r jStar) i := by
    apply sum_nonneg
    intro k hk
    split_ifs
    · exact hv0 k
    · rfl
  apply smooth_allocation_room_of_future_bound
  intro i hai
  let j := (candidateAllocationOrder c L r i).1.val
  let J := ⌊log (c*L/(20*log L))/log 2⌋₊
  have hj : j ≤ J := (mem_Icc.mp (candidateAllocationOrder c L r i).1.property).2
  have hs : 0 < c*L/2^j := by positivity
  have hv : log (candidateAllocationValue c L r jStar x i) ≤ (6/5 : ℝ)*(c*L/2^j) := by
    simpa only [candidateAllocationValue, j, mul_div_assoc] using (hval i).2
  by_cases hjlt : j < J
  · let next : candidateQIndices c L := ⟨j+1, mem_Icc.mpr ⟨Nat.zero_le _, hjlt⟩⟩
    let f : Fin 5 → Fin ((candidateQIndices c L).card*r) := fun k =>
      (candidateAllocationOrder c L r).symm (next, ⟨k.val+1, by have hk := k.isLt; omega⟩)
    have hf : Function.Injective f := by
      intro k k' h
      have hh := congrArg (candidateAllocationOrder c L r) h
      simp only [f, Equiv.apply_symm_apply] at hh
      have he := congrArg (fun z : (candidateQIndices c L) × Fin r => z.2.val) hh
      apply Fin.ext
      dsimp at he
      omega
    have hfi (k : Fin 5) : i < f k := by
      apply candidate_allocation_band_strict
      simp only [f, Equiv.apply_symm_apply, next]
      exact Nat.lt_succ_self j
    have hfa (k : Fin 5) : candidateAllocationActive c L r jStar (f k) = true := by
      simp [candidateAllocationActive, f]
    let g : Fin ((candidateQIndices c L).card*r) → ℝ := fun k =>
      if i < k ∧ candidateAllocationActive c L r jStar k = true
      then log (candidateAllocationValue c L r jStar x k) else 0
    have hg (k) : 0 ≤ g k := by
      dsimp [g]
      split_ifs
      · exact hv0 k
      · rfl
    have hlow (k : Fin 5) : c*L/2^(j+1) ≤ g (f k) := by
      dsimp only [g]
      rw [if_pos ⟨hfi k,hfa k⟩]
      have hh := (hval (f k)).1.le
      simpa only [candidateAllocationValue, f, Equiv.apply_symm_apply, next] using hh
    have hsum : 5*(c*L/2^(j+1)) ≤ smoothAllocationFuture _
        (fun k => log (candidateAllocationValue c L r jStar x k))
        (candidateAllocationActive c L r jStar) i := by
      have hh := (sum_le_sum (fun k (_ : k ∈ (univ : Finset (Fin 5))) => hlow k)).trans
        (finite_sum_le_of_injective_nonneg f hf g hg)
      simpa only [smoothAllocationFuture, g, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using hh
    have he : c*L/2^(j+1) = (c*L/2^j)/2 := by rw [pow_succ, div_mul_eq_div_div]
    rw [he] at hsum
    change log (candidateAllocationValue c L r jStar x i)+c*L/2^j ≤ _
    nlinarith
  · have hjEq : j = J := Nat.le_antisymm hj (Nat.le_of_not_gt hjlt)
    have hlast := candidate_last_band_scale_lt hc hL hlog
    change c*L/2^J < 40*log L at hlast
    rw [← hjEq] at hlast
    have hnonneg := hfuture0 i
    change log (candidateAllocationValue c L r jStar x i)+c*L/2^j ≤ _
    nlinarith
end Bounty
end
section
namespace Bounty
section
variable
  {m : ℕ}
  {k : ℤ}
  {W : ℝ}
  (hm : 0 < m)
  (hk : k ≠ 0)
  (hrough : ∀ p ∈ m.primeFactors, W < (p : ℝ))
include m k W hm hk hrough
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_rough_coprime_natAbs
    (hsmall : (k.natAbs : ℝ) ≤ W) : Nat.Coprime m k.natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpk
  have hlarge := hrough p (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩)
  have hle : p ≤ k.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hk) hpk
  have hle' : (p : ℝ) ≤ k.natAbs := by exact_mod_cast hle
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_rough_coprime_determinant
    (hsmall : |(k : ℝ)| ≤ W) : IsCoprime (m : ℤ) k := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  apply typeII_rough_coprime_natAbs hm hk hrough
  have habs : (k.natAbs : ℝ) = |(k : ℝ)| := by
    simpa only [Int.cast_abs, Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs k)
  rwa [habs]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_determinant_abs_le_of_difference {m m' e : ℕ} {k : ℤ} {E D : ℝ}
    (hE : 0 < E) (he : E ≤ (e : ℝ))
    (hdiff : |(m' : ℝ) - m| ≤ D)
    (hdet : (m' : ℤ) - m = 2 * e * k) : |(k : ℝ)| ≤ D / (2 * E) := by
  have hid : (m' : ℝ) - m = 2 * (e : ℝ) * (k : ℝ) := by exact_mod_cast hdet
  have he0 : 0 ≤ (e : ℝ) := Nat.cast_nonneg e
  have hh : |(m' : ℝ) - m| = 2 * (e : ℝ) * |(k : ℝ)| := by
    rw [hid, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (e : ℝ))]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * E)).mpr
  rw [hh] at hdiff
  nlinarith [abs_nonneg (k : ℝ)]
end Bounty
end
section
open scoped BigOperators InnerProductSpace
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_position_block_gram_bound {X : Type*} [Fintype X]
    (position : X → ℤ) {mass : ℝ} (hmass : 0 ≤ mass)
    (K : X → X → ℂ) (S : Finset ℤ) {H : ℤ} (hH : 0 < H) (f g : ℤ → ℂ)
    (hf : ∀ x, position x ∉ S → f (position x) = 0)
    (hK : ∀ x y, H < |position x - position y| → K x y = 0)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ n ∈ S, ‖f n‖ ≤ M)
    {R : ℕ} (hR : 2 ≤ R) :
    ‖inner ℂ (finitePositionVector position mass f)
      (finiteKernelOperator K (finitePositionVector position mass g))‖ ≤
      ((H.toNat : ℝ) * M ^ 2) ^ (1 / (2 * (R : ℝ))) *
        (3 * ‖finitePositionVector position mass g‖ ^ 2) ^ (1 / 2 : ℝ) *
        (‖finitePositionVector position mass f‖ ^ 2) ^ ((1 - 1 / (R : ℝ)) / 2) *
        (∑ n ∈ S, (inner ℂ (finiteFiberVector position mass n)
          (((finiteKernelOperator K * (finiteKernelOperator K).adjoint) ^ R)
            (finiteFiberVector position mass n))).re) ^ (1 / (2 * (R : ℝ))) := by
  classical
  let J := S.image (fun n => n / H)
  let F : J → EuclideanSpace ℂ X := fun j =>
    finitePositionVector position mass (integerBlockMask id H j.val f)
  let G : J → EuclideanSpace ℂ X := fun j =>
    finitePositionVector position mass (integerBlockNearMask id H j.val g)
  let A := finiteKernelOperator K
  have hbound := finite_endpoint_block_bound A F G
    (fun j (n : S) => integerBlockMask id H j.val f n.val)
    (fun j (n : S) => positionBlockFiber position mass H j.val n.val)
    (fun j => position_block_fiber_sum position mass S H j.val f hf)
    (fun j => position_block_coefficients_bound S hH j.val f hM hfM) hR
  have hfe : (∑ j, ‖F j‖ ^ 2) = ‖finitePositionVector position mass f‖ ^ 2 := by
    rw [Finset.sum_coe_sort J (fun j : ℤ =>
      ‖finitePositionVector position mass (integerBlockMask id H j f)‖ ^ 2)]
    exact position_block_energy_sum position hmass S H f hf
  have hge : (∑ j, ‖G j‖ ^ 2) ≤ 3 * ‖finitePositionVector position mass g‖ ^ 2 := by
    rw [Finset.sum_coe_sort J (fun j : ℤ =>
      ‖finitePositionVector position mass (integerBlockNearMask id H j g)‖ ^ 2)]
    exact position_near_block_energy_sum position hmass J H g
  have htrace := position_block_fiber_trace position mass S H ((A * A.adjoint) ^ R)
  rw [hfe, htrace] at hbound
  have htrace0 : 0 ≤ ∑ n ∈ S, (inner ℂ (finiteFiberVector position mass n)
      (((A * A.adjoint) ^ R) (finiteFiberVector position mass n))).re := by
    apply Finset.sum_nonneg
    intro n _
    apply positive_spectral_moment_nonneg (A * A.adjoint)
      (LinearMap.isSymmetric_self_comp_adjoint A)
    intro v
    rw [Module.End.mul_apply, ← LinearMap.adjoint_inner_left]
    exact inner_self_nonneg (𝕜 := ℂ) (x := A.adjoint v)
  have hpair : ‖inner ℂ (finitePositionVector position mass f)
      (A (finitePositionVector position mass g))‖ ≤ ∑ j, ‖inner ℂ (F j) (A (G j))‖ := by
    rw [position_block_kernel_pairing position hmass K S hH f g hf hK,
      Finset.sum_coe_sort J (fun j : ℤ =>
        ‖inner ℂ (finitePositionVector position mass (integerBlockMask id H j f))
          (A (finitePositionVector position mass (integerBlockNearMask id H j g)))‖)]
    exact norm_sum_le _ _
  apply hpair.trans (hbound.trans ?_)
  dsimp only [A]
  have hpow := Real.rpow_le_rpow
    (Finset.sum_nonneg (fun j _ => sq_nonneg ‖G j‖)) hge (by norm_num : (0 : ℝ) ≤ 1 / 2)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg htrace0 _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left hpow (by positivity)
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_free_factor_empty {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J : ℕ}
    (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J)))) :
    physicalFreeFactor (fun _ => ∅) aux = 1 := by
  classical
  simp only [physicalFreeFactor, Finset.univ_eq_empty, prod_empty, prod_const_one]
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_phase_add (a b : ℝ) (n : ℕ) :
    physicalPhase (a + b) n = physicalPhase a n * physicalPhase b n := by
  simp only [physicalPhase, add_mul, Complex.ofReal_add, Complex.exp_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_phase_cancel (a b : ℝ) {s w z d : ℕ}
    (hs : 0 < s) (hw : 0 < w) (hz : 0 < z) (hd : 0 < d) :
    physicalPhase a (s * w) * physicalPhase b (s * z) *
      physicalPhase (-(a + b)) (s * d) =
    physicalPhase a w * physicalPhase b z * physicalPhase (-(a + b)) d := by
  rw [physical_phase_mul a hs hw, physical_phase_mul b hs hz,
    physical_phase_mul (-(a + b)) hs hd]
  have he : physicalPhase a s * physicalPhase b s * physicalPhase (-(a + b)) s = 1 := by
    rw [← physical_phase_add, ← physical_phase_add, add_neg_cancel]
    simp only [physicalPhase, zero_mul, Complex.ofReal_zero, Complex.exp_zero]
  calc
    _ = (physicalPhase a s * physicalPhase b s * physicalPhase (-(a + b)) s) *
      (physicalPhase a w * physicalPhase b z * physicalPhase (-(a + b)) d) := by ring
    _ = _ := by rw [he, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_scaled_position {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) (aux : PhysicalAuxLabels P C)
    (hprime : ∀ g p, p ∈ P g → p.Prime) (n : ℤ) (Z : ℝ)
    (hdiv : (physicalSharedFactor C L : ℤ) ∣ n) :
    (n : ℝ) / (Z * physicalD C L aux) =
      ((n / physicalSharedFactor C L : ℤ) : ℝ) / (Z * physicalFreeFactor C aux) := by
  have hn : (n : ℝ) = (physicalSharedFactor C L : ℝ) *
      ((n / physicalSharedFactor C L : ℤ) : ℝ) := by
    exact_mod_cast (Int.mul_ediv_cancel' hdiv).symm
  have hs : (physicalSharedFactor C L : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (physical_shared_factor_pos C L hprime))
  calc
    _ = ((physicalSharedFactor C L : ℝ) * ((n / physicalSharedFactor C L : ℤ) : ℝ)) /
        ((physicalSharedFactor C L : ℝ) * (Z * physicalFreeFactor C aux)) := by
      rw [← hn, physical_D_shared_free, Nat.cast_mul]
      congr 1
      ring
    _ = _ := mul_div_mul_left _ _ hs
end Bounty
end
section
open MeasureTheory Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_cutoff_fourier_truncated_norm_le (A C R t : ℝ) (active : Bool)
    (hC : (∫ ξ : ℝ, ‖typeIICutoffFourier A active ξ‖) ≤ C) :
    ‖∫ ξ in {ξ : ℝ | ‖ξ‖ ≤ R}, typeIICutoffFourierIntegrand A active t ξ‖ ≤ C := by
  apply (norm_integral_le_integral_norm _).trans
  have heq : (∫ ξ in {ξ : ℝ | ‖ξ‖ ≤ R}, ‖typeIICutoffFourierIntegrand A active t ξ‖) =
      ∫ ξ in {ξ : ℝ | ‖ξ‖ ≤ R}, ‖typeIICutoffFourier A active ξ‖ := by
    exact integral_congr_ae (Filter.Eventually.of_forall (fun ξ =>
      typeII_cutoff_fourier_integrand_norm A t ξ active))
  rw [heq]
  exact (setIntegral_le_integral (typeII_cutoff_fourier_integrable A active).norm
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _))).trans hC
end Bounty
end
section
open MeasureTheory Finset
namespace Bounty
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateLargePRoughDivisorMass (c L q : ℝ) (r jStar : ℕ) (X : ℝ) : ℝ :=
  ∑ u ∈ (arithmeticProductWindow 1 (exp L)).filter
    (fun u => X < (primePoolPart ((candidatePIndices c L).biUnion (candidatePBand (c*L))) u : ℝ)),
      candidateCoefficient c L q r jStar u * ((roughDivisors (exp (sqrt L)) (2*u+1)).card : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arithmetic_window_rough_divisors_bound {L : ℝ} (hL : log 33 ≤ L)
    {u : ℕ} (hu : u ∈ arithmeticProductWindow 1 (exp L)) :
    ((roughDivisors (exp (sqrt L)) (2*u+1)).card : ℝ) ≤ exp ((2*log 2)*sqrt L) := by
  have hL0 : 0 < L := (log_pos (by norm_num : (1 : ℝ) < 33)).trans_le hL
  have hE : (33 : ℝ) ≤ exp L := (log_le_iff_le_exp (by norm_num)).mp hL
  have huhi : (u : ℝ) ≤ 16*exp L := by
    simpa only [one_mul] using ((mem_arithmeticProductWindow_iff one_ne_zero (exp L)).mp hu).2
  apply roughDivisors_card_le_exp_sqrt hL0 (by omega : 2*u+1 ≠ 0)
  calc
    ((2*u+1 : ℕ) : ℝ) = 2*(u : ℝ)+1 := by norm_cast
    _ ≤ 33*exp L := by linarith
    _ ≤ exp L*exp L := mul_le_mul_of_nonneg_right hE (exp_pos _).le
    _ = exp (2*L) := by rw [← exp_add]; congr 1; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_large_P_rough_mass_le {c L q : ℝ} (hq : 0 ≤ q) (hL : log 33 ≤ L)
    (r jStar : ℕ) (X : ℝ) :
    candidateLargePRoughDivisorMass c L q r jStar X ≤
      candidateLargePWindowMass c L q r jStar X * exp ((2*log 2)*sqrt L) := by
  unfold candidateLargePRoughDivisorMass candidateLargePWindowMass
  rw [sum_mul]
  apply sum_le_sum
  intro u hu
  exact mul_le_mul_of_nonneg_left (arithmetic_window_rough_divisors_bound hL (mem_filter.mp hu).1)
    (candidate_coefficient_nonneg c L hq r jStar u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_large_P_rough_exp_bound {c q : ℝ} (hc : 0 < c)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (r : ℕ) (κ : ℝ) :
    ∃ C : ℝ, ∀ jStar : ℕ, ∀ᶠ L : ℝ in atTop,
      candidateLargePRoughDivisorMass c L q r jStar (exp (κ*L)) ≤
        16*exp L*exp (-κ*L^(3/5 : ℝ))*L^C*exp ((2*log 2)*sqrt L) := by
  obtain ⟨CP, hP⟩ := exists_candidate_marked_smooth_tail_exp_bound (κ := κ) hc hq0 hq1 1
  obtain ⟨CQ, hCQ, hQ⟩ := exists_candidate_Q_harmonic_polynomial_bounds hc r
  refine ⟨CP+CQ, ?_⟩
  intro jStar
  filter_upwards [hP, hQ jStar, eventually_candidate_Q_weight_free_support hc r,
    eventually_ge_atTop (log 33)] with L hp hq hfree hL
  have hL0 : 0 < L := (log_pos (by norm_num : (1 : ℝ) < 33)).trans_le hL
  have htail := candidate_large_P_window_le_tail (mul_nonneg hc.le hL0.le) hq0 r jStar
    (exp (κ*L)) (hfree jStar)
  have hQ0 : 0 ≤ candidateQHarmonicMass c L r jStar :=
    tsum_nonneg (fun n => div_nonneg (candidate_Q_weight_nonneg c L r jStar n) (Nat.cast_nonneg n))
  calc
    _ ≤ (16*exp L*candidateMarkedSmoothTail c L q 1 (exp (κ*L))*
        candidateQHarmonicMass c L r jStar)*exp ((2*log 2)*sqrt L) :=
      (candidate_large_P_rough_mass_le hq0 hL r jStar _).trans
        (mul_le_mul_of_nonneg_right htail (exp_pos _).le)
    _ ≤ (16*exp L*(exp (-κ*L^(3/5 : ℝ))*L^CP)*L^CQ)*exp ((2*log 2)*sqrt L) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hq.2 hQ0 (by positivity)
    _ = _ := by rw [rpow_add hL0]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_large_P_rough_power_saving {c q κ : ℝ} (hc : 0 < c)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hκ : 0 < κ) (r jStar : ℕ) (D : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      candidateLargePRoughDivisorMass c L q r jStar (exp (κ*L)) ≤ exp L*L^(-D) := by
  obtain ⟨C, hC⟩ := exists_candidate_large_P_rough_exp_bound hc hq0 hq1 r κ
  have hK : 0 ≤ (2 : ℝ)*log 2 := by positivity
  filter_upwards [hC jStar, eventually_exp_neg_rpow_mul_rpow_mul_exp_sqrt_le
    (by norm_num : (1/2 : ℝ) < 3/5) hκ hK C (D+1),
    eventually_ge_atTop (16 : ℝ)] with L hmass hdecay hL
  have hL0 : 0 < L := by linarith
  calc
    _ ≤ 16*exp L*((exp (-κ*L^(3/5 : ℝ))*L^C)*exp ((2*log 2)*sqrt L)) := by
      convert hmass using 1
      ring
    _ ≤ 16*exp L*L^(-(D+1)) := mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = (16/L)*(exp L*L^(-D)) := by
      rw [show -(D+1) = -D+(-1) by ring, rpow_add hL0, rpow_neg_one]
      ring
    _ ≤ exp L*L^(-D) := by
      have hh : 16/L ≤ 1 := (div_le_one hL0).mpr hL
      exact mul_le_of_le_one_left (by positivity) hh
end Bounty
end
section
open Finset
namespace Bounty
section
variable
  (c L : ℝ)
  (r jStar : ℕ)
  (hr : 0 < r)
  (hj : jStar ∈ candidateQIndices c L)
  (take : Fin ((candidateQIndices c L).card*r) → Bool)
  (hkeep : take ((candidateAllocationOrder c L r).symm (candidateRoughSlot c L r jStar hr hj)) = false)
include c L r jStar hr hj take hkeep
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_taken_slot_is_pure
    (slot : CandidateTakenSlot c L r take) :
    slot.val ≠ candidateRoughSlot c L r jStar hr hj := by
  intro heq
  have hs := slot.property
  rw [heq, hkeep] at hs
  exact Bool.false_ne_true hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_residual_slot_is_pure
    (slot : {slot : CandidateRemainingSlot c L r take //
      slot ≠ candidateRemainingRoughSlot c L r jStar hr hj take hkeep}) :
    slot.val.val ≠ candidateRoughSlot c L r jStar hr hj := by
  intro heq
  exact slot.property (Subtype.ext heq)
end
section
variable
  {c L : ℝ}
  {r jStar : ℕ}
  (hcL : 0 ≤ c*L)
  (hr : 0 < r)
  (hj : jStar ∈ candidateQIndices c L)
  (take : Fin ((candidateQIndices c L).card*r) → Bool)
  (hkeep : take ((candidateAllocationOrder c L r).symm (candidateRoughSlot c L r jStar hr hj)) = false)
  (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ)
  (htwist : ∀ slot p, p ∈ candidateQSlotChoices c L r jStar slot → ‖twist slot p‖ ≤ 1)
include c L r jStar hcL hr hj take hkeep twist htwist
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_candidate_taken_coefficient_le_factorial_pow
    (e : ℕ) :
    ‖candidateTakenComplexCoefficient c L r jStar take twist e‖ ≤
      (r.factorial : ℝ)^(candidateQIndices c L).card := by
  exact norm_candidate_Q_pure_subset_fiber_le_factorial_pow hcL hr hj Subtype.val
    Subtype.val_injective (candidate_taken_slot_is_pure c L r jStar hr hj take hkeep)
    (fun slot => twist slot.val) (fun slot p hp => htwist slot.val p hp) e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_candidate_residual_prime_coefficient_le_one
    (q : ℕ) :
    ‖candidateResidualPrimeCoefficient c L r jStar hr hj take hkeep twist q‖ ≤ 1 := by
  let I := {slot : CandidateRemainingSlot c L r take //
    slot ≠ candidateRemainingRoughSlot c L r jStar hr hj take hkeep}
  let emb : I → (candidateQIndices c L) × Fin r := fun slot => slot.val.val
  have hemb : Function.Injective emb := by
    intro a b hab
    exact Subtype.ext (Subtype.ext hab)
  unfold candidateResidualPrimeCoefficient orderedSlotComplexWeight
  exact norm_candidate_Q_pure_subset_fiber_normalized_le_one (I := I) hcL hr hj emb hemb
    (candidate_residual_slot_is_pure c L r jStar hr hj take hkeep)
    (fun slot => twist slot.val.val) (fun slot p hp => htwist slot.val.val p hp) q
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_sum_product_eq_le_indicator (S : Finset ℕ) (w : ℕ → ℂ) (z : ℂ)
    (hw : ∀ q ∈ S, ‖w q‖ ≤ 1) (hz : ‖z‖ ≤ 1) {p : ℕ} (hp : 0 < p) (n : ℕ) :
    ‖∑ q ∈ S, if p*q=n then z*w q else 0‖ ≤ if p ∣ n then (1 : ℝ) else 0 := by
  classical
  by_cases hpn : p ∣ n
  · rw [if_pos hpn]
    have heq (q : ℕ) : p*q=n ↔ q=n/p := by
      constructor
      · intro h
        exact (Nat.div_eq_of_eq_mul_right hp h.symm).symm
      · intro h
        rw [h, Nat.mul_div_cancel' hpn]
    simp only [heq]
    rw [sum_ite_eq']
    by_cases hq : n/p ∈ S
    · rw [if_pos hq, norm_mul]
      exact (mul_le_mul hz (hw _ hq) (norm_nonneg _) (by norm_num)).trans_eq (mul_one 1)
    · rw [if_neg hq, norm_zero]
      norm_num
  · rw [if_neg hpn]
    have hzero : ∀ q ∈ S, ¬p*q=n := by
      intro q _ h
      exact hpn ⟨q, h.symm⟩
    simp only [sum_eq_zero (fun q hq => if_neg (hzero q hq)), norm_zero, le_refl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_candidate_remaining_coefficient_le_rough_divisors {c L : ℝ} {r jStar : ℕ}
    (hcL : 0 ≤ c*L) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (hkeep : take ((candidateAllocationOrder c L r).symm (candidateRoughSlot c L r jStar hr hj)) = false)
    (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ)
    (htwist : ∀ slot p, p ∈ candidateQSlotChoices c L r jStar slot → ‖twist slot p‖ ≤ 1)
    (h : ℕ) :
    ‖candidateRemainingComplexCoefficient c L r jStar take twist h‖ ≤
      (((candidateRoughBand c L jStar).filter (fun p => p ∣ h)).card : ℝ) := by
  classical
  rw [candidate_remaining_rough_convolution c L r jStar hr hj take hkeep]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p : candidateRoughBand c L jStar, if p.val ∣ h then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro p _
      apply norm_sum_product_eq_le_indicator
      · intro q _
        exact norm_candidate_residual_prime_coefficient_le_one hcL hr hj take hkeep twist htwist q
      · apply htwist
        simpa only [candidateQSlotChoices, candidateRoughSlot, and_self, if_true] using p.property
      · exact roughBand_pos p.property
    _ = _ := by
      rw [sum_coe_sort (candidateRoughBand c L jStar) (fun p => if p ∣ h then (1 : ℝ) else 0)]
      simp only [sum_boole]
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForest_low_rank_power_bound {m : ℕ} (F : BirthForestCode m → ℂ)
    (r₀ : ℕ) {L H B D M : ℝ} (hL : 1 ≤ L) (hH : 0 ≤ H)
    (hDM : 0 ≤ D + M) (hm : (m : ℝ) ≤ L ^ M)
    (hF : ∀ code, birthForestRank code < r₀ →
      ‖F code‖ ≤ H * L ^ (B + 2 * birthForestRank code * D)) :
    ‖∑ code ∈ (univ : Finset (BirthForestCode m)).filter
        (fun code => birthForestRank code < r₀),
      (-1 : ℂ) ^ birthForestRank code * F code‖ ≤
      ((m : ℝ) + 1) * H * L ^ (B + 2 * r₀ * (D + M)) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have heq : (univ : Finset (BirthForestCode m)).filter
      (fun code => birthForestRank code < r₀) =
      univ.filter (fun code => birthForestRank code < min r₀ (m + 1)) := by
    ext code
    have hr := birthForestRank_le_addresses code
    simp only [mem_filter, mem_univ, true_and, lt_min_iff]
    omega
  rw [heq]
  apply (birthForest_rank_head_norm_le F (min r₀ (m + 1))
    (fun r => H * L ^ (B + 2 * r * D))
    (fun r _ => mul_nonneg hH (Real.rpow_pos_of_pos hL0 _).le)
    (fun code hc => hF code (lt_of_lt_of_le hc (min_le_left _ _)))).trans
  have hone : 0 ≤ H * L ^ (B + 2 * r₀ * (D + M)) := by positivity
  calc
    _ ≤ ∑ _r ∈ range (min r₀ (m + 1)), H * L ^ (B + 2 * r₀ * (D + M)) := by
      apply sum_le_sum
      intro r hr
      have hrr : (r : ℝ) ≤ r₀ := by
        exact_mod_cast (Nat.le_of_lt (lt_of_lt_of_le (mem_range.mp hr) (min_le_left _ _)))
      have hp : (m : ℝ) ^ (2 * r) ≤ L ^ (2 * r * M) := by
        calc
          _ ≤ (L ^ M) ^ (2 * r) := pow_le_pow_left₀ (Nat.cast_nonneg _) hm _
          _ = L ^ (2 * r * M) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
            congr 1
            push_cast
            ring
      calc
        (m : ℝ) ^ (2 * r) * (H * L ^ (B + 2 * r * D)) ≤
            L ^ (2 * r * M) * (H * L ^ (B + 2 * r * D)) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
        _ = H * L ^ (B + 2 * r * (D + M)) := by
          rw [mul_left_comm, ← Real.rpow_add hL0]
          congr 1
          congr 1
          ring
        _ ≤ H * L ^ (B + 2 * r₀ * (D + M)) := by
          apply mul_le_mul_of_nonneg_left _ hH
          apply Real.rpow_le_rpow_of_exponent_le hL
          nlinarith
    _ = (min r₀ (m + 1) : ℕ) * (H * L ^ (B + 2 * r₀ * (D + M))) := by simp
    _ ≤ ((m : ℝ) + 1) * (H * L ^ (B + 2 * r₀ * (D + M))) := by
      apply mul_le_mul_of_nonneg_right _ hone
      exact_mod_cast min_le_right r₀ (m + 1)
    _ = _ := by ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalSmallBigCapEmbed {S G : Type*} {Ps : S → Finset ℕ}
    {P Z : G → Type*} {J ell b B : ℕ} {M : G → ℕ} (h : b ≤ B)
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M b)) :
    PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) :=
  (s.1, productStateCapEmbed h s.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physicalSmallBigCapEmbed_injective {S G : Type*} {Ps : S → Finset ℕ}
    {P Z : G → Type*} {J ell b B : ℕ} {M : G → ℕ} (h : b ≤ B) :
    Function.Injective (physicalSmallBigCapEmbed (Ps := Ps) (P := P) (Z := Z)
      (J := J) (ell := ell) (M := M) h) := by
  intro s t he
  change (s.1, productStateCapEmbed h s.2) = (t.1, productStateCapEmbed h t.2) at he
  have hs : s.1 = t.1 := congrArg
    (fun u : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) => u.1) he
  have ht : s.2 = t.2 := productStateCapEmbed_injective h (congrArg
    (fun u : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) => u.2) he)
  exact Prod.ext hs ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_cap_pullback_energy_le
    {S G : Type*} [Fintype S] [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} [∀ p : PhysicalPrime Ps, NeZero p.2.val]
    {P Z : G → Type*} [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)]
    {J ell b B : ℕ} {M : G → ℕ} (h : b ≤ B)
    (Vs : S → ℝ) (hVs : ∀ s, 0 < Vs s)
    (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ)
    (hμ : ∀ g p, 0 ≤ μ g p) (hν : ∀ g z, 0 ≤ ν g z)
    (F : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ) :
    physicalSmallBigEnergy Vs (productMemoryWeight μ ν)
        (fun s => F (physicalSmallBigCapEmbed h s)) ≤
      physicalSmallBigEnergy Vs (productMemoryWeight μ ν) F := by
  rw [← physical_small_big_energy_eq, ← physical_small_big_energy_eq]
  unfold finiteWeightedEnergy
  let embed := physicalSmallBigCapEmbed (Ps := Ps) (P := P) (Z := Z)
    (J := J) (ell := ell) (M := M) h
  let weight := fun s => physicalSmallBigMeasure Vs (productMemoryWeight μ ν) s * ‖F s‖ ^ 2
  calc
    _ = ∑ s ∈ (univ : Finset (PhysicalSmallBigState Ps J ell
        (ProductBoundedOrderedState P Z M b))).image embed, weight s := by
      rw [sum_image (physicalSmallBigCapEmbed_injective h).injOn]
      rfl
    _ ≤ ∑ s, weight s := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
      intro s _ _
      exact mul_nonneg (physical_small_big_measure_nonneg Vs hVs _
        (productMemoryWeight_nonneg μ ν hμ hν) s) (sq_nonneg _))
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def allocationPrefixResidual {n : ℕ} (v : Fin n → ℝ)
    (R : ℝ) (take : Fin n → Bool) (i : Fin n) : ℝ :=
  R-∑ j, if j < i then (if take j then v j else 0) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def allocationSuffixInventory {n : ℕ} (v : Fin n → ℝ)
    (active : Fin n → Bool) (i : Fin n) : ℝ :=
  ∑ j, if i ≤ j ∧ active j = true then v j else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem allocation_prefix_eq_ordered_residual {n : ℕ} (v : Fin n → ℝ)
    (R : ℝ) (take : Fin n → Bool) (i : Fin n) :
    allocationPrefixResidual v R take i =
      orderedSlotResidual R (fun j => if take j then 1 else 0) v i := by
  simp only [allocationPrefixResidual, orderedSlotResidual, sum_filter, ite_mul, one_mul, zero_mul]
section
variable
  {n : ℕ}
  (v : Fin (n+1) → ℝ)
include n v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem allocation_prefix_zero
    (R : ℝ) (take : Fin (n+1) → Bool) : allocationPrefixResidual v R take 0 = R := by
  simp [allocationPrefixResidual]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem allocation_suffix_zero
    (active : Fin (n+1) → Bool) :
    allocationSuffixInventory v active 0 = smoothAllocationInventory (n+1) v active := by
  simp [allocationSuffixInventory, smoothAllocationInventory]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem allocation_prefix_succ
    (R : ℝ) (take : Fin (n+1) → Bool) (i : Fin n) :
    allocationPrefixResidual v R take i.succ =
      allocationPrefixResidual (Fin.tail v) (R-if take 0 then v 0 else 0) (Fin.tail take) i := by
  rw [Fin.tail_def, Fin.tail_def]
  unfold allocationPrefixResidual
  rw [Fin.sum_univ_succ, sub_sub]
  simp only [Fin.succ_pos, if_true, Fin.succ_lt_succ_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem allocation_suffix_succ
    (active : Fin (n+1) → Bool) (i : Fin n) :
    allocationSuffixInventory v active i.succ =
      allocationSuffixInventory (Fin.tail v) (Fin.tail active) i := by
  rw [Fin.tail_def, Fin.tail_def]
  unfold allocationSuffixInventory
  rw [Fin.sum_univ_succ]
  have hzero : ¬i.succ ≤ 0 := not_le_of_gt (Fin.succ_pos i)
  simp only [hzero, false_and, if_false, Fin.succ_le_succ_iff, zero_add]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smooth_allocation_next_residual_bound {n : ℕ} (v s : Fin (n+1) → ℝ)
    (active : Fin (n+1) → Bool) (R A : ℝ) (take : Fin (n+1) → Bool)
    (hs : 0 < s 0) (hR : 0 ≤ R)
    (hcap : R ≤ smoothAllocationInventory (n+1) v active+A)
    (hroom : SmoothAllocationRoom (n+1) v s active A)
    (hhead : 0 < smoothSlotTransition (v 0) (s 0) R (active 0) (take 0)) :
    0 ≤ R-(if take 0 then v 0 else 0) ∧
      R-(if take 0 then v 0 else 0) ≤ smoothAllocationInventory n (Fin.tail v) (Fin.tail active)+A := by
  cases ha : active 0 <;> cases ht : take 0
  · have hh : R ≤ smoothAllocationInventory n (Fin.tail v) (Fin.tail active)+A := by
      rw [Fin.tail_def, Fin.tail_def]
      unfold smoothAllocationInventory at *
      simpa only [Fin.sum_univ_succ, ha, Bool.false_eq_true, if_false, zero_add] using hcap
    simpa only [Bool.false_eq_true, if_false, sub_zero] using And.intro hR hh
  · simp only [smoothSlotTransition, smoothSlotTakeProbability, ha, ht,
      Bool.false_eq_true, if_false, if_true] at hhead
    linarith
  · have hh := smooth_slot_skip_requires_room hs (by simpa only [ha,ht] using hhead)
    have hr := hroom.1 ha
    simp only [Bool.false_eq_true, if_false, sub_zero]
    exact ⟨hR,(le_of_lt hh).trans hr⟩
  · have hh := smooth_slot_take_requires_room hs (by simpa only [ht] using hhead)
    have hc : R ≤ v 0+smoothAllocationInventory n (Fin.tail v) (Fin.tail active)+A := by
      rw [Fin.tail_def, Fin.tail_def]
      unfold smoothAllocationInventory at *
      simpa only [Fin.sum_univ_succ, ha, if_true] using hcap
    simp only [if_true]
    constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smooth_allocation_prefix_invariant (n : ℕ) (v s : Fin n → ℝ)
    (active : Fin n → Bool) (R A : ℝ) (take : Fin n → Bool)
    (hs : ∀ i, 0 < s i) (hR : 0 ≤ R)
    (hcap : R ≤ smoothAllocationInventory n v active+A)
    (hroom : SmoothAllocationRoom n v s active A)
    (hweight : 0 < smoothAllocationWeight n v s active R take) (i : Fin n) :
    0 ≤ allocationPrefixResidual v R take i ∧
      allocationPrefixResidual v R take i ≤ allocationSuffixInventory v active i+A := by
  induction n generalizing R with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨hhead,htail⟩ := smooth_allocation_positive_factors hweight
    have hn := smooth_allocation_next_residual_bound v s active R A take (hs 0) hR hcap hroom hhead
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [allocation_prefix_zero, allocation_suffix_zero] using And.intro hR hcap
    · rw [allocation_prefix_succ, allocation_suffix_succ]
      exact ih (Fin.tail v) (Fin.tail s) (Fin.tail active) _ (Fin.tail take)
        (fun j => hs j.succ) hn.1 hn.2 hroom.2 htail j
end Bounty
end
section
open scoped ContDiff
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIITameExp (A x : ℝ) : ℝ :=
  typeIISmoothRho (2 * (A + 1)) x * Real.exp x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIPulledJoint (A : ℝ)
    (y : (Fin 4 → ℝ) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  typeIIThreeLocalizer A y.2 *
    typeIIEMajorant (y.1 0) (y.1 1 * (typeIITameExp A (y.2 1) - typeIITameExp A (y.2 0))) *
    typeIINMajorant (y.1 2 * (typeIITameExp A (y.2 2 - y.2 0) -
      typeIITameExp A (y.2 2 - y.2 1)) + y.1 3 * typeIITameExp A (-y.2 0))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_tame_exp_hasTemperateGrowth (A : ℝ) :
    Function.HasTemperateGrowth (typeIITameExp A) :=
  (typeII_smooth_rho_hasCompactSupport (2 * (A + 1))).mul_right.hasTemperateGrowth
    ((typeII_smooth_rho_contDiff (2 * (A + 1))).mul Real.contDiff_exp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_tame_exp_eq {A x : ℝ} (hx : |x| ≤ 2 * (A + 1)) :
    typeIITameExp A x = Real.exp x := by
  rw [typeIITameExp, typeII_smooth_rho_eq_one (abs_le.mp hx), one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_pulled_joint_hasTemperateGrowth (A : ℝ) :
    Function.HasTemperateGrowth (typeIIPulledJoint A) := by
  have hp (i : Fin 4) : Function.HasTemperateGrowth
      (fun y : (Fin 4 → ℝ) × EuclideanSpace ℝ (Fin 3) => y.1 i) :=
    (ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ).hasTemperateGrowth.comp
      (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (EuclideanSpace ℝ (Fin 3))).hasTemperateGrowth
  have ht (i : Fin 3) : Function.HasTemperateGrowth
      (fun y : (Fin 4 → ℝ) × EuclideanSpace ℝ (Fin 3) => y.2 i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).hasTemperateGrowth.comp
      (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (EuclideanSpace ℝ (Fin 3))).hasTemperateGrowth
  have hloc : Function.HasTemperateGrowth
      (fun y : (Fin 4 → ℝ) × EuclideanSpace ℝ (Fin 3) => typeIIThreeLocalizer A y.2) :=
    ((typeII_three_localizer_hasCompactSupport A).hasTemperateGrowth
      (typeII_three_localizer_contDiff A)).comp
      (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (EuclideanSpace ℝ (Fin 3))).hasTemperateGrowth
  have hexp := typeII_tame_exp_hasTemperateGrowth A
  have hγ := smoothTransition_hasTemperateGrowth
  unfold typeIIPulledJoint typeIIEMajorant typeIINMajorant
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_pulled_joint_eq {A : ℝ} (hA : 0 ≤ A) (p : Fin 4 → ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) :
    typeIIPulledJoint A (p, t) = typeIIPulledCutoff A (p 0) (p 1) (p 2) (p 3) t := by
  by_cases hl : typeIIThreeLocalizer A t = 0
  · simp only [typeIIPulledJoint, typeIIPulledCutoff, hl, zero_mul]
  have ht (i : Fin 3) : t i ∈ Set.Icc (-A - 1) (A + 1) := by
    by_contra hi
    apply hl
    exact Finset.prod_eq_zero (Finset.mem_univ i) (typeII_smooth_rho_eq_zero hi)
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  have hb0 : |t 0| ≤ 2 * (A + 1) := abs_le.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
  have hb1 : |t 1| ≤ 2 * (A + 1) := abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hb20 : |t 2 - t 0| ≤ 2 * (A + 1) := abs_le.mpr ⟨by linarith [h2.1, h0.2], by linarith [h2.2, h0.1]⟩
  have hb21 : |t 2 - t 1| ≤ 2 * (A + 1) := abs_le.mpr ⟨by linarith [h2.1, h1.2], by linarith [h2.2, h1.1]⟩
  have hbn0 : |-t 0| ≤ 2 * (A + 1) := by simpa using hb0
  simp only [typeIIPulledJoint, typeIIPulledCutoff, typeIIPulledE, typeIIPulledN,
    typeII_tame_exp_eq hb0, typeII_tame_exp_eq hb1, typeII_tame_exp_eq hb20,
    typeII_tame_exp_eq hb21, typeII_tame_exp_eq hbn0]
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIILogCoordinates (x s : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => Real.log (x i / s i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_euclidean_fourier_phase_eq_prod (ξ t : EuclideanSpace ℝ (Fin 3)) :
    Complex.exp (((2 * Real.pi * inner ℝ ξ t : ℝ) : ℂ) * Complex.I) =
      ∏ i, Complex.exp (((2 * Real.pi * ξ i * t i : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_sum, PiLp.inner_apply]
  congr 1
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_sum,
    Complex.ofReal_sum, sum_mul]
  apply sum_congr rfl
  intro i hi
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_log_ratio_fourier_phase (x s ξ : ℝ) (hx : 0 < x) (hs : 0 < s) :
    Complex.exp (((2 * Real.pi * ξ * Real.log (x / s) : ℝ) : ℂ) * Complex.I) =
      (s : ℂ) ^ (-((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
        (x : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hs.le, ← Complex.ofReal_log hx.le, ← Complex.exp_add,
    Real.log_div hx.ne' hs.ne']
  congr 1
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_pulled_logarithmic_phase_separation (x s : Fin 3 → ℝ)
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) (ξ : EuclideanSpace ℝ (Fin 3)) :
    Complex.exp (((2 * Real.pi * inner ℝ ξ (typeIILogCoordinates x s) : ℝ) : ℂ) * Complex.I) =
      (∏ i, (s i : ℂ) ^ (-((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I)) *
        ∏ i, (x i : ℂ) ^ (((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I) := by
  rw [typeII_euclidean_fourier_phase_eq_prod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  exact typeII_log_ratio_fourier_phase (x i) (s i) (ξ i) (hx i) (hs i)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reconstructed_factor_mem_Icc {v m B : ℕ} (hv : 0 < v)
    (hm : m ∣ v) (hB : v ≤ B) : v/m ∈ Icc 1 B := by
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm hv
  apply mem_Icc.mpr
  constructor
  · exact Nat.div_pos (Nat.le_of_dvd hv hm) hmpos
  · exact (Nat.div_le_self v m).trans hB
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIRoughConvolution (R C : Finset ℕ) (σ : ℝ)
    (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ R, ∑ r ∈ C, if p * r = n then typeIIPhase σ p * c r else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIMaskedTripleEndpoint (P M H R C : Finset ℕ)
    (A c : ℕ → ℂ) (t σ : ℝ) (v : ℕ) : ℂ :=
  ∑ m ∈ M, ∑ p ∈ R, ∑ r ∈ C,
    if (m ∣ v ∧ v / m ∈ H) ∧ m * p * r = primePoolFreePart P v then
      A m * typeIIPhase t m * typeIIPhase (-σ) p * conj (c r) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_direct_endpoint_eq_divisor_mask
    (M H : Finset ℕ) (A B : ℕ → ℂ) (t : ℝ) (v : ℕ)
    (hM : ∀ m ∈ M, 0 < m) :
    typeIIDirectEndpoint M H A B t v =
      ∑ m ∈ M, if m ∣ v ∧ v / m ∈ H then
        A m * typeIIPhase t m * conj (B (v / m)) else 0 := by
  classical
  unfold typeIIDirectEndpoint
  apply sum_congr rfl
  intro m hm
  by_cases hd : m ∣ v
  · have heq (h : ℕ) : m * h = v ↔ h = v / m := by
      constructor
      · intro hprod
        exact (Nat.div_eq_of_eq_mul_right (hM m hm) hprod.symm).symm
      · intro hquot
        rw [hquot, Nat.mul_div_cancel' hd]
    simp only [heq, hd, true_and]
    rw [sum_ite_eq']
  · have hne (h : ℕ) : ¬m * h = v := fun hprod => hd ⟨h, hprod.symm⟩
    simp only [hd, false_and, if_false, hne, sum_const_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_direct_rough_endpoint_eq_masked_triple
    (P M H R C : Finset ℕ) (A c : ℕ → ℂ) (t σ : ℝ) {v : ℕ}
    (hv : 0 < v) (hM : ∀ m ∈ M, 0 < m)
    (hfree : ∀ m ∈ M, Disjoint m.primeFactors P) :
    typeIIDirectEndpoint M H A
        (fun h => typeIIRoughConvolution R C σ c (primePoolFreePart P h)) t v =
      typeIIMaskedTripleEndpoint P M H R C A c t σ v := by
  classical
  rw [typeII_direct_endpoint_eq_divisor_mask M H A _ t v hM]
  unfold typeIIMaskedTripleEndpoint
  apply sum_congr rfl
  intro m hm
  by_cases hmask : m ∣ v ∧ v / m ∈ H
  · have hmprod : m * (v / m) = v := Nat.mul_div_cancel' hmask.1
    have hquot : v / m ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hmprod
      exact hv.ne' hmprod.symm
    have hpart : primePoolFreePart P v = m * primePoolFreePart P (v / m) := by
      calc
        _ = primePoolFreePart P (m * (v / m)) := congrArg (primePoolFreePart P) hmprod.symm
        _ = _ := prime_pool_free_part_mul_free_left (hM m hm).ne' hquot (hfree m hm)
    have heq (p r : ℕ) : m * p * r = primePoolFreePart P v ↔
        p * r = primePoolFreePart P (v / m) := by
      rw [hpart, mul_assoc]
      constructor
      · exact Nat.eq_of_mul_eq_mul_left (hM m hm)
      · intro h
        rw [h]
    have hconj (b : Prop) [Decidable b] (x y : ℂ) :
        conj (if b then x else y) = if b then conj x else conj y := by
      split_ifs <;> rfl
    simp only [hmask, true_and, if_true, heq]
    simp only [typeIIRoughConvolution, map_sum, hconj, map_mul, map_zero,
      typeIIPhase_conj, mul_sum, mul_ite, mul_zero, mul_assoc]
  · simp only [hmask, false_and, if_false, sum_const_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_masked_triple_eq_invariant
    (P M H R C : Finset ℕ) (A c : ℕ → ℂ) (t σ : ℝ) {v : ℕ} (hv : 0 < v) :
    typeIIMaskedTripleEndpoint P M H R C A c t σ v =
      invariantTripleEndpoint P
        (fun m => if m ∈ M ∧ m ∣ v ∧ v / m ∈ H then A m * typeIIPhase t m else 0)
        (fun p => if p ∈ R then typeIIPhase (-σ) p else 0)
        (fun r => if r ∈ C then conj (c r) else 0) v := by
  classical
  have hpos : 0 < primePoolFreePart P v :=
    Nat.pos_of_ne_zero (primePoolFreePart_ne_zero P hv.ne')
  calc
    _ = ∑ m ∈ M, ∑ p ∈ R, ∑ r ∈ C,
        if m * p * r = primePoolFreePart P v then
          (if m ∣ v ∧ v / m ∈ H then A m * typeIIPhase t m else 0) *
            typeIIPhase (-σ) p * conj (c r) else 0 := by
      unfold typeIIMaskedTripleEndpoint
      apply sum_congr rfl
      intro m _
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro r _
      by_cases hm : m ∣ v ∧ v / m ∈ H <;>
        by_cases heq : m * p * r = primePoolFreePart P v <;> simp [hm, heq]
    _ = endpointTripleConvolution
        (fun m => if m ∈ M then
          (if m ∣ v ∧ v / m ∈ H then A m * typeIIPhase t m else 0) else 0)
        (fun p => if p ∈ R then typeIIPhase (-σ) p else 0)
        (fun r => if r ∈ C then conj (c r) else 0) (primePoolFreePart P v) :=
      finite_triple_sum_eq_endpointTripleConvolution M R C _ _ _ hpos
    _ = _ := by
      unfold invariantTripleEndpoint
      congr 1
      funext m
      by_cases hm : m ∈ M <;> by_cases hd : m ∣ v <;>
        by_cases hh : v / m ∈ H <;> simp [hm, hd, hh]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_masked_triple_eq_invariant_of_complete
    (P M H R C : Finset ℕ) (A c : ℕ → ℂ) (t σ : ℝ) {v : ℕ} (hv : 0 < v)
    (hHcomplete : ∀ m ∈ M, m ∣ v → v / m ∈ H) :
    typeIIMaskedTripleEndpoint P M H R C A c t σ v =
      invariantTripleEndpoint P
        (fun m => if m ∈ M then A m * typeIIPhase t m else 0)
        (fun p => if p ∈ R then typeIIPhase (-σ) p else 0)
        (fun r => if r ∈ C then conj (c r) else 0) v := by
  classical
  rw [typeII_masked_triple_eq_invariant P M H R C A c t σ hv]
  unfold invariantTripleEndpoint endpointTripleConvolution
  apply sum_congr rfl
  intro m hm
  have hfdvd : primePoolFreePart P v ∣ v := by
    refine ⟨primePoolPart P v, ?_⟩
    rw [mul_comm]
    exact (primePoolPart_mul_primePoolFreePart P v).symm
  have hmdvd : m ∣ v := (Nat.dvd_of_mem_divisors hm).trans hfdvd
  by_cases hmM : m ∈ M
  · simp only [hmM, hmdvd, hHcomplete m hmM hmdvd, and_self, if_true]
  · simp only [hmM, false_and, if_false, zero_mul, sum_const_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_direct_rough_endpoint_eq_invariant_of_complete
    (P M H R C : Finset ℕ) (A c : ℕ → ℂ) (t σ : ℝ) {v : ℕ}
    (hv : 0 < v) (hM : ∀ m ∈ M, 0 < m)
    (hfree : ∀ m ∈ M, Disjoint m.primeFactors P)
    (hHcomplete : ∀ m ∈ M, m ∣ v → v / m ∈ H) :
    typeIIDirectEndpoint M H A
        (fun h => typeIIRoughConvolution R C σ c (primePoolFreePart P h)) t v =
      invariantTripleEndpoint P
        (fun m => if m ∈ M then A m * typeIIPhase t m else 0)
        (fun p => if p ∈ R then typeIIPhase (-σ) p else 0)
        (fun r => if r ∈ C then conj (c r) else 0) v :=
  (typeII_direct_rough_endpoint_eq_masked_triple P M H R C A c t σ hv hM hfree).trans
    (typeII_masked_triple_eq_invariant_of_complete P M H R C A c t σ hv hHcomplete)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_twisted_split_bivariate_test {I : Type*} [Fintype I] [DecidableEq I]
    (choices : I → Finset ℕ) (take : I → Prop) [DecidablePred take]
    (twist : I → ℕ → ℂ) (F : ℕ → ℕ → ℂ) :
    (∑ x : ∀ i, choices i, (∏ i, twist i (x i).val) *
      F (orderedSlotProduct (fun i : {i // take i} => choices i.val) (fun i => x i.val))
        (orderedSlotProduct (fun i : {i // ¬take i} => choices i.val) (fun i => x i.val))) =
      ∑ e ∈ orderedSlotProductSupport (fun i : {i // take i} => choices i.val),
      ∑ h ∈ orderedSlotProductSupport (fun i : {i // ¬take i} => choices i.val),
        orderedSlotComplexWeight (fun i : {i // take i} => choices i.val)
          (fun i => twist i.val) e *
        orderedSlotComplexWeight (fun i : {i // ¬take i} => choices i.val)
          (fun i => twist i.val) h * F e h := by
  classical
  have htuple :
      (∑ x : ∀ i, choices i, (∏ i, twist i (x i).val) *
        F (orderedSlotProduct (fun i : {i // take i} => choices i.val) (fun i => x i.val))
          (orderedSlotProduct (fun i : {i // ¬take i} => choices i.val) (fun i => x i.val))) =
      ∑ x : ∀ i : {i // take i}, choices i.val,
      ∑ y : ∀ i : {i // ¬take i}, choices i.val,
        (∏ i, twist i.val (x i).val) * (∏ i, twist i.val (y i).val) *
          F (orderedSlotProduct _ x) (orderedSlotProduct _ y) := by
    let f : (∀ i : {i // take i}, choices i.val) ×
        (∀ i : {i // ¬take i}, choices i.val) → ℂ := fun z =>
      (∏ i, twist i.val (z.1 i).val) * (∏ i, twist i.val (z.2 i).val) *
        F (orderedSlotProduct _ z.1) (orderedSlotProduct _ z.2)
    calc
      _ = ∑ z, f z := by
        apply Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd take (fun i => choices i))
        intro x
        simp only [f, Equiv.piEquivPiSubtypeProd_apply]
        rw [Fintype.prod_subtype_mul_prod_subtype take (fun i => twist i (x i).val)]
      _ = _ := Fintype.sum_prod_type f
  rw [htuple]
  symm
  calc
    _ = ∑ e ∈ orderedSlotProductSupport (fun i : {i // take i} => choices i.val),
        orderedSlotComplexWeight (fun i : {i // take i} => choices i.val) (fun i => twist i.val) e *
        ∑ y : ∀ i : {i // ¬take i}, choices i.val,
          (∏ i, twist i.val (y i).val) * F e (orderedSlotProduct _ y) := by
      apply sum_congr rfl
      intro e _
      simp_rw [mul_assoc]
      rw [← mul_sum, ordered_slot_complex_fiber_test]
    _ = _ := by
      rw [ordered_slot_complex_fiber_test]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      ring
end Bounty
end
end
