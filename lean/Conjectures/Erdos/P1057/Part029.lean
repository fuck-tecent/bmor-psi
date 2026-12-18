import Conjectures.Erdos.P1057.Part028

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_repeated_big_probe_parameter (ell : ℕ) (hell : 1 ≤ ell)
    {beta E : ℝ} (hbeta : 0 < beta) (hE : 0 ≤ E) :
    ∃ m : ℕ, ell ≤ m ∧ 0 < (ell : ℝ) ^ ell / (m : ℝ) ^ ell ∧
      (ell : ℝ) ^ ell / (m : ℝ) ^ ell ≤ 1 ∧
      beta * Real.log ((ell : ℝ) ^ ell / (m : ℝ) ^ ell) / 2 ≤ -(E + 1) := by
  let delta := Real.exp (-(2 * (E + 1) / beta))
  have hd0 : 0 < delta := Real.exp_pos _
  have hd1 : delta ≤ 1 := Real.exp_le_one_iff.mpr (by apply neg_nonpos.mpr; positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt ((ell : ℝ) / delta)
  have he1 : (1 : ℝ) ≤ ell := by exact_mod_cast hell
  have he0 : (0 : ℝ) < ell := lt_of_lt_of_le zero_lt_one he1
  have hem : (ell : ℝ) ≤ m := by
    apply le_trans _ hm.le
    exact (le_div_iff₀ hd0).mpr (by nlinarith)
  have hm0 : (0 : ℝ) < m := he0.trans_le hem
  have hr0 : 0 < (ell : ℝ) / m := div_pos he0 hm0
  have hr1 : (ell : ℝ) / m ≤ delta := by
    apply (div_le_iff₀ hm0).mpr
    have hh := (div_lt_iff₀ hd0).mp hm
    nlinarith
  have hr2 : (ell : ℝ) / m ≤ 1 := hr1.trans hd1
  have hlog : Real.log ((ell : ℝ) / m) ≤ -(2 * (E + 1) / beta) := by
    have hh := Real.log_le_log hr0 hr1
    simpa only [delta, Real.log_exp] using hh
  have hlog0 : Real.log ((ell : ℝ) / m) ≤ 0 := Real.log_nonpos hr0.le hr2
  refine ⟨m, by exact_mod_cast hem, by positivity, ?_, ?_⟩
  · rw [← div_pow]
    exact pow_le_one₀ hr0.le hr2
  · rw [← div_pow, Real.log_pow]
    have hh : (ell : ℝ) * Real.log ((ell : ℝ) / m) ≤
        Real.log ((ell : ℝ) / m) := by nlinarith
    have hb := mul_le_mul_of_nonneg_left (hh.trans hlog) hbeta.le
    have heq : beta * (-(2 * (E + 1) / beta)) = -2 * (E + 1) := by
      field_simp
    rw [heq] at hb
    linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_repeated_big_visit_density_le {alpha tau : ℝ}
    (htau : 0 < tau) (hgap : alpha < tau) :
    ∀ᶠ L : ℝ in atTop, ∀ T : ℝ,
      T ≤ 2 * (⌈L ^ alpha⌉₊ : ℝ) + 1 → T ≤ L ^ tau := by
  filter_upwards [eventually_mul_rpow_add_le_mul_rpow htau hgap
    (show (0 : ℝ) < 1 by norm_num) 2 3, eventually_gt_atTop (0 : ℝ)] with L h hL
  intro T hT
  have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg hL.le alpha)
  nlinarith
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cleanFullSlotPermutationEquiv {G : Type*} (J ell : ℕ) :
    PhysicalPermutations G J ell ≃ FullActiveSlotPermutations (fun _ : G => J + ell) :=
  Equiv.piCongrRight (fun _ => Equiv.permCongr finSumFinEquiv)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_permutation {G : Type*}
    {P : G → Finset ℕ} {J ell B : ℕ}
    (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val))
    (source : RepeatedBigLists P J ell) (r : FixedOrderedResidues p)
    (σ : PhysicalPermutations G J ell) :
    fullActivePermutation (cleanFullSlotPermutationEquiv J ell σ)
        (cleanFullMemoryState N p source r) =
      cleanFullMemoryState N p (repeatedBigPermutationEquiv σ source) r := by
  funext g
  apply Prod.ext
  · funext j
    simp only [fullActivePermutation, Equiv.coe_fn_mk, cleanFullMemoryState,
      Function.comp_apply, cleanFullSlotPermutationEquiv, Equiv.piCongrRight_apply, Pi.map,
      Equiv.permCongr_apply, Equiv.symm_apply_apply, repeatedBigPermutationEquiv]
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_active_average {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell B : ℕ}
    (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val))
    (f : CleanFullMemoryState P J ell B → ℂ)
    (source : RepeatedBigLists P J ell) (r : FixedOrderedResidues p) :
    fullActiveAverage f (cleanFullMemoryState N p source r) =
      repeatedBigSymmetrizeLinear (fun target => f (cleanFullMemoryState N p target r)) source := by
  have hs := (cleanFullSlotPermutationEquiv (G := G) J ell).sum_comp
    (fun τ => (fullActivePermutationWeight (fun _ : G => J + ell) τ : ℂ) *
      f (fullActivePermutation τ (cleanFullMemoryState N p source r)))
  unfold fullActiveAverage
  rw [← hs]
  simp only [clean_full_memory_permutation, fullActivePermutationWeight,
    Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [← mul_sum]
  change _ = (Fintype.card (PhysicalPermutations G J ell) : ℂ)⁻¹ * _
  rw [Fintype.card_congr (cleanFullSlotPermutationEquiv (G := G) J ell)]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateMacroQIndices (c L : ℝ) (J : ℕ) : Finset ℕ :=
  (candidateQIndices c L).filter (fun j => j < J)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateQIndexSplit (c L : ℝ) (J : ℕ) :
    (candidateMicroQIndices c L J) ⊕ (candidateMacroQIndices c L J) ≃ candidateQIndices c L := by
  unfold candidateMicroQIndices candidateMacroQIndices
  apply Equiv.ofBijective
    (Sum.elim (fun j => ⟨j.val, (mem_filter.mp j.property).1⟩)
      (fun j => ⟨j.val, (mem_filter.mp j.property).1⟩))
  constructor
  · intro a b hab
    have hv := congrArg Subtype.val hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext hv)
      | inr b =>
        have ha := (mem_filter.mp a.property).2
        have hb := (mem_filter.mp b.property).2
        change a.val = b.val at hv
        omega
    | inr a =>
      cases b with
      | inl b =>
        have ha := (mem_filter.mp a.property).2
        have hb := (mem_filter.mp b.property).2
        change a.val = b.val at hv
        omega
      | inr b => exact congrArg Sum.inr (Subtype.ext hv)
  · intro j
    by_cases h : J ≤ j.val
    · exact ⟨Sum.inl ⟨j.val, mem_filter.mpr ⟨j.property, h⟩⟩, rfl⟩
    · exact ⟨Sum.inr ⟨j.val, mem_filter.mpr ⟨j.property, Nat.lt_of_not_ge h⟩⟩, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateQSlotSplit (c L : ℝ) (r J : ℕ) :
    ((candidateMicroQIndices c L J) × Fin r) ⊕ ((candidateMacroQIndices c L J) × Fin r) ≃
      (candidateQIndices c L) × Fin r :=
  (Equiv.sumProdDistrib _ _ _).symm.trans
    (Equiv.prodCongr (candidateQIndexSplit c L J) (Equiv.refl _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_choices_split (c L : ℝ) (r jStar J : ℕ) (hJ : J ≤ jStar) :
    (fun i => candidateQSlotChoices c L r jStar (candidateQSlotSplit c L r J i)) =
      Sum.elim (candidateMicroQSlotChoices c L r jStar J)
        (fun i : (candidateMacroQIndices c L J) × Fin r => candidateQBand (c*L) i.1.val) := by
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    have hlt := (mem_filter.mp i.1.property).2
    have hne : i.1.val ≠ jStar := by omega
    change (if i.1.val = jStar ∧ i.2.val = 0 then _ else _) = _
    rw [if_neg (fun h => hne h.1)]
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_normalization_split (c L : ℝ) (r J : ℕ) :
    (r.factorial : ℝ)^(candidateQIndices c L).card =
      (r.factorial : ℝ)^(candidateMicroQIndices c L J).card *
        (r.factorial : ℝ)^(candidateMacroQIndices c L J).card := by
  have hcard := Fintype.card_congr (candidateQIndexSplit c L J)
  simp only [Fintype.card_sum, Fintype.card_coe] at hcard
  rw [← pow_add, hcard]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_left_product_sum {I : Type*} [Fintype I] [DecidableEq I]
    (B : I → Finset ℕ) (α β : ℝ) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (∑ y : ∀ i, B i, if d * orderedSlotProduct B y = n then 1/(α*β) else 0) =
      if d ∣ n then (1/α) * orderedSlotWeight B β (n/d) else 0 := by
  classical
  by_cases hdn : d ∣ n
  · rw [if_pos hdn, orderedSlotWeight, mul_sum]
    apply sum_congr (by ext; simp)
    intro y _
    have hi : d * orderedSlotProduct B y = n ↔ orderedSlotProduct B y = n/d := by
      constructor
      · intro h
        rw [← h, Nat.mul_div_cancel_left _ hd]
      · intro h
        rw [h, Nat.mul_div_cancel' hdn]
    by_cases h : d * orderedSlotProduct B y = n
    · rw [if_pos h, if_pos (hi.mp h), one_div_mul_one_div]
    · rw [if_neg h, if_neg (fun he => h (hi.mpr he)), mul_zero]
  · rw [if_neg hdn]
    apply sum_eq_zero
    intro y _
    exact if_neg (fun h => hdn ⟨orderedSlotProduct B y, h.symm⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_split_majorant {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : I → Finset ℕ) (B : J → Finset ℕ)
    {α β : ℝ} (hα : 0 ≤ α) (hA : ∀ x : ∀ i, A i, 0 < orderedSlotProduct A x)
    (hB : ∀ n, orderedSlotWeight B β n ≤ 1) (n : ℕ)
    (R : (∀ i, A i) → Prop) [DecidablePred R]
    (hR : ∀ x y, orderedSlotProduct A x * orderedSlotProduct B y = n → R x) :
    orderedSlotWeight (Sum.elim A B) (α*β) n ≤
      ∑ x : ∀ i, A i, if orderedSlotProduct A x ∣ n ∧ R x then 1/α else 0 := by
  classical
  rw [ordered_slot_weight_sum_split]
  apply sum_le_sum
  intro x _
  by_cases hx : orderedSlotProduct A x ∣ n ∧ R x
  · rw [if_pos hx, ordered_slot_left_product_sum B α β (hA x), if_pos hx.1]
    exact (mul_le_mul_of_nonneg_left (hB _) (by positivity)).trans_eq (mul_one _)
  · rw [if_neg hx]
    apply le_of_eq
    apply sum_eq_zero
    intro y _
    apply if_neg
    intro h
    exact hx ⟨⟨orderedSlotProduct B y, h.symm⟩, hR x y h⟩
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def chosenMarkSet {G : Type*} [Fintype G] (P : G → Finset ℕ)
    (x : ∀ g, P g) : Finset ℕ := univ.image (fun g => (x g).val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unmarkedDivisorSet {G : Type*} [Fintype G] (P : G → Finset ℕ)
    (x : ∀ g, P g) (u : ℕ) : Finset ℕ :=
  ((univ.biUnion P).filter (fun p => p ∣ u)) \ chosenMarkSet P x
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  (P : G → Finset ℕ)
  (hdisj : Pairwise (fun g h => Disjoint (P g) (P h)))
  (x : ∀ g, P g)
include G sharedInstance1 P hdisj x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chosen_mark_injective  :
    Function.Injective (fun g => (x g).val) := by
  intro g h heq
  change (x g).val = (x h).val at heq
  by_contra hne
  exact disjoint_left.mp (hdisj hne) (x g).property (by rw [heq]; exact (x h).property)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chosen_mark_card  :
    (chosenMarkSet P x).card = Fintype.card G := by
  rw [chosenMarkSet, card_image_of_injective _ (chosen_mark_injective P hdisj x), card_univ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unmarked_divisor_card
    (u : ℕ) (hx : ∀ g, (x g).val ∣ u) :
    (unmarkedDivisorSet P x u).card = ∑ g, (((P g).filter (fun p => p ∣ u)).card - 1) := by
  classical
  have hsub : chosenMarkSet P x ⊆ (univ.biUnion P).filter (fun p => p ∣ u) := by
    intro p hp
    obtain ⟨g, _, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨g, mem_univ _, (x g).property⟩, hx g⟩
  have hcard : ((univ.biUnion P).filter (fun p => p ∣ u)).card =
      ∑ g, ((P g).filter (fun p => p ∣ u)).card := by
    rw [filter_biUnion]
    apply card_biUnion
    intro g _ h _ hne
    exact (hdisj hne).mono (filter_subset _ _) (filter_subset _ _)
  rw [unmarkedDivisorSet, card_sdiff_of_subset hsub, hcard, chosen_mark_card P hdisj x]
  have hone : ∀ g ∈ (univ : Finset G), 1 ≤ ((P g).filter (fun p => p ∣ u)).card := by
    intro g _
    exact card_pos.mpr ⟨(x g).val, mem_filter.mpr ⟨(x g).property, hx g⟩⟩
  rw [sum_tsub_distrib univ hone]
  simp only [sum_const, card_univ, smul_eq_mul, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_mark_choice_product
    (q : ℝ) (V : G → ℝ) (u : ℕ) :
    (∏ g, if (x g).val ∣ u then q^(((P g).filter (fun p => p ∣ u)).card - 1)/V g else 0) =
      if ∀ g, (x g).val ∣ u then q^(unmarkedDivisorSet P x u).card / (∏ g, V g) else 0 := by
  classical
  by_cases hx : ∀ g, (x g).val ∣ u
  · rw [if_pos hx]
    simp_rw [if_pos (hx _)]
    rw [prod_div_distrib, prod_pow_eq_pow_sum, unmarked_divisor_card P hdisj x u hx]
  · rw [if_neg hx]
    obtain ⟨g, hg⟩ := not_forall.mp hx
    exact prod_eq_zero (mem_univ g) (if_neg hg)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_marked_weight_unmarked_sum {G : Type*} [DecidableEq G] (groups : Finset G)
    (P : G → Finset ℕ) (q : ℝ) (V : G → ℝ)
    (hdisj : Pairwise (fun g h : groups => Disjoint (P g.val) (P h.val))) (u : ℕ) :
    markedDivisorWeight groups P q V (fun _ => 1) (u : ℤ) =
      ∑ x : ∀ g : groups, P g.val,
        if ∀ g, (x g).val ∣ u then
          q^(unmarkedDivisorSet (fun g : groups => P g.val) x u).card / (∏ g ∈ groups, V g)
        else 0 := by
  classical
  rw [one_marked_weight_choice_sum]
  apply sum_congr (by ext; simp)
  intro x _
  have hOmega (g : G) : physicalOmega P g (u : ℤ) = ((P g).filter (fun p => p ∣ u)).card := by
    simp only [physicalOmega, physicalDivisorPool, Int.natCast_dvd_natCast]
  simp_rw [hOmega, Int.natCast_dvd_natCast]
  rw [one_mark_choice_product (fun g : groups => P g.val) hdisj x q (fun g => V g.val) u]
  rw [prod_coe_sort groups V]
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalGhostBirthAtom {P : Type*} (n : P → ℕ)
    (μ : P → ℝ) (q ρ V : ℝ) (z : UnrestrictedResidueParticle n) : ℝ :=
  |physicalGhostBirth n q ρ V z| * unrestrictedResidueWeight μ z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_ghost_birth_atom_nonneg {P : Type*} (n : P → ℕ)
    (μ : P → ℝ) (q ρ V : ℝ) (hμ : ∀ p, 0 ≤ μ p)
    (z : UnrestrictedResidueParticle n) : 0 ≤ physicalGhostBirthAtom n μ q ρ V z :=
  mul_nonneg (abs_nonneg _) (hμ z.1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_ghost_birth_atom_residue_sum {P : Type*} (n : P → ℕ)
    [∀ p, NeZero (n p)] (μ : P → ℝ) (q ρ V : ℝ) (p : P) :
    (∑ r : ZMod (n p), physicalGhostBirthAtom n μ q ρ V ⟨p, r⟩) =
      |(1 - q) * V / ρ| * μ p := by
  rw [sum_eq_single (0 : ZMod (n p))]
  · simp [physicalGhostBirthAtom, physicalGhostBirth, unrestrictedResidueHit,
      unrestrictedResidueWeight]
  · intro r _ hr
    simp [physicalGhostBirthAtom, physicalGhostBirth, unrestrictedResidueHit, hr]
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_ghost_birth_atom_prime_sum {P : Type*} [Fintype P] [DecidableEq P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (μ : P → ℝ) (q ρ V : ℝ) (p : P) :
    (∑ z : UnrestrictedResidueParticle n, if z.1 = p then
      physicalGhostBirthAtom n μ q ρ V z else 0) = |(1 - q) * V / ρ| * μ p := by
  rw [Fintype.sum_sigma, sum_eq_single p]
  · simp only [ite_true]
    exact physical_ghost_birth_atom_residue_sum n μ q ρ V p
  · intro a _ ha
    simp only [ha, if_false, sum_const_zero]
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_ghost_birth_atom_total {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (μ : P → ℝ) (q ρ V : ℝ) :
    (∑ z : UnrestrictedResidueParticle n, physicalGhostBirthAtom n μ q ρ V z) =
      |(1 - q) * V / ρ| * ∑ p, μ p := by
  rw [Fintype.sum_sigma]
  simp_rw [physical_ghost_birth_atom_residue_sum]
  exact (mul_sum _ _ _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_ghost_birth_atom_tagged_sum {G : Type*} {P : G → Type*}
    (g : G) [Fintype (P g)] (n : P g → ℕ) [∀ p, NeZero (n p)]
    (μ : P g → ℝ) (q ρ V : ℝ) (p : P g) :
    (∑ z : UnrestrictedResidueParticle n, if (⟨g, z.1⟩ : Sigma P) = ⟨g, p⟩ then
      physicalGhostBirthAtom n μ q ρ V z else 0) = |(1 - q) * V / ρ| * μ p := by
  simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using
    physical_ghost_birth_atom_prime_sum n μ q ρ V p
end Bounty
end
section
open scoped Classical
namespace Bounty
section Physical
variable {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin N → Finset (Fin J)) (k : ℤ) (L R : PhysicalMarkLists P J ell)
  (H : (g : Fin N) → Finset ↥(P g))
  (q : (g : Fin N) → BoundedOrderedTuple
    (UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) B)
  (e : PhysicalFullEdgeEvent C k (physicalFullMemoryState C L q))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_edge_phase_avoidance_factor :
    physicalFullEdgePhase C k L R H q e =
      (if ∀ g i, (e.2 g).2.2.2 i ∉ H g then 1 else 0) *
        physicalFullEdgePhase C k L R (fun _ => ∅) q e := by
  unfold physicalFullEdgePhase
  by_cases h : physicalListAdmissible C e.1 L R
  · rw [if_pos h, if_pos h]
    exact full_edge_ledger_phase_factor _ _ _ _ _ _ _ _ _ _
  · rw [if_neg h, if_neg h, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_edge_phase_fresh_injective
    (hphase : physicalFullEdgePhase C k L R H q e ≠ 0) (g : Fin N) :
    Function.Injective (e.2 g).2.2.2 := by
  have ha : physicalListAdmissible C e.1 L R := by
    by_contra h
    exact hphase (by simp only [physicalFullEdgePhase, if_neg h])
  have hp := hphase
  rw [physicalFullEdgePhase, if_pos ha] at hp
  apply full_edge_ledger_phase_fresh_injective _ _ _ _ _ _ _ _ _ _ hp
  intro h
  rw [physical_full_split_state_eq]
  exact Function.Embedding.injective _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_edge_phase_birth_factor :
    physicalFullEdgePhase C k L R H q e =
      (if (∀ g i, (e.2 g).2.2.2 i ∉ H g) ∧
          (∀ g, Function.Injective (e.2 g).2.2.2) then 1 else 0) *
        physicalFullEdgePhase C k L R (fun _ => ∅) q e := by
  rw [physical_full_edge_phase_avoidance_factor C k L R H q e]
  by_cases hz : physicalFullEdgePhase C k L R (fun _ => ∅) q e = 0
  · simp only [hz, mul_zero]
  · have hd := physical_full_edge_phase_fresh_injective C k L R (fun _ => ∅) q e hz
    simp only [hd, forall_true_iff, and_true]
end Physical
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_run_history_congr {R : Type*} [Fintype R] [DecidableEq R]
    (a a' : ℕ → Bool) (h h' : ℕ → R) (η η' : ℕ → ℝ) (β V : ℝ) (n : ℕ)
    (ha : ∀ j ≤ n, a j = a' j) (hh : ∀ j ≤ n, h j = h' j)
    (hη : ∀ j ≤ n, η j = η' j) :
    ghostPhaseRunHistory a h η β V n = ghostPhaseRunHistory a' h' η' β V n := by
  unfold ghostPhaseRunHistory
  rw [ha n le_rfl]
  apply sum_congr rfl
  intro x hx
  congr 1
  apply finite_path_action_prefix_congr
  · intro j hj u v
    simp only [ha j (by omega), ha (j + 1) (by omega), hh j (by omega),
      hh (j + 1) (by omega), hη (j + 1) (by omega)]
  · intro u
    simp only [ha 0 (by omega), hh 0 (by omega), hη 0 (by omega)]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cleanFullSharedSlots {G : Type*} {J ell : ℕ}
    (C : G → Finset (Fin J)) (g : G) : Finset (Fin (J + ell)) :=
  (physicalSharedSlots (ell := ell) (C g)).map finSumFinEquiv.toEmbedding
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cleanFullSharedSlots_mem {G : Type*} {J ell : ℕ}
    (C : G → Finset (Fin J)) (g : G) (s : PhysicalSlots J ell) :
    finSumFinEquiv s ∈ cleanFullSharedSlots C g ↔ ¬ repeatedBigUnshared C g s := by
  cases s <;> simp [cleanFullSharedSlots, physicalSharedSlots, repeatedBigUnshared]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cleanFullUnsharedSlotEquiv {G : Type*} {J ell : ℕ}
    (C : G → Finset (Fin J)) (g : G) :
    ↥((cleanFullSharedSlots (ell := ell) C g)ᶜ) ≃
      {s : PhysicalSlots J ell // repeatedBigUnshared C g s} where
  toFun i := ⟨finSumFinEquiv.symm i.val, by
    have hi : i.val ∉ cleanFullSharedSlots C g := mem_compl.mp i.property
    have hh := cleanFullSharedSlots_mem C g (finSumFinEquiv.symm i.val)
    rw [Equiv.apply_symm_apply] at hh
    exact not_not.mp (mt hh.mpr hi)⟩
  invFun s := ⟨finSumFinEquiv s.val, mem_compl.mpr (by
    rw [cleanFullSharedSlots_mem]
    exact not_not.mpr s.property)⟩
  left_inv i := Subtype.ext (Equiv.apply_symm_apply finSumFinEquiv i.val)
  right_inv s := Subtype.ext (Equiv.symm_apply_apply finSumFinEquiv s.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanFullUnsharedIndex {G : Type*} {J ell : ℕ}
    (C : G → Finset (Fin J)) (g : G) :
    Fin (cleanFullSharedSlots (ell := ell) C g)ᶜ.card ≃
      {s : PhysicalSlots J ell // repeatedBigUnshared C g s} :=
  (cleanFullSharedSlots C g)ᶜ.equivFin.symm.trans (cleanFullUnsharedSlotEquiv C g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanFullFreshEquiv {G : Type*} (P : G → Finset ℕ) {J ell : ℕ}
    (C : G → Finset (Fin J)) :
    (∀ g, Fin (cleanFullSharedSlots (ell := ell) C g)ᶜ.card → P g) ≃
      RepeatedBigFresh P C ell :=
  Equiv.piCongrRight (fun g => Equiv.arrowCongr (cleanFullUnsharedIndex C g) (Equiv.refl (P g)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cleanFullFreshEquiv_apply_index {G : Type*} (P : G → Finset ℕ) {J ell : ℕ}
    (C : G → Finset (Fin J))
    (fresh : ∀ g, Fin (cleanFullSharedSlots (ell := ell) C g)ᶜ.card → P g)
    (g : G) (i : Fin (cleanFullSharedSlots (ell := ell) C g)ᶜ.card) :
    cleanFullFreshEquiv P C fresh g (cleanFullUnsharedIndex C g i) = fresh g i := by
  change fresh g ((cleanFullUnsharedIndex C g).symm (cleanFullUnsharedIndex C g i)) = _
  rw [Equiv.symm_apply_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cleanFullFreshEquiv_weight {G : Type*} [Fintype G] (P : G → Finset ℕ)
    {J ell : ℕ} (C : G → Finset (Fin J)) (μ : ∀ g, P g → ℝ)
    (fresh : ∀ g, Fin (cleanFullSharedSlots (ell := ell) C g)ᶜ.card → P g) :
    (∏ g, ∏ s, μ g (cleanFullFreshEquiv P C fresh g s)) =
      ∏ g, ∏ i, μ g (fresh g i) := by
  apply prod_congr rfl
  intro g _
  exact Equiv.prod_comp (cleanFullUnsharedIndex C g).symm (fun i => μ g (fresh g i))
section
variable
  {G : Type*}
  {P : G → Finset ℕ}
  {J ell B : ℕ}
  (C : G → Finset (Fin J))
  (N : G → Fin (B + 1))
  (p : FixedOrderedMemoryLabels P (fun g => (N g).val))
  (source : RepeatedBigLists P J ell)
  (r : FixedOrderedResidues p)
  (fresh : ∀ g, Fin (cleanFullSharedSlots (ell := ell) C g)ᶜ.card → P g)
include G P J ell B C N p source r fresh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cleanFullMemoryState_split_fill  :
    productActiveMemorySplit (cleanFullSharedSlots C) B
        (cleanFullMemoryState N p (repeatedBigFill C source (cleanFullFreshEquiv P C fresh)) r) =
      ((productActiveMemorySplit (cleanFullSharedSlots C) B
        (cleanFullMemoryState N p source r)).1,
       fun g => (fresh g, ⟨N g, fun j => ⟨p g j, r g j⟩⟩)) := by
  apply Prod.ext
  · funext g i
    change repeatedBigFill C source (cleanFullFreshEquiv P C fresh) g
      (finSumFinEquiv.symm (((cleanFullSharedSlots C g).equivFin.symm i).val)) = _
    have hs := ((cleanFullSharedSlots (ell := ell) C g).equivFin.symm i).property
    have hh := cleanFullSharedSlots_mem C g
      (finSumFinEquiv.symm (((cleanFullSharedSlots C g).equivFin.symm i).val))
    rw [Equiv.apply_symm_apply] at hh
    simp only [repeatedBigFill, dif_neg (hh.mp hs)]
    rfl
  · funext g
    apply Prod.ext
    · funext i
      change repeatedBigFill C source (cleanFullFreshEquiv P C fresh) g
        (cleanFullUnsharedIndex C g i).val = fresh g i
      rw [repeated_big_fill_unshared, cleanFullFreshEquiv_apply_index]
    · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cleanFullMemoryState_reassemble_fill  :
    (productActiveMemorySplit (cleanFullSharedSlots C) B).symm
      ((productActiveMemorySplit (cleanFullSharedSlots C) B
        (cleanFullMemoryState N p source r)).1,
       fun g => (fresh g, ⟨N g, fun j => ⟨p g j, r g j⟩⟩)) =
      cleanFullMemoryState N p (repeatedBigFill C source (cleanFullFreshEquiv P C fresh)) r := by
  rw [← cleanFullMemoryState_split_fill C N p source r fresh, Equiv.symm_apply_apply]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_fresh_weighted_sum {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : G → Finset (Fin J)) (F : RepeatedBigFresh P C ell → ℂ) :
    (∑ fresh : ∀ g, Fin (cleanFullSharedSlots (ell := ell) C g)ᶜ.card → P g,
      ((∏ g, ∏ i, tiltedPhysicalBirthLaw V g (b g) (fresh g i) : ℝ) : ℂ) *
        F (cleanFullFreshEquiv P C fresh)) =
      ∑ fresh : RepeatedBigFresh P C ell, (repeatedBigFreshMass V b C fresh : ℂ) * F fresh := by
  have h := (cleanFullFreshEquiv P C).sum_comp
    (fun fresh => (repeatedBigFreshMass V b C fresh : ℂ) * F fresh)
  simpa only [repeatedBigFreshMass, cleanFullFreshEquiv_weight] using h
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_bounded_clean_event_length {P : Type*}
    (n : P → ℕ) (Δ D : ℤ) (t B : ℕ)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (e : UnrestrictedBoundedEvent n Δ D t B s)
    (he : e.1 = ∅ ∧ e.2.1 = ∅) :
    (unrestrictedBoundedEventTarget n Δ D t B s e).2.1.val = s.2.1.val := by
  rcases e with ⟨stores, promotions, select, fresh⟩
  rcases he with ⟨hs, hp⟩
  dsimp only at hs hp
  subst stores
  subst promotions
  have hs := unrestricted_clean_promotion_unique (unrestrictedResidueEligible n Δ D s.2.2) select
  subst select
  have hlen := unrestricted_clean_output_length s.1 s.2.2 (unrestrictedResidueSeed n)
    (unrestrictedResidueTransport n Δ) (unrestrictedResidueEligible n Δ D s.2.2)
  have hb : (unrestrictedEdgeOutput s.1 s.2.2 (unrestrictedResidueSeed n)
      (unrestrictedResidueTransport n Δ) ∅ ∅
      (unrestrictedCleanPromotion t (unrestrictedResidueEligible n Δ D s.2.2))).1 ≤ B := by
    rw [hlen]
    exact Nat.le_of_lt_succ s.2.1.isLt
  unfold unrestrictedBoundedEventTarget
  rw [dif_pos hb]
  exact hlen
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_joint_clean_event_total_memory {G : Type*} [Fintype G]
    {P : G → Type*} (n : ∀ g, P g → ℕ) (Δ D : G → ℤ) (t : G → ℕ) (B : ℕ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B)
    (e : UnrestrictedJointEvent n Δ D t B s)
    (he : ∀ g, (e g).1 = ∅ ∧ (e g).2.1 = ∅) :
    productTotalMemory (unrestrictedJointEventTarget n Δ D t B s e) =
      productTotalMemory s := by
  apply sum_congr rfl
  intro g hg
  exact unrestricted_bounded_clean_event_length (n g) (Δ g) (D g) (t g) B (s g) (e g) (he g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_joint_clean_event_weight {G : Type*} [Fintype G]
    {P : G → Type*} (n : ∀ g, P g → ℕ) (Δ D : G → ℤ)
    (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ) (t : G → ℕ) (B : ℕ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B)
    (e : UnrestrictedJointEvent n Δ D t B s)
    (he : ∀ g, (e g).1 = ∅ ∧ (e g).2.1 = ∅) :
    unrestrictedJointCutoffEventWeight n Δ D μ ρ V t B s e =
      if productTotalMemory s ≤ B then
        ∏ g, unrestrictedBoundedEventWeight (n g) (Δ g) (D g) (μ g) ρ (V g) (t g) B (s g) (e g)
      else 0 := by
  unfold unrestrictedJointCutoffEventWeight
  rw [unrestricted_joint_clean_event_total_memory n Δ D t B s e he]
  simp only [and_self]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Paths
variable {K X : Type*} (E : K → X → Type*) (target : ∀ k x, E k x → X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_local_phase_occurrences (phase : ∀ k x, E k x → ℂ)
    (steps : List K) (x : X) (p : FiniteEventPath E target steps x) :
    finiteEventLocalPhase E target phase steps x p =
      ∏ i : Fin steps.length, phase (steps.get i)
        (finiteEventPathOccurrence E target steps x p i).1
        (finiteEventPathOccurrence E target steps x p i).2 := by
  induction steps generalizing x with
  | nil => simp only [finiteEventLocalPhase, List.length_nil, Fin.prod_univ_zero]
  | cons k steps ih =>
    calc
      _ = phase k x p.1 * finiteEventLocalPhase E target phase steps (target k x p.1) p.2 := rfl
      _ = phase k x p.1 * ∏ i : Fin steps.length, phase (steps.get i)
          (finiteEventPathOccurrence E target steps (target k x p.1) p.2 i).1
          (finiteEventPathOccurrence E target steps (target k x p.1) p.2 i).2 :=
        congrArg (phase k x p.1 * ·) (ih (target k x p.1) p.2)
      _ = _ := (Fin.prod_univ_succ (fun i : Fin (steps.length + 1) =>
        phase ((k :: steps).get i) (finiteEventPathOccurrence E target (k :: steps) x p i).1
          (finiteEventPathOccurrence E target (k :: steps) x p i).2)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_local_phase_indicator_factor
    (phase residual : ∀ k x, E k x → ℂ) (condition : ∀ k x, E k x → Prop)
    (hphase : ∀ k x e, phase k x e = (if condition k x e then 1 else 0) * residual k x e)
    (steps : List K) (x : X) (p : FiniteEventPath E target steps x) :
    finiteEventLocalPhase E target phase steps x p =
      (if ∀ i : Fin steps.length, condition (steps.get i)
        (finiteEventPathOccurrence E target steps x p i).1
        (finiteEventPathOccurrence E target steps x p i).2 then 1 else 0) *
      finiteEventLocalPhase E target residual steps x p := by
  rw [finite_event_local_phase_occurrences, finite_event_local_phase_occurrences]
  simp_rw [hphase]
  rw [prod_mul_distrib]
  congr 1
  by_cases h : ∀ i : Fin steps.length, condition (steps.get i)
      (finiteEventPathOccurrence E target steps x p i).1
      (finiteEventPathOccurrence E target steps x p i).2
  · rw [if_pos h]
    calc
      _ = ∏ _i : Fin steps.length, (1 : ℂ) := prod_congr rfl (fun i _ => if_pos (h i))
      _ = 1 := prod_const_one
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)
end Paths
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complex_indicator_and_of_iff (C A D : Prop)
    (dC : Decidable C) (dA : Decidable A) (dD : Decidable D) (h : C ↔ A ∧ D) :
    @ite ℂ C dC 1 0 = @ite ℂ A dA 1 0 * @ite ℂ D dD 1 0 := by
  let : Decidable C := dC
  let : Decidable A := dA
  let : Decidable D := dD
  by_cases hc : C
  · rcases h.mp hc with ⟨ha, hd⟩
    simp only [if_pos hc, if_pos ha, if_pos hd, one_mul]
  · by_cases ha : A
    · have hd : ¬ D := fun hd => hc (h.mpr ⟨ha, hd⟩)
      simp only [if_neg hc, if_pos ha, if_neg hd, mul_zero]
    · simp only [if_neg hc, if_neg ha, zero_mul]
section Ledger
variable {K L X : Type*} (E : K → X → Type*) (target : ∀ k x, E k x → X)
  (update : ∀ k, L → (x : X) → E k x → L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_ledger_event_local_phase (phase : ∀ k x, E k x → ℂ)
    (steps : List K) (l : L) (x : X)
    (p : FiniteEventPath (fun k (s : L × X) => E k s.2)
      (finiteLedgerEventTarget E target update) steps (l, x)) :
    finiteEventLocalPhase (fun k (s : L × X) => E k s.2)
      (finiteLedgerEventTarget E target update) (fun k s => phase k s.2) steps (l, x) p =
      finiteEventLocalPhase E target phase steps x (finiteLedgerEventPathEquiv E target update steps l x p) := by
  induction steps generalizing l x with
  | nil => rfl
  | cons k steps ih =>
    rcases p with ⟨e, p⟩
    exact congrArg (phase k x e * ·) (ih (update k l x e) (target k x e) p)
end Ledger
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def boundedGhostSkeletonOutputCount {P Z : Type*} (t B : ℕ)
    (s : BoundedOrderedState P Z t B) (b : Fin (B + 1))
    (retained : Finset (Fin s.2.1.val)) : ℕ :=
  if retained.card + b.val ≤ B then retained.card + b.val else s.2.1.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ghost_target_count {P Z : Type*} (t B : ℕ)
    (s : BoundedOrderedState P Z t B) (b : Fin (B + 1))
    (retained : Finset (Fin s.2.1.val)) (births : Fin b.val → Z) :
    (boundedGhostEventTarget t B s ⟨b, retained, births⟩).2.1.val =
      boundedGhostSkeletonOutputCount t B s b retained := by
  unfold boundedGhostEventTarget retainedBirthTuple boundedGhostSkeletonOutputCount
  dsimp only
  split_ifs <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupled_ghost_skeleton_target_memory {G : Type*} [Fintype G]
    {P Z : G → Type*} (t : G → ℕ) (B : ℕ)
    (s : ProductBoundedOrderedState P Z t B) (sk : CoupledGhostSkeleton t B s)
    (births : CoupledGhostSamples t B s sk) :
    productTotalMemory (coupledGhostJointEventTarget t B s
      ((coupledGhostSkeletonEquiv t B s).symm ⟨sk, births⟩)) =
      ∑ g, boundedGhostSkeletonOutputCount (t g) B (s g) (sk g).1 (sk g).2 := by
  apply sum_congr rfl
  intro g _
  exact bounded_ghost_target_count (t g) B (s g) (sk g).1 (sk g).2 _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedSkeletonOutputCount {P : Type*} (n : P → ℕ) (Δ D : ℤ)
    (t B : ℕ) (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (sk : UnrestrictedLocalEdgeSkeleton n Δ D t B s) : ℕ :=
  let size := (unrestrictedEdgeOutput s.1 s.2.2 (unrestrictedResidueSeed n)
    (unrestrictedResidueTransport n Δ) sk.1 sk.2.1 sk.2.2).1
  if size ≤ B then size else s.2.1.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_bounded_skeleton_target_count {P : Type*} (n : P → ℕ) (Δ D : ℤ)
    (t B : ℕ) (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (sk : UnrestrictedLocalEdgeSkeleton n Δ D t B s)
    (fresh : UnrestrictedFreshLabels P sk.2.1) :
    (unrestrictedBoundedEventTarget n Δ D t B s ⟨sk.1, sk.2.1, sk.2.2, fresh⟩).2.1.val =
      unrestrictedSkeletonOutputCount n Δ D t B s sk := by
  unfold unrestrictedBoundedEventTarget unrestrictedSkeletonOutputCount
  dsimp only
  split_ifs <;> rfl
end Bounty
end
section
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_finset_card_le_real_span (S : Finset ℕ) {a b : ℝ} (hab : a ≤ b)
    (hS : ∀ n ∈ S, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b) : (S.card : ℝ) ≤ b-a+1 := by
  classical
  by_cases hs : S.Nonempty
  · let lo := S.min' hs
    let hi := S.max' hs
    have hlh : lo ≤ hi := S.min'_le_max' hs
    have hsub : S ⊆ Icc lo hi := by
      intro n hn
      exact mem_Icc.mpr ⟨S.min'_le n hn, S.le_max' n hn⟩
    have hc : S.card ≤ hi-lo+1 := by
      have h := card_le_card hsub
      rw [Nat.card_Icc] at h
      omega
    have hcR := Nat.cast_le (α := ℝ).mpr hc
    rw [Nat.cast_add, Nat.cast_sub hlh, Nat.cast_one] at hcR
    have hlo := (hS lo (S.min'_mem hs)).1
    have hhi := (hS hi (S.max'_mem hs)).2
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero]
    linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_log2_real_bounds {n : ℕ} (hn : 0 < n) :
    Real.log (n : ℝ)/Real.log 2 - 1 < (n.log2 : ℝ) ∧
      (n.log2 : ℝ) ≤ Real.log (n : ℝ)/Real.log 2 := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow := (Nat.log2_eq_iff hn.ne').mp (rfl : n.log2 = n.log2)
  have hupper : (n : ℝ) < (2 : ℝ)^(n.log2+1) := by exact_mod_cast hpow.2
  have hlog := Real.log_lt_log (Nat.cast_pos.mpr hn) hupper
  rw [Real.log_pow] at hlog
  constructor
  · rw [div_sub_one htwo.ne', div_lt_iff₀ htwo]
    push_cast at hlog
    nlinarith
  · exact Real.log2_le_logb n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_indices_card_window (S : Finset ℕ) {a b : ℝ} (hab : a ≤ b)
    (hS : ∀ n ∈ S, 0 < n ∧ Real.exp a ≤ (n : ℝ) ∧ (n : ℝ) ≤ Real.exp b) :
    ((dyadicNatIndices S).card : ℝ) ≤ (b-a)/Real.log 2 + 2 := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hspan : a/Real.log 2-1 ≤ b/Real.log 2 := by
    have := div_le_div_of_nonneg_right hab htwo.le
    linarith
  have hbound : ∀ k ∈ dyadicNatIndices S,
      a/Real.log 2-1 ≤ (k : ℝ) ∧ (k : ℝ) ≤ b/Real.log 2 := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    obtain ⟨hn0, hnlo, hnhi⟩ := hS n hn
    have hb := dyadic_log2_real_bounds hn0
    have hlo : a ≤ Real.log (n : ℝ) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos a) hnlo
    have hhi : Real.log (n : ℝ) ≤ b := by
      simpa only [Real.log_exp] using Real.log_le_log (Nat.cast_pos.mpr hn0) hnhi
    constructor
    · have := div_le_div_of_nonneg_right hlo htwo.le
      linarith
    · exact hb.2.trans (div_le_div_of_nonneg_right hhi htwo.le)
  have h := nat_finset_card_le_real_span (dyadicNatIndices S) hspan hbound
  convert h using 1; ring
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_retention_length_sum {Z : Type*} {d : ℕ}
    (old : Fin d → Z) (A D : Z → ℝ) (v : ℝ) :
    (∑ r : Finset (Fin d), ((∏ i ∈ r, A (old i)) *
      (∏ i ∈ univ \ r, |D (old i)|)) * v ^ r.card) =
      ∏ i, (A (old i) * v + |D (old i)|) := by
  rw [Finset.prod_add, powerset_univ]
  apply sum_congr rfl
  intro r _
  rw [prod_mul_distrib, prod_const]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_uncut_length_sum {P Z : Type*} [Fintype Z]
    (A D C ν : Z → ℝ) (v : ℝ) (t B : ℕ) (s : BoundedOrderedState P Z t B) :
    (∑ b : Fin (B + 1), ∑ r : Finset (Fin s.2.1.val), ∑ births : Fin b.val → Z,
      (((∏ i ∈ r, A (s.2.2 i)) * (∏ i ∈ univ \ r, |D (s.2.2 i)|)) *
        (∏ i, |C (births i)| * ν (births i)) / (b.val.factorial : ℝ)) * v ^ (r.card + b.val)) =
      (∏ i, (A (s.2.2 i) * v + |D (s.2.2 i)|)) *
        ∑ b ∈ range (B + 1), ((∑ z, |C z| * ν z) * v) ^ b / (b.factorial : ℝ) := by
  have hb (b : Fin (B + 1)) (r : Finset (Fin s.2.1.val)) :
      (∑ births : Fin b.val → Z,
        (((∏ i ∈ r, A (s.2.2 i)) * (∏ i ∈ univ \ r, |D (s.2.2 i)|)) *
          (∏ i, |C (births i)| * ν (births i)) / (b.val.factorial : ℝ)) * v ^ (r.card + b.val)) =
        (((∏ i ∈ r, A (s.2.2 i)) * (∏ i ∈ univ \ r, |D (s.2.2 i)|)) * v ^ r.card) *
          (((∑ z, |C z| * ν z) * v) ^ b.val / (b.val.factorial : ℝ)) := by
    calc
      _ = (((∏ i ∈ r, A (s.2.2 i)) * (∏ i ∈ univ \ r, |D (s.2.2 i)|)) * v ^ r.card) *
          (v ^ b.val / (b.val.factorial : ℝ)) *
          ∑ births : Fin b.val → Z, ∏ i, |C (births i)| * ν (births i) := by
            rw [mul_sum]
            apply sum_congr rfl
            intro births _
            rw [pow_add]
            ring
      _ = _ := by
        rw [← Fintype.prod_sum (fun (_ : Fin b.val) (z : Z) => |C z| * ν z), Fin.prod_const, mul_pow]
        ring
  simp_rw [hb]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [← sum_mul, ghost_retention_length_sum,
    Fin.sum_univ_eq_sum_range (fun b => ((∑ z, |C z| * ν z) * v) ^ b / (b.factorial : ℝ)) (B + 1)]
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigInitialError (s m J ell Q : ℕ) (xi P v : ℝ) : ℝ :=
  (1 + (2 : ℝ) ^ (m * s) * (((Q * Q : ℕ) : ℝ) / xi) ^ 2) *
    Real.sqrt ((s : ℝ) * (((ell + m : ℕ) : ℝ) * ((J + ell : ℕ) : ℝ)) / (v * P))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_initial_error_sq_le (s m J ell Q : ℕ)
    (xi P v : ℝ) (hP : 0 < P) (hv : 0 < v) (hell : ell ≤ m) :
    (repeatedBigInitialError s m J ell Q xi P v) ^ 2 ≤
      2 * repeatedBigNumericError s (2 * m) J ell (Q * Q) (xi ^ 2) 0 P v := by
  let u := (2 : ℝ) ^ (m * s) * (((Q * Q : ℕ) : ℝ) / xi) ^ 2
  let delta := (s : ℝ) * (((ell + m : ℕ) : ℝ) * ((J + ell : ℕ) : ℝ)) / (v * P)
  let d := (s : ℝ) * (((2 * m : ℕ) : ℝ) * (2 * ((J + ell : ℕ) : ℝ))) / (v * P)
  have hd : 0 ≤ delta := by dsimp [delta]; positivity
  have hdelta : delta ≤ d := by
    dsimp [delta, d]
    apply div_le_div_of_nonneg_right _ (mul_pos hv hP).le
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
    have hm : ((ell + m : ℕ) : ℝ) ≤ 2 * ((2 * m : ℕ) : ℝ) := by
      exact_mod_cast (show ell + m ≤ 2 * (2 * m) by omega)
    have hh := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (J + ell))
    nlinarith
  have hcoef : (1 + u) ^ 2 ≤ 2 * (1 + u ^ 2) := by nlinarith [sq_nonneg (u - 1)]
  have hpow : ((2 : ℝ) ^ (m * s)) ^ 2 = (2 : ℝ) ^ ((2 * m) * s) := by
    rw [← pow_mul]
    congr 1
    ring
  have hratio : ((((Q * Q : ℕ) : ℝ) / xi) ^ 2) =
      (((Q * Q) * (Q * Q) : ℕ) : ℝ) / (xi ^ 2) := by
    rw [div_pow]
    simp only [pow_two, Nat.cast_mul]
  have hu : u ^ 2 = (2 : ℝ) ^ ((2 * m) * s) *
      ((((Q * Q) * (Q * Q) : ℕ) : ℝ) / (xi ^ 2)) ^ 2 := by
    dsimp [u]
    rw [mul_pow, hpow, hratio]
  have hleft : (repeatedBigInitialError s m J ell Q xi P v) ^ 2 = (1 + u) ^ 2 * delta := by
    unfold repeatedBigInitialError
    rw [mul_pow, Real.sq_sqrt hd]
  have hright : repeatedBigNumericError s (2 * m) J ell (Q * Q) (xi ^ 2) 0 P v =
      (1 + u ^ 2) * d := by
    rw [hu]
    simp only [repeatedBigNumericError, mul_zero, zero_div, zero_add, d]
  rw [hleft, hright]
  have hc := mul_le_mul hcoef hdelta hd (by positivity : 0 ≤ 2 * (1 + u ^ 2))
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_repeated_big_initial_error_small (m J ell : ℕ)
    {a q x v c : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hx : 0 ≤ x)
    (hv : 0 < v) (hc : 0 < c) (hell : ell ≤ m) (E : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (s Q : ℕ) (xi P : ℝ),
      (s : ℝ) ≤ a * Real.log L → (Q : ℝ) ≤ L ^ q →
      L ^ (-x) ≤ xi → Real.exp (L ^ c) ≤ P →
      repeatedBigInitialError s m J ell Q xi P v ≤ L ^ (-E) := by
  filter_upwards [eventually_repeated_big_numeric_error_small (2 * m) J ell ha
      (show 0 ≤ 2 * q by positivity) (show 0 ≤ 2 * x by positivity)
      (show (0 : ℝ) ≤ 0 by norm_num) hv hc (2 * E + 2),
    eventually_ge_atTop (2 : ℝ)] with L herr hL
  intro s Q xi P hs hQ hxi hP
  have hL0 : 0 < L := by linarith
  have hP0 : 0 < P := (Real.exp_pos _).trans_le hP
  have hQ' : ((Q * Q : ℕ) : ℝ) ≤ L ^ (2 * q) := by
    calc
      _ = (Q : ℝ) ^ 2 := by simp [pow_two]
      _ ≤ (L ^ q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 2
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; ring
  have hxi' : L ^ (-(2 * x)) ≤ xi ^ 2 := by
    calc
      _ = (L ^ (-x)) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
        congr 1
        ring
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hL0.le _) hxi 2
  have hn := herr s (Q * Q) (xi ^ 2) 0 P hs hQ' hxi' le_rfl (by positivity) hP
  have hsquare := (repeated_big_initial_error_sq_le s m J ell Q xi P v hP0 hv hell).trans
    (mul_le_mul_of_nonneg_left hn (by norm_num))
  have hpower : 2 * L ^ (-(2 * E + 2)) ≤ (L ^ (-E)) ^ 2 := by
    have hden : 2 ≤ L ^ (2 : ℕ) := by nlinarith
    rw [show -(2 * E + 2) = (-E) * 2 - 2 by ring,
      Real.rpow_sub hL0, Real.rpow_mul hL0.le,
      ← mul_div_assoc]
    simp only [Real.rpow_two]
    apply (div_le_iff₀ (sq_pos_of_pos hL0)).mpr
    nlinarith [sq_nonneg (L ^ (-E))]
  have hfinal := hsquare.trans hpower
  nlinarith [Real.rpow_pos_of_pos hL0 (-E)]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_mellin_interval_variation {v Y : ℝ} {m n : ℕ}
    (hY : 0 < Y) (hmn : m < n) (hYm : Y ≤ (m+1 : ℕ)) (hn : (n : ℝ) ≤ 2*Y) :
    ‖harmonicMellinWeight v n‖+
      (∑ i ∈ Ioc m (n-1), ‖harmonicMellinWeight v (i+1)-harmonicMellinWeight v i‖) ≤
      (3+2*|v|)/Y := by
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hmn)
  have hYn : Y ≤ (n : ℝ) := hYm.trans (Nat.cast_le.mpr hmn)
  have hstep : ∀ i ∈ Ioc m (n-1),
      ‖harmonicMellinWeight v (i+1)-harmonicMellinWeight v i‖ ≤ (1+|v|)/Y^2 := by
    intro i hi
    have hYi : Y ≤ (i : ℝ) := hYm.trans (Nat.cast_le.mpr (mem_Ioc.mp hi).1)
    simpa only [add_sub_cancel_left, mul_one] using
      harmonic_mellin_weight_variation_lower_scale (v := v) hY hYi (show (i : ℝ) ≤ i+1 by linarith)
  have hcard : ((Ioc m (n-1)).card : ℝ) ≤ 2*Y := by
    apply le_trans _ hn
    rw [Nat.card_Ioc]
    exact_mod_cast ((Nat.sub_le (n-1) m).trans (Nat.sub_le n 1))
  calc
    _ ≤ 1/Y+∑ _i ∈ Ioc m (n-1), (1+|v|)/Y^2 := by
      apply add_le_add
      · rw [norm_harmonic_mellin_weight v hn0]
        exact one_div_le_one_div_of_le hY hYn
      · exact sum_le_sum hstep
    _ = 1/Y+((Ioc m (n-1)).card : ℝ)*((1+|v|)/Y^2) := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ 1/Y+(2*Y)*((1+|v|)/Y^2) := by gcongr
    _ = _ := by field_simp; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_harmonic_mellin_interval_sum_le {v Y B : ℝ} {m n : ℕ}
    (g : ℕ → ℂ) (hY : 0 < Y) (hmn : m < n) (hYm : Y ≤ (m+1 : ℕ))
    (hn : (n : ℝ) ≤ 2*Y) (hB : 0 ≤ B)
    (hprefix : ∀ i ∈ Icc m n, ‖∑ j ∈ Ioc m i, g j‖ ≤ B) :
    ‖∑ i ∈ Ioc m n, harmonicMellinWeight v i*g i‖ ≤ ((3+2*|v|)/Y)*B := by
  apply (norm_complex_sum_Ioc_le_of_interval_prefix
    (fun i => harmonicMellinWeight v i) g hmn hprefix).trans
  simpa only [Nat.cast_add, Nat.cast_one] using
    mul_le_mul_of_nonneg_right (harmonic_mellin_interval_variation (v := v) hY hmn hYm hn) hB
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteLabelMass {Z α : Type*} [Fintype Z] [DecidableEq α]
    (label : Z → α) (w : Z → ℝ) (a : α) : ℝ := ∑ z, if label z = a then w z else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteLabelMass_nonneg {Z α : Type*} [Fintype Z] [DecidableEq α]
    (label : Z → α) (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) (a : α) :
    0 ≤ finiteLabelMass label w a := by
  exact sum_nonneg fun z _ => by split_ifs <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteLabelMass_total {Z α : Type*} [Fintype Z] [Fintype α] [DecidableEq α]
    (label : Z → α) (w : Z → ℝ) : ∑ a, finiteLabelMass label w a = ∑ z, w z := by
  unfold finiteLabelMass
  rw [sum_comm]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem labeled_product_sum {I : Type*} [Fintype I] [DecidableEq I]
    (Z : I → Type*) [∀ i, Fintype (Z i)] {α : Type*} [Fintype α] [DecidableEq α]
    (label : ∀ i, Z i → α) (w : ∀ i, Z i → ℝ) (F : (I → α) → ℝ) :
    (∑ f : ∀ i, Z i, (∏ i, w i (f i)) * F (fun i => label i (f i))) =
      ∑ a : I → α, (∏ i, finiteLabelMass (label i) (w i) (a i)) * F a := by
  symm
  unfold finiteLabelMass
  simp_rw [Fintype.prod_sum (fun i z => if label i z = _ then w i z else 0), sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  simp only [prod_ite_zero, mem_univ, forall_const]
  have he (a : I → α) : (∀ i, label i (f i) = a i) ↔ (fun i => label i (f i)) = a :=
    ⟨fun h => funext h, fun h i => congrFun h i⟩
  simp_rw [he, ite_mul, zero_mul]
  exact Fintype.sum_ite_eq _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem labeled_birth_forest_sum_le {n : ℕ} (Z : Fin n → Type*) [∀ i, Fintype (Z i)]
    {α : Type*} [Fintype α] [DecidableEq α]
    (label : ∀ i, Z i → α) (w : ∀ i, Z i → ℝ) (code : BirthForestCode n)
    (M ε : Fin n → ℝ) (hM : ∀ i, 0 ≤ M i) (hε : ∀ i, 0 ≤ ε i)
    (hw : ∀ i z, 0 ≤ w i z) (hsum : ∀ i, ∑ z, w i z ≤ M i)
    (hatom : ∀ i a, finiteLabelMass (label i) (w i) a ≤ ε i) :
    (∑ f : ∀ i, Z i, if birthForestEqualValues code (fun i => label i (f i)) then
      ∏ i, w i (f i) else 0) ≤ ∏ i, match code i with | none => M i | some _ => ε i := by
  have he := labeled_product_sum Z label w (fun a => if birthForestEqualValues code a then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at he
  rw [he]
  have hb := birthForestCausalMass_le_coordinate_costs code
    (fun i _ a => finiteLabelMass (label i) (w i) a) M ε hM hε
    (fun i _ a => finiteLabelMass_nonneg _ _ (hw i) a)
    (fun i _ => (finiteLabelMass_total (label i) (w i)).le.trans (hsum i))
    (fun i _ a => hatom i a)
  apply le_trans ?_ hb
  apply le_of_eq
  unfold birthForestCausalMass birthForestCausalAssignmentMass
  apply sum_congr rfl
  intro f _
  rw [birthForestAssignmentMass_eq]
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def residueEligibleReindex {P : Type*} (n : P → ℕ) (Δ D : ℤ)
    {N : ℕ} (old : Fin N → UnrestrictedResidueParticle n) (τ : Equiv.Perm (Fin N)) :
    unrestrictedResidueEligible n Δ D old ≃ unrestrictedResidueEligible n Δ D (old ∘ τ) where
  toFun j := ⟨τ.symm j, by
    rw [unrestricted_residue_eligible_perm, mem_unrestrictedPermutedEligible,
      Equiv.apply_symm_apply]
    exact j.property⟩
  invFun := fun ⟨j, hj⟩ => ⟨τ j, by
    rwa [unrestricted_residue_eligible_perm, mem_unrestrictedPermutedEligible] at hj⟩
  left_inv j := by ext; simp
  right_inv j := by ext; simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def residuePromotionReindex {P I : Type*} (n : P → ℕ) (Δ D : ℤ)
    {N : ℕ} (old : Fin N → UnrestrictedResidueParticle n) (τ : Equiv.Perm (Fin N)) :
    (I ↪ ↥(unrestrictedResidueEligible n Δ D old)) ≃
      (I ↪ ↥(unrestrictedResidueEligible n Δ D (old ∘ τ))) :=
  Equiv.embeddingCongr (Equiv.refl I) (residueEligibleReindex n Δ D old τ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem residuePromotionReindex_val {P I : Type*} (n : P → ℕ) (Δ D : ℤ)
    {N : ℕ} (old : Fin N → UnrestrictedResidueParticle n) (τ : Equiv.Perm (Fin N))
    (e : I ↪ ↥(unrestrictedResidueEligible n Δ D old)) (i : I) :
    (residuePromotionReindex n Δ D old τ e i).val = τ.symm (e i).val := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def boundedEdgeMemoryReindex {P : Type*} (n : P → ℕ) (Δ D : ℤ)
    {t B : ℕ} (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (τ : Equiv.Perm (Fin s.2.1.val)) :
    UnrestrictedBoundedEvent n Δ D t B s ≃
      UnrestrictedBoundedEvent n Δ D t B (boundedGhostMemoryPermute s τ) :=
  Equiv.sigmaCongrRight fun _ => Equiv.sigmaCongrRight fun _ =>
    Equiv.prodCongr (residuePromotionReindex n Δ D s.2.2 τ) (Equiv.refl _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedEdgeMemoryReindex_apply {P : Type*} (n : P → ℕ) (Δ D : ℤ)
    {t B : ℕ} (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (τ : Equiv.Perm (Fin s.2.1.val)) (e : UnrestrictedBoundedEvent n Δ D t B s) :
    boundedEdgeMemoryReindex n Δ D s τ e =
      ⟨e.1, e.2.1, residuePromotionReindex n Δ D s.2.2 τ e.2.2.1, e.2.2.2⟩ := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem residue_promotion_reindex_survivors {P I : Type*} [Fintype I]
    (n : P → ℕ) (Δ D : ℤ) {N : ℕ} (old : Fin N → UnrestrictedResidueParticle n)
    (τ : Equiv.Perm (Fin N)) (e : I ↪ ↥(unrestrictedResidueEligible n Δ D old)) :
    unrestrictedEdgeSurvivors (residuePromotionReindex n Δ D old τ e) =
      (unrestrictedEdgeSurvivors e).map τ.symm.toEmbedding := by
  have hs : promotionSelectedIndices (residuePromotionReindex n Δ D old τ e) =
      (promotionSelectedIndices e).map τ.symm.toEmbedding := by
    simp only [promotionSelectedIndices, map_map]
    rfl
  rw [unrestrictedEdgeSurvivors, hs]
  simp [unrestrictedEdgeSurvivors, Finset.map_sdiff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem residue_promotion_reindex_memory {P I : Type*} [Fintype I]
    (n : P → ℕ) (Δ D : ℤ) {N b : ℕ} (old : Fin N → UnrestrictedResidueParticle n)
    (τ : Equiv.Perm (Fin N)) (e : I ↪ ↥(unrestrictedResidueEligible n Δ D old))
    (stored : Fin b → UnrestrictedResidueParticle n) :
    orderedTupleOccupancy (unrestrictedEdgeMemory (old ∘ τ) (unrestrictedResidueTransport n Δ)
      stored (residuePromotionReindex n Δ D old τ e)) =
    orderedTupleOccupancy (unrestrictedEdgeMemory old (unrestrictedResidueTransport n Δ) stored e) := by
  simp only [unrestrictedEdgeMemory, retained_birth_tuple_occupancy]
  rw [residue_promotion_reindex_survivors]
  congr 1
  simp [retainedTupleOccupancy, sum_map, Function.comp_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem residue_promotion_reindex_target {P : Type*} (n : P → ℕ) (Δ D : ℤ)
    {N t : ℕ} (old : Fin N → UnrestrictedResidueParticle n) (τ : Equiv.Perm (Fin N))
    (promotions : Finset (Fin t)) (e : promotions ↪ ↥(unrestrictedResidueEligible n Δ D old))
    (fresh : UnrestrictedFreshLabels P promotions) :
    unrestrictedEdgeTarget (old ∘ τ) Sigma.fst promotions
        (residuePromotionReindex n Δ D old τ e) fresh =
      unrestrictedEdgeTarget old Sigma.fst promotions e fresh := by
  unfold unrestrictedEdgeTarget
  congr 1
  funext i
  simp [Function.comp_apply, residuePromotionReindex_val]
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_memory_test_congr {G : Type*} [Fintype G] [DecidableEq G]
    {P Z : G → Type*} {t : G → ℕ} {B : ℕ}
    (f : ProductBoundedOrderedState P Z t B → ℂ) (hf : ProductMemorySymmetric f)
    (x y : ProductBoundedOrderedState P Z t B)
    (hxy : ∀ g (h : BoundedOrderedState (P g) (Z g) (t g) B → ℂ),
      BoundedOrderedSymmetric h → h (y g) = h (x g)) : f y = f x := by
  let z (s : Finset G) : ProductBoundedOrderedState P Z t B :=
    fun g => if g ∈ s then y g else x g
  have hc := (product_memory_symmetric_iff_coordinate f).mp hf
  have hs (s : Finset G) : f (z s) = f x := by
    induction s using Finset.induction_on with
    | empty => simp only [z, notMem_empty, if_false]
    | @insert g s hg ih =>
      have hz : z (insert g s) = Function.update (z s) g (y g) := by
        funext j
        by_cases hj : j = g
        · subst j
          simp [z]
        · simp [z, hj]
      rw [hz]
      have hl := hxy g (fun a => f (Function.update (z s) g a))
        ((finite_local_memory_invariant_iff _).mp
          (finite_coordinate_invariant_slice g _ f (hc g) (z s)))
      rw [hl]
      have he : Function.update (z s) g (x g) = z s := by
        have hval : z s g = x g := by simp only [z, hg, if_false]
        rw [← hval, Function.update_eq_self]
      rw [he, ih]
  simpa only [z, mem_univ, if_true] using hs univ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev productMemoryReindex {G : Type*} {P Z : G → Type*} {t : G → ℕ} {B : ℕ}
    (x : ProductBoundedOrderedState P Z t B)
    (τ : ∀ g, Equiv.Perm (Fin (x g).2.1.val)) : ProductBoundedOrderedState P Z t B :=
  fun g => boundedGhostMemoryPermute (x g) (τ g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_memory_reindex_at {G : Type*} [DecidableEq G]
    {P Z : G → Type*} {t : G → ℕ} {B : ℕ}
    (x : ProductBoundedOrderedState P Z t B) (g : G)
    (τ : Equiv.Perm (Fin (x g).2.1.val)) :
    productMemoryReindex x (Function.update (fun h => Equiv.refl (Fin (x h).2.1.val)) g τ) =
      productMemoryPermuteAt x g τ := by
  funext h
  by_cases hh : h = g
  · subst h
    simp only [productMemoryReindex, Function.update_self, productMemoryPermuteAt]
  · simp only [productMemoryReindex, Function.update_of_ne hh, boundedGhostMemoryPermute,
      Equiv.refl_apply, Function.comp_def, productMemoryPermuteAt]
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_aimeBeyond_energy_of_scaled_norm {X R : Type*} [Fintype X] [Fintype R]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (H : ℝ) (hH : 0 ≤ H) (K : ℝ)
    (f output majorant : X → R → ℂ)
    (hdom : ∀ x r, ‖output x r‖ ≤ ‖(H : ℂ) * majorant x r‖)
    (hbase : (∑ r, finiteWeightedEnergy w (fun x => majorant x r)) ≤
      K * ∑ r, finiteWeightedEnergy w (fun x => f x r)) :
    (∑ r, finiteWeightedEnergy w (fun x => output x r)) ≤
      H ^ 2 * K * ∑ r, finiteWeightedEnergy w (fun x => f x r) := by
  calc
    _ ≤ ∑ r, H ^ 2 * finiteWeightedEnergy w (fun x => majorant x r) := by
      apply sum_le_sum
      intro r _
      simpa only [mul_one] using finite_weighted_energy_of_scaled_norm w hw H hH 1
        (fun x => majorant x r) (fun x => output x r) (fun x => majorant x r)
        (fun x => hdom x r) (by simp only [one_mul, le_refl])
    _ = H ^ 2 * ∑ r, finiteWeightedEnergy w (fun x => majorant x r) := (mul_sum ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hbase (sq_nonneg H)).trans_eq (by ring)
section
variable {G : Type*} [Fintype G] [dG : DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : SharedActiveLabels P S → Type*) [∀ c, Fintype (A c)]
  (Δ D : ∀ c, A c → G → ℤ)
  (ω : ∀ c, A c → ℝ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  {R : Type*} (τ : ∀ c, A c → R ≃ R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullActiveExternalCoefficientAction
    (Ψ : ∀ x, R → FullActiveEdgeEvent n S B A Δ D x → ℂ)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → R → ℂ)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) (r : R) : ℂ :=
  ∑ e : FullActiveEdgeEvent n S B A Δ D x,
    (fullActiveEdgeEventWeight n S B A Δ D ω μ ρ V x e : ℂ) * Ψ x r e *
      f (fullActiveEdgeEventTarget n S B A Δ D x e) (τ (productActiveMemorySplit S B x).1 e.1 r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullActiveExternalPositiveAction
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → R → ℂ) :=
  equivExternalFiberAverage (productActiveMemorySplit S B) ω
    (fun c a => unrestrictedCoupledCutoffProductOperator n (Δ c a) (D c a) μ ρ V
      (fun g => (S g)ᶜ.card) B (fun _ _ => 1)) τ f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g p, NeZero (n g p)] in
theorem full_active_aimeBeyond_positive_eq_sum
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → R → ℂ)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) (r : R) :
    fullActiveExternalPositiveAction n S B A Δ D ω μ ρ V τ f x r =
      fullActiveExternalCoefficientAction n S B A Δ D ω μ ρ V τ (fun _ _ _ => 1) f x r := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  unfold fullActiveExternalPositiveAction equivExternalFiberAverage finiteExternalFiberAverage
    fullActiveExternalCoefficientAction
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro a _
  dsimp only
  rw [unrestricted_coupled_cutoff_eq_joint_event_sum]
  simp only [mul_sum, fullActiveEdgeEventWeight, fullActiveEdgeEventTarget,
    Complex.ofReal_mul, mul_one, mul_assoc]
  apply sum_congr
  · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
  · intro e _; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g p, NeZero (n g p)] in
theorem full_active_aimeBeyond_coefficient_norm_le
    (hω : ∀ c a, 0 ≤ ω c a) (hμ : ∀ g p, 0 ≤ μ g p)
    (hρ : 0 ≤ ρ) (hV : ∀ g, 0 ≤ V g)
    (Ψ : ∀ x, R → FullActiveEdgeEvent n S B A Δ D x → ℂ)
    (H : ℝ) (hH : 0 ≤ H) (hΨ : ∀ x r e, ‖Ψ x r e‖ ≤ H)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → R → ℂ)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) (r : R) :
    ‖fullActiveExternalCoefficientAction n S B A Δ D ω μ ρ V τ Ψ f x r‖ ≤
      ‖(H : ℂ) * fullActiveExternalPositiveAction n S B A Δ D ω μ ρ V τ
        (fun y s => (‖f y s‖ : ℂ)) x r‖ := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  have hw (e : FullActiveEdgeEvent n S B A Δ D x) :=
    fullActiveEdgeEventWeight_nonneg n S B A Δ D ω μ ρ V hω hμ hρ hV x e
  have he : fullActiveExternalPositiveAction n S B A Δ D ω μ ρ V τ
      (fun y s => (‖f y s‖ : ℂ)) x r =
      ((∑ e : FullActiveEdgeEvent n S B A Δ D x,
        fullActiveEdgeEventWeight n S B A Δ D ω μ ρ V x e *
          ‖f (fullActiveEdgeEventTarget n S B A Δ D x e)
            (τ (productActiveMemorySplit S B x).1 e.1 r)‖ : ℝ) : ℂ) := by
    rw [full_active_aimeBeyond_positive_eq_sum]
    simp only [fullActiveExternalCoefficientAction, mul_one, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [he, norm_mul]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hH]
  rw [abs_of_nonneg (sum_nonneg fun e _ => mul_nonneg (hw e) (norm_nonneg _))]
  unfold fullActiveExternalCoefficientAction
  calc
    _ ≤ ∑ e : FullActiveEdgeEvent n S B A Δ D x,
        ‖(fullActiveEdgeEventWeight n S B A Δ D ω μ ρ V x e : ℂ) * Ψ x r e *
          f (fullActiveEdgeEventTarget n S B A Δ D x e)
            (τ (productActiveMemorySplit S B x).1 e.1 r)‖ := norm_sum_le _ _
    _ ≤ ∑ e : FullActiveEdgeEvent n S B A Δ D x,
        fullActiveEdgeEventWeight n S B A Δ D ω μ ρ V x e * H *
          ‖f (fullActiveEdgeEventTarget n S B A Δ D x e)
            (τ (productActiveMemorySplit S B x).1 e.1 r)‖ := by
      apply sum_le_sum
      intro e _
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw e)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hΨ x r e) (hw e)) (norm_nonneg _)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      ring
variable [Fintype R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_active_aimeBeyond_positive_energy_le
    (hω : ∀ c a, 0 ≤ ω c a) (hωmass : ∀ c, ∑ a, ω c a ≤ 1)
    {v vmin vmax : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v)
    (hvmin : 0 < vmin) (hVlo : ∀ g, vmin ≤ V g) (hVhi : ∀ g, V g ≤ vmax)
    (hμ : ∀ g p, 0 ≤ μ g p) (hmass : ∀ g, ∑ p, μ g p ≤ 2)
    (T : ℕ) (ht : ∀ g, (S g)ᶜ.card ≤ T)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → R → ℂ)
    (hf : ∀ r, ProductMemorySymmetric (fun x => f x r)) :
    (∑ r, finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
      (fun x => fullActiveExternalPositiveAction n S B A Δ D ω μ ρ V τ f x r)) ≤
      unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G *
        ∑ r, finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
          (fun x => f x r) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  apply equiv_aimeBeyond_fiber_average_energy_le (productActiveMemorySplit S B)
    (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) (sharedActiveWeight S μ)
    (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
    (productActiveMemorySplit_weight_symm S B μ _) (sharedActiveWeight_nonneg S μ hμ)
    (productMemoryWeight_nonneg μ _ hμ (fun g z => hμ g z.1)) ω hω hωmass _ τ f
    (pow_nonneg (unrestrictedEdgeEnergyBound_nonneg ρ v vmin vmax T) _)
  intro c a r
  exact unrestricted_coupled_cutoff_product_energy_le n (Δ c a) (D c a) μ ρ V
    (fun g => (S g)ᶜ.card) B hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht
    (fun _ _ => 1) (by intros; simp only [norm_one, le_refl]) _
    (productActiveMemorySlice_symmetric S B (fun x => f x r) (hf r) c)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_active_aimeBeyond_coefficient_energy_le
    (hω : ∀ c a, 0 ≤ ω c a) (hωmass : ∀ c, ∑ a, ω c a ≤ 1)
    {v vmin vmax : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v)
    (hvmin : 0 < vmin) (hVlo : ∀ g, vmin ≤ V g) (hVhi : ∀ g, V g ≤ vmax)
    (hμ : ∀ g p, 0 ≤ μ g p) (hmass : ∀ g, ∑ p, μ g p ≤ 2)
    (T : ℕ) (ht : ∀ g, (S g)ᶜ.card ≤ T)
    (Ψ : ∀ x, R → FullActiveEdgeEvent n S B A Δ D x → ℂ)
    (H : ℝ) (hH : 0 ≤ H) (hΨ : ∀ x r e, ‖Ψ x r e‖ ≤ H)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → R → ℂ)
    (hf : ∀ r, ProductMemorySymmetric (fun x => f x r)) :
    (∑ r, finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
      (fun x => fullActiveExternalCoefficientAction n S B A Δ D ω μ ρ V τ Ψ f x r)) ≤
      H ^ 2 * unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G *
        ∑ r, finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
          (fun x => f x r) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  have hp := full_active_aimeBeyond_positive_energy_le n S B A Δ D ω μ ρ V τ
    hω hωmass hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht (fun x r => (‖f x r‖ : ℂ))
    (fun r => complexNormEnvelope_memory_symmetric (fun x => f x r) (hf r))
  have he : (∑ r, finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
      (fun x => (‖f x r‖ : ℂ))) =
      ∑ r, finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
        (fun x => f x r) := by
    apply sum_congr rfl
    intro r _
    exact complexNormEnvelope_energy _ (fun x => f x r)
  rw [he] at hp
  exact finite_aimeBeyond_energy_of_scaled_norm
    (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
    (productMemoryWeight_nonneg μ _ hμ (fun g z => hμ g z.1)) H hH
    (unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G) f
    (fullActiveExternalCoefficientAction n S B A Δ D ω μ ρ V τ Ψ f)
    (fullActiveExternalPositiveAction n S B A Δ D ω μ ρ V τ (fun x r => (‖f x r‖ : ℂ)))
    (full_active_aimeBeyond_coefficient_norm_le n S B A Δ D ω μ ρ V τ hω hμ hρ0.le
      (fun g => (hvmin.trans_le (hVlo g)).le) Ψ H hH hΨ f) hp
end
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigFamilyEnvelope (s m Q : ℕ) (xi : ℝ) : ℝ :=
  1 + (2 : ℝ) ^ (m * s) * (((Q * Q : ℕ) : ℝ) / xi) ^ 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_family_envelope_nonneg (s m Q : ℕ) (xi : ℝ) :
    0 ≤ repeatedBigFamilyEnvelope s m Q xi := by
  unfold repeatedBigFamilyEnvelope
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_family_envelope_le {L a q x xi : ℝ} (s m Q : ℕ)
    (hL : 1 ≤ L) (ha : 0 ≤ a) (hq : 0 ≤ q) (hx : 0 ≤ x)
    (hs : (s : ℝ) ≤ a * Real.log L) (hQ : (Q : ℝ) ≤ L ^ q)
    (hxi : L ^ (-x) ≤ xi) :
    repeatedBigFamilyEnvelope s m Q xi ≤
      2 * L ^ ((m : ℝ) * a * Real.log 2 + 4 * q + 2 * x) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hxi0 : 0 < xi := (Real.rpow_pos_of_pos hL0 _).trans_le hxi
  have htwo := repeated_big_log_count_pow_le (L := L) (a := a) (b := 2) m s hL0
    (by norm_num) hs
  have hQ2 : ((Q * Q : ℕ) : ℝ) ≤ L ^ (2 * q) := by
    push_cast
    calc
      (Q : ℝ) * Q ≤ L ^ q * L ^ q :=
        mul_le_mul hQ hQ (Nat.cast_nonneg _) (Real.rpow_nonneg hL0.le _)
      _ = L ^ (2 * q) := by rw [← Real.rpow_add hL0]; congr 1; ring
  have hratio : ((Q * Q : ℕ) : ℝ) / xi ≤ L ^ (2 * q + x) := by
    calc
      _ ≤ L ^ (2 * q) / L ^ (-x) := div_le_div₀ (by positivity) hQ2
        (Real.rpow_pos_of_pos hL0 _) hxi
      _ = _ := by rw [← Real.rpow_sub hL0]; congr 1; ring
  have hB : (((Q * Q : ℕ) : ℝ) / xi) ^ 2 ≤ L ^ (4 * q + 2 * x) := by
    calc
      _ ≤ (L ^ (2 * q + x)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hratio 2
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; ring
  have hgamma : 0 ≤ (m : ℝ) * a * Real.log 2 + 4 * q + 2 * x := by
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hp := mul_le_mul htwo hB (sq_nonneg _) (Real.rpow_nonneg hL0.le _)
  rw [← Real.rpow_add hL0, ← add_assoc] at hp
  have hone := Real.one_le_rpow hL hgamma
  unfold repeatedBigFamilyEnvelope
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_group_energy_cost_le {L a K : ℝ} (s : ℕ)
    (hL : 0 < L) (hK : 0 ≤ K) (hs : (s : ℝ) ≤ a * Real.log L) :
    K ^ s ≤ L ^ (a * Real.log (max 1 K)) := by
  calc
    K ^ s ≤ (max 1 K) ^ s := pow_le_pow_left₀ hK (le_max_right 1 K) s
    _ ≤ _ := by
      simpa only [one_mul, Nat.cast_one] using
        repeated_big_log_count_pow_le (L := L) (a := a) (b := max 1 K)
          1 s hL (le_max_left 1 K) hs
end Bounty
end
section
open Finset
namespace Bounty
section ResiduePath
variable {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell n : ℕ}
  (C : Fin n → G → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations G J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (hcompat : ∀ j : Fin n, ∀ g s t,
    ((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val =
      ((physicalPermuteLabels (τ j) (L j.succ)) g t).val →
    (((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val : ℤ) ∣
      k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
variable
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h))) (g : G)
  (hk : ∀ j : Fin n, ∀ s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : ↥(P g) → ℝ) (η : Fin (n + 1) → ℝ) (V ρ : ℝ) (hV : V ≠ 0) (cap : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalAdjacentFiniteEdge (j : Fin n) :
    GlobalBirthRawStep (R := fun p : ↥(P g) => ZMod p.val)
      (physicalGroupBareFiniteActivity L g j.castSucc) (physicalGroupBareFiniteActivity L g j.succ) :=
  physicalGroupBareFiniteEdge C aux k L a σ τ hlist hP hdis
    hcompat
    g hk β V ρ cap j
variable [∀ p : ↥(P g), NeZero p.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hstep in
theorem physical_adjacent_edge_kernel_to_real (j : Fin n)
    (z w : (p : ↥(P g)) → GhostPhaseState (ZMod p.val)) :
    globalBirthRawStepKernel
      (physicalAdjacentFiniteEdge C aux k L a σ τ hcompat hlist hP hdis g hk β V ρ cap j) z w =
      (physicalResidueCappedMovingEdgeKernel L a g β V ρ cap j.val z w : ℂ) := by
  unfold physicalResidueCappedMovingEdgeKernel
  rw [show globalBirthFiniteActivity (physicalGroupBareFiniteActivity L g) (j.val + 1) =
      physicalGroupBareFiniteActivity L g j.succ from
    global_birth_finite_activity_at _ j.succ]
  rw [show globalBirthFiniteActivity (physicalGroupBareFiniteActivity L g) j.val =
      physicalGroupBareFiniteActivity L g j.castSucc from
    global_birth_finite_activity_at _ j.castSucc]
  simp_rw [physical_residue_absolute_hit_step a g j]
  refine (physical_group_permuted_bare_raw_edge_kernel (C j) (aux j) (k j)
    (L j.castSucc) (L j.succ) (a j.castSucc) (σ j) (τ j) (hlist j) hP hdis
    (hcompat j)
    g (hk j) β ρ V cap z w).trans ?_
  simp only [physicalGroupBareRawEdge, global_birth_raw_step_kernel_edge,
    ← hstep j, physical_group_phase_activity_permute]
  unfold ghostPhaseCappedDampedMovingEdge
  split_ifs <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hstep in
theorem physical_adjacent_atomic_kernel_to_real (i : ℕ) (hi : i < 2 * n + 1)
    (z w : (p : ↥(P g)) → GhostPhaseState (ZMod p.val)) :
    globalBirthRawStepKernel
      (physicalGroupAdjacentFiniteStep C aux k L a σ τ hcompat hlist hP hdis g hk β η V ρ hV cap i) z w =
      ((finiteAlternatingKernel (physicalResidueCappedVisitKernel L g β η ρ cap)
        (physicalResidueCappedMovingEdgeKernel L a g β V ρ cap) i z w : ℝ) : ℂ) := by
  by_cases hp : i % 2 = 0
  · let j : Fin (n + 1) := ⟨i / 2, by omega⟩
    have hi' : i = 2 * j.val := by dsimp [j]; omega
    rw [hi', finite_alternating_kernel_even]
    exact (global_birth_finite_alternating_kernel_even (physicalGroupBareFiniteActivity L g)
      (physicalGroupBareFiniteVisit L g β η V ρ hV cap)
      (physicalAdjacentFiniteEdge C aux k L a σ τ hcompat hlist hP hdis g hk β V ρ cap) j z w).trans
      (physical_residue_visit_kernel_to_real L g β η V ρ hV cap j z w)
  · let j : Fin n := ⟨i / 2, by omega⟩
    have hi' : i = 2 * j.val + 1 := by dsimp [j]; omega
    rw [hi', finite_alternating_kernel_odd]
    exact (global_birth_finite_alternating_kernel_odd (physicalGroupBareFiniteActivity L g)
      (physicalGroupBareFiniteVisit L g β η V ρ hV cap)
      (physicalAdjacentFiniteEdge C aux k L a σ τ hcompat hlist hP hdis g hk β V ρ cap) j z w).trans
      (physical_adjacent_edge_kernel_to_real C aux k L a σ τ hstep hcompat hlist hP hdis g hk β V ρ cap j z w)
end ResiduePath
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
variable
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V ρ : Fin N → ℝ) (hV : ∀ g, V g ≠ 0) (cap : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalJointAdjacentStep (i : ℕ) (g : Fin N) :
    GlobalBirthRawStep (R := fun p : ↥(P g) => ZMod p.val)
      (physicalGroupBareAtomicActivity L g i) (physicalGroupBareAtomicActivity L g (i + 1)) :=
  physicalGroupAdjacentFiniteStep C aux k L a σ τ hcompat hlist hP hdis
    g (fun j => hk j g) (β g) (η g) (V g) (ρ g) (hV g) cap i
variable [∀ g, ∀ p : ↥(P g), NeZero p.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalJointAdjacentRawHistory : ℂ :=
  globalBirthJointRawHistory (fun i g => physicalGroupBareAtomicActivity L g i)
    (physicalJointAdjacentStep C aux k L a σ τ hcompat hlist hP hdis hk β η V ρ hV cap)
    (fun _ => cap) (2 * n + 1)
    (fun s => if ∀ g, (s g).2.1 = 0 then 1 else 0)
    (globalBirthJointInitial (fun g => physicalGroupBareAtomicActivity L g 0))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_joint_adjacent_normalized_history_trace :
    ((∏ g, ∏ s : PhysicalSlots J ell, β g (L 0 g s) / V g : ℝ) : ℂ) *
      physicalJointAdjacentRawHistory C aux k L a σ τ hcompat hlist hP hdis hk β η V ρ hV cap =
    ∑ z : Fin (2 * n + 2) → (g : Fin N) → (p : ↥(P g)) → GhostPhaseState (ZMod p.val),
      ((∏ g, ∏ p, ghostPhaseTerminal (physicalGroupPhaseActivity (L (Fin.last n)) g p)
        (z (Fin.last (2 * n + 1)) g p) : ℝ) : ℂ) *
      (((∏ g, ∏ p, ghostPhaseRunInitial (physicalGroupPhaseActivity (L 0) g p)
        (β g p) (V g) (z 0 g p) : ℝ) : ℂ) *
        ∏ j : Fin (2 * n + 1), globalBirthJointHistoryKernel
          (fun i g => physicalGroupBareAtomicActivity L g i)
          (physicalJointAdjacentStep C aux k L a σ τ hcompat hlist hP hdis hk β η V ρ hV cap)
          (fun _ => cap) j.val (z j.succ) (z j.castSucc)) := by
  have h := global_birth_joint_weighted_empty_history_product
    (fun i g => physicalGroupBareAtomicActivity L g i)
    (physicalJointAdjacentStep C aux k L a σ τ hcompat hlist hP hdis hk β η V ρ hV cap)
    (fun _ => cap) (fun g p => β g p / V g) (2 * n + 1)
  simpa only [physicalJointAdjacentRawHistory, physical_group_bare_atomic_activity_initial,
    physical_group_bare_atomic_activity_terminal, physical_group_initial_tilt_eq_active,
    ghost_phase_run_initial_eq_tilted] using h
end ResiduePath
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_mellin_weight_mul (v : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    harmonicMellinWeight v (s*t) = harmonicMellinWeight v s*harmonicMellinWeight v t := by
  have he : Complex.I*((v*Real.log (s*t) : ℝ) : ℂ) =
      Complex.I*((v*Real.log s : ℝ) : ℂ)+Complex.I*((v*Real.log t : ℝ) : ℂ) := by
    rw [Real.log_mul hs.ne' ht.ne']
    push_cast
    ring
  unfold harmonicMellinWeight
  rw [he, Complex.exp_add]
  simp only [Complex.ofReal_mul]
  ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (C : G → Finset (Fin J))
  (aux : PhysicalAuxLabels P C)
  (k : ℤ)
  (L R : PhysicalMarkLists P J ell)
  (hlist : physicalListAdmissible C aux L R)
  (g : G)
  (s t : PhysicalSlots J ell)
  (he : (L g s).val = (R g t).val)
  (hbad : ¬ ((L g s).val : ℤ) ∣ k * (physicalD C L aux : ℤ))
include G sharedInstance1 P J ell C aux k L R hlist g s t he hbad
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bad_common_mark_unshared  :
    t ∈ physicalUnsharedSlots (ell := ell) (C g) := by
  rw [physicalUnsharedSlots, mem_compl]
  intro ht
  obtain ⟨j, hj, rfl⟩ := (physical_mem_shared_slots_iff (C g) t).mp ht
  have hs : L g s = L g (Sum.inl j) :=
    (Subtype.ext he).trans (hlist.1 g j hj).symm
  have hd : ((L g (Sum.inl j)).val : ℤ) ∣ (physicalD C L aux : ℤ) := by
    exact_mod_cast physical_shared_label_dvd_D C L aux g j hj
  apply hbad
  rw [hs]
  exact dvd_mul_of_dvd_right hd k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bad_common_mark_target_active  :
    ∃ i, physicalGroupUnsharedEmbedding C R g i ∈
      ghostPhaseActivitySupport (physicalGroupPhaseActivity L g) := by
  let t' : physicalUnsharedSlots (ell := ell) (C g) :=
    ⟨t, physical_bad_common_mark_unshared C aux k L R hlist g s t he hbad⟩
  refine ⟨(physicalGroupUnsharedIndex (ell := ell) (C g)).symm t', ?_⟩
  change R g ((physicalGroupUnsharedIndex (ell := ell) (C g))
    ((physicalGroupUnsharedIndex (ell := ell) (C g)).symm t')).val ∈ _
  rw [Equiv.apply_symm_apply, physical_group_phase_activity_support_mem]
  exact (mem_physical_group_marks L g _).mpr ⟨s, he⟩
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_edge_raw_zero_of_bad_common_mark
    {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (C : Fin N → Finset (Fin J)) (aux : PhysicalAuxLabels P C)
    (k : ℤ) (L R : PhysicalMarkLists P J ell)
    (hlist : physicalListAdmissible C aux L R)
    (β : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
    (g : Fin N) (s t : PhysicalSlots J ell)
    (he : (L g s).val = (R g t).val)
    (hbad : ¬ ((L g s).val : ℤ) ∣ k * (physicalD C L aux : ℤ))
    (u : GlobalBirthHistoryState (fun p : ↥(P g) => ZMod p.val))
    (hu : GlobalBirthMemoryCoherent
      (ghostPhaseActivitySupport (physicalGroupPhaseActivity L g)) u.1 u.2)
    (F : GlobalBirthHistoryState (fun p : ↥(P g) => ZMod p.val) → ℂ) :
    physicalFullEdgeRawRow (B := B) C k L R β ρ V aux g F u = 0 := by
  apply global_birth_edge_raw_zero_of_active_target
    (active := ghostPhaseActivitySupport (physicalGroupPhaseActivity L g))
  · exact hu.active_born
  · intro j hj
    exact disjoint_left.mp hu.labels_inactive (mem_image.mpr ⟨j, mem_univ j, rfl⟩) hj
  · exact physical_bad_common_mark_target_active C aux k L R hlist g s t he hbad
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_capped_history_zero_of_bad
    {N J ell n : ℕ} {P : Fin N → Finset ℕ}
    [∀ g, ∀ p : ↥(P g), NeZero p.val]
    (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
    (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
    (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
    (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
      k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
    (hbad : ¬ ∀ j g s t,
      ((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val =
        ((physicalPermuteLabels (τ j) (L j.succ)) g t).val →
      (((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val : ℤ) ∣
        k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
    (η : PhysicalPrime P → ℕ → ℝ) (β : PhysicalPrime P → ℝ)
    (V : PhysicalPrime P → ℝ) (visitCap edgeCap : ℕ → ℕ) :
    ghostPhaseCappedHistory
      (fun p : PhysicalPrime P => fun j =>
        globalBirthFiniteActivity (physicalGroupBareFiniteActivity L p.1) j p.2)
      (fun p => physicalResidueAbsoluteHit a p.1 p.2)
      η β V visitCap edgeCap n = 0 := by
  push Not at hbad
  obtain ⟨j, g, s, t, he, hn⟩ := hbad
  let p : ↥(P g) := (physicalPermuteLabels (σ j) (L j.castSucc)) g s
  have ha : physicalGroupPhaseActivity (L j.castSucc) g p = true := by
    rw [← physical_group_phase_activity_permute (σ j) (L j.castSucc) g]
    exact (physical_group_phase_activity_iff _ _ _).mpr
      ((mem_physical_group_marks _ _ _).mpr ⟨s, rfl⟩)
  have hb : physicalGroupPhaseActivity (L j.succ) g p = true := by
    rw [← physical_group_phase_activity_permute (τ j) (L j.succ) g]
    exact (physical_group_phase_activity_iff _ _ _).mpr
      ((mem_physical_group_marks _ _ _).mpr ⟨t, he.symm⟩)
  have hh : physicalResidueAbsoluteHit a g p j.val ≠
      physicalResidueAbsoluteHit a g p (j.val + 1) := by
    intro hh
    unfold physicalResidueAbsoluteHit at hh
    rw [show globalBirthFiniteIndex n j.val = j.castSucc from
      global_birth_finite_index_at j.castSucc,
      show globalBirthFiniteIndex n (j.val + 1) = j.succ from
        global_birth_finite_index_at j.succ] at hh
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (a j.castSucc) (a j.succ) p.val).mp
      (neg_injective hh)
    apply hn
    simpa only [hstep j, add_sub_cancel_left] using hd
  apply ghost_phase_capped_history_zero_of_adjacent_hits _ _ _ _ _ _ _ n j.val j.isLt ⟨g, p⟩
  · change globalBirthFiniteActivity (physicalGroupBareFiniteActivity L g) j.castSucc.val p = true
    rw [global_birth_finite_activity_at]
    exact ha
  · change globalBirthFiniteActivity (physicalGroupBareFiniteActivity L g) j.succ.val p = true
    rw [global_birth_finite_activity_at]
    exact hb
  · exact hh
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def oddPrimeCorrectionProduct (z : ℝ) : ℝ :=
  ∏ p ∈ (primeBand 0 z).erase 2, (1 - 1 / ((p : ℝ) - 1)^2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem odd_prime_correction_product_bounds (z : ℝ) :
    1/2 ≤ oddPrimeCorrectionProduct z ∧ oddPrimeCorrectionProduct z ≤ 1 := by
  have hp : ∀ p ∈ (primeBand 0 z).erase 2, p.Prime :=
    fun _ hp => small_prime_pool_prime (mem_of_mem_erase hp)
  have ho : ∀ p ∈ (primeBand 0 z).erase 2, p ≠ 2 := fun _ hp => (mem_erase.mp hp).1
  refine ⟨finite_odd_prime_correction_product_lower _ hp ho, ?_⟩
  apply prod_le_one₀
  · intro p hmem
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := (hp p hmem).two_le; have := ho p hmem; omega)
    have hden : (1 : ℝ) ≤ ((p : ℝ)-1)^2 := by nlinarith
    exact sub_nonneg.mpr ((div_le_one (by positivity : (0 : ℝ) < ((p : ℝ)-1)^2)).mpr hden)
  · intro p _
    exact sub_le_self _ (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem odd_prime_correction_product_antitone : Antitone oddPrimeCorrectionProduct := by
  intro x y hxy
  have hsub : (primeBand 0 x).erase 2 ⊆ (primeBand 0 y).erase 2 := by
    intro p hp
    obtain ⟨hp2, hp⟩ := mem_erase.mp hp
    obtain ⟨hpI, hprime⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨hp2, mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(mem_Ioc.mp hpI).1, (mem_Ioc.mp hpI).2.trans (Nat.floor_mono hxy)⟩, hprime⟩⟩
  apply prod_le_prod_of_subset_of_le_one₀ hsub
  · intro p hp
    have hp3 : (3 : ℝ) ≤ p := by
      have hprime := small_prime_pool_prime (mem_of_mem_erase hp)
      have hp2 := (mem_erase.mp hp).1
      exact_mod_cast (show 3 ≤ p by have := hprime.two_le; omega)
    apply sub_nonneg.mpr
    apply (div_le_one (by nlinarith : (0 : ℝ) < ((p : ℝ)-1)^2)).mpr
    nlinarith
  · intro p _ _
    exact sub_le_self _ (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def shiftedSieveRatioConstant : ℝ :=
  2 * ⨅ z : ℝ, oddPrimeCorrectionProduct z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_sieve_ratio_constant_bounds :
    1 ≤ shiftedSieveRatioConstant ∧ shiftedSieveRatioConstant ≤ 2 := by
  have hlo : (1/2 : ℝ) ≤ ⨅ z : ℝ, oddPrimeCorrectionProduct z :=
    le_ciInf (fun z => (odd_prime_correction_product_bounds z).1)
  have hbdd : BddBelow (Set.range oddPrimeCorrectionProduct) :=
    ⟨1/2, by rintro _ ⟨z, rfl⟩; exact (odd_prime_correction_product_bounds z).1⟩
  have hhi : (⨅ z : ℝ, oddPrimeCorrectionProduct z) ≤ 1 :=
    (ciInf_le hbdd 0).trans (odd_prime_correction_product_bounds 0).2
  unfold shiftedSieveRatioConstant
  constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem odd_prime_correction_product_tendsto :
    Tendsto (fun z : ℝ => 2 * oddPrimeCorrectionProduct z) atTop (𝓝 shiftedSieveRatioConstant) := by
  have hbdd : BddBelow (Set.range oddPrimeCorrectionProduct) :=
    ⟨1/2, by rintro _ ⟨z, rfl⟩; exact (odd_prime_correction_product_bounds z).1⟩
  exact (tendsto_atTop_ciInf odd_prime_correction_product_antitone hbdd).const_mul 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_prime_avoidance_product_factorization {z : ℝ} (hz : 2 ≤ z) :
    shiftedPrimeAvoidanceProduct z =
      2 * (∏ p ∈ primeBand 0 z, (1-1/(p : ℝ))) * oddPrimeCorrectionProduct z := by
  have htwo : 2 ∈ primeBand 0 z :=
    (mem_primeBand_iff (by norm_num) (by linarith) 2).mpr ⟨Nat.prime_two, by norm_num, hz⟩
  have hprod : (∏ p ∈ primeBand 0 z, (1-1/(p : ℝ))) =
      (1/2 : ℝ) * ∏ p ∈ (primeBand 0 z).erase 2, (1-1/(p : ℝ)) := by
    rw [← mul_prod_erase (primeBand 0 z) (fun p : ℕ => (1-1/(p : ℝ))) htwo]
    norm_num
  calc
    shiftedPrimeAvoidanceProduct z =
        (∏ p ∈ (primeBand 0 z).erase 2, (1-1/(p : ℝ))) * oddPrimeCorrectionProduct z := by
      unfold shiftedPrimeAvoidanceProduct oddPrimeCorrectionProduct
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro p hp
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (small_prime_pool_prime (mem_of_mem_erase hp)).one_lt
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hpred : (p : ℝ)-1 ≠ 0 := by linarith
      field_simp
      ring
    _ = _ := by rw [hprod]; ring
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
section Full
variable {J : Type uJ} {K : Type uK} {N : ℕ} {P : Fin N → Type uP}
  [∀ g, Fintype (P g)]
  (n : (g : Fin N) → P g → ℕ) [∀ g p, NeZero (n g p)] {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type uA) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (phase : ∀ tag (x : ProductBoundedOrderedState P
    (fun g => UnrestrictedResidueParticle (n g)) M B),
    FullPermutationMixedEvent n S B A Δ D tag x → ℂ)
  (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
end Full
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_weighted_bilinear_cauchy {X : Type*} [Fintype X]
    (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (f g : X → ℂ) :
    ‖∑ x, (μ x : ℂ) * f x * g x‖ ≤
      Real.sqrt (finiteWeightedEnergy μ f) * Real.sqrt (finiteWeightedEnergy μ g) := by
  have h := clean_raw_pairing_norm_le μ hμ (fun _ => 1) (by intro x; simp)
    (fun x => (starRingEnd ℂ) (f x)) g
  simpa only [cleanRawPairing, map_star, star_star, Complex.conj_conj, mul_one,
    finiteWeightedEnergy, Complex.norm_conj] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_symmetric_transpose_energy_le {X : Type*} [Fintype X]
    (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (S : (X → ℂ) → Prop)
    (A R : (X → ℂ) → X → ℂ)
    (hconj : ∀ f, S f → S (fun x => (starRingEnd ℂ) (f x)))
    (hA : ∀ f, S f → S (A f))
    (hpair : ∀ f g, S f → S g →
      (∑ x, (μ x : ℂ) * f x * A g x) =
        ∑ x, (μ x : ℂ) * R f x * g x)
    {K : ℝ} (hK : 0 ≤ K)
    (hR : ∀ f, S f → finiteWeightedEnergy μ (R f) ≤ K * finiteWeightedEnergy μ f)
    (f : X → ℂ) (hf : S f) :
    finiteWeightedEnergy μ (A f) ≤ K * finiteWeightedEnergy μ f := by
  let g : X → ℂ := fun x => (starRingEnd ℂ) (A f x)
  have hg : S g := hconj (A f) (hA f hf)
  have hgn : finiteWeightedEnergy μ g = finiteWeightedEnergy μ (A f) := by
    simp only [g, finiteWeightedEnergy, Complex.norm_conj]
  have hn : cleanActiveNorm μ (A f) ≤ Real.sqrt K * cleanActiveNorm μ f := by
    apply clean_active_norm_le_of_self_pairing μ hμ (A f)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    change ‖∑ x, (μ x : ℂ) * g x * A f x‖ ≤ _
    rw [hpair g f hg hf]
    have hc := finite_weighted_bilinear_cauchy μ hμ (R g) f
    have hb := Real.sqrt_le_sqrt (hR g hg)
    rw [hgn, Real.sqrt_mul hK] at hb
    calc
      _ ≤ Real.sqrt (finiteWeightedEnergy μ (R g)) * Real.sqrt (finiteWeightedEnergy μ f) := hc
      _ ≤ (Real.sqrt K * Real.sqrt (finiteWeightedEnergy μ (A f))) *
          Real.sqrt (finiteWeightedEnergy μ f) :=
        mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)
      _ = _ := by change _ = Real.sqrt K * Real.sqrt (finiteWeightedEnergy μ f) * Real.sqrt (finiteWeightedEnergy μ (A f)); ring
  have hnonneg : 0 ≤ finiteWeightedEnergy μ f := sum_nonneg fun x _ =>
    mul_nonneg (hμ x) (sq_nonneg _)
  have hs := (sq_le_sq₀ (Real.sqrt_nonneg (finiteWeightedEnergy μ (A f)))
    (mul_nonneg (Real.sqrt_nonneg K) (Real.sqrt_nonneg (finiteWeightedEnergy μ f)))).mpr hn
  have hAnonneg : 0 ≤ finiteWeightedEnergy μ (A f) := sum_nonneg fun x _ =>
    mul_nonneg (hμ x) (sq_nonneg _)
  rw [mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hnonneg, Real.sq_sqrt hAnonneg] at hs
  exact hs
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PromotionOldIndex {G : Type*} {P Z : G → Type*} {t : G → ℕ} {B : ℕ}
    (state : ProductBoundedOrderedState P Z t B) :=
  Σ g, Fin (state g).2.1.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem promotion_old_index_card {G : Type*} [Fintype G]
    {P Z : G → Type*} {t : G → ℕ} {B : ℕ}
    (state : ProductBoundedOrderedState P Z t B) :
    Fintype.card (PromotionOldIndex state) = productTotalMemory state := by
  simp only [PromotionOldIndex, Fintype.card_sigma, Fintype.card_fin, productTotalMemory]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_source_pending_eligible_fraction_le {S G : Type*}
    [Fintype S] [Fintype G]
    {Ps : S → Finset ℕ} {P : G → Type*} {J ell B : ℕ} {t : G → ℕ}
    (labels : PhysicalMarkLists Ps J ell)
    (hP : ∀ g p, p ∈ Ps g → p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (Ps g) (Ps h)))
    (n : ∀ g, P g → ℕ) (state : ProductBoundedOrderedState P
      (fun g => UnrestrictedResidueParticle (n g)) t B)
    (D_B : ℕ) (k : ℤ)
    (hp : ∀ g j, (n g ((state g).2.2 j).1).Prime)
    (hk : ∀ g j, ¬ (n g ((state g).2.2 j).1 : ℤ) ∣ k)
    (hlt : ∀ g j, ∀ A : PrimeOmissionChoices (physicalGroupMarks labels) ell,
      primeOmissionProduct (physicalGroupMarks labels) ell A < n g ((state g).2.2 j).1) :
    letI : DecidableEq S := Classical.decEq _
    letI : DecidableEq (PhysicalSlots J ell) := Classical.decEq _
    ((univ.filter (fun σ : S → Equiv.Perm (PhysicalSlots J ell) =>
        ∃ g, (unrestrictedResidueEligible (n g)
          (-(k * (smallSourcePermutationDilation labels D_B σ : ℤ)))
          (smallSourcePermutationDilation labels D_B σ) (state g).2.2).Nonempty)).card : ℝ) /
        (Fintype.card (S → Equiv.Perm (PhysicalSlots J ell)) : ℝ) ≤
      (productTotalMemory state : ℝ) / (((J + ell).choose ell) ^ Fintype.card S : ℕ) := by
  let _ : DecidableEq S := Classical.decEq _
  let _ : DecidableEq (PhysicalSlots J ell) := Classical.decEq _
  let p : PromotionOldIndex state → ℕ := fun z => n z.1 ((state z.1).2.2 z.2).1
  let r : ∀ z : PromotionOldIndex state, ZMod (p z) := fun z => ((state z.1).2.2 z.2).2
  have h := small_source_permutation_eligible_fraction_le labels hP hdis D_B
    (univ : Finset (PromotionOldIndex state)) p (fun z => hp z.1 z.2) r k
    (fun z _ => hk z.1 z.2) (fun z _ A => hlt z.1 z.2 A)
  have he (σ : S → Equiv.Perm (PhysicalSlots J ell)) :
      (∃ z ∈ (univ : Finset (PromotionOldIndex state)),
        ¬ p z ∣ smallSourcePermutationDilation labels D_B σ ∧
          r z + (k : ZMod (p z)) *
            (smallSourcePermutationDilation labels D_B σ : ZMod (p z)) = 0) ↔
      ∃ g, (unrestrictedResidueEligible (n g)
        (-(k * (smallSourcePermutationDilation labels D_B σ : ℤ)))
        (smallSourcePermutationDilation labels D_B σ) (state g).2.2).Nonempty := by
    simp only [mem_univ, true_and, PromotionOldIndex, Sigma.exists,
      unrestricted_eligible_physical_congruence, p, r]
  simp only [he, card_univ, promotion_old_index_card] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_indicator_probability_eq {A : Type*} [Fintype A] (R : A → Prop) :
    (∑ a, if R a then 1 / (Fintype.card A : ℝ) else 0) =
      ((univ.filter R).card : ℝ) / (Fintype.card A : ℝ) := by
  calc
    _ = (∑ a, if R a then (1 : ℝ) else 0) / (Fintype.card A : ℝ) := by
      rw [sum_div]
      apply sum_congr rfl
      intro a _
      split_ifs <;> simp
    _ = _ := by rw [sum_boole]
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
noncomputable def unrestrictedRealSlotLocals
    (w : ∀ g, Finset (Fin (t g)) → Finset (Fin (t g)) → ℝ) :=
  fun g => unrestrictedSlotOperator (n g) (Δ g) (D g) (μ g) ρ (V g) (t g) B
    (fun S T => (w g S T : ℂ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedRealSlotProduct
    (w : ∀ g, Finset (Fin (t g)) → Finset (Fin (t g)) → ℝ) :=
  finiteCoordinateFinsetAction (unrestrictedRealSlotLocals n Δ D μ ρ V t B w) univ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [Fintype G] [DecidableEq G] [∀ g p, NeZero (n g p)] in
theorem unrestricted_real_slot_locals_event
    (w : ∀ g, Finset (Fin (t g)) → Finset (Fin (t g)) → ℝ) :
    unrestrictedRealSlotLocals n Δ D μ ρ V t B w =
      finiteLocalEventAction
        (fun g => UnrestrictedBoundedEvent (n g) (Δ g) (D g) (t g) B)
        (fun g s e => unrestrictedBoundedEventWeight (n g) (Δ g) (D g) (μ g) ρ
          (V g) (t g) B s e * w g e.1 e.2.1)
        (fun g => unrestrictedBoundedEventTarget (n g) (Δ g) (D g) (t g) B) := by
  funext g f s
  unfold unrestrictedRealSlotLocals unrestrictedSlotOperator
  rw [unrestricted_bounded_operator_eq_event_sum]
  simp only [finiteLocalEventAction, Complex.ofReal_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_real_slot_product_eq_coupled
    (w : ∀ g, Finset (Fin (t g)) → Finset (Fin (t g)) → ℝ)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ) :
    unrestrictedRealSlotProduct n Δ D μ ρ V t B w f =
      unrestrictedCoupledProductOperator n Δ D μ ρ V t B
        (fun _ e => ((∏ g, w g (e g).1 (e g).2.1 : ℝ) : ℂ)) f := by
  unfold unrestrictedRealSlotProduct
  rw [unrestricted_real_slot_locals_event]
  rw [← finite_product_event_eq_coordinate_action]
  funext s
  simp only [finiteProductEventAction, unrestrictedCoupledProductOperator,
    prod_mul_distrib, Complex.ofReal_mul, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_real_slot_product_symmetric
    (w : ∀ g, Finset (Fin (t g)) → Finset (Fin (t g)) → ℝ)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ)
    (hf : ProductMemorySymmetric f) :
    ProductMemorySymmetric (unrestrictedRealSlotProduct n Δ D μ ρ V t B w f) := by
  exact product_memory_finset_symmetric _
    (fun i q hq => unrestricted_slot_operator_symmetric (n i) (Δ i) (D i) (μ i)
      ρ (V i) (t i) B (fun S T => (w i S T : ℂ)) q hq) univ f hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_real_slot_product_pairing
    (hV : ∀ g, V g ≠ 0)
    (w : ∀ g, Finset (Fin (t g)) → Finset (Fin (t g)) → ℝ)
    (f g : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ)
    (hf : ProductMemorySymmetric f) (hg : ProductMemorySymmetric g) :
    (∑ s, (productMemoryWeight μ (fun j => unrestrictedResidueWeight (μ j)) s : ℂ) *
      f s * unrestrictedRealSlotProduct n Δ D μ ρ V t B w g s) =
    ∑ s, (productMemoryWeight μ (fun j => unrestrictedResidueWeight (μ j)) s : ℂ) *
      unrestrictedRealSlotProduct n (fun j => -Δ j) D μ ρ V t B
        (fun j S T => V j ^ T.card / V j ^ S.card * w j T S) f s * g s := by
  let A := unrestrictedRealSlotLocals n Δ D μ ρ V t B w
  let R := unrestrictedRealSlotLocals n (fun j => -Δ j) D μ ρ V t B
    (fun j S T => V j ^ T.card / V j ^ S.card * w j T S)
  have hA : ∀ i q, BoundedOrderedSymmetric q → BoundedOrderedSymmetric (A i q) := by
    intro i q hq
    exact unrestricted_slot_operator_symmetric (n i) (Δ i) (D i) (μ i) ρ (V i) (t i) B _ q hq
  have hR : ∀ i q, BoundedOrderedSymmetric q → BoundedOrderedSymmetric (R i q) := by
    intro i q hq
    exact unrestricted_slot_operator_symmetric (n i) (-Δ i) (D i) (μ i) ρ (V i) (t i) B _ q hq
  have hp : ∀ i q r, BoundedOrderedSymmetric q → BoundedOrderedSymmetric r →
      (∑ s, (boundedOrderedStateWeight (μ i) (unrestrictedResidueWeight (μ i)) s : ℂ) *
        q s * A i r s) =
      ∑ s, (boundedOrderedStateWeight (μ i) (unrestrictedResidueWeight (μ i)) s : ℂ) *
        R i q s * r s := by
    intro i q r hq hr
    simpa only [A, R, unrestrictedRealSlotLocals, Complex.ofReal_mul] using
      unrestricted_slot_operator_pairing_reverse (n i) (Δ i) (D i) (μ i) ρ (hV i)
        (t i) B (fun S T => (w i S T : ℂ)) q r hq hr
  have he := product_memory_compose_pairing_reverse μ (fun j => unrestrictedResidueWeight (μ j))
    A R hA hR hp (univ : Finset G).toList f g hf hg
  have horder : finiteCoordinateCompose R (univ : Finset G).toList.reverse f =
      finiteCoordinateCompose R (univ : Finset G).toList f := by
    unfold R
    rw [unrestricted_real_slot_locals_event]
    exact finite_local_event_compose_reverse _ _ _ _ (univ : Finset G).nodup_toList f
  rw [horder] at he
  exact he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_real_slot_cutoff_pairing
    (hV : ∀ g, V g ≠ 0)
    (w : ∀ g, Finset (Fin (t g)) → Finset (Fin (t g)) → ℝ)
    (f g : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ)
    (hf : ProductMemorySymmetric f) (hg : ProductMemorySymmetric g) :
    (∑ s, (productMemoryWeight μ (fun j => unrestrictedResidueWeight (μ j)) s : ℂ) *
      f s * productMemoryCutoff
        (unrestrictedRealSlotProduct n Δ D μ ρ V t B w (productMemoryCutoff g)) s) =
    ∑ s, (productMemoryWeight μ (fun j => unrestrictedResidueWeight (μ j)) s : ℂ) *
      productMemoryCutoff (unrestrictedRealSlotProduct n (fun j => -Δ j) D μ ρ V t B
        (fun j S T => V j ^ T.card / V j ^ S.card * w j T S) (productMemoryCutoff f)) s * g s := by
  have he := unrestricted_real_slot_product_pairing n Δ D μ ρ V t B hV w
    (productMemoryCutoff f) (productMemoryCutoff g)
    (productMemoryCutoff_symmetric f hf) (productMemoryCutoff_symmetric g hg)
  convert he using 1 <;> apply sum_congr rfl <;> intro s hs <;>
    unfold productMemoryCutoff <;> split_ifs <;> simp
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {G A : Type*} [Fintype G] [dG : DecidableEq G] [Fintype A]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
  (Δ D : SharedActiveLabels P S → A → G → ℤ)
  (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalSmallBigState {G : Type*} (P : G → Finset ℕ) (J ell : ℕ) (X : Type*) :=
  PhysicalBareResidueState P J ell × X
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalSmallBigEvent {G X : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (E : PhysicalSharedLists P J → X → Type*) (s : PhysicalSmallBigState P J ell X) :=
  PhysicalMarkLists P J ell × E (physicalSharedPrefix s.1.2) s.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigTarget {G X : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ}
    (E : PhysicalSharedLists P J → X → Type*)
    (target : ∀ d x, E d x → X) (k : X → ℤ)
    (s : PhysicalSmallBigState P J ell X) (e : PhysicalSmallBigEvent E s) :
    PhysicalSmallBigState P J ell X :=
  ((physicalTranslateResidues s.1.1
      (k s.2 * (physicalSharedProduct (physicalSharedPrefix s.1.2) : ℕ)), e.1),
    target (physicalSharedPrefix s.1.2) s.2 e.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigEventWeight {G X : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ}
    (V : G → ℝ) (q ζ : ℝ)
    (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))))
    (κ : PhysicalSharedLists P J → ℂ)
    (E : PhysicalSharedLists P J → X → Type*)
    (a : PhysicalResidues P → ∀ d x, E d x → ℂ) (k : X → ℤ)
    (s : PhysicalSmallBigState P J ell X) (e : PhysicalSmallBigEvent E s) : ℂ :=
  physicalBarePatternScalar V (fun _ => (∅ : Finset (Fin J))) ζ
    (fun L _ _ => κ (physicalSharedPrefix L)) aux s.1.2 e.1 *
  ((physicalResidueVertexWeight s.1.2 (Real.sqrt q) s.1.1 *
    physicalResidueVertexWeight e.1 (Real.sqrt q)
      (physicalTranslateResidues s.1.1
        (k s.2 * (physicalSharedProduct (physicalSharedPrefix s.1.2) : ℕ))) : ℝ) : ℂ) *
  a s.1.1 (physicalSharedPrefix s.1.2) s.2 e.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigAction {G X : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ}
    (V : G → ℝ) (q ζ : ℝ)
    (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))))
    (κ : PhysicalSharedLists P J → ℂ)
    (E : PhysicalSharedLists P J → X → Type*) [∀ d x, Fintype (E d x)]
    (target : ∀ d x, E d x → X)
    (a : PhysicalResidues P → ∀ d x, E d x → ℂ) (k : X → ℤ)
    (f : PhysicalSmallBigState P J ell X → ℂ) (s : PhysicalSmallBigState P J ell X) : ℂ :=
  ∑ e : PhysicalSmallBigEvent E s,
    physicalSmallBigEventWeight V q ζ aux κ E a k s e *
      f (physicalSmallBigTarget E target k s e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_action_bilinear
    {G X : Type*} [Fintype G] [dG : DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (q ζ : ℝ)
    (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))))
    (κ : PhysicalSharedLists P J → ℂ)
    (E : PhysicalSharedLists P J → X → Type*) [∀ d x, Fintype (E d x)]
    (target : ∀ d x, E d x → X)
    (a : PhysicalResidues P → ∀ d x, E d x → ℂ) (k : X → ℤ)
    (f : PhysicalMarkLists P J ell → ℂ) (F : PhysicalSmallBigState P J ell X → ℂ)
    (r : PhysicalResidues P) (x : X) :
    let tr := fun d : PhysicalSharedLists P J =>
      physicalTranslateResidues r (k x * (physicalSharedProduct d : ℕ))
    (∑ L, (physicalStateMass V J ell : ℂ) * (starRingEnd ℂ) (f L) *
      physicalSmallBigAction V q ζ aux κ E target a k F ((r, L), x)) =
    ∑ d, (starRingEnd ℂ) (physicalSmallCondition V q r d f) *
      (κ d * physicalPhase ζ (physicalSharedProduct d)) *
      (∑ e : E d x, a r d x e * physicalSmallCondition V q (tr d) d
        (fun R => F ((tr d, R), target d x e))) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro tr
  have h := physical_small_bilinear_events_with_prefix V hV q ζ (k x) r aux κ
    (fun d => E d x) (fun d _ e => a r d x e) f
    (fun d e s R => F ((s, R), target d x e))
  change _ = _ at h
  erw [← h]
  apply sum_congr rfl
  intro L _
  simp only [physicalSmallBigAction, Fintype.sum_prod_type, physicalSmallBigEventWeight,
    physicalSmallBigTarget, mul_sum]
  apply sum_congr rfl
  intro R _
  apply sum_congr rfl
  intro e _
  ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPrimeGroupEquiv {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (groups : Finset G) :
    PhysicalPrime (fun g : ↥groups => P g.val) ≃ ↥(physicalPrimeGroups P groups) where
  toFun p := ⟨⟨p.1.val, p.2⟩, by simp [physicalPrimeGroups, p.1.property]⟩
  invFun p := ⟨⟨p.val.1, (mem_filter.mp p.property).2⟩, p.val.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalGroupResidues {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (groups : Finset G) :=
  ∀ a : ↥(physicalPrimeGroups P groups), ZMod a.val.2.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalGroupResidueVector {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {groups : Finset G} (r : PhysicalGroupResidues P groups) :
    PhysicalResidues (fun g : ↥groups => P g.val) :=
  fun p => r (physicalPrimeGroupEquiv P groups p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_marked_primes {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (groups : Finset G)
    (L : PhysicalMarkLists P J ell)
    (p : PhysicalPrime (fun g : ↥groups => P g.val)) :
    p ∈ physicalMarkedPrimes (fun g : ↥groups => L g.val) ↔
      (⟨p.1.val, p.2⟩ : PhysicalPrime P) ∈ physicalMarkedPrimes L := by
  rw [mem_physical_marked_primes, mem_physical_marked_primes]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_residue_path_factorization {G : Type*} [Fintype G]
    [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (groups : Finset G) (labels : ℕ → PhysicalMarkLists P J ell)
    (visits : Finset ℕ) (offset : ℕ → ℤ) (q : ℕ → ℝ)
    (r : PhysicalGroupResidues P groups) :
    (∏ a : ↥(physicalPrimeGroups P groups), activeResidueWeight visits
      (visits.filter (fun j => a.val ∈ physicalMarkedPrimes (labels j)))
      (fun j => -(offset j : ZMod a.val.2.val)) (fun j => 1 - q j) (r a)) =
    ∏ j ∈ visits, physicalResidueVertexWeight
      (fun g : ↥groups => labels j g.val) (q j)
      (physicalTranslateResidues (physicalGroupResidueVector r) (offset j)) := by
  classical
  rw [physical_residue_vertex_path_factorization
    (fun g h hgh => hP (fun hval => hgh (Subtype.ext hval)))
    (fun g => hprime g.val)]
  rw [← (physicalPrimeGroupEquiv P groups).prod_comp]
  apply prod_congr rfl
  intro p _
  simp only [physicalGroupResidueVector, physicalPrimeGroupEquiv,
    Equiv.coe_fn_mk, physical_group_marked_primes]
  rfl
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalGroupPathMass {G : Type*} {J : ℕ}
    (V : G → ℝ) (groups : Finset G) (C : ℕ → G → Finset (Fin J)) (ell n : ℕ) : ℝ :=
  ∏ g ∈ groups, (1 / V g) ^ ((J + ell) + ∑ j ∈ range n, (ell + (C j g).card))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_path_mass_factors {G : Type*} {J : ℕ}
    (V : G → ℝ) (groups : Finset G) (C : ℕ → G → Finset (Fin J)) (ell n : ℕ) :
    physicalGroupPathMass V groups C ell n =
      (∏ g ∈ groups, 1 / (V g) ^ (J + ell)) *
        ∏ j ∈ range n, ∏ g ∈ groups, 1 / (V g) ^ (ell + (C j g).card) := by
  classical
  unfold physicalGroupPathMass
  rw [prod_comm (s := range n) (t := groups), ← prod_mul_distrib]
  apply prod_congr rfl
  intro g hg
  simp only [one_div, ← inv_pow]
  rw [prod_pow_eq_pow_sum, ← pow_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_path_mass_split {G : Type*} [Fintype G] [DecidableEq G] {J : ℕ}
    (V : G → ℝ) (groups : Finset G) (C : ℕ → G → Finset (Fin J)) (ell n : ℕ) :
    physicalStateMass V J ell * (∏ j ∈ range n, physicalCompletionMass V (C j) ell) =
      physicalGroupPathMass V groups C ell n * physicalGroupPathMass V groupsᶜ C ell n := by
  classical
  rw [physical_path_mass_grouped]
  exact (prod_mul_prod_compl groups _).symm
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Groups
variable {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
  (small : G → Prop) (C : G → Finset (Fin J))
  (a : PhysicalAuxLabels P C) (L R : PhysicalMarkLists P J ell)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_list_admissible_group_split :
    physicalListAdmissible C a L R ↔
      physicalListAdmissible (fun g : {g // small g} => C g.val)
        (fun g => a g.val) (fun g => L g.val) (fun g => R g.val) ∧
      physicalListAdmissible (fun g : {g // ¬small g} => C g.val)
        (fun g => a g.val) (fun g => L g.val) (fun g => R g.val) := by
  constructor
  · rintro ⟨hshared, hsource, htarget⟩
    exact ⟨⟨(fun g => hshared g.val), (fun g => hsource g.val), (fun g => htarget g.val)⟩,
      ⟨(fun g => hshared g.val), (fun g => hsource g.val), (fun g => htarget g.val)⟩⟩
  · rintro ⟨⟨hs, hLs, hRs⟩, ⟨hb, hLb, hRb⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · intro g
      by_cases hg : small g
      · exact hs ⟨g, hg⟩
      · exact hb ⟨g, hg⟩
    · intro g
      by_cases hg : small g
      · exact hLs ⟨g, hg⟩
      · exact hLb ⟨g, hg⟩
    · intro g
      by_cases hg : small g
      · exact hRs ⟨g, hg⟩
      · exact hRb ⟨g, hg⟩
variable [Fintype G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_D_group_split :
    physicalD C L a =
      physicalD (fun g : {g // small g} => C g.val) (fun g => L g.val) (fun g => a g.val) *
      physicalD (fun g : {g // ¬small g} => C g.val) (fun g => L g.val) (fun g => a g.val) :=
  (Fintype.prod_subtype_mul_prod_subtype small (physicalGroupD C L a)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_mass_group_split (V : G → ℝ) :
    physicalAuxMass V C a =
      physicalAuxMass (fun g : {g // small g} => V g.val) (fun g => C g.val) (fun g => a g.val) *
      physicalAuxMass (fun g : {g // ¬small g} => V g.val) (fun g => C g.val) (fun g => a g.val) :=
  (Fintype.prod_subtype_mul_prod_subtype small
    (fun g => ∏ j : C g, physicalLabelLaw V g (a g j))).symm
end Groups
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Reindex
variable {G H : Type*} (e : G ≃ H) {P : G → Finset ℕ} {J ell : ℕ}
  (C : G → Finset (Fin J)) (a : PhysicalAuxLabels P C) (L R : PhysicalMarkLists P J ell)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_list_admissible_group_reindex :
    physicalListAdmissible (fun h => C (e.symm h)) (physicalAuxGroupReindex e P J C a)
      (physicalMarkGroupReindex e P J ell L) (physicalMarkGroupReindex e P J ell R) ↔
      physicalListAdmissible C a L R := by
  constructor
  · rintro ⟨hs, hL, hR⟩
    refine ⟨?_, ?_, ?_⟩
    · intro g
      obtain ⟨h, rfl⟩ := e.symm.surjective g
      exact hs h
    · intro g
      obtain ⟨h, rfl⟩ := e.symm.surjective g
      exact hL h
    · intro g
      obtain ⟨h, rfl⟩ := e.symm.surjective g
      exact hR h
  · rintro ⟨hs, hL, hR⟩
    exact ⟨(fun h => hs (e.symm h)), (fun h => hL (e.symm h)), (fun h => hR (e.symm h))⟩
variable [Fintype G] [Fintype H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_D_group_reindex :
    physicalD (fun h => C (e.symm h)) (physicalMarkGroupReindex e P J ell L)
      (physicalAuxGroupReindex e P J C a) = physicalD C L a :=
  Equiv.prod_comp e.symm (physicalGroupD C L a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_mass_group_reindex (V : G → ℝ) :
    physicalAuxMass (fun h => V (e.symm h)) (fun h => C (e.symm h))
      (physicalAuxGroupReindex e P J C a) = physicalAuxMass V C a :=
  Equiv.prod_comp e.symm (fun g => ∏ j : C g, physicalLabelLaw V g (a g j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_completion_mass_group_reindex (V : G → ℝ) :
    physicalCompletionMass (fun h => V (e.symm h)) (fun h => C (e.symm h)) ell =
      physicalCompletionMass V C ell :=
  Equiv.prod_comp e.symm (fun g => 1 / (V g) ^ (ell + (C g).card))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_state_mass_group_reindex (V : G → ℝ) :
    physicalStateMass (fun h => V (e.symm h)) J ell = physicalStateMass V J ell :=
  Equiv.prod_comp e.symm (fun g => 1 / (V g) ^ (J + ell))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include e in
theorem physical_permutation_group_reindex_card :
    Fintype.card (PhysicalPermutations H J ell) = Fintype.card (PhysicalPermutations G J ell) :=
  Fintype.card_congr (physicalPermutationGroupReindex e J ell).symm
end Reindex
end Bounty
end
section
open MeasureTheory Set Real
open scoped ContDiff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]
end
section
open scoped ContDiff
open Complex Topology Filter Real MeasureTheory Set
variable {𝕂 : Type*} [RCLike 𝕂]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Complex.ofReal_rpow {x : ℝ} (h : x > 0) (y : ℝ) :
    (((x : ℝ) ^ (y : ℝ)) : ℝ) = (x : ℂ) ^ (y : ℂ) := by
  rw [rpow_def_of_pos h, ofReal_exp, ofReal_mul, Complex.ofReal_log h.le,
    Complex.cpow_def_of_ne_zero]
  simp only [ne_eq, ofReal_eq_zero, ne_of_gt h, not_false_eq_true]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Function.support_mul_subset_of_subset {s : Set ℝ} {f g : ℝ → 𝕂}
    (fSupp : f.support ⊆ s) : (f * g).support ⊆ s := by
  simp_rw [support_mul', inter_subset, subset_union_of_subset_right fSupp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Function.support_deriv_subset_Icc {a b : ℝ} {f : ℝ → 𝕂}
    (fSupp : f.support ⊆ Set.Icc a b) :
    (deriv f).support ⊆ Set.Icc a b := by
    have := support_deriv_subset (f := fun x ↦ f x)
    dsimp [tsupport] at this
    have := subset_trans this <| closure_mono fSupp
    rwa [closure_Icc] at this
end
end
