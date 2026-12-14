import Mathlib
import Conjectures.Erdos.P1083.Part105
import Conjectures.Erdos.P1083.Part106

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackE.MECarrierAux
noncomputable section
namespace DistinctDistances.SparseCones.MECarrierAux
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem sum_biUnion_le_aux {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ)
    (hf : ∀ y ∈ s.biUnion t, 0 ≤ f y) :
    ∑ y ∈ s.biUnion t, f y ≤ ∑ x ∈ s, ∑ y ∈ t x, f y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hf_s : ∀ y ∈ s.biUnion t, 0 ≤ f y := by
      intro y hy
      obtain ⟨X, hX, hyX⟩ := Finset.mem_biUnion.mp hy
      exact hf y (Finset.mem_biUnion.mpr ⟨X, Finset.mem_insert_of_mem hX, hyX⟩)
    have ih' := ih hf_s
    have h_union_le : ∑ y ∈ t a ∪ s.biUnion t, f y ≤
        (∑ y ∈ t a, f y) + (∑ y ∈ s.biUnion t, f y) := by
      have h_eq : t a ∪ s.biUnion t = t a ∪ ((s.biUnion t) \ t a) := by
        ext y
        simp only [Finset.mem_union, Finset.mem_sdiff]
        tauto
      have h_disj : Disjoint (t a) ((s.biUnion t) \ t a) :=
        Finset.sdiff_disjoint.symm
      rw [h_eq, Finset.sum_union h_disj]
      have h_sub : (s.biUnion t) \ t a ⊆ s.biUnion t := Finset.sdiff_subset
      have h_le : ∑ y ∈ (s.biUnion t) \ t a, f y ≤ ∑ y ∈ s.biUnion t, f y :=
        Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun y hy _ => hf_s y hy)
      linarith
    exact h_union_le.trans (add_le_add le_rfl ih')
theorem owner_family_mass_aux (S : Finset (RPoint d))
    (α : RPoint d → AffineVariety d) :
    TrackD.famMass (commonOwnerFamily S α) (commonOwnerFiber S α) = (S.card : ℝ) := by
  classical
  simp only [TrackD.famMass, commonOwnerFamily, commonOwnerFiber]
  have h := Finset.sum_card_fiberwise_eq_card_filter S (S.image α) α
  have hfilter : S.filter (fun q => α q ∈ S.image α) = S := by
    apply Finset.filter_true_of_mem
    intro q hq
    exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
  have hNat : ∑ Z ∈ S.image α, (S.filter (fun q => α q = Z)).card = S.card := by
    rw [h, hfilter]
  calc ∑ Z ∈ S.image α, (((S.filter (fun q => α q = Z)).card : ℕ) : ℝ)
      = (((∑ Z ∈ S.image α, (S.filter (fun q => α q = Z)).card) : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
    _ = (S.card : ℝ) := by rw [hNat]
theorem cutScale_le_aux (B s : ℝ) (t b : Fin d → ℝ) (ρ : ℝ)
    (hB : 0 < B) (hs : 0 ≤ s)
    (hclose : ∀ a, |t a - b a| ≤ ρ) (a : Fin d) :
    TrackD.cutScale B s t a ≤ TrackD.cutScale B s b a * Real.exp (ρ * s) := by
  unfold TrackD.cutScale TrackD.testDeg
  have habs := hclose a
  have hle1 : t a - b a ≤ ρ := (abs_le.mp habs).2
  have hle : t a * s ≤ b a * s + ρ * s := by
    have h2 : (t a - b a) * s ≤ ρ * s :=
      mul_le_mul_of_nonneg_right hle1 hs
    linarith
  have hexp_le : Real.exp (t a * s) ≤ Real.exp (b a * s + ρ * s) :=
    Real.exp_le_exp.mpr hle
  calc B * Real.exp (t a * s)
      ≤ B * Real.exp (b a * s + ρ * s) :=
        mul_le_mul_of_nonneg_left hexp_le hB.le
    _ = (B * Real.exp (b a * s)) * Real.exp (ρ * s) := by
        rw [Real.exp_add]
        ring
theorem cutScale_pos_aux (B s : ℝ) (t : Fin d → ℝ) (hB : 0 < B) (a : Fin d) :
    0 < TrackD.cutScale B s t a := by
  unfold TrackD.cutScale TrackD.testDeg
  exact mul_pos hB (Real.exp_pos _)
theorem eScale_pos_aux (B s : ℝ) (t : Fin d → ℝ) (hB : 0 < B) (j : ℕ) :
    0 < TrackD.eScale B s t j := by
  unfold TrackD.eScale
  apply Finset.prod_pos
  intro i _
  exact cutScale_pos_aux B s t hB i
theorem scale_closeness_aux (B N s ρ : ℝ) (b t : Fin d → ℝ)
    (hB : 0 < B) (hs : 0 ≤ s) (hρ : 0 ≤ ρ)
    (hb : ∑ a, b a = 0) (hBN : B ^ d = N)
    (hclose : ∀ a, |t a - b a| ≤ ρ) (j : ℕ) :
    TrackD.eScale B s t j ≤
      TrackD.eScale B s b j * Real.exp ((d : ℝ) * ρ * s) ∧
    TrackD.tailScale B s t j ≤
      (N / TrackD.eScale B s b j) * Real.exp ((d : ℝ) * ρ * s) := by
  classical
  have hcut : ∀ a, TrackD.cutScale B s t a ≤
      TrackD.cutScale B s b a * Real.exp (ρ * s) :=
    fun a => cutScale_le_aux B s t b ρ hB hs hclose a
  have hcut_nn : ∀ a, 0 ≤ TrackD.cutScale B s t a := fun a =>
    (cutScale_pos_aux B s t hB a).le
  have hcut_b_nn : ∀ a, 0 ≤ TrackD.cutScale B s b a := fun a =>
    (cutScale_pos_aux B s b hB a).le
  have hρs_nn : 0 ≤ ρ * s := mul_nonneg hρ hs
  have hexp1 : (1 : ℝ) ≤ Real.exp (ρ * s) :=
    Real.one_le_exp_iff.mpr hρs_nn
  have hexp_pow_eq : Real.exp ((d : ℝ) * ρ * s) = (Real.exp (ρ * s)) ^ d := by
    have h1 : (d : ℝ) * ρ * s = (d : ℝ) * (ρ * s) := by ring
    rw [h1, Real.exp_nat_mul]
  have he_pre : TrackD.eScale B s t j ≤
      TrackD.eScale B s b j * Real.exp ((d : ℝ) * ρ * s) := by
    unfold TrackD.eScale
    have hcard_le : (Finset.univ.filter (fun i : Fin d => i.val < j)).card ≤ d := by
      calc (Finset.univ.filter (fun i : Fin d => i.val < j)).card
          ≤ Fintype.card (Fin d) := Finset.card_le_univ _
        _ = d := Fintype.card_fin d
    have hpow_le : (Real.exp (ρ * s)) ^
        (Finset.univ.filter (fun i : Fin d => i.val < j)).card ≤
        Real.exp ((d : ℝ) * ρ * s) := by
      rw [hexp_pow_eq]
      exact pow_le_pow_right₀ hexp1 hcard_le
    have hprod_le : (∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j),
        TrackD.cutScale B s t i) ≤
        ∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j),
          (TrackD.cutScale B s b i * Real.exp (ρ * s)) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact hcut_nn i
      · intro i hi
        exact hcut i
    have hprod_eq : (∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j),
        (TrackD.cutScale B s b i * Real.exp (ρ * s))) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j),
          TrackD.cutScale B s b i) * ((Real.exp (ρ * s)) ^
            (Finset.univ.filter (fun i : Fin d => i.val < j)).card) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    calc ∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j),
          TrackD.cutScale B s t i
        ≤ (∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j),
            TrackD.cutScale B s b i) *
          ((Real.exp (ρ * s)) ^
            (Finset.univ.filter (fun i : Fin d => i.val < j)).card) := by
          rw [← hprod_eq]
          exact hprod_le
      _ ≤ (∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j),
            TrackD.cutScale B s b i) * Real.exp ((d : ℝ) * ρ * s) := by
          apply mul_le_mul_of_nonneg_left hpow_le
          apply Finset.prod_nonneg
          intro i hi
          exact hcut_b_nn i
  have htail_le : TrackD.tailScale B s t j ≤
      TrackD.tailScale B s b j * Real.exp ((d : ℝ) * ρ * s) := by
    unfold TrackD.tailScale
    have hcard_le : (Finset.univ.filter (fun i : Fin d => j ≤ i.val)).card ≤ d := by
      calc (Finset.univ.filter (fun i : Fin d => j ≤ i.val)).card
          ≤ Fintype.card (Fin d) := Finset.card_le_univ _
        _ = d := Fintype.card_fin d
    have hpow_le : (Real.exp (ρ * s)) ^
        (Finset.univ.filter (fun i : Fin d => j ≤ i.val)).card ≤
        Real.exp ((d : ℝ) * ρ * s) := by
      rw [hexp_pow_eq]
      exact pow_le_pow_right₀ hexp1 hcard_le
    have hprod_le : (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ i.val),
        TrackD.cutScale B s t i) ≤
        ∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ i.val),
          (TrackD.cutScale B s b i * Real.exp (ρ * s)) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact hcut_nn i
      · intro i hi
        exact hcut i
    have hprod_eq : (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ i.val),
        (TrackD.cutScale B s b i * Real.exp (ρ * s))) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ i.val),
          TrackD.cutScale B s b i) * ((Real.exp (ρ * s)) ^
            (Finset.univ.filter (fun i : Fin d => j ≤ i.val)).card) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    calc ∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ i.val),
          TrackD.cutScale B s t i
        ≤ (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ i.val),
            TrackD.cutScale B s b i) *
          ((Real.exp (ρ * s)) ^
            (Finset.univ.filter (fun i : Fin d => j ≤ i.val)).card) := by
          rw [← hprod_eq]
          exact hprod_le
      _ ≤ (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ i.val),
            TrackD.cutScale B s b i) * Real.exp ((d : ℝ) * ρ * s) := by
          apply mul_le_mul_of_nonneg_left hpow_le
          apply Finset.prod_nonneg
          intro i hi
          exact hcut_b_nn i
  have heScale_b_pos : 0 < TrackD.eScale B s b j := eScale_pos_aux B s b hB j
  have hprod_eq : TrackD.eScale B s b j * TrackD.tailScale B s b j = N := by
    have hreg := TrackD.regularity_scale_product B s b j
    rw [hb] at hreg
    simp only [zero_mul, Real.exp_zero, mul_one] at hreg
    rw [hBN] at hreg
    exact hreg
  have htail_eq_div : TrackD.tailScale B s b j = N / TrackD.eScale B s b j := by
    rw [eq_div_iff (ne_of_gt heScale_b_pos), mul_comm]
    exact hprod_eq
  constructor
  · exact he_pre
  · rw [← htail_eq_div]
    exact htail_le
theorem flat_budget_aux (𝒳 : AffineFamily.Family d)
    (S : AffineVariety d → Finset (RPoint d))
    (hpure : ∀ X ∈ 𝒳, X.IsIrreducible) (e m c : ℝ)
    (he : 0 < e) (hm : 0 ≤ m) (hc : 0 ≤ c)
    (hdegree : (∑ X ∈ 𝒳, (X.degree : ℝ)) ≤ e * c)
    (hweight : ∀ X ∈ 𝒳, ((S X).card : ℝ) ≤ m * (X.degree : ℝ) / e * c) :
    ((𝒳.filter TrackD.IsFlat).card : ℝ) ≤ e * c ∧
    ∀ X ∈ 𝒳, TrackD.IsFlat X → ((S X).card : ℝ) ≤ m * e⁻¹ * c := by
  classical
  have hdeg_nonneg : ∀ X ∈ 𝒳, 0 ≤ (X.degree : ℝ) := by
    intro X hX
    have hirr := hpure X hX
    have hne : X.ideal ≠ ⊤ := hirr.ne_top
    have h1 : (1 : ℚ) ≤ X.degree := AffineVariety.one_le_degree X hne
    have h0 : (0 : ℚ) ≤ X.degree := zero_le_one.trans h1
    exact_mod_cast h0
  have hdeg1 : ∀ X ∈ 𝒳, TrackD.IsFlat X → (X.degree : ℝ) = 1 := by
    intro X hX hflat
    have hirr := hpure X hX
    have heq : X.degree = 1 :=
      DistinctDistances.Request.affine_flat_degree_one X hirr hflat
    have hcast : ((X.degree : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by rw [heq]
    simpa using hcast
  have hsum_eq : (∑ X ∈ 𝒳.filter TrackD.IsFlat, (X.degree : ℝ)) =
      ((𝒳.filter TrackD.IsFlat).card : ℝ) := by
    calc ∑ X ∈ 𝒳.filter TrackD.IsFlat, (X.degree : ℝ)
        = ∑ X ∈ 𝒳.filter TrackD.IsFlat, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro X hX
          obtain ⟨hXmem, hflat⟩ := Finset.mem_filter.mp hX
          exact hdeg1 X hXmem hflat
      _ = ((𝒳.filter TrackD.IsFlat).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub : 𝒳.filter TrackD.IsFlat ⊆ 𝒳 := Finset.filter_subset _ _
  have hle : (∑ X ∈ 𝒳.filter TrackD.IsFlat, (X.degree : ℝ)) ≤
      (∑ X ∈ 𝒳, (X.degree : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun X hX _ => hdeg_nonneg X hX)
  have hfirst : ((𝒳.filter TrackD.IsFlat).card : ℝ) ≤ e * c := by
    calc ((𝒳.filter TrackD.IsFlat).card : ℝ)
        = (∑ X ∈ 𝒳.filter TrackD.IsFlat, (X.degree : ℝ)) := hsum_eq.symm
      _ ≤ (∑ X ∈ 𝒳, (X.degree : ℝ)) := hle
      _ ≤ e * c := hdegree
  constructor
  · exact hfirst
  · intro X hX hflat
    have hle0 := hweight X hX
    have h1 := hdeg1 X hX hflat
    rw [h1] at hle0
    have heq : m * (1 : ℝ) / e * c = m * e⁻¹ * c := by
      rw [div_eq_mul_inv, mul_one]
    rw [heq] at hle0
    exact hle0
theorem owner_pooled_bounds_aux (pl : Finset (TrackD.Piece d))
    (S : Finset (RPoint d)) (α : RPoint d → AffineVariety d) (j : ℕ)
    (hS : S ⊆ TrackD.poolPts pl) (hα : TrackD.CarrierAssignment pl j α)
    (hpure : ∀ X ∈ pl, ∀ Z ∈ TrackD.pieceCarrierFamily X j, Z.IsIrreducible)
    (a v : ℝ) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hdegree : ∀ X ∈ pl,
      (∑ Z ∈ TrackD.pieceCarrierFamily X j, (Z.degree : ℝ)) ≤ a)
    (hmass : ∀ X ∈ pl, ∀ Z, X.path.IsCarrier j Z →
      (∃ q ∈ X.pts, TrackD.toC q ∈ Z) →
      ((X.pts.filter (fun q => TrackD.toC q ∈ Z)).card : ℝ) ≤ (Z.degree : ℝ) * v) :
    (∑ Z ∈ commonOwnerFamily S α, (Z.degree : ℝ)) ≤ (pl.card : ℝ) * a ∧
    ∀ Z ∈ commonOwnerFamily S α,
      ((commonOwnerFiber S α Z).card : ℝ) ≤ (pl.card : ℝ) * (Z.degree : ℝ) * v := by
  classical
  have hsub : commonOwnerFamily S α ⊆
      pl.biUnion (fun X => TrackD.pieceCarrierFamily X j) := by
    intro Z hZ
    simp only [commonOwnerFamily] at hZ
    obtain ⟨q, hqS, hqeq⟩ := Finset.mem_image.mp hZ
    have hqpool : q ∈ TrackD.poolPts pl := hS hqS
    obtain ⟨X, hX, hqX⟩ := Finset.mem_biUnion.mp hqpool
    obtain ⟨hcarrier, hpoint⟩ := hα X hX q hqX
    have hmem : α q ∈ TrackD.pieceCarrierFamily X j := by
      rw [TrackD.mem_pieceCarrierFamily]
      exact ⟨hcarrier, q, hqX, hpoint⟩
    rw [hqeq] at hmem
    exact Finset.mem_biUnion.mpr ⟨X, hX, hmem⟩
  have hdeg_nn_U : ∀ Z ∈ pl.biUnion (fun X => TrackD.pieceCarrierFamily X j),
      0 ≤ (Z.degree : ℝ) := by
    intro Z hZ
    obtain ⟨X, hX, hZX⟩ := Finset.mem_biUnion.mp hZ
    have hirr := hpure X hX Z hZX
    have hne : Z.ideal ≠ ⊤ := hirr.ne_top
    have h1 : (1 : ℚ) ≤ Z.degree := AffineVariety.one_le_degree Z hne
    have h0 : (0 : ℚ) ≤ Z.degree := zero_le_one.trans h1
    exact_mod_cast h0
  have hle_owner_union : (∑ Z ∈ commonOwnerFamily S α, (Z.degree : ℝ)) ≤
      (∑ Z ∈ pl.biUnion (fun X => TrackD.pieceCarrierFamily X j), (Z.degree : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun Z hZU _ => hdeg_nn_U Z hZU)
  have hle_union_sum : (∑ Z ∈ pl.biUnion (fun X => TrackD.pieceCarrierFamily X j),
      (Z.degree : ℝ)) ≤
      ∑ X ∈ pl, ∑ Z ∈ TrackD.pieceCarrierFamily X j, (Z.degree : ℝ) :=
    sum_biUnion_le_aux pl (fun X => TrackD.pieceCarrierFamily X j)
      (fun Z => (Z.degree : ℝ)) hdeg_nn_U
  have hle_sum_a : (∑ X ∈ pl, ∑ Z ∈ TrackD.pieceCarrierFamily X j, (Z.degree : ℝ)) ≤
      (pl.card : ℝ) * a := by
    calc ∑ X ∈ pl, ∑ Z ∈ TrackD.pieceCarrierFamily X j, (Z.degree : ℝ)
        ≤ ∑ X ∈ pl, a := Finset.sum_le_sum (fun X hX => hdegree X hX)
      _ = (pl.card : ℝ) * a := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hfirst : (∑ Z ∈ commonOwnerFamily S α, (Z.degree : ℝ)) ≤ (pl.card : ℝ) * a :=
    (hle_owner_union.trans hle_union_sum).trans hle_sum_a
  constructor
  · exact hfirst
  · intro Z hZ
    simp only [commonOwnerFamily] at hZ
    obtain ⟨q0, hq0S, hq0eq⟩ := Finset.mem_image.mp hZ
    have hq0pool : q0 ∈ TrackD.poolPts pl := hS hq0S
    obtain ⟨X0, hX0, hq0X⟩ := Finset.mem_biUnion.mp hq0pool
    obtain ⟨hcarr0, hpt0⟩ := hα X0 hX0 q0 hq0X
    have hmem0 : α q0 ∈ TrackD.pieceCarrierFamily X0 j := by
      rw [TrackD.mem_pieceCarrierFamily]
      exact ⟨hcarr0, q0, hq0X, hpt0⟩
    rw [hq0eq] at hmem0
    have hirrZ : Z.IsIrreducible := hpure X0 hX0 Z hmem0
    have hneZ : Z.ideal ≠ ⊤ := hirrZ.ne_top
    have h1Z : (1 : ℚ) ≤ Z.degree := AffineVariety.one_le_degree Z hneZ
    have h0Z : (0 : ℚ) ≤ Z.degree := zero_le_one.trans h1Z
    have hdeg_nn : 0 ≤ (Z.degree : ℝ) := by exact_mod_cast h0Z
    set plZ : Finset (TrackD.Piece d) :=
      pl.filter (fun X => Z ∈ TrackD.pieceCarrierFamily X j) with hplZ
    have hplZ_sub : plZ ⊆ pl := Finset.filter_subset _ _
    have hcard_le : (plZ.card : ℝ) ≤ (pl.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hplZ_sub
    have hcover : commonOwnerFiber S α Z ⊆
        plZ.biUnion (fun X => X.pts.filter (fun q => TrackD.toC q ∈ Z)) := by
      intro q hq
      simp only [commonOwnerFiber, Finset.mem_filter] at hq
      obtain ⟨hqS, hqeq⟩ := hq
      have hqp : q ∈ TrackD.poolPts pl := hS hqS
      obtain ⟨X, hX, hqX⟩ := Finset.mem_biUnion.mp hqp
      obtain ⟨hcarr, hpt⟩ := hα X hX q hqX
      have hmem : Z ∈ TrackD.pieceCarrierFamily X j := by
        have hmemα : α q ∈ TrackD.pieceCarrierFamily X j := by
          rw [TrackD.mem_pieceCarrierFamily]
          exact ⟨hcarr, q, hqX, hpt⟩
        rw [hqeq] at hmemα
        exact hmemα
      have hXplZ : X ∈ plZ := Finset.mem_filter.mpr ⟨hX, hmem⟩
      have hptZ : TrackD.toC q ∈ Z := by
        rw [← hqeq]
        exact hpt
      exact Finset.mem_biUnion.mpr ⟨X, hXplZ, Finset.mem_filter.mpr ⟨hqX, hptZ⟩⟩
    have hcard_nat : (commonOwnerFiber S α Z).card ≤
        ∑ X ∈ plZ, (X.pts.filter (fun q => TrackD.toC q ∈ Z)).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have hcard_real : ((commonOwnerFiber S α Z).card : ℝ) ≤
        ∑ X ∈ plZ, (((X.pts.filter (fun q => TrackD.toC q ∈ Z)).card : ℕ) : ℝ) := by
      calc ((commonOwnerFiber S α Z).card : ℝ)
          ≤ (((∑ X ∈ plZ, (X.pts.filter (fun q => TrackD.toC q ∈ Z)).card) : ℕ) : ℝ) :=
            Nat.cast_le.mpr hcard_nat
        _ = ∑ X ∈ plZ, (((X.pts.filter (fun q => TrackD.toC q ∈ Z)).card : ℕ) : ℝ) := by
            rw [Nat.cast_sum]
    have hmass_real : ∀ X ∈ plZ,
        (((X.pts.filter (fun q => TrackD.toC q ∈ Z)).card : ℕ) : ℝ) ≤
          (Z.degree : ℝ) * v := by
      intro X hX
      obtain ⟨hXpl, hZX⟩ := Finset.mem_filter.mp hX
      obtain ⟨hcarr, hex⟩ := (TrackD.mem_pieceCarrierFamily X j Z).mp hZX
      exact hmass X hXpl Z hcarr hex
    have hsum_le : (∑ X ∈ plZ, (((X.pts.filter (fun q => TrackD.toC q ∈ Z)).card : ℕ) : ℝ)) ≤
        (plZ.card : ℝ) * ((Z.degree : ℝ) * v) := by
      calc ∑ X ∈ plZ, (((X.pts.filter (fun q => TrackD.toC q ∈ Z)).card : ℕ) : ℝ)
          ≤ ∑ X ∈ plZ, ((Z.degree : ℝ) * v) :=
            Finset.sum_le_sum (fun X hX => hmass_real X hX)
        _ = (plZ.card : ℝ) * ((Z.degree : ℝ) * v) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hle_pl : (plZ.card : ℝ) * ((Z.degree : ℝ) * v) ≤
        (pl.card : ℝ) * ((Z.degree : ℝ) * v) := by
      apply mul_le_mul_of_nonneg_right hcard_le
      exact mul_nonneg hdeg_nn hv
    calc ((commonOwnerFiber S α Z).card : ℝ)
        ≤ ∑ X ∈ plZ, (((X.pts.filter (fun q => TrackD.toC q ∈ Z)).card : ℕ) : ℝ) :=
          hcard_real
      _ ≤ (plZ.card : ℝ) * ((Z.degree : ℝ) * v) := hsum_le
      _ ≤ (pl.card : ℝ) * ((Z.degree : ℝ) * v) := hle_pl
      _ = (pl.card : ℝ) * (Z.degree : ℝ) * v := by ring
theorem retained_mass_lower_aux {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    {M : CommonPoolProfile T} {j : ℕ} {τ : ℝ} (W : CommonPhysicalSequence T M j τ) :
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      regime.N i * Real.exp (-η * M.s i) ≤ ((W.sources i).card : ℝ) ∧
      regime.N i * Real.exp (-η * M.s i) ≤ ((W.targets i).card : ℝ) := by
  classical
  intro η hη
  have hη2 : 0 < η / 2 := by linarith
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsrc_o := W.source_omissions.def hhalf
  have htgt_o := W.target_omissions.def hhalf
  have hsrc_exp := M.source_size.1 (η / 2) hη2
  have htgt_exp := M.target_size.1 (η / 2) hη2
  have hs_large : ∀ᶠ i in atTop, (2 * Real.log 2) / η ≤ M.s i :=
    M.width_grows.eventually_ge_atTop _
  filter_upwards [hsrc_o, htgt_o, hsrc_exp, htgt_exp, hs_large] with i
    hsrc_o htgt_o hsrc_exp htgt_exp hs_large
  have hNnn : 0 ≤ regime.N i := (regime.N_pos i).le
  have hlog2pos : (0 : ℝ) < 2 := by norm_num
  have hexp_half : Real.exp (-(η / 2) * M.s i) ≤ 1 / 2 := by
    have hmul : (η / 2) * M.s i ≥ Real.log 2 := by
      have h1 : (η / 2) * ((2 * Real.log 2) / η) = Real.log 2 := by
        field_simp
      calc Real.log 2 = (η / 2) * ((2 * Real.log 2) / η) := h1.symm
        _ ≤ (η / 2) * M.s i :=
          mul_le_mul_of_nonneg_left hs_large hη2.le
    have hneg : -(η / 2) * M.s i ≤ -Real.log 2 := by linarith
    have hle := Real.exp_le_exp.mpr hneg
    have hlog2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log hlog2pos]
      norm_num
    rwa [hlog2] at hle
  have hexp_factor : Real.exp (-η * M.s i) =
      Real.exp (-(η / 2) * M.s i) * Real.exp (-(η / 2) * M.s i) := by
    have hfactor : -η * M.s i = -(η / 2) * M.s i + (-(η / 2) * M.s i) := by ring
    rw [hfactor, Real.exp_add]
  have hexp_le : Real.exp (-η * M.s i) ≤
      (1 / 2) * Real.exp (-(η / 2) * M.s i) := by
    rw [hexp_factor]
    exact mul_le_mul_of_nonneg_right hexp_half (Real.exp_pos _).le
  have hN_exp_le : regime.N i * Real.exp (-η * M.s i) ≤
      (1 / 2) * (regime.N i * Real.exp (-(η / 2) * M.s i)) := by
    calc regime.N i * Real.exp (-η * M.s i)
        ≤ regime.N i * ((1 / 2) * Real.exp (-(η / 2) * M.s i)) :=
          mul_le_mul_of_nonneg_left hexp_le hNnn
      _ = (1 / 2) * (regime.N i * Real.exp (-(η / 2) * M.s i)) := by ring
  have hsrc_pool : regime.N i * Real.exp (-(η / 2) * M.s i) ≤
      ((TrackD.poolPts (T.sources i)).card : ℝ) := by
    have h := hsrc_exp ()
    simpa using h
  have hsrc_omit_nn : 0 ≤ ((((TrackD.poolPts (T.sources i)) \
      retainedCommonPool (T.sources i) (T.sources i ∪ T.targets i) j
        (W.equations i) (W.minor i) (W.owner i)).card : ℕ) : ℝ) := by
    positivity
  have hsrc_pool_nn : 0 ≤ (((TrackD.poolPts (T.sources i)).card : ℕ) : ℝ) := by
    positivity
  have hnorm_src_omit : ‖((((TrackD.poolPts (T.sources i)) \
      retainedCommonPool (T.sources i) (T.sources i ∪ T.targets i) j
        (W.equations i) (W.minor i) (W.owner i)).card : ℕ) : ℝ)‖ =
      ((((TrackD.poolPts (T.sources i)) \
      retainedCommonPool (T.sources i) (T.sources i ∪ T.targets i) j
        (W.equations i) (W.minor i) (W.owner i)).card : ℕ) : ℝ) :=
    Real.norm_of_nonneg hsrc_omit_nn
  have hnorm_src_pool : ‖((((TrackD.poolPts (T.sources i)).card : ℕ)) : ℝ)‖ =
      ((((TrackD.poolPts (T.sources i)).card : ℕ)) : ℝ) :=
    Real.norm_of_nonneg hsrc_pool_nn
  rw [hnorm_src_omit, hnorm_src_pool] at hsrc_o
  have hsrc_sub : W.sources i ⊆ TrackD.poolPts (T.sources i) :=
    Finset.filter_subset _ _
  have hsrc_eq : ((TrackD.poolPts (T.sources i)).card : ℝ) =
      ((W.sources i).card : ℝ) +
        ((((TrackD.poolPts (T.sources i)) \ W.sources i).card : ℕ) : ℝ) := by
    have hnat : (TrackD.poolPts (T.sources i)).card =
        (W.sources i).card + (((TrackD.poolPts (T.sources i)) \ W.sources i).card) := by
      have h := Finset.card_sdiff_add_card_eq_card hsrc_sub
      linarith
    rw [hnat, Nat.cast_add]
  have hsrc_omit_eq : (TrackD.poolPts (T.sources i) \ W.sources i).card =
      (TrackD.poolPts (T.sources i) \
        retainedCommonPool (T.sources i) (T.sources i ∪ T.targets i) j
          (W.equations i) (W.minor i) (W.owner i)).card := by
    rfl
  have hsrc_half : (1 / 2) * (((TrackD.poolPts (T.sources i)).card : ℕ) : ℝ) ≤
      ((W.sources i).card : ℝ) := by
    have h_omit : ((((TrackD.poolPts (T.sources i)) \ W.sources i).card : ℕ) : ℝ) ≤
        (1 / 2) * ((((TrackD.poolPts (T.sources i)).card : ℕ)) : ℝ) := by
      rw [hsrc_omit_eq]
      exact hsrc_o
    linarith [hsrc_eq]
  have hsrc_final : regime.N i * Real.exp (-η * M.s i) ≤ ((W.sources i).card : ℝ) := by
    calc regime.N i * Real.exp (-η * M.s i)
        ≤ (1 / 2) * (regime.N i * Real.exp (-(η / 2) * M.s i)) := hN_exp_le
      _ ≤ (1 / 2) * ((((TrackD.poolPts (T.sources i)).card : ℕ)) : ℝ) :=
          mul_le_mul_of_nonneg_left hsrc_pool (by norm_num)
      _ ≤ ((W.sources i).card : ℝ) := hsrc_half
  have htgt_pool : regime.N i * Real.exp (-(η / 2) * M.s i) ≤
      ((TrackD.poolPts (T.targets i)).card : ℝ) := by
    have h := htgt_exp ()
    simpa using h
  have htgt_omit_nn : 0 ≤ ((((TrackD.poolPts (T.targets i)) \
      retainedCommonPool (T.targets i) (T.sources i ∪ T.targets i) j
        (W.equations i) (W.minor i) (W.owner i)).card : ℕ) : ℝ) := by
    positivity
  have htgt_pool_nn : 0 ≤ (((TrackD.poolPts (T.targets i)).card : ℕ) : ℝ) := by
    positivity
  have hnorm_tgt_omit : ‖((((TrackD.poolPts (T.targets i)) \
      retainedCommonPool (T.targets i) (T.sources i ∪ T.targets i) j
        (W.equations i) (W.minor i) (W.owner i)).card : ℕ) : ℝ)‖ =
      ((((TrackD.poolPts (T.targets i)) \
      retainedCommonPool (T.targets i) (T.sources i ∪ T.targets i) j
        (W.equations i) (W.minor i) (W.owner i)).card : ℕ) : ℝ) :=
    Real.norm_of_nonneg htgt_omit_nn
  have hnorm_tgt_pool : ‖((((TrackD.poolPts (T.targets i)).card : ℕ)) : ℝ)‖ =
      ((((TrackD.poolPts (T.targets i)).card : ℕ)) : ℝ) :=
    Real.norm_of_nonneg htgt_pool_nn
  rw [hnorm_tgt_omit, hnorm_tgt_pool] at htgt_o
  have htgt_sub : W.targets i ⊆ TrackD.poolPts (T.targets i) :=
    Finset.filter_subset _ _
  have htgt_eq : ((TrackD.poolPts (T.targets i)).card : ℝ) =
      ((W.targets i).card : ℝ) +
        ((((TrackD.poolPts (T.targets i)) \ W.targets i).card : ℕ) : ℝ) := by
    have hnat : (TrackD.poolPts (T.targets i)).card =
        (W.targets i).card + (((TrackD.poolPts (T.targets i)) \ W.targets i).card) := by
      have h := Finset.card_sdiff_add_card_eq_card htgt_sub
      linarith
    rw [hnat, Nat.cast_add]
  have htgt_omit_eq : (TrackD.poolPts (T.targets i) \ W.targets i).card =
      (TrackD.poolPts (T.targets i) \
        retainedCommonPool (T.targets i) (T.sources i ∪ T.targets i) j
          (W.equations i) (W.minor i) (W.owner i)).card := by
    rfl
  have htgt_half : (1 / 2) * (((TrackD.poolPts (T.targets i)).card : ℕ) : ℝ) ≤
      ((W.targets i).card : ℝ) := by
    have h_omit : ((((TrackD.poolPts (T.targets i)) \ W.targets i).card : ℕ) : ℝ) ≤
        (1 / 2) * ((((TrackD.poolPts (T.targets i)).card : ℕ)) : ℝ) := by
      rw [htgt_omit_eq]
      exact htgt_o
    linarith [htgt_eq]
  have htgt_final : regime.N i * Real.exp (-η * M.s i) ≤ ((W.targets i).card : ℝ) := by
    calc regime.N i * Real.exp (-η * M.s i)
        ≤ (1 / 2) * (regime.N i * Real.exp (-(η / 2) * M.s i)) := hN_exp_le
      _ ≤ (1 / 2) * ((((TrackD.poolPts (T.targets i)).card : ℕ)) : ℝ) :=
          mul_le_mul_of_nonneg_left htgt_pool (by norm_num)
      _ ≤ ((W.targets i).card : ℝ) := htgt_half
  exact ⟨hsrc_final, htgt_final⟩
theorem retained_carrier_structure_aux {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T} {j : ℕ} {τ : ℝ}
    (W : CommonPhysicalSequence T M j τ) (hj : j ≤ d) (i : ℕ) :
    AffineFamily.IsPure (W.sourceCarriers i) (d - j) ∧
    AffineFamily.IsPure (W.targetCarriers i) (d - j) ∧
    TrackD.Assignment (regime.P i) (W.sourceCarriers i) (W.sourceAssigned i) ∧
    TrackD.Assignment (regime.P i) (W.targetCarriers i) (W.targetAssigned i) ∧
    (∀ Z ∈ W.sourceCarriers i ∪ W.targetCarriers i,
      TrackD.IsFlat Z → TrackD.IsRealFlat Z) := by
  classical
  have hmem_pieces : ∀ X ∈ T.sources i ∪ T.targets i,
      X ∈ (T.partition i).pieces := by
    intro X hX
    rcases Finset.mem_union.mp hX with h | h
    · exact (T.certificate i).sources_subset h
    · exact (T.certificate i).targets_subset h
  have hpiece : ∀ X ∈ T.sources i ∪ T.targets i,
      TrackD.PieceGood (regime.P i)
        (selectionTolerance (T.precision i)) (selectionTolerance (T.precision i))
        (selectionScale (T.precision i)) X := by
    intro X hX
    exact ((T.certificate i).good.pieces_good X (hmem_pieces X hX)).1
  have hsubset : ∀ X ∈ T.sources i ∪ T.targets i, X.pts ⊆ regime.P i := by
    intro X hX
    exact (hpiece X hX).subset
  have hvanish : ∀ X ∈ T.sources i ∪ T.targets i, ∀ q ∈ X.pts, ∀ k : Fin d,
      MvPolynomial.eval (TrackD.toC q) (X.path.cut k) = 0 := by
    intro X hX q hq k
    exact (hpiece X hX).vanish q hq k
  have hproper : ∀ X ∈ T.sources i ∪ T.targets i, ∀ q ∈ X.pts,
      X.path.ProperAt (TrackD.toC q) := by
    intro X hX q hq
    exact (hpiece X hX).proper q hq
  have hsrc_pool_sub : W.sources i ⊆ TrackD.poolPts (T.sources i) :=
    Finset.filter_subset _ _
  have htgt_pool_sub : W.targets i ⊆ TrackD.poolPts (T.targets i) :=
    Finset.filter_subset _ _
  have hpool_src_sub : TrackD.poolPts (T.sources i) ⊆ regime.P i := by
    intro q hq
    obtain ⟨X, hX, hqX⟩ := Finset.mem_biUnion.mp hq
    exact hsubset X (Finset.mem_union_left _ hX) hqX
  have hpool_tgt_sub : TrackD.poolPts (T.targets i) ⊆ regime.P i := by
    intro q hq
    obtain ⟨X, hX, hqX⟩ := Finset.mem_biUnion.mp hq
    exact hsubset X (Finset.mem_union_right _ hX) hqX
  have hpure_of : ∀ (pl : Finset (TrackD.Piece d)) (S : Finset (RPoint d)),
      S ⊆ TrackD.poolPts pl → pl ⊆ T.sources i ∪ T.targets i →
      ∀ Z ∈ commonOwnerFamily S (W.owner i), Z.IsIrreducible ∧ Z.dimension = d - j := by
    intro pl S hSsub hplsub Z hZ
    simp only [commonOwnerFamily] at hZ
    obtain ⟨q, hqS, hqeq⟩ := Finset.mem_image.mp hZ
    have hqpool : q ∈ TrackD.poolPts pl := hSsub hqS
    obtain ⟨X, hX, hqX⟩ := Finset.mem_biUnion.mp hqpool
    have hXunion : X ∈ T.sources i ∪ T.targets i := hplsub hX
    obtain ⟨hcarr, hpt⟩ := W.supported i X hXunion q hqX
    have hcarrierZ : X.path.IsCarrier j Z := hqeq ▸ hcarr
    have hpointZ : TrackD.toC q ∈ Z := hqeq ▸ hpt
    have hlocal : Z ∈ X.path.localCarriers j (TrackD.toC q) :=
      ⟨hcarrierZ, hpointZ⟩
    exact TrackD.prof_partition_pure X q hqX
      (hvanish X hXunion q hqX) (hproper X hXunion q hqX) j hj Z hlocal
  have hpure_src : AffineFamily.IsPure (W.sourceCarriers i) (d - j) := by
    intro Z hZ
    have hZ : Z ∈ commonOwnerFamily (W.sources i) (W.owner i) := by
      simpa only [CommonPhysicalSequence.sourceCarriers] using hZ
    exact hpure_of (T.sources i) (W.sources i) hsrc_pool_sub
      Finset.subset_union_left Z hZ
  have hpure_tgt : AffineFamily.IsPure (W.targetCarriers i) (d - j) := by
    intro Z hZ
    have hZ : Z ∈ commonOwnerFamily (W.targets i) (W.owner i) := by
      simpa only [CommonPhysicalSequence.targetCarriers] using hZ
    exact hpure_of (T.targets i) (W.targets i) htgt_pool_sub
      Finset.subset_union_right Z hZ
  have hassign_of : ∀ (pl : Finset (TrackD.Piece d)) (S : Finset (RPoint d)),
      S ⊆ TrackD.poolPts pl → pl ⊆ T.sources i ∪ T.targets i →
      S ⊆ regime.P i →
      TrackD.Assignment (regime.P i) (commonOwnerFamily S (W.owner i))
        (commonOwnerFiber S (W.owner i)) := by
    intro pl S hSsub hplsub hSP
    refine ⟨?_, ?_, ?_⟩
    · intro Y hY q hq
      simp only [commonOwnerFiber, Finset.mem_filter] at hq
      obtain ⟨hqS, _⟩ := hq
      exact hSP hqS
    · intro Y hY q hq
      simp only [commonOwnerFiber, Finset.mem_filter] at hq
      obtain ⟨hqS, hqeq⟩ := hq
      have hqpool : q ∈ TrackD.poolPts pl := hSsub hqS
      obtain ⟨X, hX, hqX⟩ := Finset.mem_biUnion.mp hqpool
      have hXunion : X ∈ T.sources i ∪ T.targets i := hplsub hX
      obtain ⟨hcarr, hpt⟩ := W.supported i X hXunion q hqX
      have hptY : TrackD.toC q ∈ Y := hqeq ▸ hpt
      exact hptY
    · intro X hX Y hY hne
      apply Finset.disjoint_left.mpr
      intro q hq1 hq2
      simp only [commonOwnerFiber, Finset.mem_filter] at hq1 hq2
      obtain ⟨_, h1⟩ := hq1
      obtain ⟨_, h2⟩ := hq2
      exact hne (h1.symm.trans h2)
  have hSP_src : W.sources i ⊆ regime.P i :=
    hsrc_pool_sub.trans hpool_src_sub
  have hSP_tgt : W.targets i ⊆ regime.P i :=
    htgt_pool_sub.trans hpool_tgt_sub
  have hass_src : TrackD.Assignment (regime.P i) (W.sourceCarriers i)
      (W.sourceAssigned i) := by
    have h := hassign_of (T.sources i) (W.sources i) hsrc_pool_sub
      Finset.subset_union_left hSP_src
    simpa only [CommonPhysicalSequence.sourceCarriers,
      CommonPhysicalSequence.sourceAssigned] using h
  have hass_tgt : TrackD.Assignment (regime.P i) (W.targetCarriers i)
      (W.targetAssigned i) := by
    have h := hassign_of (T.targets i) (W.targets i) htgt_pool_sub
      Finset.subset_union_right hSP_tgt
    simpa only [CommonPhysicalSequence.targetCarriers,
      CommonPhysicalSequence.targetAssigned] using h
  have hreal : ∀ Z ∈ W.sourceCarriers i ∪ W.targetCarriers i,
      TrackD.IsFlat Z → TrackD.IsRealFlat Z := by
    intro Z hZ hflat
    rcases Finset.mem_union.mp hZ with hsrc | htgt
    · have hZim : Z ∈ commonOwnerFamily (W.sources i) (W.owner i) := by
        simpa only [CommonPhysicalSequence.sourceCarriers] using hsrc
      simp only [commonOwnerFamily] at hZim
      obtain ⟨q, hqS, hqeq⟩ := Finset.mem_image.mp hZim
      simp only [CommonPhysicalSequence.sources, retainedCommonPool,
        Finset.mem_filter] at hqS
      obtain ⟨_, _, hkeep⟩ := hqS
      have hkeepZ : keepRealCarrier Z := hqeq ▸ hkeep
      exact hkeepZ hflat
    · have hZim : Z ∈ commonOwnerFamily (W.targets i) (W.owner i) := by
        simpa only [CommonPhysicalSequence.targetCarriers] using htgt
      simp only [commonOwnerFamily] at hZim
      obtain ⟨q, hqS, hqeq⟩ := Finset.mem_image.mp hZim
      simp only [CommonPhysicalSequence.targets, retainedCommonPool,
        Finset.mem_filter] at hqS
      obtain ⟨_, _, hkeep⟩ := hqS
      have hkeepZ : keepRealCarrier Z := hqeq ▸ hkeep
      exact hkeepZ hflat
  exact ⟨hpure_src, hpure_tgt, hass_src, hass_tgt, hreal⟩
end
end DistinctDistances.SparseCones.MECarrierAux
end

-- DistinctDistances.TrackE.CommonCarrierInputs
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem common_owner_family_mass (S : Finset (RPoint d))
    (α : RPoint d → AffineVariety d) :
    TrackD.famMass (commonOwnerFamily S α) (commonOwnerFiber S α) = (S.card : ℝ) := by
  exact MECarrierAux.owner_family_mass_aux S α
theorem common_retained_carrier_structure {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T} {j : ℕ} {τ : ℝ}
    (W : CommonPhysicalSequence T M j τ) (hj : j ≤ d) (i : ℕ) :
    AffineFamily.IsPure (W.sourceCarriers i) (d - j) ∧
    AffineFamily.IsPure (W.targetCarriers i) (d - j) ∧
    TrackD.Assignment (regime.P i) (W.sourceCarriers i) (W.sourceAssigned i) ∧
    TrackD.Assignment (regime.P i) (W.targetCarriers i) (W.targetAssigned i) ∧
    (∀ Z ∈ W.sourceCarriers i ∪ W.targetCarriers i,
      TrackD.IsFlat Z → TrackD.IsRealFlat Z) := by
  exact MECarrierAux.retained_carrier_structure_aux W hj i
theorem common_scale_closeness (B N s ρ : ℝ) (b t : Fin d → ℝ)
    (hB : 0 < B) (hs : 0 ≤ s) (hρ : 0 ≤ ρ)
    (hb : ∑ a, b a = 0) (hBN : B ^ d = N)
    (hclose : ∀ a, |t a - b a| ≤ ρ) (j : ℕ) :
    TrackD.eScale B s t j ≤
      TrackD.eScale B s b j * Real.exp ((d : ℝ) * ρ * s) ∧
    TrackD.tailScale B s t j ≤
      (N / TrackD.eScale B s b j) * Real.exp ((d : ℝ) * ρ * s) := by
  exact MECarrierAux.scale_closeness_aux B N s ρ b t hB hs hρ hb hBN hclose j
theorem common_owner_pooled_bounds (pl : Finset (TrackD.Piece d))
    (S : Finset (RPoint d)) (α : RPoint d → AffineVariety d) (j : ℕ)
    (hS : S ⊆ TrackD.poolPts pl) (hα : TrackD.CarrierAssignment pl j α)
    (hpure : ∀ X ∈ pl, ∀ Z ∈ TrackD.pieceCarrierFamily X j, Z.IsIrreducible)
    (a v : ℝ) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hdegree : ∀ X ∈ pl,
      (∑ Z ∈ TrackD.pieceCarrierFamily X j, (Z.degree : ℝ)) ≤ a)
    (hmass : ∀ X ∈ pl, ∀ Z, X.path.IsCarrier j Z →
      (∃ q ∈ X.pts, TrackD.toC q ∈ Z) →
      ((X.pts.filter (fun q => TrackD.toC q ∈ Z)).card : ℝ) ≤ (Z.degree : ℝ) * v) :
    (∑ Z ∈ commonOwnerFamily S α, (Z.degree : ℝ)) ≤ (pl.card : ℝ) * a ∧
    ∀ Z ∈ commonOwnerFamily S α,
      ((commonOwnerFiber S α Z).card : ℝ) ≤ (pl.card : ℝ) * (Z.degree : ℝ) * v := by
  exact MECarrierAux.owner_pooled_bounds_aux pl S α j hS hα hpure a v ha hv hdegree hmass
theorem common_retained_mass_lower {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T} {j : ℕ} {τ : ℝ}
    (W : CommonPhysicalSequence T M j τ) :
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      regime.N i * Real.exp (-η * M.s i) ≤ ((W.sources i).card : ℝ) ∧
      regime.N i * Real.exp (-η * M.s i) ≤ ((W.targets i).card : ℝ) := by
  exact MECarrierAux.retained_mass_lower_aux W
theorem common_flat_budget (𝒳 : AffineFamily.Family d)
    (S : AffineVariety d → Finset (RPoint d))
    (hpure : ∀ X ∈ 𝒳, X.IsIrreducible) (e m c : ℝ)
    (he : 0 < e) (hm : 0 ≤ m) (hc : 0 ≤ c)
    (hdegree : (∑ X ∈ 𝒳, (X.degree : ℝ)) ≤ e * c)
    (hweight : ∀ X ∈ 𝒳, ((S X).card : ℝ) ≤ m * (X.degree : ℝ) / e * c) :
    ((𝒳.filter TrackD.IsFlat).card : ℝ) ≤ e * c ∧
    ∀ X ∈ 𝒳, TrackD.IsFlat X → ((S X).card : ℝ) ≤ m * e⁻¹ * c := by
  exact MECarrierAux.flat_budget_aux 𝒳 S hpure e m c he hm hc hdegree hweight
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonCarrierBudgets
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem common_piece_limiting_budgets {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T) (j : ℕ) (hj : j ≤ d) :
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ X ∈ T.sources i ∪ T.targets i,
      (∑ Z ∈ TrackD.pieceCarrierFamily X j, (Z.degree : ℝ)) ≤
        commonCarrierScale M j i * Real.exp (η * M.s i) ∧
      (∀ Z, X.path.IsCarrier j Z → (∃ q ∈ X.pts, TrackD.toC q ∈ Z) →
        ((X.pts.filter (fun q => TrackD.toC q ∈ Z)).card : ℝ) ≤
          (Z.degree : ℝ) * (regime.N i / commonCarrierScale M j i) *
            Real.exp (η * M.s i)) := by
  intro η hη
  have hd : 0 < (d : ℝ) := by exact_mod_cast (by have := regime.dimension_ge_three; omega : 0 < d)
  let γ : ℝ := η / 2
  let ρ : ℝ := η / (2 * (d : ℝ))
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨θ, hθ, hbez⟩ := TrackD.prof_budget_bezout d regime.dimension_ge_three γ hγ
  filter_upwards [M.good θ hθ 1 (by norm_num) 1 le_rfl ρ hρ,
    M.limit ρ hρ] with i hgood hclose
  intro X hX
  have hpiece : TrackD.PieceGood (regime.P i) θ 1 1 X := by
    rcases Finset.mem_union.mp hX with h | h
    · exact hgood.1.pieces X h
    · exact hgood.2.pieces X h
  have hw : X.width = M.s i := M.width i X hX
  have hs : 0 ≤ X.width := by rw [hw]; exact (M.width_pos i).le
  have hscale := common_scale_closeness (regime.B i) (regime.N i) (M.s i) ρ
    M.b X.path.time (regime.B_pos i) (M.width_pos i).le hρ.le M.sum_zero
    (regime_B_pow_dimension regime i) (hclose X hX) j
  have hscale' :
      TrackD.eScale (TrackD.cfgB (regime.P i)) X.width X.path.time j ≤
        commonCarrierScale M j i * Real.exp ((d : ℝ) * ρ * M.s i) ∧
      TrackD.tailScale (TrackD.cfgB (regime.P i)) X.width X.path.time j ≤
        (regime.N i / commonCarrierScale M j i) *
          Real.exp ((d : ℝ) * ρ * M.s i) := by
    simpa only [hw, TrackD.cfgB, Regime.B, Regime.N, commonCarrierScale] using hscale
  have hexp : Real.exp ((d : ℝ) * ρ * M.s i) * Real.exp (γ * X.width) =
      Real.exp (η * M.s i) := by
    rw [hw, ← Real.exp_add]
    congr 1
    dsimp [ρ, γ]
    field_simp [hd.ne']
    ring
  have hfamily : ∀ Z ∈ TrackD.pieceCarrierFamily X j,
      X.path.IsCarrier j Z ∧ ∃ q ∈ X.pts, TrackD.toC q ∈ Z :=
    fun Z hZ => (TrackD.mem_pieceCarrierFamily X j Z).mp hZ
  have hbudget := hbez (regime.P i) X 1 1 hpiece hs j hj
    (TrackD.pieceCarrierFamily X j) hfamily
  constructor
  · calc
      (∑ Z ∈ TrackD.pieceCarrierFamily X j, (Z.degree : ℝ)) ≤
          TrackD.eScale (TrackD.cfgB (regime.P i)) X.width X.path.time j *
            Real.exp (γ * X.width) := hbudget.1
      _ ≤ (commonCarrierScale M j i * Real.exp ((d : ℝ) * ρ * M.s i)) *
          Real.exp (γ * X.width) :=
        mul_le_mul_of_nonneg_right hscale'.1 (Real.exp_pos _).le
      _ = commonCarrierScale M j i * Real.exp (η * M.s i) := by
        rw [mul_assoc, hexp]
  · intro Z hZ hpoint
    have hsingle : ∀ W ∈ ({Z} : Finset (AffineVariety d)),
        X.path.IsCarrier j W ∧ ∃ q ∈ X.pts, TrackD.toC q ∈ W := by
      intro W hW
      simpa only [Finset.mem_singleton.mp hW] using And.intro hZ hpoint
    have hcap := (hbez (regime.P i) X 1 1 hpiece hs j hj {Z} hsingle).2
    simp only [Finset.sum_singleton, Finset.mem_singleton, exists_eq_left] at hcap
    obtain ⟨q, hq, hqZ⟩ := hpoint
    have hZi := (TrackD.prof_partition_pure X q hq (hpiece.vanish q hq)
      (hpiece.proper q hq) j hj Z ⟨hZ, hqZ⟩).1
    have hdeg : 0 ≤ (Z.degree : ℝ) := by
      exact_mod_cast (show (0 : ℚ) ≤ Z.degree from
        (by norm_num : (0 : ℚ) ≤ 1).trans (AffineVariety.one_le_degree Z hZi.ne_top))
    calc
      ((X.pts.filter (fun q => TrackD.toC q ∈ Z)).card : ℝ) ≤
          (Z.degree : ℝ) * TrackD.tailScale (TrackD.cfgB (regime.P i))
            X.width X.path.time j * Real.exp (γ * X.width) := hcap
      _ ≤ (Z.degree : ℝ) * ((regime.N i / commonCarrierScale M j i) *
          Real.exp ((d : ℝ) * ρ * M.s i)) * Real.exp (γ * X.width) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale'.2 hdeg)
          (Real.exp_pos _).le
      _ = (Z.degree : ℝ) * (regime.N i / commonCarrierScale M j i) *
          Real.exp (η * M.s i) := by rw [mul_assoc, mul_assoc, hexp]; ring
theorem selected_common_carrier_budgets {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T} {j : ℕ} {τ : ℝ}
    (W : CommonPhysicalSequence T M j τ) (hj : j ≤ d) :
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, CommonCarrierBudgets W i η := by
  intro η hη
  let γ : ℝ := η / 4
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have he (i : ℕ) : 0 < commonCarrierScale M j i := by
    unfold commonCarrierScale TrackD.eScale TrackD.cutScale TrackD.testDeg
    exact Finset.prod_pos fun _ _ => mul_pos (regime.B_pos i) (Real.exp_pos _)
  filter_upwards [common_piece_limiting_budgets M j hj γ hγ,
    M.good γ hγ 1 (by norm_num) 1 le_rfl 1 (by norm_num),
    common_retained_mass_lower W γ hγ] with i hpiece hgood hmass
  have hstructure := common_retained_carrier_structure W hj i
  have hone (pl : Finset (TrackD.Piece d)) (S : Finset (RPoint d))
      (hsub : pl ⊆ T.sources i ∪ T.targets i)
      (hS : S ⊆ TrackD.poolPts pl)
      (hcount : (pl.card : ℝ) ≤ Real.exp (γ * M.s i))
      (hSsize : regime.N i * Real.exp (-γ * M.s i) ≤ (S.card : ℝ))
      (hpureS : AffineFamily.IsPure (commonOwnerFamily S (W.owner i)) (d - j)) :
      (∑ Z ∈ commonOwnerFamily S (W.owner i), (Z.degree : ℝ)) ≤
        commonCarrierScale M j i * Real.exp (η * M.s i) ∧
      ∀ Z ∈ commonOwnerFamily S (W.owner i),
        ((commonOwnerFiber S (W.owner i) Z).card : ℝ) ≤
          (S.card : ℝ) * (Z.degree : ℝ) / commonCarrierScale M j i *
            Real.exp (η * M.s i) := by
    have hei : 0 < commonCarrierScale M j i := he i
    have hα : TrackD.CarrierAssignment pl j (W.owner i) := by
      intro X hX q hq
      exact W.supported i X (hsub hX) q hq
    have hpure : ∀ X ∈ pl, ∀ Z ∈ TrackD.pieceCarrierFamily X j, Z.IsIrreducible := by
      intro X hX Z hZ
      have hXpart : X ∈ (T.partition i).pieces := by
        rcases Finset.mem_union.mp (hsub hX) with h | h
        · exact (T.certificate i).sources_subset h
        · exact (T.certificate i).targets_subset h
      have hXgood := ((T.certificate i).good.pieces_good X hXpart).1
      obtain ⟨hc, q, hq, hqZ⟩ := (TrackD.mem_pieceCarrierFamily X j Z).mp hZ
      exact (TrackD.prof_partition_pure X q hq (hXgood.vanish q hq)
        (hXgood.proper q hq) j hj Z ⟨hc, hqZ⟩).1
    have hpool := common_owner_pooled_bounds pl S (W.owner i) j hS hα hpure
      (commonCarrierScale M j i * Real.exp (γ * M.s i))
      ((regime.N i / commonCarrierScale M j i) * Real.exp (γ * M.s i))
      (mul_nonneg hei.le (Real.exp_pos _).le)
      (mul_nonneg (div_nonneg (regime.N_pos i).le hei.le) (Real.exp_pos _).le)
      (fun X hX => (hpiece X (hsub hX)).1)
      (fun X hX Z hZ hpoint => by
        simpa only [mul_assoc] using (hpiece X (hsub hX)).2 Z hZ hpoint)
    have h2γ : Real.exp (γ * M.s i) * Real.exp (γ * M.s i) =
        Real.exp ((2 * γ) * M.s i) := by rw [← Real.exp_add]; congr 1; ring
    have h3γ : Real.exp (γ * M.s i) * Real.exp ((2 * γ) * M.s i) =
        Real.exp ((3 * γ) * M.s i) := by rw [← Real.exp_add]; congr 1; ring
    have h2le : Real.exp ((2 * γ) * M.s i) ≤ Real.exp (η * M.s i) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ (M.width_pos i).le
      dsimp [γ]
      linarith
    have h3le : Real.exp ((3 * γ) * M.s i) ≤ Real.exp (η * M.s i) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ (M.width_pos i).le
      dsimp [γ]
      linarith
    have hN : regime.N i ≤ (S.card : ℝ) * Real.exp (γ * M.s i) := by
      have h := mul_le_mul_of_nonneg_right hSsize (Real.exp_pos (γ * M.s i)).le
      have hexp : Real.exp (-γ * M.s i) * Real.exp (γ * M.s i) = 1 := by
        rw [← Real.exp_add]
        have hz : -γ * M.s i + γ * M.s i = 0 := by ring
        rw [hz, Real.exp_zero]
      simpa only [mul_assoc, hexp, mul_one] using h
    constructor
    · calc
        _ ≤ (pl.card : ℝ) * (commonCarrierScale M j i * Real.exp (γ * M.s i)) := hpool.1
        _ ≤ Real.exp (γ * M.s i) *
            (commonCarrierScale M j i * Real.exp (γ * M.s i)) :=
          mul_le_mul_of_nonneg_right hcount (by positivity)
        _ = commonCarrierScale M j i * Real.exp ((2 * γ) * M.s i) := by
          rw [← h2γ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2le (he i).le
    · intro Z hZ
      have hdeg : 0 ≤ (Z.degree : ℝ) := by
        exact_mod_cast (show (0 : ℚ) ≤ Z.degree from
          (by norm_num : (0 : ℚ) ≤ 1).trans
            (AffineVariety.one_le_degree Z (hpureS Z hZ).1.ne_top))
      calc
        _ ≤ (pl.card : ℝ) * (Z.degree : ℝ) *
            ((regime.N i / commonCarrierScale M j i) * Real.exp (γ * M.s i)) := hpool.2 Z hZ
        _ ≤ Real.exp (γ * M.s i) * (Z.degree : ℝ) *
            ((regime.N i / commonCarrierScale M j i) * Real.exp (γ * M.s i)) := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_right hcount hdeg
          · exact mul_nonneg (div_nonneg (regime.N_pos i).le hei.le) (Real.exp_pos _).le
        _ = (Z.degree : ℝ) / commonCarrierScale M j i * regime.N i *
            Real.exp ((2 * γ) * M.s i) := by
          rw [← h2γ]; ring
        _ ≤ (Z.degree : ℝ) / commonCarrierScale M j i *
            ((S.card : ℝ) * Real.exp (γ * M.s i)) * Real.exp ((2 * γ) * M.s i) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hN (div_nonneg hdeg (he i).le)) (Real.exp_pos _).le
        _ = (S.card : ℝ) * (Z.degree : ℝ) / commonCarrierScale M j i *
            Real.exp ((3 * γ) * M.s i) := by
          rw [← h3γ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3le (by positivity)
  have hs : W.sources i ⊆ TrackD.poolPts (T.sources i) := by
    exact Finset.filter_subset _ _
  have ht : W.targets i ⊆ TrackD.poolPts (T.targets i) := by
    exact Finset.filter_subset _ _
  have hsource := hone (T.sources i) (W.sources i) Finset.subset_union_left
    hs hgood.1.count hmass.1 hstructure.1
  have htarget := hone (T.targets i) (W.targets i) Finset.subset_union_right
    ht hgood.2.count hmass.2 hstructure.2.1
  exact ⟨hsource.1, htarget.1, hsource.2, htarget.2⟩
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonProductLists
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
def commonDiscardedProductMass {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T} {j : ℕ} {τ : ℝ}
    (W : CommonPhysicalSequence T M j τ)
    (L : AffineVariety d → AffineFamily.Family d) (i : ℕ) : ℝ :=
  ∑ X ∈ W.sourceCarriers i, ∑ Y ∈ W.targetCarriers i \ L X,
    ((W.sourceAssigned i X).card : ℝ) * (W.targetAssigned i Y).card
def CommonDepthCertificate {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T} {j : ℕ} {τ : ℝ}
    (W : CommonPhysicalSequence T M j τ) (ε : ℝ) (i : ℕ) (δ : ℝ)
    (L : AffineVariety d → AffineFamily.Family d) : Prop :=
  (∀ X ∈ W.sourceCarriers i, L X ⊆ W.targetCarriers i) ∧
  commonDiscardedProductMass W L i ≤
    δ * ((W.sources i).card : ℝ) * (W.targets i).card ∧
  ∀ X ∈ W.sourceCarriers i, ∀ Y ∈ L X,
    TrackD.ForGeneralPair X Y (fun x y =>
      y - x ∉ X.tangentSpace x ∧ y - x ∉ Y.tangentSpace y ∧
      (TrackD.movingRoots (L X) x y).Finite ∧
      ((TrackD.movingRoots (L X) x y).ncard : ℝ) ≤ Real.exp (ε * M.s i))
structure CommonProductLists {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T} {j : ℕ} {τ : ℝ}
    (W : CommonPhysicalSequence T M j τ) (ε : ℝ) where
  lists : ℕ → AffineVariety d → AffineFamily.Family d
  subset : ∀ i, ∀ X ∈ W.sourceCarriers i, lists i X ⊆ W.targetCarriers i
  loss : Framework.LittleO (fun i => commonDiscardedProductMass W (lists i) i)
    (fun i => ((W.sources i).card : ℝ) * (W.targets i).card)
  geometry : ∀ᶠ i in atTop, ∀ X ∈ W.sourceCarriers i, ∀ Y ∈ lists i X,
    TrackD.ForGeneralPair X Y (fun x y =>
      y - x ∉ X.tangentSpace x ∧ y - x ∉ Y.tangentSpace y ∧
      (TrackD.movingRoots (lists i X) x y).Finite ∧
      ((TrackD.movingRoots (lists i X) x y).ncard : ℝ) ≤ Real.exp (ε * M.s i))
theorem common_fixed_error_lists {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T} {j : ℕ} {τ : ℝ}
    (W : CommonPhysicalSequence T M j τ) (hj : j < d) (hk : d - j + 1 < d)
    (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ L : AffineVariety d → AffineFamily.Family d,
      CommonDepthCertificate W ε i δ L := by
  have hdim : 1 ≤ d - j := by omega
  have hkd : d - j < d := by omega
  obtain ⟨η, hη, w₀, hgeo⟩ := TrackD.geo_generic_depth d regime.dimension_ge_three
    (1 / 3) (by norm_num) ε hε δ hδ
  filter_upwards [selected_common_carrier_budgets W hj.le η hη,
    common_retained_mass_lower W η hη, wide_regime_flat_cap regime,
    M.width_grows.eventually_ge_atTop w₀] with i hbudgets hmass hcap hwidth
  have hstructure := common_retained_carrier_structure W hj.le i
  rcases hstructure with ⟨hsource, htarget, hsourceAssign, htargetAssign, hreal⟩
  have he : 0 < commonCarrierScale M j i := by
    unfold commonCarrierScale TrackD.eScale TrackD.cutScale TrackD.testDeg
    exact Finset.prod_pos fun _ _ => mul_pos (regime.B_pos i) (Real.exp_pos _)
  have hsourceMass : TrackD.famMass (W.sourceCarriers i) (W.sourceAssigned i) =
      ((W.sources i).card : ℝ) := common_owner_family_mass _ _
  have htargetMass : TrackD.famMass (W.targetCarriers i) (W.targetAssigned i) =
      ((W.targets i).card : ℝ) := common_owner_family_mass _ _
  have hflatS := common_flat_budget (W.sourceCarriers i) (W.sourceAssigned i)
    (fun X hX => (hsource X hX).1) (commonCarrierScale M j i)
    ((W.sources i).card : ℝ) (Real.exp (η * M.s i)) he (Nat.cast_nonneg _)
    (Real.exp_pos _).le hbudgets.1 hbudgets.2.2.1
  have hflatT := common_flat_budget (W.targetCarriers i) (W.targetAssigned i)
    (fun Y hY => (htarget Y hY).1) (commonCarrierScale M j i)
    ((W.targets i).card : ℝ) (Real.exp (η * M.s i)) he (Nat.cast_nonneg _)
    (Real.exp_pos _).le hbudgets.2.1 hbudgets.2.2.2
  have hB : TrackD.cfgB (regime.P i) = regime.B i := rfl
  have hN : TrackD.cfgN (regime.P i) = regime.N i := rfl
  obtain ⟨L, hsub, hloss, hgeometry⟩ := hgeo (regime.P i) (M.s i)
    (commonCarrierScale M j i) hwidth (by rw [hB]; exact common_pool_width_le_logB M i)
    he hcap (d - j) (d - j) le_rfl hdim hkd hk
    (W.sourceCarriers i) (W.targetCarriers i) (W.sourceAssigned i) (W.targetAssigned i)
    hsource htarget hsourceAssign htargetAssign hreal
    (by simpa only [hN, hsourceMass] using hmass.1)
    (by simpa only [hN, htargetMass] using hmass.2)
    (by
      intro _
      rw [hsourceMass, htargetMass]
      exact ⟨hflatS.1, hflatT.1, hflatS.2, hflatT.2⟩)
  refine ⟨L, hsub, ?_, hgeometry⟩
  simpa only [commonDiscardedProductMass, hsourceMass, htargetMass] using hloss
theorem selected_common_product_lists {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T} {j : ℕ} {τ : ℝ}
    (W : CommonPhysicalSequence T M j τ) (hj : j < d) (hk : d - j + 1 < d)
    (ε : ℝ) (hε : 0 < ε) : Nonempty (CommonProductLists W ε) := by
  let Q : ℕ → ℕ → Prop := fun n i =>
    ∃ L : AffineVariety d → AffineFamily.Family d,
      CommonDepthCertificate W ε i (selectionTolerance n) L
  have hQ (n : ℕ) : ∀ᶠ i in atTop, Q n i :=
    common_fixed_error_lists W hj hk ε hε (selectionTolerance n)
      (by unfold selectionTolerance; positivity)
  obtain ⟨a, _, hagrows, hdiag⟩ := Framework.exists_slow_diagonal Q hQ
  have hchosen : ∀ᶠ i in atTop, Q (a i) i := hdiag.mono fun i hi => hi (a i) le_rfl
  let L : ℕ → AffineVariety d → AffineFamily.Family d := fun i =>
    if hi : Q (a i) i then Classical.choose hi else fun _ => ∅
  have hcertificate : ∀ᶠ i in atTop,
      CommonDepthCertificate W ε i (selectionTolerance (a i)) (L i) := by
    filter_upwards [hchosen] with i hi
    simpa only [L, dif_pos hi] using Classical.choose_spec hi
  have hsub : ∀ i, ∀ X ∈ W.sourceCarriers i, L i X ⊆ W.targetCarriers i := by
    intro i X hX
    by_cases hi : Q (a i) i
    · simpa only [L, dif_pos hi] using (Classical.choose_spec hi).1 X hX
    · simp only [L, dif_neg hi]
      exact Finset.empty_subset _
  have htolerance := selection_tolerance_tendsto_zero a hagrows
  have hloss : Framework.LittleO (fun i => commonDiscardedProductMass W (L i) i)
      (fun i => ((W.sources i).card : ℝ) * (W.targets i).card) := by
    apply Asymptotics.IsLittleO.of_bound
    intro c hc
    filter_upwards [hcertificate, htolerance.eventually (Iio_mem_nhds hc)] with i hi hci
    have hnonneg : 0 ≤ commonDiscardedProductMass W (L i) i := by
      unfold commonDiscardedProductMass
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    exact hi.2.1.trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hci.le
        (mul_nonneg (Nat.cast_nonneg (W.sources i).card)
          (Nat.cast_nonneg (W.targets i).card)))
  exact ⟨{
    lists := L
    subset := hsub
    loss := hloss
    geometry := hcertificate.mono fun i hi => hi.2.2 }⟩
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonImageMassData
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
variable {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    {M : CommonPoolProfile T} {j : ℕ} {τ ε : ℝ}
def commonChartTargets (W : CommonPhysicalSequence T M j τ)
    (L : CommonProductLists W ε) (i : ℕ) (i₀ : Fin d)
    (X : AffineVariety d) : AffineFamily.Family d :=
  (L.lists i X).filter (fun Y => ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0)
def commonChartImages (W : CommonPhysicalSequence T M j τ)
    (L : CommonProductLists W ε) (i : ℕ) (i₀ : Fin d) :
    AffineFamily.Family (d + d) :=
  (W.sourceCarriers i).biUnion (fun X =>
    (commonChartTargets W L i i₀ X).image (commonProductImage i₀ X))
def commonChartImageMass (W : CommonPhysicalSequence T M j τ)
    (L : CommonProductLists W ε) (i : ℕ) (i₀ : Fin d)
    (J : AffineFamily.Family (d + d)) : ℝ :=
  ∑ X ∈ W.sourceCarriers i,
    ∑ Y ∈ (commonChartTargets W L i i₀ X).filter
      (fun Y => commonProductImage i₀ X Y ∈ J),
      ((W.sourceAssigned i X).card : ℝ) * (W.targetAssigned i Y).card
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonImageMassInputs
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
variable {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    {M : CommonPoolProfile T} {j : ℕ} {τ ε : ℝ}
theorem mem_common_chart_targets (W : CommonPhysicalSequence T M j τ)
    (L : CommonProductLists W ε) (i : ℕ) (i₀ : Fin d) (X Y : AffineVariety d) :
    Y ∈ commonChartTargets W L i i₀ X ↔
      Y ∈ L.lists i X ∧ ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0 := by
  unfold commonChartTargets
  exact Finset.mem_filter
theorem common_chart_images_pure (W : CommonPhysicalSequence T M j τ)
    (hj : j ≤ d) (L : CommonProductLists W ε) (i : ℕ) (i₀ : Fin d)
    (htrans : ∀ X ∈ W.sourceCarriers i, ∀ Y ∈ L.lists i X,
      TrackD.ForGeneralPair X Y (fun x y => y - x ∉ Y.tangentSpace y)) :
    AffineFamily.IsPure (commonChartImages W L i i₀) (2 * (d - j)) := by
  classical
  intro V hV
  have hstructure := common_retained_carrier_structure W hj i
  obtain ⟨hsource, htarget, _, _, _⟩ := hstructure
  simp only [commonChartImages, Finset.mem_biUnion] at hV
  obtain ⟨X, hXS, hXV⟩ := hV
  obtain ⟨Y, hYX, hYXV⟩ := Finset.mem_image.mp hXV
  have hYmem := (mem_common_chart_targets W L i i₀ X Y).mp hYX
  obtain ⟨hYlist, x, hxX, y, hyY, hne⟩ := hYmem
  have hXpure := hsource X hXS
  have hYcarrier : Y ∈ W.targetCarriers i := L.subset i X hXS hYlist
  have hYpure := htarget Y hYcarrier
  have htransXY := htrans X hXS Y hYlist
  obtain ⟨hVirr, hVdim⟩ :=
    common_product_image_geometry i₀ X Y hXpure.1 hYpure.1 ⟨x, hxX, y, hyY, hne⟩ htransXY
  subst hYXV
  refine ⟨hVirr, ?_⟩
  rw [hVdim, hXpure.2, hYpure.2]
  omega
theorem common_chart_mass_from_carrier_caps (W : CommonPhysicalSequence T M j τ)
    (L : CommonProductLists W ε) (i : ℕ) (i₀ : Fin d) (η : ℝ)
    (he : 0 < commonCarrierScale M j i) (hbudgets : CommonCarrierBudgets W i η)
    (J : AffineFamily.Family (d + d)) :
    commonChartImageMass W L i i₀ J ≤
      (((W.sources i).card : ℝ) * (W.targets i).card /
        (commonCarrierScale M j i) ^ 2) * Real.exp ((2 * η) * M.s i) *
      (∑ X ∈ W.sourceCarriers i, (X.degree : ℝ) *
        (∑ Y ∈ (commonChartTargets W L i i₀ X).filter
          (fun Y => commonProductImage i₀ X Y ∈ J), (Y.degree : ℝ))) := by
  classical
  have hene : commonCarrierScale M j i ≠ 0 := ne_of_gt he
  have hexp : Real.exp (η * M.s i) * Real.exp (η * M.s i) =
      Real.exp ((2 * η) * M.s i) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hXY : ∀ X ∈ W.sourceCarriers i,
      ∀ Y ∈ (commonChartTargets W L i i₀ X).filter
        (fun Y => commonProductImage i₀ X Y ∈ J),
      ((W.sourceAssigned i X).card : ℝ) * ((W.targetAssigned i Y).card : ℝ) ≤
        ((((W.sources i).card : ℝ) * (W.targets i).card /
          (commonCarrierScale M j i) ^ 2) * Real.exp ((2 * η) * M.s i)) *
        (X.degree : ℝ) * (Y.degree : ℝ) := by
    intro X hX Y hY
    have hYCT : Y ∈ commonChartTargets W L i i₀ X :=
      (Finset.mem_filter.mp hY).1
    have hYlist : Y ∈ L.lists i X :=
      ((mem_common_chart_targets W L i i₀ X Y).mp hYCT).1
    have hYcarrier : Y ∈ W.targetCarriers i := L.subset i X hX hYlist
    have hSX := hbudgets.2.2.1 X hX
    have hTY := hbudgets.2.2.2 Y hYcarrier
    have ha0 : (0 : ℝ) ≤ ((W.sourceAssigned i X).card : ℝ) := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ ((W.targetAssigned i Y).card : ℝ) := Nat.cast_nonneg _
    have haR0 : (0 : ℝ) ≤ ((W.sources i).card : ℝ) * (X.degree : ℝ) /
        commonCarrierScale M j i * Real.exp (η * M.s i) :=
      le_trans ha0 hSX
    have hmul := mul_le_mul hSX hTY hb0 haR0
    refine hmul.trans ?_
    have heq : (((W.sources i).card : ℝ) * (X.degree : ℝ) /
          commonCarrierScale M j i * Real.exp (η * M.s i)) *
        (((W.targets i).card : ℝ) * (Y.degree : ℝ) /
          commonCarrierScale M j i * Real.exp (η * M.s i)) =
        ((((W.sources i).card : ℝ) * (W.targets i).card /
          (commonCarrierScale M j i) ^ 2) * Real.exp ((2 * η) * M.s i)) *
        (X.degree : ℝ) * (Y.degree : ℝ) := by
      have h1 : (((W.sources i).card : ℝ) * (X.degree : ℝ) /
            commonCarrierScale M j i * Real.exp (η * M.s i)) *
          (((W.targets i).card : ℝ) * (Y.degree : ℝ) /
            commonCarrierScale M j i * Real.exp (η * M.s i)) =
          (((W.sources i).card : ℝ) * (W.targets i).card /
            (commonCarrierScale M j i) ^ 2) *
          ((X.degree : ℝ) * (Y.degree : ℝ)) *
          (Real.exp (η * M.s i) * Real.exp (η * M.s i)) := by
        field_simp
      rw [h1, hexp]
      ring
    exact heq.le
  have hle : (∑ X ∈ W.sourceCarriers i, ∑ Y ∈ (commonChartTargets W L i i₀ X).filter
        (fun Y => commonProductImage i₀ X Y ∈ J),
        ((W.sourceAssigned i X).card : ℝ) * ((W.targetAssigned i Y).card : ℝ)) ≤
      (∑ X ∈ W.sourceCarriers i, ∑ Y ∈ (commonChartTargets W L i i₀ X).filter
        (fun Y => commonProductImage i₀ X Y ∈ J),
        ((((W.sources i).card : ℝ) * (W.targets i).card /
          (commonCarrierScale M j i) ^ 2) * Real.exp ((2 * η) * M.s i)) *
        (X.degree : ℝ) * (Y.degree : ℝ)) := by
    apply Finset.sum_le_sum
    intro X hX
    apply Finset.sum_le_sum
    intro Y hY
    exact hXY X hX Y hY
  have heq : (∑ X ∈ W.sourceCarriers i, ∑ Y ∈ (commonChartTargets W L i i₀ X).filter
        (fun Y => commonProductImage i₀ X Y ∈ J),
        ((((W.sources i).card : ℝ) * (W.targets i).card /
          (commonCarrierScale M j i) ^ 2) * Real.exp ((2 * η) * M.s i)) *
        (X.degree : ℝ) * (Y.degree : ℝ)) =
      ((((W.sources i).card : ℝ) * (W.targets i).card /
        (commonCarrierScale M j i) ^ 2) * Real.exp ((2 * η) * M.s i)) *
      (∑ X ∈ W.sourceCarriers i, (X.degree : ℝ) *
        (∑ Y ∈ (commonChartTargets W L i i₀ X).filter
          (fun Y => commonProductImage i₀ X Y ∈ J), (Y.degree : ℝ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro X _
    have hXeq : ((((W.sources i).card : ℝ) * (W.targets i).card /
          (commonCarrierScale M j i) ^ 2) * Real.exp ((2 * η) * M.s i)) *
        ((X.degree : ℝ) *
        (∑ Y ∈ (commonChartTargets W L i i₀ X).filter
          (fun Y => commonProductImage i₀ X Y ∈ J), (Y.degree : ℝ))) =
        ∑ Y ∈ (commonChartTargets W L i i₀ X).filter
          (fun Y => commonProductImage i₀ X Y ∈ J),
        ((((W.sources i).card : ℝ) * (W.targets i).card /
          (commonCarrierScale M j i) ^ 2) * Real.exp ((2 * η) * M.s i)) *
        (X.degree : ℝ) * (Y.degree : ℝ) := by
      have hfactor : ((((W.sources i).card : ℝ) * (W.targets i).card /
            (commonCarrierScale M j i) ^ 2) * Real.exp ((2 * η) * M.s i)) *
          ((X.degree : ℝ) *
          (∑ Y ∈ (commonChartTargets W L i i₀ X).filter
            (fun Y => commonProductImage i₀ X Y ∈ J), (Y.degree : ℝ))) =
          ((((W.sources i).card : ℝ) * (W.targets i).card /
            (commonCarrierScale M j i) ^ 2) * Real.exp ((2 * η) * M.s i) *
          (X.degree : ℝ)) *
          (∑ Y ∈ (commonChartTargets W L i i₀ X).filter
            (fun Y => commonProductImage i₀ X Y ∈ J), (Y.degree : ℝ)) := by
        ring
      rw [hfactor, Finset.mul_sum]
    rw [hXeq]
  simpa only [commonChartImageMass] using hle.trans heq.le
theorem common_two_exp_absorb (ε s : ℝ) (hε : 0 < ε)
    (hs : 4 * Real.log 2 / ε ≤ s) :
    2 * Real.exp ((3 * ε / 4) * s) ≤ Real.exp (ε * s) := by
  have hε4 : (0 : ℝ) < ε / 4 := by positivity
  have hlog : Real.log 2 ≤ (ε / 4) * s := by
    have hmul := mul_le_mul_of_nonneg_right hs hε4.le
    have heq : (4 * Real.log 2 / ε) * (ε / 4) = Real.log 2 := by
      field_simp
    have heq2 : s * (ε / 4) = (ε / 4) * s := by ring
    rw [heq, heq2] at hmul
    exact hmul
  have h2le : (2 : ℝ) ≤ Real.exp ((ε / 4) * s) := by
    have h := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  calc 2 * Real.exp ((3 * ε / 4) * s)
      ≤ Real.exp ((ε / 4) * s) * Real.exp ((3 * ε / 4) * s) :=
        mul_le_mul_of_nonneg_right h2le (Real.exp_pos _).le
    _ = Real.exp (ε * s) := by
        rw [← Real.exp_add]
        congr 1
        ring
theorem common_chart_graph_card_le_image_mass (W : CommonPhysicalSequence T M j τ)
    (hj : j ≤ d) (L : CommonProductLists W ε) (i : ℕ) (i₀ : Fin d)
    (Γ : Finset (RPoint d × RPoint d)) (hΓ : Γ ⊆ W.sources i ×ˢ W.targets i)
    (hlist : ∀ pq ∈ Γ, W.owner i pq.2 ∈ L.lists i (W.owner i pq.1))
    (hchart : ∀ pq ∈ Γ, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0)
    (J : AffineFamily.Family (d + d)) :
    ((Γ.filter (fun pq =>
      commonProductImage i₀ (W.owner i pq.1) (W.owner i pq.2) ∈ J)).card : ℝ) ≤
      commonChartImageMass W L i i₀ J := by
  classical
  have hmem : ∀ pq ∈ Γ, pq.1 ∈ W.sources i ∧ pq.2 ∈ W.targets i := by
    intro pq hpq
    have h := hΓ hpq
    rwa [Finset.mem_product] at h
  have htoC_source : ∀ q ∈ W.sources i, TrackD.toC q ∈ W.owner i q := by
    intro q hq
    have hpool : q ∈ TrackD.poolPts (T.sources i) := (Finset.mem_filter.mp hq).1
    obtain ⟨P, hP, hqP⟩ := Finset.mem_biUnion.mp hpool
    have hPunion : P ∈ T.sources i ∪ T.targets i :=
      Finset.mem_union.mpr (Or.inl hP)
    exact ((W.supported i P hPunion q hqP).2)
  have htoC_target : ∀ q ∈ W.targets i, TrackD.toC q ∈ W.owner i q := by
    intro q hq
    have hpool : q ∈ TrackD.poolPts (T.targets i) := (Finset.mem_filter.mp hq).1
    obtain ⟨P, hP, hqP⟩ := Finset.mem_biUnion.mp hpool
    have hPunion : P ∈ T.sources i ∪ T.targets i :=
      Finset.mem_union.mpr (Or.inr hP)
    exact ((W.supported i P hPunion q hqP).2)
  have howner_source : ∀ pq ∈ Γ, W.owner i pq.1 ∈ W.sourceCarriers i := by
    intro pq hpq
    show W.owner i pq.1 ∈ commonOwnerFamily (W.sources i) (W.owner i)
    exact Finset.mem_image.mpr ⟨pq.1, (hmem pq hpq).1, rfl⟩
  have hYchart : ∀ pq ∈ Γ,
      W.owner i pq.2 ∈ commonChartTargets W L i i₀ (W.owner i pq.1) := by
    intro pq hpq
    rw [mem_common_chart_targets]
    refine ⟨hlist pq hpq, TrackD.toC pq.1, htoC_source _ (hmem pq hpq).1,
      TrackD.toC pq.2, htoC_target _ (hmem pq hpq).2, hchart pq hpq⟩
  set Γ' : Finset (RPoint d × RPoint d) :=
    Γ.filter (fun pq => commonProductImage i₀ (W.owner i pq.1) (W.owner i pq.2) ∈ J)
    with hΓ'def
  have hΓ'sub : Γ' ⊆ Γ := Finset.filter_subset _ _
  have hmem' : ∀ pq ∈ Γ', pq.1 ∈ W.sources i ∧ pq.2 ∈ W.targets i := by
    intro pq hpq
    exact hmem pq (hΓ'sub hpq)
  have hJmem : ∀ pq ∈ Γ',
      commonProductImage i₀ (W.owner i pq.1) (W.owner i pq.2) ∈ J := by
    intro pq hpq
    exact (Finset.mem_filter.mp hpq).2
  set HX : AffineVariety d → Finset (RPoint d × RPoint d) :=
    fun X => Γ'.filter (fun pq => W.owner i pq.1 = X) with hHXdef
  have hXmem : ∀ pq ∈ Γ', W.owner i pq.1 ∈ W.sourceCarriers i := by
    intro pq hpq
    exact howner_source pq (hΓ'sub hpq)
  have hΓ'eq : Γ' = (W.sourceCarriers i).biUnion (fun X => HX X) := by
    ext pq
    constructor
    · intro hpq
      have hpqΓ : pq ∈ Γ := hΓ'sub hpq
      have hXS : W.owner i pq.1 ∈ W.sourceCarriers i := howner_source pq hpqΓ
      rw [Finset.mem_biUnion]
      exact ⟨W.owner i pq.1, hXS, Finset.mem_filter.mpr ⟨hpq, rfl⟩⟩
    · intro hpq
      rw [Finset.mem_biUnion] at hpq
      obtain ⟨X, _, hpqHX⟩ := hpq
      exact (Finset.mem_filter.mp hpqHX).1
  have hdisjX : Set.PairwiseDisjoint (↑(W.sourceCarriers i) : Set (AffineVariety d))
      (fun X => HX X) := by
    intro X _ X' _ hne
    show Disjoint (HX X) (HX X')
    rw [Finset.disjoint_left]
    intro pq hpq hpq'
    have h1 : W.owner i pq.1 = X := (Finset.mem_filter.mp hpq).2
    have h2 : W.owner i pq.1 = X' := (Finset.mem_filter.mp hpq').2
    exact hne (h1.symm.trans h2)
  have hYmemTX : ∀ X : AffineVariety d, ∀ pq ∈ HX X,
      W.owner i pq.2 ∈ (commonChartTargets W L i i₀ X).filter
        (fun Y => commonProductImage i₀ X Y ∈ J) := by
    intro X pq hpq
    have hpqΓ' : pq ∈ Γ' := (Finset.mem_filter.mp hpq).1
    have hpqΓ : pq ∈ Γ := hΓ'sub hpqΓ'
    have hXeq : W.owner i pq.1 = X := (Finset.mem_filter.mp hpq).2
    have hchartmem : W.owner i pq.2 ∈ commonChartTargets W L i i₀ (W.owner i pq.1) :=
      hYchart pq hpqΓ
    rw [hXeq] at hchartmem
    have hJX : commonProductImage i₀ X (W.owner i pq.2) ∈ J := by
      have hJ := hJmem pq hpqΓ'
      rw [hXeq] at hJ
      exact hJ
    exact Finset.mem_filter.mpr ⟨hchartmem, hJX⟩
  set HXY : AffineVariety d → AffineVariety d → Finset (RPoint d × RPoint d) :=
    fun X Y => (HX X).filter (fun pq => W.owner i pq.2 = Y) with hHXYdef
  have hHXeq : ∀ X ∈ W.sourceCarriers i,
      HX X = ((commonChartTargets W L i i₀ X).filter
        (fun Y => commonProductImage i₀ X Y ∈ J)).biUnion (fun Y => HXY X Y) := by
    intro X _
    ext pq
    constructor
    · intro hpq
      have hpqΓ' : pq ∈ Γ' := (Finset.mem_filter.mp hpq).1
      have hXeq : W.owner i pq.1 = X := (Finset.mem_filter.mp hpq).2
      have hY : W.owner i pq.2 ∈ (commonChartTargets W L i i₀ X).filter
          (fun Y => commonProductImage i₀ X Y ∈ J) :=
        hYmemTX X pq (Finset.mem_filter.mpr ⟨hpqΓ', hXeq⟩)
      rw [Finset.mem_biUnion]
      exact ⟨W.owner i pq.2, hY, Finset.mem_filter.mpr ⟨hpq, rfl⟩⟩
    · intro hpq
      rw [Finset.mem_biUnion] at hpq
      obtain ⟨Y, _, hpqH⟩ := hpq
      exact (Finset.mem_filter.mp hpqH).1
  have hdisjY : ∀ X ∈ W.sourceCarriers i,
      Set.PairwiseDisjoint
        (↑((commonChartTargets W L i i₀ X).filter
          (fun Y => commonProductImage i₀ X Y ∈ J)) : Set (AffineVariety d))
        (fun Y => HXY X Y) := by
    intro X _
    intro Y _ Y' _ hne
    show Disjoint (HXY X Y) (HXY X Y')
    rw [Finset.disjoint_left]
    intro pq hpq hpq'
    have h1 : W.owner i pq.2 = Y := (Finset.mem_filter.mp hpq).2
    have h2 : W.owner i pq.2 = Y' := (Finset.mem_filter.mp hpq').2
    exact hne (h1.symm.trans h2)
  have hsub : ∀ X ∈ W.sourceCarriers i,
      ∀ Y ∈ (commonChartTargets W L i i₀ X).filter
        (fun Y => commonProductImage i₀ X Y ∈ J),
      HXY X Y ⊆ (W.sourceAssigned i X) ×ˢ (W.targetAssigned i Y) := by
    intro X _ Y _ pq hpq
    have hpqHX : pq ∈ HX X := (Finset.mem_filter.mp hpq).1
    have hpqΓ' : pq ∈ Γ' := (Finset.mem_filter.mp hpqHX).1
    have hXeq : W.owner i pq.1 = X := (Finset.mem_filter.mp hpqHX).2
    have hYeq : W.owner i pq.2 = Y := (Finset.mem_filter.mp hpq).2
    have hsrc : pq.1 ∈ W.sources i := (hmem' pq hpqΓ').1
    have htgt : pq.2 ∈ W.targets i := (hmem' pq hpqΓ').2
    rw [Finset.mem_product]
    constructor
    · show pq.1 ∈ commonOwnerFiber (W.sources i) (W.owner i) X
      unfold commonOwnerFiber
      rw [Finset.mem_filter]
      exact ⟨hsrc, hXeq⟩
    · show pq.2 ∈ commonOwnerFiber (W.targets i) (W.owner i) Y
      unfold commonOwnerFiber
      rw [Finset.mem_filter]
      exact ⟨htgt, hYeq⟩
  have hcardX : Γ'.card =
      ∑ X ∈ W.sourceCarriers i, (HX X).card := by
    rw [hΓ'eq, Finset.card_biUnion hdisjX]
  have hcardXY : ∀ X ∈ W.sourceCarriers i,
      (HX X).card =
        ∑ Y ∈ (commonChartTargets W L i i₀ X).filter
          (fun Y => commonProductImage i₀ X Y ∈ J), (HXY X Y).card := by
    intro X hX
    rw [hHXeq X hX, Finset.card_biUnion (hdisjY X hX)]
  have hbound : ∀ X ∈ W.sourceCarriers i,
      ∀ Y ∈ (commonChartTargets W L i i₀ X).filter
        (fun Y => commonProductImage i₀ X Y ∈ J),
      ((HXY X Y).card : ℝ) ≤
        ((W.sourceAssigned i X).card : ℝ) * ((W.targetAssigned i Y).card : ℝ) := by
    intro X hX Y hY
    have hle : (HXY X Y).card ≤
        ((W.sourceAssigned i X) ×ˢ (W.targetAssigned i Y)).card :=
      Finset.card_le_card (hsub X hX Y hY)
    have hprod : ((W.sourceAssigned i X) ×ˢ (W.targetAssigned i Y)).card =
        (W.sourceAssigned i X).card * (W.targetAssigned i Y).card :=
      Finset.card_product _ _
    have hcast : (((HXY X Y).card : ℕ) : ℝ) ≤
        ((((W.sourceAssigned i X).card * (W.targetAssigned i Y).card : ℕ)) : ℝ) := by
      exact_mod_cast hle.trans (hprod.le)
    rwa [Nat.cast_mul] at hcast
  have hcard_eq : (Γ'.card : ℝ) =
      ∑ X ∈ W.sourceCarriers i, ∑ Y ∈ (commonChartTargets W L i i₀ X).filter
        (fun Y => commonProductImage i₀ X Y ∈ J), ((HXY X Y).card : ℝ) := by
    have h1 : (Γ'.card : ℝ) =
        ((∑ X ∈ W.sourceCarriers i, (HX X).card : ℕ) : ℝ) := by
      rw [hcardX]
    rw [h1, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro X hX
    rw [hcardXY X hX, Nat.cast_sum]
  have hle : (Γ'.card : ℝ) ≤
      ∑ X ∈ W.sourceCarriers i, ∑ Y ∈ (commonChartTargets W L i i₀ X).filter
        (fun Y => commonProductImage i₀ X Y ∈ J),
        ((W.sourceAssigned i X).card : ℝ) * ((W.targetAssigned i Y).card : ℝ) := by
    rw [hcard_eq]
    apply Finset.sum_le_sum
    intro X hX
    apply Finset.sum_le_sum
    intro Y hY
    exact hbound X hX Y hY
  simpa only [hΓ'def, commonChartImageMass,
    CommonPhysicalSequence.sourceAssigned, CommonPhysicalSequence.targetAssigned]
    using hle
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonImageMass
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
variable {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    {M : CommonPoolProfile T} {j : ℕ} {τ ε : ℝ}
theorem common_chart_image_mass_bound (W : CommonPhysicalSequence T M j τ)
    (hj : j < d) (L : CommonProductLists W ε) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ i₀ : Fin d, ∀ J : AffineFamily.Family (d + d),
      commonChartImageMass W L i i₀ J ≤
        2 * Real.exp ((ε + 2 * η) * M.s i) *
          (((W.sources i).card : ℝ) * (W.targets i).card /
            (commonCarrierScale M j i) ^ 2) *
          (∑ Z ∈ (commonChartImages W L i i₀).filter (fun Z => Z ∈ J),
            (Z.degree : ℝ)) := by
  filter_upwards [L.geometry, selected_common_carrier_budgets W hj.le η hη]
    with i hgeometry hbudgets
  intro i₀ J
  have hstructure := common_retained_carrier_structure W hj.le i
  have hdim : 1 ≤ d - j := by omega
  have he : 0 < commonCarrierScale M j i := by
    unfold commonCarrierScale TrackD.eScale TrackD.cutScale TrackD.testDeg
    exact Finset.prod_pos fun _ _ => mul_pos (regime.B_pos i) (Real.exp_pos _)
  have hFL : ∀ X ∈ W.sourceCarriers i,
      commonChartTargets W L i i₀ X ⊆ L.lists i X := by
    intro X hX Y hY
    exact ((mem_common_chart_targets W L i i₀ X Y).mp hY).1
  have hF : ∀ X ∈ W.sourceCarriers i,
      AffineFamily.IsPure (commonChartTargets W L i i₀ X) (d - j) := by
    intro X hX Y hY
    exact hstructure.2.1 Y (L.subset i X hX (hFL X hX hY))
  have hchart : ∀ X ∈ W.sourceCarriers i,
      ∀ Y ∈ commonChartTargets W L i i₀ X,
        ∃ x ∈ X, ∃ y ∈ Y, (y - x) i₀ ≠ 0 := by
    intro X hX Y hY
    exact ((mem_common_chart_targets W L i i₀ X Y).mp hY).2
  have hfamily := common_original_image_family_degree_bound i₀
    (W.sourceCarriers i) hstructure.1 (commonChartTargets W L i i₀)
    (L.lists i) hFL hdim hF (Real.exp (ε * M.s i)) hchart
    (fun X hX Y hY => hgeometry X hX Y (hFL X hX hY)) J
  have hfamily' :
      (∑ X ∈ W.sourceCarriers i, (X.degree : ℝ) *
        (∑ Y ∈ (commonChartTargets W L i i₀ X).filter
          (fun Y => commonProductImage i₀ X Y ∈ J), (Y.degree : ℝ))) ≤
      2 * Real.exp (ε * M.s i) *
        (∑ Z ∈ (commonChartImages W L i i₀).filter (fun Z => Z ∈ J),
          (Z.degree : ℝ)) := by
    simpa only [commonChartImages] using hfamily
  have hscalar : 0 ≤
      (((W.sources i).card : ℝ) * (W.targets i).card /
        (commonCarrierScale M j i) ^ 2) * Real.exp ((2 * η) * M.s i) := by
    positivity
  calc
    _ ≤ (((W.sources i).card : ℝ) * (W.targets i).card /
        (commonCarrierScale M j i) ^ 2) * Real.exp ((2 * η) * M.s i) *
        (∑ X ∈ W.sourceCarriers i, (X.degree : ℝ) *
          (∑ Y ∈ (commonChartTargets W L i i₀ X).filter
            (fun Y => commonProductImage i₀ X Y ∈ J), (Y.degree : ℝ))) :=
      common_chart_mass_from_carrier_caps W L i i₀ η he hbudgets J
    _ ≤ (((W.sources i).card : ℝ) * (W.targets i).card /
        (commonCarrierScale M j i) ^ 2) * Real.exp ((2 * η) * M.s i) *
        (2 * Real.exp (ε * M.s i) *
          (∑ Z ∈ (commonChartImages W L i i₀).filter (fun Z => Z ∈ J),
            (Z.degree : ℝ))) := mul_le_mul_of_nonneg_left hfamily' hscalar
    _ = _ := by
      have hexp : Real.exp ((2 * η) * M.s i) * Real.exp (ε * M.s i) =
          Real.exp ((ε + 2 * η) * M.s i) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← hexp]
      ring
theorem selected_common_chart_image_mass (W : CommonPhysicalSequence T M j τ)
    (hj : j < d) (hk : d - j + 1 < d) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ L : CommonProductLists W (ε₀ / 2), ∀ᶠ i in atTop, ∀ i₀ : Fin d,
      AffineFamily.IsPure (commonChartImages W L i i₀) (2 * (d - j)) ∧
      ∀ J : AffineFamily.Family (d + d),
        commonChartImageMass W L i i₀ J ≤
          Real.exp (ε₀ * M.s i) *
            (((W.sources i).card : ℝ) * (W.targets i).card /
              (commonCarrierScale M j i) ^ 2) *
            (∑ Z ∈ (commonChartImages W L i i₀).filter (fun Z => Z ∈ J),
              (Z.degree : ℝ)) := by
  obtain ⟨L⟩ := selected_common_product_lists W hj hk (ε₀ / 2) (by positivity)
  refine ⟨L, ?_⟩
  filter_upwards [common_chart_image_mass_bound W hj L (ε₀ / 8) (by positivity),
    L.geometry, M.width_grows.eventually_ge_atTop (4 * Real.log 2 / ε₀)]
    with i hmass hgeometry hwidth
  intro i₀
  have htrans : ∀ X ∈ W.sourceCarriers i, ∀ Y ∈ L.lists i X,
      TrackD.ForGeneralPair X Y (fun x y => y - x ∉ Y.tangentSpace y) := by
    intro X hX Y hY
    exact (hgeometry X hX Y hY).mono (fun x hx y hy hh => hh.2.1)
  have hpure := common_chart_images_pure W hj.le L i i₀ htrans
  refine ⟨hpure, ?_⟩
  intro J
  have hsum : 0 ≤ ∑ Z ∈ (commonChartImages W L i i₀).filter (fun Z => Z ∈ J),
      (Z.degree : ℝ) := by
    apply Finset.sum_nonneg
    intro Z hZ
    have hZirr := (hpure Z (Finset.mem_filter.mp hZ).1).1
    exact_mod_cast (le_trans (by norm_num : (0 : ℚ) ≤ 1)
      (AffineVariety.one_le_degree Z hZirr.ne_top))
  have hnormal : 0 ≤ ((W.sources i).card : ℝ) * (W.targets i).card /
      (commonCarrierScale M j i) ^ 2 := by positivity
  have hcoef : 2 * Real.exp ((ε₀ / 2 + 2 * (ε₀ / 8)) * M.s i) ≤
      Real.exp (ε₀ * M.s i) := by
    have heq : ε₀ / 2 + 2 * (ε₀ / 8) = 3 * ε₀ / 4 := by ring
    simpa only [heq] using common_two_exp_absorb ε₀ (M.s i) hε₀ hwidth
  exact (hmass i₀ J).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef hnormal) hsum)
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonChartGraphMass
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
variable {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    {M : CommonPoolProfile T} {j : ℕ} {τ : ℝ}
theorem selected_common_chart_graph_mass (W : CommonPhysicalSequence T M j τ)
    (hj : j < d) (hk : d - j + 1 < d) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ L : CommonProductLists W (ε₀ / 2), ∀ᶠ i in atTop, ∀ i₀ : Fin d,
      AffineFamily.IsPure (commonChartImages W L i i₀) (2 * (d - j)) ∧
      ∀ Γ : Finset (RPoint d × RPoint d), Γ ⊆ W.sources i ×ˢ W.targets i →
        (∀ pq ∈ Γ, W.owner i pq.2 ∈ L.lists i (W.owner i pq.1)) →
        (∀ pq ∈ Γ, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0) →
        ∀ J : AffineFamily.Family (d + d),
          ((Γ.filter (fun pq =>
            commonProductImage i₀ (W.owner i pq.1) (W.owner i pq.2) ∈ J)).card : ℝ) ≤
            Real.exp (ε₀ * M.s i) *
              (((W.sources i).card : ℝ) * (W.targets i).card /
                (commonCarrierScale M j i) ^ 2) *
              (∑ Z ∈ (commonChartImages W L i i₀).filter (fun Z => Z ∈ J),
                (Z.degree : ℝ)) := by
  obtain ⟨L, hL⟩ := selected_common_chart_image_mass W hj hk ε₀ hε₀
  refine ⟨L, hL.mono ?_⟩
  intro i hi i₀
  refine ⟨(hi i₀).1, ?_⟩
  intro Γ hΓ hlist hchart J
  exact (common_chart_graph_card_le_image_mass W hj.le L i i₀ Γ hΓ hlist hchart J).trans
    ((hi i₀).2 J)
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonCertificateSupport
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem common_retained_pair_omissions {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T} {J : ℕ} {τ : ℝ}
    (W : CommonPhysicalSequence T M J τ) :
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      (((TrackD.poolPts (T.sources i) ×ˢ TrackD.poolPts (T.targets i)) \
        (W.sources i ×ˢ W.targets i)).card : ℝ) ≤
        η * ((TrackD.poolPts (T.sources i)).card : ℝ) * (TrackD.poolPts (T.targets i)).card := by
  intro η hη
  have h1 := W.source_omissions.bound (show 0 < η / 2 by positivity)
  have h2 := W.target_omissions.bound (show 0 < η / 2 by positivity)
  filter_upwards [h1, h2] with i hi1 hi2
  set A := TrackD.poolPts (T.sources i)
  set B := TrackD.poolPts (T.targets i)
  have hA' : W.sources i ⊆ A := Finset.filter_subset _ _
  have hB' : W.targets i ⊆ B := Finset.filter_subset _ _
  have hsub : (A ×ˢ B) \ (W.sources i ×ˢ W.targets i) ⊆
      ((A \ W.sources i) ×ˢ B) ∪ (A ×ˢ (B \ W.targets i)) := by
    intro pq hpq
    simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_union] at hpq ⊢
    by_cases hp : pq.1 ∈ W.sources i
    · exact Or.inr ⟨hpq.1.1, hpq.1.2, fun hq => hpq.2 ⟨hp, hq⟩⟩
    · exact Or.inl ⟨⟨hpq.1.1, hp⟩, hpq.1.2⟩
  have hcard : (((A ×ˢ B) \ (W.sources i ×ˢ W.targets i)).card : ℝ) ≤
      ((A \ W.sources i).card : ℝ) * B.card + A.card * ((B \ W.targets i).card : ℝ) := by
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simp only [Finset.card_product] at this
    exact_mod_cast this
  have e1 : ((A \ W.sources i).card : ℝ) ≤ (η / 2) * A.card := by
    simpa [Real.norm_eq_abs, abs_of_nonneg, CommonPhysicalSequence.sources] using hi1
  have e2 : ((B \ W.targets i).card : ℝ) ≤ (η / 2) * B.card := by
    simpa [Real.norm_eq_abs, abs_of_nonneg, CommonPhysicalSequence.targets] using hi2
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  calc _ ≤ ((A \ W.sources i).card : ℝ) * B.card + A.card * ((B \ W.targets i).card : ℝ) := hcard
    _ ≤ (η / 2) * A.card * B.card + A.card * ((η / 2) * B.card) := by
        gcongr
    _ = η * A.card * B.card := by ring
theorem common_pairs_outside_lists_card {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T} {J : ℕ} {τ : ℝ}
    (W : CommonPhysicalSequence T M J τ) (Lp : AffineVariety d → AffineFamily.Family d)
    (i : ℕ) :
    (((W.sources i ×ˢ W.targets i).filter (fun pq =>
      W.owner i pq.2 ∉ Lp (W.owner i pq.1))).card : ℝ) ≤
      commonDiscardedProductMass W Lp i := by
  have hsub : (W.sources i ×ˢ W.targets i).filter (fun pq =>
      W.owner i pq.2 ∉ Lp (W.owner i pq.1)) ⊆
      (W.sourceCarriers i).biUnion (fun X => (W.targetCarriers i \ Lp X).biUnion
        (fun Y => W.sourceAssigned i X ×ˢ W.targetAssigned i Y)) := by
    intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_product] at hpq
    simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_product]
    refine ⟨W.owner i pq.1, ?_, W.owner i pq.2, ⟨?_, hpq.2⟩, ?_, ?_⟩
    · exact Finset.mem_image_of_mem _ hpq.1.1
    · exact Finset.mem_image_of_mem _ hpq.1.2
    · exact Finset.mem_filter.mpr ⟨hpq.1.1, rfl⟩
    · exact Finset.mem_filter.mpr ⟨hpq.1.2, rfl⟩
  have h' : ((W.sourceCarriers i).biUnion (fun X => (W.targetCarriers i \ Lp X).biUnion
        (fun Y => W.sourceAssigned i X ×ˢ W.targetAssigned i Y))).card ≤
      ∑ X ∈ W.sourceCarriers i, ∑ Y ∈ W.targetCarriers i \ Lp X,
        (W.sourceAssigned i X).card * (W.targetAssigned i Y).card := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun X _ => ?_)
    refine Finset.card_biUnion_le.trans (le_of_eq ?_)
    simp [Finset.card_product]
  unfold commonDiscardedProductMass
  have := (Finset.card_le_card hsub).trans h'
  exact_mod_cast this
theorem common_list_pair_loss {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {M : CommonPoolProfile T} {J : ℕ} {τ ε : ℝ}
    (W : CommonPhysicalSequence T M J τ) (L : CommonProductLists W ε) :
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      (((W.sources i ×ˢ W.targets i).filter (fun pq =>
        W.owner i pq.2 ∉ L.lists i (W.owner i pq.1))).card : ℝ) ≤
        η * ((W.sources i).card : ℝ) * (W.targets i).card := by
  intro η hη
  filter_upwards [L.loss.bound hη] with i hi
  have hmass : (((W.sources i ×ˢ W.targets i).filter (fun pq =>
      W.owner i pq.2 ∉ L.lists i (W.owner i pq.1))).card : ℝ) ≤
      commonDiscardedProductMass W (L.lists i) i := by
    have hsub : (W.sources i ×ˢ W.targets i).filter (fun pq =>
        W.owner i pq.2 ∉ L.lists i (W.owner i pq.1)) ⊆
        (W.sourceCarriers i).biUnion (fun X => (W.targetCarriers i \ L.lists i X).biUnion
          (fun Y => W.sourceAssigned i X ×ˢ W.targetAssigned i Y)) := by
      intro pq hpq
      simp only [Finset.mem_filter, Finset.mem_product] at hpq
      simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_product]
      refine ⟨W.owner i pq.1, ?_, W.owner i pq.2, ⟨?_, hpq.2⟩, ?_, ?_⟩
      · exact Finset.mem_image_of_mem _ hpq.1.1
      · exact Finset.mem_image_of_mem _ hpq.1.2
      · exact Finset.mem_filter.mpr ⟨hpq.1.1, rfl⟩
      · exact Finset.mem_filter.mpr ⟨hpq.1.2, rfl⟩
    have h := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
    have h' : ((W.sourceCarriers i).biUnion (fun X => (W.targetCarriers i \ L.lists i X).biUnion
          (fun Y => W.sourceAssigned i X ×ˢ W.targetAssigned i Y))).card ≤
        ∑ X ∈ W.sourceCarriers i, ∑ Y ∈ W.targetCarriers i \ L.lists i X,
          (W.sourceAssigned i X).card * (W.targetAssigned i Y).card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun X _ => ?_)
      refine Finset.card_biUnion_le.trans (le_of_eq ?_)
      simp [Finset.card_product]
    unfold commonDiscardedProductMass
    have := (Finset.card_le_card hsub).trans h'
    exact_mod_cast this
  have hnn : 0 ≤ commonDiscardedProductMass W (L.lists i) i := by
    unfold commonDiscardedProductMass
    positivity
  have hi' : commonDiscardedProductMass W (L.lists i) i ≤
      η * (((W.sources i).card : ℝ) * (W.targets i).card) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ ((W.sources i).card : ℝ) * (W.targets i).card)] using hi
  linarith
theorem common_image_subvariety_envelope (i₀ : Fin d) (Γ : Finset (RPoint d × RPoint d))
    (L : ℕ) (Z : AffineVariety (d + d))
    (hZ : ∀ G : TrackD.PairPoly d, G.totalDegree ≤ L →
      (∀ pq ∈ Γ, MvPolynomial.eval (TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) G
        = 0) → commonPairEquation G ∈ Z.ideal) :
    Z.Subvariety (envelope (commonLabelPoints i₀ Γ) L) := by
  change (Ideal.span _).radical ≤ Z.ideal
  rw [Z.isRadical.radical_le_iff]
  rw [Ideal.span_le]
  rintro f ⟨hf, hdeg⟩
  let G : TrackD.PairPoly d := MvPolynomial.rename finSumFinEquiv.symm f
  have hG : commonPairEquation G = f := by
    simp only [commonPairEquation, G, MvPolynomial.rename_rename]
    simp
  rw [← hG]
  apply hZ G ((MvPolynomial.totalDegree_rename_le _ _).trans hdeg)
  intro pq hpq
  have hmem : (fun k => TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)
      (finSumFinEquiv.symm k)) ∈ commonLabelPoints i₀ Γ := ⟨pq, hpq, rfl⟩
  have h0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hf) _ hmem
  simpa [G, MvPolynomial.eval_rename, MvPolynomial.coe_aeval_eq_eval, Function.comp_def]
    using h0
theorem common_label_mem_product_image (i₀ : Fin d) (X Y : AffineVariety d)
    (p q : RPoint d) (hp : TrackD.toC p ∈ X) (hq : TrackD.toC q ∈ Y)
    (hi : (TrackD.toC q - TrackD.toC p) i₀ ≠ 0) :
    (fun k => TrackD.labelPt i₀ (TrackD.toC p) (TrackD.toC q) (finSumFinEquiv.symm k)) ∈
      (commonProductImage i₀ X Y).points := by
  have h := common_product_label_mem i₀ X Y _ _ hp hq hi
  have heq : TrackD.productPoint (TrackD.toC p)
      (TrackD.dirChart (LinearMap.proj i₀) (TrackD.toC q - TrackD.toC p)) =
      (fun k => TrackD.labelPt i₀ (TrackD.toC p) (TrackD.toC q) (finSumFinEquiv.symm k)) := by
    funext k
    simp only [TrackD.productPoint, TrackD.labelPt, TrackD.dirChart, LinearMap.proj_apply,
      Function.comp_apply]
  rw [heq] at h
  exact h
end
end DistinctDistances.SparseCones
end
