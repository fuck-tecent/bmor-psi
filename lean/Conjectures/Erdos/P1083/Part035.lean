import Mathlib
import Conjectures.Erdos.P1083.Part033
import Conjectures.Erdos.P1083.Part034

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackA.ProjectiveChartFamily
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
local instance ddLocal310x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
def linearSliceFamily {n : ℕ} (F : ProjectiveFamily.Family n) (ℓ : Poly n) :
    AffineFamily.Family n := F.image (fun V => projectiveLinearSlice V ℓ)
theorem chart_affine_family_mem {n : ℕ} (F : AffineFamily.Family n) (f : Poly n) :
    f ∈ (AffineFamily.locus F).ideal ↔ ∀ V ∈ F, f ∈ V.ideal := by
  have hr : (⨅ V ∈ F, V.ideal).IsRadical :=
    Ideal.isRadical_iInf _ (fun V => Ideal.isRadical_iInf _ (fun _ => V.isRadical))
  change f ∈ (⨅ V ∈ F, V.ideal).radical ↔ _
  rw [hr.radical]
  simp only [Ideal.mem_iInf]
theorem chart_projective_family_mem {n : ℕ} (F : ProjectiveFamily.Family n) (f : Poly n) :
    f ∈ (ProjectiveFamily.locus F).ideal ↔ ∀ V ∈ F, f ∈ V.ideal := by
  change f ∈ ProjectiveVariety.vanishingIdeal (⋃ V ∈ F, V.points) ↔ _
  constructor
  · intro hf V hV
    rw [← V.vanishingIdeal_points]
    intro v hv
    obtain ⟨hv, hp⟩ := hv
    apply hf v
    exact ⟨hv, Set.mem_iUnion.mpr ⟨V, Set.mem_iUnion.mpr ⟨hV, hp⟩⟩⟩
  · intro hf v hv
    obtain ⟨hv, hp⟩ := hv
    obtain ⟨V, hp⟩ := Set.mem_iUnion.mp hp
    obtain ⟨hV, hp⟩ := Set.mem_iUnion.mp hp
    have hfV : f ∈ ProjectiveVariety.vanishingIdeal V.points := by
      rw [V.vanishingIdeal_points]
      exact hf V hV
    exact hfV v ⟨hv, hp⟩
theorem linearSliceFamily_mem {n : ℕ} (F : ProjectiveFamily.Family n)
    (ℓ f : Poly n) : f ∈ (AffineFamily.locus (linearSliceFamily F ℓ)).ideal ↔
      ∀ V ∈ F, f ∈ (projectiveLinearSlice V ℓ).ideal := by
  rw [chart_affine_family_mem]
  simp only [linearSliceFamily, Finset.mem_image]
  constructor
  · intro h V hV
    exact h _ ⟨V, hV, rfl⟩
  · intro h A hA
    obtain ⟨V, hV, rfl⟩ := hA
    exact h V hV
theorem linearSliceFamily_hilbert {n : ℕ} (F : ProjectiveFamily.Family n)
    (hF : ∀ V ∈ F, V.IsIrreducible) (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
    (hℓF : ∀ V ∈ F, ℓ ∉ V.ideal) (D : ℕ) :
    AffineFamily.hilbert (linearSliceFamily F ℓ) D = ProjectiveFamily.hilbert F D := by
  apply linearChart_hilbert (ProjectiveFamily.locus F)
    (AffineFamily.locus (linearSliceFamily F ℓ)) ℓ hℓ
  · intro f hf
    rw [linearSliceFamily_mem]
    intro V hV
    have hfV := (chart_projective_family_mem F f).1 hf V hV
    exact Ideal.le_radical (Ideal.mem_sup_left hfV)
  · rw [linearSliceFamily_mem]
    intro V hV
    exact Ideal.le_radical (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  · intro d f hf
    rw [linearSliceFamily_mem, chart_projective_family_mem]
    apply forall_congr'
    intro V
    apply forall_congr'
    intro hV
    exact homogeneous_mem_linearSlice_iff V (hF V hV) ℓ f hℓ (hℓF V hV) hf
theorem linearSlice_injective {n : ℕ} (V W : ProjectiveVariety n)
    (hV : V.IsIrreducible) (hW : W.IsIrreducible) (ℓ : Poly n)
    (hℓ : ℓ.IsHomogeneous 1) (hℓV : ℓ ∉ V.ideal) (hℓW : ℓ ∉ W.ideal)
    (h : projectiveLinearSlice V ℓ = projectiveLinearSlice W ℓ) : V = W := by
  apply ProjectiveVariety.ext
  ext f
  rw [MvPolynomial.mem_iff_homogeneousComponent_mem V.isHomogeneous,
    MvPolynomial.mem_iff_homogeneousComponent_mem W.isHomogeneous]
  apply forall_congr'
  intro d
  rw [← homogeneous_mem_linearSlice_iff V hV ℓ _ hℓ hℓV
      (MvPolynomial.homogeneousComponent_isHomogeneous d f), h,
    homogeneous_mem_linearSlice_iff W hW ℓ _ hℓ hℓW
      (MvPolynomial.homogeneousComponent_isHomogeneous d f)]
theorem linearSliceFamily_degree {n : ℕ} (F : ProjectiveFamily.Family n)
    (hF : ∀ V ∈ F, V.IsIrreducible) (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
    (hℓF : ∀ V ∈ F, ℓ ∉ V.ideal) :
    AffineFamily.degree (linearSliceFamily F ℓ) = ProjectiveFamily.degree F := by
  unfold AffineFamily.degree linearSliceFamily ProjectiveFamily.degree
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro V hV
    exact linearSlice_degree V (hF V hV) ℓ hℓ (hℓF V hV)
  · intro V hV W hW h
    exact linearSlice_injective V W (hF V hV) (hF W hW) ℓ hℓ
      (hℓF V hV) (hℓF W hW) h
theorem linearSliceFamily_pure {n : ℕ} (F : ProjectiveFamily.Family n) (k : ℕ)
    (hF : ProjectiveFamily.IsPure F k) (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
    (hℓF : ∀ V ∈ F, ℓ ∉ V.ideal) :
    AffineFamily.IsPure (linearSliceFamily F ℓ) k := by
  intro A hA
  obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hA
  exact ⟨linearSlice_irreducible V (hF V hV).1 ℓ hℓ (hℓF V hV),
    (linearSlice_dimension V (hF V hV).1 ℓ hℓ (hℓF V hV)).trans (hF V hV).2⟩
theorem linearSliceFamily_defined {n : ℕ} (F : ProjectiveFamily.Family n) (L : ℕ)
    (hF : ProjectiveFamily.ComponentsDefinedInDegree F L) (hL : 1 ≤ L)
    (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1) (hℓF : ∀ V ∈ F, ℓ ∉ V.ideal) :
    AffineFamily.ComponentsDefinedInDegree (linearSliceFamily F ℓ) L := by
  obtain ⟨E, hE, hcomp⟩ := hF
  refine ⟨E ∪ {ℓ-1}, ?_, ?_⟩
  · intro f hf
    rcases hf with hf | hf
    · obtain ⟨d, hdL, hd⟩ := hE f hf
      exact hd.totalDegree_le.trans hdL
    · obtain rfl := hf
      exact (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (hℓ.totalDegree_le.trans hL) (by simpa using Nat.zero_le L))
  · intro A hA
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hA
    apply linearSlice_component V E _ (hcomp V hV) ℓ hℓ (hℓF V hV)
    intro f hf
    obtain ⟨d, _, hd⟩ := hE f hf
    exact ⟨d, hd⟩
theorem linearSliceFamily_lists {n : ℕ} (F : ProjectiveFamily.Family n) (L : ℕ)
    (hF : FromProjectiveLists F L) (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
    (hℓF : ∀ V ∈ F, ℓ ∉ V.ideal) : FromAffineLists (linearSliceFamily F ℓ) L := by
  obtain ⟨r, lists, bounds, hdefined, hunion, hsum⟩ := hF
  refine ⟨r, (fun i => linearSliceFamily (lists i) ℓ), bounds, ?_, ?_, hsum⟩
  · intro i
    refine ⟨(hdefined i).1, linearSliceFamily_defined (lists i) (bounds i)
      (hdefined i).2 (hdefined i).1 ℓ hℓ ?_⟩
    intro V hV
    exact hℓF V ((hunion V).2 ⟨i, hV⟩)
  · intro A
    constructor
    · intro hA
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨i, hi⟩ := (hunion V).1 hV
      exact ⟨i, Finset.mem_image.mpr ⟨V, hi, rfl⟩⟩
    · rintro ⟨i, hi⟩
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image.mpr ⟨V, (hunion V).2 ⟨i, hV⟩, rfl⟩
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.HilbertUpperBaseSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
theorem projective_family_hilbert_le_sum {n : ℕ} (F : ProjectiveFamily.Family n)
    (hirr : ∀ V ∈ F, V.IsIrreducible) (D : ℕ) :
    ProjectiveFamily.hilbert F D ≤ ∑ V ∈ F, V.hilbert D := by
  obtain ⟨ℓ, hℓ, havoid⟩ := exists_common_linear_chart F hirr
  rw [← linearSliceFamily_hilbert F hirr ℓ hℓ havoid D]
  calc
    AffineFamily.hilbert (linearSliceFamily F ℓ) D ≤
        ∑ A ∈ linearSliceFamily F ℓ, A.hilbert D := AffineFamily.hilbert_le_sum _ _
    _ = ∑ V ∈ F, (projectiveLinearSlice V ℓ).hilbert D := by
      unfold linearSliceFamily
      exact Finset.sum_image (fun V hV W hW h =>
        linearSlice_injective V W (hirr V hV) (hirr W hW) ℓ hℓ (havoid V hV) (havoid W hW) h)
    _ = ∑ V ∈ F, V.hilbert D := by
      apply Finset.sum_congr rfl
      intro V hV
      exact linearSlice_hilbert V (hirr V hV) ℓ hℓ (havoid V hV) D
set_option maxHeartbeats 800000 in
theorem hilbert_binomial_upper_of_recursion (H : ℕ → ℚ) (a : ℚ) (k : ℕ)
    (hzero : H 0 ≤ a)
    (hsucc : ∀ D, H (D+1) ≤ H D + a * ((D+k+1).choose k : ℚ)) (D : ℕ) :
    H D ≤ a * ((D+k+1).choose (k+1) : ℚ) := by
  induction D with
  | zero => simpa only [Nat.zero_add, Nat.choose_self, Nat.cast_one, mul_one] using hzero
  | succ D ih =>
    calc
      H (D+1) ≤ H D + a * ((D+k+1).choose k : ℚ) := hsucc D
      _ ≤ a * ((D+k+1).choose (k+1) : ℚ) + a * ((D+k+1).choose k : ℚ) :=
        (add_le_add) ih le_rfl
      _ = a * ((D+1+k+1).choose (k+1) : ℚ) := by
        have hc : (D+1+k+1).choose (k+1) =
            (D+k+1).choose k + (D+k+1).choose (k+1) := by
          rw [show D+1+k+1 = (D+k+1)+1 by omega]
          exact Nat.choose_succ_succ (D+k+1) k
        rw [hc, Nat.cast_add]
        ring
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.ProjectiveSectionSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
local instance ddLocal313x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
abbrev NonzeroConePoint {n : ℕ} (V : ProjectiveVariety n) :=
  {x : Point n // x ≠ 0 ∧ x ∈ V.affineCone.points}
def IsRegularHomogeneousSection {n : ℕ} (V : ProjectiveVariety n) (D : ℕ)
    (s : NonzeroConePoint V → ℂ) : Prop :=
  ∀ x : NonzeroConePoint V, ∃ (q : ℕ) (a b : Poly n), a.IsHomogeneous (q+D) ∧ b.IsHomogeneous q ∧
    MvPolynomial.eval x.val b ≠ 0 ∧ ∀ y : NonzeroConePoint V,
      MvPolynomial.eval y.val b ≠ 0 → s y * MvPolynomial.eval y.val b = MvPolynomial.eval y.val a
def regularSectionSpace {n : ℕ} (V : ProjectiveVariety n) (D : ℕ) :
    Submodule ℂ (NonzeroConePoint V → ℂ) :=
  { add_mem' := by
      intro s t hs ht
      change IsRegularHomogeneousSection V D (s+t)
      change IsRegularHomogeneousSection V D s at hs
      change IsRegularHomogeneousSection V D t at ht
      unfold IsRegularHomogeneousSection at *
      intro x
      obtain ⟨q, a, b, ha, hb, hbx, he⟩ := hs x
      obtain ⟨r, c, d, hc, hd, hdx, hf⟩ := ht x
      have had : (a*d).IsHomogeneous (q+r+D) := by
        convert ha.mul hd using 1 <;> omega
      have hcb : (c*b).IsHomogeneous (q+r+D) := by
        convert hc.mul hb using 1 <;> omega
      refine ⟨q+r, a*d+c*b, b*d, had.add hcb, hb.mul hd,
        by simpa only [map_mul] using mul_ne_zero hbx hdx, ?_⟩
      intro y hy
      have hparts : MvPolynomial.eval y.val b ≠ 0 ∧ MvPolynomial.eval y.val d ≠ 0 := by
        simpa only [map_mul, mul_ne_zero_iff] using hy
      simp only [Pi.add_apply, map_mul, map_add]
      calc
        (s y+t y) * (MvPolynomial.eval y.val b * MvPolynomial.eval y.val d) =
            (s y * MvPolynomial.eval y.val b) * MvPolynomial.eval y.val d +
            (t y * MvPolynomial.eval y.val d) * MvPolynomial.eval y.val b := by ring
        _ = _ := by rw [he y hparts.1, hf y hparts.2]
    carrier := {s | IsRegularHomogeneousSection V D s}
    zero_mem' := by
      change IsRegularHomogeneousSection V D 0
      unfold IsRegularHomogeneousSection
      intro x
      refine ⟨0, 0, 1, MvPolynomial.isHomogeneous_zero (Fin n) ℂ _,
        MvPolynomial.isHomogeneous_one _ _, by simp, ?_⟩
      intro y hy
      simp
    smul_mem' := by
      intro z s hs
      change IsRegularHomogeneousSection V D (z • s)
      change IsRegularHomogeneousSection V D s at hs
      unfold IsRegularHomogeneousSection at *
      intro x
      obtain ⟨q, a, b, ha, hb, hbx, he⟩ := hs x
      refine ⟨q, z • a, b, ?_, hb, hbx, ?_⟩
      · exact (MvPolynomial.homogeneousSubmodule (Fin n) ℂ (q+D)).smul_mem z ha
      · intro y hy
        rw [Pi.smul_apply, smul_eq_mul, MvPolynomial.smul_eq_C_mul, map_mul,
          MvPolynomial.eval_C, mul_assoc, he y hy] }
def coneEvaluation {n : ℕ} (V : ProjectiveVariety n) :
    (Poly n ⧸ V.ideal) →ₗ[ℂ] (NonzeroConePoint V → ℂ) :=
  LinearMap.pi (fun x =>
    (Ideal.Quotient.liftₐ V.ideal (MvPolynomial.aeval x.val)
      (fun f hf => x.property.2 f hf)).toLinearMap)
theorem coneEvaluation_mk {n : ℕ} (V : ProjectiveVariety n) (p : Poly n)
    (x : NonzeroConePoint V) :
    coneEvaluation V (Ideal.Quotient.mk V.ideal p) x = MvPolynomial.eval x.val p := by
  let ev : (Poly n ⧸ V.ideal) →ₐ[ℂ] ℂ :=
    Ideal.Quotient.liftₐ V.ideal (MvPolynomial.aeval x.val) (fun f hf => x.property.2 f hf)
  have hcomp : ev.comp (Ideal.Quotient.mkₐ ℂ V.ideal) = MvPolynomial.aeval x.val :=
    Ideal.Quotient.liftₐ_comp _ _ _
  change (ev.comp (Ideal.Quotient.mkₐ ℂ V.ideal)) p = _
  rw [hcomp, MvPolynomial.aeval_eq_eval]
theorem coneEvaluation_injective {n : ℕ} (V : ProjectiveVariety n) :
    Function.Injective (coneEvaluation V) := by
  intro u v huv
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem p q).mpr
  rw [← V.vanishingIdeal_points]
  change p-q ∈ MvPolynomial.vanishingIdeal ℂ (ProjectiveVariety.nonzeroRepresentatives V.points)
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  intro x hx
  obtain ⟨hx0, hxV⟩ := hx
  have hxCone := (ProjectiveVariety.mem_points_mk_iff V x hx0).mp hxV
  let y : NonzeroConePoint V := ⟨x, hx0, hxCone⟩
  have he := congrFun huv y
  rw [coneEvaluation_mk, coneEvaluation_mk] at he
  simpa only [map_sub, MvPolynomial.aeval_eq_eval] using sub_eq_zero.mpr he
theorem polynomial_restriction_isRegular {n : ℕ} (V : ProjectiveVariety n) (D : ℕ)
    (u : V.restrictionSpace D) :
    coneEvaluation V u.val ∈ regularSectionSpace V D := by
  obtain ⟨p, hp, hpu⟩ := u.property
  have hhom : p.IsHomogeneous D := hp
  change IsRegularHomogeneousSection V D (coneEvaluation V u.val)
  unfold IsRegularHomogeneousSection
  intro x
  refine ⟨0, p, 1, by simpa only [Nat.zero_add] using hhom,
    MvPolynomial.isHomogeneous_one _ _, by simp, ?_⟩
  intro y hy
  rw [← hpu]
  change coneEvaluation V (Ideal.Quotient.mk V.ideal p) y * MvPolynomial.eval y.val 1 = _
  simpa only [map_one, mul_one] using coneEvaluation_mk V p y
def polynomialSectionMap {n : ℕ} (V : ProjectiveVariety n) (D : ℕ) :
    V.restrictionSpace D →ₗ[ℂ] regularSectionSpace V D :=
  ((coneEvaluation V).comp (V.restrictionSpace D).subtype).codRestrict
    (regularSectionSpace V D) (polynomial_restriction_isRegular V D)
theorem polynomialSectionMap_injective {n : ℕ} (V : ProjectiveVariety n) (D : ℕ) :
    Function.Injective (polynomialSectionMap V D) := by
  intro u v huv
  apply Subtype.ext
  exact coneEvaluation_injective V (congrArg Subtype.val huv)
theorem hilbert_le_regularSection_finrank {n : ℕ} (V : ProjectiveVariety n) (D : ℕ)
    [Module.Finite ℂ (regularSectionSpace V D)] :
    V.hilbert D ≤ Module.finrank ℂ (regularSectionSpace V D) :=
  LinearMap.finrank_le_finrank_of_injective (polynomialSectionMap_injective V D)
def nonzeroConeScale {n : ℕ} (V : ProjectiveVariety n) (c : ℂ) (hc : c ≠ 0)
    (x : NonzeroConePoint V) : NonzeroConePoint V :=
  ⟨c • x.val, smul_ne_zero hc x.property.1, cone_smul_mem V x.val x.property.2 c⟩
theorem regularSection_scaling {n : ℕ} (V : ProjectiveVariety n) (D : ℕ)
    (s : regularSectionSpace V D) (x : NonzeroConePoint V) (c : ℂ) (hc : c ≠ 0) :
    s.val (nonzeroConeScale V c hc x) = c^D * s.val x := by
  have hs : IsRegularHomogeneousSection V D s.val := s.property
  obtain ⟨q, a, b, ha, hb, hbx, he⟩ := hs x
  let y := nonzeroConeScale V c hc x
  have hby : MvPolynomial.eval y.val b ≠ 0 := by
    change MvPolynomial.eval (c • x.val) b ≠ 0
    rw [Bridges.homogeneous_eval_smul b hb]
    exact mul_ne_zero (pow_ne_zero q hc) hbx
  have hy := he y hby
  change s.val y * MvPolynomial.eval (c • x.val) b = MvPolynomial.eval (c • x.val) a at hy
  rw [Bridges.homogeneous_eval_smul b hb, Bridges.homogeneous_eval_smul a ha,
    pow_add, ← he x hbx] at hy
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero q hc) hbx)
  calc
    s.val y * (c^q * MvPolynomial.eval x.val b) = c^q * c^D * (s.val x * MvPolynomial.eval x.val b) := hy
    _ = (c^D * s.val x) * (c^q * MvPolynomial.eval x.val b) := by ring
def sectionMultiplyLinear {n : ℕ} (V : ProjectiveVariety n) (D : ℕ)
    (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1) :
    regularSectionSpace V D →ₗ[ℂ] regularSectionSpace V (D+1) where
  toFun s := ⟨fun x => MvPolynomial.eval x.val ℓ * s.val x, by
    change IsRegularHomogeneousSection V (D+1) _
    unfold IsRegularHomogeneousSection
    intro x
    have hs : IsRegularHomogeneousSection V D s.val := s.property
    obtain ⟨q, a, b, ha, hb, hbx, he⟩ := hs x
    refine ⟨q, ℓ*a, b, ?_, hb, hbx, ?_⟩
    · convert hℓ.mul ha using 1 <;> omega
    · intro y hy
      rw [map_mul, mul_assoc, he y hy]⟩
  map_add' := by
    intro s t
    apply Subtype.ext
    funext x
    exact mul_add _ _ _
  map_smul' := by
    intro c s
    apply Subtype.ext
    funext x
    change MvPolynomial.eval x.val ℓ * (c*s.val x) = c*(MvPolynomial.eval x.val ℓ*s.val x)
    ring
def nonzeroConeInclusion {n : ℕ} (V W : ProjectiveVariety n) (hWV : W.Subvariety V)
    (x : NonzeroConePoint W) : NonzeroConePoint V :=
  ⟨x.val, x.property.1, fun f hf => x.property.2 f (hWV hf)⟩
def sectionRestriction {n : ℕ} (V W : ProjectiveVariety n) (hWV : W.Subvariety V) (D : ℕ) :
    regularSectionSpace V D →ₗ[ℂ] regularSectionSpace W D where
  toFun s := ⟨fun x => s.val (nonzeroConeInclusion V W hWV x), by
    change IsRegularHomogeneousSection W D _
    unfold IsRegularHomogeneousSection
    intro x
    have hs : IsRegularHomogeneousSection V D s.val := s.property
    obtain ⟨q, a, b, ha, hb, hbx, he⟩ := hs (nonzeroConeInclusion V W hWV x)
    exact ⟨q, a, b, ha, hb, hbx, fun y hy => he (nonzeroConeInclusion V W hWV y) hy⟩⟩
  map_add' := by intro s t; rfl
  map_smul' := by intro c s; rfl
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.RegularSectionDenominatorSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
theorem cone_fraction_cross_mem {n : ℕ} (V : ProjectiveVariety n)
    (hV : V.IsIrreducible) (s : NonzeroConePoint V → ℂ) (a b c d : Poly n)
    (hb : b ∉ V.ideal) (hd : d ∉ V.ideal)
    (ha : ∀ x, MvPolynomial.eval x.val b ≠ 0 →
      s x * MvPolynomial.eval x.val b = MvPolynomial.eval x.val a)
    (hc : ∀ x, MvPolynomial.eval x.val d ≠ 0 →
      s x * MvPolynomial.eval x.val d = MvPolynomial.eval x.val c) :
    a*d-c*b ∈ V.ideal := by
  have hprod : (b*d)*(a*d-c*b) ∈ V.ideal := by
    rw [← V.vanishingIdeal_points]
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    rintro x ⟨hx0, hxV⟩
    have hxcone := (ProjectiveVariety.mem_points_mk_iff V x hx0).mp hxV
    let y : NonzeroConePoint V := ⟨x, hx0, hxcone⟩
    change MvPolynomial.aeval x ((b*d)*(a*d-c*b)) = 0
    simp only [map_mul, map_sub, MvPolynomial.aeval_eq_eval]
    by_cases hbx : MvPolynomial.eval x b = 0
    · rw [hbx]; ring
    by_cases hdx : MvPolynomial.eval x d = 0
    · rw [hdx]; ring
    have hya := ha y hbx
    have hyc := hc y hdx
    change s y * MvPolynomial.eval x b = MvPolynomial.eval x a at hya
    change s y * MvPolynomial.eval x d = MvPolynomial.eval x c at hyc
    rw [← hya, ← hyc]
    ring
  rcases hV.mem_or_mem hprod with hbd | hcross
  · exact False.elim ((hV.mem_or_mem hbd).elim hb hd)
  · exact hcross
def fractionDenominatorIdeal {n : ℕ} (V : ProjectiveVariety n) (a b : Poly n) :
    Ideal (Poly n) := (Ideal.span {b} ⊔ V.ideal).colon (Ideal.span {a})
theorem mem_fractionDenominatorIdeal_iff {n : ℕ} (V : ProjectiveVariety n)
    (a b f : Poly n) :
    f ∈ fractionDenominatorIdeal V a b ↔ ∃ c : Poly n, f*a-c*b ∈ V.ideal := by
  rw [fractionDenominatorIdeal, Ideal.mem_colon_span_singleton,
    Ideal.mem_span_singleton_sup]
  constructor
  · rintro ⟨c, g, hg, hcg⟩
    refine ⟨c, ?_⟩
    have heq : f*a-c*b = g := by rw [← hcg]; ring
    rwa [heq]
  · rintro ⟨c, hc⟩
    exact ⟨c, f*a-c*b, hc, by ring⟩
theorem ideal_le_fractionDenominatorIdeal {n : ℕ} (V : ProjectiveVariety n)
    (a b : Poly n) : V.ideal ≤ fractionDenominatorIdeal V a b := by
  intro f hf
  apply (mem_fractionDenominatorIdeal_iff V a b f).mpr
  exact ⟨0, by simpa using V.ideal.mul_mem_right a hf⟩
theorem regularSection_denominator_zeroLocus {n D : ℕ} (V : ProjectiveVariety n)
    (hV : V.IsIrreducible) (s : regularSectionSpace V D) (a b : Poly n)
    (hb : b ∉ V.ideal)
    (ha : ∀ x, MvPolynomial.eval x.val b ≠ 0 →
      s.val x * MvPolynomial.eval x.val b = MvPolynomial.eval x.val a) :
    MvPolynomial.zeroLocus ℂ (fractionDenominatorIdeal V a b) ⊆ {0} := by
  intro x hx
  apply Set.mem_singleton_iff.mpr
  by_contra hx0
  have hxcone : x ∈ V.affineCone.points :=
    fun f hf => hx f (ideal_le_fractionDenominatorIdeal V a b hf)
  let y : NonzeroConePoint V := ⟨x, hx0, hxcone⟩
  have hs : IsRegularHomogeneousSection V D s.val := s.property
  obtain ⟨q, c, d, _, _, hd, hc⟩ := hs y
  have hdI : d ∉ V.ideal := by
    intro hdI
    exact hd (by simpa only [MvPolynomial.aeval_eq_eval] using hxcone d hdI)
  have hcross := cone_fraction_cross_mem V hV s.val a b c d hb hdI ha hc
  have hdJ : d ∈ fractionDenominatorIdeal V a b := by
    apply (mem_fractionDenominatorIdeal_iff V a b d).mpr
    refine ⟨c, ?_⟩
    simpa only [mul_comm d a] using hcross
  exact hd (by simpa only [MvPolynomial.aeval_eq_eval] using hx d hdJ)
theorem regularSection_denominator_irrelevant_power {n D : ℕ} (V : ProjectiveVariety n)
    (hV : V.IsIrreducible) (s : regularSectionSpace V D) (a b : Poly n)
    (hb : b ∉ V.ideal)
    (ha : ∀ x, MvPolynomial.eval x.val b ≠ 0 →
      s.val x * MvPolynomial.eval x.val b = MvPolynomial.eval x.val a) :
    ∃ N : ℕ, MvPolynomial.idealOfVars (Fin n) ℂ ^ N ≤ fractionDenominatorIdeal V a b := by
  have hzero := regularSection_denominator_zeroLocus V hV s a b hb ha
  have hrad : MvPolynomial.idealOfVars (Fin n) ℂ ≤
      (fractionDenominatorIdeal V a b).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    apply Ideal.span_le.mpr
    rintro f ⟨i, rfl⟩
    intro x hx
    have hx0 : x = 0 := Set.mem_singleton_iff.mp (hzero hx)
    simp [hx0]
  exact Ideal.exists_pow_le_of_le_radical_of_fg hrad (MvPolynomial.idealOfVars_fg (Fin n) ℂ)
theorem homogeneous_mem_denominator_of_power {n : ℕ} (V : ProjectiveVariety n)
    (a b : Poly n) (N M : ℕ)
    (hN : MvPolynomial.idealOfVars (Fin n) ℂ ^ N ≤ fractionDenominatorIdeal V a b)
    (hNM : N ≤ M) (f : Poly n) (hf : f.IsHomogeneous M) :
    f ∈ fractionDenominatorIdeal V a b := by
  apply hN
  apply (MvPolynomial.mem_pow_idealOfVars_iff N f).mpr
  intro e he
  have hweight := hf (Finsupp.mem_support_iff.mp he)
  have hdegree : e.degree = M := by
    have hweight' : Finsupp.weight (fun _ : Fin n => (1 : ℕ)) e = M := by
      simpa only [Pi.one_def] using hweight
    rw [← Finsupp.degree_eq_weight_one] at hweight'
    exact hweight'
  exact hdegree ▸ hNM
theorem homogeneousComponent_mul_homogeneous {n q M : ℕ} (b c : Poly n)
    (hb : b.IsHomogeneous q) :
    MvPolynomial.homogeneousComponent (M+q) (b*c) =
      b * MvPolynomial.homogeneousComponent M c := by
  calc
    _ = MvPolynomial.homogeneousComponent (M+q)
        (b * ∑ i ∈ Finset.range (c.totalDegree+1), MvPolynomial.homogeneousComponent i c) := by
      rw [MvPolynomial.sum_homogeneousComponent]
    _ = ∑ i ∈ Finset.range (c.totalDegree+1),
        MvPolynomial.homogeneousComponent (M+q) (b * MvPolynomial.homogeneousComponent i c) := by
      rw [Finset.mul_sum, map_sum]
    _ = ∑ i ∈ Finset.range (c.totalDegree+1),
        if M = i then b * MvPolynomial.homogeneousComponent i c else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [MvPolynomial.homogeneousComponent_of_mem
        (hb.mul (MvPolynomial.homogeneousComponent_isHomogeneous i c))]
      have heq : M+q = q+i ↔ M = i := by omega
      simp only [heq]
    _ = _ := by
      by_cases hM : M < c.totalDegree+1
      · simp [hM]
      · have hcomp : MvPolynomial.homogeneousComponent M c = 0 :=
          MvPolynomial.homogeneousComponent_eq_zero M c (by omega)
        simp [hM, hcomp]
theorem homogeneous_fraction_division {n q D M : ℕ} (V : ProjectiveVariety n)
    (a b f c : Poly n) (ha : a.IsHomogeneous (q+D)) (hb : b.IsHomogeneous q)
    (hf : f.IsHomogeneous M) (hc : f*a-c*b ∈ V.ideal) :
    ∃ g : Poly n, g.IsHomogeneous (M+D) ∧ f*a-g*b ∈ V.ideal := by
  refine ⟨MvPolynomial.homogeneousComponent (M+D) c,
    MvPolynomial.homogeneousComponent_isHomogeneous (M+D) c, ?_⟩
  have hcomp := MvPolynomial.homogeneousComponent_mem_of_mem V.isHomogeneous hc (M+D+q)
  have hfa : (f*a).IsHomogeneous (M+D+q) := by
    convert hf.mul ha using 1 <;> omega
  rw [map_sub, MvPolynomial.homogeneousComponent_eq_self hfa,
    mul_comm c b, homogeneousComponent_mul_homogeneous b c hb] at hcomp
  simpa only [mul_comm b (MvPolynomial.homogeneousComponent (M+D) c)] using hcomp
theorem regularSection_multiply_of_quotient_relation {n D : ℕ} (V : ProjectiveVariety n)
    (hV : V.IsIrreducible) (s : regularSectionSpace V D) (a b f g : Poly n)
    (hb : b ∉ V.ideal)
    (ha : ∀ x, MvPolynomial.eval x.val b ≠ 0 →
      s.val x * MvPolynomial.eval x.val b = MvPolynomial.eval x.val a)
    (hrel : f*a-g*b ∈ V.ideal) :
    ∀ x, s.val x * MvPolynomial.eval x.val f = MvPolynomial.eval x.val g := by
  intro x
  have hs : IsRegularHomogeneousSection V D s.val := s.property
  obtain ⟨q, c, d, _, _, hd, hc⟩ := hs x
  have hdI : d ∉ V.ideal := by
    intro hdI
    exact hd (by simpa only [MvPolynomial.aeval_eq_eval] using x.property.2 d hdI)
  have hcross := cone_fraction_cross_mem V hV s.val a b c d hb hdI ha hc
  have hprod : (f*c-g*d)*b ∈ V.ideal := by
    convert V.ideal.sub_mem (V.ideal.mul_mem_left d hrel) (V.ideal.mul_mem_left f hcross) using 1 <;> ring
  have hlocal : f*c-g*d ∈ V.ideal := (hV.mem_or_mem hprod).resolve_right hb
  have heval : MvPolynomial.eval x.val f * MvPolynomial.eval x.val c =
      MvPolynomial.eval x.val g * MvPolynomial.eval x.val d := by
    have hz := x.property.2 (f*c-g*d) hlocal
    simpa only [map_sub, map_mul, MvPolynomial.aeval_eq_eval, sub_eq_zero] using hz
  apply mul_right_cancel₀ hd
  calc
    (s.val x * MvPolynomial.eval x.val f) * MvPolynomial.eval x.val d =
        MvPolynomial.eval x.val f * (s.val x * MvPolynomial.eval x.val d) := by ring
    _ = MvPolynomial.eval x.val f * MvPolynomial.eval x.val c := by rw [hc x hd]
    _ = _ := heval
theorem regularSection_eventually_polynomial_multiplication {n D : ℕ}
    (V : ProjectiveVariety n) (hV : V.IsIrreducible) (s : regularSectionSpace V D) :
    ∃ N : ℕ, ∀ M, N ≤ M → ∀ f : Poly n, f.IsHomogeneous M →
      ∃ g : Poly n, g.IsHomogeneous (M+D) ∧
        ∀ x, s.val x * MvPolynomial.eval x.val f = MvPolynomial.eval x.val g := by
  obtain ⟨p, hp⟩ := ProjectiveFamily.irreducible_points_nonempty V hV
  let x : NonzeroConePoint V := ⟨p.rep, p.rep_nonzero,
    (ProjectiveVariety.mem_points_mk_iff V p.rep p.rep_nonzero).mp (by simpa using hp)⟩
  have hs : IsRegularHomogeneousSection V D s.val := s.property
  obtain ⟨q, a, b, ha, hb, hbx, he⟩ := hs x
  have hbI : b ∉ V.ideal := by
    intro hbI
    exact hbx (by simpa only [MvPolynomial.aeval_eq_eval] using x.property.2 b hbI)
  obtain ⟨N, hN⟩ := regularSection_denominator_irrelevant_power V hV s a b hbI he
  refine ⟨N, ?_⟩
  intro M hM f hf
  obtain ⟨c, hc⟩ := (mem_fractionDenominatorIdeal_iff V a b f).mp
    (homogeneous_mem_denominator_of_power V a b N M hN hM f hf)
  obtain ⟨g, hg, hfg⟩ := homogeneous_fraction_division V a b f c ha hb hf hc
  exact ⟨g, hg, regularSection_multiply_of_quotient_relation V hV s a b f g hbI he hfg⟩
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.RegularSectionConstantSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
def conePolynomialSpace {n : ℕ} (V : ProjectiveVariety n) (M : ℕ) :
    Submodule ℂ (NonzeroConePoint V → ℂ) :=
  (V.restrictionSpace M).map (coneEvaluation V)
instance conePolynomialSpace_finite {n : ℕ} (V : ProjectiveVariety n) (M : ℕ) :
    Module.Finite ℂ (conePolynomialSpace V M) := by
  unfold conePolynomialSpace
  infer_instance
theorem conePolynomialSpace_representation {n : ℕ} (V : ProjectiveVariety n) (M : ℕ)
    (u : conePolynomialSpace V M) :
    ∃ f : Poly n, f.IsHomogeneous M ∧ ∀ x, u.val x = MvPolynomial.eval x.val f := by
  obtain ⟨v, hv, hvu⟩ := Submodule.mem_map.mp u.property
  obtain ⟨f, hf, hfv⟩ := hv
  refine ⟨f, hf, ?_⟩
  intro x
  rw [← hvu, ← hfv]
  exact coneEvaluation_mk V f x
def sectionPolynomialEnd {n : ℕ} (V : ProjectiveVariety n)
    (s : regularSectionSpace V 0) (M : ℕ)
    (hstable : ∀ f : Poly n, f.IsHomogeneous M → ∃ g : Poly n,
      g.IsHomogeneous M ∧ ∀ x, s.val x * MvPolynomial.eval x.val f = MvPolynomial.eval x.val g) :
    Module.End ℂ (conePolynomialSpace V M) where
  toFun u := ⟨fun x => s.val x * u.val x, by
    obtain ⟨f, hf, hu⟩ := conePolynomialSpace_representation V M u
    obtain ⟨g, hg, he⟩ := hstable f hf
    apply Submodule.mem_map.mpr
    refine ⟨Ideal.Quotient.mk V.ideal g, ⟨g, hg, rfl⟩, ?_⟩
    funext x
    rw [coneEvaluation_mk, hu x, he x]⟩
  map_add' := by
    intro u v
    apply Subtype.ext
    funext x
    exact mul_add _ _ _
  map_smul' := by
    intro c u
    apply Subtype.ext
    funext x
    change s.val x * (c*u.val x) = c*(s.val x*u.val x)
    ring
theorem conePolynomialSpace_nontrivial {n : ℕ} (V : ProjectiveVariety n)
    (hV : V.IsIrreducible) (M : ℕ) : Nontrivial (conePolynomialSpace V M) := by
  obtain ⟨p, hp⟩ := ProjectiveFamily.irreducible_points_nonempty V hV
  let x : NonzeroConePoint V := ⟨p.rep, p.rep_nonzero,
    (ProjectiveVariety.mem_points_mk_iff V p.rep p.rep_nonzero).mp (by simpa using hp)⟩
  have hi : ∃ i, x.val i ≠ 0 := by
    by_contra h
    push Not at h
    exact x.property.1 (funext h)
  obtain ⟨i, hi⟩ := hi
  let f : Poly n := MvPolynomial.X i ^ M
  have hf : f.IsHomogeneous M := by simpa [f] using (MvPolynomial.isHomogeneous_X ℂ i).pow M
  let u : conePolynomialSpace V M := ⟨coneEvaluation V (Ideal.Quotient.mk V.ideal f),
    Submodule.mem_map.mpr ⟨Ideal.Quotient.mk V.ideal f, ⟨f, hf, rfl⟩, rfl⟩⟩
  have hu : u ≠ 0 := by
    intro h
    have hx := congrFun (congrArg Subtype.val h) x
    change coneEvaluation V (Ideal.Quotient.mk V.ideal f) x = 0 at hx
    rw [coneEvaluation_mk] at hx
    have hfne : MvPolynomial.eval x.val f ≠ 0 := by
      simpa [f] using pow_ne_zero M hi
    exact hfne hx
  exact ⟨⟨u, 0, hu⟩⟩
theorem regularSection_zero_constant {n : ℕ} (V : ProjectiveVariety n)
    (hV : V.IsIrreducible) (s : regularSectionSpace V 0) :
    ∃ c : ℂ, ∀ x, s.val x = c := by
  obtain ⟨M, hM⟩ := regularSection_eventually_polynomial_multiplication V hV s
  have hstable : ∀ f : Poly n, f.IsHomogeneous M → ∃ g : Poly n,
      g.IsHomogeneous M ∧ ∀ x, s.val x * MvPolynomial.eval x.val f = MvPolynomial.eval x.val g := by
    intro f hf
    simpa only [Nat.add_zero] using hM M le_rfl f hf
  let T := sectionPolynomialEnd V s M hstable
  haveI := conePolynomialSpace_nontrivial V hV M
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
  obtain ⟨f, hf, huf⟩ := conePolynomialSpace_representation V M u
  have hfI : f ∉ V.ideal := by
    intro hfI
    apply hu.2
    apply Subtype.ext
    funext x
    rw [huf x]
    change MvPolynomial.eval x.val f = 0
    simpa only [MvPolynomial.aeval_eq_eval] using x.property.2 f hfI
  have heigen : ∀ x, s.val x * MvPolynomial.eval x.val f = c * MvPolynomial.eval x.val f := by
    intro x
    have he := congrFun (congrArg Subtype.val hu.apply_eq_smul) x
    change s.val x * u.val x = c * u.val x at he
    rwa [huf x] at he
  refine ⟨c, ?_⟩
  intro x
  have hs : IsRegularHomogeneousSection V 0 s.val := s.property
  obtain ⟨q, a, b, _, _, hb, ha⟩ := hs x
  have hbI : b ∉ V.ideal := by
    intro hbI
    exact hb (by simpa only [MvPolynomial.aeval_eq_eval] using x.property.2 b hbI)
  have hcf : ∀ y, MvPolynomial.eval y.val f ≠ 0 →
      s.val y * MvPolynomial.eval y.val f = MvPolynomial.eval y.val (MvPolynomial.C c * f) := by
    intro y hy
    simpa only [map_mul, MvPolynomial.eval_C] using heigen y
  have hcross := cone_fraction_cross_mem V hV s.val a b (MvPolynomial.C c * f) f hbI hfI ha hcf
  have hprod : (a-MvPolynomial.C c*b)*f ∈ V.ideal := by
    convert hcross using 1 <;> ring
  have hscalar : a-MvPolynomial.C c*b ∈ V.ideal := (hV.mem_or_mem hprod).resolve_right hfI
  have heval : MvPolynomial.eval x.val a = c * MvPolynomial.eval x.val b := by
    have hz := x.property.2 (a-MvPolynomial.C c*b) hscalar
    simpa only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.aeval_eq_eval, sub_eq_zero] using hz
  apply mul_right_cancel₀ hb
  exact (ha x hb).trans heval
theorem projective_family_member_subvariety {n : ℕ} (F : ProjectiveFamily.Family n)
    (V : ProjectiveVariety n) (hV : V ∈ F) : V.Subvariety (ProjectiveFamily.locus F) := by
  change ProjectiveVariety.vanishingIdeal (⋃ W ∈ F, W.points) ≤ V.ideal
  rw [← V.vanishingIdeal_points]
  apply MvPolynomial.vanishingIdeal_anti_mono
  rintro x ⟨hx0, hxV⟩
  exact ⟨hx0, Set.mem_iUnion.mpr ⟨V, Set.mem_iUnion.mpr ⟨hV, hxV⟩⟩⟩
theorem regularSection_family_zero_evaluation {n : ℕ} (F : ProjectiveFamily.Family n)
    (hF : ∀ V ∈ F, V.IsIrreducible) :
    ∃ ev : regularSectionSpace (ProjectiveFamily.locus F) 0 →ₗ[ℂ] (F → ℂ),
      Function.Injective ev := by
  let p : (V : F) → NonzeroConePoint V.val := fun V => by
    let q := Classical.choose (ProjectiveFamily.irreducible_points_nonempty V.val (hF V.val V.property))
    have hq := Classical.choose_spec (ProjectiveFamily.irreducible_points_nonempty V.val (hF V.val V.property))
    exact ⟨q.rep, q.rep_nonzero,
      (ProjectiveVariety.mem_points_mk_iff V.val q.rep q.rep_nonzero).mp (by simpa using hq)⟩
  let hsub := fun V : F => projective_family_member_subvariety F V.val V.property
  let pF : F → NonzeroConePoint (ProjectiveFamily.locus F) := fun V =>
    nonzeroConeInclusion (ProjectiveFamily.locus F) V.val (hsub V) (p V)
  let ev : regularSectionSpace (ProjectiveFamily.locus F) 0 →ₗ[ℂ] (F → ℂ) :=
    LinearMap.pi (fun V => (LinearMap.proj (pF V)).comp
      (regularSectionSpace (ProjectiveFamily.locus F) 0).subtype)
  refine ⟨ev, ?_⟩
  intro s t he
  apply Subtype.ext
  funext x
  have hxF : Projectivization.mk ℂ x.val x.property.1 ∈ (ProjectiveFamily.locus F).points :=
    (ProjectiveVariety.mem_points_mk_iff _ x.val x.property.1).mpr x.property.2
  rw [ProjectiveFamily.points_locus] at hxF
  simp only [Set.mem_iUnion] at hxF
  obtain ⟨V, hV, hxV⟩ := hxF
  let v : F := ⟨V, hV⟩
  let y : NonzeroConePoint V := ⟨x.val, x.property.1,
    (ProjectiveVariety.mem_points_mk_iff V x.val x.property.1).mp hxV⟩
  let sV := sectionRestriction (ProjectiveFamily.locus F) V (hsub v) 0 s
  let tV := sectionRestriction (ProjectiveFamily.locus F) V (hsub v) 0 t
  obtain ⟨cs, hcs⟩ := regularSection_zero_constant V (hF V hV) sV
  obtain ⟨ct, hct⟩ := regularSection_zero_constant V (hF V hV) tV
  have hsame := congrFun he v
  change s.val (pF v) = t.val (pF v) at hsame
  have hcc : cs = ct := by
    calc
      cs = s.val (pF v) := (hcs (p v)).symm
      _ = t.val (pF v) := hsame
      _ = ct := hct (p v)
  calc
    s.val x = cs := hcs y
    _ = ct := hcc
    _ = t.val x := (hct y).symm
theorem regularSection_family_zero_finite {n : ℕ} (F : ProjectiveFamily.Family n)
    (hF : ∀ V ∈ F, V.IsIrreducible) :
    Module.Finite ℂ (regularSectionSpace (ProjectiveFamily.locus F) 0) := by
  obtain ⟨ev, he⟩ := regularSection_family_zero_evaluation F hF
  exact Module.Finite.of_injective ev he
theorem regularSection_family_zero_le_card {n : ℕ} (F : ProjectiveFamily.Family n)
    (hF : ∀ V ∈ F, V.IsIrreducible) :
    Module.finrank ℂ (regularSectionSpace (ProjectiveFamily.locus F) 0) ≤ F.card := by
  obtain ⟨ev, he⟩ := regularSection_family_zero_evaluation F hF
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective he
theorem regularSection_family_zero_bound {n : ℕ} (F : ProjectiveFamily.Family n)
    (hF : ∀ V ∈ F, V.IsIrreducible) :
    (Module.finrank ℂ (regularSectionSpace (ProjectiveFamily.locus F) 0) : ℚ) ≤
      ProjectiveFamily.degree F := by
  calc
    (Module.finrank ℂ (regularSectionSpace (ProjectiveFamily.locus F) 0) : ℚ) ≤
        (F.card : ℚ) := by exact_mod_cast regularSection_family_zero_le_card F hF
    _ = ∑ V ∈ F, (1 : ℚ) := by simp
    _ ≤ ∑ V ∈ F, V.degree := by
      apply Finset.sum_le_sum
      intro V hV
      rw [← V.degree_cone]
      exact V.affineCone.one_le_degree (hF V hV).ne_top
    _ = ProjectiveFamily.degree F := rfl
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.SectionLinearDivisionSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
theorem projective_family_cancel_polynomial {n : ℕ} (F : ProjectiveFamily.Family n)
    (hF : ∀ V ∈ F, V.IsIrreducible) (ℓ : Poly n) (hℓ : ∀ V ∈ F, ℓ ∉ V.ideal)
    (f : Poly n) (hf : ℓ*f ∈ (ProjectiveFamily.locus F).ideal) :
    f ∈ (ProjectiveFamily.locus F).ideal := by
  rw [← (ProjectiveFamily.locus F).vanishingIdeal_points]
  apply MvPolynomial.mem_vanishingIdeal_iff.mpr
  rintro x ⟨hx0, hxF⟩
  rw [ProjectiveFamily.points_locus] at hxF
  simp only [Set.mem_iUnion] at hxF
  obtain ⟨V, hV, hxV⟩ := hxF
  have hprod := projective_family_member_subvariety F V hV hf
  have hfV := ((hF V hV).mem_or_mem hprod).resolve_left (hℓ V hV)
  exact ((ProjectiveVariety.mem_points_mk_iff V x hx0).mp hxV) f hfV
theorem local_linear_division_cross_eval {n : ℕ} (V : ProjectiveVariety n)
    (ℓ : Poly n) (hcancel : ∀ f : Poly n, ℓ*f ∈ V.ideal → f ∈ V.ideal)
    (s : NonzeroConePoint V → ℂ) (a b c d : Poly n)
    (ha : ∀ x, MvPolynomial.eval x.val b ≠ 0 →
      s x * MvPolynomial.eval x.val b = MvPolynomial.eval x.val ℓ * MvPolynomial.eval x.val a)
    (hc : ∀ x, MvPolynomial.eval x.val d ≠ 0 →
      s x * MvPolynomial.eval x.val d = MvPolynomial.eval x.val ℓ * MvPolynomial.eval x.val c)
    (x : NonzeroConePoint V) (hb : MvPolynomial.eval x.val b ≠ 0)
    (hd : MvPolynomial.eval x.val d ≠ 0) :
    MvPolynomial.eval x.val a * MvPolynomial.eval x.val d =
      MvPolynomial.eval x.val c * MvPolynomial.eval x.val b := by
  have hprod : ℓ * ((b*d)*(a*d-c*b)) ∈ V.ideal := by
    rw [← V.vanishingIdeal_points]
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    rintro y ⟨hy0, hyV⟩
    let z : NonzeroConePoint V := ⟨y, hy0, (ProjectiveVariety.mem_points_mk_iff V y hy0).mp hyV⟩
    simp only [map_mul, map_sub, MvPolynomial.aeval_eq_eval]
    by_cases hyb : MvPolynomial.eval y b = 0
    · rw [hyb]; ring
    by_cases hyd : MvPolynomial.eval y d = 0
    · rw [hyd]; ring
    have hza := ha z hyb
    have hzc := hc z hyd
    change s z * MvPolynomial.eval y b = MvPolynomial.eval y ℓ * MvPolynomial.eval y a at hza
    change s z * MvPolynomial.eval y d = MvPolynomial.eval y ℓ * MvPolynomial.eval y c at hzc
    calc
      MvPolynomial.eval y ℓ * ((MvPolynomial.eval y b * MvPolynomial.eval y d) *
          (MvPolynomial.eval y a * MvPolynomial.eval y d - MvPolynomial.eval y c * MvPolynomial.eval y b)) =
        (MvPolynomial.eval y b * MvPolynomial.eval y d) *
          ((MvPolynomial.eval y ℓ * MvPolynomial.eval y a) * MvPolynomial.eval y d -
            (MvPolynomial.eval y ℓ * MvPolynomial.eval y c) * MvPolynomial.eval y b) := by ring
      _ = 0 := by rw [← hza, ← hzc]; ring
  have hrel := hcancel _ hprod
  have heval := x.property.2 _ hrel
  have hcross : MvPolynomial.eval x.val (a*d-c*b) = 0 := by
    have hzero : (MvPolynomial.eval x.val b * MvPolynomial.eval x.val d) *
        MvPolynomial.eval x.val (a*d-c*b) = 0 := by
      simpa only [map_mul, MvPolynomial.aeval_eq_eval] using heval
    exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hb hd)
  simpa only [map_sub, map_mul, sub_eq_zero] using hcross
theorem section_linear_division_of_local {n D : ℕ} (V : ProjectiveVariety n)
    (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
    (hcancel : ∀ f : Poly n, ℓ*f ∈ V.ideal → f ∈ V.ideal)
    (s : regularSectionSpace V (D+1))
    (hlocal : ∀ x : NonzeroConePoint V, ∃ (q : ℕ) (a b : Poly n),
      a.IsHomogeneous (q+D) ∧ b.IsHomogeneous q ∧ MvPolynomial.eval x.val b ≠ 0 ∧
      ∀ y, MvPolynomial.eval y.val b ≠ 0 →
        s.val y * MvPolynomial.eval y.val b = MvPolynomial.eval y.val ℓ * MvPolynomial.eval y.val a) :
    ∃ t : regularSectionSpace V D, sectionMultiplyLinear V D ℓ hℓ t = s := by
  choose q a b ha hb hbx he using hlocal
  let tval : NonzeroConePoint V → ℂ := fun x => MvPolynomial.eval x.val (a x) / MvPolynomial.eval x.val (b x)
  have ht : IsRegularHomogeneousSection V D tval := by
    intro x
    refine ⟨q x, a x, b x, ha x, hb x, hbx x, ?_⟩
    intro y hy
    have hcross := local_linear_division_cross_eval V ℓ hcancel s.val
      (a y) (b y) (a x) (b x) (he y) (he x) y (hbx y) hy
    change (MvPolynomial.eval y.val (a y) / MvPolynomial.eval y.val (b y)) *
      MvPolynomial.eval y.val (b x) = MvPolynomial.eval y.val (a x)
    apply mul_right_cancel₀ (hbx y)
    calc
      ((MvPolynomial.eval y.val (a y) / MvPolynomial.eval y.val (b y)) *
          MvPolynomial.eval y.val (b x)) * MvPolynomial.eval y.val (b y) =
          MvPolynomial.eval y.val (a y) * MvPolynomial.eval y.val (b x) := by
        field_simp [hbx y]
      _ = _ := hcross
  refine ⟨⟨tval, ht⟩, ?_⟩
  apply Subtype.ext
  funext x
  change MvPolynomial.eval x.val ℓ * (MvPolynomial.eval x.val (a x) /
    MvPolynomial.eval x.val (b x)) = s.val x
  apply mul_right_cancel₀ (hbx x)
  calc
    (MvPolynomial.eval x.val ℓ * (MvPolynomial.eval x.val (a x) /
        MvPolynomial.eval x.val (b x))) * MvPolynomial.eval x.val (b x) =
        MvPolynomial.eval x.val ℓ * MvPolynomial.eval x.val (a x) := by
      field_simp [hbx x]
    _ = s.val x * MvPolynomial.eval x.val (b x) := (he x x (hbx x)).symm
theorem section_kernel_local_linear_division {n D : ℕ} (V W : ProjectiveVariety n)
    (hWV : W.Subvariety V) (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
    (hclear : ∀ f ∈ W.ideal, ∀ i : Fin n, ∃ r : ℕ,
      MvPolynomial.X i ^ r * f ∈ V.ideal ⊔ Ideal.span {ℓ})
    (s : regularSectionSpace V (D+1))
    (hszero : sectionRestriction V W hWV (D+1) s = 0) :
    ∀ x : NonzeroConePoint V, ∃ (q : ℕ) (a b : Poly n),
      a.IsHomogeneous (q+D) ∧ b.IsHomogeneous q ∧ MvPolynomial.eval x.val b ≠ 0 ∧
      ∀ y, MvPolynomial.eval y.val b ≠ 0 →
        s.val y * MvPolynomial.eval y.val b = MvPolynomial.eval y.val ℓ * MvPolynomial.eval y.val a := by
  intro x
  have hs : IsRegularHomogeneousSection V (D+1) s.val := s.property
  obtain ⟨q, a, b, ha, hb, hbx, he⟩ := hs x
  have hba : b*a ∈ W.ideal := by
    rw [← W.vanishingIdeal_points]
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    rintro y ⟨hy0, hyW⟩
    let z : NonzeroConePoint W := ⟨y, hy0, (ProjectiveVariety.mem_points_mk_iff W y hy0).mp hyW⟩
    let zV := nonzeroConeInclusion V W hWV z
    by_cases hyb : MvPolynomial.eval y b = 0
    · simp only [map_mul, MvPolynomial.aeval_eq_eval, hyb, zero_mul]
    have hz := congrFun (congrArg Subtype.val hszero) z
    change s.val zV = 0 at hz
    have ha0 := he zV hyb
    change s.val zV * MvPolynomial.eval y b = MvPolynomial.eval y a at ha0
    rw [hz, zero_mul] at ha0
    simp only [map_mul, MvPolynomial.aeval_eq_eval, ← ha0, mul_zero]
  have hi : ∃ i, x.val i ≠ 0 := by
    by_contra h
    push Not at h
    exact x.property.1 (funext h)
  obtain ⟨i, hi⟩ := hi
  obtain ⟨r, hr⟩ := hclear (b*a) hba i
  let A : Poly n := MvPolynomial.X i ^ r * (b*a)
  have hA : A.IsHomogeneous (1+(r+q+q+D)) := by
    convert ((MvPolynomial.isHomogeneous_X ℂ i).pow r).mul (hb.mul ha) using 1 <;> omega
  have hr' : A ∈ Ideal.span {ℓ} ⊔ V.ideal := by simpa only [A, sup_comm] using hr
  obtain ⟨c, u, hu, hcu⟩ := Ideal.mem_span_singleton_sup.mp hr'
  have hrel : (1 : Poly n)*A-c*ℓ ∈ V.ideal := by
    have hEq : (1 : Poly n)*A-c*ℓ = u := by rw [← hcu]; ring
    rwa [hEq]
  obtain ⟨g, hg, hAg⟩ := homogeneous_fraction_division V A ℓ 1 c hA hℓ
    (MvPolynomial.isHomogeneous_one (Fin n) ℂ) hrel
  have hAg' : A-g*ℓ ∈ V.ideal := by simpa only [one_mul] using hAg
  let e : Poly n := MvPolynomial.X i ^ r * (b*b)
  have hehom : e.IsHomogeneous (r+q+q) := by
    convert ((MvPolynomial.isHomogeneous_X ℂ i).pow r).mul (hb.mul hb) using 1 <;> omega
  have hex : MvPolynomial.eval x.val e ≠ 0 := by
    dsimp [e]
    rw [map_mul, map_pow, map_mul, MvPolynomial.eval_X]
    exact mul_ne_zero (pow_ne_zero r hi) (mul_ne_zero hbx hbx)
  refine ⟨r+q+q, g, e, by simpa only [Nat.zero_add] using hg, hehom, hex, ?_⟩
  intro y hey
  have hyb : MvPolynomial.eval y.val b ≠ 0 := by
    intro hyb
    apply hey
    simp only [e, map_mul, hyb, mul_zero]
  have hidentity : MvPolynomial.eval y.val A =
      MvPolynomial.eval y.val g * MvPolynomial.eval y.val ℓ := by
    have hz := y.property.2 (A-g*ℓ) hAg'
    simpa only [map_sub, map_mul, MvPolynomial.aeval_eq_eval, sub_eq_zero] using hz
  calc
    s.val y * MvPolynomial.eval y.val e =
        (MvPolynomial.eval y.val (MvPolynomial.X i ^ r) * MvPolynomial.eval y.val b) *
          (s.val y * MvPolynomial.eval y.val b) := by
      simp only [e, map_mul]
      ring
    _ = (MvPolynomial.eval y.val (MvPolynomial.X i ^ r) * MvPolynomial.eval y.val b) *
        MvPolynomial.eval y.val a := by rw [he y hyb]
    _ = MvPolynomial.eval y.val A := by
      simp only [A, map_mul]
      ring
    _ = MvPolynomial.eval y.val ℓ * MvPolynomial.eval y.val g := by rw [hidentity]; ring
theorem sectionRestriction_ker_eq_range_of_power_clear {n : ℕ} (V W : ProjectiveVariety n)
    (hWV : W.Subvariety V) (D : ℕ) (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
    (hcancel : ∀ f : Poly n, ℓ*f ∈ V.ideal → f ∈ V.ideal)
    (hclear : ∀ f ∈ W.ideal, ∀ i : Fin n, ∃ r : ℕ,
      MvPolynomial.X i ^ r * f ∈ V.ideal ⊔ Ideal.span {ℓ})
    (hℓW : ℓ ∈ W.ideal) :
    LinearMap.ker (sectionRestriction V W hWV (D+1)) =
      LinearMap.range (sectionMultiplyLinear V D ℓ hℓ) := by
  ext s
  constructor
  · intro hs
    obtain ⟨t, ht⟩ := section_linear_division_of_local V ℓ hℓ hcancel s
      (section_kernel_local_linear_division V W hWV ℓ hℓ hclear s (LinearMap.mem_ker.mp hs))
    exact ⟨t, ht⟩
  · rintro ⟨t, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    funext x
    change MvPolynomial.eval x.val ℓ * t.val (nonzeroConeInclusion V W hWV x) = 0
    have hzero : MvPolynomial.eval x.val ℓ = 0 := by
      simpa only [MvPolynomial.aeval_eq_eval] using x.property.2 ℓ hℓW
    rw [hzero, zero_mul]
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.CutSaturationSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
local instance ddLocal317x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
def ReducedLinearCutCharts {n : ℕ} (V : ProjectiveVariety n) (ℓ : Poly n) : Prop :=
  ∀ i : Fin n, ((V.ideal ⊔ Ideal.span {ℓ}).map
    (algebraMap (Poly n) (Localization.Away (MvPolynomial.X i : Poly n)))).IsRadical
theorem projective_cut_coordinate_mul_radical {n : ℕ} (V W : ProjectiveVariety n)
    (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
    (hpoints : ∀ p, p ∈ W.points ↔
      p ∈ V.points ∧ MvPolynomial.eval p.rep ℓ = 0)
    (f : Poly n) (hf : f ∈ W.ideal) (i : Fin n) :
    MvPolynomial.X i * f ∈ (V.ideal ⊔ Ideal.span {ℓ}).radical := by
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  intro x hx
  simp only [map_mul, MvPolynomial.aeval_eq_eval, MvPolynomial.eval_X]
  by_cases hx0 : x = 0
  · simp [hx0]
  have hxV : x ∈ V.affineCone.points := fun g hg => hx g (Ideal.mem_sup_left hg)
  have hxℓ : MvPolynomial.eval x ℓ = 0 := by
    simpa only [MvPolynomial.aeval_eq_eval] using
      hx ℓ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton ℓ)))
  let p := Projectivization.mk ℂ x hx0
  have hpV : p ∈ V.points := (ProjectiveVariety.mem_points_mk_iff V x hx0).2 hxV
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx0
  have hpℓ : MvPolynomial.eval p.rep ℓ = 0 := by
    rw [← hc]
    change MvPolynomial.eval ((c : ℂ) • x) ℓ = 0
    rw [Bridges.homogeneous_eval_smul ℓ hℓ, hxℓ, mul_zero]
  have hxW : x ∈ W.affineCone.points :=
    (ProjectiveVariety.mem_points_mk_iff W x hx0).1 ((hpoints p).2 ⟨hpV, hpℓ⟩)
  rw [show MvPolynomial.eval x f = 0 by
    simpa only [MvPolynomial.aeval_eq_eval] using hxW f hf, mul_zero]
theorem projective_cut_power_clear_of_reduced_charts {n : ℕ}
    (V W : ProjectiveVariety n) (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
    (hpoints : ∀ p, p ∈ W.points ↔
      p ∈ V.points ∧ MvPolynomial.eval p.rep ℓ = 0)
    (hred : ReducedLinearCutCharts V ℓ) :
    ∀ f ∈ W.ideal, ∀ i : Fin n, ∃ r : ℕ,
      MvPolynomial.X i ^ r * f ∈ V.ideal ⊔ Ideal.span {ℓ} := by
  intro f hf i
  let J := V.ideal ⊔ Ideal.span {ℓ}
  let S := Localization.Away (MvPolynomial.X i : Poly n)
  let g := algebraMap (Poly n) S
  have hmap : g (MvPolynomial.X i * f) ∈ J.map g := by
    have hmem := Ideal.mem_map_of_mem g (projective_cut_coordinate_mul_radical V W ℓ hℓ hpoints f hf i)
    rw [IsLocalization.map_radical (Submonoid.powers (MvPolynomial.X i)) S J,
      (hred i).radical] at hmem
    exact hmem
  have hunit : IsUnit (g (MvPolynomial.X i)) := IsLocalization.Away.algebraMap_isUnit _
  have hfmap : g f ∈ J.map g := by
    rw [map_mul] at hmap
    exact (Ideal.unit_mul_mem_iff_mem _ hunit).1 hmap
  obtain ⟨z, hz, hzf⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers (MvPolynomial.X i)) S J f).1 hfmap
  obtain ⟨r, rfl⟩ := hz
  exact ⟨r, hzf⟩
theorem ideal_irrelevant_power_colon_of_coordinate_clear {n : ℕ}
    (I J : Ideal (Poly n))
    (hclear : ∀ f ∈ J, ∀ i : Fin n, ∃ r : ℕ, MvPolynomial.X i ^ r * f ∈ I) :
    ∃ N : ℕ, MvPolynomial.idealOfVars (Fin n) ℂ ^ N ≤ I.colon (J : Set (Poly n)) := by
  have hvars : MvPolynomial.idealOfVars (Fin n) ℂ ≤ (I.colon (J : Set (Poly n))).radical := by
    apply Ideal.span_le.mpr
    rintro x ⟨i, rfl⟩
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian J)
    choose r hr using fun f : s => hclear f.val (by
      rw [← hs]; exact Ideal.subset_span f.property) i
    let R := ∑ f : s, r f
    refine ⟨R, Submodule.mem_colon.mpr ?_⟩
    intro f hf
    rw [← hs] at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      have hle : r ⟨f, hf⟩ ≤ R := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      have hm := I.mul_mem_left (MvPolynomial.X i ^ (R-r ⟨f, hf⟩)) (hr ⟨f, hf⟩)
      simpa only [smul_eq_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle] using hm
    | zero => simp
    | add f g hf hg ihf ihg => simpa only [smul_eq_mul, mul_add] using I.add_mem ihf ihg
    | smul a f hf ih =>
      simpa only [smul_eq_mul, mul_left_comm (MvPolynomial.X i ^ R) a f] using I.mul_mem_left a ih
  exact Ideal.exists_pow_le_of_le_radical_of_fg hvars (MvPolynomial.idealOfVars_fg (Fin n) ℂ)
theorem homogeneous_ideal_eventual_agreement_of_coordinate_clear {n : ℕ}
    (I J : Ideal (Poly n))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ)) (hIJ : I ≤ J)
    (hclear : ∀ f ∈ J, ∀ i : Fin n, ∃ r : ℕ, MvPolynomial.X i ^ r * f ∈ I) :
    ∃ T : ℕ, ∀ D ≥ T, ∀ f : Poly n, f.IsHomogeneous D → (f ∈ J ↔ f ∈ I) := by
  obtain ⟨N, hN⟩ := ideal_irrelevant_power_colon_of_coordinate_clear I J hclear
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian J
  let B := ∑ g ∈ s, g.totalDegree
  have hgen (g : Poly n) (hg : g ∈ s) : g ∈ J := by
    rw [← hs]
    exact Ideal.subset_span hg
  have hproduct (g : Poly n) (hg : g ∈ s) (a : Poly n) (D : ℕ) (hD : N+B ≤ D) :
      MvPolynomial.homogeneousComponent D (a*g) ∈ I := by
    have hgB : g.totalDegree ≤ B := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hg
    have hexpand : MvPolynomial.homogeneousComponent D (a*g) =
        ∑ e ∈ Finset.range (g.totalDegree+1),
          MvPolynomial.homogeneousComponent D (a * MvPolynomial.homogeneousComponent e g) := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent g]
      rw [Finset.mul_sum, map_sum]
    rw [hexpand]
    apply I.sum_mem
    intro e he
    have heB : e ≤ B := (Nat.le_of_lt_succ (Finset.mem_range.mp he)).trans hgB
    have heD : e ≤ D := by omega
    have hne : N ≤ D-e := by omega
    have hcomp : MvPolynomial.homogeneousComponent (D-e) a ∈
        MvPolynomial.idealOfVars (Fin n) ℂ ^ N := by
      apply (MvPolynomial.mem_pow_idealOfVars_iff N _).mpr
      intro m hm
      have hd := (MvPolynomial.homogeneousComponent_isHomogeneous (D-e) a)
        (Finsupp.mem_support_iff.mp hm)
      have hd' : Finsupp.weight (fun _ : Fin n => (1 : ℕ)) m = D-e := by
        simpa only [Pi.one_def] using hd
      rw [← Finsupp.degree_eq_weight_one] at hd'
      exact hd' ▸ hne
    have hmem := Submodule.mem_colon.mp (hN hcomp)
      (MvPolynomial.homogeneousComponent e g)
      (MvPolynomial.homogeneousComponent_mem_of_mem hJ (hgen g hg) e)
    rw [mul_comm a _, show D = (D-e)+e by omega,
      homogeneousComponent_mul_homogeneous _ a
        (MvPolynomial.homogeneousComponent_isHomogeneous e g)]
    simpa only [smul_eq_mul, mul_comm] using hmem
  refine ⟨N+B, ?_⟩
  intro D hD f hf
  refine ⟨?_, fun hfI => hIJ hfI⟩
  intro hfJ
  rw [← hs] at hfJ
  obtain ⟨a, ha⟩ := Submodule.mem_span_finset'.mp hfJ
  rw [← MvPolynomial.homogeneousComponent_eq_self hf, ← ha, map_sum]
  exact I.sum_mem (fun g _ => by
    simpa only [smul_eq_mul] using hproduct g.val g.property (a g) D hD)
theorem quotientSection_finrank_eq_of_homogeneous_agreement {n : ℕ}
    (I J : Ideal (Poly n)) (hIJ : I ≤ J) (D : ℕ)
    (hmem : ∀ f : Poly n, f.IsHomogeneous D → (f ∈ J ↔ f ∈ I)) :
    Module.finrank ℂ (OAI.PiExponentJets.W64.quotientSection I D) =
      Module.finrank ℂ (OAI.PiExponentJets.W64.quotientSection J D) := by
  let q := OAI.PiExponentJets.W64.quotientSectionFactor I J hIJ D
  have hinj : Function.Injective q := by
    apply (LinearMap.ker_eq_bot).1
    apply LinearMap.ker_eq_bot'.2
    intro x hx
    obtain ⟨f, hf, hfx⟩ := Submodule.mem_map.mp x.property
    change Ideal.Quotient.mk I f = x.val at hfx
    have hfJ : f ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have heq := congrArg Subtype.val hx
      change (Ideal.Quotient.factorₐ ℂ hIJ) x.val = 0 at heq
      rw [← hfx] at heq
      simpa only [Ideal.Quotient.factorₐ_apply_mk] using heq
    apply Subtype.ext
    rw [← hfx]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hmem f hf).1 hfJ)
  have hsurj := OAI.PiExponentJets.W64.quotientSectionFactor_surjective I J hIJ D
  exact (LinearEquiv.ofBijective q ⟨hinj, hsurj⟩).finrank_eq
theorem homogeneous_hilbertPolynomial_eq_of_coordinate_clear {n : ℕ}
    (I J : Ideal (Poly n))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ)) (hIJ : I ≤ J)
    (hclear : ∀ f ∈ J, ∀ i : Fin n, ∃ r : ℕ, MvPolynomial.X i ^ r * f ∈ I) :
    OAI.PiExponentJets.W22.actualHP I hI = OAI.PiExponentJets.W22.actualHP J hJ := by
  obtain ⟨T, hT⟩ := homogeneous_ideal_eventual_agreement_of_coordinate_clear I J hJ hIJ hclear
  obtain ⟨N, hN⟩ := OAI.PiExponentJets.W22.actualHP_eventually J hJ
  apply OAI.PiExponentJets.W22.actualHP_unique I hI _ (T+N)
  intro D hD
  rw [quotientSection_finrank_eq_of_homogeneous_agreement I J hIJ D (hT D (by omega))]
  exact hN D (by omega)
theorem projective_cut_hilbertPolynomial_of_power_clear {n : ℕ}
    (V W : ProjectiveVariety n) (hWV : W.Subvariety V)
    (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1) (hℓW : ℓ ∈ W.ideal)
    (hcancel : ∀ f : Poly n, ℓ*f ∈ V.ideal → f ∈ V.ideal)
    (hclear : ∀ f ∈ W.ideal, ∀ i : Fin n, ∃ r : ℕ,
      MvPolynomial.X i ^ r * f ∈ V.ideal ⊔ Ideal.span {ℓ}) :
    W.hilbertPolynomial = V.hilbertPolynomial - Polynomial.taylor (-1) V.hilbertPolynomial := by
  let J := Ideal.span {ℓ} ⊔ V.ideal
  have hspan : (Ideal.span {ℓ}).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) := by
    apply Ideal.homogeneous_span
    rintro f (rfl : f = ℓ)
    exact ⟨1, hℓ⟩
  have hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) := hspan.sup V.isHomogeneous
  have hJW : J ≤ W.ideal := sup_le (Ideal.span_le.mpr (by
    rintro f (rfl : f = ℓ); exact hℓW)) hWV
  have hcol : V.ideal.colon {ℓ} = V.ideal := by
    apply le_antisymm
    · intro f hf
      exact hcancel f (by simpa only [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] using hf)
    · exact Ideal.le_colon
  have hcolH : (V.ideal.colon {ℓ}).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) := hcol.symm ▸ V.isHomogeneous
  have hcolP := OAI.PiExponentJets.W22.actualHP_congr hcolH V.isHomogeneous hcol
  have hWP := homogeneous_hilbertPolynomial_eq_of_coordinate_clear J W.ideal hJ W.isHomogeneous hJW
    (by simpa only [J, sup_comm] using hclear)
  have hstep := OAI.PiExponentJets.W22.actualHP_colon_step V.ideal V.isHomogeneous ℓ hℓ hJ hcolH
  rw [hWP, hcolP] at hstep
  have hshift : OAI.PiExponentJets.W64.shiftHilbertPolynomial V.hilbertPolynomial 1 =
      Polynomial.taylor (-1) V.hilbertPolynomial := by
    simp only [OAI.PiExponentJets.W64.shiftHilbertPolynomial,
      Polynomial.taylor_apply, Nat.cast_one, Polynomial.C_neg, sub_eq_add_neg]
  calc
    W.hilbertPolynomial = V.hilbertPolynomial -
        OAI.PiExponentJets.W64.shiftHilbertPolynomial V.hilbertPolynomial 1 :=
      (eq_sub_iff_add_eq).2 hstep.symm
    _ = _ := by rw [hshift]
theorem projective_cut_dimension_degree_of_power_clear {n : ℕ}
    (V W : ProjectiveVariety n) (hWV : W.Subvariety V)
    (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1) (hℓW : ℓ ∈ W.ideal)
    (hcancel : ∀ f : Poly n, ℓ*f ∈ V.ideal → f ∈ V.ideal)
    (hclear : ∀ f ∈ W.ideal, ∀ i : Fin n, ∃ r : ℕ,
      MvPolynomial.X i ^ r * f ∈ V.ideal ⊔ Ideal.span {ℓ})
    (k : ℕ) (hdim : V.dimension = k+1) : W.dimension = k ∧ W.degree = V.degree := by
  have hP := projective_cut_hilbertPolynomial_of_power_clear V W hWV ℓ hℓ hℓW hcancel hclear
  have hdimW : W.dimension = k := by
    change W.hilbertPolynomial.natDegree = k
    rw [hP]
    exact (OAI.PiExponentJets.W27.backward_difference_degree_and_leading
      V.hilbertPolynomial k hdim 1 one_ne_zero).1
  refine ⟨hdimW, ?_⟩
  have hmult := OAI.PiExponentJets.W27.backward_difference_multiplicity
    V.hilbertPolynomial k hdim 1 one_ne_zero
  change W.hilbertPolynomial.leadingCoeff * (W.hilbertPolynomial.natDegree.factorial : ℚ) =
    V.hilbertPolynomial.leadingCoeff * (V.hilbertPolynomial.natDegree.factorial : ℚ)
  rw [hP]
  simpa only [ProjectiveVariety.dimension, one_mul] using hmult
theorem projective_family_locus_dimension {n : ℕ} (F : ProjectiveFamily.Family n)
    (k : ℕ) (hF : ProjectiveFamily.IsPure F k) (hne : F.Nonempty) :
    (ProjectiveFamily.locus F).dimension = k := by
  let V := ProjectiveFamily.locus F
  let P := ∑ W ∈ F, W.hilbertPolynomial
  have hP : P.natDegree ≤ k :=
    Polynomial.natDegree_sum_le_of_forall_le F _ (fun W hW => (hF W hW).2.le)
  have hupper : V.dimension ≤ k := by
    by_cases hz : V.hilbertPolynomial = 0
    · simp only [ProjectiveVariety.dimension, hz, Polynomial.natDegree_zero, Nat.zero_le]
    have hpos : 0 < V.hilbertPolynomial.leadingCoeff :=
      lt_of_le_of_ne (OAI.PiExponentJets.W22.actualHP_leadingCoeff_nonneg V.ideal V.isHomogeneous)
        (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hz))
    choose N hN using fun W : ProjectiveVariety n => W.hilbert_eventually
    obtain ⟨NV, hNV⟩ := V.hilbert_eventually
    let T := ∑ W ∈ F, (N W+1)
    have hle : V.hilbertPolynomial.natDegree ≤ P.natDegree :=
      OAI.PiExponentJets.W24.natDegree_le_of_eventual_polynomial_le _ _ hpos (NV+T+1) (by
        intro D hD
        rw [← hNV D (by omega)]
        have hcomp (W : ProjectiveVariety n) (hW : W ∈ F) :
            (W.hilbert D : ℚ) = W.hilbertPolynomial.eval (D : ℚ) := by
          have hWT : N W+1 ≤ T := by
            change N W+1 ≤ ∑ U ∈ F, (N U+1)
            exact Finset.single_le_sum (fun U _ => Nat.zero_le (N U+1)) hW
          exact hN W D (by omega)
        have hbound := projective_family_hilbert_le_sum F (fun W hW => (hF W hW).1) D
        have hsum : ((∑ W ∈ F, W.hilbert D : ℕ) : ℚ) = P.eval (D : ℚ) := by
          simp only [Nat.cast_sum, P, Polynomial.eval_finsetSum]
          exact Finset.sum_congr rfl hcomp
        exact (by exact_mod_cast hbound : (V.hilbert D : ℚ) ≤
          ((∑ W ∈ F, W.hilbert D : ℕ) : ℚ)).trans_eq hsum)
    exact hle.trans hP
  obtain ⟨W, hW⟩ := hne
  have hlow := OAI.PiExponentJets.W22.actualHP_natDegree_antitone V.isHomogeneous W.isHomogeneous
    (projective_family_member_subvariety F W hW)
  change W.dimension ≤ V.dimension at hlow
  rw [(hF W hW).2] at hlow
  exact le_antisymm hupper hlow
theorem projective_family_cut_degree_of_reduced_charts {n : ℕ}
    (F W : ProjectiveFamily.Family n) (k : ℕ)
    (hF : ProjectiveFamily.IsPure F (k+1)) (hW : ProjectiveFamily.IsPure W k)
    (hWV : (ProjectiveFamily.locus W).Subvariety (ProjectiveFamily.locus F))
    (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
    (havoid : ∀ V ∈ F, ℓ ∉ V.ideal)
    (hpoints : ∀ p, p ∈ (ProjectiveFamily.locus W).points ↔
      p ∈ (ProjectiveFamily.locus F).points ∧ MvPolynomial.eval p.rep ℓ = 0)
    (hℓW : ℓ ∈ (ProjectiveFamily.locus W).ideal)
    (hred : ReducedLinearCutCharts (ProjectiveFamily.locus F) ℓ) :
    ProjectiveFamily.degree W = ProjectiveFamily.degree F := by
  rcases F.eq_empty_or_nonempty with hF0 | hne
  · subst F
    have hW0 : W = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro V hV
      obtain ⟨p, hp⟩ := ProjectiveFamily.irreducible_points_nonempty V (hW V hV).1
      have hpW : p ∈ (ProjectiveFamily.locus W).points := by
        rw [ProjectiveFamily.points_locus]
        exact Set.mem_iUnion.mpr ⟨V, Set.mem_iUnion.mpr ⟨hV, hp⟩⟩
      have hpF := (hpoints p).1 hpW
      simpa only [ProjectiveFamily.points_locus, Finset.notMem_empty,
        Set.iUnion_of_empty, Set.iUnion_empty, Set.mem_empty_iff_false] using hpF.1
    simp [hW0, ProjectiveFamily.degree]
  · have hclear := projective_cut_power_clear_of_reduced_charts
      (ProjectiveFamily.locus F) (ProjectiveFamily.locus W) ℓ hℓ hpoints hred
    have hdeg := (projective_cut_dimension_degree_of_power_clear
      (ProjectiveFamily.locus F) (ProjectiveFamily.locus W) hWV ℓ hℓ hℓW
      (projective_family_cancel_polynomial F (fun V hV => (hF V hV).1) ℓ havoid)
      hclear k (projective_family_locus_dimension F (k+1) hF hne)).2
    rwa [ProjectiveFamily.degree_locus W k hW, ProjectiveFamily.degree_locus F (k+1) hF] at hdeg
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.ProjectiveCutFamilySupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
local instance ddLocal318x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
theorem homogeneous_minimal_prime {n : ℕ} (I Q : Ideal (Poly n))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ))
    (hQ : Q ∈ I.minimalPrimes) :
    Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) := by
  let A := MvPolynomial.homogeneousSubmodule (Fin n) ℂ
  have hIQ : I ≤ Q := hQ.le
  have hcore : I ≤ (Q.homogeneousCore A).toIdeal := by
    rw [← hI.toIdeal_homogeneousCore_eq_self]
    exact Ideal.homogeneousCore_mono A hIQ
  have hback : Q ≤ (Q.homogeneousCore A).toIdeal :=
    hQ.2 ⟨hQ.isPrime.homogeneousCore, hcore⟩ (Ideal.toIdeal_homogeneousCore_le A Q)
  have heq : (Q.homogeneousCore A).toIdeal = Q :=
    le_antisymm (Ideal.toIdeal_homogeneousCore_le A Q) hback
  rw [← heq]
  exact (Q.homogeneousCore A).isHomogeneous
def projectiveVarietyOfHomogeneousPrime {n : ℕ} (Q : Ideal (Poly n))
    (hQ : Q.IsPrime)
    (hhom : Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ))
    (hcoord : ∃ i : Fin n, MvPolynomial.X i ∉ Q) : ProjectiveVariety n where
  ideal := Q
  isRadical := hQ.isRadical
  isHomogeneous := hhom
  isSaturated := by
    intro f hf
    obtain ⟨i, hi⟩ := hcoord
    obtain ⟨r, hr⟩ := hf i
    exact (hQ.mem_or_mem hr).resolve_left (fun hpow => hi (hQ.mem_of_pow_mem r hpow))
theorem projective_family_prime_over_locus {n : ℕ} (F : ProjectiveFamily.Family n)
    (Q : Ideal (Poly n)) (hQ : Q.IsPrime)
    (hIQ : (ProjectiveFamily.locus F).ideal ≤ Q) :
    ∃ V ∈ F, V.ideal ≤ Q := by
  by_contra h
  have hchoice : ∀ V : F, ∃ f : Poly n, f ∈ V.val.ideal ∧ f ∉ Q := by
    intro V
    have hnot : ¬ V.val.ideal ≤ Q := fun hle => h ⟨V.val, V.property, hle⟩
    exact SetLike.not_le_iff_exists.mp hnot
  choose f hfI hfQ using hchoice
  let t := ∏ V : F, f V
  have htI : t ∈ (ProjectiveFamily.locus F).ideal := by
    apply (chart_projective_family_mem F t).2
    intro V hV
    obtain ⟨a, ha⟩ := Finset.dvd_prod_of_mem f (Finset.mem_univ (⟨V,hV⟩ : F))
    change (∏ W : F, f W) = f ⟨V,hV⟩ * a at ha
    rw [show t = f ⟨V,hV⟩ * a from ha]
    exact V.ideal.mul_mem_right a (hfI ⟨V,hV⟩)
  have htQ : ∀ s : Finset F, (∏ V ∈ s, f V) ∉ Q := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hQ.one_notMem
    | @insert V s hV ih =>
      rw [Finset.prod_insert hV]
      exact hQ.mul_notMem (hfQ V) ih
  exact htQ Finset.univ (hIQ htI)
theorem projective_linear_cut_minimal_prime_dimension {n : ℕ}
    (F : ProjectiveFamily.Family n) (k : ℕ) (hF : ProjectiveFamily.IsPure F (k+1))
    (ℓ : Poly n) (havoid : ∀ V ∈ F, ℓ ∉ V.ideal)
    (Q : Ideal (Poly n))
    (hQ : Q ∈ ((ProjectiveFamily.locus F).ideal ⊔ Ideal.span {ℓ}).minimalPrimes) :
    OAI.QuarticPowerFree.affineDimension Q = k+1 := by
  obtain ⟨V, hV, hVQ⟩ := projective_family_prime_over_locus F Q hQ.isPrime
    (le_sup_left.trans hQ.le)
  have hcutQ : Q ∈ (V.ideal ⊔ Ideal.span {ℓ}).minimalPrimes := by
    refine ⟨⟨hQ.isPrime, sup_le hVQ (le_sup_right.trans hQ.le)⟩, ?_⟩
    intro P hP hPQ
    apply hQ.2 ⟨hP.1, ?_⟩ hPQ
    exact sup_le ((projective_family_member_subvariety F V hV).trans
      (le_sup_left.trans hP.2)) (le_sup_right.trans hP.2)
  letI : V.ideal.IsPrime := (hF V hV).1
  letI : Q.IsPrime := hQ.isPrime
  have hdimV : OAI.QuarticPowerFree.affineDimension V.ideal = (k+1)+1 := by
    have hd := V.dimension_cone (ProjectiveFamily.irreducible_points_nonempty V (hF V hV).1)
    simpa only [AffineVariety.dimension, ProjectiveVariety.affineCone, (hF V hV).2] using hd
  exact OAI.QuarticPowerFree.proper_cut_component_dimension V.ideal Q ℓ (havoid V hV) hcutQ hdimV
theorem prime_coordinate_not_mem_of_positive_dimension {n : ℕ}
    (Q : Ideal (Poly n)) (hQ : Q.IsPrime)
    (hpos : 0 < OAI.QuarticPowerFree.affineDimension Q) :
    ∃ i : Fin n, MvPolynomial.X i ∉ Q := by
  obtain ⟨j, _, hj⟩ := OAI.QuarticPowerFree.affineDimension_independent_coordinates Q hQ.ne_top
  let a : Fin (OAI.QuarticPowerFree.affineDimension Q) := ⟨0,hpos⟩
  exact ⟨j a, fun hm => hj.ne_zero a (Ideal.Quotient.eq_zero_iff_mem.mpr hm)⟩
theorem projective_linear_cut_family {n : ℕ} (F : ProjectiveFamily.Family n)
    (k : ℕ) (hF : ProjectiveFamily.IsPure F (k+1))
    (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1) (havoid : ∀ V ∈ F, ℓ ∉ V.ideal) :
    ∃ W : ProjectiveFamily.Family n,
      ProjectiveFamily.IsPure W k ∧
      (ProjectiveFamily.locus W).Subvariety (ProjectiveFamily.locus F) ∧
      (∀ p, p ∈ (ProjectiveFamily.locus W).points ↔
        p ∈ (ProjectiveFamily.locus F).points ∧ MvPolynomial.eval p.rep ℓ = 0) ∧
      ℓ ∈ (ProjectiveFamily.locus W).ideal := by
  let J := (ProjectiveFamily.locus F).ideal ⊔ Ideal.span {ℓ}
  have hspan : (Ideal.span {ℓ}).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) := by
    apply Ideal.homogeneous_span
    rintro f (rfl : f = ℓ)
    exact ⟨1, hℓ⟩
  have hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) :=
    (ProjectiveFamily.locus F).isHomogeneous.sup hspan
  let Qs := {Q : Ideal (Poly n) // Q ∈ J.minimalPrimes}
  letI : Fintype Qs := (Ideal.finite_minimalPrimes_of_isNoetherianRing (Poly n) J).fintype
  have hdim (Q : Qs) : OAI.QuarticPowerFree.affineDimension Q.val = k+1 :=
    projective_linear_cut_minimal_prime_dimension F k hF ℓ havoid Q.val Q.property
  let φ : Qs → ProjectiveVariety n := fun Q =>
    projectiveVarietyOfHomogeneousPrime Q.val Q.property.isPrime
      (homogeneous_minimal_prime J Q.val hJ Q.property)
      (prime_coordinate_not_mem_of_positive_dimension Q.val Q.property.isPrime (by rw [hdim Q]; omega))
  let W := Finset.univ.image φ
  have hφ (Q : Qs) : (φ Q).IsIrreducible ∧ (φ Q).dimension = k := by
    have hirr : (φ Q).IsIrreducible := Q.property.isPrime
    refine ⟨hirr, ?_⟩
    have heq := (φ Q).dimension_cone (ProjectiveFamily.irreducible_points_nonempty (φ Q) hirr)
    change OAI.QuarticPowerFree.affineDimension Q.val = (φ Q).dimension+1 at heq
    rw [hdim Q] at heq
    omega
  have hrep (U : ProjectiveVariety n) (p : ProjectivePoint n) :
      p ∈ U.points ↔ p.rep ∈ U.affineCone.points := by
    simpa only [Projectivization.mk_rep] using
      ProjectiveVariety.mem_points_mk_iff U p.rep p.rep_nonzero
  have hzero (p : ProjectivePoint n) :
      p ∈ (ProjectiveFamily.locus W).points ↔ p.rep ∈ MvPolynomial.zeroLocus ℂ J := by
    rw [ProjectiveFamily.points_locus]
    constructor
    · intro hp
      obtain ⟨U, hU⟩ := Set.mem_iUnion.mp hp
      obtain ⟨hUW, hpU⟩ := Set.mem_iUnion.mp hU
      obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hUW
      have hxQ := (hrep (φ Q) p).1 hpU
      exact fun f hf => hxQ f (Q.property.le hf)
    · intro hp
      let P := MvPolynomial.vanishingIdeal ℂ ({p.rep} : Set (Point n))
      have hJP : J ≤ P := by
        intro f hf
        exact (MvPolynomial.mem_vanishingIdeal_singleton_iff p.rep f).2 (hp f hf)
      obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hJP
      let c : Qs := ⟨Q,hQ⟩
      have hpφ : p ∈ (φ c).points := by
        apply (hrep (φ c) p).2
        intro f hf
        exact (MvPolynomial.mem_vanishingIdeal_singleton_iff p.rep f).1 (hQP hf)
      exact Set.mem_iUnion.mpr ⟨φ c, Set.mem_iUnion.mpr
        ⟨Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, hpφ⟩⟩
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hU
    exact hφ Q
  · intro f hf
    apply (chart_projective_family_mem W f).2
    intro U hU
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hU
    exact Q.property.le (Ideal.mem_sup_left hf)
  · intro p
    rw [hzero p]
    constructor
    · intro hp
      refine ⟨(hrep (ProjectiveFamily.locus F) p).2 (fun f hf => hp f (Ideal.mem_sup_left hf)), ?_⟩
      simpa only [MvPolynomial.aeval_eq_eval] using
        hp ℓ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton ℓ)))
    · rintro ⟨hpF, hpℓ⟩
      have hker : J ≤ RingHom.ker (MvPolynomial.aeval p.rep).toRingHom := by
        apply sup_le
        · exact fun f hf => (hrep (ProjectiveFamily.locus F) p).1 hpF f hf
        · apply Ideal.span_le.mpr
          rintro f (rfl : f = ℓ)
          exact hpℓ
      exact fun f hf => hker hf
  · apply (chart_projective_family_mem W ℓ).2
    intro U hU
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hU
    exact Q.property.le (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton ℓ)))
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.SimultaneousNormalizationSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
local instance ddLocal412x5z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
theorem prime_coordinate_krull_dimension {n : ℕ} (I : Ideal (Poly n)) (hI : I.IsPrime) :
    ringKrullDim (Poly n ⧸ I) = (OAI.QuarticPowerFree.affineDimension I : WithBot ℕ∞) := by
  letI : I.IsPrime := hI
  rw [OAI.PiExponentJets.W24.finiteType_domain_krullDim_eq_trdeg ℂ (Poly n ⧸ I)]
  have ht := OAI.QuarticPowerFree.hilbert_natDegree_eq_trdeg I
    (OAI.QuarticPowerFree.coordinateHilbert I) (OAI.QuarticPowerFree.coordinateHilbert_eventually I)
  rw [← ht]
  simp only [Cardinal.toNat_natCast]
  rfl
theorem coordinate_quotient_dimension_of_minimal_primes {n : ℕ}
    (I : Ideal (Poly n)) (hne : I ≠ ⊤) (k : ℕ)
    (hd : ∀ Q ∈ I.minimalPrimes, ringKrullDim (Poly n ⧸ Q) = (k : WithBot ℕ∞)) :
    ringKrullDim (Poly n ⧸ I) = (k : WithBot ℕ∞) := by
  apply le_antisymm
  · rw [ringKrullDim_quotient, Order.krullDim]
    apply iSup_le
    intro p
    let P := p.head.val.asIdeal
    letI : P.IsPrime := p.head.val.isPrime
    have hIP : I ≤ P := p.head.property
    obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hIP
    let q : LTSeries (PrimeSpectrum.zeroLocus (R := Poly n) Q) :=
      { length := p.length
        toFun := fun i => ⟨(p i).val, hQP.trans (p.head_le i)⟩
        step := fun i => p.step i }
    have hlength : (q.length : WithBot ℕ∞) ≤
        Order.krullDim (PrimeSpectrum.zeroLocus (R := Poly n) Q) := by
      rw [Order.krullDim]
      exact le_iSup (fun r : LTSeries (PrimeSpectrum.zeroLocus (R := Poly n) Q) =>
        (r.length : WithBot ℕ∞)) q
    rw [← ringKrullDim_quotient Q, hd Q hQ] at hlength
    exact hlength
  · obtain ⟨⟨Q, hQ⟩⟩ := Ideal.nonempty_minimalPrimes hne
    have hle := ringKrullDim_le_of_surjective (Ideal.Quotient.factor hQ.le)
      (Ideal.Quotient.factor_surjective hQ.le)
    rwa [hd Q hQ] at hle
theorem projective_family_linear_cut_ne_top {n : ℕ} (F : ProjectiveFamily.Family n)
    (hne : F.Nonempty) (hF : ∀ V ∈ F, V.IsIrreducible)
    (t : Poly n) (ht : t.IsHomogeneous 1) :
    (ProjectiveFamily.locus F).ideal ⊔ Ideal.span {t} ≠ ⊤ := by
  obtain ⟨V, hV⟩ := hne
  obtain ⟨p, hp⟩ := ProjectiveFamily.irreducible_points_nonempty V (hF V hV)
  have hrep : p.rep ∈ V.affineCone.points :=
    (ProjectiveVariety.mem_points_mk_iff V p.rep p.rep_nonzero).mp
      (by simpa only [Projectivization.mk_rep] using hp)
  have hzero : (0 : Point n) ∈ V.affineCone.points := by
    simpa only [zero_smul] using cone_smul_mem V p.rep hrep 0
  have hI : (ProjectiveFamily.locus F).ideal ≤ RingHom.ker (MvPolynomial.aeval (0 : Point n)) := by
    intro f hf
    exact hzero f (projective_family_member_subvariety F V hV hf)
  have ht0 : MvPolynomial.aeval (0 : Point n) t = 0 := by
    have h := Bridges.homogeneous_eval_smul t ht (0 : ℂ) (0 : Point n)
    simpa only [zero_smul, pow_one, zero_mul, MvPolynomial.aeval_eq_eval] using h
  have htI : Ideal.span {t} ≤ RingHom.ker (MvPolynomial.aeval (0 : Point n)) :=
    Ideal.span_le.mpr (by rintro f rfl; exact ht0)
  intro heq
  have hone : (1 : Poly n) ∈ RingHom.ker (MvPolynomial.aeval (0 : Point n)) :=
    (sup_le hI htI) (by rw [heq]; trivial)
  exact one_ne_zero (by simpa only [RingHom.mem_ker, map_one] using hone)
theorem projective_family_linear_cut_krull_dimension {n : ℕ}
    (F : ProjectiveFamily.Family n) (k : ℕ) (hne : F.Nonempty)
    (hF : ProjectiveFamily.IsPure F k)
    (t : Poly n) (ht : t.IsHomogeneous 1) (havoid : ∀ V ∈ F, t ∉ V.ideal) :
    ringKrullDim (Poly n ⧸ ((ProjectiveFamily.locus F).ideal ⊔ Ideal.span {t})) =
      (k : WithBot ℕ∞) := by
  apply coordinate_quotient_dimension_of_minimal_primes _
    (projective_family_linear_cut_ne_top F hne (fun V hV => (hF V hV).1) t ht) k
  intro Q hQ
  obtain ⟨V, hV, hVQ⟩ := projective_family_prime_over_locus F Q hQ.isPrime
    (le_sup_left.trans hQ.le)
  have hcut : Q ∈ (V.ideal ⊔ Ideal.span {t}).minimalPrimes := by
    refine ⟨⟨hQ.isPrime, sup_le hVQ (le_sup_right.trans hQ.le)⟩, ?_⟩
    intro P hP hPQ
    apply hQ.2 ⟨hP.1, ?_⟩ hPQ
    exact sup_le ((projective_family_member_subvariety F V hV).trans
      (le_sup_left.trans hP.2)) (le_sup_right.trans hP.2)
  letI : V.ideal.IsPrime := (hF V hV).1
  letI : Q.IsPrime := hQ.isPrime
  have hdV : OAI.QuarticPowerFree.affineDimension V.ideal = k+1 := by
    have h := V.dimension_cone (ProjectiveFamily.irreducible_points_nonempty V (hF V hV).1)
    simpa only [ProjectiveVariety.affineCone, AffineVariety.dimension, (hF V hV).2] using h
  rw [prime_coordinate_krull_dimension Q hQ.isPrime,
    OAI.QuarticPowerFree.proper_cut_component_dimension V.ideal Q t (havoid V hV) hcut hdV]
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.InfinityParameterSelectionSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
local instance ddLocal413x5z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
def successorCoordinateProjection (n : ℕ) : LinearProjection (n+1) n :=
  LinearMap.pi fun i : Fin n => LinearMap.proj i.succ
theorem successorCoordinateProjection_single_zero (n : ℕ) :
    successorCoordinateProjection n (Pi.single 0 1) = 0 := by
  ext i
  simp [successorCoordinateProjection, Pi.single_apply]
theorem successorCoordinateProjection_single_succ {n : ℕ} (i : Fin n) :
    successorCoordinateProjection n (Pi.single i.succ 1) = Pi.single i 1 := by
  ext j
  simp [successorCoordinateProjection, Pi.single_apply]
theorem linearCoordinate_comp_successorProjection {n s : ℕ}
    (ψ : LinearProjection n s) (j : Fin s) :
    linearCoordinate (ψ.comp (successorCoordinateProjection n)) j =
      MvPolynomial.rename Fin.succ (linearCoordinate ψ j) := by
  unfold linearCoordinate
  rw [Fin.sum_univ_succ]
  simp only [LinearMap.comp_apply, successorCoordinateProjection_single_zero,
    map_zero, Pi.zero_apply, MvPolynomial.C_0, zero_mul, zero_add,
    successorCoordinateProjection_single_succ]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
theorem quotient_successor_linearCoordinate_eq_sum {n s : ℕ}
    (I : Ideal (Poly (n+1))) (ψ : LinearProjection n s) (j : Fin s) :
    Ideal.Quotient.mk I (MvPolynomial.rename Fin.succ (linearCoordinate ψ j)) =
      ∑ i : Fin n, ψ (Pi.single i 1) j • Ideal.Quotient.mk I (MvPolynomial.X i.succ) := by
  rw [← linearCoordinate_comp_successorProjection, quotient_linearCoordinate_eq_sum,
    Fin.sum_univ_succ]
  simp only [LinearMap.comp_apply, successorCoordinateProjection_single_zero,
    map_zero, Pi.zero_apply, zero_smul, zero_add, successorCoordinateProjection_single_succ]
theorem infinity_quotient_linear_normalization {n k : ℕ}
    (I : Ideal (Poly (n+1)))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ))
    (hne : I ≠ ⊤) (hzero : MvPolynomial.X 0 ∈ I)
    (hd : ringKrullDim (Poly (n+1) ⧸ I) = (k : WithBot ℕ∞)) :
    ∃ ψ : LinearProjection n k, Function.Surjective ψ ∧
      Function.Injective (MvPolynomial.aeval (R := ℂ) (fun j =>
        Ideal.Quotient.mk I (MvPolynomial.rename Fin.succ (linearCoordinate ψ j)))) ∧
      (MvPolynomial.aeval (R := ℂ) (fun j =>
        Ideal.Quotient.mk I (MvPolynomial.rename Fin.succ (linearCoordinate ψ j)))).Finite := by
  obtain ⟨s, _, z, _, hz, hi, hf⟩ := homogeneous_quotient_linear_normalization I hI hne
  have hs : s = k := by
    have he : (s : WithBot ℕ∞) = (k : WithBot ℕ∞) :=
      (homogeneous_normalization_dimension I z hi hf).symm.trans hd
    exact_mod_cast he
  subst s
  let x : Fin n → Poly (n+1) ⧸ I := fun i => Ideal.Quotient.mk I (MvPolynomial.X i.succ)
  have hz0 : Ideal.Quotient.mk I (MvPolynomial.X 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hzero
  have hspan : Submodule.span ℂ
      (Set.range (fun i : Fin (n+1) => Ideal.Quotient.mk I (MvPolynomial.X i))) ≤
        Submodule.span ℂ (Set.range x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero =>
      change Ideal.Quotient.mk I (MvPolynomial.X 0) ∈ Submodule.span ℂ (Set.range x)
      rw [hz0]
      exact Submodule.zero_mem _
    | succ i => exact Submodule.subset_span (Set.mem_range_self i)
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hspan (hz j))
  let ψ : LinearProjection n k := Matrix.mulVecLin c
  have hcoeff (j : Fin k) (i : Fin n) : ψ (Pi.single i 1) j = c j i := by
    exact congrFun (Matrix.mulVec_single_one c i) j
  have hψ (j : Fin k) :
      Ideal.Quotient.mk I (MvPolynomial.rename Fin.succ (linearCoordinate ψ j)) = z j := by
    rw [quotient_successor_linearCoordinate_eq_sum]
    simpa only [hcoeff] using hc j
  have hψfull (j : Fin k) :
      Ideal.Quotient.mk I (linearCoordinate (ψ.comp (successorCoordinateProjection n)) j) = z j := by
    rw [linearCoordinate_comp_successorProjection]
    exact hψ j
  have hsurjfull := quotient_parameters_projection_surjective I z
    (ψ.comp (successorCoordinateProjection n)) hψfull hi
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨v, hv⟩ := hsurjfull y
    exact ⟨successorCoordinateProjection n v, hv⟩
  have he : (fun j => Ideal.Quotient.mk I
      (MvPolynomial.rename Fin.succ (linearCoordinate ψ j))) = z := funext hψ
  exact ⟨ψ, hsurj, by rwa [he], by rwa [he]⟩
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.AffineFiniteNormalizationSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
local instance ddLocal414x5z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
theorem projectiveClosure_homogenizing_coordinate_not_mem {n : ℕ}
    (V : AffineVariety n) (hne : V.ideal ≠ ⊤) :
    MvPolynomial.X (0 : Fin (n+1)) ∉ (projectiveClosure V).ideal := by
  intro hx
  have h := projectiveClosure_aeval_mem V (MvPolynomial.X 0) hx
  have hone : (1 : Poly n) ∈ V.ideal := by
    simpa only [MvPolynomial.aeval_X, Fin.cons_zero] using h
  exact hne (V.ideal.eq_top_of_isUnit_mem hone isUnit_one)
theorem nonempty_family_infinity_normalized_linear_projection {n k : ℕ}
    (F : AffineFamily.Family n) (hne : F.Nonempty) (hF : AffineFamily.IsPure F k) :
    ∃ ψ : LinearProjection n k, Function.Surjective ψ ∧
      ∀ V ∈ F, (MvPolynomial.aeval (R := ℂ) (fun i =>
        Ideal.Quotient.mk ((projectiveClosure V).ideal ⊔ Ideal.span {MvPolynomial.X 0})
          (MvPolynomial.rename Fin.succ (linearCoordinate ψ i)))).Finite := by
  let H : ProjectiveFamily.Family (n+1) := F.image projectiveClosure
  have hHne : H.Nonempty := Finset.image_nonempty.mpr hne
  have hHpure : ProjectiveFamily.IsPure H k := by
    intro W hW
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW
    exact ⟨projectiveClosure_isIrreducible V (hF V hV).1,
      (projectiveClosure_dimension V (V.points_nonempty_of_isIrreducible (hF V hV).1)).trans
        (hF V hV).2⟩
  have havoid : ∀ W ∈ H, MvPolynomial.X 0 ∉ W.ideal := by
    intro W hW
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW
    exact projectiveClosure_homogenizing_coordinate_not_mem V (hF V hV).1.ne_top
  let J := (ProjectiveFamily.locus H).ideal ⊔ Ideal.span {MvPolynomial.X 0}
  have hJhom : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ) :=
    (ProjectiveFamily.locus H).isHomogeneous.sup (Ideal.homogeneous_span _ _
      (by rintro f rfl; exact ⟨1, MvPolynomial.isHomogeneous_X ℂ 0⟩))
  have hJne : J ≠ ⊤ := projective_family_linear_cut_ne_top H hHne
    (fun W hW => (hHpure W hW).1) _ (MvPolynomial.isHomogeneous_X ℂ 0)
  have hJdim : ringKrullDim (Poly (n+1) ⧸ J) = (k : WithBot ℕ∞) :=
    projective_family_linear_cut_krull_dimension H k hHne hHpure _
      (MvPolynomial.isHomogeneous_X ℂ 0) havoid
  obtain ⟨ψ, hψ, _, hfinite⟩ := infinity_quotient_linear_normalization J hJhom hJne
    (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))) hJdim
  refine ⟨ψ, hψ, ?_⟩
  intro V hV
  have hJV : J ≤ (projectiveClosure V).ideal ⊔ Ideal.span {MvPolynomial.X 0} :=
    sup_le_sup (projective_family_member_subvariety H (projectiveClosure V)
      (Finset.mem_image.mpr ⟨V, hV, rfl⟩)) le_rfl
  let q := Ideal.Quotient.factorₐ ℂ hJV
  have hq : Function.Surjective q := Ideal.Quotient.factor_surjective hJV
  have he : q.comp (MvPolynomial.aeval (R := ℂ) (fun i => Ideal.Quotient.mk J
        (MvPolynomial.rename Fin.succ (linearCoordinate ψ i)))) =
      MvPolynomial.aeval (R := ℂ) (fun i =>
        Ideal.Quotient.mk ((projectiveClosure V).ideal ⊔ Ideal.span {MvPolynomial.X 0})
          (MvPolynomial.rename Fin.succ (linearCoordinate ψ i))) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    rfl
  have h := (AlgHom.Finite.of_surjective q hq).comp hfinite
  rw [he] at h
  exact h
theorem coordinate_projection_surjective {n k : ℕ} (hk : k ≤ n) :
    ∃ ψ : LinearProjection n k, Function.Surjective ψ := by
  let ψ : LinearProjection n k := LinearMap.pi fun i : Fin k => LinearMap.proj (Fin.castLE hk i)
  refine ⟨ψ, ?_⟩
  intro y
  let x : Point n := fun i => if hi : i.val < k then y ⟨i.val, hi⟩ else 0
  refine ⟨x, ?_⟩
  ext i
  simp [ψ, x]
theorem family_infinity_normalized_linear_projection {n k : ℕ}
    (F : AffineFamily.Family n) (hk : k ≤ n) (hF : AffineFamily.IsPure F k) :
    ∃ ψ : LinearProjection n k, Function.Surjective ψ ∧
      ∀ V ∈ F, (MvPolynomial.aeval (R := ℂ) (fun i =>
        Ideal.Quotient.mk ((projectiveClosure V).ideal ⊔ Ideal.span {MvPolynomial.X 0})
          (MvPolynomial.rename Fin.succ (linearCoordinate ψ i)))).Finite := by
  by_cases hne : F.Nonempty
  · exact nonempty_family_infinity_normalized_linear_projection F hne hF
  · obtain ⟨ψ, hψ⟩ := coordinate_projection_surjective hk
    exact ⟨ψ, hψ, fun V hV => False.elim (hne ⟨V, hV⟩)⟩
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.NormalizationRankSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
local instance ddLocal423x5z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
theorem finite_polynomial_map_injective_of_dimension {s : ℕ} {A : Type*}
    [CommRing A] (g : Poly s →+* A) (hf : g.Finite)
    (hd : ringKrullDim A = (s : WithBot ℕ∞)) : Function.Injective g := by
  let K := RingHom.ker g
  have he : (RingHom.kerLift g).comp (Ideal.Quotient.mk K) = g := by
    exact RingHom.ext (fun p => RingHom.kerLift_mk g p)
  have hi : (RingHom.kerLift g).IsIntegral := by
    intro a
    apply RingHom.IsIntegralElem.of_comp (f := Ideal.Quotient.mk K)
    rw [he]
    exact hf.to_isIntegral a
  have hKdim := OAI.PiExponentJets.W24.ringKrullDim_eq_of_integral_injective
    (RingHom.kerLift g) (RingHom.kerLift_injective g) hi
  rw [RingHom.injective_iff_ker_eq_bot]
  apply eq_bot_iff.mpr
  intro p hp
  change p = 0
  by_contra hp0
  have h := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk K)
    Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_iff_ne_zero.mpr hp0)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  rw [← hKdim, hd, MvPolynomial.ringKrullDim_of_isNoetherianRing] at h
  simp only [ringKrullDim_eq_zero_of_field, ENat.card_eq_coe_natCard,
    Nat.card_fin, zero_add, WithBot.coe_natCast] at h
  have hbad : s + 1 ≤ s := by exact_mod_cast h
  omega
theorem projective_finite_linear_degree_eq_rank {n k : ℕ}
    (V : ProjectiveVariety n) (hV : V.IsIrreducible)
    (g : Poly (k+1) →ₐ[ℂ] (Poly n ⧸ V.ideal))
    (hg : Function.Injective g) (hf : g.Finite)
    (hlin : ∀ i, ∃ l : Poly n,
      l.IsHomogeneous 1 ∧ g (MvPolynomial.X i) = Ideal.Quotient.mk V.ideal l) :
    let _ := g.toRingHom.toAlgebra
    let _ : Module (Poly (k+1)) (Poly n ⧸ V.ideal) := g.toRingHom.toAlgebra.toModule
    V.dimension = k ∧
      V.degree = (Module.finrank (Poly (k+1)) (Poly n ⧸ V.ideal) : ℚ) := by
  letI : V.ideal.IsPrime := hV
  letI := g.toRingHom.toAlgebra
  letI : Module (Poly (k+1)) (Poly n ⧸ V.ideal) := g.toRingHom.toAlgebra.toModule
  letI : SMul (Poly (k+1)) (Poly n ⧸ V.ideal) := g.toRingHom.toAlgebra.toSMul
  letI : IsScalarTower ℂ (Poly (k+1)) (Poly n ⧸ V.ideal) := IsScalarTower.of_algHom g
  letI : Module.Finite (Poly (k+1)) (Poly n ⧸ V.ideal) := hf
  letI : Module.IsTorsionFree (Poly (k+1)) (Poly n ⧸ V.ideal) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  letI : GradedAlgebra (OAI.PiExponentJets.W64.quotientSection V.ideal) :=
    homogeneousQuotientGrading V.ideal V.isHomogeneous
  letI : SetLike.GradedSMul (MvPolynomial.homogeneousSubmodule (Fin (k+1)) ℂ)
      (OAI.PiExponentJets.W64.quotientSection V.ideal) :=
    OAI.Erdos970.WeightedTorusJets.Geometry.linear_quotient_map_gradedSMul V.ideal g hlin
  have hdim (D : ℕ) :
      Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin (k+1)) ℂ D) =
        (D+k).choose k := by
    rw [OAI.PiExponentJets.W64.homogeneousSection_finrank,
      OAI.PiExponentJets.W64.card_exponents_degree, Fintype.card_fin, Nat.multichoose_eq]
    have he : k+1+D-1 = k+D := by omega
    rw [he, Nat.add_comm k D, Nat.choose_symm_add]
  have hP : ∀ᶠ D : ℕ in Filter.atTop,
      (Module.finrank ℂ (OAI.PiExponentJets.W64.quotientSection V.ideal D) : ℚ) =
        V.hilbertPolynomial.eval (D : ℚ) := by
    obtain ⟨N, hN⟩ := V.hilbert_eventually
    filter_upwards [Filter.eventually_gt_atTop N] with D hD
    exact hN D hD
  obtain ⟨hd, hdeg⟩ :=
    OAI.Erdos970.WeightedTorusJets.Geometry.hilbertPolynomial_degree_coefficient_eq_rank
      (MvPolynomial.homogeneousSubmodule (Fin (k+1)) ℂ)
      (OAI.PiExponentJets.W64.quotientSection V.ideal)
      (a := MvPolynomial.X 0) (MvPolynomial.X_ne_zero _)
      (MvPolynomial.isHomogeneous_X ℂ 0) k hdim V.hilbertPolynomial hP
  refine ⟨hd, ?_⟩
  change V.hilbertPolynomial.coeff V.dimension * (V.dimension.factorial : ℚ) = _
  change V.hilbertPolynomial.coeff V.hilbertPolynomial.natDegree *
    (V.hilbertPolynomial.natDegree.factorial : ℚ) = _
  rw [Polynomial.coeff_natDegree, hd, mul_comm]
  exact hdeg
def coneNormalizationMap {n k : ℕ} (V : AffineVariety n) (ψ : LinearProjection n k) :
    Poly (k+1) →ₐ[ℂ] (Poly (n+1) ⧸ (projectiveClosure V).ideal) :=
  MvPolynomial.aeval (R := ℂ)
    (Fin.cons (Ideal.Quotient.mk (projectiveClosure V).ideal (MvPolynomial.X 0))
      (fun i => Ideal.Quotient.mk (projectiveClosure V).ideal
        (MvPolynomial.rename Fin.succ (linearCoordinate ψ i))))
theorem coneNormalizationMap_finite {n k : ℕ} (V : AffineVariety n)
    (ψ : LinearProjection n k)
    (hf : (MvPolynomial.aeval (R := ℂ) (fun i =>
      Ideal.Quotient.mk ((projectiveClosure V).ideal ⊔ Ideal.span {MvPolynomial.X 0})
        (MvPolynomial.rename Fin.succ (linearCoordinate ψ i)))).Finite) :
    (coneNormalizationMap V ψ).Finite := by
  exact homogeneous_finite_parameters_from_coordinate_cut
    (projectiveClosure V).ideal (projectiveClosure V).isHomogeneous
    (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X ℂ 0)
    (fun i => MvPolynomial.rename Fin.succ (linearCoordinate ψ i))
    (fun i => (linearCoordinate_homogeneous ψ i).rename_isHomogeneous) hf
theorem coneNormalizationMap_linear {n k : ℕ} (V : AffineVariety n)
    (ψ : LinearProjection n k) :
    ∀ i, ∃ l : Poly (n+1), l.IsHomogeneous 1 ∧
      coneNormalizationMap V ψ (MvPolynomial.X i) =
        Ideal.Quotient.mk (projectiveClosure V).ideal l := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨MvPolynomial.X 0, MvPolynomial.isHomogeneous_X ℂ 0, by
      simp only [coneNormalizationMap, MvPolynomial.aeval_X, Fin.cons_zero]⟩
  · exact ⟨MvPolynomial.rename Fin.succ (linearCoordinate ψ j),
      (linearCoordinate_homogeneous ψ j).rename_isHomogeneous, by
        simp only [coneNormalizationMap, MvPolynomial.aeval_X, Fin.cons_succ]⟩
theorem coneNormalizationMap_injective {n k : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hd : V.dimension = k) (ψ : LinearProjection n k)
    (hf : (coneNormalizationMap V ψ).Finite) :
    Function.Injective (coneNormalizationMap V ψ) := by
  have hPV := projectiveClosure_isIrreducible V hV
  have hne := V.points_nonempty_of_isIrreducible hV
  have hdP := projectiveClosure_dimension V hne
  have hdcone := (projectiveClosure V).dimension_cone
    (ProjectiveFamily.irreducible_points_nonempty _ hPV)
  apply finite_polynomial_map_injective_of_dimension (coneNormalizationMap V ψ).toRingHom hf
  rw [prime_coordinate_krull_dimension _ hPV]
  change ((projectiveClosure V).affineCone.dimension : WithBot ℕ∞) = _
  simpa only [hdP, hd] using congrArg (fun d : ℕ => (d : WithBot ℕ∞)) hdcone
theorem infinity_normalization_degree_eq_cone_rank {n k : ℕ}
    (V : AffineVariety n) (hV : V.IsIrreducible) (hd : V.dimension = k)
    (ψ : LinearProjection n k)
    (hf : (MvPolynomial.aeval (R := ℂ) (fun i =>
      Ideal.Quotient.mk ((projectiveClosure V).ideal ⊔ Ideal.span {MvPolynomial.X 0})
        (MvPolynomial.rename Fin.succ (linearCoordinate ψ i)))).Finite) :
    let g := coneNormalizationMap V ψ
    let _ := g.toRingHom.toAlgebra
    let _ : Module (Poly (k+1)) (Poly (n+1) ⧸ (projectiveClosure V).ideal) :=
      g.toRingHom.toAlgebra.toModule
    V.degree = (Module.finrank (Poly (k+1))
      (Poly (n+1) ⧸ (projectiveClosure V).ideal) : ℚ) := by
  have hfinite := coneNormalizationMap_finite V ψ hf
  have h := (projective_finite_linear_degree_eq_rank (projectiveClosure V)
    (projectiveClosure_isIrreducible V hV) (coneNormalizationMap V ψ)
    (coneNormalizationMap_injective V hV hd ψ hfinite) hfinite
    (coneNormalizationMap_linear V ψ)).2
  simpa only [projectiveClosure_degree] using h
def coneNormalizationRank {n k : ℕ} (V : AffineVariety n) (ψ : LinearProjection n k) : ℕ :=
  let g := coneNormalizationMap V ψ
  letI := g.toRingHom.toAlgebra
  letI : Module (Poly (k+1)) (Poly (n+1) ⧸ (projectiveClosure V).ideal) :=
    g.toRingHom.toAlgebra.toModule
  Module.finrank (Poly (k+1)) (Poly (n+1) ⧸ (projectiveClosure V).ideal)
theorem infinity_normalization_rank_eq_degree {n k : ℕ}
    (V : AffineVariety n) (hV : V.IsIrreducible) (hd : V.dimension = k)
    (ψ : LinearProjection n k)
    (hf : (MvPolynomial.aeval (R := ℂ) (fun i =>
      Ideal.Quotient.mk ((projectiveClosure V).ideal ⊔ Ideal.span {MvPolynomial.X 0})
        (MvPolynomial.rename Fin.succ (linearCoordinate ψ i)))).Finite) :
    (coneNormalizationRank V ψ : ℚ) = V.degree :=
  (infinity_normalization_degree_eq_cone_rank V hV hd ψ hf).symm
theorem finite_affine_projection_pullback_injective {n k : ℕ}
    (V : AffineVariety n) (hV : V.IsIrreducible) (hd : V.dimension = k)
    (φ : AffineProjection n k) (hf : FiniteAffineProjection φ V) :
    Function.Injective ((Ideal.Quotient.mkₐ ℂ V.ideal).comp φ.pullback) := by
  apply finite_polynomial_map_injective_of_dimension
    ((Ideal.Quotient.mkₐ ℂ V.ideal).comp φ.pullback).toRingHom hf
  rw [prime_coordinate_krull_dimension _ hV]
  simpa only [hd]
theorem finite_affine_projection_image_ideal_bot {n k : ℕ}
    (V : AffineVariety n) (hV : V.IsIrreducible) (hd : V.dimension = k)
    (φ : AffineProjection n k) (hf : FiniteAffineProjection φ V) :
    (φ.image V).ideal = ⊥ := by
  let g := (Ideal.Quotient.mkₐ ℂ V.ideal).comp φ.pullback
  have hg := finite_affine_projection_pullback_injective V hV hd φ hf
  ext p
  change φ.pullback p ∈ V.ideal ↔ p = 0
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change g p = 0 ↔ p = 0
  exact map_eq_zero_iff g.toRingHom hg
theorem zeroDim_linear_projection_generic_degree {n : ℕ}
    (V : AffineVariety n) (hV : V.IsIrreducible) (hd : V.dimension = 0)
    (ψ : LinearProjection n 0) :
    ∃ r : ℕ, (r : ℚ) = V.degree ∧
      (⟨ψ, 0⟩ : AffineProjection n 0).GenericallyFiniteOfDegree V r := by
  obtain ⟨x, hx, hdeg⟩ := zeroDim_irreducible_data V hV hd
  let φ : AffineProjection n 0 := ⟨ψ, 0⟩
  refine ⟨1, hdeg.symm, by decide, 1, ?_, ?_⟩
  · have hprime := φ.image_irreducible V hV
    exact hprime.one_notMem
  · intro y _ _
    have hfiber : φ.fiber V y = {x} := by
      ext z
      change (z ∈ V.points ∧ φ.apply z = y) ↔ z ∈ ({x} : Set (Point n))
      rw [hx]
      exact ⟨And.left, fun hz => ⟨hz, Subsingleton.elim _ _⟩⟩
    rw [hfiber]
    exact ⟨Set.finite_singleton x, Set.ncard_singleton x⟩
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.NormalizationSpecializationSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
local instance ddLocal426x5z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
def normalizationDehomogenize {n : ℕ} : Poly (n+1) →ₐ[ℂ] Poly n :=
  MvPolynomial.aeval (Fin.cons (1 : Poly n) MvPolynomial.X)
theorem normalizationDehomogenize_projectiveHomogenize {n : ℕ}
    (D : ℕ) (f : Poly n) (hf : f.totalDegree ≤ D) :
    normalizationDehomogenize (projectiveHomogenize D f) = f := by
  simp only [normalizationDehomogenize, projectiveHomogenize, map_sum, map_mul,
    map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_rename,
    Function.comp_def, Fin.cons_zero, Fin.cons_succ, one_pow, one_mul,
    MvPolynomial.aeval_X_left_apply]
  exact chart_components_sum f hf
theorem normalizationDehomogenize_homogeneous_zero {n D : ℕ}
    (f : Poly (n+1)) (hf : f.IsHomogeneous D)
    (hz : normalizationDehomogenize f = 0) : f = 0 := by
  by_contra hne
  obtain ⟨c, hc⟩ :=
    OAI.Erdos970.WeightedTorusJets.LinearNormalization.exists_eval_cons_one_ne_zero hf hne
  have h := congrArg (MvPolynomial.aeval c) hz
  have he : (MvPolynomial.aeval c).comp (normalizationDehomogenize (n := n)) =
      MvPolynomial.aeval (Fin.cons 1 c) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i using Fin.cases <;>
      simp [normalizationDehomogenize, AlgHom.comp_apply]
  have hzero : MvPolynomial.aeval (Fin.cons 1 c) f = 0 := by
    simpa only [← he, AlgHom.comp_apply, map_zero] using h
  exact hc (by simpa only [MvPolynomial.aeval_eq_eval] using hzero)
def affineNormalizationMap {n k : ℕ} (V : AffineVariety n) (ψ : LinearProjection n k) :
    Poly k →ₐ[ℂ] (Poly n ⧸ V.ideal) :=
  MvPolynomial.aeval (fun i => Ideal.Quotient.mk V.ideal (linearCoordinate ψ i))
def coneCoordinateMap {n k : ℕ} (ψ : LinearProjection n k) :
    Poly (k+1) →ₐ[ℂ] Poly (n+1) :=
  MvPolynomial.aeval (Fin.cons (MvPolynomial.X 0)
    (fun i => MvPolynomial.rename Fin.succ (linearCoordinate ψ i)))
theorem coneCoordinateMap_homogeneous {n k D : ℕ} (ψ : LinearProjection n k)
    (f : Poly (k+1)) (hf : f.IsHomogeneous D) :
    (coneCoordinateMap ψ f).IsHomogeneous D := by
  let v : Fin (k+1) → Poly (n+1) := Fin.cons (MvPolynomial.X 0)
    (fun j => MvPolynomial.rename Fin.succ (linearCoordinate ψ j))
  have hlin : ∀ i : Fin (k+1), (v i).IsHomogeneous 1 := by
    intro i
    cases i using Fin.cases with
    | zero => exact MvPolynomial.isHomogeneous_X ℂ 0
    | succ j => exact (linearCoordinate_homogeneous ψ j).rename_isHomogeneous
  simpa only [coneCoordinateMap, one_mul] using hf.aeval v hlin
theorem coneCoordinateMap_quotient {n k : ℕ} (V : AffineVariety n)
    (ψ : LinearProjection n k) (f : Poly (k+1)) :
    Ideal.Quotient.mk (projectiveClosure V).ideal (coneCoordinateMap ψ f) =
      coneNormalizationMap V ψ f := by
  have he : (Ideal.Quotient.mkₐ ℂ (projectiveClosure V).ideal).comp
      (coneCoordinateMap ψ) = coneNormalizationMap V ψ := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i using Fin.cases <;>
      simp only [coneCoordinateMap, coneNormalizationMap, AlgHom.comp_apply,
        MvPolynomial.aeval_X, Fin.cons_zero, Fin.cons_succ, Ideal.Quotient.mkₐ_eq_mk]
  exact congrArg (fun g => g f) he
theorem normalization_dehomogenization_comp {n k : ℕ} (V : AffineVariety n)
    (ψ : LinearProjection n k) :
    (projectiveClosureDehomogenization V).comp (coneNormalizationMap V ψ) =
      (affineNormalizationMap V ψ).comp (normalizationDehomogenize (n := k)) := by
  apply MvPolynomial.algHom_ext
  intro i
  cases i using Fin.cases <;>
    simp only [AlgHom.comp_apply, coneNormalizationMap, affineNormalizationMap,
      normalizationDehomogenize, MvPolynomial.aeval_X, Fin.cons_zero, Fin.cons_succ,
      projectiveClosureDehomogenization_mk, map_one, MvPolynomial.aeval_rename,
      Function.comp_def, MvPolynomial.aeval_X_left_apply]
def affineNormalizationRank {n k : ℕ} (V : AffineVariety n) (ψ : LinearProjection n k) : ℕ :=
  let g := affineNormalizationMap V ψ
  letI := g.toRingHom.toAlgebra
  letI : Module (Poly k) (Poly n ⧸ V.ideal) := g.toRingHom.toAlgebra.toModule
  Module.finrank (Poly k) (Poly n ⧸ V.ideal)
theorem affineNormalizationMap_finite_of_cone {n k : ℕ}
    (V : AffineVariety n) (ψ : LinearProjection n k)
    (hf : (coneNormalizationMap V ψ).Finite) : (affineNormalizationMap V ψ).Finite := by
  have h := affine_finite_parameters_from_projective_cone V
    (fun i => MvPolynomial.rename Fin.succ (linearCoordinate ψ i)) hf
  simpa only [affineNormalizationMap, MvPolynomial.aeval_rename, Function.comp_def, Fin.cons_succ,
    MvPolynomial.aeval_X_left_apply] using h
theorem normalization_common_degree_independent_dehomogenize {n k r D : ℕ}
    (V : AffineVariety n) (ψ : LinearProjection n k)
    (w : Fin r → Poly (n+1)) (hw : ∀ i, (w i).IsHomogeneous D)
    (hli : letI := (coneNormalizationMap V ψ).toRingHom.toAlgebra
      letI : Module (Poly (k+1)) (Poly (n+1) ⧸ (projectiveClosure V).ideal) :=
        (coneNormalizationMap V ψ).toRingHom.toAlgebra.toModule
      LinearIndependent (Poly (k+1))
        (fun i => Ideal.Quotient.mk (projectiveClosure V).ideal (w i))) :
    letI := (affineNormalizationMap V ψ).toRingHom.toAlgebra
    letI : Module (Poly k) (Poly n ⧸ V.ideal) :=
      (affineNormalizationMap V ψ).toRingHom.toAlgebra.toModule
    LinearIndependent (Poly k)
      (fun i => Ideal.Quotient.mk V.ideal (normalizationDehomogenize (w i))) := by
  letI := (coneNormalizationMap V ψ).toRingHom.toAlgebra
  letI : Module (Poly (k+1)) (Poly (n+1) ⧸ (projectiveClosure V).ideal) :=
    (coneNormalizationMap V ψ).toRingHom.toAlgebra.toModule
  letI : SMul (Poly (k+1)) (Poly (n+1) ⧸ (projectiveClosure V).ideal) :=
    (coneNormalizationMap V ψ).toRingHom.toAlgebra.toSMul
  letI := (affineNormalizationMap V ψ).toRingHom.toAlgebra
  letI : Module (Poly k) (Poly n ⧸ V.ideal) :=
    (affineNormalizationMap V ψ).toRingHom.toAlgebra.toModule
  letI : SMul (Poly k) (Poly n ⧸ V.ideal) :=
    (affineNormalizationMap V ψ).toRingHom.toAlgebra.toSMul
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let E := Finset.univ.sup (fun j => (c j).totalDegree)
  let C : Fin r → Poly (k+1) := fun j => projectiveHomogenize E (c j)
  have hC (j) : (C j).IsHomogeneous E := projectiveHomogenize_homogeneous E (c j)
  have hCd (j) : normalizationDehomogenize (C j) = c j :=
    normalizationDehomogenize_projectiveHomogenize E (c j)
      (by
        dsimp [E]
        exact Finset.le_sup (f := fun j : Fin r => (c j).totalDegree) (Finset.mem_univ j))
  have hbase (j) : projectiveClosureDehomogenization V (coneNormalizationMap V ψ (C j)) =
      affineNormalizationMap V ψ (c j) := by
    have h := congrArg (fun g => g (C j)) (normalization_dehomogenization_comp V ψ)
    simpa only [AlgHom.comp_apply, hCd] using h
  let p : Poly (n+1) := ∑ j, coneCoordinateMap ψ (C j) * w j
  have hp : p.IsHomogeneous (E+D) := by
    apply MvPolynomial.IsHomogeneous.sum
    intro j _
    exact (coneCoordinateMap_homogeneous ψ _ (hC j)).mul (hw j)
  have hzero : projectiveClosureDehomogenization V
      (Ideal.Quotient.mk (projectiveClosure V).ideal p) = 0 := by
    simp only [p, map_sum, map_mul, coneCoordinateMap_quotient, hbase,
      projectiveClosureDehomogenization_mk]
    exact hc
  have hpI : p ∈ (projectiveClosure V).ideal :=
    (projectiveClosure_homogeneous_mem V p hp).mpr
      (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
  have hrel : ∑ j, C j • Ideal.Quotient.mk (projectiveClosure V).ideal (w j) = 0 := by
    change ∑ j, coneNormalizationMap V ψ (C j) *
      Ideal.Quotient.mk (projectiveClosure V).ideal (w j) = 0
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hpI
    simpa only [p, map_sum, map_mul, coneCoordinateMap_quotient] using h
  have hCi := Fintype.linearIndependent_iff.mp hli C hrel i
  simpa only [hCd, map_zero] using congrArg normalizationDehomogenize hCi
theorem normalization_common_degree_independent_of_dehomogenize {n k r D : ℕ}
    (V : AffineVariety n) (ψ : LinearProjection n k)
    (w : Fin r → Poly (n+1)) (hw : ∀ i, (w i).IsHomogeneous D)
    (hli : letI := (affineNormalizationMap V ψ).toRingHom.toAlgebra
      letI : Module (Poly k) (Poly n ⧸ V.ideal) :=
        (affineNormalizationMap V ψ).toRingHom.toAlgebra.toModule
      LinearIndependent (Poly k)
        (fun i => Ideal.Quotient.mk V.ideal (normalizationDehomogenize (w i)))) :
    letI := (coneNormalizationMap V ψ).toRingHom.toAlgebra
    letI : Module (Poly (k+1)) (Poly (n+1) ⧸ (projectiveClosure V).ideal) :=
      (coneNormalizationMap V ψ).toRingHom.toAlgebra.toModule
    LinearIndependent (Poly (k+1))
      (fun i => Ideal.Quotient.mk (projectiveClosure V).ideal (w i)) := by
  letI := (coneNormalizationMap V ψ).toRingHom.toAlgebra
  letI : Module (Poly (k+1)) (Poly (n+1) ⧸ (projectiveClosure V).ideal) :=
    (coneNormalizationMap V ψ).toRingHom.toAlgebra.toModule
  letI : SMul (Poly (k+1)) (Poly (n+1) ⧸ (projectiveClosure V).ideal) :=
    (coneNormalizationMap V ψ).toRingHom.toAlgebra.toSMul
  letI := (affineNormalizationMap V ψ).toRingHom.toAlgebra
  letI : Module (Poly k) (Poly n ⧸ V.ideal) :=
    (affineNormalizationMap V ψ).toRingHom.toAlgebra.toModule
  letI : SMul (Poly k) (Poly n ⧸ V.ideal) :=
    (affineNormalizationMap V ψ).toRingHom.toAlgebra.toSMul
  let 𝓜 := OAI.PiExponentJets.W64.quotientSection (projectiveClosure V).ideal
  letI : GradedAlgebra 𝓜 :=
    homogeneousQuotientGrading (projectiveClosure V).ideal (projectiveClosure V).isHomogeneous
  letI : SetLike.GradedSMul (MvPolynomial.homogeneousSubmodule (Fin (k+1)) ℂ) 𝓜 :=
    OAI.Erdos970.WeightedTorusJets.Geometry.linear_quotient_map_gradedSMul _
      (coneNormalizationMap V ψ) (coneNormalizationMap_linear V ψ)
  have hmem (j) : Ideal.Quotient.mk (projectiveClosure V).ideal (w j) ∈ 𝓜 D :=
    ⟨w j, hw j, rfl⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hrel (d : ℕ) : ∑ j, (MvPolynomial.homogeneousComponent d (c j)) •
      Ideal.Quotient.mk (projectiveClosure V).ideal (w j) = 0 := by
    have he (j) :
        (DirectSum.decompose 𝓜 (c j • Ideal.Quotient.mk (projectiveClosure V).ideal (w j)) (d+D) :
          Poly (n+1) ⧸ (projectiveClosure V).ideal) =
        (MvPolynomial.homogeneousComponent d (c j)) •
          Ideal.Quotient.mk (projectiveClosure V).ideal (w j) := by
      have h := OAI.Erdos970.WeightedTorusJets.decompose_smul_of_homogeneous_right
        (MvPolynomial.homogeneousSubmodule (Fin (k+1)) ℂ) 𝓜 (c j) (hmem j) d
      have hb : (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (k+1)) ℂ)
          (c j) d : Poly (k+1)) = MvPolynomial.homogeneousComponent d (c j) := by
        change (MvPolynomial.decomposition.decompose' (c j) d : Poly (k+1)) = _
        exact MvPolynomial.decomposition.decompose'_apply (c j) d
      rw [hb] at h
      exact h
    have h := congrArg (fun a => (DirectSum.decompose 𝓜 a (d+D) :
      Poly (n+1) ⧸ (projectiveClosure V).ideal)) hc
    simpa only [DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum,
      he, DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero] using h
  have hcoeff (d : ℕ) : normalizationDehomogenize (MvPolynomial.homogeneousComponent d (c i)) = 0 := by
    have h := congrArg (projectiveClosureDehomogenization V) (hrel d)
    have hbase (p : Poly (k+1)) :
        projectiveClosureDehomogenization V (coneNormalizationMap V ψ p) =
          affineNormalizationMap V ψ (normalizationDehomogenize p) :=
      congrArg (fun g => g p) (normalization_dehomogenization_comp V ψ)
    have haff : ∑ j, normalizationDehomogenize (MvPolynomial.homogeneousComponent d (c j)) •
        Ideal.Quotient.mk V.ideal (normalizationDehomogenize (w j)) = 0 := by
      change ∑ j, affineNormalizationMap V ψ
        (normalizationDehomogenize (MvPolynomial.homogeneousComponent d (c j))) *
          Ideal.Quotient.mk V.ideal (normalizationDehomogenize (w j)) = 0
      change projectiveClosureDehomogenization V
        (∑ j, coneNormalizationMap V ψ (MvPolynomial.homogeneousComponent d (c j)) *
          Ideal.Quotient.mk (projectiveClosure V).ideal (w j)) =
        projectiveClosureDehomogenization V 0 at h
      simpa only [map_sum, map_mul, hbase, projectiveClosureDehomogenization_mk,
        normalizationDehomogenize, map_zero] using h
    exact Fintype.linearIndependent_iff.mp hli _ haff i
  rw [← MvPolynomial.sum_homogeneousComponent (c i)]
  apply Finset.sum_eq_zero
  intro d _
  exact normalizationDehomogenize_homogeneous_zero _
    (MvPolynomial.homogeneousComponent_isHomogeneous d (c i)) (hcoeff d)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.NormalizationAffineRankSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
local instance ddLocal428x5z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
theorem affineNormalizationMap_eq_projection_pullback {n k : ℕ}
    (V : AffineVariety n) (ψ : LinearProjection n k) :
    affineNormalizationMap V ψ = (Ideal.Quotient.mkₐ ℂ V.ideal).comp
      (AffineProjection.pullback (⟨ψ, 0⟩ : AffineProjection n k)) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [affineNormalizationMap, AffineProjection.pullback,
    AlgHom.comp_apply, MvPolynomial.aeval_X, Pi.zero_apply, MvPolynomial.C_0,
    (add_zero), Ideal.Quotient.mkₐ_eq_mk]
theorem affineNormalizationMap_finite_iff {n k : ℕ}
    (V : AffineVariety n) (ψ : LinearProjection n k) :
    (affineNormalizationMap V ψ).Finite ↔
      FiniteAffineProjection (⟨ψ, 0⟩ : AffineProjection n k) V := by
  rw [affineNormalizationMap_eq_projection_pullback]
  rfl
theorem affineNormalizationMap_injective {n k : ℕ}
    (V : AffineVariety n) (hV : V.IsIrreducible) (hd : V.dimension = k)
    (ψ : LinearProjection n k) (hf : (affineNormalizationMap V ψ).Finite) :
    Function.Injective (affineNormalizationMap V ψ) := by
  have h := finite_affine_projection_pullback_injective V hV hd (⟨ψ, 0⟩ : AffineProjection n k)
    ((affineNormalizationMap_finite_iff V ψ).mp hf)
  rw [affineNormalizationMap_eq_projection_pullback]
  exact h
theorem affineNormalizationRank_pos_of_finite {n k : ℕ}
    (V : AffineVariety n) (hV : V.IsIrreducible) (hd : V.dimension = k)
    (ψ : LinearProjection n k) (hf : (affineNormalizationMap V ψ).Finite) :
    0 < affineNormalizationRank V ψ := by
  letI : V.ideal.IsPrime := hV
  letI := (affineNormalizationMap V ψ).toRingHom.toAlgebra
  letI : Module (Poly k) (Poly n ⧸ V.ideal) :=
    (affineNormalizationMap V ψ).toRingHom.toAlgebra.toModule
  letI : Module.Finite (Poly k) (Poly n ⧸ V.ideal) := hf
  letI : Module.IsTorsionFree (Poly k) (Poly n ⧸ V.ideal) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (affineNormalizationMap_injective V hV hd ψ hf)
  exact Module.finrank_pos
theorem normalization_cone_rank_eq_affine_rank {n k : ℕ}
    (V : AffineVariety n) (ψ : LinearProjection n k)
    (hf : (coneNormalizationMap V ψ).Finite) :
    coneNormalizationRank V ψ = affineNormalizationRank V ψ := by
  let Q := Poly (n+1) ⧸ (projectiveClosure V).ideal
  let A := Poly n ⧸ V.ideal
  letI := (coneNormalizationMap V ψ).toRingHom.toAlgebra
  letI : Module (Poly (k+1)) Q := (coneNormalizationMap V ψ).toRingHom.toAlgebra.toModule
  letI : SMul (Poly (k+1)) Q := (coneNormalizationMap V ψ).toRingHom.toAlgebra.toSMul
  letI : IsScalarTower ℂ (Poly (k+1)) Q := IsScalarTower.of_algHom (coneNormalizationMap V ψ)
  letI : Module.Finite (Poly (k+1)) Q := hf
  letI := (affineNormalizationMap V ψ).toRingHom.toAlgebra
  letI : Module (Poly k) A := (affineNormalizationMap V ψ).toRingHom.toAlgebra.toModule
  letI : SMul (Poly k) A := (affineNormalizationMap V ψ).toRingHom.toAlgebra.toSMul
  letI : Module.Finite (Poly k) A := affineNormalizationMap_finite_of_cone V ψ hf
  let 𝓜 := OAI.PiExponentJets.W64.quotientSection (projectiveClosure V).ideal
  letI : GradedAlgebra 𝓜 :=
    homogeneousQuotientGrading (projectiveClosure V).ideal (projectiveClosure V).isHomogeneous
  letI : SetLike.GradedSMul (MvPolynomial.homogeneousSubmodule (Fin (k+1)) ℂ) 𝓜 :=
    OAI.Erdos970.WeightedTorusJets.Geometry.linear_quotient_map_gradedSMul _
      (coneNormalizationMap V ψ) (coneNormalizationMap_linear V ψ)
  change Module.finrank (Poly (k+1)) Q = Module.finrank (Poly k) A
  apply le_antisymm
  · obtain ⟨D, w, hw, hD⟩ := graded_common_degree_rank_independent
        (MvPolynomial.homogeneousSubmodule (Fin (k+1)) ℂ) 𝓜
        (a := MvPolynomial.X 0) (MvPolynomial.X_ne_zero _) (MvPolynomial.isHomogeneous_X ℂ 0)
    have hex (j) : ∃ p : Poly (n+1), p.IsHomogeneous D ∧
        Ideal.Quotient.mk (projectiveClosure V).ideal p = w j := hD j
    choose p hp hpw using hex
    have hli := normalization_common_degree_independent_dehomogenize V ψ p hp
      (by simpa only [hpw] using hw)
    have hcount := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcount
    exact hcount
  · obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank
      (R := Poly k) (M := A) le_rfl
    have hex (j) : ∃ p : Poly n, Ideal.Quotient.mk V.ideal p = v j :=
      Ideal.Quotient.mk_surjective (v j)
    choose p hp using hex
    let D := Finset.univ.sup (fun j => (p j).totalDegree)
    have hpD (j) : (p j).totalDegree ≤ D := by
      dsimp [D]
      exact Finset.le_sup (f := fun j => (p j).totalDegree) (Finset.mem_univ j)
    let w := fun j => projectiveHomogenize D (p j)
    have hw (j) : (w j).IsHomogeneous D := projectiveHomogenize_homogeneous D (p j)
    have hdehom (j) : normalizationDehomogenize (w j) = p j :=
      normalizationDehomogenize_projectiveHomogenize D (p j) (hpD j)
    have hli := normalization_common_degree_independent_of_dehomogenize V ψ w hw
      (by simpa only [hdehom, hp] using hv)
    simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank
theorem infinity_normalization_affine_rank_eq_degree {n k : ℕ}
    (V : AffineVariety n) (hV : V.IsIrreducible) (hd : V.dimension = k)
    (ψ : LinearProjection n k)
    (hf : (MvPolynomial.aeval (R := ℂ) (fun i =>
      Ideal.Quotient.mk ((projectiveClosure V).ideal ⊔ Ideal.span {MvPolynomial.X 0})
        (MvPolynomial.rename Fin.succ (linearCoordinate ψ i)))).Finite) :
    (affineNormalizationRank V ψ : ℚ) = V.degree := by
  rw [← normalization_cone_rank_eq_affine_rank V ψ (coneNormalizationMap_finite V ψ hf)]
  exact infinity_normalization_rank_eq_degree V hV hd ψ hf
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.AffineEtaleOpenSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
theorem finite_domain_generic_etale (R B : Type*) [CommRing R] [IsDomain R]
    [CharZero R] [CommRing B] [IsDomain B] [Algebra R B]
    [Module.Finite R B] [Module.IsTorsionFree R B] : Algebra.IsEtaleAt R (⊥ : Ideal B) := by
  haveI : IsFractionRing B (Localization.AtPrime (⊥ : Ideal B)) := by
    simpa [Ideal.primeCompl_bot] using
      Localization.isLocalization (M := (⊥ : Ideal B).primeCompl)
  letI : Field (Localization.AtPrime (⊥ : Ideal B)) := IsFractionRing.toField B
  haveI : FaithfulSMul R (Localization.AtPrime (⊥ : Ideal B)) := by
    rw [faithfulSMul_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq R B (Localization.AtPrime ⊥)]
    exact (IsFractionRing.injective B _).comp (FaithfulSMul.algebraMap_injective R B)
  letI := FractionRing.liftAlgebra R (Localization.AtPrime (⊥ : Ideal B))
  haveI : Algebra.IsAlgebraic (FractionRing R) (Localization.AtPrime (⊥ : Ideal B)) :=
    isAlgebraic_of_isFractionRing R B (FractionRing R) (Localization.AtPrime (⊥ : Ideal B))
  haveI : Algebra.FormallyEtale (FractionRing R) (Localization.AtPrime (⊥ : Ideal B)) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FormallyEtale R (FractionRing R) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  exact Algebra.FormallyEtale.comp R (FractionRing R) (Localization.AtPrime (⊥ : Ideal B))
theorem finite_domain_etale_base_open (R B : Type*) [CommRing R] [IsDomain R]
    [CharZero R] [IsNoetherianRing R] [CommRing B] [IsDomain B] [Algebra R B]
    [Module.Finite R B] [Module.IsTorsionFree R B] :
      ∃ g : R, g ≠ 0 ∧ Algebra.Etale R (Localization.Away (algebraMap R B g)) := by
  haveI : Algebra.FinitePresentation R B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : Algebra.IsEtaleAt R (⊥ : Ideal B) := finite_domain_generic_etale R B
  obtain ⟨b, hb, he⟩ := Algebra.exists_etale_of_isEtaleAt (R := R) (⊥ : Ideal B)
  have hb0 : b ≠ 0 := by simpa only [Ideal.mem_bot] using hb
  obtain ⟨g, hg, c, hgc⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) b).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hb0)
  refine ⟨g, hg, ?_⟩
  apply Algebra.basicOpen_subset_etaleLocus_iff_etale.mp
  have hbe : (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B)) ⊆ Algebra.etaleLocus R B :=
    Algebra.basicOpen_subset_etaleLocus_iff_etale.mpr he
  rw [hgc]
  intro p hp
  exact hbe ((PrimeSpectrum.basicOpen_mul_le_left b c) hp)
theorem affineNormalization_etale_base_open {n k : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hd : V.dimension = k) (ψ : LinearProjection n k)
    (hf : (affineNormalizationMap V ψ).Finite) :
    letI := (affineNormalizationMap V ψ).toRingHom.toAlgebra
    ∃ g : Poly k, g ≠ 0 ∧ Algebra.Etale (Poly k)
      (Localization.Away (affineNormalizationMap V ψ g)) := by
  letI : V.ideal.IsPrime := hV
  letI := (affineNormalizationMap V ψ).toRingHom.toAlgebra
  letI : Module (Poly k) (Poly n ⧸ V.ideal) :=
    (affineNormalizationMap V ψ).toRingHom.toAlgebra.toModule
  haveI : Module.Finite (Poly k) (Poly n ⧸ V.ideal) := hf
  haveI : Module.IsTorsionFree (Poly k) (Poly n ⧸ V.ideal) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (affineNormalizationMap_injective V hV hd ψ hf)
  exact finite_domain_etale_base_open (Poly k) (Poly n ⧸ V.ideal)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.AffineEtaleFiberSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical TensorProduct
theorem finite_flat_domain_field_finrank (R M K : Type*) [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M]
    [Field K] [Algebra R K] :
    Module.finrank K (K ⊗[R] M) = Module.finrank R M := by
  let p : PrimeSpectrum K := ⟨⊥, inferInstance⟩
  calc
    Module.finrank K (K ⊗[R] M) = Module.rankAtStalk (K ⊗[R] M) p := by
      rw [Module.rankAtStalk_eq_finrank_of_free]
      rfl
    _ = Module.rankAtStalk M (p.comap (algebraMap R K)) :=
      Module.rankAtStalk_baseChange p
    _ = Module.finrank R M := by
      rw [Module.rankAtStalk_eq, Ideal.finrank_fiber_eq_finrank]
theorem etale_base_open_field_fiber (R B K : Type*) [CommRing R] [IsDomain R]
    [CommRing B] [Algebra R B] [Module.Finite R B] [Field K] [Algebra R K]
    (g : R) (hg : g ≠ 0)
    (he : Algebra.Etale R (Localization.Away (algebraMap R B g)))
    (hgK : algebraMap R K g ≠ 0) :
    Algebra.Etale K (K ⊗[R] B) ∧
      Module.finrank K (K ⊗[R] B) = Module.finrank R B := by
  let S := Submonoid.powers g
  let Rg := Localization S
  let Bg := Localization (Algebra.algebraMapSubmonoid B S)
  haveI : IsLocalization.Away (algebraMap R B g) Bg := by
    change IsLocalization (Submonoid.powers (algebraMap R B g)) Bg
    rw [show Submonoid.powers (algebraMap R B g) = Algebra.algebraMapSubmonoid B S by
      simp [S, Algebra.algebraMapSubmonoid, Submonoid.map_powers]]
    infer_instance
  haveI : Algebra.Etale R (Localization.Away (algebraMap R B g)) := he
  haveI : Algebra.Etale R Bg := Algebra.Etale.of_equiv
    ((IsLocalization.algEquiv (Submonoid.powers (algebraMap R B g))
      (Localization.Away (algebraMap R B g)) Bg).restrictScalars R)
  haveI : Algebra.Etale R Rg := Algebra.Etale.of_isLocalizationAway g
  haveI : Algebra.Etale Rg Bg := Algebra.Etale.of_restrictScalars R Rg Bg
  haveI : Module.Finite Rg Bg := Module.Finite.of_isLocalization R B S
  have hS : S ≤ nonZeroDivisors R := Submonoid.powers_le.mpr
    (mem_nonZeroDivisors_of_ne_zero hg)
  haveI : IsDomain Rg := IsLocalization.isDomain_of_le_nonZeroDivisors Rg hS
  haveI : FaithfulSMul R Rg := (faithfulSMul_iff_algebraMap_injective R Rg).mpr
    (IsLocalization.injective Rg hS)
  let hunit : IsUnit (algebraMap R K g) := isUnit_iff_ne_zero.mpr hgK
  letI : Algebra Rg K := (IsLocalization.Away.lift (S := Rg) g hunit).toAlgebra
  haveI : IsScalarTower R Rg K := IsScalarTower.of_algebraMap_eq fun r =>
    (IsLocalization.Away.lift_eq g hunit r).symm
  haveI : Algebra.IsPushout R Rg B Bg :=
    (Algebra.isPushout_of_isLocalization S Rg B Bg).symm
  let e : (K ⊗[Rg] Bg) ≃ₐ[K] (K ⊗[R] B) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K)
      (Algebra.IsPushout.equiv R Rg B Bg).symm).trans
        (Algebra.TensorProduct.cancelBaseChange R Rg K K B)
  have hbc : IsBaseChange Rg (IsScalarTower.toAlgHom R B Bg).toLinearMap :=
    (inferInstance : Algebra.IsPushout R Rg B Bg).out
  refine ⟨Algebra.Etale.of_equiv e, ?_⟩
  exact e.toLinearEquiv.finrank_eq.symm.trans
    ((finite_flat_domain_field_finrank Rg Bg K).trans hbc.finrank_eq)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.DerivationOrderSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
theorem derivation_mem_pow {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (I : Ideal A) (r : ℕ) (f : A)
    (hf : f ∈ I^(r+1)) : D f ∈ I^r := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    rw [pow_succ] at hf
    apply Submodule.mul_induction_on (C := fun z => D z ∈ I^(r+1)) hf
    · intro a ha b hb
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      apply Ideal.add_mem
      · exact Ideal.mul_mem_right (D b) (I^(r+1)) ha
      · rw [pow_succ]
        exact Ideal.mul_mem_mul_rev (ih a ha) hb
    · intro a b ha hb
      rw [map_add]
      exact Ideal.add_mem _ ha hb
theorem pderiv_order_drop {n : ℕ} (f : Poly n) (p : Point n) (r : ℕ)
    (hf : OrderAtLeast f p r) (i : Fin n) :
    OrderAtLeast (MvPolynomial.pderiv i f) p (r-1) := by
  cases r with
  | zero => simp [OrderAtLeast]
  | succ r =>
    exact derivation_mem_pow (MvPolynomial.pderiv i) (pointIdealOver p) r f hf
end
end DistinctDistances.TrackA
end
