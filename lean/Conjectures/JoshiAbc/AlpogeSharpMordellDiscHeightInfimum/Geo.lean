import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.Bridge

namespace DLGeo

open AlgebraicGeometry CategoryTheory PluriRank PluriRankB4a DLRR DLBridge DLSpec

/-- G1–G4（见 DL 的 GeoSpec）。 -/
theorem geo_facts (F : Type) [Field F] [NumberField F] (X : Sch)
    (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F))
    (hs : AlgebraicGeometry.SmoothOfRelativeDimension 1 hom) (hp : AlgebraicGeometry.IsProper hom)
    (hi : AlgebraicGeometry.GeometricallyIntegral hom) (x : Pt F X hom) :
    letI _ : AlgebraicGeometry.IsIntegral X :=
      AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
    letI _ : Algebra F X.functionField := A F X hom
    ∀ (j : X.functionField →ₐ[F] LaurentSeries F),
      ((∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ LR (x.1 (IsLocalRing.closedPoint F))) →
      (∀ a ∈ J j, a ≠ 0 → a.order ≤ 0) ∧
      (∀ z : LaurentSeries F, (∃ a ∈ J j, ∃ b ∈ J j, b ≠ 0 ∧ z * b = a) →
        IsIntegral (J j) z → z ∈ J j) ∧
      (0 < gn F X hom hi → ∀ a ∈ J j, a.order ≠ -1) ∧
      (∀ k : ℕ, 2 * gn F X hom hi ≤ k → 1 ≤ k → ∃ a ∈ J j, a.order = -(k : ℤ)) := by
  letI _ : AlgebraicGeometry.IsIntegral X :=
    AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
  letI _ : Algebra F X.functionField := A F X hom
  haveI := hs
  haveI := hp
  haveI := hi
  intro j hj
  obtain ⟨⟨t, ht1⟩, hjR⟩ := hj
  obtain ⟨hK, -⟩ := B4a_toFF F X hom
  have hgn := gn_eq_ffPluri F X hom hs hp hi
  have hv : ∀ y : X, ValuationRing (X.presheaf.stalk y) := fun y => curve_stalk_valuation hom y
  have htr : ∃ t : X.functionField, Transcendental F t := by
    obtain ⟨t, ht, -, -⟩ := hK.sep; exact ⟨t, ht⟩
  have hRat := isRat_pt hom x (hv _) htr
  set R := stalkVS (x.1 (IsLocalRing.closedPoint F)) (hv _) with hRdef
  have hjR' : ∀ f, 0 ≤ (j f).order ↔ f ∈ R := fun f => hjR f
  obtain ⟨π, hπ⟩ := exists_unif_of_place hK R hRat.1 hRat.2.1
  have hπ0 : π ≠ 0 := hπ.1
  have hjne : ∀ f : X.functionField, f ≠ 0 → j f ≠ 0 := fun f hf => (map_ne_zero j).2 hf
  have hmul : ∀ f g : X.functionField, f ≠ 0 → g ≠ 0 →
      (j (f * g)).order = (j f).order + (j g).order := by
    intro f g hf hg
    rw [map_mul]
    exact HahnSeries.order_mul (hjne f hf) (hjne g hg)
  have hinv : ∀ f : X.functionField, f ≠ 0 → (j f⁻¹).order = -(j f).order := by
    intro f hf
    have := hmul f f⁻¹ hf (inv_ne_zero hf)
    rw [mul_inv_cancel₀ hf, map_one, HahnSeries.order_one] at this
    omega
  -- j π has order 1
  have hπ1 : (j π).order = 1 := by
    have hπinv : π⁻¹ ∉ R := by
      intro h
      have := vs_mul_mem_nonunits h hπ.2.1
      rw [inv_mul_cancel₀ hπ0] at this
      exact vs_one_not_mem_nonunits _ this
    have h1 : (j π⁻¹).order < 0 := by
      by_contra hc; exact hπinv ((hjR' _).1 (not_lt.1 hc))
    rw [hinv π hπ0] at h1
    have ht0 : t ≠ 0 := by
      rintro rfl; rw [map_zero, HahnSeries.order_zero] at ht1; exact absurd ht1 (by norm_num)
    have htR : t⁻¹ ∉ R := by
      intro h
      have := (hjR' _).2 h
      rw [hinv t ht0, ht1] at this
      omega
    have htn : t ∈ R.nonunits := by
      have := vs_inv_mem_nonunits htR
      rwa [inv_inv] at this
    have h2 := (hjR' _).2 (hπ.2.2 t htn)
    rw [hmul _ _ (inv_ne_zero hπ0) ht0, hinv π hπ0, ht1] at h2
    omega
  have hpow : ∀ (n : ℕ) (f : X.functionField), f ≠ 0 →
      (j (π ^ n * f)).order = n + (j f).order := by
    intro n
    induction n with
    | zero => intro f _; simp
    | succ n ih =>
      intro f hf
      rw [pow_succ, mul_comm (π ^ n) π, mul_assoc, hmul _ _ hπ0 (mul_ne_zero (pow_ne_zero _ hπ0) hf),
        hπ1, ih f hf]
      push_cast; ring
  -- units have order 0 and conversely
  have hunit : ∀ w : X.functionField, w ≠ 0 → w ∈ R → w ∉ R.nonunits → (j w).order = 0 := by
    intro w hw hwR hwn
    have h1 := (hjR' _).2 hwR
    have h2 := (hjR' _).2 (vs_unit_of_not_nonunits hw hwn)
    rw [hinv w hw] at h2
    omega
  have hunit' : ∀ w : X.functionField, w ≠ 0 → (j w).order = 0 → w ∈ R ∧ w ∉ R.nonunits := by
    intro w hw h0
    refine ⟨(hjR' _).1 h0.ge, fun hn => ?_⟩
    have h2 : w⁻¹ ∈ R := (hjR' _).1 (by rw [hinv w hw, h0]; rfl)
    have := vs_mul_mem_nonunits h2 hn
    rw [inv_mul_cancel₀ hw] at this
    exact vs_one_not_mem_nonunits _ this
  -- the ring of functions regular away from x
  let Aring : Subalgebra F X.functionField :=
    { carrier := {f | ∀ R' : ValuationSubring X.functionField,
        (∀ a : F, algebraMap F X.functionField a ∈ R') → R' ≠ ⊤ → R' ≠ R → f ∈ R'}
      mul_mem' := fun ha hb R' h1 h2 h3 => mul_mem (ha R' h1 h2 h3) (hb R' h1 h2 h3), add_mem' := fun ha hb R' h1 h2 h3 => add_mem (ha R' h1 h2 h3) (hb R' h1 h2 h3)
      algebraMap_mem' := fun c R' h1 _ _ => h1 c }
  have hAmem : ∀ f, f ∈ Aring ↔ ∀ R' : ValuationSubring X.functionField,
      (∀ a : F, algebraMap F X.functionField a ∈ R') → R' ≠ ⊤ → R' ≠ R → f ∈ R' :=
    fun f => Iff.rfl
  -- an element with a pole at R, regular elsewhere
  obtain ⟨y0, hy0, hy0'⟩ := nongap hK R hRat π hπ
    (2 * Module.finrank F ↥(ffPluri F X.functionField 1) + 1) (Nat.le_succ _)
    (Nat.le_add_left 1 _)
  have hy0R : y0 ∉ R := by
    intro h
    apply hy0'
    rw [mem_Lpt]
    refine ⟨(mem_Lpt.1 hy0).1, ?_⟩
    exact mul_mem (pow_mem (vs_nonunits_mem hπ.2.1) _) h
  have hS : {f | ∀ P : ValuationSubring X.functionField,
      (∀ a, algebraMap F X.functionField a ∈ P) → (∃ y ∈ P, (j y).order < 0) → f ∈ P} =
      (Aring : Set X.functionField) := by
    ext f
    simp only [Set.mem_setOf_eq, SetLike.mem_coe]
    rw [hAmem]
    constructor
    · intro h R' h1 h2 h3
      refine h R' h1 ⟨y0, (mem_Lpt.1 hy0).1 R' h1 h2 h3, ?_⟩
      by_contra hc; exact hy0R ((hjR' _).1 (not_lt.1 hc))
    · rintro h P h1 ⟨y, hyP, hy⟩
      by_cases hPt : P = ⊤
      · rw [hPt]; exact ValuationSubring.mem_top _
      by_cases hPR : P = R
      · rw [hPR] at hyP; exact absurd ((hjR' _).2 hyP) (not_le.2 hy)
      exact h P h1 hPt hPR
  have hJ : J j = Aring.map j := by
    unfold J
    rw [hS, Algebra.adjoin_image, Algebra.adjoin_eq]
  have memJ : ∀ a, a ∈ J j ↔ ∃ f ∈ Aring, j f = a := by
    intro a; rw [hJ]; exact Subalgebra.mem_map
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- G1
    intro a ha ha0
    obtain ⟨f, hf, rfl⟩ := (memJ a).1 ha
    by_contra hc
    have hfR : f ∈ R := (hjR' _).1 (le_of_lt (not_le.1 hc))
    have hall : ∀ R' : ValuationSubring X.functionField,
        (∀ a : F, algebraMap F X.functionField a ∈ R') → f ∈ R' := by
      intro R' h1
      by_cases h2 : R' = ⊤
      · rw [h2]; exact ValuationSubring.mem_top _
      by_cases h3 : R' = R
      · rw [h3]; exact hfR
      exact hf R' h1 h2 h3
    obtain ⟨c, hc'⟩ := hK.const f (FFconstAux.isIntegral_of_mem_all f hall)
    have hf0 : f ≠ 0 := by rintro rfl; exact ha0 (map_zero j)
    have hfi : f⁻¹ ∈ R := by
      rw [← hc', ← map_inv₀]; exact hRat.1 _
    have h2 := (hjR' _).2 hfi
    rw [hinv _ hf0] at h2
    exact hc (by omega)
  · -- G2
    rintro z ⟨a, ha, b, hb, hb0, hzab⟩ hint
    obtain ⟨fa, hfa, rfl⟩ := (memJ a).1 ha
    obtain ⟨fb, hfb, rfl⟩ := (memJ b).1 hb
    have hfb0 : fb ≠ 0 := by rintro rfl; exact hb0 (map_zero j)
    set w := fa / fb with hw
    have hjw : j w = z := by
      rw [hw, map_div₀, ← hzab, mul_div_cancel_right₀ _ hb0]
    rw [hJ] at hint
    let E : Aring ≃ₐ[F] Aring.map j := Subalgebra.equivMapOfInjective Aring j j.toRingHom.injective
    have hE : ∀ s : Aring, ((E s : Aring.map j) : LaurentSeries F) = j s := fun s => rfl
    obtain ⟨p, hpm, hpz⟩ := hint
    let q : Polynomial Aring := p.map E.symm.toAlgHom.toRingHom
    have hcomp : (j.toRingHom).comp (algebraMap Aring X.functionField) =
        (algebraMap (Aring.map j) (LaurentSeries F)).comp E.toAlgHom.toRingHom := by
      exact RingHom.ext fun s => (hE s).symm
    have hwint : IsIntegral Aring w := by
      refine ⟨q, hpm.map _, ?_⟩
      apply j.toRingHom.injective
      rw [Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, map_zero]
      have : q.map E.toAlgHom.toRingHom = p := by
        simp only [q, Polynomial.map_map]
        convert Polynomial.map_id
        ext s
        simp
      rw [this]
      show Polynomial.eval₂ _ (j w) p = 0
      rw [hjw]; exact hpz
    have hwA : w ∈ Aring := by
      intro R' h1 h2 h3
      refine mem_of_isIntegral_of_le (A := Aring) (fun s => s.2 R' h1 h2 h3) w hwint
    rw [hJ, ← hjw]
    exact ⟨w, hwA, rfl⟩
  · -- G3
    intro hg a ha hord
    obtain ⟨f, hf, rfl⟩ := (memJ a).1 ha
    have hf0 : f ≠ 0 := by
      rintro rfl; rw [map_zero, HahnSeries.order_zero] at hord; exact absurd hord (by norm_num)
    have h0 : (j (π ^ 1 * f)).order = 0 := by rw [hpow 1 f hf0, hord]; norm_num
    obtain ⟨hR1, hR2⟩ := hunit' _ (mul_ne_zero (pow_ne_zero _ hπ0) hf0) h0
    have hL : f ∈ Lpt R hRat.1 π 1 := mem_Lpt.2 ⟨fun R' h1 h2 h3 => hf R' h1 h2 h3, hR1⟩
    have := ffPluri_zero_of_adjoin_top hK f (adjoin_top_of_NG1 hK R hRat π hπ f hL hR2)
    rw [hgn] at hg
    exact (Nat.pos_iff_ne_zero.1 hg) this
  · -- G4
    intro n hn hn1
    rw [hgn] at hn
    obtain ⟨f, hf, hfn⟩ := exists_pole hK R hRat π hπ n hn hn1
    have hf0 : f ≠ 0 := by
      rintro rfl; rw [mul_zero] at hfn; exact hfn (zero_mem _)
    refine ⟨j f, (memJ _).2 ⟨f, fun R' h1 h2 h3 => (mem_Lpt.1 hf).1 R' h1 h2 h3, rfl⟩, ?_⟩
    have h0 := hunit _ (mul_ne_zero (pow_ne_zero _ hπ0) hf0) (mem_Lpt.1 hf).2 hfn
    rw [hpow n f hf0] at h0
    omega

end DLGeo
