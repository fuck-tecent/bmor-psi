import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Solenoid
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumDensity
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumMap

namespace BilateralAnchor

noncomputable section

/-- The additive characters of the rationals modulo one, in the product topology. -/
def specResidueSub : AddSubgroup (AddCircle (1 : ℚ) → Tone) :=
  { add_mem' := by
      intro x y hx hy a b
      simp only [Pi.add_apply, hx a b, hy a b]
      abel
    carrier := {x | ∀ a b, x (a + b) = x a + x b}
    zero_mem' := by intro a b; simp
    neg_mem' := by
      intro x hx a b
      simp only [Pi.neg_apply, hx a b]
      abel }

abbrev specResidueGroup := ↥specResidueSub

def specResidueHom (x : specResidueGroup) : AddCircle (1 : ℚ) →+ Tone where
  toFun := x.val
  map_zero' := by simpa using (x.property 0 0).symm
  map_add' := x.property

@[simp] theorem specResidueHom_apply (x : specResidueGroup) (a : AddCircle (1 : ℚ)) :
    specResidueHom x a = x.val a := rfl

theorem specResidueHom_continuous (a : AddCircle (1 : ℚ)) :
    Continuous (fun x : specResidueGroup => specResidueHom x a) :=
  (continuous_apply a).comp continuous_subtype_val

theorem specResidueSub_closed : IsClosed (specResidueSub : Set (AddCircle (1 : ℚ) → Tone)) := by
  change IsClosed {x : AddCircle (1 : ℚ) → Tone | ∀ a b, x (a + b) = x a + x b}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_eq (continuous_apply (a+b)) ((continuous_apply a).add (continuous_apply b))

instance specResidueCompactSpace : CompactSpace specResidueGroup :=
  isCompact_iff_compactSpace.mp specResidueSub_closed.isCompact

instance specResidueSecondCountableTopology : SecondCountableTopology specResidueGroup := by
  have : SecondCountableTopology Tone :=
    inferInstanceAs (SecondCountableTopology (ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)))
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

theorem specResidue_topological : IsTopologicalAddGroup specResidueGroup := by infer_instance
theorem specResidue_borel : BorelSpace specResidueGroup := by infer_instance

/-- The canonical character induced by the inclusion of the rationals into the reals. -/
def specRatTone : AddCircle (1 : ℚ) →+ Tone :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
      (Rat.castHom ℝ).toAddMonoidHom) (by
        intro q hq
        obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
        change (((↑(n • (1 : ℚ))) : ℝ) : Tone) = 0
        exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simp [zsmul_eq_mul]⟩)

@[simp] theorem specRatTone_coe (q : ℚ) :
    specRatTone (q : AddCircle (1 : ℚ)) = ((q : ℝ) : Tone) := rfl

theorem specRatTone_ne_zero {a : AddCircle (1 : ℚ)} (ha : a ≠ 0) :
    specRatTone a ≠ 0 := by
  obtain ⟨q, rfl⟩ : ∃ q : ℚ, (q : AddCircle (1 : ℚ)) = a := QuotientAddGroup.mk_surjective _
  intro he
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp ((specRatTone_coe q).symm.trans he)
  apply ha
  refine (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨n, ?_⟩
  simp only [zsmul_eq_mul, mul_one] at hn ⊢
  exact_mod_cast hn

theorem specRatTone_injective : Function.Injective specRatTone := by
  intro a b hab
  by_contra h
  exact specRatTone_ne_zero (sub_ne_zero.mpr h) (by rw [map_sub, hab, sub_self])

theorem specResidue_separates {a : AddCircle (1 : ℚ)} (ha : a ≠ 0) :
    ∃ x : specResidueGroup, specResidueHom x a ≠ 0 :=
  ⟨⟨specRatTone, map_add specRatTone⟩, specRatTone_ne_zero ha⟩

end

end BilateralAnchor

open MeasureTheory

namespace BilateralAnchor

abbrev specBaseAxis := (Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ)) × specResidueGroup

theorem spec_rat_repr (u : AddCircle (1 : ℚ)) :
    ∃ a q : ℕ, 0 < q ∧ (((a : ℚ) / q : ℚ) : AddCircle (1 : ℚ)) = u := by
  obtain ⟨r, hr, rfl⟩ := AddCircle.eq_coe_Ico u
  refine ⟨r.num.toNat, r.den, r.den_pos, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr.1), Rat.num_div_den]

theorem specBaseAxis_embedding (p : specBaseAxis → specSpace) (hp : Continuous p)
    (h : ∀ (z : specBaseAxis) (m : ℤ) (a q : ℕ), 0 < q →
      specCoord (m • specOne + specRat a q) (p z) =
        (AddCircle.toCircle ((((z.1 : ℝ) * (m : ℝ) : ℝ) : Tone) +
          specResidueHom z.2 (((a : ℚ) / q : ℚ) : AddCircle (1 : ℚ))) : ℂ)) :
    MeasurableEmbedding p := by
  refine (hp.isClosedEmbedding ?_).measurableEmbedding
  intro x y hxy
  have he (m : ℤ) (a q : ℕ) (hq : 0 < q) :
      (((x.1 : ℝ) * (m : ℝ) : ℝ) : Tone) +
          specResidueHom x.2 (((a : ℚ) / q : ℚ) : AddCircle (1 : ℚ)) =
      (((y.1 : ℝ) * (m : ℝ) : ℝ) : Tone) +
          specResidueHom y.2 (((a : ℚ) / q : ℚ) : AddCircle (1 : ℚ)) := by
    apply AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0)
    apply Subtype.ext
    exact (h x m a q hq).symm.trans
      ((congrArg (specCoord (m • specOne + specRat a q)) hxy).trans (h y m a q hq))
  apply Prod.ext
  · apply Subtype.ext
    have hi (z : specBaseAxis) : (z.1 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
      ⟨by linarith [z.1.property.1], by linarith [z.1.property.2]⟩
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (hi x) (hi y)).mp
    simpa only [Int.cast_one, mul_one, Nat.cast_zero, zero_div, AddCircle.coe_zero,
      map_zero, add_zero] using he 1 0 1 Nat.one_pos
  · apply Subtype.ext
    funext u
    obtain ⟨a, q, hq, rfl⟩ := spec_rat_repr u
    simpa only [Int.cast_zero, mul_zero, AddCircle.coe_zero, zero_add,
      specResidueHom_apply] using he 0 a q hq

end BilateralAnchor

namespace BilateralAnchor

/-- Additive coordinates on the stable spectrum, with the base identified explicitly. -/
structure specEmbedding (d : ℕ → specFrame) (hd : specSeq d) where
  φ : specGroup d →+ ℚ × AddCircle (1 : ℚ)
  ψ : specGroup d →+ (ℕ →₀ ℚ)
  base : ∀ (m : ℤ) (a q : ℕ), 0 < q →
    φ (specClass d (m • specOne + specRat a q)) =
      ((m : ℚ), (((a : ℚ)/q : ℚ) : AddCircle (1 : ℚ)))
  ker : ∀ y, ψ y = 0 ↔ y ∈ specBase d hd
  injective : Function.Injective (φ.prod ψ)
  onto : ∀ y, y ∉ specBase d hd → Function.Surjective (specSolo (ψ y))

namespace specEmbedding
variable {d : ℕ → specFrame}

theorem exists_of (hd : specSeq d) (hs : specStable d) : Nonempty (specEmbedding d hd) := by
  obtain ⟨φ, ψ, hφ, hψ, hi, ho⟩ := spec_model_map hd hs
  exact ⟨⟨φ, ψ, hφ, hψ, hi, ho⟩⟩

variable {hd : specSeq d} (e : specEmbedding d hd)

noncomputable def point (t : ℝ) (r : specResidueGroup) (x : ℕ → Solo) : specSpace :=
  fun c => AddCircle.toCircle
    (((t * (e.φ (specClass d c)).1 : ℝ) : Tone) +
      specResidueHom r (e.φ (specClass d c)).2 + specSolo (e.ψ (specClass d c)) x)

theorem point_continuous :
    Continuous (fun z : ℝ × specResidueGroup × (ℕ → Solo) => e.point z.1 z.2.1 z.2.2) := by
  refine continuous_pi fun c => ?_
  let a := e.φ (specClass d c)
  let b := e.ψ (specClass d c)
  exact AddCircle.continuous_toCircle.comp
    ((((AddCircle.continuous_mk' (1 : ℝ)).comp
        (continuous_fst.mul (continuous_const (y := (a.1 : ℝ))))).add
      ((specResidueHom_continuous a.2).comp continuous_snd.fst)).add
      ((specSolo_continuous b).comp continuous_snd.snd))

variable (t : ℝ) (r : specResidueGroup) (x : ℕ → Solo)

theorem coord_add (c c' : specCode) :
    specCoord (c+c') (e.point t r x) =
      specCoord c (e.point t r x) * specCoord c' (e.point t r x) := by
  unfold specCoord point
  simp only [map_add, Prod.fst_add, Prod.snd_add, Rat.cast_add, mul_add, AddCircle.coe_add,
    AddMonoidHom.add_apply]
  rw [← Circle.coe_mul, ← AddCircle.toCircle_add]
  congr 2
  abel

@[simp] theorem coord_zero : specCoord 0 (e.point t r x) = 1 := by
  simp only [specCoord, point, map_zero, Prod.fst_zero, Prod.snd_zero, Rat.cast_zero, mul_zero,
    AddCircle.coe_zero, AddMonoidHom.zero_apply, add_zero, AddCircle.toCircle_zero, Circle.coe_one]

theorem coord_eq {c c' : specCode} (he : specClass d c = specClass d c') :
    specCoord c (e.point t r x) = specCoord c' (e.point t r x) := by
  simp only [specCoord, point, he]

theorem project_point : specProject (e.point t r x) = specProject (e.point t r 0) := by
  funext c
  simp only [specProject, point, (e.ker _).mpr (specDrop_mem hd c), map_zero,
    AddMonoidHom.zero_apply]

theorem coord_base (m : ℤ) (a q : ℕ) (hq : 0 < q) :
    specCoord (m • specOne + specRat a q) (e.point t r x) =
      (AddCircle.toCircle (((t * (m : ℝ) : ℝ) : Tone) +
        specResidueHom r (((a : ℚ)/q : ℚ) : AddCircle (1 : ℚ))) : ℂ) := by
  have hm : specClass d (m • specOne + specRat a q) ∈ specBase d hd :=
    mem_specBase.mpr ⟨m, a, q, hq, rfl⟩
  simp only [specCoord, point, e.base m a q hq, (e.ker _).mpr hm, map_zero,
    AddMonoidHom.zero_apply, add_zero, Rat.cast_intCast]

end specEmbedding
end BilateralAnchor

open MeasureTheory Filter
open scoped ComplexConjugate

namespace BilateralAnchor.specEmbedding

variable {d : ℕ → specFrame} {hd : specSeq d} (e : specEmbedding d hd)

theorem coord_point_add (t u : ℝ) (r s : specResidueGroup) (y z : ℕ → Solo) (c : specCode) :
    specCoord c (e.point (t+u) (r+s) (y+z)) =
      specCoord c (e.point t r y) * specCoord c (e.point u s z) := by
  unfold specCoord point
  simp only [add_mul, AddCircle.coe_add, map_add, specResidueHom_apply,
    AddSubgroup.coe_add, Pi.add_apply]
  rw [← Circle.coe_mul, ← AddCircle.toCircle_add]
  congr 2
  abel

theorem coord_point_neg (t : ℝ) (r : specResidueGroup) (y : ℕ → Solo) (c : specCode) :
    specCoord c (e.point (-t) (-r) (-y)) = conj (specCoord c (e.point t r y)) := by
  unfold specCoord point
  simp only [neg_mul, AddCircle.coe_neg, map_neg, specResidueHom_apply,
    AddSubgroup.coe_neg, Pi.neg_apply]
  rw [← Circle.coe_inv_eq_conj, ← AddCircle.toCircle_neg]
  congr 2
  abel

theorem coord_point_solo (y : ℕ → Solo) (c : specCode) :
    specCoord c (e.point 0 0 y) =
      (AddCircle.toCircle (specSolo (e.ψ (specClass d c)) y) : ℂ) := by
  simp only [specCoord, point, zero_mul, AddCircle.coe_zero, specResidueHom_apply,
    AddSubgroup.coe_zero, Pi.zero_apply, zero_add]

variable (α : Measure (ℕ → Solo)) (t : ℝ) (r : specResidueGroup)

/-- Translating by one point where the character is nontrivial forces its average to vanish. -/
theorem integral_coord_off [α.IsAddHaarMeasure] (c : specCode)
    (hc : specClass d c ∉ specBase d hd) :
    (∫ y, specCoord c (e.point t r y) ∂α) = 0 := by
  obtain ⟨b, hb⟩ := exists_ne (0 : Tone)
  obtain ⟨z, hz⟩ := e.onto _ hc b
  have hn : specCoord c (e.point 0 0 z) ≠ 1 := by
    rw [e.coord_point_solo, hz]
    intro he
    apply hb
    apply AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0)
    rw [AddCircle.toCircle_zero]
    exact Subtype.ext he
  have hshift (y : ℕ → Solo) : specCoord c (e.point t r (z+y)) =
      specCoord c (e.point 0 0 z) * specCoord c (e.point t r y) := by
    simpa only [zero_add] using e.coord_point_add 0 t 0 r z y c
  have he := integral_add_left_eq_self (μ := α) (fun y => specCoord c (e.point t r y)) z
  simp only [hshift, integral_const_mul] at he
  exact (mul_eq_zero.mp (show (specCoord c (e.point 0 0 z) - 1) *
    (∫ y, specCoord c (e.point t r y) ∂α) = 0 by rw [sub_mul, one_mul, he, sub_self])).resolve_left
      (sub_ne_zero.mpr hn)

theorem integral_rep_off [α.IsAddHaarMeasure] (x : specGroup d) (hx : x ∉ specBase d hd) :
    (∫ y, specCoord (specRep d x) (e.point t r y) ∂α) = 0 :=
  e.integral_coord_off α t r _ (by rw [specRep_eq]; exact hx)

variable [IsProbabilityMeasure α]

theorem integral_coord_base (m : ℤ) (a q : ℕ) (hq : 0 < q) :
    (∫ y, specCoord (m • specOne + specRat a q) (e.point t r y) ∂α) =
      (AddCircle.toCircle (((t * (m : ℝ) : ℝ) : Tone) +
        specResidueHom r (((a : ℚ)/q : ℚ) : AddCircle (1 : ℚ))) : ℂ) :=
  integral_eq_const (Eventually.of_forall fun y => e.coord_base t r y m a q hq)

theorem integral_coord_base_of_eq (c : specCode) (m : ℤ) (a q : ℕ) (hq : 0 < q)
    (hc : specClass d c = specClass d (m • specOne + specRat a q)) :
    (∫ y, specCoord c (e.point t r y) ∂α) =
      (AddCircle.toCircle (((t * (m : ℝ) : ℝ) : Tone) +
        specResidueHom r (((a : ℚ)/q : ℚ) : AddCircle (1 : ℚ))) : ℂ) :=
  integral_eq_const (Eventually.of_forall fun y =>
    (e.coord_eq t r y hc).trans (e.coord_base t r y m a q hq))

theorem integral_rep_base (x : specGroup d) (m : ℤ) (a q : ℕ) (hq : 0 < q)
    (hx : x = specClass d (m • specOne + specRat a q)) :
    (∫ y, specCoord (specRep d x) (e.point t r y) ∂α) =
      (AddCircle.toCircle (((t * (m : ℝ) : ℝ) : Tone) +
        specResidueHom r (((a : ℚ)/q : ℚ) : AddCircle (1 : ℚ))) : ℂ) :=
  e.integral_coord_base_of_eq α t r _ m a q hq ((specRep_eq d x).trans hx)

end BilateralAnchor.specEmbedding

open Filter Topology MeasureTheory

namespace BilateralAnchor

variable {d : ℕ → specFrame} {hd : specSeq d}
namespace specEmbedding

noncomputable def liftPoint (e : specEmbedding d hd)
    (z : specBaseAxis × (ℕ → Solo)) : specSpace :=
  e.point z.1.1 z.1.2 z.2

theorem liftPoint_continuous (e : specEmbedding d hd) : Continuous e.liftPoint := by
  exact e.point_continuous.comp (f := fun z : specBaseAxis × (ℕ → Solo) =>
    ((z.1.1 : ℝ), z.1.2, z.2)) (by fun_prop)

noncomputable def basePoint (e : specEmbedding d hd) (z : specBaseAxis) : specSpace :=
  specProject (e.liftPoint (z,0))

theorem basePoint_embedding (e : specEmbedding d hd) : MeasurableEmbedding e.basePoint := by
  apply specBaseAxis_embedding e.basePoint (specProject_continuous.comp
    (e.liftPoint_continuous.comp (continuous_id.prodMk continuous_const)))
  intro z m a q hq
  rw [basePoint,specCoord_project,map_add,map_zsmul,specDrop_one,specDrop_rat]
  exact e.coord_base _ _ _ _ _ _ hq

theorem project_lift (e : specEmbedding d hd) :
    specProject ∘ e.liftPoint = e.basePoint ∘ Prod.fst := by
  funext z
  exact e.project_point _ _ _

noncomputable def reference (e : specEmbedding d hd) (ρ : Measure specBaseAxis)
    (α : Measure (ℕ → Solo)) : Measure specSpace :=
  (ρ.prod α).map e.liftPoint

instance reference_finite (e : specEmbedding d hd) (ρ : Measure specBaseAxis)
    (α : Measure (ℕ → Solo)) [IsFiniteMeasure ρ] [IsFiniteMeasure α] :
    IsFiniteMeasure (e.reference ρ α) := by unfold reference; infer_instance

theorem reference_char (e : specEmbedding d hd) (ρ : Measure specBaseAxis)
    (α : Measure (ℕ → Solo)) : specCharMeasure (e.reference ρ α) := by
  refine (ae_map_iff e.liftPoint_continuous.measurable.aemeasurable ?_).mpr
    (ae_of_all _ (fun z => ⟨e.coord_add _ _ _, e.coord_zero _ _ _⟩))
  rw [Set.ofPred_and]
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun c => MeasurableSet.iInter fun c' => ?_
    exact (isClosed_eq (specCoord_continuous _) ((specCoord_continuous c).mul
      (specCoord_continuous c'))).measurableSet
  · exact (isClosed_eq (specCoord_continuous _) continuous_const).measurableSet

end specEmbedding

variable {μ : Measure specSpace} [IsFiniteMeasure μ] {j : Bool} {m l : ℝ}
  {u v : specArray d}

theorem specSieveInput.fibres (e : specEmbedding d hd)
    (ρ : Measure specBaseAxis) (α : Measure (ℕ → Solo)) [IsFiniteMeasure ρ]
    [IsProbabilityMeasure α]
    (h : specSieveInput d hd j (e.reference ρ α) m l u v)
    (hw : specWeak d j μ) (hm : 0 ≤ m) (hl : 0 ≤ l) :
    ∃ (ν : Measure specSpace) (g : specSpace → ℝ),
      ν ≤ μ ∧ Measurable g ∧ (∀ t, 0 ≤ g t ∧ g t ≤ m) ∧
      ν = (e.reference ρ α).withDensity (fun x => ENNReal.ofReal (g x)) ∧
      ∀ᵐ x ∂ρ, 1-l ≤ ∫ y, g (e.liftPoint (x,y)) ∂α := by
  obtain ⟨ν,g,hν,hg,hb,he,hp⟩ := h.retain hw (e.reference_char ρ α) hm hl
  rw [he] at hp
  exact ⟨ν,g,hν,hg,hb,he,spec_pull_fibres ρ α _ e.liftPoint_continuous.measurable
    _ e.basePoint_embedding e.project_lift g hg m l hb hp⟩

end BilateralAnchor

open Filter Topology MeasureTheory

namespace BilateralAnchor

variable {d : ℕ → specFrame} {hd : specSeq d}

theorem specEmbedding.reference_away (e : specEmbedding d hd)
    (ρ : Measure specBaseAxis) (α : Measure (ℕ → Solo)) [IsFiniteMeasure ρ]
    [IsProbabilityMeasure α] [α.IsAddHaarMeasure] (c : specCode)
    (hc : specClass d c ∉ specBase d hd) : specMoment (e.reference ρ α) c = 0 := by
  have h := (specCoord_continuous c).comp e.liftPoint_continuous
  have hi : Integrable (fun z => specCoord c (e.liftPoint z)) (ρ.prod α) :=
    h.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [specMoment,specEmbedding.reference, integral_map e.liftPoint_continuous.measurable.aemeasurable
    (specCoord_continuous c).aestronglyMeasurable,integral_prod _ hi]
  apply integral_eq_zero_of_ae
  exact ae_of_all _ fun x => e.integral_coord_off α x.1 x.2 c hc

/-- The spectral lower bound problem is reduced to identifying the series
for bounded fibre densities having the two conditional mass bounds. -/
theorem spec_pair_fibres {A : specData d} (ha : specRepresents d A) (hs : specStable d)
    (e : specEmbedding d hd)
    (ρ : Bool → Measure specBaseAxis) (α : Measure (ℕ → Solo))
    [∀ j, IsFiniteMeasure (ρ j)] [IsProbabilityMeasure α]
    (μ : Bool → Measure specSpace) [∀ j, IsFiniteMeasure (μ j)]
    (hw : ∀ j, specWeak d j (μ j)) (m l : ℝ) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hin : ∀ j, ∃ u v, specSieveInput d hd j (e.reference (ρ j) α) m l u v) :
    ∃ (ν : Bool → Measure specSpace) (g : Bool → specSpace → ℝ),
      (∀ j, ν j ≤ μ j) ∧
      (∀ j, Measurable (g j) ∧ ∀ t, 0 ≤ g j t ∧ g j t ≤ m) ∧
      (∀ j, ν j = (e.reference (ρ j) α).withDensity (fun x => ENNReal.ofReal (g j x))) ∧
      (∀ j, ∀ᵐ x ∂ρ j, 1-l ≤ ∫ y, g j (e.liftPoint (x,y)) ∂α) ∧
      (∀ j, specAdmissible (specTransform d (ν j))) ∧
      ∀ j, Tendsto (fun P => specSeries (specTransform d (ν j)) (specTransform d (ν j))
        (specTransform d (ν (!j))) (A (.inr P))) atTop (𝓝 0) := by
  choose u v huv using hin
  choose ν g hn hg hb he hf using fun j =>
    specSieveInput.fibres e (ρ j) α (huv j) (hw j) hm hl
  have : ∀ j, IsFiniteMeasure (ν j) := fun j => isFiniteMeasure_of_le (μ j) (hn j)
  exact ⟨ν,g,hn,fun j => ⟨hg j,hb j⟩,he,hf,
    fun j => (hw j).submeasure hd hs (hn j),specWeak.compare ha hd hs μ ν hw hn⟩

end BilateralAnchor

open Filter MeasureTheory
open scoped Classical

namespace BilateralAnchor.specEmbedding

variable {d : ℕ → specFrame} {hd : specSeq d} (e : specEmbedding d hd)

noncomputable def translate (z : (ℕ → Solo) × specSpace) : specSpace :=
  e.point 0 0 z.1 * z.2

theorem translate_continuous : Continuous e.translate := by
  have hp : Continuous (fun z : (ℕ → Solo) × specSpace => e.point 0 0 z.1) :=
    e.point_continuous.comp (f := fun z : (ℕ → Solo) × specSpace => (0, 0, z.1))
      (by fun_prop)
  exact hp.mul continuous_snd

theorem coord_translate (z : (ℕ → Solo) × specSpace) (c : specCode) :
    specCoord c (e.translate z) = specCoord c (e.point 0 0 z.1) * specCoord c z.2 := rfl

noncomputable def orbit (α : Measure (ℕ → Solo)) (μ : Measure specSpace) : Measure specSpace :=
  (α.prod μ).map e.translate

instance orbit_finite (α : Measure (ℕ → Solo)) (μ : Measure specSpace)
    [IsFiniteMeasure α] [IsFiniteMeasure μ] : IsFiniteMeasure (e.orbit α μ) := by
  unfold orbit
  infer_instance

theorem orbit_char (α : Measure (ℕ → Solo)) {μ : Measure specSpace} (hμ : specCharMeasure μ) :
    specCharMeasure (e.orbit α μ) := by
  have hs : ∀ᵐ z ∂α.prod μ, (∀ c c', specCoord (c+c') z.2 =
      specCoord c z.2 * specCoord c' z.2) ∧ specCoord 0 z.2 = 1 :=
    Measure.quasiMeasurePreserving_snd.ae hμ
  unfold orbit specCharMeasure
  refine (ae_map_iff e.translate_continuous.measurable.aemeasurable ?_).mpr ?_
  · rw [Set.ofPred_and]
    apply MeasurableSet.inter
    · simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun c => MeasurableSet.iInter fun c' => ?_
      exact (isClosed_eq (specCoord_continuous _) ((specCoord_continuous c).mul
        (specCoord_continuous c'))).measurableSet
    · exact (isClosed_eq (specCoord_continuous _) continuous_const).measurableSet
  · filter_upwards [hs] with z hz
    constructor
    · intro c c'
      rw [e.coord_translate, e.coord_add, hz.1, e.coord_translate, e.coord_translate,
        mul_mul_mul_comm]
    · rw [e.coord_translate, e.coord_zero, hz.2, one_mul]

/-- Averaging over the solenoid variables retains precisely the base moments. -/
theorem orbit_moment (α : Measure (ℕ → Solo)) (μ : Measure specSpace)
    [α.IsAddHaarMeasure] [IsProbabilityMeasure α] [IsFiniteMeasure μ] (c : specCode) :
    specMoment (e.orbit α μ) c =
      if specClass d c ∈ specBase d hd then specMoment μ c else 0 := by
  rw [specMoment, orbit, integral_map e.translate_continuous.measurable.aemeasurable
    (specCoord_continuous c).aestronglyMeasurable]
  simp only [e.coord_translate]
  rw [integral_prod_mul (fun y => specCoord c (e.point 0 0 y)) (specCoord c)]
  split
  · next hc =>
      have hi : (∫ y, specCoord c (e.point 0 0 y) ∂α) = 1 := by
        refine integral_eq_const (Eventually.of_forall fun y => ?_)
        rw [e.coord_point_solo, (e.ker _).mpr hc, map_zero, AddMonoidHom.zero_apply,
          AddCircle.toCircle_zero, Circle.coe_one]
      rw [hi, one_mul, specMoment]
  · next hc =>
      rw [e.integral_coord_off α 0 0 c hc, zero_mul]

end BilateralAnchor.specEmbedding

open Filter Topology MeasureTheory
open scoped Classical
namespace BilateralAnchor

variable {d : ℕ → specFrame} {hd : specSeq d} {j : Bool}

/-- The reference measure is the average of fibre translates of the
prime measure. This uses only the prescribed prime moments on the base. -/
theorem specEmbedding.reference_eq_orbit (e : specEmbedding d hd)
    (ρ : Measure specBaseAxis) (α : Measure (ℕ → Solo)) [IsFiniteMeasure ρ]
    [IsProbabilityMeasure α] [α.IsAddHaarMeasure]
    (μ : Measure specSpace) [IsFiniteMeasure μ] (hw : specWeak d j μ)
    (h : ∀ c, specClass d c ∈ specBase d hd →
      Tendsto (fun k => (d k).coeff (.inl j) c) atTop
        (𝓝 (specMoment (e.reference ρ α) c))) :
    e.reference ρ α = e.orbit α μ := by
  refine spec_unique (e.reference_char ρ α) (e.orbit_char α hw.char) fun c => ?_
  change specMoment _ c = specMoment _ c
  rw [e.orbit_moment]
  split
  · exact tendsto_nhds_unique (h c (by assumption)) (hw.coeff c)
  · exact e.reference_away ρ α c (by assumption)

theorem specEmbedding.translated_mask (e : specEmbedding d hd) (hs : specStable d)
    (μ : Measure specSpace) [IsFiniteMeasure μ] (hw : specWeak d j μ)
    (g : specSpace → ℝ) (hg : Continuous g) (hb : ∀ t, g t ∈ Set.Icc (0:ℝ) 1)
    (S : Finset (specGroup d)) (x : ℕ → Solo) :
    (∑ i ∈ S, ‖∫ t, (g (e.translate (x,t)):ℂ) * specCoord (specRep d i)
      (e.translate (x,t)) ∂μ‖ ^ (5/2:ℝ)) ≤ specRestriction := by
  have hc : Continuous (fun t => g (e.translate (x,t))) :=
    hg.comp (e.translate_continuous.comp (continuous_const.prodMk continuous_id))
  have hu := (hw.mask hd hs _ hc (fun _ => hb _)).2 S
  have he (i : specGroup d) :
      (∫ t, (g (e.translate (x,t)):ℂ) * specCoord (specRep d i) (e.translate (x,t)) ∂μ) =
      specCoord (specRep d i) (e.point 0 0 x) *
        ∫ t, (g (e.translate (x,t)):ℂ) * specCoord (specRep d i) t ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [e.coord_translate, mul_left_comm]
  simp only [he,norm_mul,norm_specCoord,one_mul]
  exact hu

end BilateralAnchor
