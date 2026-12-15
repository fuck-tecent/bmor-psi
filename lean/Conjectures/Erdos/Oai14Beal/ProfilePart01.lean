import Conjectures.Erdos.Oai14Beal.ConePart01
import Conjectures.Erdos.Oai14Beal.Projection
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Profile/Shape.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile

structure Shape where
  X : Type → Type
  [group (R : Type) [CommRing R] : AddCommGroup (X R)]
  D : Type
  [finite : Finite D]
  w : D → ℕ
  pos : ∀ d, 0 < w d
  coord {R : Type} [CommRing R] : X R ≃ (D → R)
  map {R A : Type} [CommRing R] [CommRing A] : (R →+* A) → (X R →+ X A)
  scale {R : Type} [CommRing R] : R → (X R →+ X R)
  coord_map {R A : Type} [CommRing R] [CommRing A]
    (f : R →+* A) (x : X R) (d : D) : coord (map f x) d = f (coord x d)
  coord_scale {R : Type} [CommRing R] (c : R) (x : X R) (d : D) :
    coord (scale c x) d = c ^ w d * coord x d

instance instNumberTheoryBealProfileShapeShapegroup : OAI.fieldType (@Shape.group) := @Shape.group
instance instNumberTheoryBealProfileShapeShapefinite : OAI.fieldType (@Shape.finite) := @Shape.finite
@[simp] theorem simpNumberTheoryBealProfileShapeShapecoord_map : OAI.fieldType (@Shape.coord_map) := @Shape.coord_map
@[simp] theorem simpNumberTheoryBealProfileShapeShapecoord_scale : OAI.fieldType (@Shape.coord_scale) := @Shape.coord_scale

namespace Shape

variable {R A : Type} [CommRing R] [CommRing A] (S : Shape)

instance [Finite R] : Finite (S.X R) := Finite.of_equiv _ S.coord.symm

lemma ext {x y : S.X R} (h : ∀ d, S.coord x d = S.coord y d) : x = y :=
  S.coord.injective <| funext h

@[simp]
lemma coord_zero (d : S.D) : S.coord (0 : S.X R) d = 0 := by
  simpa [zero_pow (S.pos d).ne'] using S.coord_scale (0 : R) 0 d

@[simp]
lemma scale_one_apply (x : S.X R) : S.scale (1 : R) x = x :=
  S.ext (by simp)

@[simp]
lemma scale_zero_apply (x : S.X R) : S.scale (0 : R) x = 0 :=
  S.ext fun d => by simp [zero_pow (S.pos d).ne']

lemma scale_mul_apply (a b : R) (x : S.X R) :
    S.scale (a * b) x = S.scale a (S.scale b x) :=
  S.ext (by simp [mul_pow, mul_assoc])

lemma map_scale (f : R →+* A) (a : R) (x : S.X R) :
    S.map f (S.scale a x) = S.scale (f a) (S.map f x) :=
  S.ext (by simp)

abbrev id : Shape where
  X R := R
  group := by intros; infer_instance
  D := Unit
  w _ := 1
  pos _ := Nat.zero_lt_succ _
  coord := (Equiv.funUnique _ _).symm
  map f := f.toAddMonoidHom
  scale c := AddMonoidHom.mulLeft c
  coord_map _ _ _ := rfl
  coord_scale _ _ _ := by rw [pow_one]; rfl

structure Unary (m n : ℕ) (S T : Shape) where
  f {R : Type} [CommRing R] : S.X R →+ T.X R
  map_f {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) (x : S.X R) :
    T.map φ (f x) = f (S.map φ x)
  f_scale {R : Type} [CommRing R] (c : R) (x : S.X R) :
    f (S.scale (c ^ m) x) = T.scale (c ^ n) (f x)

structure Bilin (S T U : Shape) where
  f {R : Type} [CommRing R] : S.X R →+ T.X R →+ U.X R
  map_f {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) (x : S.X R) (y : T.X R) :
    U.map φ (f x y) = f (S.map φ x) (T.map φ y)
  scale_l {R : Type} [CommRing R] (c : R) (x : S.X R) (y : T.X R) :
    f (S.scale c x) y = U.scale c (f x y)
  scale_r {R : Type} [CommRing R] (c : R) (x : S.X R) (y : T.X R) :
    f x (T.scale c y) = U.scale c (f x y)

abbrev mul : Bilin id id id where
  f := AddMonoidHom.mul
  map_f φ := map_mul φ
  scale_l c x y := mul_assoc c x y
  scale_r c x y := mul_left_comm x c y

def Unary.Reflects {m n : ℕ} {S T : Shape} (g : Unary m n S T) : Prop :=
  ∀ i, ∃ j, m * S.w i = n * T.w j ∧
    ∀ {R : Type} [CommRing R] (x : S.X R), T.coord (g.f x) j = S.coord x i

end Shape
end OAI.NumberTheory.Beal.Profile

end
end
end

/- OAI/NumberTheory/Beal/Band.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal

structure Band where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  lt : lo < hi

theorem Band.ext {first second : Band}
    (e0 : first.lo = second.lo)
    (e1 : first.hi = second.hi) : first = second := by
  cases first; cases second; simp_all

namespace Band

instance : Inhabited Band := ⟨⟨1, 2, zero_lt_one, one_lt_two⟩⟩

instance : SetLike Band ℝ where
  coe I := Set.Ico I.lo I.hi
  coe_injective := by
    intro I J h
    obtain ⟨h1, h2⟩ := (Set.Ico_eq_Ico_iff (.inl I.lt)).mp h
    exact Band.ext h1 h2

instance : PartialOrder Band := PartialOrder.lift _ SetLike.coe_injective

instance : IsConcreteLE Band ℝ := ⟨Iff.rfl⟩

variable {I J : Band} {r : ℝ}

theorem mem_iff : r ∈ I ↔ I.lo ≤ r ∧ r < I.hi := Iff.rfl

theorem le_iff : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Set.Ico_subset_Ico_iff I.lt

variable (I)

theorem coe_eq : (I : Set ℝ) = Set.Ico I.lo I.hi := rfl

@[simp] theorem lo_mem : I.lo ∈ I := ⟨le_rfl, I.lt⟩

theorem hi_pos : 0 < I.hi := I.pos.trans I.lt

theorem mem_pos (h : r ∈ I) : 0 < r := I.pos.trans_le h.1

def len : ℝ := Real.log (I.hi / I.lo)

theorem len_pos : 0 < I.len := Real.log_pos ((one_lt_div I.pos).mpr I.lt)

theorem len_eq : I.len = Real.log I.hi - Real.log I.lo :=
  Real.log_div I.hi_pos.ne' I.pos.ne'

@[simp] theorem exp_len : Real.exp I.len = I.hi / I.lo :=
  Real.exp_log (div_pos I.hi_pos I.pos)

def width : ℝ := 1 / I.lo - 1 / I.hi

theorem width_pos : 0 < I.width := sub_pos.mpr (one_div_lt_one_div_of_lt I.pos I.lt)

variable (c : ℝ) (hc : 0 < c)

def scale (c : ℝ) (hc : 0 < c) : Band :=
  ⟨c * I.lo, c * I.hi, mul_pos hc I.pos, mul_lt_mul_of_pos_left I.lt hc⟩

@[simp] theorem lo_scale : (I.scale c hc).lo = c * I.lo := rfl
@[simp] theorem hi_scale : (I.scale c hc).hi = c * I.hi := rfl

theorem mem_scale : r ∈ I.scale c hc ↔ r/c ∈ I := by
  simp only [mem_iff, lo_scale, hi_scale, le_div_iff₀' hc, div_lt_iff₀' hc]

@[simp] theorem mul_mem_scale : c*r ∈ I.scale c hc ↔ r ∈ I := by
  rw [mem_scale, mul_div_cancel_left₀ _ hc.ne']

@[simp] theorem len_scale : (I.scale c hc).len = I.len := by
  rw [len, hi_scale, lo_scale, mul_div_mul_left _ _ hc.ne']
  rfl

@[simp] theorem width_scale : (I.scale c hc).width = I.width / c := by
  simp [width, div_eq_mul_inv, sub_mul]

@[simp] theorem scale_one : I.scale 1 zero_lt_one = I := by
  apply Band.ext <;> simp

theorem scale_scale (d : ℝ) (hd : 0 < d) :
    (I.scale c hc).scale d hd = I.scale (d*c) (mul_pos hd hc) := by
  apply Band.ext <;> simp [mul_assoc]

end Band
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/Profile/LogHaar.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile
open MeasureTheory Set Filter Real
open scoped ENNReal

def logHaar : Measure ℝ := volume.map exp

variable {a b : ℝ}

lemma exp_measurableEmbedding : MeasurableEmbedding exp :=
  continuous_exp.measurableEmbedding exp_injective

lemma logHaar_apply (s : Set ℝ) : logHaar s = volume (exp ⁻¹' s) :=
  exp_measurableEmbedding.map_apply _ _

lemma logHaar_ae_pos : ∀ᵐ r ∂logHaar, 0 < r := by
  rw [logHaar, ae_map_iff exp_measurableEmbedding.measurable.aemeasurable measurableSet_Ioi]
  exact Eventually.of_forall exp_pos

lemma logHaar_withDensity :
    logHaar = (volume.restrict (Ioi (0 : ℝ))).withDensity (fun r => ENNReal.ofReal r⁻¹) := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs,
    lintegral_deriv_eq_volume_image_of_monotoneOn (hs.inter measurableSet_Ioi)
      (f := log) (f' := fun r => r⁻¹)]
  · rw [logHaar_apply]; congr 1
    ext x
    constructor
    · intro hx; exact ⟨exp x, ⟨hx, exp_pos _⟩, log_exp x⟩
    · rintro ⟨y, ⟨hy,hy'⟩, rfl⟩; rwa [mem_preimage, exp_log hy']
  · intro x hx; exact (hasDerivAt_log (ne_of_gt hx.2)).hasDerivWithinAt
  · intro x hx y _ h; exact Real.log_le_log hx.2 h

lemma logHaar_ac : logHaar ≪ volume := by
  rw [logHaar_withDensity]
  exact (withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

instance : NullSingletonClass logHaar where
  measure_singleton _ := logHaar_ac (measure_singleton _)

instance : SigmaFinite logHaar :=
  exp_measurableEmbedding.sigmaFinite_map

lemma logHaar_Ioc (ha : 0 < a) (hb : 0 < b) :
    logHaar (Ioc a b) = ENNReal.ofReal (log b - log a) := by
  rw [logHaar_apply, show exp ⁻¹' Ioc a b = Ioc (log a) (log b) from by
    ext x; rw [mem_preimage, mem_Ioc, mem_Ioc, log_lt_iff_lt_exp ha, le_log_iff_exp_le hb],
    volume_Ioc]

lemma logHaar_Icc (ha : 0 < a) (hb : 0 < b) :
    logHaar (Icc a b) = ENNReal.ofReal (log b - log a) := by
  rw [measure_congr Ioc_ae_eq_Icc.symm, logHaar_Ioc ha hb]

lemma logHaar_Ico (ha : 0 < a) (hb : 0 < b) :
    logHaar (Ico a b) = ENNReal.ofReal (log b - log a) := by
  rw [measure_congr Ico_ae_eq_Icc, logHaar_Icc ha hb]

lemma logHaar_Ioo (ha : 0 < a) (hb : 0 < b) :
    logHaar (Ioo a b) = ENNReal.ofReal (log b - log a) := by
  rw [measure_congr Ioo_ae_eq_Ioc, logHaar_Ioc ha hb]

lemma logHaar_real_Ioc (ha : 0 < a) (hab : a ≤ b) :
    logHaar.real (Ioc a b) = log b - log a := by
  rw [Measure.real, logHaar_Ioc ha (ha.trans_le hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log ha hab))]

lemma logHaar_real_Icc (ha : 0 < a) (hab : a ≤ b) :
    logHaar.real (Icc a b) = log b - log a := by
  rw [Measure.real, logHaar_Icc ha (ha.trans_le hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log ha hab))]

lemma logHaar_real_Ico (ha : 0 < a) (hab : a ≤ b) :
    logHaar.real (Ico a b) = log b - log a := by
  rw [Measure.real, logHaar_Ico ha (ha.trans_le hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log ha hab))]

lemma logHaar_real_Ioo (ha : 0 < a) (hab : a ≤ b) :
    logHaar.real (Ioo a b) = log b - log a := by
  rw [Measure.real, logHaar_Ioo ha (ha.trans_le hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log ha hab))]

lemma logHaar_mul (ha : 0 < a) :
    MeasurePreserving (fun r => a * r) logHaar logHaar := by
  have m := (measurePreserving_add_left volume (log a))
  refine ⟨by fun_prop, ?_⟩
  rw [logHaar, Measure.map_map (by fun_prop) continuous_exp.measurable,
    show (fun r => a * r) ∘ exp = exp ∘ (fun x => log a + x) from by
      ext x; simp only [Function.comp_apply, exp_add, exp_log ha],
    ← Measure.map_map continuous_exp.measurable m.measurable, m.map_eq]

lemma logHaar_inv : MeasurePreserving Inv.inv logHaar logHaar := by
  refine ⟨measurable_inv, ?_⟩
  rw [logHaar, Measure.map_map measurable_inv continuous_exp.measurable,
    show Inv.inv ∘ exp = exp ∘ Neg.neg from by
      ext x; simp only [Function.comp_apply, exp_neg],
    ← Measure.map_map continuous_exp.measurable measurable_neg,
    Measure.map_neg_eq_self]

lemma mul_me (ha : 0 < a) : MeasurableEmbedding (fun r => a * r) :=
  (continuous_const.mul continuous_id').measurableEmbedding
    (fun _ _ e => mul_left_cancel₀ ha.ne' e)

lemma logHaar_preimage_mul (ha : 0 < a) (s : Set ℝ) :
    logHaar ((fun r => a * r) ⁻¹' s) = logHaar s := by
  rw [← (mul_me ha).map_apply, (logHaar_mul ha).map_eq]

lemma logHaar_image_mul (ha : 0 < a) (s : Set ℝ) :
    logHaar ((fun r => a * r) '' s) = logHaar s := by
  rw [← logHaar_preimage_mul ha, preimage_image_eq _ (mul_me ha).injective]

lemma logHaar_integral_mul (ha : 0 < a) (f : ℝ → ℝ) :
    ∫ r, f (a * r) ∂logHaar = ∫ r, f r ∂logHaar :=
  (logHaar_mul ha).integral_comp (mul_me ha) _

lemma logHaar_integrable_mul (ha : 0 < a) (f : ℝ → ℝ) :
    Integrable (fun r => f (a * r)) logHaar ↔ Integrable f logHaar :=
  (logHaar_mul ha).integrable_comp_emb (mul_me ha)

lemma logHaar_integrableOn_Ioi_inv (ha : 0 < a) :
    IntegrableOn (fun r => r⁻¹) (Ioi a) logHaar := by
  rw [IntegrableOn, logHaar, exp_measurableEmbedding.restrict_map,
    exp_measurableEmbedding.integrable_map_iff,
    show exp ⁻¹' Ioi a = Ioi (log a) from by
      ext x; rw [mem_preimage, mem_Ioi, mem_Ioi, log_lt_iff_lt_exp ha]]
  simpa only [IntegrableOn, Function.comp_def, ← exp_neg] using integrableOn_exp_neg_Ioi (log a)

lemma logHaar_integral_Ioi_inv (ha : 0 < a) :
    ∫ r in Ioi a, r⁻¹ ∂logHaar = a⁻¹ := by
  rw [logHaar, exp_measurableEmbedding.setIntegral_map,
    show exp ⁻¹' Ioi a = Ioi (log a) from by
      ext x; rw [mem_preimage, mem_Ioi, mem_Ioi, log_lt_iff_lt_exp ha]]
  simpa only [exp_neg, exp_log ha] using integral_exp_neg_Ioi (log a)

lemma logHaar_integrableOn_Ici_inv (ha : 0 < a) :
    IntegrableOn (fun r => r⁻¹) (Ici a) logHaar := by
  rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact logHaar_integrableOn_Ioi_inv ha

lemma logHaar_integral_Icc_inv (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in Icc a b, r⁻¹ ∂logHaar = a⁻¹ - b⁻¹ := by
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← Ioi_sdiff_Ioi,
    setIntegral_sdiff measurableSet_Ioi (logHaar_integrableOn_Ioi_inv ha) (Ioi_subset_Ioi hab),
    logHaar_integral_Ioi_inv ha, logHaar_integral_Ioi_inv (ha.trans_le hab)]

end OAI.NumberTheory.Beal.Profile

end
end
end

/- OAI/NumberTheory/Beal/Profile/Radial.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile
open MeasureTheory Set Filter
open scoped Topology ENNReal

structure Radial (a : ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  le ⦃r : ℝ⦄ : 0 < r → a ≤ f r
  bdd : ∃ M, ∀ r : ℝ, 0 < r → f r ≤ M
  near : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r = a

structure Window (a : ℝ) (f : ℝ → ℝ) : Prop extends Radial a f where
  far : ∀ᶠ r in atTop, f r = a

structure IsBand (s : Set ℝ) : Prop where
  measurable : MeasurableSet s
  lower : ∃ a : ℝ, 0 < a ∧ s ⊆ Ici a
  upper : ∃ b : ℝ, s ⊆ Iic b

variable {a b t : ℝ} {f g : ℝ → ℝ} {s : Set ℝ}

lemma Radial.const (a : ℝ) : Radial a (fun _ => a) :=
  ⟨measurable_const, fun _ _ => le_rfl, ⟨a, fun _ _ => le_rfl⟩, Eventually.of_forall (fun _ => rfl)⟩

lemma Window.const (a : ℝ) : Window a (fun _ => a) :=
  ⟨.const _, Eventually.of_forall (fun _ => rfl)⟩

lemma Radial.lower (hf : Radial a f) :
    ∃ l : ℝ, 0 < l ∧ ∀ r, 0 < r → r < l → f r = a := by
  obtain ⟨l, hl, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hf.near
  exact ⟨l, hl, fun _ hp hq => h ⟨hp, hq⟩⟩

lemma Radial.of_le (hf : Radial a f) (hg : Measurable g)
    (hl : ∀ r, 0 < r → a ≤ g r) (hu : ∀ r, 0 < r → g r ≤ f r) :
    Radial a g := by
  refine ⟨hg, hl, ?_, ?_⟩

  · obtain ⟨M, h⟩ := hf.bdd
    exact ⟨_, fun r hr => (hu r hr).trans (h r hr)⟩
  · filter_upwards [hf.near, self_mem_nhdsWithin] with r he hr
    exact ((hu r hr).trans_eq he).antisymm (hl r hr)

lemma Window.of_le (hf : Window a f) (hg : Measurable g)
    (hl : ∀ r, 0 < r → a ≤ g r) (hu : ∀ r, 0 < r → g r ≤ f r) :
    Window a g := by
  refine ⟨hf.toRadial.of_le hg hl hu, ?_⟩
  filter_upwards [hf.far, eventually_gt_atTop 0] with r he hr
  exact ((hu r hr).trans_eq he).antisymm (hl r hr)

lemma Radial.map₂ (hf : Radial a f) (hg : Radial b g) {φ : ℝ → ℝ → ℝ}
    (hm : Measurable (Function.uncurry φ))
    (h : ∀ {x x' y y'}, x ≤ x' → y ≤ y' → φ x y ≤ φ x' y') :
    Radial (φ a b) (fun r => φ (f r) (g r)) := by
  refine ⟨hm.comp (hf.measurable.prodMk hg.measurable), fun _ hr => h (hf.le hr) (hg.le hr), ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hf.bdd
    obtain ⟨N, hN⟩ := hg.bdd
    exact ⟨_, fun r hr => h (hM r hr) (hN r hr)⟩
  · filter_upwards [hf.near, hg.near] with r he he'
    exact congrArg₂ φ he he'

lemma Window.map₂ (hf : Window a f) (hg : Window b g) {φ : ℝ → ℝ → ℝ}
    (hm : Measurable (Function.uncurry φ))
    (h : ∀ {x x' y y'}, x ≤ x' → y ≤ y' → φ x y ≤ φ x' y') :
    Window (φ a b) (fun r => φ (f r) (g r)) := by
  refine ⟨hf.toRadial.map₂ hg.toRadial hm h, ?_⟩
  filter_upwards [hf.far, hg.far] with r he he'
  exact congrArg₂ φ he he'

lemma Radial.sup₂ (hf : Radial a f) (hg : Radial b g) :
    Radial (max a b) (fun r => max (f r) (g r)) :=
  hf.map₂ hg (measurable_fst.max measurable_snd) max_le_max

lemma Radial.sup (hf : Radial a f) (hg : Radial a g) :
    Radial a (fun r => max (f r) (g r)) :=
  max_self a ▸ hf.sup₂ hg

lemma Radial.inf₂ (hf : Radial a f) (hg : Radial b g) :
    Radial (min a b) (fun r => min (f r) (g r)) :=
  hf.map₂ hg (measurable_fst.min measurable_snd) min_le_min

lemma Radial.inf (hf : Radial a f) (hg : Radial a g) :
    Radial a (fun r => min (f r) (g r)) :=
  min_self a ▸ hf.inf₂ hg

lemma Window.sup₂ (hf : Window a f) (hg : Window b g) :
    Window (max a b) (fun r => max (f r) (g r)) :=
  hf.map₂ hg (measurable_fst.max measurable_snd) max_le_max

lemma Window.sup (hf : Window a f) (hg : Window a g) :
    Window a (fun r => max (f r) (g r)) :=
  max_self a ▸ hf.sup₂ hg

lemma Window.inf₂ (hf : Window a f) (hg : Window b g) :
    Window (min a b) (fun r => min (f r) (g r)) :=
  hf.map₂ hg (measurable_fst.min measurable_snd) min_le_min

lemma Window.inf (hf : Window a f) (hg : Window a g) :
    Window a (fun r => min (f r) (g r)) :=
  min_self a ▸ hf.inf₂ hg

lemma Radial.raise (hf : Radial a f) (h : a ≤ b) :
    Radial b (fun r => max b (f r)) := by
  simpa only [max_eq_left h] using (Radial.const b).sup₂ hf

lemma Radial.add (hf : Radial a f) (hg : Radial b g) :
    Radial (a + b) (fun r => f r + g r) :=
  hf.map₂ (φ := (· + ·)) hg (measurable_fst.add measurable_snd) add_le_add

lemma Radial.shift (hf : Radial a f) (t : ℝ) :
    Radial (a + t) (fun r => f r + t) :=
  hf.add (.const _)

lemma Radial.const_mul (hf : Radial a f) (ht : 0 ≤ t) :
    Radial (t * a) (fun r => t * f r) :=
  hf.map₂ (φ := fun x _ => t * x) hf (measurable_const.mul measurable_fst)
    (fun h _ => mul_le_mul_of_nonneg_left h ht)

lemma Radial.tilt (hf : Radial a f) (ht : 0 ≤ t) :
    Radial a (fun r => max a (f r - t / r)) :=
  hf.of_le (measurable_const.max (hf.measurable.sub (measurable_const.div measurable_id')))
    (fun _ _ => le_max_left ..)
    (fun _ hr => max_le (hf.le hr) (sub_le_self _ (div_nonneg ht hr.le)))

lemma Window.raise (hf : Window a f) (h : a ≤ b) :
    Window b (fun r => max b (f r)) := by
  simpa only [max_eq_left h] using (Window.const b).sup₂ hf

lemma Window.add (hf : Window a f) (hg : Window b g) :
    Window (a + b) (fun r => f r + g r) :=
  hf.map₂ (φ := (· + ·)) hg (measurable_fst.add measurable_snd) add_le_add

lemma Window.shift (hf : Window a f) (t : ℝ) :
    Window (a + t) (fun r => f r + t) :=
  hf.add (.const _)

lemma Window.const_mul (hf : Window a f) (ht : 0 ≤ t) :
    Window (t * a) (fun r => t * f r) :=
  hf.map₂ (φ := fun x _ => t * x) hf (measurable_const.mul measurable_fst)
    (fun h _ => mul_le_mul_of_nonneg_left h ht)

lemma Window.tilt (hf : Window a f) (ht : 0 ≤ t) :
    Window a (fun r => max a (f r - t / r)) :=
  hf.of_le (measurable_const.max (hf.measurable.sub (measurable_const.div measurable_id')))
    (fun _ _ => le_max_left ..)
    (fun _ hr => max_le (hf.le hr) (sub_le_self _ (div_nonneg ht hr.le)))

lemma Radial.dilate (hf : Radial a f) (ht : 0 < t) :
    Radial a (fun r => f (t * r)) := by
  refine ⟨hf.measurable.comp (by fun_prop), fun _ hr => hf.le (mul_pos ht hr), ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hf.bdd
    exact ⟨_, fun _ hr => hM _ (mul_pos ht hr)⟩
  · have h : Tendsto (fun r => t * r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · apply tendsto_nhdsWithin_of_tendsto_nhds
        simpa only [id_eq, mul_zero] using (@tendsto_id ℝ (𝓝 0)).const_mul t
      · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos ht hr
    exact h.eventually hf.near

lemma Window.dilate (hf : Window a f) (ht : 0 < t) :
    Window a (fun r => f (t * r)) :=
  ⟨hf.toRadial.dilate ht,
    (tendsto_id.const_mul_atTop ht).eventually hf.far⟩

lemma Radial.hinge (a b : ℝ) (ht : 0 < t) :
    Radial a (fun r => max a (b - t / r)) := by
  refine ⟨by fun_prop, fun _ _ => le_max_left .., ⟨max a b, ?_⟩, ?_⟩
  · exact fun _ hr => max_le_max_left _ (sub_le_self _ (div_nonneg ht.le hr.le))
  · have h : Tendsto (fun r => t / r) (𝓝[>] (0 : ℝ)) atTop := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop ht
    filter_upwards [h.eventually (eventually_ge_atTop (b - a))] with r hr
    exact max_eq_left (sub_le_comm.mpr hr)

open Classical in

def rise (a t : ℝ) (s : Set ℝ) (r : ℝ) : ℝ :=
  if r ∈ s then max a t else a

lemma radial_rise (a t : ℝ) (hs : MeasurableSet s)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∉ s) : Radial a (rise a t s) := by
  classical
  refine ⟨Measurable.ite hs measurable_const measurable_const, ?_, ⟨max a t, ?_⟩, ?_⟩
  · intro r _; unfold rise; split <;> simp
  · intro r _; unfold rise; split <;> simp
  · filter_upwards [h] with r hr using ite_eq_right hr

lemma rise_of_mem (a t : ℝ) {r : ℝ} (h : r ∈ s) : rise a t s r = max a t :=
  ite_eq_left h

lemma rise_of_notMem (a t : ℝ) {r : ℝ} (h : r ∉ s) : rise a t s r = a :=
  ite_eq_right h

lemma integral_rise {μ : Measure ℝ} (hs : MeasurableSet s) :
    ∫ r, rise a t s r - a ∂μ = μ.real s * (max a t - a) := by
  have e : (fun r => rise a t s r - a) = s.indicator (fun _ => max a t - a) := by
    classical
    ext r; by_cases h : r ∈ s
    · rw [rise_of_mem _ _ h, indicator_of_mem h]
    · rw [rise_of_notMem _ _ h, indicator_of_notMem h, sub_self]
  rw [e, integral_indicator hs, setIntegral_const, smul_eq_mul]

lemma IsBand.pos (h : IsBand s) {r : ℝ} (hr : r ∈ s) : 0 < r := by
  obtain ⟨l, hl, hl'⟩ := h.lower
  exact hl.trans_le (hl' hr)

lemma IsBand.compactRange (h : IsBand s) :
    ∃ l u, 0 < l ∧ l < u ∧ s ⊆ Icc l u := by
  obtain ⟨l, hl, hl'⟩ := h.lower
  obtain ⟨u, hu⟩ := h.upper
  obtain ⟨v, hv⟩ := exists_gt (max l u)
  obtain ⟨hv₁, hv₂⟩ := max_lt_iff.mp hv
  exact ⟨l, v, hl, hv₁, fun _ hr => ⟨hl' hr, (hu hr).trans hv₂.le⟩⟩

lemma IsBand.mass_lt_top (h : IsBand s) : logHaar s < ∞ := by
  obtain ⟨l, u, hl, hlu, hsub⟩ := h.compactRange
  apply lt_of_le_of_lt (measure_mono hsub)
  rw [logHaar_Icc hl (hl.trans hlu)]
  exact ENNReal.ofReal_lt_top

lemma IsBand.subset {s' : Set ℝ} (h : IsBand s) (hs : s' ⊆ s)
    (hm : MeasurableSet s') : IsBand s' := by
  obtain ⟨l, hl, hl'⟩ := h.lower
  obtain ⟨u, hu⟩ := h.upper
  exact ⟨hm, ⟨l, hl, hs.trans hl'⟩, ⟨u, hs.trans hu⟩⟩

lemma isBand_Icc (ha : 0 < a) (b : ℝ) : IsBand (Icc a b) :=
  ⟨measurableSet_Icc, ⟨a, ha, fun _ h => h.1⟩, ⟨b, fun _ h => h.2⟩⟩

lemma isBand_Ico (ha : 0 < a) (b : ℝ) : IsBand (Ico a b) :=
  (isBand_Icc ha b).subset Ico_subset_Icc_self measurableSet_Ico

lemma IsBand.empty : IsBand (∅ : Set ℝ) :=
  (isBand_Icc one_pos 1).subset (empty_subset _) (by simp)

lemma IsBand.near (h : IsBand s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∉ s := by
  obtain ⟨l, hl, hl'⟩ := h.lower
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)] with r hr
  exact fun hr' => not_lt.mpr (hl' hr') hr

lemma IsBand.far (h : IsBand s) : ∀ᶠ r in atTop, r ∉ s := by
  obtain ⟨u, hu⟩ := h.upper
  filter_upwards [eventually_gt_atTop u] with r hr
  exact fun hr' => not_lt.mpr (hu hr') hr

lemma IsBand.union {s' : Set ℝ} (h : IsBand s) (h' : IsBand s') :
    IsBand (s ∪ s') := by
  obtain ⟨l, hl, hls⟩ := h.lower
  obtain ⟨l', hl', hls'⟩ := h'.lower
  obtain ⟨u, hus⟩ := h.upper
  obtain ⟨u', hus'⟩ := h'.upper
  refine ⟨h.measurable.union h'.measurable, ⟨min l l', lt_min hl hl', ?_⟩, ⟨max u u', ?_⟩⟩
  · rintro _ (hr | hr)
    · exact mem_Ici.mpr <| (min_le_left _ _).trans (mem_Ici.mp (hls hr))
    · exact mem_Ici.mpr <| (min_le_right _ _).trans (mem_Ici.mp (hls' hr))
  · rintro _ (hr | hr)
    · exact mem_Iic.mpr <| le_trans (mem_Iic.mp (hus hr)) (le_max_left _ _)
    · exact mem_Iic.mpr <| le_trans (mem_Iic.mp (hus' hr)) (le_max_right _ _)

lemma IsBand.dilate (h : IsBand s) (ht : 0 < t) :
    IsBand ((fun r => t * r) ⁻¹' s) := by
  obtain ⟨l, hl, hls⟩ := h.lower
  obtain ⟨u, hus⟩ := h.upper
  exact ⟨h.measurable.preimage (by fun_prop), ⟨l / t, div_pos hl ht,
    fun _ h => (div_le_iff₀' ht).mpr (hls h)⟩, ⟨u / t, fun _ h => (le_div_iff₀' ht).mpr (hus h)⟩⟩

lemma IsBand.window_rise (h : IsBand s) (a t : ℝ) : Window a (rise a t s) :=
  ⟨radial_rise a t h.measurable h.near, h.far.mono fun _ hr => rise_of_notMem _ _ hr⟩

lemma IsBand.window (h : IsBand s) (hm : Measurable f)
    (hout : ∀ r, 0 < r → r ∉ s → f r = a)
    (hlo : ∀ r ∈ s, a ≤ f r) (M : ℝ) (hhi : ∀ r ∈ s, f r ≤ M) :
    Window a f := by
  apply (h.window_rise a M).of_le hm
  · intro r hr; by_cases hs : r ∈ s
    · exact hlo r hs
    · rw [hout r hr hs]
  · intro r hr; by_cases hs : r ∈ s
    · rw [rise_of_mem _ _ hs]; exact (hhi r hs).trans (le_max_right ..)
    · rw [hout r hr hs, rise_of_notMem _ _ hs]

lemma Window.band (hf : Window a f) : IsBand {r | 0 < r ∧ f r ≠ a} := by
  obtain ⟨l, hl, h⟩ := hf.toRadial.lower
  obtain ⟨u, h'⟩ := eventually_atTop.mp hf.far

  refine ⟨(show MeasurableSet (Ioi (0:ℝ) ∩ {r | f r = a}ᶜ) from measurableSet_Ioi.inter (measurableSet_eq_fun hf.measurable measurable_const).compl),
    ⟨l, hl, fun r hr => ?_⟩, ⟨u, fun r hr => ?_⟩⟩
  · exact mem_Ici.mpr <| le_of_not_gt fun hr' => hr.2 (h r hr.1 hr')
  · exact mem_Iic.mpr <| le_of_not_gt fun hr' => hr.2 (h' r hr'.le)

lemma Radial.integrable_of_support (hf : Radial a f) {μ : Measure ℝ}
    (hp : ∀ᵐ r ∂μ, 0 < r) (hs : MeasurableSet s) (hμ : μ s < ∞)
    (hout : ∀ r, 0 < r → r ∉ s → f r = a) :
    Integrable (fun r => f r - a) μ := by
  obtain ⟨M, hM⟩ := hf.bdd
  have hint : Integrable (s.indicator (fun _ => M - a)) μ :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hμ.ne)
  apply hint.mono' (hf.measurable.sub measurable_const).aestronglyMeasurable
  filter_upwards [hp] with r hr
  rw [Pi.sub_apply, Real.norm_of_nonneg (sub_nonneg.mpr (hf.le hr))]
  by_cases h : r ∈ s
  · rw [indicator_of_mem h]
    exact sub_le_sub_right (hM r hr) a
  · rw [indicator_of_notMem h, hout r hr h, sub_self]

lemma Radial.integrable (hf : Radial a f) {μ : Measure ℝ}
    (hp : ∀ᵐ r ∂μ, 0 < r) (hμ : ∀ l, 0 < l → μ (Ici l) < ∞) :
    Integrable (fun r => f r - a) μ := by
  obtain ⟨l, hl, h⟩ := hf.lower
  exact hf.integrable_of_support hp measurableSet_Ici (hμ l hl)
    fun r hr hlo => h r hr (not_le.mp hlo)

lemma Window.logIntegrable (hf : Window a f) :
    Integrable (fun r => f r - a) logHaar :=
  hf.toRadial.integrable_of_support logHaar_ae_pos hf.band.measurable hf.band.mass_lt_top
    fun _ hr hlo => by_contra fun hh => hlo ⟨hr, hh⟩

lemma Radial.logIntegrable_sub (hf : Radial a f) (hg : Radial a g)
    (K : ℝ) (hk : ∀ r, 0 < r → |f r - g r| ≤ K / r) :
    Integrable (fun r => f r - g r) logHaar := by
  obtain ⟨l, hl, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hf.near.and hg.near)
  have hi : Integrable ((Ici l).indicator (fun r => K / r)) logHaar := by
    rw [integrable_indicator_iff measurableSet_Ici]
    simpa only [IntegrableOn, div_eq_mul_inv] using (logHaar_integrableOn_Ici_inv hl).const_mul K
  apply hi.mono' (hf.measurable.sub hg.measurable).aestronglyMeasurable
  filter_upwards [logHaar_ae_pos] with r hr
  rw [Pi.sub_apply, Real.norm_eq_abs]
  rcases lt_or_ge r l with hlo|hhi
  · obtain ⟨hf', hg'⟩ := h ⟨hr, hlo⟩
    rw [indicator_of_notMem (show r ∉ Ici l from hlo.not_ge), hf', hg', sub_self, abs_zero]
  · rw [indicator_of_mem (mem_Ici.mpr hhi)]
    exact hk r hr

end OAI.NumberTheory.Beal.Profile

end
end
end

/- OAI/NumberTheory/Beal/WindowPrice/Test.lean -/
section
section
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

namespace OAI.NumberTheory.Beal.WindowPrice
open Cone

def psi (z : ℝ) : ℝ :=
  (1 - Real.eulerMascheroniConstant - Real.log (1-z) - z * Real.log z / (1-z)) / 2

section
variable (K : Type) [Field K] [NumberField K] {X : Type} (A : Env X)

structure Tap where
  cut : Cut
  x : X → 𝓞 K
  typed : A.Typed cut.I x

  m : ℕ

structure Win where
  cut : Cut
  x : X → 𝓞 K
  typed : A.Typed cut.I x

  d : 𝓞 K
  ne : d ≠ 0

  tau : ℝ
  nonneg : 0 ≤ tau

inductive Cmd where
  | tap (t : Tap K A)
  | win (w : Win K A) (D : Band)

abbrev Test := Multiset (Cmd K A × ℝ)
end

variable {K : Type} [Field K] [NumberField K] {X Y : Type} {A : Env X} {E : Env Y}

def Win.marker (I : Sector) (x : X → 𝓞 K) (tx : A.Typed I x) : Win K A :=
  ⟨.full I, x, tx, 1, one_ne_zero, 0, le_rfl⟩

def Tap.pull {f : Y → X} (hf : E.Local A f) (t : Tap K A) : Tap K E :=
  {t with x := t.x ∘ f, typed := t.typed.comp hf}

def Win.pull {f : Y → X} (hf : E.Local A f) (w : Win K A) : Win K E :=
  {w with x := w.x ∘ f, typed := w.typed.comp hf}

@[simp] def Cmd.pull {f : Y → X} (hf : E.Local A f) : Cmd K A → Cmd K E
  | .tap t => .tap (t.pull hf)
  | .win w D => .win (w.pull hf) D

def Win.rms [Finite X] (w : Win K A) : ℝ :=
  letI := Fintype.ofFinite X
  Real.log ((if w.cut.J = w.cut.I then (1 : ℝ) else 3) + Real.exp (2*w.tau) *
    (𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ ((w.x x : K) / w.d)‖ ^ 2)) / 2

@[simp] def Cmd.fee [Finite X] : Cmd K A → ℝ
  | .tap _ => 0
  | .win w D => w.cut.I.mass * D.width * (psi (D.lo / D.hi) + w.rms)

@[simp] def Cmd.discount : Cmd K A → ℝ
  | .tap _ => 0
  | .win w D => w.tau / D.hi

namespace Test

def run (c : Cmd K A) (h : ℝ) : Test K A := {(c, h)}

abbrev tap (t : Tap K A) : ℝ → Test K A := run (.tap t)

abbrev win (w : Win K A) (D : Band) : ℝ → Test K A := run (.win w D)

def pull {f : Y → X} (hf : E.Local A f) : Test K A →+ Test K E :=
  Multiset.mapAddMonoidHom fun ch => (ch.1.pull hf, ch.2)

def scale (g : ℝ) : Test K A →+ Test K A :=
  Multiset.mapAddMonoidHom fun ch => (ch.1, g * ch.2)

def discount (κ : ℝ) : Test K A →+ Test K A :=
  Multiset.mapAddMonoidHom fun ch => (ch.1, ch.2 - κ * ch.1.discount)

def fee [Finite X] : Test K A →+ ℝ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun ch => ch.1.fee)

def All (p : Win K A → Prop) (t : Test K A) : Prop :=
  ∀ w D h, (.win w D, h) ∈ t → p w

abbrev Taps : Test K A → Prop := All (fun _ => False)

abbrev Pure : Test K A → Prop := All (fun w => w.d = 1 ∧ w.tau = 0)

abbrev Covered (s : Finset (FinPlace K)) : Test K A → Prop :=
  All (fun w => ∀ v : FinPlace K, v ∉ s → v.abv w.d = 1)

omit [NumberField K] in
@[simp] theorem pull_run {f : Y → X} (hf : E.Local A f) (c : Cmd K A) (h : ℝ) :
    (run c h).pull hf = run (c.pull hf) h := by simp [run, pull]

@[simp] theorem fee_run [Finite X] (c : Cmd K A) (h : ℝ) :
    (run c h).fee = c.fee := by simp [run, fee]

variable (t t' : Test K A)

section
omit [NumberField K]

theorem induct {p : Test K A → Prop} (t : Test K A)
    (zero : p 0) (run : ∀ c h, p (run c h)) (add : ∀ a b, p a → p b → p (a+b)) : p t := by
  induction t using Multiset.induction_on with
  | empty => exact zero
  | cons ch t ih =>
    rw [← Multiset.singleton_add]
    exact add _ _ (run ch.1 ch.2) ih

theorem induct2 {p : Test K A → Prop} (t : Test K A)
    (zero : p 0) (tap : ∀ x h, p (tap x h)) (win : ∀ x D h, p (win x D h))
    (add : ∀ a b, p a → p b → p (a+b)) : p t := by
  refine induct t zero ?_ add
  rintro (x|w) h
  · exact tap _ _
  · exact win _ _ _

@[simp] theorem scale_run (g : ℝ) (c : Cmd K A) (h : ℝ) :
    (run c h).scale g = run c (g*h) := by simp [run, scale]

@[simp] theorem discount_run (κ : ℝ) (c : Cmd K A) (h : ℝ) :
    (run c h).discount κ = run c (h - κ*c.discount) := by simp [run, discount]

@[simp] theorem scale_one : t.scale 1 = t := by
  induction t using induct <;> simp_all

theorem scale_scale (g h : ℝ) : (t.scale g).scale h = t.scale (h*g) := by
  induction t using induct <;> simp_all [mul_assoc]

theorem pull_scale {f : Y → X} (hf : E.Local A f) (g : ℝ) :
    (t.scale g).pull hf = (t.pull hf).scale g := by
  induction t using induct <;> simp_all

variable (p : Win K A → Prop)

@[simp] theorem all_zero : All p 0 := by simp [All]
@[simp] theorem all_tap (c : Tap K A) (h : ℝ) : (tap c h).All p := by
  simp [All, tap, run]
@[simp] theorem all_win (w : Win K A) (D : Band) (h : ℝ) :
    (win w D h).All p ↔ p w := by
  simp [All, win, run]
  exact ⟨fun e => e _ _ _ rfl rfl rfl, by rintro a _ _ _ rfl _ _; exact a⟩
@[simp] theorem all_add : (t + t').All p ↔ t.All p ∧ t'.All p := by
  simp [All, or_imp, forall_and]
@[simp] theorem all_sum {ι : Type*} (s : Finset ι) (f : ι → Test K A) :
    (∑ i ∈ s, f i).All p ↔ ∀ i ∈ s, (f i).All p := by
  induction s using Finset.induction_on <;> simp_all

@[simp] theorem all_scale (g : ℝ) : (t.scale g).All p ↔ t.All p := by
  induction t using induct2 <;> simp_all
@[simp] theorem all_discount (κ : ℝ) : (t.discount κ).All p ↔ t.All p := by
  induction t using induct2 <;> simp_all

variable {t}

theorem Taps.pure (ht : t.Taps) : t.Pure :=
  fun _ _ _ h => (ht _ _ _ h).elim

theorem Pure.discount (ht : t.Pure) (κ : ℝ) : t.discount κ = t := by
  induction t using induct2 <;> simp_all
end

@[simp] theorem fee_scale [Finite X] (g : ℝ) : (t.scale g).fee = t.fee := by
  induction t using induct <;> simp_all

variable {t}

theorem Pure.covered (ht : t.Pure) (s : Finset (FinPlace K)) : t.Covered s := by
  intro w D h hmem v _
  simp [(ht w D h hmem).1]

theorem Taps.fee [Finite X] (ht : t.Taps) : t.fee = 0 := by
  induction t using induct2 <;> simp_all

end Test

end OAI.NumberTheory.Beal.WindowPrice

end
end
end

/- OAI/NumberTheory/Beal/Profile/Band.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Band
open Profile MeasureTheory

variable (I : Band)

lemma isBand : IsBand I := isBand_Ico I.pos _

lemma measurableSet : MeasurableSet (I : Set ℝ) := I.isBand.measurable

lemma logHaar_lt_top : logHaar I < ⊤ := I.isBand.mass_lt_top

lemma logHaar_real : logHaar.real I = I.len :=
  (logHaar_real_Ico I.pos I.lt.le).trans I.len_eq.symm

lemma integrable_inv :
    IntegrableOn (fun r => r⁻¹) I logHaar :=
  (logHaar_integrableOn_Ici_inv I.pos).mono_set Set.Ico_subset_Ici_self

lemma integral_inv :
    ∫ r in I, r⁻¹ ∂logHaar = I.width := by
  rw [coe_eq, Measure.restrict_congr_set Ico_ae_eq_Icc, logHaar_integral_Icc_inv I.pos I.lt.le,
    width, one_div, one_div]

def up (a t : ℝ) : ℝ → ℝ := rise a t I

open Classical in

def lid (a t c : ℝ) (r : ℝ) : ℝ :=
  if r ∈ I then max a (t + c / r) else a

variable (a t c : ℝ) {r : ℝ}

lemma up_of_mem (h : r ∈ I) : I.up a t r = max a t :=
  rise_of_mem a t h

lemma up_of_notMem (h : r ∉ I) : I.up a t r = a :=
  rise_of_notMem a t h

lemma window_up : Window a (I.up a t) :=
  I.isBand.window_rise ..

lemma integral_up :
    ∫ r, I.up a t r - a ∂logHaar = I.len * (max a t - a) := by
  rw [up, integral_rise I.measurableSet, logHaar_real]

lemma lid_of_mem (h : r ∈ I) : I.lid a t c r = max a (t + c / r) :=
  ite_eq_left h

lemma lid_of_notMem (h : r ∉ I) : I.lid a t c r = a :=
  ite_eq_right h

lemma lid_le (r : ℝ) :
    I.lid a t c r ≤ max a (t + |c| / I.lo) := by
  by_cases h : r ∈ I
  · rw [I.lid_of_mem _ _ _ h]
    exact max_le_max_left _ (by gcongr; exact I.pos; exact le_abs_self c; exact h.1)
  · rw [I.lid_of_notMem _ _ _ h]
    exact le_max_left ..

lemma window_lid : Window a (I.lid a t c) := by
  classical
  refine I.isBand.window ?_ (fun _ _ h => I.lid_of_notMem _ _ _ h) ?_ _
    (fun r _ => I.lid_le _ _ _ _)
  · exact Measurable.ite I.measurableSet
      (measurable_const.max (measurable_const.add (measurable_const.div measurable_id')))
      measurable_const
  · intro r hr
    rw [I.lid_of_mem _ _ _ hr]
    exact le_max_left ..

lemma lid_zero : I.lid a t 0 = I.up a t := by
  funext r
  by_cases h : r ∈ I
  · rw [lid_of_mem _ _ _ _ h, up_of_mem _ _ _ h, zero_div, add_zero]
  · rw [lid_of_notMem _ _ _ _ h, up_of_notMem _ _ _ h]

lemma integral_lid (ht : ∀ r ∈ I, a ≤ t + c / r) :
    ∫ r, I.lid a t c r - a ∂logHaar = I.len * (t - a) + c * I.width := by
  have e : (fun r => I.lid a t c r - a) =
      (I : Set ℝ).indicator (fun r => t - a + c * r⁻¹) := by
    funext r
    by_cases h : r ∈ I
    · rw [lid_of_mem _ _ _ _ h, max_eq_right (ht r h),
        Set.indicator_of_mem (show r ∈ (I : Set ℝ) from h), div_eq_mul_inv, add_sub_right_comm]
    · rw [lid_of_notMem _ _ _ _ h, sub_self,
        Set.indicator_of_notMem (show r ∉ (I : Set ℝ) from h)]
  rw [e, integral_indicator I.measurableSet, integral_add, setIntegral_const,
    smul_eq_mul, logHaar_real, integral_const_mul, integral_inv]
  · exact integrableOn_const I.logHaar_lt_top.ne
  · exact I.integrable_inv.const_mul _

end OAI.NumberTheory.Beal.Band

end
end
end

/- OAI/NumberTheory/Beal/Segre/Roof.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Segre

open Profile Filter MeasureTheory Set
open scoped Topology

variable {J : Type*} [Fintype J] [Nonempty J]
variable (h s : J → ℝ)

def roof (r : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j => max 0 (h j - s j / r)

lemma hinge_le_roof (j : J) (r : ℝ) : max 0 (h j - s j / r) ≤ roof h s r :=
  Finset.le_sup' (fun j => max 0 (h j - s j / r)) (Finset.mem_univ j)

lemma line_le_roof (j : J) (r : ℝ) : h j - s j / r ≤ roof h s r :=
  (le_max_right ..).trans (hinge_le_roof h s j r)

lemma roof_nonneg (r : ℝ) : 0 ≤ roof h s r :=
  (le_max_left ..).trans (hinge_le_roof h s (Classical.ofNonempty) r)

lemma roof_choice (r : ℝ) : roof h s r = 0 ∨ ∃ j, roof h s r = h j - s j / r := by
  unfold roof
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => max 0 (h j - s j / r))
  rw [hj]
  rcases max_choice (0:ℝ) (h j - s j / r) with ht | ht
  · exact .inl ht
  · exact .inr ⟨j,ht⟩

lemma roof_le {r c : ℝ} (hc : 0 ≤ c) (he : ∀ j, h j - s j / r ≤ c) : roof h s r ≤ c :=
  Finset.sup'_le _ _ fun j _ => max_le hc (he j)

lemma roof_as_sup : roof h s =
    Finset.univ.sup' Finset.univ_nonempty (fun j r => max 0 (h j - s j / r)) :=
  funext fun _ => by rw [Finset.sup'_apply]; rfl

lemma radial_roof (hs : ∀ j, 0 < s j) : Radial 0 (roof h s) := by
  rw [roof_as_sup]
  exact Finset.sup'_induction _ _ (fun _ hx _ hy => hx.sup hy) (fun j _ => .hinge _ _ (hs j))

lemma continuousAt_roof {r : ℝ} (hr : 0 < r) : ContinuousAt (roof h s) r := by
  rw [roof_as_sup]
  exact Finset.sup'_induction _ _ (p := fun f => ContinuousAt f r) (fun _ hx _ hy => hx.max hy)
    (fun _ _ => continuousAt_const.max (continuousAt_const.sub
      (continuousAt_const.div continuousAt_id hr.ne')))

lemma measurable_roof : Measurable (roof h s) := by
  rw [roof_as_sup]
  exact Finset.sup'_induction _ _ (fun _ hx _ hy => hx.max hy)
    (fun _ _ => measurable_const.max (measurable_const.sub (measurable_const.div measurable_id')))

def load (j : J) (r : ℝ) : ℝ := if roof h s r = h j - s j / r then r⁻¹ else 0

lemma measurable_load (j : J) : Measurable (load h s j) :=
  Measurable.ite (measurableSet_eq_fun (measurable_roof ..) (by fun_prop)) measurable_inv measurable_const

lemma load_nonneg (j : J) {r : ℝ} (hr : 0 < r) : 0 ≤ load h s j r := by
  unfold load; split
  · exact (inv_pos.mpr hr).le
  · exact le_rfl

section exposure
variable [DecidableEq J]

private def rest (j : J) := roof (Function.update h j 0) (Function.update s j 0)

private lemma roof_single (j : J) (t r : ℝ) :
    roof h (s + Pi.single j t) r =
      max (rest h s j r) (h j - (s j + t)/r) := by
  unfold rest
  apply le_antisymm
  · apply roof_le _ _ (le_max_of_le_left (roof_nonneg ..))
    intro i
    rcases eq_or_ne i j with rfl | hij
    · simp
    · apply le_max_of_le_left
      refine le_trans ?_ (line_le_roof _ _ i _)
      simp [hij]
  · apply max_le
    · apply roof_le _ _ (roof_nonneg ..)
      intro i
      rcases eq_or_ne i j with rfl | hij
      · simp [roof_nonneg]
      · refine le_trans ?_ (line_le_roof _ _ i _)
        simp [hij]
    · refine le_trans ?_ (line_le_roof _ _ j _)
      simp

lemma roof_lip (j : J) (t u : ℝ) {r : ℝ} (hr : 0 < r) :
    |roof h (s + Pi.single j t) r - roof h (s + Pi.single j u) r| ≤ |t-u|/r := by
  rw [roof_single, roof_single]
  rw [max_comm, max_comm _ (h j - (s j + u) / r)]
  refine (abs_max_sub_max_le_abs ..).trans ?_
  rw [abs_sub_comm, sub_sub_sub_cancel_left, ← sub_div, add_sub_add_left_eq_sub,
    abs_div, abs_of_pos hr]

private lemma ae_no_tie_aux (a b c d : ℝ) (h : a ≠ c) :
    ∀ᵐ r ∂logHaar, a - b/r ≠ c - d/r := by
  have hn : ∀ᵐ r ∂logHaar, r ≠ (b-d)/(a-c) := by
    rw [ae_iff]; simp
  filter_upwards [hn, logHaar_ae_pos] with r hr hr'
  intro he
  field_simp at he
  exact hr ((eq_div_iff (sub_ne_zero.mpr h)).mpr (by linear_combination he))

private lemma ae_no_tie (hh : Function.Injective h) (j : J) (hp : 0 < h j) :
    ∀ᵐ r ∂logHaar, h j - s j / r ≠ rest h s j r := by
  have H : ∀ᵐ r ∂logHaar, ∀ i,
      h j - s j / r ≠ Function.update h j 0 i - Function.update s j 0 i / r := by
    apply ae_all_iff.mpr
    intro i
    apply ae_no_tie_aux
    rcases eq_or_ne i j with rfl | hij
    · simpa using hp.ne'
    · simpa [hij] using hh.ne hij.symm
  filter_upwards [H] with r hr
  unfold rest
  rcases roof_choice (Function.update h j 0) (Function.update s j 0) r with he | ⟨i,he⟩
  · rw [he]
    simpa using hr j
  · rw [he]
    exact hr i

private lemma deriv_roof (hh : Function.Injective h) (j : J) (hp : 0 < h j) :
    ∀ᵐ r ∂logHaar,
      HasDerivAt (fun t => roof h (s + Pi.single j t) r) (-load h s j r) 0 := by
  filter_upwards [ae_no_tie h s hh j hp] with r hr
  let f (t : ℝ) := h j - (s j + t)/r
  have hf : HasDerivAt f (-r⁻¹) 0 := by
    simpa using ((((hasDerivAt_id' 0).const_add (s j)).div_const r).const_sub (h j))
  have hf0 : f 0 = h j - s j / r := by simp [f]
  have he : roof h s r = max (rest h s j r) (f 0) := by
    simpa only [Pi.single_zero, add_zero, f] using roof_single h s j 0 r
  rw [load, he, ← hf0]
  rw [← hf0] at hr
  rcases hr.lt_or_gt with hr | hr
  · rw [max_eq_left hr.le, ite_eq_right hr.ne', neg_zero]
    refine (hasDerivAt_const 0 (rest h s j r)).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.eventually_lt continuousAt_const hr] with t ht
    exact (roof_single ..).trans (max_eq_left ht.le)
  · rw [max_eq_right hr.le, ite_eq_left rfl]
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hf.continuousAt hr] with t ht
    exact (roof_single ..).trans (max_eq_right ht.le)

lemma exposure (hh : Function.Injective h) (j : J) (hp : 0 < h j) (hs : 0 < s j) :
    Integrable (load h s j) logHaar ∧
    HasDerivAt (fun t => ∫ r, roof h (s + Pi.single j t) r - roof h s r ∂logHaar)
      (-∫ r, load h s j r ∂logHaar) 0 := by
  let l := (s j / 2) / h j
  have hl : 0 < l := div_pos (half_pos hs) hp
  rw [← integrable_neg_iff, ← integral_neg]
  refine hasDerivAt_integral_of_dominated_loc_of_lip
    (bound := (Ici l).indicator (fun r => r⁻¹))
    (s := Ici (-(s j/2))) (Ici_mem_nhds (neg_lt_zero.mpr (half_pos hs)))
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ =>
      ((measurable_roof ..).sub (measurable_roof ..)).aestronglyMeasurable
  · simp
  · exact (measurable_load ..).neg.aestronglyMeasurable
  · filter_upwards [logHaar_ae_pos] with r hr
    refine .of_dist_le_mul fun t ht u hu => ?_
    rw [dist_sub_right, Real.coe_nnabs]
    rcases lt_or_ge r l with hr' | hr'
    · have he (v) (hv : -(s j/2) ≤ v) : roof h (s + Pi.single j v) r = rest h s j r := by
        rw [roof_single]
        apply max_eq_left
        have hh' : h j ≤ (s j + v) / r := by
          refine (le_div_iff₀ hr).mpr ?_
          linarith only [(lt_div_iff₀ hp).mp hr',hv]
        exact (sub_nonpos.mpr hh').trans (roof_nonneg ..)
      rw [he _ ht, he _ hu, dist_self]
      exact mul_nonneg (abs_nonneg _) dist_nonneg
    · rw [indicator_of_mem (mem_Ici.mpr hr')]
      rw [abs_of_pos (inv_pos.mpr hr), Real.dist_eq, Real.dist_eq, mul_comm, ← div_eq_mul_inv]
      exact roof_lip _ _ _ _ _ hr
  · exact (integrable_indicator_iff measurableSet_Ici).mpr (logHaar_integrableOn_Ici_inv hl)
  · filter_upwards [deriv_roof h s hh j hp] with r hr
    exact hr.sub_const _

end exposure

end OAI.NumberTheory.Beal.Segre

end
end
end

/- OAI/NumberTheory/Beal/WindowPrice/TestPrice.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone

structure TestPrice (K : Type) [Field K] where
  cost {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) : ℝ

namespace TestPrice
variable {K : Type} [Field K] {b b' : TestPrice K}

inductive Aff : (TestPrice K → ℝ) → Prop where
  | const (c : ℝ) : Aff (fun _ => c)
  | cost {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) :
      Aff (fun b => b.cost t)
  | add {f g} : Aff f → Aff g → Aff (fun b => f b + g b)
  | const_mul (c : ℝ) {f} : Aff f → Aff (fun b => c * f b)

structure Transfer (b : TestPrice K) {ι : Sort*} (c : ι → TestPrice K) : Prop where
  le {f g} : Aff f → Aff g → (∀ i, f (c i) ≤ g (c i)) → f b ≤ g b

variable {f g : TestPrice K → ℝ}

theorem Aff.neg (hf : Aff f) : Aff (fun b => -f b) := by
  simpa only [neg_one_mul] using hf.const_mul (-1)

theorem Aff.sub (hf : Aff f) (hg : Aff g) : Aff (fun b => f b - g b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Aff.mul_const (hf : Aff f) (c : ℝ) : Aff (fun b => f b * c) := by
  simpa only [mul_comm c] using hf.const_mul c

theorem Aff.div_const (hf : Aff f) (c : ℝ) : Aff (fun b => f b / c) := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

theorem Aff.sum {ι : Type*} (s : Finset ι) {f : TestPrice K → ι → ℝ}
    (hf : ∀ i ∈ s, Aff (fun b => f b i)) :
    Aff (fun b => ∑ i ∈ s, f b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Aff.const (K:=K) 0)
  | insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact (hf i (by simp)).add (ih fun j hj => hf _ (by simp [hj]))

variable {ι : Sort*} {c : ι → TestPrice K}

theorem Transfer.eq (h : Transfer b c) (hf : Aff f) (hg : Aff g)
    (he : ∀ i, f (c i) = g (c i)) : f b = g b :=
  le_antisymm (h.le hf hg fun i => (he i).le) (h.le hg hf fun i => (he i).ge)

theorem Transfer.nonempty (h : Transfer b c) : Nonempty ι := by
  by_contra! hempty
  exact not_le_of_gt zero_lt_one (h.le (.const 1) (.const 0) (by simp))

theorem transfer_of_eq (i : ι) (e : b = c i) : Transfer b c :=
  ⟨fun _ _ h => e.symm ▸ h i⟩

theorem Transfer.trans {ι' : Sort*} {d : ι' → TestPrice K} (h : Transfer b c)
    (h' : ∀ i, Transfer (c i) d) : Transfer b d :=
  ⟨fun hf hg e => h.le hf hg fun i => (h' i).le hf hg e⟩

theorem Transfer.reindex {ι' : Sort*} {d : ι' → TestPrice K} (h : Transfer b c)
    (g : ι → ι') (he : ∀ i, c i = d (g i)) : Transfer b d :=
  h.trans fun i => transfer_of_eq (g i) (he i)

theorem ext (e : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (t : Test K A), b.cost t = b'.cost t) : b = b' := by
  cases b; cases b'
  congr
  funext X _ _ A t
  exact e t

def SameTaps (b b' : TestPrice K) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X} {t : Test K A}, t.Taps →
    b.cost t = b'.cost t

end TestPrice
end OAI.NumberTheory.Beal.WindowPrice

end
end
end

/- OAI/NumberTheory/Beal/Profile/Covers.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile
open Set

def Covers (q : ℝ) (s : Set ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ k : ℤ, q ^ k * r ∈ s

variable {q a : ℝ} {s s' : Set ℝ}

lemma Covers.mono (h : Covers q s) (hs : s ⊆ s') : Covers q s' := fun r hr =>
  (h r hr).imp fun _ h => hs h

lemma Covers.dilate (h : Covers q s) (ha : 0 < a) :
    Covers q ((fun r => a * r) ⁻¹' s) := fun r hr =>
  (h (a * r) (mul_pos ha hr)).imp fun _ h => mem_preimage.mpr (mul_left_comm a _ r ▸ h)

lemma covers_Ico (hq : 1 < q) (ha : 0 < a) : Covers q (Ico a (q * a)) := by
  intro r hr
  obtain ⟨k, h₁, h₂⟩ := exists_mem_Ico_zpow (div_pos hr ha) hq
  have hq0 := zero_lt_one.trans hq
  refine ⟨-k, ?_⟩
  rw [zpow_neg, ← div_eq_inv_mul]
  rw [le_div_iff₀ ha] at h₁
  rw [div_lt_iff₀ ha, zpow_add_one₀ hq0.ne', mul_assoc] at h₂
  exact ⟨(le_div_iff₀' (zpow_pos hq0 _)).mpr h₁, (div_lt_iff₀' (zpow_pos hq0 _)).mpr h₂⟩

lemma Band.covers (I : Band) (hq : 1 < q) (h : q * I.lo ≤ I.hi) :
    Covers q I :=
  (covers_Ico hq I.pos).mono (Ico_subset_Ico_right h)

lemma Covers.finite_tail (h : Covers q s) (hq : 1 < q) (hs : IsBand s) :
    ∃ A > 0, ∀ D : ℝ, ∃ N : ℕ, ∀ r ∈ Icc A D, ∃ n < N, r / q ^ n ∈ s := by
  have hq0 := zero_lt_one.trans hq
  obtain ⟨l, u, hl, _, hs'⟩ := hs.compactRange
  obtain ⟨A, hA⟩ := exists_gt (max u 0)
  obtain ⟨hAu, hA0⟩ := max_lt_iff.mp hA
  refine ⟨A, hA0, fun D => ?_⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (D / l) hq
  rw [div_lt_iff₀ hl] at hN
  refine ⟨N, fun r hr => ?_⟩
  obtain ⟨k, hk⟩ := h r (hA0.trans_le hr.1)
  obtain ⟨h₁, h₂⟩ := hs' hk
  have hk0 : k ≤ 0 := by
    by_contra! hk0
    have hr' : r ≤ q ^ k * r :=
      le_mul_of_one_le_left (hA0.trans_le hr.1).le (one_le_zpow₀ hq.le hk0.le)
    exact (hr'.trans h₂).not_gt (hAu.trans_le hr.1)

  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
  rw [zpow_neg, zpow_natCast, ← div_eq_inv_mul] at hk h₁
  refine ⟨n, ?_, hk⟩
  rw [le_div_iff₀' (pow_pos hq0 _)] at h₁
  by_contra! hn
  exact hN.not_ge ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq.le hn) hl.le).trans
    (h₁.trans hr.2))

end OAI.NumberTheory.Beal.Profile

namespace OAI.NumberTheory.Beal.Band
export OAI.NumberTheory.Beal.Profile.Band (covers)
end OAI.NumberTheory.Beal.Band

end
end
end
