import Conjectures.Goldbach.OaiDec12B19Schanuel.Part057Measurement
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part010RadixEnumeration
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part032LaurentCost
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part036PolylogShape
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part051ArchimedeanReference
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part066JetRealization
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part072RegisterSynchronization

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

private lemma reverseMulInv1784 {G : Type*} [Group G] (a b : G) : (a*b)⁻¹=b⁻¹*a⁻¹ := mul_inv_rev a b

-- OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.CoincidentFrames
section

/-!
# Profiles with coincident frames

A profile may have the same frame in both components and have independent coordinate
weights and degrees. We give interpolation and arrow criteria for these profiles,
following the horizontal disc criterion in `Schanuel.MovingFlags`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open OAI.NumberTheory.Transcendence.Schanuel Filter Matrix Specialization MovingFlags

variable {ι I J : Type*} {u : Ultrafilter ι}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Profile with coincident frames. -/
def coincidentProfile (wt degree : I → ℕ) (g : GL I (UltraGerm u ℂ)) : Profile u I where
  wt := wt
  act := ⟨degree,g⟩
  dorm := ⟨degree,g⟩

lemma coincidentProfile_degreeSum (wt degree : I → ℕ) (g : GL I (UltraGerm u ℂ)) (a : ℕ → ℝ) :
    (coincidentProfile wt degree g).degreeSum a = ∑ i, ((wt i : ℝ) - degree i) := by
  simp [Profile.degreeSum, coincidentProfile]

variable {K S : LogScale u} {w k : I → ℕ} {g : GL I (UltraGerm u ℂ)}
variable {N : ℕ} {d : WeightScale K}

lemma coincidentProfile_tame (hs : IntermediateScale K S) (hw : ∀ i, w i ≤ N) (hk : ∀ i, k i ≤ N)
    (h : K.log.Guard .sub (d.dress w g)) :
    (coincidentProfile w k g).ScaledTame d S N :=
  ⟨hw, hk, hk, (paired_tame hs hw h).act, h⟩

lemma coincidentProfile_interpolable (hs : IntermediateScale K S) (hw : ∀ i, w i ≤ N) (hk : ∀ i, k i ≤ N)
    (g : DiscPoints ι → GL I (UltraGerm u ℂ))
    (b : HorizontalDisc u I) (hb : b.degree = k)
    (a : GL I (UltraGerm u ℂ)) (ha : K.log.Guard .sub a)
    (h : ∀ z, d.dress w (g z) = a * b.see z) :
    Interpolable d S N (fun z => coincidentProfile w k (g z)) := by
  let C := d.D w * a
  have hC : S.Guard .mild C :=
    (((d.mild_D _).mul ha.toMild).stepUp hs.lower).toMild
  have hA : b.Align C (fun z => (coincidentProfile w k (g z)).act) := by
    refine ⟨fun z => hb.symm,fun z => ?_⟩
    have hc : C * b.see z = g z * d.D w := by
      unfold C
      rw [mul_assoc, ← h, WeightScale.dress, ← mul_assoc, mul_inv_cancel_left]
    change PreservesFlag _ _ ((g z)⁻¹.val * _)
    rw [hc, Units.val_mul, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    exact d.keeps _ _
  refine ⟨fun z => ?_, fun _ _ => rfl, ⟨b,C,hC,hA⟩,⟨b,C,fun z => ?_, hA⟩⟩
  · exact coincidentProfile_tame hs hw hk (by rw [h]; exact ha.mul (b.guard _ _))
  · change K.log.Guard .sub ((d.D w)⁻¹ * C)
    rwa [show (d.D w)⁻¹ * C = a from inv_mul_cancel_left _ _]

section
variable {w' k' : J → ℕ} {g' : GL J (UltraGerm u ℂ)} {M : Matrix J I (UltraGerm u ℤ)}

/-- Criterion: integral matrix nearly intertwines the frames via a model arrow
respecting degree exactly; it suffices to check the subpower bound too on the model
(in scaled coordinates). -/
lemma coincidentProfile_arrow_of_model (hs : IntermediateScale K S)
    (hg : K.log.Guard .sub (d.dress w g))
    (hg' : K.log.Guard .sub (d.dress w' g'))
    (Z : Matrix J I (UltraGerm u ℂ))
    (hb : K.log.All .sub (d.turn w w' Z))
    (hz : ∀ i j, k j < k' i → Z i j = 0)
    (herr : K.All .tiny (M.map (glow u) * g.val - g'.val * Z)) :
    (coincidentProfile w k g).ScaledArrow d S (coincidentProfile w' k' g') M := by
  let C := (g')⁻¹.val * M.map (glow u) * g.val
  have ht : K.All .tiny (C - Z) := by
    have H := (hs.poly (d.mild_of_dress _ hg')).rev.toMild.mul_tiny herr
    rwa [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul,
      Matrix.one_mul] at H
  have ha (i j) (hij : k j < k' i) : K.Tiny (C i j) := by
    simpa only [Matrix.sub_apply, hz i j hij, sub_zero] using ht i j
  refine ⟨?_,ha,fun i j hij => ((ha i j hij).toLow.stepDn hs.upper).toLow⟩
  have hC : K.log.All .sub (d.turn w w' C) := by
    have H : K.All .tiny (d.turn w w' (C-Z)) :=
      ((hs.poly (d.mild_D w')).toMild.rev.mul_tiny ht).tiny_mul
        (hs.poly (d.mild_D w)).toMild.val
    have H' : K.log.All .sub (d.turn w w' (C-Z)) :=
      fun i j => (((H i j).toLow.stepDn hs.upper).toLow.stepDn hs.lower).toLow.toSub
    rw [← sub_add_cancel C Z, d.turn_add]
    exact H'.add hb
  have eq : M.map (glow u) = g'.val * C * g⁻¹.val := by
    dsimp only [C]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv,
      Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  change K.log.All .sub (d.turn w w' _)
  rw [eq, d.turn_mul w w' w, d.turn_mul w w' w', ← d.dress_val, ← d.dress_val, d.dress_inv]
  exact (hg'.val.mul hC).mul hg.rev
end

variable {h : GL I (UltraGerm u ℂ)} {M : Matrix I I (UltraGerm u ℤ)}

lemma coincidentProfile_arrow_of_smul (hs : IntermediateScale K S)
    (hg : K.log.Guard .sub (d.dress w g))
    (hh : K.log.Guard .sub (d.dress w h))
    {a : UltraGerm u ℂ} (ha : K.log.Sub a)
    (herr : K.All .tiny (M.map (glow u) * g.val - a • h.val)) :
    (coincidentProfile w k g).ScaledArrow d S (coincidentProfile w k h) M := by
  refine coincidentProfile_arrow_of_model hs hg hh (a • 1) ?_ ?_ ?_
  · rw [d.turn_smul, d.turn_one]
    intro i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split
    · rwa [mul_one]
    · rw [mul_zero]
      exact K.log.good_zero
  · intro i j hij
    have ne : i ≠ j := fun he => (ne_of_gt hij) (congrArg k he)
    rw [Matrix.smul_apply, Matrix.one_apply_ne ne, smul_zero]
  · rwa [Matrix.mul_smul, Matrix.mul_one]

lemma coincidentProfile_arrow (hs : IntermediateScale K S)
    (hg : K.log.Guard .sub (d.dress w g))
    (hh : K.log.Guard .sub (d.dress w h))
    (herr : K.All .tiny (M.map (glow u) * g.val - h.val)) :
    (coincidentProfile w k g).ScaledArrow d S (coincidentProfile w k h) M :=
  coincidentProfile_arrow_of_smul hs hg hh K.log.sub_one (by rwa [one_smul])

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.InvariantSubmodules
section

/-!
# Monodromy-invariant measurement submodules

Identify the submodules preserved by monodromy at the last transport step, so their
measurements can be compared after transport.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PolylogEncodingShape
open Matrix Polylogarithm

variable {n h : ℕ} {sel : Fin h → Fin n} (d : PolylogEncodingShape h sel)
variable {A : Type*} [CommRing A]

/-- A wire test suitable for returning through the last shutter.
Either it allows all outputs; or it is contained in common inputs. -/
def Safe (P : Submodule A (d.shape.Wire → A)) : Prop :=
  (∀ x : d.shape.Wire → A, (∀ i, x (.inr i) = 0) → x ∈ P) ∨
  ∀ x ∈ P, (∀ j, x (.inl j) = 0) ∧ (∀ i, d.extra i → x (.inr i) = 0)

variable {d} {P : Submodule A (d.shape.Wire → A)}

namespace Safe

private lemma map_aux (h : d.Safe P) (g : GL d.shape.Wire A)
    (hg : ∀ x : d.shape.Wire → A, (∀ i, x (.inr i) = 0) →
      ∀ i, (g⁻¹.val *ᵥ x) (.inr i) = 0)
    (ho : ∀ x : d.shape.Wire → A, (∀ j, x (.inl j) = 0) →
      ∀ j, (g.val *ᵥ x) (.inl j) = 0)
    (he : ∀ x : d.shape.Wire → A, (∀ i, d.extra i → x (.inr i) = 0) →
      ∀ i, d.extra i → (g.val *ᵥ x) (.inr i) = 0) :
    d.Safe (P.map g.val.mulVecLin) := by
  rcases h with h | h
  · refine Or.inl fun x hx =>
      ⟨_, h _ (hg x hx), ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, Units.mul_inv, one_mulVec]
  · right
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨ho _ (h x hx).1, he _ (h x hx).2⟩

lemma scale (h : d.Safe P) (χ : Aˣ) :
    d.Safe (P.map (d.shape.scale χ).val.mulVecLin) := by
  apply h.map_aux
  · intro x hx i
    rw [← Shape.scale_inv, Shape.val_scale, Shape.scaleMat, mulVec_diagonal, hx, mul_zero]
  · intro x hx j
    rw [Shape.val_scale, Shape.scaleMat, mulVec_diagonal, hx, mul_zero]
  · intro x hx i hi
    rw [Shape.val_scale, Shape.scaleMat, mulVec_diagonal, hx i hi, mul_zero]

lemma trans (h : d.Safe P) (v : ThetaLimit n → A) :
    d.Safe (P.map (d.shape.trans v).val.mulVecLin) := by
  apply h.map_aux
  · intro x hx i
    have e : x ∘ Sum.inr = 0 := funext hx
    rw [← Shape.trans_neg, Shape.val_trans, Shape.transMat, fromBlocks_mulVec]
    simp only [e, Sum.elim_inr, mulVec_zero, zero_mulVec, zero_add, Pi.zero_apply]
  · intro x hx j
    have e : x ∘ Sum.inl = 0 := funext hx
    rw [Shape.val_trans, Shape.transMat, fromBlocks_mulVec]
    simp only [e, Sum.elim_inl, mulVec_zero, zero_mulVec, zero_add, Pi.zero_apply]
  · rintro x hx (s|i) hi
    · rw [Shape.val_trans, Shape.transMat, Shape.inMat,
        fromBlocks_mulVec, Sum.elim_inr, zero_mulVec, zero_add,
        fromBlocks_mulVec, Sum.elim_inl, zero_mulVec, one_mulVec, add_zero]
      exact hx _ hi
    · exact False.elim (Bool.false_ne_true hi)

lemma twist_inv (h : d.Safe P) (χ : Aˣ) (v : ThetaLimit n → A) :
    d.Safe (P.map (d.shape.twist χ v)⁻¹.val.mulVecLin) := by
  rw [Shape.twist, Shape.scale_inv, reverseMulInv1784, ← Shape.trans_neg, inv_inv,
    Units.val_mul, mulVecLin_mul, Submodule.map_comp]
  exact (h.scale χ).trans _

variable [Fintype A]

private lemma invariant_aux (h : d.Safe P) (g : GL d.shape.Wire A)
    (hg : ∀ (x : d.shape.Wire → A) i, (g.val *ᵥ x) (.inr i) = x (.inr i))
    (ho : ∀ x : d.shape.Wire → A, (∀ j, x (.inl j) = 0) →
      (∀ i, d.extra i → x (.inr i) = 0) →
      ∀ j, (g.val *ᵥ x) (.inl j) = 0) :
    P.map g.val.mulVecLin = P := by
  have mem (x) (hx : x ∈ P) : g.val *ᵥ x ∈ P := by
    rcases h with h | h
    · apply (P.sub_mem_iff_left hx).mp
      exact h _ (fun i => sub_eq_zero.mpr (hg x i))
    · have fixed : g.val *ᵥ x = x := funext <| Sum.rec
        (fun j => (ho x (h x hx).1 (h x hx).2 j).trans ((h x hx).1 j).symm) (hg x)
      rwa [fixed]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact mem _ hx
  let f : P → P := fun x => ⟨_, mem _ x.property⟩
  have inj : Function.Injective f := by
    intro x y he
    have eq : g.val *ᵥ x.val = g.val *ᵥ y.val := congrArg Subtype.val he
    apply Subtype.ext
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec]
      using congrArg (g⁻¹.val *ᵥ ·) eq
  intro x hx
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective inj (⟨x,hx⟩ : P)
  exact ⟨_, y.property, congrArg Subtype.val hy⟩

lemma invariant_trans (h : d.Safe P) (v : ThetaLimit n → A) (hv : v ∘ d.shape.sel = 0) :
    P.map (d.shape.trans v).val.mulVecLin = P := by
  apply h.invariant_aux
  · intro x i
    rw [Shape.val_trans, Shape.transMat, Shape.inMat, hv, center_zero, fromBlocks_one,
      fromBlocks_mulVec, Sum.elim_inr, zero_mulVec, one_mulVec, zero_add]
    rfl
  · intro x hx _ j
    rw [Shape.val_trans, Shape.transMat, fromBlocks_mulVec,
      Sum.elim_inl, show x ∘ Sum.inl = 0 from funext hx, zero_mulVec, mulVec_zero, add_zero]
    rfl

lemma twist_inv_eq (h : d.Safe P) (χ : Aˣ) (v w : ThetaLimit n → A)
    (hvw : ∀ j, v (d.shape.sel j) = w (d.shape.sel j)) :
    P.map (d.shape.twist χ v)⁻¹.val.mulVecLin = P.map (d.shape.twist χ w)⁻¹.val.mulVecLin := by
  have : (d.shape.twist χ v)⁻¹ = d.shape.trans (w-v) * (d.shape.twist χ w)⁻¹ := by
    rw [Shape.twist, Shape.twist, reverseMulInv1784, reverseMulInv1784, ← mul_assoc,
      ← Shape.trans_neg, ← Shape.trans_neg, ← Shape.trans_add]
    rw [show w-v + -w = -v by abel]
  rw [this, Units.val_mul, mulVecLin_mul, Submodule.map_comp]
  apply (h.twist_inv χ w).invariant_trans
  exact funext fun j => sub_eq_zero.mpr (hvw j).symm

private lemma invariant_g (h : d.Safe P) (c : d.shape.Code)
    (hc : ∀ o i m, m ∈ (c o i).support → m .w ≠ 0 → d.extra i)
    (δ : d.shape.Sheet c .w A → A) :
    P.map (d.shape.G c .w δ).val.mulVecLin = P := by
  apply h.invariant_aux
  · intro x i
    rw [Shape.G, Shape.val_shear, Shape.shearMat, fromBlocks_mulVec,
      Sum.elim_inr, zero_mulVec, one_mulVec, zero_add]
    rfl
  intro x ho he j
  let r := d.shape.headwind c .w δ
  have zero (o i) (hi : ¬ d.extra i) : r o i = 0 := by
    simp only [r, Shape.headwind, Finset.sum_apply, Pi.smul_apply]
    apply Finset.sum_eq_zero
    rintro ⟨⟨m,hm⟩,b⟩ _
    have hz : (c o i).coeff m = 0 := by
      by_contra ne
      exact hi (hc o i m (MvPolynomial.mem_support_iff.mpr ne)
        (d.shape.mem_active.mp hm).2)
    simp [Shape.res, hz]
  have spoke (o i) (hi : ¬ d.extra i) : d.shape.spoke r o i = 0 := by
    rcases i with s|i
    · exact zero _ _ hi
    rw [Shape.spoke_inr, Shape.polyOp_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [zero _ (.inr k) Bool.false_ne_true, zero_mul]

  rw [Shape.G, Shape.val_shear, Shape.shearMat, fromBlocks_mulVec, Sum.elim_inl,
    show x ∘ Sum.inl = 0 from funext ho, one_mulVec, zero_add]
  change ∑ i, d.shape.cross r j i * x (.inr i) = 0
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : d.extra i
  · rw [he i hi, mul_zero]
  · simp [Shape.cross_apply, spoke _ _ hi]

lemma invariant (h : d.Safe P) (c : d.shape.Code)
    (hc : ∀ o i m, m ∈ (c o i).support → m .w ≠ 0 → d.extra i)
    {g : GL d.shape.Wire A} (hg : g ∈ d.shape.returns c .w A) :
    P.map g.val.mulVecLin = P := by
  rw [Shape.returns] at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨t,rfl⟩ | ⟨δ,rfl⟩
    · apply h.invariant_trans
      exact funext fun j => Pi.single_eq_of_ne (show d.shape.sel j ≠ .w by intro he; cases he) _
    · exact h.invariant_g c hc δ
  | one => rw [Units.val_one, mulVecLin_one, Submodule.map_id]
  | mul _ _ _ _ hx hy => rw [Units.val_mul, mulVecLin_mul, Submodule.map_comp, hy, hx]
  | inv x _ hx =>
    calc
      _ = (P.map x.val.mulVecLin).map x⁻¹.val.mulVecLin := by rw [hx]
      _ = P := by rw [← Submodule.map_comp, ← mulVecLin_mul, Units.inv_mul,
        mulVecLin_one, Submodule.map_id]

end Safe
end OAI.NumberTheory.Transcendence.PadicSchanuel.PolylogEncodingShape

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.WeightProfiles
section

/-!
# Weight profiles of polylogarithmic flags

Use the grades of input and output coordinates as filtration indices. Amplify the base
weight and shift the output weights to account for nonlinear coefficients.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape
open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Matrix

variable (s : Shape) (E : ℕ)

/-- Base weight schedule. -/
def weight : s.Wire → ℕ :=
  Sum.elim (fun j => E + 10 * s.grade (.inl j)) (fun i => 10 * s.grade (.inr i))

@[simp] lemma weight_inl (j) : s.weight E (.inl j) = E + 10 * s.grade (.inl j) := rfl
@[simp] lemma weight_inr (i) : s.weight E (.inr i) = 10 * s.grade (.inr i) := rfl

lemma weight_le (i) : s.weight E i ≤ E + 10 * s.R := by
  have := s.grade_le i
  rcases i with j|i
  · rw [weight_inl]
    omega
  · rw [weight_inr]
    omega

lemma grade_le_weight (i) : s.grade i ≤ s.weight E i := by
  rcases i with j|i
  · rw [weight_inl]
    omega
  · rw [weight_inr]
    omega

variable {ι : Type*}

abbrev lens {u : Ultrafilter ι} (basis : GL s.Wire (UltraGerm u ℂ)) : Profile u s.Wire :=
  MovingFlags.coincidentProfile (s.weight E) s.grade basis

abbrev series (u : Ultrafilter ι) (basis : ι → GL s.Wire ℂ) :=
  s.lens E (linearGerm u basis)

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.TwoStageEncoding
open OAI.NumberTheory.Transcendence.Schanuel Calibration

variable {p n L : ℕ} [Fact p.Prime]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Calibration.Base P} {d : PolylogEncodingShape P.h P.sel}

variable [StateSpace.Facts] {d' : ℕ} {s : MeasurementStage (P.job d')} (g : TwoStageEncoding B d)

/-- Flag matrix at the nominal final setting (arc uses full tapes
and both switches; common uses initial segment and first switch only). -/
abbrev nominal (F : Sprite g.preset s) (arc : Bool) (i : s.f.I) :=
  d.shape.flag (g.code (s.f.n i) arc) ((F.torusCenters i).ℓ arc true arc)

/-- Profile at one of the two ends, in geometric markings. -/
abbrev profile (E : ℕ) (F : Sprite g.preset s) (arc : Bool) :=
  d.shape.series E s.f.V (g.nominal F arc)

end OAI.NumberTheory.Transcendence.PadicSchanuel.TwoStageEncoding

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.MeasurementComparison
section

/-!
# A comparison of two measurements

For the arithmetic approximation and its polylogarithmic operators, construct two
measurements in one stage that satisfy the mixed four-point inequality for every target
coordinate.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
open OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.Schanuel Filter OAI.Analysis MatrixModels Calibration OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

section

variable {p n L : ℕ} [Fact p.Prime]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Calibration.Base P} {d : PolylogEncodingShape P.h P.sel}

variable [StateSpace.Facts]

structure MeasuredPair (g : TwoStageEncoding B d) (s : MeasurementStage (P.job d.d)) where
  /-- ComplexPoints data -/
  sprite : Sprite g.preset s
  /-- Output weight offset -/
  E : ℕ
  large : E + 10 * d.R ≤ s.N
  tame (arc : Bool) : (g.profile E sprite arc).ScaledTame s.K.tall s.S s.N

  /-- Marking scale -/
  χ (i : s.f.I) : (R L (s.band i))ˣ
  /-- FinalBounds offsets for marking -/
  offset (arc : Bool) (i : s.f.I) : ThetaLimit n → R L (s.band i)
  offset_x (i j) : offset true i (.x j) = 0

  /-- Shift common ⟶ arc -/
  shift (α : (P.job d.d).P) (i : s.f.I) : ThetaLimit n → R L (s.band i)
  /-- Packet digit rule in the short band. -/
  short (α) : ∀ᶠ i in s.f.V, ∀ j, let m := s.f.n i
    ((-shift α i (.x (.inl (P.sel j)))).val : ZMod (L ^ P.m m)) =
      (P.u m : ZMod (L ^ P.m m)) * (MomentPacking.samplePoints _ _ α j : ZMod (L ^ P.m m))

namespace MeasuredPair

variable {g : TwoStageEncoding B d} {s : MeasurementStage (P.job d.d)}
variable (c : MeasuredPair g s)

abbrev profile (arc : Bool) := g.profile c.E c.sprite arc

/-- FinalBounds marking transform. -/
abbrev twist (arc : Bool) (i : s.f.I) :=
  d.shape.twist (c.χ i) (c.offset arc i)

/-- Measured scene, with markings. -/
abbrev scene (arc : Bool) : Scene s d.shape.Wire :=
  LimitState.relabel (fun i => fly (c.twist arc i)) (s.m.x (c.profile arc))

lemma qiso [HasMatrixPermutationModels] [Fact L.Prime] (arc : Bool) :
    s.batch.QuasiAdditiveEquiv (fun i => fly (c.twist arc i)) :=
  CompatibleRadixScale.quasi_fly ⟨s.weight_tendsto,_,s.width_tendsto⟩ _

lemma band [HasMatrixPermutationModels] [Fact L.Prime] (arc : Bool) :
    (c.scene arc).Band 0 1 :=
  (s.m.bandDial (c.tame arc)).relabel (c.qiso arc)

abbrev trans (α : (P.job d.d).P) (i : s.f.I) :=
  d.shape.trans (c.shift α i)

/-- Seats paired for the balance law: arc seat safe, and common
seat carried into the arc seat by receiver switch. -/
abbrev peer (α : (P.job d.d).P) : Peer s L d.shape.Wire :=
  fun a b => ∀ᶠ i in s.f.V, d.Safe (a.pull i) ∧
    (b.pull i).map (c.trans α i).val.mulVecLin = a.pull i

end MeasuredPair

/-- Realized camera with balance. -/
structure BalancedMeasurement (g : TwoStageEncoding B d) (s : MeasurementStage (P.job d.d)) extends MeasuredPair g s where
  balance (α) : Balance (toMeasuredPair.peer α) (toMeasuredPair.scene true) (toMeasuredPair.scene false)

end

open Tensor.Flat LocalWeights

/-- Realization theorem. -/
def ComparisonRealization : Prop :=
  ∀ [StateSpace.Facts] [HasFullValueGroup] {p n L : ℕ} [Fact p.Prime] [Fact L.Prime], L ≠ p →
    ∀ {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
      (P : Packet D.clock z t tc L)
      (u : LocalPriceExtension p) (v : Profile),
      v.Tight → Score.Conic v → (∀ m, PlaceComparison.HasLocalCouplings u v (P.μ m)) →
      ∀ {B : Calibration.Base P} {d : PolylogEncodingShape P.h P.sel} (g : TwoStageEncoding B d),
      ∃ s, Nonempty (BalancedMeasurement g s)

end OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison

end
end
