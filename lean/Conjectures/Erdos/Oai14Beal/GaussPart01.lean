import Conjectures.Erdos.Oai14Beal.ConePart01
import Conjectures.Erdos.Oai14Beal.ConePart02
import Conjectures.Erdos.Oai14Beal.Projection
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithAdelicDefs
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace2
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PeriodRelationsScoreBasic
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceJoint
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceView
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorLayout
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.Algebra.Ring.Real

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Gauss/Power.lean -/
section
section
namespace OAI.NumberTheory.Beal.Gauss

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter Topology

section
variable {S K X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}
variable (p : FlexPrice S v) (L : Layout S X) {T : X → K}

theorem real_tpow (hT : T ≠ 0) (n : ℕ) :
    p.real (L.pow n) (tpow T n) = n * p.real L T := by
  simp [tpow, Layout.pow, p.real_tpi _ (fun _ => hT)]

theorem real_smul {c : K} (hc : c ≠ 0) (hT : T ≠ 0) :
    p.real L (c • T) = Real.log (v c) + p.real L T := by
  have h := p.val_smul L c T
  rwa [p.val_eq_real _ (smul_ne_zero hc hT), p.val_eq_real _ hT,
    logBot, ite_eq_right (v.eq_zero.not.mpr hc), ← WithBot.coe_add, WithBot.coe_eq_coe] at h

end

theorem tendsto_log_linear (d : ℝ) (h : 0 ≤ d) :
    Tendsto (fun n : ℕ => Real.log (n*d + 1) / n) atTop (𝓝 0) := by
  rcases h.eq_or_lt with h | h
  · subst d; simp
  have hd : Tendsto (fun n : ℕ => n*d + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const h)
  simpa only [Function.comp_def, pow_one, mul_add, mul_one, add_neg_cancel_right,
      mul_comm _ d, inv_mul_cancel_left₀ h.ne'] using
    (Real.tendsto_pow_log_div_mul_add_atTop d⁻¹ (-d⁻¹) 1 (inv_ne_zero h.ne')).comp hd

theorem le_of_power {a b d : ℝ} (hd : 0 ≤ d) (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → n * a ≤ n * b + c * Real.log (n*d + 1)) : a ≤ b := by
  have h' := tendsto_const_nhds (x := b) |>.add ((tendsto_log_linear d hd).const_mul c)
  rw [mul_zero, add_zero] at h'
  apply ge_of_tendsto h'
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hn)
  apply (h n hn).trans
  rw [mul_add, mul_left_comm (n:ℝ) c, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

end OAI.NumberTheory.Beal.Gauss

end
end

/- OAI/NumberTheory/Beal/Gauss/Integral.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open MvPolynomial

def intPoly (ν A : Type) [Field A] : Subring (MvPolynomial ν A) :=
  (map (integralClosure ℤ A).toSubring.subtype).range

variable {ν A : Type} [Field A]

theorem intPoly_coeff {f : MvPolynomial ν A} (hf : f ∈ intPoly ν A) (d : ν →₀ ℕ) :
    IsIntegral ℤ (f.coeff d) := by
  obtain ⟨g, rfl⟩ := hf
  rw [coeff_map]
  exact (g.coeff d).2

theorem intPoly_C {x : A} (hx : IsIntegral ℤ x) :
    C x ∈ intPoly ν A :=
  ⟨C ⟨x,hx⟩, map_C _ _⟩

theorem intPoly_X (j : ν) : X j ∈ intPoly ν A :=
  ⟨X j, map_X _ _⟩

end OAI.NumberTheory.Beal.Gauss

end
end
end

/- OAI/NumberTheory/Beal/Gauss/Monomial.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss

variable {ν A B : Type}

def wt (d : ν →₀ ℕ) : (ν → ℝ) →ₗ[ℝ] ℝ where
  toFun w := d.sum fun j n => n * w j
  map_add' w z := by simp only [Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.sum, Finset.mul_sum,
      mul_left_comm c]

theorem continuous_wt (d : ν →₀ ℕ) : Continuous (wt d) := by
  change Continuous fun w : ν → ℝ => ∑ j ∈ d.support, (d j : ℝ) * w j
  fun_prop

def mon [CommMonoid A] (d : ν →₀ ℕ) (x : ν → A) : A :=
  d.prod fun j n => x j ^ n

theorem mon_mul [CommMonoid A] (d : ν →₀ ℕ) (x y : ν → A) :
    mon d (x*y) = mon d x * mon d y := by
  simp only [mon, Finsupp.prod, Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]

theorem mon_map [CommMonoid A] [CommMonoid B] (d : ν →₀ ℕ) (x : ν → A)
    {F : Type*} [FunLike F A B] [MonoidHomClass F A B] (f : F) :
    f (mon d x) = mon d (f ∘ x) := by
  simp only [mon, Finsupp.prod, Function.comp_apply, map_prod, map_pow]

theorem mon_exp (d : ν →₀ ℕ) (w : ν → ℝ) :
    mon d (Real.exp ∘ w) = Real.exp (wt d w) := by
  simp [mon, Finsupp.prod, wt, Finsupp.sum, Real.exp_sum, Real.exp_nat_mul]

theorem mon_radius [CommMonoid A] {F : Type*} [FunLike F A ℝ] [MonoidHomClass F A ℝ]
    {f : F} {x : ν → A} {w : ν → ℝ} (h : ∀ j, f (x j) = Real.exp (w j)) (d : ν →₀ ℕ) :
    f (mon d x) = Real.exp (wt d w) := by
  rw [mon_map, show f ∘ x = Real.exp ∘ w from funext h, mon_exp]

open MvPolynomial
variable [CommSemiring A] [CommSemiring B]

theorem expand {P : MvPolynomial ν A} {D : Finset (ν →₀ ℕ)}
    (h : P.support ⊆ D) (f : A →+* B) (x : ν → B) :
    eval₂Hom f x P = ∑ d : D, mon d.val x * f (P.coeff d.val) := by
  change eval₂ _ _ _ = _
  rw [eval₂_eq, Finset.sum_subset h _, ← Finset.sum_attach]
  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro d _ hd
    simp [not_not.mp (mt mem_support_iff.mpr hd)]

end OAI.NumberTheory.Beal.Gauss

end
end
end

/- OAI/NumberTheory/Beal/Mean/Basic.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal

structure Mean (X : Type*) where
  toLinearMap : (X → ℝ) →ₗ[ℝ] ℝ
  const' (c : ℝ) : toLinearMap (fun _ => c) = c
  nonneg' {f : X → ℝ} (h : ∀ x, 0 ≤ f x) {c : ℝ} (hc : ∀ x, f x ≤ c) : 0 ≤ toLinearMap f

namespace Mean

variable {X Y : Type*}

def Bdd (f : X → ℝ) : Prop := ∃ c : ℝ, ∀ x, |f x| ≤ c

namespace Bdd

lemma const (c : ℝ) : Bdd (fun _ : X => c) := ⟨|c|, fun _ => le_rfl⟩

lemma of_interval {f : X → ℝ} {a b : ℝ} (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) : Bdd f := by
  refine ⟨max b (-a), fun x => ?_⟩
  exact max_le_max (hb x) (neg_le_neg (ha x))

lemma comp {f : X → ℝ} (hf : Bdd f) (g : Y → X) : Bdd (f ∘ g) :=
  hf.imp (fun _ h y => h (g y))

lemma add {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (f + g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a+b, fun x => (abs_add_le (f x) (g x)).trans (add_le_add (ha x) (hb x))⟩

lemma neg {f : X → ℝ} (hf : Bdd f) : Bdd (-f) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun x => (abs_neg (f x)).le.trans (ha x)⟩

lemma sub {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma smul {f : X → ℝ} (hf : Bdd f) (c : ℝ) : Bdd (c • f) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨|c| * a, fun x => (abs_mul c (f x)).le.trans
    (mul_le_mul_of_nonneg_left (ha x) (abs_nonneg c))⟩

end Bdd

instance : FunLike (Mean X) (X → ℝ) ℝ where
  coe m := m.toLinearMap
  coe_injective := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
    congr
    ext f
    exact congrFun h f

instance : LinearMapClass (Mean X) ℝ (X → ℝ) ℝ where
  map_add m := m.toLinearMap.map_add'
  map_smulₛₗ m := m.toLinearMap.map_smul'

variable (m : Mean X)

@[simp] lemma const (c : ℝ) : m (fun _ => c) = c := m.const' c

lemma nonneg {f : X → ℝ} (hf : Bdd f) (h : ∀ x, 0 ≤ f x) : 0 ≤ m f := by
  obtain ⟨a, ha⟩ := hf
  exact m.nonneg' h fun x => (le_abs_self (f x)).trans (ha x)

lemma mono {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) (h : ∀ x, f x ≤ g x) : m f ≤ m g := by
  rw [← sub_nonneg, ← map_sub]
  exact m.nonneg (hg.sub hf) fun x => sub_nonneg.mpr (h x)

lemma le_const {f : X → ℝ} {c : ℝ} (hf : Bdd f) (h : ∀ x, f x ≤ c) : m f ≤ c :=
  (m.mono hf (.const c) h).trans (m.const c).le

lemma const_le {f : X → ℝ} {c : ℝ} (hf : Bdd f) (h : ∀ x, c ≤ f x) : c ≤ m f :=
  (m.const c).ge.trans (m.mono (.const c) hf h)

private theorem absBoundIff {a b : ℝ} : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b := abs_le

lemma abs_le {f : X → ℝ} {c : ℝ} (h : ∀ x, |f x| ≤ c) : |m f| ≤ c :=
  absBoundIff.mpr ⟨m.const_le ⟨c,h⟩ fun x => (absBoundIff.mp (h x)).1,
    m.le_const ⟨c,h⟩ fun x => (absBoundIff.mp (h x)).2⟩

include m in
lemma nonempty : Nonempty X := by
  by_contra h
  have hz : (0 : ℝ) < 1 := zero_lt_one
  have hg : ∀ x : X, (1:ℝ) ≤ 0 := fun x => (h ⟨x⟩).elim
  exact hz.not_ge ((m.const_le (.const _) hg).trans (m.const 0).le)

def map (g : X → Y) : Mean Y where
  toLinearMap := {
    toFun := fun f => m (f ∘ g)
    map_add' := fun f h => map_add m (f ∘ g) (h ∘ g)
    map_smul' := fun c f => map_smul m c (f ∘ g)
  }
  const' := m.const'
  nonneg' h _ hc := m.nonneg' (fun x => h (g x)) (fun x => hc (g x))

@[simp] lemma map_apply (g : X → Y) (f : Y → ℝ) : m.map g f = m (f ∘ g) := rfl

def pure (x : X) : Mean X where
  toLinearMap := {
    toFun := fun f => f x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  const' := fun _ => rfl
  nonneg' h _ _ := h x

@[simp] lemma pure_apply (x : X) (f : X → ℝ) : pure x f = f x := rfl

lemma add (f g : X → ℝ) : m (fun x => f x + g x) = m f + m g := map_add m f g
lemma sub (f g : X → ℝ) : m (fun x => f x - g x) = m f - m g := map_sub m f g
lemma neg (f : X → ℝ) : m (fun x => -f x) = -m f := map_neg m f
lemma mul (a : ℝ) (f : X → ℝ) : m (fun x => a * f x) = a * m f := map_smul m a f

lemma sum {I : Type*} (s : Finset I) (f : I → X → ℝ) :
    m (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, m (f i) := by
  rw [← map_sum]
  congr
  ext x
  simp

lemma Bdd.sum {I : Type*} (s : Finset I) (f : I → X → ℝ)
    (hf : ∀ i ∈ s, Bdd (f i)) : Bdd (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Bdd.const (X:=X) 0)
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (by simp)).add (ih fun j hj => hf j (by simp [hj]))

end Mean
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/Gauss/PriceAt.lean -/
section
noncomputable section
namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K]

section
variable (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) {a : ℝ} (ha : 0 < a)

include hv ha in
private theorem ultraPow : IsNonarchimedean (fun x => v x ^ a) := by
  intro x y
  rw [← Real.rpow_max (v.nonneg _) (v.nonneg _) ha.le]
  exact Real.rpow_le_rpow (v.nonneg _) (hv x y) ha.le

def powAbs (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    {a : ℝ} (ha : 0 < a) : AbsoluteValue K ℝ := {
  toFun x := v x ^ a
  map_mul' x y := by rw [map_mul, Real.mul_rpow (v.nonneg _) (v.nonneg _)]
  nonneg' x := Real.rpow_nonneg (v.nonneg _) _
  eq_zero' x := (Real.rpow_eq_zero (v.nonneg _) ha.ne').trans v.eq_zero
  , add_le' x y := (ultraPow v hv ha x y).trans (max_le
    (le_add_of_nonneg_right (Real.rpow_nonneg (v.nonneg _) _))
    (le_add_of_nonneg_left (Real.rpow_nonneg (v.nonneg _) _)))
}

theorem powAbs_apply (x : K) : powAbs v hv ha x = v x ^ a := by unfold powAbs; rfl

theorem powAbs_ultra : IsNonarchimedean (powAbs v hv ha) := ultraPow v hv ha

theorem powAbs_le_one (x : K) : powAbs v hv ha x ≤ 1 ↔ v x ≤ 1 := by
  simpa only [powAbs_apply, Real.one_rpow] using
    (Real.rpow_le_rpow_iff (v.nonneg x) zero_le_one ha)

end

theorem soft_scale {I : Type*} [Fintype I]
    (w : ℝ) (f : I → WithBot ℝ) {a : ℝ} (ha : 0 < a) :
    scaleBot a (soft w f) = soft (a*w) (fun i => scaleBot a (f i)) := by
  by_cases hw : w = 0
  · rw [hw, mul_zero, soft_zero, soft_zero]
    generalize (Finset.univ : Finset I) = s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, (scaleBot_mono ha.le).map_sup, ih]
  simp only [soft, ite_eq_right hw, ite_eq_right (mul_ne_zero ha.ne' hw), scaleBot_scaleBot,
    mul_inv_rev, inv_mul_cancel_right₀ ha.ne']

theorem logBot_pow {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    logBot (x ^ a) = scaleBot a (logBot x) := by
  rcases hx.eq_or_lt with hx | hx
  · subst x; simp [Real.zero_rpow ha.ne']
  simp only [logBot, ite_eq_right hx.ne', ite_eq_right (Real.rpow_pos_of_pos hx a).ne', Real.log_rpow hx,
    scaleBot_coe]

open scoped RealInnerProductSpace in
theorem width_scale [DecidableEq Plane]
    (s : Finset Plane) {g : ℝ} (hg : 0 ≤ g) :
    Flat.width (s.image (g • ·)) = g * Flat.width s := by
  by_cases hs : s.Nonempty
  · rw [Flat.width, dite_eq_left (hs.image _), Flat.width, dite_eq_left hs, mul_left_comm g,
      ← MeasureTheory.integral_const_mul g]
    simp only [Finset.sup'_image, Function.comp_def, real_inner_smul_right, Finset.mul₀_sup' hg]
  simp [Flat.width, hs]

private def priceScale {v : AbsoluteValue K ℝ} (P : PlanePrice v) {g : ℝ} (hg : 0 < g) :
    PlanePrice (powAbs v P.ultra (inv_pos.mpr hg)) where
  val L T := scaleBot g⁻¹ (P.val (L.map (g • ·)) T)
  ultra := powAbs_ultra _ _ _
  val_eq_bot := by intros; rw [scaleBot_eq_bot, P.val_eq_bot]
  val_tmul L M T U := by rw [Layout.map_prod, P.val_tmul, scaleBot_add]
  val_smul L c T := by
    rw [P.val_smul, powAbs_apply, logBot_pow (v.nonneg _) (inv_pos.mpr hg), scaleBot_add]
  mono_kernel hf hi h := by
    apply scaleBot_mono (inv_nonneg.mpr hg.le)
    apply P.mono_kernel _ _ h
    · rw [← Layout.map_prod]
      exact hf.map _
    · exact fun i => (powAbs_le_one ..).mp (hi i)
  width_nonneg := P.width_nonneg
  width_singleton := P.width_singleton
  direct {X I} _ _ {s L T} hs hL hT := by
    classical
    change scaleBot g⁻¹ (P.val (L.map (g • ·)) (∑ i, T i)) = _
    rw [P.direct (hs.image (g • ·)) _, soft_scale _ _ (inv_pos.mpr hg),
      width_scale _ hg.le, inv_mul_cancel_left₀ hg.ne']
    · intro a ha i j x y hr
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact hT b hb i j x y (hr b rfl)
    · rw [Layout.supp_map, Finset.coe_image]
      exact Set.image_mono hL

namespace Cone.PriceAt
variable (p : PriceAt K) {g : ℝ} (hg : 0 < g)

def scale (p : PriceAt K) {g : ℝ} (hg : 0 < g) : PriceAt K where
  av := powAbs p.av p.ultra (inv_pos.mpr hg)
  price := priceScale p.price hg
  onto x hx := by
    obtain ⟨u, hu⟩ := p.onto _ (Real.rpow_pos_of_pos hx g)
    exact ⟨u, by rw [powAbs_apply, hu, ← Real.rpow_mul hx.le,
      mul_inv_cancel₀ hg.ne', Real.rpow_one]⟩

theorem scale_av (x : K) :
    (p.scale hg).av x = p.av x ^ g⁻¹ := powAbs_apply _ p.ultra (inv_pos.mpr hg) x

@[simp] theorem scale_int : (p.scale hg).int = p.int := by
  ext x
  exact powAbs_le_one _ p.ultra (inv_pos.mpr hg) x

variable {X : Type} [Finite X] (L : Layout Plane X) (T : X → K)

theorem scale_val : (p.scale hg).price.val L T =
    scaleBot g⁻¹ (p.price.val (L.map (g • ·)) T) := by unfold scale; rfl

theorem scale_real : (p.scale hg).price.real L T =
    g⁻¹ * p.price.real (L.map (g • ·)) T := by
  rw [FlexPrice.real, scale_val, FlexPrice.real]
  cases p.price.val _ T <;> simp [scaleBot_coe]

end Cone.PriceAt
end OAI.NumberTheory.Beal

end
end

/- OAI/NumberTheory/Beal/Gauss/Diagonal.lean -/
section
open OAI.NumberTheory.Transcendence Tensor PeriodRelations.Score OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {K X : Type} [Field K] [Finite X]

namespace OAI.NumberTheory.Beal.Gauss.Diagonal

variable {S : Type} {L : Layout S X} {n : ℕ}

theorem pure_same {d : X → K} (hd : L.Pure d) {x y : Fin n → X}
    (h : sect L x = sect L y) : tpow d n x = tpow d n y := by
  obtain ⟨c,f,hf,e⟩ := hd.factor L.finite_supp.toFinset (by simp)
  simp only [tpow_apply, e, Finset.prod_mul_distrib]
  congr 1
  conv_lhs => rw [Finset.prod_comm]
  conv_rhs => rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a ha => ?_
  have hh : wordType (fun i => L.coord a (x i)) = wordType (fun i => L.coord a (y i)) :=
    funext fun k => congrFun h ⟨⟨a, by simpa using ha⟩, k⟩
  obtain ⟨σ,hσ⟩ := perm_of_wordType_eq hh
  exact Fintype.prod_equiv σ _ _ fun i => hf a _ _ ((L.coord_eq_iff ..).mp (hσ i).symm)

variable {v : AbsoluteValue K ℝ} (p : PlanePrice v) [Nonempty X]

theorem piece_bound {T d : X → K} (hT : T ≠ 0) (hd : L.Pure d) (hn : ∀ x, d x ≠ 0)
    (f : S → Plane) (q : Sector L n) (hq : piece q T ≠ 0) :
    (∑ i, Real.log (v (d (sample q i)))) + p.real ((L.pow n).map f) (piece q T) ≤
    n * p.real (L.map f) (T*d) := by
  let z := tpow d n (sample q)
  have hz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => hn _
  have hlog : Real.log (v z) = ∑ i, Real.log (v (d (sample q i))) := by
    rw [show z = ∏ i, d (sample q i) from rfl, map_prod, Real.log_prod]
    exact fun i _ => v.eq_zero.not.mpr (hn _)
  have hTd : T*d ≠ 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
    exact Function.ne_iff.mpr ⟨x, mul_ne_zero hx (hn x)⟩
  have hL : (L.map f).pow n = (L.pow n).map f := (Layout.map_pi ..).symm
  rw [← hlog, ← real_smul _ _ hz hq, ← real_tpow _ _ hTd, hL,
    ← WithBot.coe_le_coe, ← p.val_eq_real _ (smul_ne_zero hz hq),
    ← p.val_eq_real _ (tpow_ne_zero hTd n)]
  refine p.val_le_of_pull_mul (Layout.local_id _) ((mask_pure K q).map f) ?_ ?_
  · intro x
    unfold mask
    split <;> simp
  · intro x
    change z * (tpow T n x * mask K q x) = tpow (T*d) n x * mask K q x
    rw [← mul_assoc, mul_comm z]
    by_cases hx : sect L x = q
    · have ez : z = tpow d n x := pure_same hd
        ((Function.invFun_eq ⟨x,hx⟩).trans hx.symm)
      rw [ez]
      simp [Finset.prod_mul_distrib]
    · simp [mask, hx]

omit [Nonempty X] in
theorem bound (L : Layout S X) (f g : S → Plane)
    (T d₀ d₁ : X → K) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hd₀ : L.Pure d₀) (hd₁ : L.Pure d₁)
    (n₀ : ∀ x, d₀ x ≠ 0) (n₁ : ∀ x, d₁ x ≠ 0)
    (hn : ∀ x, (1-t)*Real.log (v (d₀ x)) + t*Real.log (v (d₁ x)) = 0) :
    p.real (L.map ((1-t) • f + t • g)) T ≤
    (1-t)*p.real (L.map f) (T*d₀) + t*p.real (L.map g) (T*d₁) := by
  by_cases hT : T = 0
  · simp [hT]
  have : Nonempty X := (Function.ne_iff.mp hT).nonempty
  let M := L.map ((1-t) • f + t • g)
  let s := insert 0 M.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hM : M.supp ⊆ s := by simp [s]
  apply le_of_power (d := 1) zero_le_one (Flat.width s * Fintype.card (Keys L))
  intro n _
  have hsum : ∑ q : Sector L n, piece q T ≠ 0 := by
    rw [sum_piece]; exact tpow_ne_zero hT n
  obtain ⟨q,hq,h⟩ := p.exists_term_real hs ((M.supp_pow n).trans hM) hsum
  rw [sum_piece, real_tpow _ _ hT] at h
  refine h.trans (add_le_add ?_ ?_)
  · have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    have e : M.pow n = (L.pow n).map ((1-t) • f + t • g) := (Layout.map_pi ..).symm
    rw [e]
    apply le_trans ((p.convexOn_real (L.pow n) (piece q T)).2
      (Set.mem_univ f) (Set.mem_univ g) ht' ht.1 (sub_add_cancel ..))
    rw [smul_eq_mul, smul_eq_mul]
    have he : (1-t) * (∑ i, Real.log (v (d₀ (sample q i)))) +
        t * (∑ i, Real.log (v (d₁ (sample q i)))) = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero (fun i _ => hn _)
    linear_combination
      (mul_le_mul_of_nonneg_left (piece_bound p hT hd₀ n₀ f q hq) ht') +
      (mul_le_mul_of_nonneg_left (piece_bound p hT hd₁ n₁ g q hq) ht.1) - he
  · simp [Sector, Real.log_pow, mul_assoc]

end OAI.NumberTheory.Beal.Gauss.Diagonal

namespace OAI.NumberTheory.Beal.Cone.PriceAt

theorem diag (p : PriceAt K) (D : Layout (Plane × Plane) X)
    (T d₀ d₁ : X → K) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hd₀ : D.Pure d₀) (hd₁ : D.Pure d₁)
    (n₀ : ∀ x, d₀ x ≠ 0) (n₁ : ∀ x, d₁ x ≠ 0)
    (hn : ∀ x, (1-t)*Real.log (p.av (d₀ x)) + t*Real.log (p.av (d₁ x)) = 0) :
    p.price.real (D.map (fun a => (1-t) • a.1 + t • a.2)) T ≤
    (1-t)*p.price.real (D.map Prod.fst) (T*d₀) +
    t*p.price.real (D.map Prod.snd) (T*d₁) :=
  Gauss.Diagonal.bound p.price D Prod.fst Prod.snd T d₀ d₁ ht hd₀ hd₁ n₀ n₁ hn

end OAI.NumberTheory.Beal.Cone.PriceAt

end

/- OAI/NumberTheory/Beal/Gauss/Generic.lean -/
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Filter Topology Set

private theorem generic {X I : Type} [TopologicalSpace X] {f : I → X} (hf : DenseRange f)
    (x : X) :
    ∃ u : Ultrafilter I, Tendsto f u (𝓝 x) ∧
      ∀ s, IsOpen s → Dense s → ∀ᶠ i in u, f i ∈ s := by
  let l : Filter I := {
    sets := {p | ∃ s t, IsOpen s ∧ Dense s ∧ IsOpen t ∧ x ∈ t ∧
      ∀ i, f i ∈ s → f i ∈ t → i ∈ p}
    univ_sets := ⟨univ,univ,isOpen_univ,dense_univ,isOpen_univ,trivial,fun _ _ _ => trivial⟩
    sets_of_superset := by
      rintro _ _ ⟨s,t,a,b,c,d,e⟩ h
      exact ⟨s,t,a,b,c,d,fun i hs ht => h (e i hs ht)⟩
    inter_sets := by
      rintro _ _ ⟨s,t,a,b,c,d,e⟩ ⟨s',t',a',b',c',d',e'⟩
      exact ⟨s ∩ s', t ∩ t', a.inter a', b.inter_of_isOpen_left b' a, c.inter c',
        ⟨d,d'⟩, fun i hs ht => ⟨e i hs.1 ht.1, e' i hs.2 ht.2⟩⟩
  }
  have : l.NeBot := by
    rw [neBot_iff, Ne, ← empty_mem_iff_bot]
    rintro ⟨s,t,a,b,c,d,e⟩
    obtain ⟨i,ht,hs⟩ := hf.exists_mem_open (c.inter a) (b.inter_open_nonempty _ c ⟨x,d⟩)
    exact e i hs ht
  refine ⟨Ultrafilter.of l, ?_, ?_⟩
  · intro s hs
    rw [mem_map]
    obtain ⟨t,ht,ho,hx⟩ := mem_nhds_iff.mp hs
    exact Ultrafilter.of_le l ⟨univ,t,isOpen_univ,dense_univ,ho,hx,fun _ _ h => ht h⟩
  · intro s ho hd
    exact Ultrafilter.of_le l ⟨s,univ,ho,hd,isOpen_univ,trivial,fun _ h _ => h⟩

variable {ν ι : Type}

private theorem dense_neq {d d' : ν →₀ ℕ} (hne : d ≠ d') (c c' : ℝ)
    {e : ν → ι} (he : Function.Injective e) :
    Dense {x | wt d (x ∘ e) + c ≠ wt d' (x ∘ e) + c'} := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, d j ≠ d' j := by
    by_contra! h
    exact hne (Finsupp.ext h)
  let y : ι → ℝ := fun i => if e j = i then 1 else 0
  have hy (d : ν →₀ ℕ) : wt d (y ∘ e) = d j := by
    simp [wt, y, he.eq_iff, mul_ite, Finsupp.sum_ite_eq]
    intro hz; simp [hz]
  apply dense_iff_inter_open.mpr
  rintro s hs ⟨x,hx⟩
  by_cases h : wt d (x ∘ e) + c = wt d' (x ∘ e) + c'
  · have hlim : Tendsto (fun t : ℝ => x + t • y) (𝓝[>] 0) (𝓝 x) := by
      have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
      simpa using ((h.smul_const y).const_add x)
    obtain ⟨t,ht,hts⟩ := ((eventually_mem_nhdsWithin).and (hlim.eventually (hs.mem_nhds hx))).exists
    refine ⟨x + t • y,hts,?_⟩
    change wt d (x ∘ e + t • (y ∘ e)) + c ≠ wt d' (x ∘ e + t • (y ∘ e)) + c'
    simp only [map_add,map_smul,hy,smul_eq_mul]
    rw [add_right_comm _ (t * (d j : ℝ)), add_right_comm _ (t * (d' j : ℝ)), h]
    simp [(show 0 < t from ht).ne', hj]
  exact ⟨x,hx,h⟩

variable {A : Type} [Field A] {I : Type}

structure Orthogonal (v : AbsoluteValue A ℝ) (u : Filter I)
    (x : I → ν → A) (w : ν → ℝ) : Prop where
  variable_lim (j : ν) : Tendsto (fun i => v (x i j)) u (𝓝 (Real.exp (w j)))
  mon_lim (d : ν →₀ ℕ) : Tendsto (fun i => v (mon d (x i))) u (𝓝 (Real.exp (wt d w)))
  dom (D : Finset (ν →₀ ℕ)) (a : D → A) (d : D)
      (c : ℝ) (hc : c < Real.exp (wt d w) * v (a d)) :
    ∀ᶠ i in u, c < v (∑ t, mon t.val (x i) * a t)

theorem orthogonal_eval (v : AbsoluteValue A ℝ) (hv : IsNonarchimedean v)
    (hd : DenseRange (fun a : Aˣ => Real.log (v a))) (w : ι → ℝ) :
    ∃ u : Ultrafilter (ι → Aˣ),
      ∀ {ν : Type} (e : ν → ι), Function.Injective e →
        Orthogonal v u (fun (i : ι → Aˣ) j => i (e j)) (w ∘ e) := by
  let f (i : ι → Aˣ) (j : ι) := Real.log (v (i j))
  have df : DenseRange f := DenseRange.piMap (fun _ => hd)
  obtain ⟨u,hu,hgen⟩ := generic df w
  refine ⟨u, ?_⟩
  intro ν e he
  let r (x : ι → ℝ) := x ∘ e
  have cr : Continuous r := continuous_pi fun j => continuous_apply _
  let x (i : ι → Aˣ) (j : ν) : A := i (e j)
  have val (i j) : v (x i j) = Real.exp (r (f i) j) :=
    (Real.exp_log (v.pos (i _).ne_zero)).symm
  have hlim (d : ν →₀ ℕ) :
      Tendsto (fun i => v (mon d (x i))) u (𝓝 (Real.exp (wt d (r w)))) :=
    (((continuous_wt d).tendsto _).comp ((cr.tendsto w).comp hu)).rexp.congr
      (fun i => (mon_radius (val i) d).symm)
  refine ⟨fun j => ((tendsto_pi_nhds.mp ((cr.tendsto w).comp hu)) j).rexp.congr
    (fun i => (val i j).symm), hlim, ?_⟩
  intro D a d c hc
  let term i (t : D) := mon t.val (x i) * a t
  rcases lt_or_ge c 0 with hneg | hnon
  · exact Eventually.of_forall fun _ => hneg.trans_le (v.nonneg _)
  have low : ∀ᶠ i in u, c < v (term i d) := by
    simp only [term,map_mul]
    exact (((hlim d.val).mul_const (v (a d)))).eventually (lt_mem_nhds hc)
  have dist (t s : D) : ∀ᶠ i in u, t ≠ s → 0 < v (term i t) → v (term i t) ≠ v (term i s) := by
    by_cases h : t = s
    · simp [h]
    let g (t : D) (y : ι → ℝ) := wt t.val (r y) + Real.log (v (a t))
    have cg (t) : Continuous (g t) := ((continuous_wt t.val).comp cr).add continuous_const
    have log (t i) (hp : 0 < v (term i t)) : Real.log (v (term i t)) = g t (f i) := by
      simp only [term,map_mul,mon_radius (val i)] at hp ⊢
      rw [Real.log_mul (left_ne_zero_of_mul hp.ne') (right_ne_zero_of_mul hp.ne'), Real.log_exp]
    filter_upwards [hgen _ (isOpen_ne_fun (cg t) (cg s))
      (dense_neq (Subtype.val_injective.ne h) _ _ he)] with i hi _ hp eq
    apply hi
    rw [← log _ _ hp, eq, log _ _ (eq ▸ hp)]
  have : Nonempty ↥D := ⟨d⟩
  filter_upwards [low,eventually_all.mpr (fun t => eventually_all.mpr (dist t))]
    with i hi hdist
  obtain ⟨t,ht⟩ := Finite.exists_max (fun t => v (term i t))
  have hp : 0 < v (term i t) := (hnon.trans_lt hi).trans_le (ht d)
  change c < v (∑ t, term i t)
  rw [hv.apply_sum_eq_of_lt (term i) v.map_neg (Finset.mem_univ t)
    (fun s _ h => lt_of_le_of_ne (ht s) (hdist t s h.symm hp).symm)]
  exact hi.trans_le (ht d)

end OAI.NumberTheory.Beal.Gauss

end
end

/- OAI/NumberTheory/Beal/Mean/Solve.lean -/
section
namespace OAI.NumberTheory.Beal.Mean

variable {X : Type*}

theorem solve (S : Set (X → ℝ))
    (hz : 0 ∈ S)
    (ha : ∀ f ∈ S, ∀ g ∈ S, ∃ h ∈ S, ∀ x, h x ≤ f x + g x)
    (hw : ∀ f ∈ S, ∀ ε : ℝ, 0 < ε → ∃ x, 0 ≤ f x + ε)
    (hb : ∀ f ∈ S, Bdd f) :
    ∃ m : Mean X, ∀ f ∈ S, 0 ≤ m f := by
  obtain ⟨x, -⟩ := hw 0 hz 1 zero_lt_one
  let V : Submodule ℝ (X → ℝ) := {
    carrier := {f | Bdd f}
    zero_mem' := Bdd.const _
    , add_mem' := Bdd.add
    smul_mem' := fun c _ h => Bdd.smul h c
  }
  let C : PointedCone ℝ V := {
    carrier := {g | ∃ d : ℝ, ∀ t : ℝ, 0 ≤ t → ∃ f ∈ S, ∀ y, f y ≤ t * g.val y + d}
    zero_mem' := ⟨0, fun _ _ => ⟨0, hz, by simp⟩⟩
    , add_mem' := by
      rintro a b ⟨d,hd⟩ ⟨e,he⟩
      refine ⟨d+e, fun t ht => ?_⟩
      obtain ⟨f,hf,hfa⟩ := hd t ht
      obtain ⟨g,hg,hgb⟩ := he t ht
      obtain ⟨h,hh,hhh⟩ := ha f hf g hg
      refine ⟨h, hh, fun y => (hhh y).trans ?_⟩
      change _ ≤ t * (a.val y + b.val y) + _
      linarith only [hfa y, hgb y]
    smul_mem' := by
      rintro ⟨r,hr⟩ g ⟨d,hd⟩
      refine ⟨d, fun t ht => ?_⟩
      obtain ⟨f,hf,hfg⟩ := hd (t*r) (mul_nonneg ht hr)
      refine ⟨f,hf,fun y => ?_⟩
      change _ ≤ t * (r * g.val y) + _
      rw [← mul_assoc]
      exact hfg y
  }
  let p : V →ₗ.[ℝ] ℝ := {
    domain := {
      carrier := {g | ∀ y, g.val y = g.val x}
      zero_mem' := fun _ => rfl
      , add_mem' := fun h1 h2 y => congrArg₂ (·+·) (h1 y) (h2 y)
      smul_mem' := fun c _ h y => congrArg (c * ·) (h y)
    }
    toFun := {
      toFun := fun g => g.val.val x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
  }
  have hp : ∀ g : p.domain, g.val ∈ C → 0 ≤ p g := by
    rintro ⟨g,hg⟩ ⟨d,hd⟩
    change 0 ≤ g.val x
    by_contra! h
    obtain ⟨t, ht⟩ := exists_nat_gt ((d+1) / (-g.val x))
    obtain ⟨f,hf,hfg⟩ := hd t (Nat.cast_nonneg _)
    obtain ⟨y,hy⟩ := hw f hf 1 zero_lt_one
    specialize hfg y
    rw [hg y] at hfg
    rw [div_lt_iff₀ (by simpa using h)] at ht
    linarith only [hy, ht, hfg]
  have hc : ∀ g : V, (∀ y, 0 ≤ g.val y) → g ∈ C := by
    intro g hg
    exact ⟨0, fun t ht => ⟨0,hz, fun y => add_nonneg (mul_nonneg ht (hg y)) le_rfl⟩⟩
  have hdense : ∀ g : V, ∃ z : p.domain, z.val + g ∈ C := by
    intro g
    obtain ⟨d,h⟩ := g.prop
    refine ⟨⟨⟨fun _ => d,Bdd.const d⟩,fun _ => rfl⟩,hc _ fun y => ?_⟩
    change 0 ≤ d + g.val y
    exact neg_le_iff_add_nonneg.mp <| (neg_le_abs (g.val y)).trans (h y)
  obtain ⟨L, hL, hC⟩ := riesz_extension C p hp hdense
  obtain ⟨M,hM⟩ := L.exists_extend
  have eM (g : V) : M g.val = L g := DFunLike.congr_fun hM g
  let m : Mean X := {
    toLinearMap := M
    const' := fun c => (eM _).trans (hL ⟨⟨fun _ => c,Bdd.const c⟩,fun _ => rfl⟩)
    nonneg' := fun hg _ hd => (hC _ (hc ⟨_, Bdd.of_interval hg hd⟩ hg)).trans (eM _).ge
  }
  refine ⟨m, fun f hf => ?_⟩
  refine (hC _ ?_).trans (eM ⟨f,hb f hf⟩).ge
  have pow (n : ℕ) : ∃ g ∈ S, ∀ y, g y ≤ n * f y := by
    induction n with
    | zero => exact ⟨0,hz,by simp⟩
    | succ n ih =>
      obtain ⟨g,hg,h⟩ := ih
      obtain ⟨g',hg',h'⟩ := ha g hg f hf
      refine ⟨g',hg',fun y => (h' y).trans ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      exact add_le_add_left (h y) _
  obtain ⟨d, hd⟩ := hb f hf
  refine ⟨d, fun t ht => ?_⟩
  obtain ⟨g,hg,h⟩ := pow ⌊t⌋₊
  refine ⟨g,hg,fun y => (h y).trans ?_⟩
  have h₁ : (t-⌊t⌋₊) * (-f y) ≤ d :=
    (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hd y))
        (sub_nonneg.mpr (Nat.floor_le ht))).trans
      (mul_le_of_le_one_left ((abs_nonneg _).trans (hd y))
        (by linarith only [Nat.lt_floor_add_one t]))
  change _ ≤ t * f y + _
  linarith only [h₁]

end OAI.NumberTheory.Beal.Mean

end

/- OAI/NumberTheory/Beal/Gauss/PriceSystem.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Gauss

open OAI.NumberTheory.Transcendence.Arith Cone Filter Topology

variable {K A B : Type} [Field K] [NumberField K] [Field A] [Field B]

structure Arena (A B : Type) [Field A] [Field B] where
  emb : A →+* B
  var : ℝ → ℕ → B

namespace Arena
variable (a : Arena A B)

def scale (g : ℝ) : Arena A B := ⟨a.emb, fun r => a.var (g*r)⟩

@[simp] theorem scale_emb (g : ℝ) : (a.scale g).emb = a.emb := rfl
theorem scale_var (g r : ℝ) (n : ℕ) : (a.scale g).var r n = a.var (g*r) n := rfl

def num (ν : Type) [Finite ν] : ν ↪ ℕ := ⟨_, (Countable.exists_injective_nat ν).choose_spec⟩

variable {ν : Type} [Finite ν]

def x (w : ν → ℝ) (j : ν) := a.var (w j) (num ν j)

def eval (w : ν → ℝ) : MvPolynomial ν A →+* B := MvPolynomial.eval₂Hom a.emb (a.x w)

theorem scale_x (g : ℝ) (w : ν → ℝ) : (a.scale g).x w = a.x (g • w) := rfl
theorem scale_eval (g : ℝ) (w : ν → ℝ) : (a.scale g).eval w = a.eval (g • w) := rfl

@[simp] theorem eval_C (w : ν → ℝ) (c : A) : a.eval w (MvPolynomial.C c) = a.emb c := by
  simp [eval]
@[simp] theorem eval_X (w : ν → ℝ) (j : ν) : a.eval w (MvPolynomial.X j) = a.x w j := by
  simp [eval]

def Generic (p : PriceAt B) := ∀ r n, p.av (a.var r n) = Real.exp (-r)

theorem Generic.av_x {a : Arena A B} {p : PriceAt B} (h : a.Generic p)
    (w : ν → ℝ) (j : ν) : p.av (a.x w j) = Real.exp (-w j) := h _ _

theorem Generic.scale {a : Arena A B} {p : PriceAt B} (h : a.Generic p)
    {g : ℝ} (hg : 0 < g) : (a.scale g).Generic (p.scale hg) := by
  intro r n
  rw [scale_var, PriceAt.scale_av, h, ← Real.exp_mul]
  congr 1
  field_simp

end Arena

structure PriceSystem (i : K →+* A) where
  B : Type
  [field : Field B]
  [charZero : CharZero B]
  arena : Arena A B
  cold : PriceAt B
  Ω : FinPlace K → ℝ → Type
  lab : ∀ {v t}, Ω v t → PriceAt B
  mean : ∀ v t, Mean (Ω v t)
  cold_emb (x : A) : cold.av (arena.emb x) = OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV A x
  av_base {v : FinPlace K} {t : ℝ} (ht : 0 < t) (s : Ω v t) (x : K) :
    (lab s).av (arena.emb (i x)) = v.abv x ^ t
  generic_cold : arena.Generic cold
  generic_lab {v t} (s : Ω v t) : arena.Generic (lab s)

instance instNumberTheoryBealGaussSystemPriceSystemfield : OAI.fieldType (@PriceSystem.field) := @PriceSystem.field
instance instNumberTheoryBealGaussSystemPriceSystemcharZero : OAI.fieldType (@PriceSystem.charZero) := @PriceSystem.charZero

variable {i : K →+* A}

structure Zoom (S : PriceSystem i) where
  I : Type
  U : Ultrafilter I
  b : I → ℕ
  b_pos (j) : 0 < b j
  tendsto_b : Tendsto b U atTop

  t : I → ℝ
  t_pos (j) : 0 < t j
  tendsto_t : Tendsto (fun j => b j * t j) U (𝓝 0)
  cold : ∀ v j, S.Ω v (t j)
  calm_cold {v : FinPlace K} (f : ℕ → ∀ r, S.Ω v r → ℝ)
      (hb : ∀ n, 0 < n → ∀ r, 0 < r → Mean.Bdd (f n r))
      (h0 : ∀ n, 0 < n → ∀ r, 0 < r → ∀ s, 0 ≤ f n r s)
      (h : ∀ n, 0 < n → Tendsto (fun r => S.mean v r (f n r)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun j => f (b j) (t j) (cold v j)) U (𝓝 0)

  Z : FinPlace K → ℝ → Type
  pr : ∀ {v κ}, Z v κ → ∀ j, S.Ω v (κ / b j)
  mean : ∀ v κ, Mean (Z v κ)
  calm {v κ} (z : Z v κ) (f : ∀ n : ℕ, S.Ω v (κ / n) → ℝ)
      (hb : ∀ n, 0 < n → Mean.Bdd (f n))
      (h0 : ∀ n, 0 < n → ∀ s, 0 ≤ f n s)
      (h : Tendsto (fun n => S.mean v _ (f n)) atTop (𝓝 0)) :
    Tendsto (fun j => f (b j) (pr z j)) U (𝓝 0)
  fatou {v κ} (f : ∀ j, S.Ω v (κ / b j) → ℝ)
      (hb : ∀ j, Mean.Bdd (f j)) (h0 : ∀ j s, 0 ≤ f j s)
      {g : Z v κ → ℝ} (hg : Mean.Bdd g)
      (h : ∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in U, g z ≤ f j (pr z j) + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in U, mean v κ g ≤ S.mean v _ (f j) + ε

end OAI.NumberTheory.Beal.Gauss

end
end
end

/- OAI/NumberTheory/Beal/Mean/Refine.lean -/
section
noncomputable section
namespace OAI.NumberTheory.Beal.Mean
open Filter Topology

section Barrier

variable {I : Type} (U : Ultrafilter I) {X : I → Type}

private abbrev Space (B : ∀ i, X i → ℝ) :=
  {x : ∀ i, X i // ∃ c, ∀ᶠ i in U, B i (x i) ≤ c}

private theorem barrier
    (m : ∀ i, Mean (X i)) (B : ∀ i, X i → ℝ) (hb : ∀ i, Bdd (B i))
    (hn : ∀ i x, 0 ≤ B i x)
    (h0 : Tendsto (fun i => m i (B i)) U (𝓝 0)) :
    ∃ M : Mean (Space U B),
      ∀ (f : ∀ i, X i → ℝ), (∀ i, Bdd (f i)) → (∀ i x, 0 ≤ f i x) →
      ∀ g : Space U B → ℝ, Bdd g →
      (∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, g z ≤ f i (z.val i) + ε) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, M g ≤ m i (f i) + ε := by
  let S : Set (Space U B → ℝ) :=
    {h | Bdd h ∧ ∃ (f : ∀ i, X i → ℝ) (c : ℝ),
      (∀ i, Bdd (f i)) ∧ (∀ i x, 0 ≤ f i x) ∧
      (∀ᶠ i in U, m i (f i) ≤ c) ∧
      (∀ z, ∀ᶠ i in U, c ≤ h z + f i (z.val i))}
  have hz : 0 ∈ S := by
    refine ⟨Bdd.const _, fun i => 0, 0, fun i => Bdd.const _, fun i x => le_rfl, ?_, ?_⟩
    · exact Eventually.of_forall (fun i => (map_zero _).le)
    · simp
  have ha : ∀ h ∈ S, ∀ h' ∈ S, h + h' ∈ S := by
    rintro h ⟨bh,f,c,b,n,l,r⟩ h' ⟨bh',f',c',b',n',l',r'⟩
    refine ⟨bh.add bh', fun i => f i + f' i, c+c', fun i => (b i).add (b' i),
      fun i x => add_nonneg (n i x) (n' i x), ?_, ?_⟩
    · filter_upwards [l,l'] with i hi hi'
      rw [map_add]
      exact add_le_add hi hi'
    · intro z
      filter_upwards [r z, r' z] with i hi hi'
      exact (add_le_add hi hi').trans (add_add_add_comm ..).le
  have hw : ∀ h ∈ S, ∀ ε : ℝ, 0 < ε → ∃ z, 0 ≤ h z + ε := by
    rintro h ⟨-,f,c,b,n,l,r⟩ ε hε
    have pick (i) : ∃ x, f i x + B i x < m i (f i) + m i (B i) + ε/2 := by
      by_contra! h
      have hle := (m i).const_le ((b i).add (hb i)) h
      rw [map_add] at hle
      linarith only [hle,hε]
    choose x hx using pick
    have bd : ∀ᶠ i in U, f i (x i) + B i (x i) ≤ c+ε := by
      filter_upwards [l, h0.eventually (ge_mem_nhds (half_pos hε))] with i hi hb
      linarith only [hx i, hi, show m i (B i) ≤ ε/2 from hb]
    let z : Space U B := ⟨x,c+ε,bd.mono fun i h =>
      (le_add_of_nonneg_left (n i _)).trans h⟩
    obtain ⟨i,hi,ri⟩ := (bd.and (r z)).exists
    refine ⟨z, ?_⟩
    change c ≤ h z + f i (x i) at ri
    linarith only [hi,ri,hn i (x i)]
  obtain ⟨M,hM⟩ := solve S hz
    (fun _ h _ h' => ⟨_,ha _ h _ h',fun _ => le_rfl⟩) hw (fun _ h => h.1)
  refine ⟨M, fun f b n g bg r ε hε => ?_⟩
  by_contra h
  have freq : ∃ᶠ i in U, ¬ M g ≤ m i (f i) + ε := not_eventually.mp h
  have low : ∀ᶠ i in U, m i (f i) ≤ M g - ε :=
    (Ultrafilter.frequently_iff_eventually.mp freq).mono fun i hi =>
      le_sub_iff_add_le.mpr (not_le.mp hi).le
  have hh : (fun z => (M g - ε/2) - g z) ∈ S := by
    refine ⟨(Bdd.const _).sub bg, f, M g - ε, b, n, low, ?_⟩
    intro z
    filter_upwards [r z _ (half_pos hε)] with i hi
    linarith only [hi]
  have hle := hM _ hh
  rw [M.sub, M.const] at hle
  linarith only [hle,hε]

end Barrier

variable {J P : Type} {Y : P → J → Type}

structure Refinement (F : Filter J) (m : ∀ p j, Mean (Y p j)) where
  I : Type
  U : Ultrafilter I
  index : I → J
  tendsto : Tendsto index U F
  Z : P → Type
  pr : ∀ {p}, Z p → ∀ i, Y p (index i)
  mean : ∀ p, Mean (Z p)
  calm {p} (z : Z p) (f : ∀ j, Y p j → ℝ)
      (hb : ∀ j, Bdd (f j))
      (hn : ∀ j y, 0 ≤ f j y)
      (h : Tendsto (fun j => m p j (f j)) F (𝓝 0)) :
    Tendsto (fun i => f _ (pr z i)) U (𝓝 0)
  fatou {p} (f : ∀ i, Y p (index i) → ℝ)
      (hb : ∀ i, Bdd (f i)) (hn : ∀ i y, 0 ≤ f i y)
      (g : Z p → ℝ) (hg : Bdd g)
      (h : ∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, g z ≤ f i (pr z i) + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, mean p g ≤ m p _ (f i) + ε

theorem curry_neBot (F : Filter J) (G : Filter P) [F.NeBot] [G.NeBot] :
    (F.curry G).NeBot := by
  apply Filter.neBot_iff.mpr
  intro h
  have hf : ∀ᶠ _ in F.curry G, False := by rw [h]; simp
  obtain ⟨_,he⟩ := (eventually_curry_iff.mp hf).exists
  obtain ⟨_,hne⟩ := he.exists
  exact hne

theorem exists_refinement (F : Filter J) (m : ∀ p j, Mean (Y p j)) [F.NeBot] :
    Nonempty (Refinement F m) := by
  classical
  let Q (p) := {f : ∀ j, Y p j → ℝ //
    (∀ j, Bdd (f j)) ∧ (∀ j y, 0 ≤ f j y) ∧ Tendsto (fun j => m p j (f j)) F (𝓝 0)}
  have qne (p) : Nonempty (Q p) :=
    ⟨fun j => 0, fun j => Bdd.const _, fun j y => le_rfl, by simp⟩
  have qdir (p) : IsDirectedOrder (Q p) := by
    constructor
    rintro ⟨f,b,n,h⟩ ⟨g,c,n',k⟩
    refine ⟨⟨f+g, fun j => (b j).add (c j),
      fun j y => add_nonneg (n j y) (n' j y), ?_⟩,
      fun j y => le_add_of_nonneg_right (n' j y), fun j y => le_add_of_nonneg_left (n j y)⟩
    simpa only [Pi.add_apply,map_add,add_zero] using h.add k
  have qd : IsDirectedOrder (∀ p, Q p) := by
    constructor
    intro x y
    choose z hx hy using fun p => exists_ge_ge (x p) (y p)
    exact ⟨z,hx,hy⟩
  let I := (∀ p, Q p) × J
  let G : Filter I := atTop.curry F
  have : G.NeBot := curry_neBot _ _
  let U := Ultrafilter.of G
  have hu : (U : Filter I) ≤ G := Ultrafilter.of_le _
  have t₁ : Tendsto Prod.fst (U : Filter ((∀ p, Q p) × J)) atTop :=
    tendsto_fst.mono_left (hu.trans curry_le_prod)
  have t₂ : Tendsto Prod.snd (U : Filter ((∀ p, Q p) × J)) F :=
    tendsto_snd.mono_left (hu.trans curry_le_prod)
  let B (p) (i : I) := (i.1 p).val i.2
  have hB (p) : Tendsto (fun i => m p _ (B p i)) U (𝓝 0) := by
    intro s hs
    apply hu
    apply mem_curry_iff.mpr
    exact Eventually.of_forall fun q => (q p).property.2.2 hs
  choose M hM using fun p => barrier U (fun i => m p _) (B p)
    (fun i => (i.1 p).property.1 i.2) (fun i => (i.1 p).property.2.1 i.2) (hB p)
  refine ⟨⟨I,U, Prod.snd, t₂, (fun p => Space U (B p)), (fun z => z.val), M, ?_, hM _⟩⟩
  rintro p ⟨z,c,hc⟩ f b n h
  change Tendsto (fun i => f _ (z i)) U (𝓝 0)
  refine tendsto_order.2 ⟨fun _ hn => Eventually.of_forall fun i => lt_of_lt_of_le hn (n _ _), ?_⟩
  intro ε hε
  obtain ⟨a,ha,hac⟩ : ∃ a : ℝ, 0 < a ∧ c < a * ε := by
    obtain ⟨a,ha⟩ := exists_gt (max 0 (c/ε))
    exact ⟨a,(max_lt_iff.mp ha).1, (div_lt_iff₀ hε).mp (max_lt_iff.mp ha).2⟩
  let g : Q p := ⟨fun j => a • f j, fun j => (b j).smul a,
    fun j y => mul_nonneg ha.le (n j y), by
      simpa only [map_smul,smul_eq_mul,mul_zero] using h.const_mul a⟩
  let q := Function.update (Classical.arbitrary (∀ p, Q p)) p g
  filter_upwards [t₁.eventually (eventually_ge_atTop q), hc] with i hi he
  have hgi := hi p
  rw [show q p = g from Function.update_self ..] at hgi
  exact lt_of_mul_lt_mul_left (((hgi i.2 (z i)).trans he).trans_lt hac) ha.le

end OAI.NumberTheory.Beal.Mean

end
end

/- OAI/NumberTheory/Beal/Mean/Regular.lean -/
section
noncomputable section
namespace OAI.NumberTheory.Beal.Mean
open Filter Topology
variable {X : Type*} [TopologicalSpace X]

def Regular (m : Mean X) :=
  ∀ g : ℝ → X → ℝ, (∀ t, Continuous (g t)) → Antitone g →
    ∀ f : X → ℝ, Bdd f → (∀ x, Tendsto (fun t => g t x) atTop (𝓝 (f x))) →
    Tendsto (fun t => m (g t)) atTop (𝓝 (m f))

variable [CompactSpace X]

theorem bdd_of_continuous {f : X → ℝ} (hf : Continuous f) : Bdd f := by
  obtain ⟨c,hc⟩ := (isCompact_range hf.abs).bddAbove
  exact ⟨c,fun x => hc ⟨x,rfl⟩⟩

theorem exists_regular (m : Mean X) :
    ∃ n : Mean X, n.Regular ∧ ∀ f : X → ℝ, Continuous f → n f = m f := by
  let S : Set (X → ℝ) :=
    {f | Bdd f ∧ ∃ g : ℝ → X → ℝ, (∀ t, Continuous (g t)) ∧ Antitone g ∧
      (∀ x, Tendsto (fun t => g t x) atTop (𝓝 (f x))) ∧ ∀ t, 0 ≤ m (g t)}
  have single (f : X → ℝ) (hf : Continuous f) (h : 0 ≤ m f) : f ∈ S :=
    ⟨bdd_of_continuous hf, fun _ => f, fun _ => hf, antitone_const,
      fun _ => tendsto_const_nhds, fun _ => h⟩
  have addS : ∀ f ∈ S, ∀ g ∈ S, f + g ∈ S := by
    rintro f ⟨b,g,c,a,l,h⟩ f' ⟨b',g',c',a',l',h'⟩
    exact ⟨b.add b', g + g', fun t => (c t).add (c' t), fun _ _ le x => add_le_add (a le x) (a' le x),
      fun x => (l x).add (l' x),
      fun t => by rw [Pi.add_apply,map_add]; exact add_nonneg (h t) (h' t)⟩
  have wit : ∀ f ∈ S, ∀ ε : ℝ, 0 < ε → ∃ x, 0 ≤ f x + ε := by
    rintro f ⟨-,g,c,a,l,h⟩ ε hε
    let A t := {x | -ε ≤ g t x}
    have cl t : IsClosed (A t) := isClosed_le continuous_const (c t)
    have mono {s t} (hst : s ≤ t) : A t ⊆ A s := fun x hx => le_trans hx (a hst x)
    have ne t : (A t).Nonempty := by
      by_contra hempty
      have low := m.le_const (bdd_of_continuous (c t))
        (fun x => le_of_not_ge (fun hx => hempty ⟨x,hx⟩))
      exact (neg_lt_zero.mpr hε).not_ge ((h t).trans low)
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A
      (fun s t => ⟨max s t, mono (le_max_left _ _), mono (le_max_right _ _)⟩)
      ne (fun t => (cl t).isCompact) cl
    exact ⟨x, neg_le_iff_add_nonneg.mp (ge_of_tendsto' (l x) (Set.mem_iInter.mp hx))⟩
  obtain ⟨n,hn⟩ := solve S (single 0 continuous_const (map_zero m).ge)
    (fun _ h _ h' => ⟨_,addS _ h _ h',fun _ => le_rfl⟩) wit (fun _ h => h.1)
  have ge (f : X → ℝ) (c : Continuous f) : m f ≤ n f := by
    have pos := hn _ (single _ (c.sub (continuous_const (y := m f))) (by simp))
    simpa only [map_sub,n.const,sub_nonneg] using pos
  have eq (f : X → ℝ) (c : Continuous f) : n f = m f :=
    le_antisymm (by simpa only [map_neg, neg_le_neg_iff] using ge (-f) c.neg) (ge f c)
  refine ⟨n, ?_, eq⟩
  intro g c a f b l
  have bg t := bdd_of_continuous (c t)
  rw [tendsto_order]
  constructor
  · intro _ h
    refine Eventually.of_forall fun t => h.trans_le (n.mono b (bg t) fun x => ?_)
    exact le_of_tendsto (l x) ((eventually_ge_atTop t).mono fun _ ht => a ht x)
  · intro r hr
    obtain ⟨t,ht⟩ : ∃ t, n (g t) < r := by
      by_contra! h
      have mem : (fun x => f x - r) ∈ S :=
        ⟨b.sub (.const _), fun t x => g t x - r, fun t => (c t).sub continuous_const,
          fun _ _ le x => sub_le_sub_right (a le x) _, fun x => (l x).sub_const r,
          fun t => by rw [m.sub,m.const, ← eq _ (c t)]; exact sub_nonneg.mpr (h t)⟩
      apply hr.not_ge
      simpa only [n.sub,n.const,sub_nonneg] using hn _ mem
    exact (eventually_ge_atTop t).mono fun s hs =>
      lt_of_le_of_lt (n.mono (bg s) (bg t) (a hs)) ht

end OAI.NumberTheory.Beal.Mean

end
end

/- OAI/NumberTheory/Beal/Gauss/Lift.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {A B : Type} [Field A] [Field B]
variable {ν X : Type}

def coeff (P : X → MvPolynomial ν A) (d : ν →₀ ℕ) : X → A :=
  fun x => (P x).coeff d

theorem coeff_zero (d : ν →₀ ℕ) : coeff (0 : X → MvPolynomial ν A) d = 0 := by
  funext x; simp [coeff]

structure Good (a : Arena A B) (p : PriceAt B) : Prop where
  inj {ν : Type} [Finite ν] (w : ν → ℝ) : Function.Injective (a.eval w)
  generic : a.Generic p
  lower {ν X : Type} [Finite ν] [Finite X]
    (w : ν → ℝ) {L : Layout Plane X} {s : Finset Plane} (hs : s.Nonempty)
    (hL : L.supp ⊆ s) {P : X → MvPolynomial ν A} {D : Finset (ν →₀ ℕ)}
    (hD : ∀ x, (P x).support ⊆ D) {d} (hd : coeff P d ≠ 0) :
    p.price.real L (a.emb ∘ coeff P d) - wt d w ≤
      p.price.real L (a.eval w ∘ P) + Flat.width s * Real.log D.card

theorem coeff_mem {P : X → MvPolynomial ν A} {D : Finset (ν →₀ ℕ)}
    (hD : ∀ x, (P x).support ⊆ D) {d} (hd : coeff P d ≠ 0) : d ∈ D := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hd
  exact hD x (MvPolynomial.mem_support_iff.mpr hx)

theorem eval_ne {a : Arena A B} [Finite ν] {w : ν → ℝ}
    (h : Function.Injective (a.eval w))
    {P : X → MvPolynomial ν A} (hP : P ≠ 0) : a.eval w ∘ P ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hP
  exact Function.ne_iff.mpr ⟨x, (map_ne_zero_iff _ h).mpr hx⟩

def Extending (a : Arena A B) : Prop :=
  ∀ f : A → ℝ, ∃ g : B → ℝ,
    ∀ (v : AbsoluteValue A ℝ) (P : PlanePrice v),
      (∀ x, v x ≤ f x) →
      DenseRange (fun x : Aˣ => Real.log (v x)) →
      ∃ p : PriceAt B, Good a p ∧
        (∀ y, p.av y ≤ g y) ∧
        (∀ x, p.av (a.emb x) = v x) ∧
        ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → A),
          p.price.real L (a.emb ∘ T) = P.real L T

end OAI.NumberTheory.Beal.Gauss

end
end
end

/- OAI/NumberTheory/Beal/Gauss/Trial.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss

open OAI.NumberTheory.Transcendence.Arith Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators

structure Trial (A ν X : Type) [Field A] where
  env : Env X
  tap : View Plane X
  S : Type
  idx : S → Type
  [finS : Fintype S]
  [finIdx : ∀ s, Finite (idx s)]
  site : S → Plane
  coeff : ∀ s, idx s → X → MvPolynomial ν A
  sep : ∀ x y, (∀ a, tap.rel a x y) → x = y
  unit : ∀ s, ∃ k, ∀ x, coeff s k x = 1
  integral : ∀ s k x, coeff s k x ∈ intPoly ν A

namespace Trial

instance instNumberTheoryBealGaussTrialfinS : OAI.fieldType (@finS) := @finS
instance instNumberTheoryBealGaussTrialfinIdx : OAI.fieldType (@finIdx) := @finIdx

variable {A B K ν X : Type} [Field A] [Field B] [Field K]
variable (T : Trial A ν X)

instance (s : T.S) : Nonempty (T.idx s) := (T.unit s).nonempty

def scale (g : ℝ) : Trial A ν X :=
  { T with
    site := fun s => g • T.site s
    tap := T.tap.map (g • ·)
    sep := fun x y h => T.sep x y (fun a => h (g • a) a rfl) }

def dim : ℝ := Real.log (Nat.card X) + ∑ s, Real.log (Nat.card (T.idx s))

def Arch [Fintype X] (i : K →+* A)
    (radius : (K →+* ℂ) → ν → ℝ) (M : (K →+* ℂ) → ℝ)
    {J : Type} [Fintype J] (sign : J → ν → Bool) : Prop :=
  ∀ (σ : A →+* ℂ) (z : ν → ℂ),
    (∀ v, ‖z v‖ = Real.exp (radius (σ.comp i) v)) →
    ∃ b : J → X → ℝ,
      (∀ j x (k : ∀ s, T.idx s),
        (∏ s, ‖MvPolynomial.eval₂Hom σ
          (fun v => if sign j v then -z v else z v) (T.coeff s (k s) x)‖) ≤ Real.exp (b j x)) ∧
      (𝔼 j, 𝔼 x, b j x) ≤ M (σ.comp i)

variable [Finite ν] (a : Arena A B) (p : PriceAt B) (w : ν → ℝ) (s : T.S)

def leg : Leg p.lab X :=
  Leg.span _ (fun k x => a.eval w (T.coeff s k x)) (by
    obtain ⟨k,hk⟩ := T.unit s
    apply Submodule.subset_span
    exact ⟨k, funext fun x => by dsimp only; rw [hk, map_one]; rfl⟩)

theorem gen_leg : (T.leg a p w s).Gen (fun k x => a.eval w (T.coeff s k x)) := rfl

end Trial
end OAI.NumberTheory.Beal.Gauss

end
end
end

/- OAI/NumberTheory/Beal/Gauss/Zoom.lean -/
section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Arith Filter Topology

theorem exists_zoom {K A : Type} [Field K] [NumberField K] [Field A]
    {i : K →+* A} (S : PriceSystem i) : Nonempty (Zoom S) := by
  let F : Filter (ℕ × ℕ) := atTop.curry atTop
  have : F.NeBot := Mean.curry_neBot _ _
  let b (x : ℕ × ℕ) := x.1 + 1
  let t (m : ℕ) : ℝ := 1 / (m+1 : ℝ)
  have tp (m) : 0 < t m := by unfold t; positivity
  have tt : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have tt' : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tt, Eventually.of_forall tp⟩
  have tb : Tendsto b F atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_fst.mono_left curry_le_prod)
  have prod : Tendsto (fun x => b x * t x.2) F (𝓝 0) := by
    intro s hs
    apply mem_curry_iff.mpr
    refine Eventually.of_forall fun n => ?_
    have h := tt.const_mul (↑(n+1) : ℝ)
    rw [mul_zero] at h
    exact h hs
  let r (o : Option ℝ) (x : ℕ × ℕ) := o.elim (t x.2) (fun κ => κ / b x)
  obtain ⟨R⟩ := Mean.exists_refinement F
    (fun (p : FinPlace K × Option ℝ) x => S.mean p.1 (r p.2 x))
  let z (v) := Classical.choice (R.mean (v, none)).nonempty
  refine ⟨{
    I := R.I
    U := R.U
    b := b ∘ R.index
    b_pos := fun _ => Nat.succ_pos _
    tendsto_b := tb.comp R.tendsto
    t := fun j => t (R.index j).2
    t_pos := fun _ => tp _
    tendsto_t := prod.comp R.tendsto
    cold := fun v => R.pr (z v)
    calm_cold := ?_
    Z := fun v κ => R.Z (v,some κ)
    pr := fun {v κ} => R.pr (p := (v,some κ))
    mean := fun v κ => R.mean (v,some κ)
    calm := ?_
    fatou := fun {v κ} f hb hn {g} hg h =>
      R.fatou (p := (v,some κ)) f hb hn g hg h
  }⟩
  · intro v f hb hn h
    refine R.calm (z v) (fun x => f (b x) (t x.2))
      (fun x => hb _ (Nat.succ_pos _) _ (tp _))
      (fun x => hn _ (Nat.succ_pos _) _ (tp _)) ?_
    intro s hs
    apply mem_curry_iff.mpr
    exact Eventually.of_forall fun n => ((h _ (Nat.succ_pos n)).comp tt') hs
  · intro v κ y f hb hn h
    exact R.calm (p := (v,some κ)) y (fun x => f (b x))
      (fun x => hb _ (Nat.succ_pos _))
      (fun x => hn _ (Nat.succ_pos _)) (h.comp tb)

end OAI.NumberTheory.Beal.Gauss

end

/- OAI/NumberTheory/Beal/Gauss/Core.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith

variable {A B K : Type} [Field A] [Field B] [Field K] [NumberField K]

def Arch {X : Type} [Fintype X] (i : K →+* A) (T : X → A)
    (M : (K →+* ℂ) → ℝ) :=
  ∀ σ : A →+* ℂ, ∑ x, ‖σ (T x)‖ ≤ Real.exp (M (σ.comp i))

def Dominates (a : Arena A B) (p : PriceAt B) (b : Arena A B) (q : PriceAt B) :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → A},
    (∀ x, IsIntegral ℤ (T x)) →
    q.price.real L (b.emb ∘ T) ≤ p.price.real L (a.emb ∘ T)

open scoped BigOperators

structure Core {i : K →+* A} (S : PriceSystem i) : Prop where
  cold_good : Good S.arena S.cold
  good {v t} (s : S.Ω v t) : Good S.arena (S.lab s)
  dom {v t} (s : S.Ω v t) : Dominates S.arena S.cold S.arena (S.lab s)
  hom {X : Type} [Finite X] (L : Layout Plane X) {T : X → A}
      (h : ∀ x, IsIntegral ℤ (T x)) {g : ℝ} (hg : 0 < g) :
    (S.cold.scale hg).price.real L (S.arena.emb ∘ T) =
    S.cold.price.real L (S.arena.emb ∘ T)
  regular (v t) : ∃ _ : TopologicalSpace (S.Ω v t), CompactSpace (S.Ω v t) ∧
    (S.mean v t).Regular ∧
    ∀ {X : Type} [Finite X] (L : Layout Plane X) (T),
      Continuous (fun s : S.Ω v t => (S.lab s).price.real L T)
  pf {X : Type} [Fintype X] (L : Layout Plane X) {T : X → A}
     (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) {M} (h : Arch i T M)
     (V : Finset (FinPlace K)) {t} (ht : 0 < t) :
    ∑ v ∈ V, v.place.weight * S.mean v t (fun s =>
      S.cold.price.real L (S.arena.emb ∘ T) - (S.lab s).price.real L (S.arena.emb ∘ T)) ≤
      t * 𝔼 σ, M σ

end OAI.NumberTheory.Beal.Gauss

end
end
end

/- OAI/NumberTheory/Beal/Gauss/Arch.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {A K ν X : Type} [Field A] [Field K]
    {i : K →+* A}

private theorem pow_opp (m n : ℕ) (h : m ≠ n) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ m = -(z ^ n) := by
  wlog h' : n < m generalizing m n
  · obtain ⟨z,hz,e⟩ := this n m h.symm ((le_of_not_gt h').lt_of_ne h)
    exact ⟨_,hz,by rw [e, neg_neg]⟩
  have hn : 0 < m - n := by omega
  obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) hn
  refine ⟨z, ?_, ?_⟩
  · apply (pow_left_inj₀ (norm_nonneg z) zero_le_one hn.ne').mp
    rw [← norm_pow, e]; simp
  · rw [← Nat.sub_add_cancel h'.le, pow_add, e, neg_one_mul]

private theorem mon_opp (d e : ν →₀ ℕ) (h : d ≠ e) :
    ∃ g : ν → ℂ, (∀ j, ‖g j‖ = 1) ∧ mon d g = -mon e g := by
  classical
  have : ∃ j, d j ≠ e j := by
    by_contra! hg
    exact h (Finsupp.ext hg)
  obtain ⟨j,hj⟩ := this
  obtain ⟨z,hz,p⟩ := pow_opp _ _ hj
  let g (x : ν) := if x = j then z else 1
  refine ⟨g, fun x => by unfold g; split <;> simp [hz], ?_⟩
  have val (m : ν →₀ ℕ) : mon m g = z ^ m j := by
    rw [mon, Finsupp.prod, Finset.prod_eq_single j]
    · simp [g]
    · intro x _ hx; simp [g, hx]
    · intro h; simp only [Finsupp.mem_support_iff, not_not] at h; simp [h]
  rw [val, val, p]

private theorem cauchy_aux [Fintype X]
    (r : ν → ℝ) (d : ν →₀ ℕ) (s : Finset (ν →₀ ℕ)) (hd : d ∈ s)
    (C : ℝ) (a : (ν →₀ ℕ) → X → ℂ)
    (h : ∀ z : ν → ℂ, (∀ j, ‖z j‖ = Real.exp (r j)) →
      ∑ x, ‖∑ e ∈ s, mon e z * a e x‖ ≤ C) :
    Real.exp (wt d r) * ∑ x, ‖a d x‖ ≤ C := by
  classical
  induction s using Finset.strongInductionOn generalizing a C with
  | _ s ih =>
  by_cases hs : ∃ e ∈ s, e ≠ d
  · obtain ⟨e,he,hed⟩ := hs
    obtain ⟨g,hg,hge⟩ := mon_opp _ _ hed
    let b (m : ν →₀ ℕ) (x : X) := (mon d g + mon m g) * a m x
    have ng : ‖mon d g‖ = 1 := by simp [mon, Finsupp.prod, norm_prod, hg]
    have nb (x) : ‖b d x‖ = 2 * ‖a d x‖ := by
      unfold b; rw [← two_mul, norm_mul, norm_mul, ng]; norm_num
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    rw [mul_left_comm 2, Finset.mul_sum]
    simp_rw [← nb]
    refine ih _ (Finset.erase_ssubset he) (Finset.mem_erase.mpr ⟨hed.symm,hd⟩) _ _ ?_
    intro z hz
    have hz' (j) : ‖(g*z) j‖ = Real.exp (r j) := by simp [hg, hz]
    rw [two_mul]
    apply le_trans _ (add_le_add (h z hz) (h _ hz'))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have calc1 :
        ∑ m ∈ s.erase e, mon m z * b m x =
          mon d g * ∑ m ∈ s, mon m z * a m x + ∑ m ∈ s, mon m (g*z) * a m x := by
      rw [Finset.sum_erase_eq_sub he, show b e x = 0 by simp [b, hge], mul_zero, sub_zero,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [mon_mul]; dsimp only [b]; ring
    rw [calc1]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul, ng, one_mul])
  · push Not at hs
    have : s = {d} := by ext; simp; exact ⟨hs _, by rintro rfl; exact hd⟩
    subst s
    let z : ν → ℂ := fun j => Real.exp (r j)
    have hz (j) : ‖z j‖ = Real.exp (r j) := by simp [z]
    have nz : ‖mon d z‖ = Real.exp (wt d r) := mon_radius (f := normHom) (x := z) hz d
    simpa [norm_mul, nz, Finset.mul_sum] using h z hz

variable [Fintype X]

def anorm (σ : A →+* ℂ) (z : ν → ℂ) (P : X → MvPolynomial ν A) :=
  ∑ x, ‖MvPolynomial.eval₂Hom σ z (P x)‖

theorem anorm_nonneg (σ : A →+* ℂ) (z : ν → ℂ) (P : X → MvPolynomial ν A) :
    0 ≤ anorm σ z P := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem anorm_tpi {J : Type} [Fintype J] [DecidableEq J] (σ : A →+* ℂ)
    (z : ν → ℂ) (P : J → X → MvPolynomial ν A) :
    anorm σ z (tpi P) = ∏ j, anorm σ z (P j) := by
  unfold anorm
  rw [Fintype.prod_sum]
  simp [tpi, norm_prod]

theorem anorm_tpow (σ : A →+* ℂ) (z : ν → ℂ) (P : X → MvPolynomial ν A) (n : ℕ) :
    anorm σ z (tpow P n) = anorm σ z P ^ n := by
  simp [tpow, anorm_tpi]

def PolyArch (i : K →+* A) (P : X → MvPolynomial ν A)
    (r : (K →+* ℂ) → ν → ℝ) (M : (K →+* ℂ) → ℝ) :=
  ∀ σ z, (∀ j, ‖z j‖ = Real.exp (r (σ.comp i) j)) →
    anorm σ z P ≤ Real.exp (M (σ.comp i))

variable {P : X → MvPolynomial ν A} {r : (K →+* ℂ) → ν → ℝ} {M : (K →+* ℂ) → ℝ}

theorem PolyArch.pow (h : PolyArch i P r M) (n : ℕ) :
    PolyArch i (tpow P n) r (fun σ => n * M σ) := by
  intro σ z hz
  rw [anorm_tpow, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (anorm_nonneg ..) (h σ z hz) n

theorem PolyArch.cauchy (h : PolyArch i P r M) (d : ν →₀ ℕ) :
    Arch i (coeff P d) (fun σ => M σ - wt d (r σ)) := by
  classical
  intro σ
  rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _)]
  let s := insert d (Finset.univ.biUnion fun x => (P x).support)
  have hs (x) : (P x).support ⊆ s := fun _ hx => Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hx⟩)
  apply cauchy_aux _ d s (Finset.mem_insert_self ..) _ (fun e x => σ (coeff P e x))
  intro z hz
  apply le_trans _ (h σ z hz)
  refine Finset.sum_le_sum fun x _ => le_of_eq ?_
  rw [expand (hs x), ← Finset.sum_attach s]
  rfl

end OAI.NumberTheory.Beal.Gauss

end
end
end

/- OAI/NumberTheory/Beal/Gauss/Descent.lean -/
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Tensor
open scoped BigOperators

variable {A K E X : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]

private theorem down [Finite X] (i : K →+* A) (T : X → A) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E)
      (j : K →+* E) (k : E →+* A) (U : X → E), i = k.comp j ∧ T = k ∘ U := by
  let := i.toAlgebra
  let E := IntermediateField.adjoin K (Set.range T)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    (fun y _ => (Algebra.IsIntegral.isIntegral (R := ℚ) y).tower_top)
  exact ⟨E, inferInstance, NumberField.of_module_finite K _, algebraMap _ _,
    E.val.toRingHom, fun x => ⟨T x, IntermediateField.subset_adjoin _ _ ⟨x,rfl⟩⟩, rfl,rfl⟩

theorem finite_conjugates (a : A) :
    (Set.range (fun σ : A →+* ℂ => σ a)).Finite := by
  obtain ⟨F,_,_,_,k,U,_,h⟩ := down (algebraMap ℚ A) (fun _ : Unit => a)
  apply (Set.finite_range (fun σ : F →+* ℂ => σ (U ()))).subset
  rintro _ ⟨σ,rfl⟩
  exact ⟨σ.comp k, congrArg σ (congrFun h ()).symm⟩

omit [NumberField K] in
theorem exists_arch (i : K →+* A) [Fintype X] (T : X → A) : ∃ M, Arch i T M := by
  choose b hb using fun x => ((finite_conjugates (T x)).image (‖·‖)).bddAbove
  exact ⟨fun _ => ∑ x, b x, fun σ => le_trans (Finset.sum_le_sum fun x _ =>
    hb x ⟨_,⟨σ,rfl⟩,rfl⟩) (Real.add_one_le_exp _ |>.trans' (le_add_of_nonneg_right zero_le_one))⟩

private theorem expect_infinite (f : InfinitePlace K → ℝ) :
    (𝔼 σ, f (.mk σ)) = ∑ v, (Place.inf v).weight * f v := by
  classical
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Embeddings.card,
    ← Finset.sum_fiberwise' _ InfinitePlace.mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  exact mul_div_right_comm _ _ _

variable [Fintype X]

private theorem arch_le (j : K →+* E) (k : E →+* A) {U : X → E} (hn : U ≠ 0)
    {M} (h : Arch (k.comp j) (k ∘ U) M) :
    Price.arch U ≤ 𝔼 σ, M σ := by
  rw [Price.arch, ← expect_infinite (fun v => Real.log (Price.archEu v U)), ← Emb.expect_comp j]
  refine Finset.expect_le_expect fun τ _ => ?_
  rw [Real.log_le_iff_le_exp (Price.archEu_pos _ hn)]
  obtain ⟨σ,rfl⟩ := Emb.exists_comp_eq k τ
  refine le_trans ?_ (h σ)
  rw [Price.archEu,finsum_eq_sum_of_fintype]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun y => ‖σ ((k ∘ U) y)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ x)) (norm_nonneg (σ (k (U x))))

private lemma weight_above (i : K →+* E) (v : FinPlace K) :
    ∑ w : FinPlace.Above i v, w.val.place.weight = v.place.weight := by
  rw [← Place.sum_weight_above i v.place, ← (FinPlace.aboveEquiv i v).sum_comp]
  rfl

theorem descend {H : ColdPrice A} (pf : H.ProductFormula)
    (i : K →+* A) (L : Layout Plane X) {T : X → A}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) {M} (h : Arch i T M)
    (V : Finset (FinPlace K)) {t} (ht : 0 < t) :
    ∃ p : ∀ v, H.Sample i t v,
      ∑ v ∈ V, v.place.weight * (H.real L T - (p v).price.real L T) ≤ t * 𝔼 σ, M σ := by
  classical
  obtain ⟨E,_,_,j,k,U,rfl,rfl⟩ := down i T
  have inj : Function.Injective
      (fun z : (Σ v : V, FinPlace.Above j v) => z.2.val) := by
    rintro ⟨v,w⟩ ⟨v',w'⟩ (e : w.val = w'.val)
    have ev : v = v' := Subtype.ext (by rw [← w.property, ← w'.property, e])
    subst v'
    cases Subtype.ext e
    rfl
  have hun : U ≠ 0 := by rintro rfl; exact hn (funext fun _ => map_zero k)
  have hui (x) := (isIntegral_algHom_iff k.toIntAlgHom k.injective (x := U x)).mp (hi x)
  obtain ⟨P,hP⟩ := ColdPrice.ProductFormulaAt.query (pf k) L hun hui inj ht
  rw [Fintype.sum_sigma] at hP
  choose w hw using fun v : V => Finite.exists_max (fun w =>
    (P ⟨v,w⟩).price.real L (k ∘ U))
  let q (v : V) : H.Sample (k.comp j) t v :=
    ⟨(P ⟨v,w v⟩).av, (P ⟨v,w v⟩).price,
      fun x => ((P ⟨v,w v⟩).av_map (j x)).trans (by
        change (w v).val.abv (j x) ^ t = _
        rw [← FinPlace.abv_comap, (w v).property]),
      (P ⟨v,w v⟩).upper⟩
  let p v : H.Sample (k.comp j) t v :=
    if hv : v ∈ V then q ⟨v,hv⟩ else (ColdPrice.ProductFormulaAt.sample_nonempty (pf _) ht v).some
  refine ⟨p, le_trans ?_ (mul_le_mul_of_nonneg_left (arch_le _ _ hun h) ht.le)⟩
  rw [← sub_nonneg, sub_eq_add_neg, add_comm, ← Finset.sum_attach, ← Finset.sum_neg_distrib]
  refine hP.trans (add_le_add (Finset.sum_le_sum fun v _ => ?_) le_rfl)
  rw [← mul_neg, neg_sub, ← weight_above j v, Finset.sum_mul,
    show p v.val = q v from dite_eq_left v.property]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (sub_le_sub (hw v z) le_rfl) z.val.place.weight_pos.le

end OAI.NumberTheory.Beal.Gauss

end
end

/- OAI/NumberTheory/Beal/Gauss/Valid.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Arith Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators

variable {K A B : Type} [Field K] [NumberField K] [Field A] [Field B] {i : K →+* A}
variable {ν X : Type} [Finite ν] [Finite X]

namespace Trial

variable (T : Trial A ν X) (a : Arena A B) (p : PriceAt B) (w : ν → ℝ)

def body : Body p.lab X :=
  Body.view p.lab T.tap + ∑ s, (T.leg a p w s).atSite (T.site s)

theorem body_sep : (T.body a p w).Sep :=
  (Body.sep_view (V := T.tap) (fun _ _ => T.sep _ _)).add_right _

def price : ℝ := (T.body a p w).cost T.env

end Trial

namespace PriceSystem

def coldPrice (S : PriceSystem i) (T : Trial A ν X) (w : ν → ℝ) :=
  T.price S.arena S.cold w

def loss (S : PriceSystem i) (T : Trial A ν X) (w : ν → ℝ) {v t} (s : S.Ω v t) :=
  S.coldPrice T w - T.price S.arena (S.lab s) w

structure Valid (S : PriceSystem i) : Prop where
  hom {ν X : Type} [Finite ν] [Finite X] [Nonempty X]
      (T : Trial A ν X) (w : ν → ℝ) {g : ℝ} (hg : 0 < g) :
    S.coldPrice (T.scale g) (g • w) = g * S.coldPrice T w
  nonneg {ν X : Type} [Finite ν] [Finite X] [Nonempty X]
      (T : Trial A ν X) (w) {v t} (ht : 0 < t) (s : S.Ω v t) :
    0 ≤ S.loss T w s
  bdd {ν X : Type} [Finite ν] [Finite X] [Nonempty X]
      (T : Trial A ν X) (w) (v) {t} (ht : 0 < t) :
    Mean.Bdd (S.loss T w : S.Ω v t → ℝ)
  bound {ν X : Type} [Finite ν] [Finite X] [Nonempty X] (T : Trial A ν X) (v) :
    ∃ C : ℝ, ∀ w, ∀ t, 0 < t → S.mean v t (S.loss T w) ≤ t * C
  pf {ν X : Type} [Finite ν] [Fintype X] [Nonempty X]
      (T : Trial A ν X) (w : ν → ℝ) (V : Finset (FinPlace K))
      {t} (ht : 0 < t)
      (M : (K →+* ℂ) → ℝ) (w₁ w₂ : (K →+* ℂ) → ν → ℝ)
      (q : ℝ) (hq : 0 ≤ q)
      {J : Type} [Fintype J] [Nonempty J] (sign : J → ν → Bool)
      (h : T.Arch i
        (fun σ j => (w₁ σ j - w j + q * (w₂ σ j - w j)) / t) M sign) :
    ∑ v ∈ V, v.place.weight * S.mean v t (S.loss T w) ≤
      𝔼 σ, (t * (M σ + T.dim)
        + (S.coldPrice T (w₁ σ) - S.coldPrice T w)
        + q * (S.coldPrice T (w₂ σ) - S.coldPrice T w))

end PriceSystem

def Existence : Prop :=
  ∀ {K A : Type} [Field K] [NumberField K]
    [Field A] [CharZero A] [IsAlgClosed A] [Algebra.IsAlgebraic ℚ A] (i : K →+* A),
    ∃ S : PriceSystem i, S.Valid

end OAI.NumberTheory.Beal.Gauss

end
end
end

/- OAI/NumberTheory/Beal/Gauss/Calm.lean -/
section
section

namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Arith Filter Topology

variable {K A : Type} [Field K] [NumberField K] [Field A] {i : K →+* A}
variable {S : PriceSystem i}

namespace PriceSystem.Valid

variable {ν X : Type} [Finite ν] [Finite X] [Nonempty X]
variable (h : S.Valid)
include h

theorem dominated (T : Trial A ν X) (w : ν → ℝ) {v t} (ht : 0 < t) (s : S.Ω v t) :
    T.price S.arena (S.lab s) w ≤ S.coldPrice T w :=
  sub_nonneg.mp (h.nonneg T w ht s)

theorem mean_tendsto {D : Type*} {l : Filter D}
    (T : Trial A ν X) (v : FinPlace K) (w : D → ν → ℝ)
    {t : D → ℝ} (ht : Tendsto t l (𝓝[>] 0)) :
    Tendsto (fun d => S.mean v (t d) (S.loss T (w d))) l (𝓝 0) := by
  obtain ⟨c,hc⟩ := h.bound T v
  obtain ⟨ht,hpos⟩ := tendsto_nhdsWithin_iff.mp ht
  have hub := ht.mul_const c
  rw [zero_mul] at hub
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
  · filter_upwards [hpos] with d hd
    exact (S.mean v _).nonneg (h.bdd T _ _ hd) (h.nonneg T _ hd)
  · exact hpos.mono fun d hd => hc _ _ hd

end PriceSystem.Valid

namespace Zoom

variable (Q : Zoom S)

theorem loss_cold (h : S.Valid) (v : FinPlace K)
    {ν X : ℕ → Type} [∀ n, Finite (ν n)] [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
    (T : ∀ n, Trial A (ν n) (X n)) (w : ∀ n, ν n → ℝ) :
    Tendsto (fun j => S.loss (T (Q.b j)) (w (Q.b j)) (Q.cold v j)) Q.U (𝓝 0) :=
  Q.calm_cold (v := v) (fun n _ => S.loss (T n) (w n))
    (fun _ _ _ ht => h.bdd _ _ _ ht) (fun _ _ _ ht => h.nonneg _ _ ht)
    (fun n _ => h.mean_tendsto _ _ (fun _ => w n) tendsto_id)

theorem loss_thermal (h : S.Valid)
    {ν X : Type} [Finite ν] [Finite X] [Nonempty X]
    {v : FinPlace K} {κ : ℝ} (hκ : 0 < κ) (z : Q.Z v κ)
    (T : Trial A ν X) (w : ℕ → ν → ℝ) :
    Tendsto (fun j => S.loss T (w (Q.b j)) (Q.pr z j)) Q.U (𝓝 0) := by
  have hp (n : ℕ) (hn : 0 < n) : 0 < κ / n := by positivity
  apply Q.calm z (fun n => S.loss T (w n))
    (fun n hn => h.bdd T _ _ (hp n hn)) (fun n hn => h.nonneg T _ (hp n hn))
  apply h.mean_tendsto
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat _,
    (eventually_gt_atTop 0).mono hp⟩

end Zoom
end OAI.NumberTheory.Beal.Gauss

end
end

/- OAI/NumberTheory/Beal/Gauss/Scale.lean -/
section
section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Tensor Cone OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology

variable {A B ν X : Type} [Field A] [Field B]

def MatchBody {p q : PriceAt B} (b : Body p.lab X) (c : Body q.lab X) : Prop :=
  ∃ t : Fam B X, b.Gen t ∧ c.Gen t

namespace MatchBody

variable {p q : PriceAt B}

theorem add {b b' : Body p.lab X} {c c' : Body q.lab X} :
    MatchBody b c → MatchBody b' c' → MatchBody (b+b') (c+c') := by
  rintro ⟨t,h,k⟩ ⟨t',h',k'⟩
  exact ⟨_,h.add h',k.add k'⟩

theorem sum {J : Type*} {b : J → Body p.lab X} {c : J → Body q.lab X}
    (s : Finset J) (h : ∀ j ∈ s, MatchBody (b j) (c j)) :
    MatchBody (∑ j ∈ s, b j) (∑ j ∈ s, c j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨_,Body.zero_gen,Body.zero_gen⟩
  | insert j s hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn]
    exact (h j (by simp)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem leg {J : Type} [Finite J] {m : Leg p.lab X} {n : Leg q.lab X}
    {f : J → X → B} (hm : m.Gen f) (hn : n.Gen f) (a : Plane) :
    MatchBody (m.atSite a) (n.atSite a) :=
  ⟨_,hm.atSite a,hn.atSite a⟩

variable [Finite X]

theorem view (V : View Plane X) : MatchBody (Body.view p.lab V) (Body.view q.lab V) :=
  ⟨_,Body.view_gen _ _,Body.view_gen _ _⟩

variable [Costs] {g : ℝ} {hg : 0 < g}

theorem ord_scale {b : Body (p.scale hg).lab X} {c : Body p.lab X}
    (h : MatchBody b c) : b.ord = g⁻¹ * (c.map (g • ·)).ord := by
  obtain ⟨t,h,k⟩ := h
  rw [Costs.ord_eq h, Costs.ord_eq (k.map _)]
  exact PriceAt.scale_real _ _ _ _

theorem cost_scale [Nonempty X] {b : Body (p.scale hg).lab X} {c : Body p.lab X}
    (h : MatchBody b c) (hb : b.Sep) (hc : c.Sep) (E : Env X) :
    b.cost E = g⁻¹ * (c.map (g • ·)).cost E := by
  obtain ⟨R,rfl⟩ := E.rows_exists
  have ht : Tendsto (fun r => g*r) atTop atTop := tendsto_id.const_mul_atTop hg
  refine tendsto_nhds_unique (Costs.tendsto_cost R hb) ?_
  refine (((Costs.tendsto_cost R (hc.map _)).comp ht).const_mul g⁻¹).congr (fun r => ?_)
  have h' : MatchBody (b.backed R r) (c.backed R r) := h.add (view _)
  have e : (R.backs r).map (g • ·) = R.backs (g*r) := by
    simp only [Rows.backs, View.map_map, Function.comp_def, smul_smul]
  dsimp only [Function.comp_apply]
  rw [h'.ord_scale]
  simp only [Body.backed, Body.add_map, Body.map_view, e]
  rw [mul_sub, mul_assoc g r, inv_mul_cancel_left₀ hg.ne']

end MatchBody

variable [Costs] [Finite X] [Nonempty X]

theorem view_scale (p : PriceAt B) {g : ℝ} (hg : 0 < g)
    (V : View Plane X) (hV : V.Separates) (E : Env X) :
    (Body.view (p.scale hg).lab V).cost E =
      g⁻¹ * (Body.view p.lab (V.map (g • ·))).cost E := by
  rw [← Body.map_view]
  exact (MatchBody.view V).cost_scale (Body.sep_view hV) (Body.sep_view hV) _

theorem Trial.price_scale [Finite ν]
    (T : Trial A ν X) (a : Arena A B) (p : PriceAt B) (w : ν → ℝ)
    {g : ℝ} (hg : 0 < g) :
    T.price (a.scale g) (p.scale hg) w = g⁻¹ * (T.scale g).price a p (g • w) := by
  have h : MatchBody (T.body (a.scale g) (p.scale hg) w) (T.body a p (g • w)) := by
    unfold body
    refine (MatchBody.view T.tap).add (MatchBody.sum _ fun s _ => ?_)
    exact MatchBody.leg (T.gen_leg _ _ _ _) (T.gen_leg _ _ _ _) _
  have e : (T.body a p (g • w)).map (g • ·) = (T.scale g).body a p (g • w) := by
    simp only [body, Body.add_map, Body.sum_map, Body.map_view, Leg.map_atSite]; rfl
  rw [Trial.price, h.cost_scale (T.body_sep ..) (T.body_sep ..), e]
  rfl

end OAI.NumberTheory.Beal.Gauss

end
end

/- OAI/NumberTheory/Beal/Gauss/Mirror.lean -/
section
section
namespace OAI.NumberTheory.Beal.Gauss
open Cone Body OAI.NumberTheory.ExtendedRiemannHypothesis

variable {X : Type} [Finite X]

theorem slide_view (L : PriceModel) (V : View Plane X)
    (f g : Plane → Plane) (t : ℝ) :
    Slide t (view L (V.map f)) (view L (V.map g))
      (view L (V.map (fun x => (1-t) • f x + t • g x))) := by
  let := V.finite_supp.fintype
  have dec : V = .join (fun a : V.supp => .copy a.val (fun x => V.encode x a)) := by
    apply View.ext; intro a x y
    rw [View.rel_join]
    constructor
    · rintro h ⟨b,_⟩ he
      change a = b at he
      subst b
      exact (V.rel_layout_encode _ _ _).mpr h
    · intro h
      by_cases ha : a ∈ V.supp
      · exact (V.rel_layout_encode _ _ _).mp (h ⟨a,ha⟩ rfl)
      · exact V.rel_of_notMem ha x y
  rw [dec]
  simp only [View.map_join, view_join, View.map_copy]
  exact slide_sum _ fun _ _ => slide_tap ..

variable {A B ν : Type} [Field A] [Field B] [Finite ν] [Costs] [Nonempty X]
variable (T : Trial A ν X) (a : Arena A B) (p : PriceAt B) (w : ν → ℝ)

theorem Trial.view_le_price :
    (view p.lab T.tap).cost T.env ≤ T.price a p w :=
  Costs.cost_mono _ (sep_view (fun _ _ => T.sep _ _)) (T.body_sep ..) (Body.le_add ..)

theorem Trial.mirror :
    - (T.scale (-1)).price a p w ≤ T.price a p w := by
  have sl := slide_view p.lab T.tap id ((-1:ℝ) • ·) (1/2)
  have mid : T.tap.map (fun _ => (0 : Plane)) = .copy 0 id := by
    apply View.ext; intro z x y
    rw [View.rel_map, View.rel_copy]
    exact ⟨fun h hz => T.sep _ _ (fun c => h c hz.symm),
      fun h c hz => by rw [show x = y from h hz.symm]; exact T.tap.refl _ _⟩
  rw [View.map_id, show (fun z : Plane => ((1:ℝ)-1/2) • id z + (1/2:ℝ) • ((-1:ℝ) • z)) =
    fun _ => 0 from funext fun _ => by norm_num, mid] at sl
  change Slide _ _ (view _ (T.scale (-1)).tap) (Body.tap _ _ _) at sl
  have h := Costs.cost_slide T.env sl (by constructor <;> norm_num)
    (sep_view (fun _ _ => T.sep _ _))
    (sep_view (fun _ _ => (T.scale (-1)).sep _ _)) (sep_tap _)
  rw [Costs.cost_tap_zero] at h
  refine (neg_le_neg ((T.scale (-1)).view_le_price a p w)).trans
    (le_trans ?_ (T.view_le_price a p w))
  rw [show (T.scale (-1)).env = T.env from rfl]
  linarith only [h]

end OAI.NumberTheory.Beal.Gauss

end
end
