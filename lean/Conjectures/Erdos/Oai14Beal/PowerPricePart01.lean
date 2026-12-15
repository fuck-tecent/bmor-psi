import Conjectures.Erdos.Oai14Beal.ConePart01
import Conjectures.Erdos.Oai14Beal.ConePart02
import Conjectures.Erdos.Oai14Beal.DegreePart02
import Conjectures.Erdos.Oai14Beal.GaussPart01
import Conjectures.Erdos.Oai14Beal.OtherPart01
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart06
import Conjectures.Erdos.Oai14Beal.Projection
import Conjectures.Erdos.Oai14Beal.TranscendencePart01
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceView
import Mathlib.Tactic.LinearCombination

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/PowerPrice/Penalty.lean -/
section
section
noncomputable section

open Real Finset
open scoped BigOperators

namespace OAI.NumberTheory.Beal.PowerPrice

open OAI.Combinatorics

def pen (r b : ℝ) (k : ℕ) : ℝ :=
  k * (max 0 (log k - log (b*r) - 1)) / (2*b)

@[simp] lemma pen_zero (r b : ℝ) : pen r b 0 = 0 := by
  simp [pen]

lemma pen_mono (r : ℝ) {b : ℝ} (hb : 0 < b) : Monotone (pen r b) := by
  intro k l h
  unfold pen
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases hk : k = 0
  · rw [hk, Nat.cast_zero, zero_mul]; positivity
  have hk' : 0 < k := k.pos_of_ne_zero hk
  gcongr

private lemma tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * (log y - log x + 1) ≤ y := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact hy.le
  rw [← log_div hy.ne' h.ne', mul_comm, ← le_div_iff₀ h, ← le_sub_iff_add_le]
  exact log_le_sub_one_of_pos (by positivity)

lemma pow_le {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    exp (-b * pen r b k) * z^k ≤ exp (b*r/2 * z^2) := by
  by_cases hk : k = 0
  · rw [hk, pen_zero, mul_zero, exp_zero, pow_zero, mul_one]
    exact one_le_exp (by positivity)
  rcases hz.eq_or_lt with h | h
  · rw [← h, zero_pow hk, mul_zero]
    positivity
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_pow, log_exp]
  have t := tangent (Nat.cast_nonneg (α := ℝ) k) (show 0 < b*r*z^2 by positivity)
  rw [log_mul (by positivity) (by positivity), log_pow] at t
  push_cast at t
  have l : (k : ℝ) * (log k - log (b*r) - 1) ≤ pen r b k * (2*b) := by
    rw [pen, div_mul_cancel₀ _ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)
  linear_combination t / 2 + l / 2

def G (r : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 / 2 * (log (p.2 + p.1) - log r - eulerMascheroniConstant) + r / 2

lemma G_continuousAt (r : ℝ) {m : ℝ} (hm : 0 < m) :
    ContinuousAt (G r) (0,m) := by
  unfold G
  fun_prop (disch := simp; positivity)

lemma G_limit {m : ℝ} (hm : 0 < m) (α : ℝ) :
    G (m * exp (-2*α)) (0,m) =
      m * (α - eulerMascheroniConstant/2 + exp (-2*α)/2) := by
  simp only [G, add_zero]
  rw [log_mul hm.ne' (by positivity), log_exp]
  ring

private lemma pen_le {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (k : ℕ) :
    pen r b k ≤ ((k : ℝ) * log k - k * (log (b*r) + 1) + b*r) / (2*b) := by
  rw [pen]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_max_of_nonneg _ _ (by positivity)]
  apply max_le
  · linear_combination tangent (Nat.cast_nonneg (α := ℝ) k) (show 0 < b*r by positivity)
  · linear_combination mul_nonneg hb.le hr.le

lemma expect_pen_le {r b : ℝ} (hr : 0 < r) (hb : 0 < b) {n : ℕ} (d : ℕ) (i : Fin n) :
    𝔼 k : WeakComposition n d, pen r b (k.val i) ≤ G r (1/b, d/n/b) := by
  have : NeZero n := ⟨i.pos.ne'⟩
  refine (expect_le_expect fun k _ => pen_le hr hb (k.val i)).trans ?_
  rw [← expect_div, expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
    ← expect_mul _ _ (log (b*r)+1), WeakComposition.expect_val]
  simp only [G]
  rw [← add_div, log_div (by positivity) hb.ne', log_mul hb.ne' hr.ne']
  linear_combination WeakComposition.expect_mul_log_le d i / (2*b) + r/2 * mul_inv_cancel₀ hb.ne'

end OAI.NumberTheory.Beal.PowerPrice

end
end
end

/- OAI/NumberTheory/Beal/PowerPrice/PowerSensors.lean -/
section
section
noncomputable section

open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.ExtendedRiemannHypothesis

namespace OAI.NumberTheory.Beal.PowerPrice

structure Rig (A X : Type) [Field A] {S : Type} (ι : S → Type) where
  env : Env X
  tap : View Plane X
  top : S → ℝ
  coeff : ∀ s, ι s → X → A
  tap_zero : tap.Has 0 id
  integral : ∀ s i x, IsIntegral ℤ (coeff s i x)

namespace Rig

variable {A X S : Type} [Field A] {ι : S → Type} (R : Rig A X ι)

lemma separates : R.tap.Separates :=
  fun _ _ h => R.tap_zero (h 0)

def Typed (I : S → Sector) : Prop :=
  ∀ s i, R.env.Typed (I s) (R.coeff s i)

def scale (g : ℝ) : Rig A X ι :=
  { R with
    tap := R.tap.map (g • ·)
    top := fun s => g * R.top s
    tap_zero := fun _ _ h => R.tap_zero (h 0 (smul_zero g)) }

variable [∀ s, Fintype (ι s)] {B C : Type} [CommRing B] [CommRing C]

def signal (e : A →+* B) (z : ∀ s, ι s → B) (s : S) (x : X) : B :=
  ∑ i, z s i * e (R.coeff s i x)

lemma map_signal (e : A →+* B) (z : ∀ s, ι s → B) (s : S) (x : X) (f : B →+* C) :
    f (R.signal e z s x) = R.signal (f.comp e) (fun t i => f (z t i)) s x := by
  simp [signal]

lemma signal_typed {I : S → Sector} (h : R.Typed I)
    (e : A →+* B) (z : ∀ s, ι s → B) (s : S) :
    R.env.Typed (I s) (R.signal e z s) := by
  intro x x' hr
  simp only [signal, h s _ hr]

end Rig
end OAI.NumberTheory.Beal.PowerPrice

end
end
end

/- OAI/NumberTheory/Beal/ScaledModel.lean -/
section
section
noncomputable section

open NumberField OAI.NumberTheory.Transcendence.Arith Filter Topology

namespace OAI.NumberTheory.Beal

variable {K : Type} [Field K] [NumberField K]

structure ScaledModel (v : FinPlace K) (κ : ℝ) where

  B : Type
  [field : Field B]
  [charZero : CharZero B]
  emb : K →+* B
  I : Type

  u : Ultrafilter I
  lab : I → LocalModel B v.resPrime
  b : I → ℝ
  b_pos : ∀ i, 0 < b i
  t : I → ℝ
  t_pos : ∀ i, 0 < t i
  tendsto_b : Tendsto b u atTop
  tendsto_bt : Tendsto (fun i => b i * t i) u (𝓝 κ)
  bt_eq (hκ : 0 < κ) (i : I) : b i * t i = κ
  av_emb (i : I) (x : K) : (lab i).av (emb x) = v.abv x ^ t i
  emb_mem (x : 𝓞 K) (i : I) (j : LocalModel.ι B) : emb x ∈ (lab i).S j

instance instNumberTheoryBealScaledModelScaledModelfield : OAI.fieldType (@ScaledModel.field) := @ScaledModel.field
instance instNumberTheoryBealScaledModelScaledModelcharZero : OAI.fieldType (@ScaledModel.charZero) := @ScaledModel.charZero

namespace ScaledModel

variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

include L in
theorem nonneg : 0 ≤ κ :=
  ge_of_tendsto' L.tendsto_bt fun i => (mul_pos (L.b_pos i) (L.t_pos i)).le

theorem tendsto_t : Tendsto L.t L.u (𝓝 0) :=
  (L.tendsto_bt.div_atTop L.tendsto_b).congr fun i =>
    mul_div_cancel_left₀ _ (L.b_pos i).ne'

abbrev ι := L.I × LocalModel.ι L.B

abbrev U : Ultrafilter L.ι := tensor L.u (LocalModel.U L.B)

theorem eventually_iff {P : L.ι → Prop} :
    (∀ᶠ j in L.U, P j) ↔ ∀ᶠ i in L.u, ∀ᶠ k in LocalModel.U L.B, P (i,k) := Iff.rfl

theorem eventually_fst {P : L.I → Prop} :
    (∀ᶠ j in L.U.toFilter, P j.1) ↔ (∀ᶠ i in L.u, P i) := by
  rw [L.eventually_iff]
  simp

theorem tendsto_fst : Tendsto Prod.fst L.U.toFilter L.u.toFilter :=
  fun _ => L.eventually_fst.mpr

instance countablyIncomplete : Fact (¬ CountableInterFilter L.U.toFilter) :=
  ⟨(OAI.SetTheory.not_countableInterFilter_iff_exists_tendsto_atTop L.U).mpr
    ⟨_, tendsto_nat_floor_atTop.comp (L.tendsto_b.comp L.tendsto_fst)⟩⟩

theorem map_fst : Filter.map Prod.fst L.U.toFilter = L.u.toFilter :=
  Filter.ext fun _ => L.eventually_fst

variable (j : L.ι)

abbrev R := (L.lab j.1).R j.2

abbrev red : L.B → L.R j := (L.lab j.1).red j.2

def glob : 𝓞 K →+* L.R j :=
  ((L.lab j.1).π j.2).comp <|
    (L.emb.comp (algebraMap _ _)).codRestrict _ fun x => L.emb_mem x _ _

@[simp] theorem red_emb (x : 𝓞 K) : L.red j (L.emb x) = L.glob j x :=
  (L.lab _).red_of_mem (L.emb_mem x _ _)

end ScaledModel
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/ScaledModel/Construction.lean -/
section
section
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Topology
open scoped Classical

namespace OAI.NumberTheory.Beal.ScaledModel
open Cone

variable {K : Type} [Field K] [NumberField K]
variable (v : FinPlace K) (κ : ℝ)
variable {B : Type} [Field B] [CharZero B]
variable (emb : K →+* B)

open RingOfIntegers

def makeBase : Finset B :=
  Finset.univ.image fun i => emb (basis K i)

variable (hq : Nonempty (AlgebraicClosure ℚ →+* B))

theorem make_mem (P : PriceAt B) (hp : P.av v.resPrime.val < 1)
    (x : 𝓞 K) (j : LocalModel.ι B) :
    emb x ∈ (LocalModel.make v.resPrime P hp hq (makeBase emb)).S j := by
  let e := emb.comp (algebraMap (𝓞 K) K)
  change e x ∈ _
  rw [← (basis K).sum_repr x, map_sum]
  apply Subring.sum_mem
  intro i hi
  rw [map_zsmul]
  apply Subring.zsmul_mem
  apply LocalModel.mem_make
  · exact Finset.mem_image.mpr ⟨_, hi, rfl⟩
  · exact LocalModel.mem_O_of_isIntegral _ (IsIntegral.map e.toIntAlgHom (RingOfIntegers.isIntegral _))

def ofPrices {I : Type} (u : Ultrafilter I)
    (P : I → PriceAt B) (b t : I → ℝ)
    (b_pos : ∀ i, 0 < b i) (t_pos : ∀ i, 0 < t i)
    (tendsto_b : Tendsto b u atTop)
    (tendsto_bt : Tendsto (fun i => b i * t i) u (𝓝 κ))
    (bt_eq : 0 < κ → ∀ i, b i * t i = κ)
    (av_emb : ∀ i x, (P i).av (emb x) = v.abv x ^ t i) : ScaledModel v κ where
  B := B
  emb := emb
  I := I
  u := u
  lab i := LocalModel.make _ (P i) (by
    rw [← map_natCast emb, av_emb]
    exact Real.rpow_lt_one (v.abv.nonneg _) v.abv_resPrime_lt_one (t_pos i))
    hq (makeBase emb)
  b := b
  t := t
  b_pos := b_pos
  t_pos := t_pos
  tendsto_b := tendsto_b
  tendsto_bt := tendsto_bt
  bt_eq := bt_eq
  av_emb := av_emb
  emb_mem x i j := make_mem _ _ _ _ _ x j

end OAI.NumberTheory.Beal.ScaledModel

end
end
end

/- OAI/NumberTheory/Beal/ScaledModel/Padic.lean -/
section
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith Filter

namespace OAI.NumberTheory.Beal.ScaledModel

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}

namespace CPLift

variable {p : ℕ} [Fact p.Prime] {F : Type}

section

variable [NormedField F] [IsAlgClosed F] [CompleteSpace F]
variable (w : PPlace K p) (e : K →+* F) (he : ∀ x, ‖e x‖ = w.place.abv x)
include he

lemma algCl :
    ∃ f : PadicAlgCl p →+* F, (∀ x, ‖f x‖ = ‖x‖) ∧ ∀ x, f (w.embedding x) = e x := by
  let i := w.extension w.embedding w.ofHom_embedding
  let := i.toRingHom.toAlgebra
  let g := w.place.extend e he
  let := g.toAlgebra
  have : IsScalarTower ℚ_[p] w.place.Completion (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  have : Algebra.IsAlgebraic w.place.Completion (PadicAlgCl p) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _
  let f : PadicAlgCl p →ₐ[w.place.Completion] F := IsAlgClosed.lift
  have heq (x) : f (i x) = g x := f.commutes x
  refine ⟨f.toRingHom, fun x => ?_, fun x => ?_⟩
  · change NumberField.place f.toRingHom x = spectralNorm ℚ_[p] _ x
    refine spectralNorm_unique_field_norm_ext (fun y => ?_) x
    change ‖f _‖ = _
    rw [← i.commutes, heq]
    exact (w.place.norm_extend ..).trans (norm_algebraMap' ..)
  · change f _ = _
    have h : i (algebraMap _ _ x) = w.embedding x := w.extension_apply ..
    rw [← h, heq]
    exact w.place.extend_apply ..

open UniformSpace.Completion in
lemma complex :
    ∃ f : ℂ_[p] →+* F, (∀ x, ‖f x‖ = ‖x‖) ∧ ∀ x, f (w.embedding x) = e x := by
  obtain ⟨g, hg, h⟩ := algCl w e he
  have hi : Isometry g := .of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hg]
  let f := extensionHom g hi.continuous
  refine ⟨f, fun x => ?_, fun x => (extensionHom_coe ..).trans (h _)⟩
  have cf : Continuous f := continuous_extension
  refine induction_on x ?_ ?_
  · exact isClosed_eq cf.norm continuous_norm
  · intro y
    rw [show f _ = g y from extensionHom_coe .., hg]
    exact (PadicComplex.norm_extends p _).symm
end

section

variable {A B : Type} [Field A] [CharZero A] [Field B] [CharZero B]

lemma mem_range [IsAlgClosed A] (g : A →+* B) {x} (hx : IsAlgebraic ℚ x) :
    x ∈ g.range := by
  let := g.toAlgebra
  have h : x ∈ algebraicClosure A B := mem_algebraicClosure_iff.mpr (hx.tower_top A)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure A B),
    IntermediateField.mem_bot] at h
  exact h

lemma map_alg (g : A →+* B) [Algebra.IsAlgebraic ℚ A] (x : A) :
    IsAlgebraic ℚ (g x) :=
  (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom g.toRatAlgHom

lemma factor [IsAlgClosed A] (g : A →+* B) (f : K →+* B) :
    ∃ e : K →+* A, ∀ x, g (e x) = f x := by
  let f₁ := f.codRestrict g.range fun x => mem_range _ (map_alg f x)
  let h := RingEquiv.ofLeftInverse (Function.leftInverse_invFun g.injective)
  exact ⟨h.symm.toRingHom.comp f₁, fun x => congrArg Subtype.val
    (h.apply_symm_apply (f₁ x))⟩

end

section

open IsUltrametricDist

variable [NormedField F] [IsUltrametricDist F]

lemma add_error {r : ℝ} {x y x' y' z : F}
    (hx : ‖x - x'‖ ≤ r) (hy : ‖y - y'‖ ≤ r)
    (hz : ‖x + y - z‖ ≤ r) :
    ‖z - (x' + y')‖ ≤ r := by
  rw [show z - (x' + y') = -(x + y - z) + ((x - x') + (y - y')) by abel]
  exact (norm_add_le_max ..).trans (max_le ((norm_neg _).le.trans hz) ((norm_add_le_max ..).trans (max_le hx hy)))

lemma mul_error {r : ℝ} {x y x' y' z : F}
    (hx : ‖x - x'‖ ≤ r) (hy : ‖y - y'‖ ≤ r)
    (hz : ‖x * y - z‖ ≤ r) (hx' : ‖x'‖ ≤ 1) (hy' : ‖y‖ ≤ 1) :
    ‖z - x' * y'‖ ≤ r := by
  rw [show z - x' * y' = -(x * y - z) + ((x - x') * y + x' * (y - y')) by ring]
  refine (norm_add_le_max ..).trans (max_le ((norm_neg _).le.trans hz) ((norm_add_le_max ..).trans
    (max_le ?_ ?_)))
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hy').trans hx
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx').trans hy

lemma approx {A : Type} [Field A] (g : A →+* F)
    (hg : DenseRange g) {ε : ℝ} (he : 0 < ε) (x : F) :
    ∃ y, ‖x - g y‖ ≤ ε ∧ ‖g y‖ = ‖x‖ ∧ (∀ z, x = g z → y = z) := by
  by_cases hx : x ∈ Set.range g
  · obtain ⟨y, rfl⟩ := hx
    exact ⟨y, by simpa using he.le, rfl, fun _ h => g.injective h⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr (by rintro rfl; exact hx ⟨0, map_zero _⟩)
  obtain ⟨y, hy⟩ := hg.exists_dist_lt x (lt_min he hn)
  rw [dist_eq_norm, lt_min_iff] at hy
  refine ⟨y, hy.1.le, ?_, fun z e => (hx ⟨z,e.symm⟩).elim⟩
  have : ‖x‖ = ‖-g y‖ :=
    norm_eq_of_add_norm_lt_max (by rw [← sub_eq_add_neg]; exact hy.2.trans_le (le_max_left ..))
  simpa using this.symm

end

section

variable {A : Type} [NormedField A] [IsUltrametricDist A]
  [IsAlgClosed A] [CharZero A]

open UniformSpace
lemma approx_complex (w : PPlace K p) (e : K →+* A)
    (he : ∀ x, ‖e x‖ = w.place.abv x) {r : ℝ} (hr : 0 < r) :
    ∃ f : ℂ_[p] → A, (∀ x, f (w.embedding x) = e x) ∧
      (∀ x, ‖f x‖ = ‖x‖) ∧
      (∀ x y, ‖f (x+y) - (f x + f y)‖ ≤ r) ∧
      (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖f (x*y) - f x * f y‖ ≤ r) := by
  let g := algebraMap A (Completion A)
  obtain ⟨x0,hx0⟩ : ∃ x, 1 < w.place.abv x := w.place.isNontrivial.exists_abv_gt_one
  let : NontriviallyNormedField (Completion A) := .mk ⟨(e x0 : A), by
    rwa [Completion.norm_coe, he]⟩
  have : CharZero (Completion A) := (RingHom.charZero_iff g.injective).mp inferInstance
  have : IsUltrametricDist (Completion A) := IsUltrametricDist.of_normedAlgebra A
  have : IsAlgClosed (Completion A) := IsAlgClosed.of_denseRange (K:=A) (L:=Completion A) Completion.denseRange_coe
  have norm (x) : ‖g x‖ = ‖x‖ := Completion.norm_coe _
  obtain ⟨ι, hi, hi'⟩ := complex w (g.comp e) fun x => (norm _).trans (he x)
  choose f err val exact_ using fun x => approx g Completion.denseRange_coe hr (ι x)
  refine ⟨f, fun x => exact_ _ _ (hi' x), fun x => ?_, fun x y => ?_, fun x y hx hy => ?_⟩
  · rw [← norm, val, hi]
  · rw [← norm, map_sub, map_add]
    exact add_error (err x) (err y) (by rw [← map_add]; exact err _)

  · rw [← norm, map_sub, map_mul]
    apply mul_error (err x) (err y)
    · rw [← map_mul]; exact err _
    · rw [val, hi]; exact hx
    · rw [hi]; exact hy

end

variable {κ : ℝ}

structure Spec (L : ScaledModel v κ) (i : L.I) (n : ℕ)
    (c : ℂ_[v.resPrime] → L.B) : Prop where
  alg (x) : IsAlgebraic ℚ (c x)
  emb (x : K) : c (v.embedding x) = L.emb x
  val (x) : (L.lab i).av (c x) = ‖x‖ ^ L.t i
  add (x y) :
    (L.lab i).av (c (x+y) - (c x + c y)) ≤ (L.lab i).av v.resPrime.val ^ n
  mul {x y} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (L.lab i).av (c (x*y) - c x * c y) ≤ (L.lab i).av v.resPrime.val ^ n

lemma exists_spec (L : ScaledModel v κ) (i : L.I) (n : ℕ) :
    ∃ c, Spec L i n c := by
  obtain ⟨g⟩ := (L.lab i).hasQbar
  obtain ⟨e, he⟩ := factor g L.emb
  have ht := inv_pos.mpr (L.t_pos i)
  let a := powAbs _ (L.lab i).ultra ht
  let := (a.comp g.injective).toNormedField
  have : IsUltrametricDist (AlgebraicClosure ℚ) := by
    rw [IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm]
    intro x y
    change a (g (x+y)) ≤ _
    rw [map_add]
    exact powAbs_ultra _ _ _ _ _

  have gn (x) : ‖x‖ = (L.lab i).av (g x) ^ (L.t i)⁻¹ :=
    powAbs_apply _ (L.lab i).ultra ht (g x)
  let w : PPlace K v.resPrime := ⟨v,rfl⟩
  have he' (x) : ‖e x‖ = w.place.abv x := by
    rw [gn, he, L.av_emb, ← Real.rpow_mul (v.abv.nonneg _),
      mul_inv_cancel₀ (L.t_pos i).ne', Real.rpow_one]
    rfl
  have hp := pow_pos (L.lab i).av_p_pos n
  obtain ⟨f, hfe, hf, ha, hm⟩ := approx_complex w e he'
    (Real.rpow_pos_of_pos hp (L.t i)⁻¹)
  refine ⟨g ∘ f, fun x => @map_alg _ _ _ _ _ _ g
    (AlgebraicClosure.isAlgebraic ℚ) (f x), fun x =>
    (congrArg g (hfe x)).trans (he _), fun x => ?_, fun x y => ?_, fun {x y} hx hy => ?_⟩
  · rw [← hf, gn, ← Real.rpow_mul ((L.lab i).av.nonneg _),
      inv_mul_cancel₀ (L.t_pos i).ne', Real.rpow_one]
    rfl
  · apply (Real.rpow_le_rpow_iff ((L.lab i).av.nonneg _) hp.le ht).mp
    simpa only [gn, map_add, map_sub] using! ha x y
  · apply (Real.rpow_le_rpow_iff ((L.lab i).av.nonneg _) hp.le ht).mp
    simpa only [gn, map_mul, map_sub] using! hm x y hx hy

end CPLift

variable {κ : ℝ} (L : ScaledModel v κ)

section
variable (i : L.I) (n : ℕ)

def cp : ℂ_[v.resPrime] → L.B := (CPLift.exists_spec L i n).choose

theorem cp_spec : CPLift.Spec L i n (L.cp i n) := (CPLift.exists_spec L i n).choose_spec

theorem cp_alg (x) : IsAlgebraic ℚ (L.cp i n x) := (L.cp_spec ..).alg x

@[simp] theorem cp_embedding (x : K) :
    L.cp i n (v.embedding x) = L.emb x := (L.cp_spec ..).emb x

@[simp] theorem av_cp (x) :
    (L.lab i).av (L.cp i n x) = ‖x‖ ^ L.t i := (L.cp_spec ..).val x

@[simp] theorem cp_zero : L.cp i n 0 = 0 := by
  simpa using L.cp_embedding i n 0

@[simp] theorem cp_one : L.cp i n 1 = 1 := by
  simpa [PadicComplex.coe_eq] using L.cp_embedding i n 1

theorem cp_mem_O {x} (hx : ‖x‖ ≤ 1) : L.cp i n x ∈ (L.lab i).O := by
  apply (L.lab i).mem_O_of_alg _ ((L.cp_spec ..).alg _)
  rw [av_cp]
  exact Real.rpow_le_one (norm_nonneg _) hx (L.t_pos i).le

end

section

def sec (x : ℂ_[v.resPrime]) (j : L.ι) : L.R j :=
  L.red j (L.cp j.1 (LocalModel.prec j.2) x)

variable {x y : ℂ_[v.resPrime]}

theorem eventually_cp_mem (hx : ‖x‖ ≤ 1) :
    ∀ᶠ j in L.U.toFilter, L.cp j.1 (LocalModel.prec j.2) x ∈ (L.lab j.1).S j.2 := by
  apply L.eventually_iff.mpr
  refine Eventually.of_forall fun i => ?_
  exact (L.lab i).eventually_mem_S_seq (L.cp i · x) (fun n => L.cp_mem_O i n hx)

@[simp] theorem sec_zero (j : L.ι) : L.sec 0 j = 0 := by simp [sec]
@[simp] theorem sec_one (j : L.ι) : L.sec 1 j = 1 := by simp [sec]

@[simp] theorem sec_embedding (x : 𝓞 K) (j : L.ι) :
    L.sec (v.embedding x) j = L.glob j x := by simp [sec]

@[simp] theorem sec_natCast (n : ℕ) (j : L.ι) : L.sec n j = n := by
  simpa [PadicComplex.coe_eq] using L.sec_embedding n j

@[simp] theorem sec_intCast (n : ℤ) (j : L.ι) : L.sec n j = n := by
  simpa [PadicComplex.coe_eq] using L.sec_embedding n j

theorem sec_add (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∀ᶠ j in L.U.toFilter, L.sec (x+y) j = L.sec x j + L.sec y j := by
  have hz := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  filter_upwards [L.eventually_cp_mem hx, L.eventually_cp_mem hy,
    L.eventually_cp_mem hz] with j hx hy hz
  unfold sec red
  rw [← LocalModel.red_add _ hx hy, LocalModel.red_eq_iff _ hz (Subring.add_mem _ hx hy)]
  exact (L.cp_spec ..).add x y

theorem sec_mul (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∀ᶠ j in L.U.toFilter, L.sec (x*y) j = L.sec x j * L.sec y j := by
  have hz : ‖x*y‖ ≤ 1 := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  filter_upwards [L.eventually_cp_mem hx, L.eventually_cp_mem hy,
    L.eventually_cp_mem hz] with j hx' hy' hz'
  unfold sec red
  rw [← LocalModel.red_mul _ hx' hy', LocalModel.red_eq_iff _ hz' (Subring.mul_mem _ hx' hy')]
  exact (L.cp_spec ..).mul hx hy

theorem sec_neg (hx : ‖x‖ ≤ 1) :
    ∀ᶠ j in L.U.toFilter, L.sec (-x) j = -L.sec x j := by
  filter_upwards [L.sec_add (x := -x) (by simpa) hx] with j hj
  apply eq_neg_of_add_eq_zero_left
  simp [← hj]

theorem sec_sub (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∀ᶠ j in L.U.toFilter, L.sec (x-y) j = L.sec x j - L.sec y j := by
  filter_upwards [L.sec_add (y := -y) hx (by simpa), L.sec_neg hy] with j ha hn
  rw [sub_eq_add_neg, ha, hn, sub_eq_add_neg]

theorem sec_pow (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ∀ᶠ j in L.U.toFilter, L.sec (x^n) j = L.sec x j ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : ‖x^n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
    filter_upwards [L.sec_mul this hx, ih] with j hm ih
    rw [pow_succ, hm, ih, pow_succ]

end
end OAI.NumberTheory.Beal.ScaledModel

end
end

/- OAI/NumberTheory/Beal/ScaledModel/Val.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith NumberField Filter
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)

def Val (x : ∀ j, Z.R j) (d : ℝ) : Prop :=
  ∃ c : Z.I → Z.B,
    (∀ᶠ i in Z.u, c i ∈ (Z.lab i).O ∧ c i ≠ 0) ∧
    (∀ᶠ j in Z.U, Z.red j (c j.1) = x j) ∧
    Tendsto (fun i => Z.b i * (- Real.log ((Z.lab i).av (c i)))) Z.u (𝓝 d)

lemma val_glob {a : 𝓞 K} (ha : a ≠ 0) :
    Z.Val (fun j => Z.glob j a) (κ * (- Real.log (v.abv a))) := by
  have ha' : (a : K) ≠ 0 := by simpa
  refine ⟨fun _ => Z.emb a, Eventually.of_forall fun i => ?_,
    Eventually.of_forall fun j => Z.red_emb j a, ?_⟩
  · obtain ⟨k, _⟩ := (LocalModel.U Z.B).toFilter.nonempty_of_mem univ_mem
    exact ⟨(Z.lab i).S_le_O k (Z.emb_mem a i k), (map_ne_zero _).mpr ha'⟩
  · apply (Z.tendsto_bt.mul_const _).congr
    intro i
    rw [Z.av_emb, Real.log_rpow (v.abv.pos ha'), mul_assoc, mul_neg]

lemma val_p : Z.Val (fun _ => v.resPrime.val) (κ * Real.log v.resPrime.val) := by
  simpa [v.abv_resPrime] using Z.val_glob
    (Nat.cast_ne_zero.mpr v.resPrime.property.ne_zero)

lemma val_one : Z.Val (fun _ => 1) 0 := by simpa using Z.val_glob one_ne_zero

variable {Z} {x y : ∀ j, Z.R j} {d e : ℝ}

lemma Val.nonneg (hx : Z.Val x d) : 0 ≤ d := by
  obtain ⟨c, hc, _, ht⟩ := hx
  exact ge_of_tendsto ht (hc.mono fun i hi => mul_nonneg (Z.b_pos i).le <|
    neg_nonneg.mpr <| Real.log_nonpos ((Z.lab i).av.nonneg _) ((Z.lab i).av_le_one hi.1))

lemma Val.congr (hx : Z.Val x d) (h : ∀ᶠ j in Z.U, x j = y j) : Z.Val y d := by
  obtain ⟨c, hc, hx, ht⟩ := hx
  exact ⟨c, hc, (hx.and h).mono fun _ hj => hj.1.trans hj.2, ht⟩

lemma Val.mul (hx : Z.Val x d) (hy : Z.Val y e) :
    Z.Val (fun j => x j * y j) (d + e) := by
  obtain ⟨a, ha, hx, ht⟩ := hx
  obtain ⟨b, hb, hy, ht'⟩ := hy
  refine ⟨fun i => a i * b i, ?_, ?_, ?_⟩
  · filter_upwards [ha, hb] with i ha hb
    exact ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
  · rw [Z.eventually_iff] at hx hy ⊢
    filter_upwards [ha, hb, hx, hy] with i ha hb hx hy
    filter_upwards [hx, hy, (Z.lab i).eventually_mem_S ha.1, (Z.lab i).eventually_mem_S hb.1]
      with j hx hy ha hb
    rw [← hx, ← hy]
    exact (Z.lab i).red_mul ha hb
  · apply (ht.add ht').congr'
    filter_upwards [ha, hb] with i ha hb
    rw [map_mul, Real.log_mul ((Z.lab i).av.pos ha.2).ne' ((Z.lab i).av.pos hb.2).ne',
      neg_add, mul_add]

lemma Val.pow (hx : Z.Val x d) (n : ℕ) :
    Z.Val (fun j => x j ^ n) (n * d) := by
  induction n with
  | zero => simpa using Z.val_one
  | succ n ih => simpa [pow_succ, add_mul] using ih.mul hx

end OAI.NumberTheory.Beal.ScaledModel

end
end
end

/- OAI/NumberTheory/Beal/PowerPrice/Trial.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.PowerPrice
open Cone Gauss OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S : Type} {ι : S → Type} {A X B : Type} [Field A] [Field B]

abbrev Var (X : Type) (ι : S → Type) :=
  Sigma ι ⊕ S × Fin (Nat.card X)

def sig {C : Type} (z : Var X ι → C) (s : S) (i : ι s) :=
  z (.inl ⟨s, i⟩)

def mark {C : Type} [One C] (z : Var X ι → C) (s : S) (k : Fin (Nat.card X)) : C :=
  if k.val = 0 then 1 else z (.inr ⟨s, k⟩)

def extend (X : Type) (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ) : Var X ι → ℝ :=
  Sum.elim (fun p => w p.1 p.2) (fun p => f p.1 p.2.val)

lemma smul_extend (w : ∀ s, ι s → ℝ) (g : ℝ) :
    g • extend X w 0 = extend X (g • w) 0 := by
  ext (p|p)
  · rfl
  · simp [extend]

variable [Fintype S] [∀ s, Fintype (ι s)]

def vars (X : Type) (a : Arena A B) (w : ∀ s, ι s → ℝ) :=
  sig (a.x (extend X w 0))

lemma av_vars {a : Arena A B} {p : PriceAt B} (ha : a.Generic p)
    (w : ∀ s, ι s → ℝ) (s : S) (i : ι s) :
    p.av (vars X a w s i) = Real.exp (-w s i) :=
  ha _ _

namespace Rig

variable (R : Rig A X ι) [Finite X] [Nonempty X]

def trial : Trial A (Var X ι) X where
  env := R.env
  tap := R.tap
  S := S
  idx _ := Fin (Nat.card X)
  site s := up (R.top s)
  coeff s k x := mark MvPolynomial.X s k *
    R.signal MvPolynomial.C (sig MvPolynomial.X) s x ^ k.val
  sep := R.separates
  unit _ := ⟨⟨0, Nat.card_pos⟩, fun x => by simp [mark]⟩
  integral s k x := by
    apply mul_mem
    · unfold mark
      split
      · exact one_mem _
      · exact intPoly_X _
    · apply pow_mem
      exact sum_mem fun i _ =>
        mul_mem (intPoly_X _) (intPoly_C (R.integral s i x))

lemma trial_dim : R.trial.dim = (1 + Fintype.card S) * Real.log (Nat.card X) := by
  change Real.log _ + (∑ _s : S, Real.log (Nat.card (Fin (Nat.card X)))) = _
  simp [add_mul]

lemma trial_scale (g : ℝ) : (R.scale g).trial = R.trial.scale g := by
  unfold Trial.scale trial
  simp only [scale, up_mul]
  rfl

lemma trial_eval (σ : A →+* B) (z : Var X ι → B) (s : S) (k : Fin (Nat.card X)) (x : X) :
    MvPolynomial.eval₂Hom σ z (R.trial.coeff s k x) =
      mark z s k * R.signal σ (sig z) s x ^ k.val := by
  dsimp only [trial]
  rw [map_mul, map_pow]
  congr 1
  · unfold mark
    split <;> simp
  simp [signal, sig]

lemma trial_eval_gauss (a : Arena A B) (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ)
    (s : S) (k : Fin (Nat.card X)) (x : X) :
    a.eval (extend X w f) (R.trial.coeff s k x) =
      mark (a.x (extend X w f)) s k * R.signal a.emb (vars X a w) s x ^ k.val :=
  R.trial_eval _ (a.x (extend X w f)) s k x

omit [Finite X] [Nonempty X] in
lemma av_mark {a : Arena A B} {p : PriceAt B} (ha : a.Generic p)
    (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ) (s : S) (hf : f s 0 = 0)
    (k : Fin (Nat.card X)) :
    p.av (mark (a.x (extend X w f)) s k) = Real.exp (-f s k.val) := by
  unfold mark
  split
  · rename_i h
    rw [map_one, h, hf, neg_zero, Real.exp_zero]
  exact ha _ _

end Rig
end OAI.NumberTheory.Beal.PowerPrice

end
end
end

/- OAI/NumberTheory/Beal/Gauss/LocalModel.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Filter Topology

variable {K : Type} [Field K] [NumberField K]

namespace Gauss
variable {A : Type} [Field A] {i : K →+* A}

namespace Zoom
variable {S : PriceSystem i} (Q : Zoom S)

theorem tendsto_b_real : Tendsto (fun j => (Q.b j : ℝ)) Q.U atTop :=
  tendsto_natCast_atTop_atTop.comp Q.tendsto_b

theorem b_pos_real (j : Q.I) : (0 : ℝ) < Q.b j :=
  Nat.cast_pos.mpr (Q.b_pos j)

theorem thermal_bt (κ : ℝ) (j : Q.I) : Q.b j * (κ / Q.b j) = κ :=
  mul_div_cancel₀ _ (Q.b_pos_real j).ne'

end Zoom

private theorem closure_nonempty (k : Type) [Field k] [Algebra k A] [IsAlgClosed A] :
    Nonempty (AlgebraicClosure k →+* A) :=
  ⟨(IsAlgClosed.lift (R := k)).toRingHom⟩

variable [CharZero A] [IsAlgClosed A]

theorem PriceSystem.hasQbar (S : PriceSystem i) : Nonempty (AlgebraicClosure ℚ →+* S.B) :=
  (closure_nonempty ℚ).map fun f => S.arena.emb.comp f

namespace Zoom
variable {S : PriceSystem i} (Q : Zoom S)

def coldLab (v : FinPlace K) : ScaledModel v 0 :=
  ScaledModel.ofPrices v 0 (S.arena.emb.comp i) S.hasQbar Q.U
    (fun j => S.lab (Q.cold v j)) (fun j => Q.b j) Q.t
    Q.b_pos_real Q.t_pos Q.tendsto_b_real Q.tendsto_t
    (fun h => (lt_irrefl _ h).elim)
    (fun j => S.av_base (Q.t_pos j) (Q.cold v j))

def thermalLab {v : FinPlace K} {κ : ℝ} (hκ : 0 < κ) (z : Q.Z v κ) : ScaledModel v κ :=
  ScaledModel.ofPrices v κ (S.arena.emb.comp i) S.hasQbar Q.U
    (fun j => S.lab (Q.pr z j)) (fun j => Q.b j) (fun j => κ / Q.b j)
    Q.b_pos_real (fun j => div_pos hκ (Q.b_pos_real j)) Q.tendsto_b_real
    (by simp only [Q.thermal_bt]; exact tendsto_const_nhds) (fun _ => Q.thermal_bt κ)
    (fun j => S.av_base (div_pos hκ (Q.b_pos_real j)) (Q.pr z j))

theorem coldLab_price (v : FinPlace K) (j : Q.I) :
    ((Q.coldLab v).lab j).toPriceAt = S.lab (Q.cold v j) := rfl

theorem thermalLab_price {v : FinPlace K} {κ : ℝ} (hκ : 0 < κ) (z : Q.Z v κ) (j : Q.I) :
    ((Q.thermalLab hκ z).lab j).toPriceAt = S.lab (Q.pr z j) := rfl

end Zoom
end Gauss

namespace ScaledModel

variable {v : FinPlace K} {κ : ℝ}

theorem hasQbar_for_scale (L : ScaledModel v κ) : Nonempty (AlgebraicClosure ℚ →+* L.B) := by
  obtain ⟨i,_⟩ := (show ∀ᶠ _ in L.u.toFilter, True from Eventually.of_forall fun _ => trivial).exists
  exact (L.lab i).hasQbar

def scale (L : ScaledModel v κ) (g : ℝ) (hg : 0 < g) : ScaledModel v κ :=
  ofPrices v κ L.emb L.hasQbar_for_scale L.u
    (fun i => (L.lab i).toPriceAt.scale hg)
    (fun i => g * L.b i) (fun i => L.t i / g)
    (fun i => mul_pos hg (L.b_pos i)) (fun i => div_pos (L.t_pos i) hg)
    (L.tendsto_b.const_mul_atTop hg)
    (L.tendsto_bt.congr (by intro; field_simp))
    (fun hκ i => Eq.trans (by field_simp) (L.bt_eq hκ i))
    (fun i x => by rw [Cone.PriceAt.scale_av, L.av_emb,
      ← Real.rpow_mul (v.abv.nonneg _), div_eq_mul_inv])

variable (L : ScaledModel v κ) (g : ℝ) (hg : 0 < g)

theorem scale_price (i : L.I) :
    ((L.scale g hg).lab i).toPriceAt = (L.lab i).toPriceAt.scale hg := rfl

end ScaledModel
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/PowerPrice/Torus.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.PowerPrice
open Real Finset
open scoped BigOperators RealInnerProductSpace

private lemma sign_energy {ν ι : Type} [Fintype ι] [Fintype (ν → Bool)]
    (v : ι → ν) (hv : Function.Injective v) (z : ι → ℂ) :
    (𝔼 d : ν → Bool, ‖∑ i, if d (v i) then -z i else z i‖ ^ 2) = ∑ i, ‖z i‖ ^ 2 := by
  classical
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [← Fintype.expect_const (ι := ν → Bool) ⟪z i, z i⟫]
    refine expect_congr rfl fun d _ => ?_
    split
    · rw [inner_neg_left, inner_neg_right, neg_neg]
    · rfl
  · intro j _ h
    rw [← neg_eq_self, ← expect_neg_distrib]
    let e : (ν → Bool) ≃ (ν → Bool) := Equiv.piCongrRight fun a =>
      if v i = a then ⟨not, not, Bool.not_not, Bool.not_not⟩ else Equiv.refl _
    apply Fintype.expect_equiv e
    intro d
    rw [← inner_neg_left]
    congr 1
    · cases hd : d (v i) <;> simp [e, hd]
    · simp [e, hv.ne h.symm]
  · simp

open Gauss

variable {K A X S : Type} {ι : S → Type} [Field K] [Field A]

def Rig.RMS [∀ s, Fintype (ι s)] [NumberField K] [Fintype X]
    (R : Rig A X ι) (e : K →+* A) (ρ : (K →+* ℂ) → ∀ s, ι s → ℝ) : Prop :=
  ∃ B : (K →+* ℂ) → S → ℝ,
    (∀ (σ : A →+* ℂ) s, ∑ i, exp (2 * ρ (σ.comp e) s i) *
      (𝔼 x, ‖σ (R.coeff s i x)‖ ^ 2) ≤ B (σ.comp e) s) ∧
    (∀ s, 𝔼 σ, B σ s ≤ 1)

def charges (m : S → ℝ) (α b ε : ℝ) (s : S) (k : ℕ) :=
  ε * pen (m s * exp (-2*α)) b k

@[simp] lemma charges_zero (m : S → ℝ) (α b ε : ℝ) (s : S) :
    charges m α b ε s 0 = 0 := by simp [charges]

private def signed (z : Var X ι → ℂ) (d : Var X ι → Bool) (j : Var X ι) :=
  if d j then -z j else z j

private def radius (ρ : ∀ s, ι s → ℝ) (m : S → ℝ) (α b : ℝ) : Var X ι → ℝ :=
  extend X (fun s i => α + ρ s i) (charges m α b (-b))

variable [∀ s, Fintype (ι s)] (R : Rig A X ι)

section Single

variable (σ : A →+* ℂ) {ρ : ∀ s, ι s → ℝ} {m : S → ℝ} {α b : ℝ}
  {z : Var X ι → ℂ} (hz : ∀ j, ‖z j‖ = exp (radius ρ m α b j))
include hz

private lemma entry [Fintype S] [Finite X] [Nonempty X] (d : Var X ι → Bool) (x : X)
    (s : S) (k : Fin (Nat.card X)) (hb : 0 < b) (hm : 0 < m s) :
    ‖MvPolynomial.eval₂Hom σ (signed z d) (R.trial.coeff s k x)‖ ≤
      exp (b * (m s * exp (-2*α)) / 2 * ‖R.signal σ (sig (signed z d)) s x‖ ^ 2) := by
  have h : ‖mark (signed z d) s k‖ =
      exp (-b * pen (m s * exp (-2*α)) b k.val) := by
    unfold mark
    split
    · rename_i h
      rw [norm_one, h, pen_zero, mul_zero, exp_zero]
    unfold signed
    split
    · rw [norm_neg]; exact hz _
    · exact hz _
  rw [R.trial_eval, norm_mul, norm_pow, h]
  exact pow_le (by positivity) hb _ (norm_nonneg _)

variable [Fintype (Var X ι → Bool)]

private lemma energy (x : X) (s : S) :
    (𝔼 d, ‖R.signal σ (sig (signed z d)) s x‖ ^ 2) =
      exp (2 * α) * ∑ i, exp (2 * ρ s i) * ‖σ (R.coeff s i x)‖ ^ 2 := by
  simp only [Rig.signal, sig, signed, ite_mul, neg_mul]
  rw [sign_energy, mul_sum]
  · refine sum_congr rfl fun i _ => ?_
    rw [norm_mul, mul_pow, hz,
      show radius (X:=X) ρ m α b _ = α + ρ s i from rfl]
    simp only [sq, two_mul, exp_add]; ac_rfl
  · intro i j h
    simpa using h

private lemma average [Fintype X] (s : S) {B : ℝ} (hb : 0 < b) (hm : 0 < m s)
    (h : ∑ i, exp (2 * ρ s i) * (𝔼 x, ‖σ (R.coeff s i x)‖ ^ 2) ≤ B) :
    (𝔼 d, 𝔼 x, b * (m s * exp (-2*α)) / 2 * ‖R.signal σ (sig (signed z d)) s x‖ ^ 2)
      ≤ b * (m s / 2 * B) := by
  rw [expect_comm]
  simp_rw [← mul_expect, energy R σ hz, ← mul_expect, expect_sum_comm, ← mul_expect]
  rw [neg_mul, exp_neg]
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity)) hb.le)
  field_simp

end Single

def wt (Q : ∀ s, ι s → ℝ) (b : ℝ) (s : S) (i : ι s) :=
  Q s i / b

def shift (Q : ∀ s, ι s → ℝ) (κ α : ℝ) (ρ : ∀ s, ι s → ℝ)
    (s : S) (i : ι s) :=
  Q s i + κ * (α + ρ s i)

lemma arch_exists [NumberField K] [Fintype S] [Fintype X] [Nonempty X]
    [Fintype (Var X ι → Bool)]
    {e : K →+* A} (Q : ∀ s, ι s → ℝ) (α : ℝ) {ρ : (K →+* ℂ) → ∀ s, ι s → ℝ}
    (hR : R.RMS e ρ) {m : S → ℝ} (hm : ∀ s, 0 < m s)
    {κ b q : ℝ} (hk : 0 < κ) (hb : 0 < b) (hq : 0 ≤ q) :
    ∃ M : (K →+* ℂ) → ℝ, (𝔼 σ, M σ ≤ b * ∑ s, m s / 2) ∧
      R.trial.Arch e (fun σ j =>
        let w := extend X (wt Q b) (charges m α b (κ/(1+q))) j
        (extend X (wt (shift Q κ α (ρ σ)) b) 0 j - w +
          q * (extend X (wt Q b) 0 j - w)) / (κ/b)) M id := by
  obtain ⟨B,hB,hmean⟩ := hR
  refine ⟨fun σ => ∑ s, b * (m s / 2 * B σ s), ?_, ?_⟩
  · rw [expect_sum_comm, mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [← mul_expect, ← mul_expect]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
      (div_nonneg (hm s).le (by norm_num)) (hmean s)) hb.le
  intro σ z hz'
  have hz (j) : ‖z j‖ = exp (radius (ρ (σ.comp e)) m α b j) := by
    rw [hz']
    congr 1
    cases j <;>
      simp only [radius, extend, wt, shift, charges, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, sub_self, mul_zero, add_zero] <;>
      field_simp <;> ring
  refine ⟨fun d x => ∑ s, b * (m s * exp (-2*α)) / 2 *
    ‖R.signal σ (sig (signed z d)) s x‖ ^ 2, ?_, ?_⟩
  · intro d x k
    rw [exp_sum]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun s _ => entry R σ hz d x s (k s) hb (hm s))
  · simp_rw [expect_sum_comm]
    exact sum_le_sum fun s _ => average R σ hz s hb (hm s) (hB σ s)

end OAI.NumberTheory.Beal.PowerPrice

end
end

/- OAI/NumberTheory/Beal/PowerPrice/Cost.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.PowerPrice.Rig
open Cone

variable {A X S B : Type} [Field A] [Field B] {ι : S → Type}
variable (R : Rig A X ι)

lemma absorb_tap [Finite X] (L : PriceModel) :
    Body.view L R.tap + Body.tap L 0 id = Body.view L R.tap := by
  rw [Body.tap, ← Body.view_sup, sup_eq_left.mpr R.tap_zero.copy_le]

variable [∀ s, Fintype (ι s)]

lemma av_signal_lt (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B) (s : S)
    {c : ℝ} (hc : 0 < c) (hz : ∀ i, p.av (z s i) < c) (x : X) :
    p.av (R.signal e z s x) < c := by
  refine Finset.sum_induction _ (fun y => p.av y < c)
    (fun _ _ h k => (p.ultra ..).trans_lt (max_lt h k)) (by rwa [map_zero]) ?_
  intro i _
  rw [map_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_right (p.av.nonneg _) ?_) (hz i)
  exact OAI.NumberTheory.Transcendence.Arith.abv_le_one_of_isIntegral p.ultra
    ((R.integral s i x).map e.toIntAlgHom)

variable [Finite X]

def leg (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B) (s : S) (f : ℕ → ℝ) :
    Leg p.lab X :=
  Leg.series p.lab (R.signal e z s) f

variable [Fintype S]
variable (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B) (f : S → ℕ → ℝ)

def body : Body p.lab X :=
  Body.view p.lab R.tap + ∑ s, (R.leg p e z s (f s)).atSite (up (R.top s))

lemma sep_body : (R.body p e z f).Sep :=
  (Body.sep_view R.separates).add_right _

def charge : ℝ := (R.body p e z f).cost R.env

def cost : ℝ := R.charge p e z 0

lemma cost_eq_power (h : ∀ s x, p.av (R.signal e z s x) ≤ 1) :
    R.cost p e z =
      (Body.view p.lab R.tap +
        ∑ s, (Leg.power p.lab (R.signal e z s)).atSite (up (R.top s))).cost R.env := by
  simp only [cost, charge, body, leg, Pi.zero_apply,
    Leg.series_zero_pen (L := p.lab) (h _)]

end OAI.NumberTheory.Beal.PowerPrice.Rig

end
end
end

/- OAI/NumberTheory/Beal/ScaledModel/Rate.lean -/
section
namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real

theorem ScaledModel.rate {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) :
    Degree.Rate L.u L.lab L.b := by
  have ht := L.tendsto_bt.mul_const (-log (v.abv v.resPrime.val))
  obtain ⟨C,hC⟩ := exists_gt (κ * (-log (v.abv v.resPrime.val)))
  have hp : 0 < v.abv v.resPrime.val :=
    v.abv.pos (Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero)
  refine ⟨L.tendsto_b, C, ?_⟩
  filter_upwards [ht.eventually (ge_mem_nhds hC)] with i hi
  rw [← map_natCast L.emb, L.av_emb, log_rpow hp, ← mul_neg, ← mul_assoc]
  exact hi

end OAI.NumberTheory.Beal

end

/- OAI/NumberTheory/Beal/PowerPrice/Empirical.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.PowerPrice

open Gauss Cone OAI.NumberTheory.Transcendence.Arith Finset
open scoped BigOperators

variable {K A X S B : Type} {ι : S → Type} [Field A] [Field B]

lemma charges_mono (m : S → ℝ) (α : ℝ) {b ε : ℝ} (hb : 0 < b) (hε : 0 ≤ ε) (s : S) :
    Monotone (charges m α b ε s) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (pen_mono _ hb h) hε

namespace Rig

variable [Fintype S] [∀ s, Fintype (ι s)] (R : Rig A X ι)

section Finite

variable [Finite X] [Nonempty X]
variable {a : Arena A B} {p : PriceAt B} (ha : a.Generic p)
variable (w : ∀ s, ι s → ℝ)

def bid (a : Arena A B) (p : PriceAt B) (w : ∀ s, ι s → ℝ) : ℝ :=
  R.trial.price a p (extend X w 0)

include ha

lemma leg_eq {f : S → ℕ → ℝ} (s : S) (hf : f s 0 = 0) :
    R.trial.leg a p (extend X w f) s = R.leg p a.emb (vars X a w) s (f s) := by
  apply (R.trial.gen_leg ..).unique
  erw [show (fun k x => a.eval _ _) =
       (fun k : Fin (Nat.card X) => mark (a.x (extend X w f)) s k •
          R.signal a.emb (vars X a w) s ^ k.val)
      from funext fun k => funext fun x => R.trial_eval_gauss a w f s k x]
  exact (Leg.gen_series_card _ _ hf).rescale fun k =>
    (av_mark ha w f s hf k).trans (p.lab.av_scl _).symm

lemma price_eq {f : S → ℕ → ℝ} (hf : ∀ s, f s 0 = 0) :
    R.trial.price a p (extend X w f) = R.charge p a.emb (vars X a w) f := by
  unfold Trial.price charge
  change Body.cost _ R.env = Body.cost _ R.env
  congr 1
  unfold Trial.body body
  change Body.view p.lab R.tap + (∑ s : S, _) = _
  congr 1
  exact sum_congr rfl fun s _ => congrArg (Leg.atSite · _) (R.leg_eq ha w s (hf s))

lemma bid_eq :
    R.bid a p w = R.cost p a.emb (vars X a w) :=
  R.price_eq ha w (fun _ => rfl)

lemma price_le [Costs] {f : S → ℕ → ℝ} (hf : ∀ s, f s 0 = 0)
    (hm : ∀ s, Monotone (f s)) :
    R.trial.price a p (extend X w f) ≤ R.bid a p w := by
  rw [R.bid_eq ha, R.price_eq ha w hf]
  refine Costs.cost_mono R.env (R.sep_body ..) (R.sep_body ..)
    (add_le_add le_rfl (sum_le_sum fun s _ => Leg.atSite_mono ?_ _))
  apply (Leg.gen_series_card p.lab _ (hf s)).le
  intro k
  exact p.lab.shrink_scl ((hf s).ge.trans (hm s (Nat.zero_le _)))
    ((Leg.gen_series_card _ _ (pen := 0) rfl).mem k)

end Finite

variable [Field K] [NumberField K] {e : K →+* A} {P : PriceSystem e}

section Finite
variable [Finite X] [Nonempty X]

def cold (P : PriceSystem e) (w : ∀ s, ι s → ℝ) :=
  R.bid P.arena P.cold w

lemma cold_scale (h : P.Valid) (w : ∀ s, ι s → ℝ) {g : ℝ} (hg : 0 < g) :
    (R.scale g).cold P (g • w) = g * R.cold P w := by
  unfold cold bid
  rw [trial_scale, ← smul_extend]
  exact h.hom _ _ hg

def drop (P : PriceSystem e) (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ) :=
  R.cold P w - P.coldPrice R.trial (extend X w f)

def debit (P : PriceSystem e) (V : Finset (FinPlace K)) (t : ℝ)
    (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ) :=
  ∑ v ∈ V, v.place.weight * P.mean v t (P.loss R.trial (extend X w f))

lemma debit_transfer [Costs] (h : P.Valid) (V : Finset (FinPlace K))
    {t : ℝ} (ht : 0 < t) (w : ∀ s, ι s → ℝ)
    {f : S → ℕ → ℝ} (hf : ∀ s, f s 0 = 0) (hm : ∀ s, Monotone (f s)) :
    R.debit P V t w 0 ≤
      R.debit P V t w f + (∑ v ∈ V, v.place.weight) * R.drop P w f := by
  rw [debit, debit, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  rw [add_comm, ← sub_le_iff_le_add, ← map_sub]
  apply (P.mean v t).le_const ((h.bdd _ _ _ ht).sub (h.bdd _ _ _ ht))
  intro s
  rw [Pi.sub_apply, PriceSystem.loss, PriceSystem.loss, sub_sub_sub_comm]
  exact sub_le_self _ (sub_nonneg.mpr (R.price_le (P.generic_lab s) w hf hm))

end Finite

private lemma estimate {ι' : Type} [Fintype ι'] [Nonempty ι']
    {b κ q d c p a z z' W : ℝ} {M c' : ι' → ℝ}
    (hb : 0 < b) (hk : 0 < κ) (hM : 𝔼 i, M i ≤ b * a)
    (ht : z ≤ z' + W * (c-p))
    (hpf : z' ≤ 𝔼 i, (κ/b * (M i + d) + (c' i - p) + q * (c-p))) :
    z ≤ (𝔼 i, (c' i - c)) + κ/b * d + κ*a + (1+q+W) * (c-p) := by
  rw [expect_add_distrib, Fintype.expect_const, expect_add_distrib, ← mul_expect,
    expect_add_distrib, Fintype.expect_const, expect_sub_distrib, Fintype.expect_const] at hpf
  rw [expect_sub_distrib, Fintype.expect_const]
  have ub : κ/b * (𝔼 i, M i) ≤ κ*a :=
    (mul_le_mul_of_nonneg_left hM (div_nonneg hk.le hb.le)).trans_eq (by field_simp)
  linear_combination ht + hpf + ub

lemma empirical [Costs] [Fintype X] [Nonempty X] (h : P.Valid)
    (V : Finset (FinPlace K)) (Q : ∀ s, ι s → ℝ) (α : ℝ)
    {ρ : (K →+* ℂ) → ∀ s, ι s → ℝ} (hR : R.RMS e ρ)
    {m : S → ℝ} (hm : ∀ s, 0 < m s) {κ b q : ℝ} (hk : 0 < κ) (hb : 0 < b) (hq : 0 ≤ q) :
    R.debit P V (κ/b) (wt Q b) 0 ≤
      (𝔼 σ, (R.cold P (wt (shift Q κ α (ρ σ)) b) - R.cold P (wt Q b)))
      + κ/b * R.trial.dim + κ * (∑ s, m s / 2)
      + (1 + q + ∑ v ∈ V, v.place.weight) *
        R.drop P (wt Q b) (charges m α b (κ/(1+q))) := by
  classical
  obtain ⟨M,hM,harch⟩ := arch_exists R Q α hR hm hk hb hq
  have ht : 0 < κ/b := by positivity
  exact estimate hb hk hM
    (R.debit_transfer h V ht _ (charges_zero m α b (κ/(1+q)))
      (charges_mono m α hb (by positivity)))
    (h.pf R.trial _ V ht M
      (fun σ => extend X (wt (shift Q κ α (ρ σ)) b) 0)
      (fun _ => extend X (wt Q b) 0)
      q hq id harch)

end Rig
end OAI.NumberTheory.Beal.PowerPrice

end
end
end

/- OAI/NumberTheory/Beal/PowerPrice/Zoom.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.PowerPrice
open Gauss Cone OAI.NumberTheory.Transcendence.Arith Finset Asymptotic Filter Topology
open scoped BigOperators

variable {K A S : Type} [Field K] [NumberField K] [Field A]
variable {e : K →+* A} {P : PriceSystem e} (Z : Zoom P)
variable {ι : S → Type} [Fintype S] [∀ s, Fintype (ι s)]
variable {X : ℕ → Type} (R : ∀ n, Rig A (X n) ι) [∀ n, Nonempty (X n)]
variable (Q : ∀ s, ι s → ℝ)

section
variable [∀ n, Finite (X n)]

def frozen : Asymptotic Z.U :=
  mk Z.U fun j => (R (Z.b j)).cold P (wt Q (Z.b j))

lemma frozen_eq (h : P.Valid) (v : FinPlace K) :
    frozen Z R Q =
      mk Z.U fun j => (R (Z.b j)).bid P.arena (P.lab (Z.cold v j)) (wt Q (Z.b j)) :=
  mk_eq.mpr (Z.loss_cold h v (fun n => (R n).trial) (fun n => extend _ (wt Q n) 0))

lemma frozen_scale (h : P.Valid) {g : ℝ} (hg : 0 < g) :
    frozen Z (fun n => (R n).scale g) (g • Q) = g • frozen Z R Q := by
  rw [frozen, frozen, ← mk_const_mul]
  apply congrArg
  funext j
  rw [← (R (Z.b j)).cold_scale h _ hg]
  apply congrArg
  funext s i
  exact mul_div_assoc ..

def warm {v : FinPlace K} {κ : ℝ} (z : Z.Z v κ) : Asymptotic Z.U :=
  mk Z.U fun j => (R (Z.b j)).bid P.arena (P.lab (Z.pr z j)) (wt Q (Z.b j))

lemma warm_le (h : P.Valid) {v : FinPlace K} {κ : ℝ} (hk : 0 < κ) (z : Z.Z v κ) :
    warm Z R Q z ≤ frozen Z R Q := by
  refine monotone_mk fun j => ?_
  have ht : 0 < κ / Z.b j := div_pos hk (Nat.cast_pos.mpr (Z.b_pos j))
  exact h.dominated _ _ ht _

private lemma debit_lower (h : P.Valid) (V : Finset (FinPlace K))
    {κ : ℝ} (hk : 0 < κ) (g : ∀ v, Z.Z v κ → ℝ)
    (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ z, const Z.U (g v z) ≤ frozen Z R Q - warm Z R Q z) :
    const Z.U (∑ v ∈ V, v.place.weight * Z.mean v κ (g v)) ≤
      mk Z.U fun j => (R (Z.b j)).debit P V (κ/Z.b j) (wt Q (Z.b j)) 0 := by
  unfold Rig.debit
  rw [map_sum, mk_sum]
  refine sum_le_sum fun v hv => ?_
  rw [const_mul, mk_const_mul]
  apply smul_le_smul_of_nonneg_left _ v.place.weight_pos.le
  rw [← mk_const, mk_le]
  have ht (j) : 0 < κ / Z.b j := div_pos hk (Nat.cast_pos.mpr (Z.b_pos j))
  refine Z.fatou _ (fun j => h.bdd _ _ _ (ht j)) (fun j => h.nonneg _ _ (ht j))
    (hb v hv) (fun z => ?_)
  specialize hg v hv z
  rw [frozen, warm, ← mk_const, ← mk_sub] at hg
  exact mk_le.mp hg

open Real

def rate (α : ℝ) := α + (1-eulerMascheroniConstant)/2 + exp (-2*α)/2

def lossRate (α : ℝ) := α - eulerMascheroniConstant/2 + exp (-2*α)/2

def Payable (m : S → ℝ) : Prop :=
  ∀ α ε : ℝ, 0 < ε →
    (mk Z.U fun j =>
      (R (Z.b j)).drop P (wt Q (Z.b j)) (charges m α (Z.b j) ε)) ≤
        const Z.U (ε * ∑ s, m s * lossRate α)

end

private lemma arch_expect {I J : Type} [Fintype I] (U : Ultrafilter J)
    (f : J → I → ℝ) (F : I → ℝ)
    (h : ∀ i, mk U (fun j => f j i) ≤ const U (F i)) :
    mk U (fun j => 𝔼 i, f j i) ≤ const U (𝔼 i, F i) := by
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  rw [mk_const_mul, const_mul]
  apply smul_le_smul_of_nonneg_left _ (by positivity)
  rw [mk_sum, map_sum]
  exact sum_le_sum fun i _ => h i

private lemma close {a c κ W x y : ℝ}
    (h : ∀ q : ℝ, 0 ≤ q → a ≤ c + κ*x + (1+q+W) * (κ/(1+q) * y)) :
    a ≤ c + κ*(x+y) := by
  have ht : Tendsto (fun q : ℝ => κ/(1+q)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop _ tendsto_id)
  have ht' : Tendsto (fun q => c + κ*(x+y) + W * (κ/(1+q) * y)) atTop
      (𝓝 (c + κ*(x+y))) := by
    simpa using ((ht.mul_const y).const_mul W).const_add (c + κ*(x+y))
  refine ge_of_tendsto ht' ?_
  filter_upwards [eventually_ge_atTop 0] with q hq
  exact (h q hq).trans_eq (by field_simp; ring)
variable [∀ n, Fintype (X n)]

private lemma dim_vanish
    (hX : Tendsto (fun n => Real.log (Nat.card (X n)) / n) atTop (𝓝 0)) (κ : ℝ) :
    (mk Z.U fun j => κ/Z.b j * (R (Z.b j)).trial.dim) = 0 := by
  rw [mk_eq_zero]
  have h := (hX.comp Z.tendsto_b).const_mul (κ * (1 + Fintype.card S))
  rw [mul_zero] at h
  refine h.congr (fun j => ?_)
  rw [Function.comp_apply, Rig.trial_dim]
  simp only [div_eq_mul_inv]
  ac_rfl

theorem pf [Costs] (h : P.Valid) {m : S → ℝ} (hm : ∀ s, 0 < m s)
    (hp : Payable Z R Q m)
    (hX : Tendsto (fun n => Real.log (Nat.card (X n)) / n) atTop (𝓝 0))
    {ρ : (K →+* ℂ) → ∀ s, ι s → ℝ} (hR : ∀ n, (R n).RMS e ρ)
    (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ) (α : ℝ)
    (g : ∀ v, Z.Z v κ → ℝ) (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ z, const Z.U (g v z) ≤ frozen Z R Q - warm Z R Q z)
    (H : (K →+* ℂ) → ℝ)
    (hH : ∀ σ, frozen Z R (shift Q κ α (ρ σ)) - frozen Z R Q ≤ const Z.U (H σ)) :
    ∑ v ∈ V, v.place.weight * Z.mean v κ (g v) ≤
      (𝔼 σ, H σ) + κ * ∑ s, m s * rate α := by
  have split : (∑ s, m s * rate α) = (∑ s, m s/2) + ∑ s, m s * lossRate α := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    unfold rate lossRate
    ring
  rw [split]
  apply close (W := ∑ v ∈ V, v.place.weight)
  intro q hq
  apply (const_le (u := Z.U)).mp
  refine (debit_lower Z R Q h V hk g hb hg).trans ?_
  refine (monotone_mk fun j =>
    (R (Z.b j)).empirical h V Q α (hR _) hm hk (Nat.cast_pos.mpr (Z.b_pos j)) hq).trans ?_
  rw [mk_add, mk_add, mk_add, dim_vanish Z R hX, add_zero, map_add, map_add]
  apply add_le_add
  · apply add_le_add
    · apply arch_expect
      intro σ
      rw [mk_sub]
      exact hH σ
    · rw [mk_const]
  · rw [mk_const_mul, const_mul]
    exact smul_le_smul_of_nonneg_left (hp α _ (by positivity))
      (add_nonneg (by positivity) (sum_nonneg fun v _ => v.place.weight_pos.le))

end OAI.NumberTheory.Beal.PowerPrice

end
end
end

/- OAI/NumberTheory/Beal/PowerPrice/Loss.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.PowerPrice
open Gauss Cone Degree OAI.NumberTheory.Transcendence.Arith Finset Asymptotic Filter Real

variable {S : Type} [Fintype S]

private lemma telescope {Ω Y : Type} {U : Ultrafilter Ω} [Zero Y]
    (P : (Ω → S → Y) → Asymptotic U) (f : Ω → S → Y) (g : S → Asymptotic U)
    (h : ∀ (s : S) (a b : Ω → S → Y), (∀ j, a j s = 0) → (∀ j, b j s = f j s) →
      (∀ j t, t ≠ s → b j t = a j t) → P a ≤ P b + g s) :
    P 0 - P f ≤ ∑ s, g s := by
  classical
  suffices ∀ T : Finset S, P 0 ≤ P (fun j => (T : Set S).indicator (f j)) + ∑ s ∈ T, g s by
    rw [sub_le_iff_le_add']
    simpa using this univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp; exact le_rfl
  | insert s T hs ih =>
    rw [sum_insert hs, ← add_assoc]
    refine ih.trans (add_le_add (h _ _ _ ?_ ?_ ?_) le_rfl)
    · simp [hs]
    · simp
    · intro j t ht
      simp [Set.indicator, ht]

variable {A B : Type} [Field A] [Field B] {ι : S → Type} [∀ s, Fintype (ι s)]

namespace Rig

variable {X : Type} [Finite X] (R : Rig A X ι)
  (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B)
  (s : S) (a b : S → ℕ → ℝ)

private lemma absorb (f : X → B) :
    R.body p e z a + Body.tap _ (up 0) f = R.body p e z a := by
  rw [body, add_right_comm, up_zero, Body.tap, ← Body.view_sup, sup_eq_left.mpr]
  exact (show R.tap.Has 0 f from fun _ _ h => congrArg f (R.tap_zero h)).copy_le

variable [DecidableEq S]
private def rest : Body p.lab X :=
  Body.view _ R.tap + ∑ t ∈ univ.erase s, (R.leg p e z t (a t)).atSite (up (R.top t))

private lemma sep_rest : (R.rest p e z s a).Sep :=
  (Body.sep_view R.separates).add_right _

private lemma restore (h : ∀ t, t ≠ s → b t = a t)
    {H : ℝ} (ht : R.top s = H) {g : ℕ → ℝ} (hg : b s = g) :
    R.rest p e z s a + (Leg.series _ (R.signal e z s) g).atSite (up H) = R.body p e z b := by
  rw [rest, body, add_assoc, ← ht, ← hg,
    ← sum_erase_add _ (fun t => (R.leg p e z t (b t)).atSite _) (mem_univ s)]
  congr 2
  refine sum_congr rfl fun t ht => ?_
  rw [h t (mem_erase.mp ht).1]

end Rig

variable [PenaltyTheory]

private lemma loss [CharZero B] {p : Nat.Primes} {Ω : Type} (U : Ultrafilter Ω)
    (L : Ω → LocalModel B p) (b : Ω → ℝ) (hb : ∀ j, 0 < b j) (hr : Rate U L b)
    {X : Ω → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] (R : ∀ j, Rig A (X j) ι)
    (I : S → Sector) (ht : ∀ j, (R j).Typed I)
    {H : S → ℝ} (hH : ∀ s, 0 < H s) (htop : ∀ j, (R j).top = H)
    {a m : S → ℝ} (ha : ∀ s, 0 < a s) (hm : ∀ s, 0 < m s)
    (hme : ∀ s, H s * (I s).mass / a s = m s)
    (e : A →+* B) (z : Ω → ∀ s, ι s → B)
    (hz : ∀ j s i, (L j).av (z j s i) < exp (-(a s / b j)))
    (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    mk U (fun j => (R j).charge (L j).toPriceAt e (z j) 0)
     - mk U (fun j => (R j).charge (L j).toPriceAt e (z j) (charges m α (b j) ε)) ≤
       const U (ε * ∑ s, m s * lossRate α) := by
  classical
  rw [mul_sum, map_sum]
  refine telescope (fun f => mk U fun j => (R j).charge (L j).toPriceAt e (z j) (f j))
    (fun j => charges m α (b j) ε) _ ?_
  intro s f g hf hg hgf
  have htop' (j) : (R j).top s = H s := congrFun (htop j) s
  have h := PenaltyTheory.bound U L b hr (fun j => (R j).env)
    (fun j => (R j).rest (L j).toPriceAt e (z j) s (f j))
    (I s) (fun j => (R j).signal e (z j) s)
    0 (H s) (a s) (hH s) (ha s) (fun j => charges m α (b j) ε s)
    (fun x => ε * G (m s * exp (-2*α)) x)
    (by rw [sub_zero, hme]; exact (G_continuousAt _ (hm s)).const_mul ε)
    (Eventually.of_forall fun j =>
      ⟨Rig.sep_rest ..,
       (R j).signal_typed (ht j) _ _ _,
       (R j).av_signal_lt (L j).toPriceAt e (z j) s (exp_pos _) (hz j s),
       charges_zero .., charges_mono _ _ (hb j) hε.le _,
       fun n _ k => by
         unfold charges
         rw [← mul_expect]
         exact mul_le_mul_of_nonneg_left
           (expect_pen_le (mul_pos (hm s) (exp_pos _)) (hb j) k 0) hε.le⟩)
  rw [sub_zero, hme, G_limit (hm s)] at h
  refine Eq.trans_le ?_ (h.trans_eq (congrArg (· + _) ?_))
  · apply congrArg
    funext j
    rw [(R j).restore _ _ _ s _ _ (fun _ _ => rfl) (htop' j) (hf j)]
    rfl
  · apply congrArg
    funext j
    rw [(R j).restore _ _ _ s _ _ (hgf j) (htop' j) (hg j), (R j).absorb]
    rfl

variable {K : Type} [Field K] [NumberField K]
variable {e : K →+* A} {P : PriceSystem e} (Z : Zoom P)
variable {X : ℕ → Type} (R : ∀ n, Rig A (X n) ι) [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
variable (Q : ∀ s, ι s → ℝ)

omit [PenaltyTheory] in
private lemma price_charge (v : FinPlace K) (h : P.Valid) (f : ℕ → S → ℕ → ℝ)
    (hf : ∀ n s, f n s 0 = 0) :
    (mk Z.U fun j => P.coldPrice (R (Z.b j)).trial
      (extend _ (wt Q (Z.b j)) (f (Z.b j)))) =
    mk Z.U fun j => (R (Z.b j)).charge (P.lab (Z.cold v j)) P.arena.emb
      (vars (X (Z.b j)) P.arena (wt Q (Z.b j))) (f (Z.b j)) := by
  simp_rw [← Rig.price_eq _ (P.generic_lab _) _ (hf _)]
  exact mk_eq.mpr (Z.loss_cold h v (fun n => (R n).trial) (fun n => extend _ (wt Q n) (f n)))

theorem payable [CharZero A] [IsAlgClosed A] (v : FinPlace K) (h : P.Valid)
    (I : S → Sector) (ht : ∀ n, (R n).Typed I)
    {H : S → ℝ} (hH : ∀ s, 0 < H s) (htop : ∀ n, (R n).top = H)
    {a m : S → ℝ} (ha : ∀ s, 0 < a s) (hm : ∀ s, 0 < m s)
    (hme : ∀ s, H s * (I s).mass / a s = m s)
    (hQ : ∀ s i, a s < Q s i) :
    Payable Z R Q m := by
  intro α ε hε
  rw [show (fun j => (R (Z.b j)).drop P _ _) =
          (fun j => P.coldPrice _ (extend _ (wt Q (Z.b j)) 0) - P.coldPrice _ _)
        from rfl,
      mk_sub,
      price_charge Z R Q v h (fun _ => 0) (fun _ _ => rfl),
      price_charge Z R Q v h (fun n => charges m α n ε) (fun _ _ => charges_zero ..)]
  refine loss Z.U (Z.coldLab v).lab (fun j => Z.b j) Z.b_pos_real (Z.coldLab v).rate
    (fun j => R (Z.b j)) I (fun _ => ht _) hH (fun _ => htop _) ha hm hme
    P.arena.emb (fun j => vars (X (Z.b j)) P.arena (wt Q (Z.b j))) ?_ α hε
  intro j s i
  change (P.lab (Z.cold v j)).av _ < _
  erw [av_vars (P.generic_lab _), exp_lt_exp, neg_lt_neg_iff]
  exact div_lt_div_of_pos_right (hQ ..) (Z.b_pos_real j)

end OAI.NumberTheory.Beal.PowerPrice

end
end

/- OAI/NumberTheory/Beal/ScaledModel/Series.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel

variable {K : Type} [Field K] [NumberField K] {v : OAI.NumberTheory.Transcendence.Arith.FinPlace K} {κ : ℝ}

abbrev series (Z : ScaledModel v κ) : ProbeCalculus.Series Z.U :=
  ⟨fun j => (Z.lab j.1).toPriceAt.lab⟩

end OAI.NumberTheory.Beal.ScaledModel

end
end
end
