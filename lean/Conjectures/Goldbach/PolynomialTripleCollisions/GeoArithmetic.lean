import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationHeight
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationPlaces
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationValuations
import Conjectures.Goldbach.PolynomialTripleCollisions.GeoLocal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Topology.Compactification.StoneCech

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI math 0a7d702ba75db81ba09de7600adeefcd637588c1.
The original files are identified below. Modified for version 4.36.0 by
combining sections, updating proof steps, and using explicit expressions
and standard instances. See the distributed license for details.
-/

-- Source lean/OAI/NumberTheory/Vojta/Geometry/Boundary/LogarithmicJacobian.lean
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Boundary
open OAI.NumberTheory.Transcendence.Arith
open Filter

def charge {I : Type} (v : Place ℚ) (y : I → ℚ) : ℝ := by
  classical
  exact match v with
  | .inf _ => 0
  | .fin v => if ∀ i, v.abv (y i) = 1 then 0 else Real.log (v.resPrime.val : ℝ)

def RationalLogJacobianBound : Prop :=
  ∀ (S : Type) (u : Ultrafilter S) (H : S → ℝ), Tendsto H (u : Filter S) atTop →
  ∀ (E : Type) [Field E] [Algebra ℚ E]
    (φ : E →+* Germ (u : Filter S) ℚ) (ev : E → S → ℚ),
    (∀ a, φ a = (ev a : Germ (u : Filter S) ℚ)) →
    (∀ a, ∃ C : ℝ, ∀ᶠ s in (u : Filter S), height (ev a s) ≤ C * H s) →
  ∀ (I : Type) [Fintype I] [DecidableEq I] (x : I → E),
    AlgebraicIndependent ℚ x →
    IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
  ∀ (b : Module.Basis I E Ω[E⁄ℚ]) (A : Type) [Fintype A] [Nonempty A]
    (y : A → I → E) (j : A → E),
    (∀ a, j a = b.det (fun i => dlog ℚ (y a i))) →
    (∀ a, j a ≠ 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s in (u : Filter S), ∀ c : Place ℚ → A,
      ∑ᶠ v : Place ℚ, (Real.log (v.abv (ev (j (c v)) s)) -
        charge v (fun i => ev (y (c v) i) s)) ≤ ε * H s

end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end
end

-- Source lean/OAI/NumberTheory/Vojta/Geometry/ArithmeticLimit/Basic.lean
section
section
noncomputable section

open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry

variable {ι F K : Type} [Field F] [Field K]

namespace ArithmeticLimit

def Controlled (u : Ultrafilter ι) {α : ι → Type} (ρ c : (Σ i, α i) → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in u, ∀ x, |c ⟨i, x⟩| ≤ C * ρ ⟨i, x⟩

def step {L : Type} [Field L] [NumberField L] (w : Place L) : ℝ :=
  w.base.elim 0 fun p ↦ Real.log p.val

def restrict {V : Type} [MeasurableSpace V] (G : GloballyValuedField F V) (σ : K →+* F) :
    GloballyValuedField K V where
  μ := G.μ
  abs v := (G.abs v).comp σ.injective
  nonarch v x y := by
    change G.abs v (σ (x + y)) ≤ _
    rw [map_add]
    exact G.nonarch v _ _
  integrable x := G.integrable (σ x)
  prod_eq x := G.prod_eq (σ x)
  small := G.small.imp (fun (_hc : Countable F) ↦ σ.injective.countable) id

def RationalImage (u : Ultrafilter ι) {N : ι → Type} [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    (φ : F →+* Ultrafield u N) (σ : K →+* F) : Prop :=
  ∀ x, ∃ y : ι → ℚ, Ultrafield.mk (fun i ↦ (y i : N i)) = φ (σ x)

end ArithmeticLimit

open ArithmeticLimit

structure ArithmeticLimit (u : Ultrafilter ι) (h : ι → ℝ)
    (N : ι → Type) [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    (φ : F →+* Ultrafield u N) where
  V : Type
  [meas : MeasurableSpace V]
  G : GloballyValuedField F V
  spot : V → Ultrafilter (Σ i, Place (N i))
  proj (v) : Tendsto (fun z : Σ i, Place (N i) ↦ z.1) (spot v) u
  scl : (Σ i, Place (N i)) → ℝ
  scl_pos (z) : 0 < scl z
  τ : V → ℝ
  τ_nonneg (v) : 0 ≤ τ v
  τ_meas : Measurable τ
  τ_lim (v) :
    Tendsto (fun z ↦ step z.2 / scl z) (spot v) (𝓝 (τ v)) ∨
    τ v = 0 ∧ Tendsto (fun z ↦ step z.2 / scl z) (spot v) atTop
  ρ : (Σ i, Place (N i)) → ℝ
  ρ_nonneg (z) : 0 ≤ ρ z
  ctrl {x X} (hX : Ultrafield.mk X = φ x) :
    Controlled u ρ (fun z ↦ Real.log (z.2.abv (X z.1)))
  val_lim (v) {x X} (hX : Ultrafield.mk X = φ x) :
    Tendsto (fun z ↦ Real.log (z.2.abv (X z.1)) / scl z) (spot v) (𝓝 (Real.log (G.abs v x)))
  trivial_nat (v) (n : ℕ) (hn : n ≠ 0) : G.abs v (n : F) = 1
  integral {c} (hc : Controlled u ρ c) :
    ∃ g, Integrable g G.μ ∧ (∀ v, Tendsto (fun z ↦ c z / scl z) (spot v) (𝓝 (g v))) ∧
      Tendsto (fun i ↦ (∑ᶠ w : Place (N i), w.weight * c ⟨i, w⟩) / h i) u
        (𝓝 (∫ v, g v ∂G.μ))

instance {u : Ultrafilter ι} {h : ι → ℝ} {N : ι → Type} [∀ i, Field (N i)]
    [∀ i, NumberField (N i)] {φ : F →+* Ultrafield u N} (L : ArithmeticLimit u h N φ) :
    MeasurableSpace L.V := L.meas

def ArithmeticLimit.Jacobian {u : Ultrafilter ι} {h : ι → ℝ} {N : ι → Type} [∀ i, Field (N i)]
    [∀ i, NumberField (N i)] {φ : F →+* Ultrafield u N} (L : ArithmeticLimit u h N φ) : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (σ : K →+* F), RationalImage u φ σ →
    (restrict L.G σ).Steps L.τ ∧ (restrict L.G σ).LogJac ℚ L.τ

def ArithmeticLimitTheorem : Prop :=
  ∀ {ι F : Type} [Field F] [Countable F] (u : Ultrafilter ι) (h : ι → ℝ)
    (N : ι → Type) [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    (φ : F →+* Ultrafield u N),
    Tendsto h u atTop →
    (∀ x, ∃ C : ℝ, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * h i) →
    ∃ L : ArithmeticLimit u h N φ, L.Jacobian

end OAI.NumberTheory.Vojta.Geometry
end
end
end

-- Source lean/OAI/NumberTheory/Vojta/Geometry/ArithmeticLimit/Places.lean
section
section
noncomputable section

open Filter Set MeasureTheory Topology

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

variable {ι : Type} (u : Ultrafilter ι) (α : ι → Type)

structure Weights (X : Type) where
  val : X → ℝ
  fin : Function.HasFiniteSupport val
  nn : ∀ x, 0 ≤ val x
  total : ∑ᶠ x, val x = 1

abbrev Spot := {v : Ultrafilter (Σ i, α i) // v.map Sigma.fst = u}

variable {u α}

lemma Spot.tendsto_fst (v : Spot u α) : Tendsto (Sigma.fst (β := α)) v.val u :=
  le_of_eq (congrArg (fun w : Ultrafilter ι ↦ (w : Filter ι)) v.prop)

private lemma map_cont {X Y : Type} (f : X → Y) : Continuous (Ultrafilter.map f) := by
  refine (continuous_ultrafilter_extend (pure ∘ f)).congr fun v ↦ ?_
  exact ultrafilter_extend_eq_iff.mpr ((v.map f).tendsto_pure_self.comp tendsto_map)

local instance : CompactSpace (Spot u α) :=
  isCompact_iff_compactSpace.mp (isClosed_eq (map_cont _) continuous_const).isCompact

open OAI.MeasureTheory

private lemma Weights.mul_fin {X : Type} (w : Weights X) (f : X → ℝ) :
    Function.HasFiniteSupport (fun x ↦ w.val x * f x) :=
  w.fin.subset (Function.support_mul_subset_left ..)

private def Weights.stage {X : Type} [TopologicalSpace X] (w : Weights X) : WeakLimit.Stage X where
  mean :=
   { toFun := fun f ↦ ∑ᶠ x, w.val x * f x
     map_add' := fun f g ↦ by
       rw [← finsum_add_distrib (w.mul_fin f) (w.mul_fin g)]
       exact finsum_congr fun x ↦ mul_add ..
     map_smul' := fun r f ↦ by
       change (∑ᶠ x, w.val x * (r * f x)) = r * _
       rw [mul_finsum]
       exact finsum_congr fun x ↦ mul_left_comm .. }
  const c := by
    change ∑ᶠ x, w.val x * c = _
    rw [← finsum_mul, w.total, one_mul]
  good := Set.univ
  upper f := by
    let y := ∑ᶠ x, w.val x * f x
    change ∃ x ∈ Set.univ, y ≤ f x
    by_contra! h
    have : 0 < ∑ᶠ x, w.val x * (y - f x) := by
      have : ∃ x, 0 < w.val x := by
        by_contra! h'
        have := w.total
        simp_rw [show ∀ x, w.val x = 0 from fun x ↦ (h' x).antisymm (w.nn x)] at this
        simp at this
      exact finsum_pos (fun x ↦ mul_nonneg (w.nn x) (sub_nonneg.mpr (h x trivial).le))
        (this.imp fun x hx ↦ mul_pos hx (sub_pos.mpr (h x trivial))) (w.mul_fin _)
    simp only [mul_sub] at this
    rw [finsum_sub_distrib (w.mul_fin _) (w.mul_fin _), ← finsum_mul, w.total, one_mul] at this
    exact lt_irrefl y (sub_pos.mp this)

private lemma exists_continuous_limit (f : (Σ i, α i) → ℝ) (C : ℝ)
    (h : ∀ᶠ i in u, ∀ x, |f ⟨i, x⟩| ≤ C) :
    ∃ g : C(Spot u α, ℝ), ∀ v : Spot u α, Tendsto f v.val (𝓝 (g v)) := by
  let X := Icc (-|C|) |C|
  let f' : _ → X := fun a ↦ ⟨max (-|C|) (min |C| (f a)), le_max_left ..,
    max_le ((neg_nonpos.mpr (abs_nonneg _)).trans (abs_nonneg _)) (min_le_left ..)⟩
  let g : C(Spot u α, ℝ) := ⟨fun v ↦ (Ultrafilter.extend f' v.val).val,
    continuous_subtype_val.comp ((continuous_ultrafilter_extend f').comp continuous_subtype_val)⟩
  refine ⟨g, fun v ↦ ((continuous_subtype_val.tendsto _).comp
    (show Tendsto f' v.val (𝓝 (Ultrafilter.extend f' v.val)) from
      ultrafilter_extend_eq_iff.mp rfl)).congr' ?_⟩
  filter_upwards [v.tendsto_fst.eventually h] with a ha
  have ⟨h1, h2⟩ := abs_le.mp ((ha a.snd).trans (le_abs_self C))
  change max _ (min _ (f a)) = f a
  rw [min_eq_right h2, max_eq_right h1]

theorem exists_spot_measure [MeasurableSpace (Spot u α)] [BorelSpace (Spot u α)]
    (w : ∀ i, Weights (α i)) :
    ∃ μ : Measure (Spot u α), IsProbabilityMeasure μ ∧
      ∀ (f : (Σ i, α i) → ℝ) (C : ℝ), (∀ᶠ i in u, ∀ x, |f ⟨i, x⟩| ≤ C) →
      ∃ g : Spot u α → ℝ, Continuous g ∧ Integrable g μ ∧
        (∀ v : Spot u α, Tendsto f v.val (𝓝 (g v))) ∧
        Tendsto (fun i ↦ ∑ᶠ x, (w i).val x * f ⟨i, x⟩) u (𝓝 (∫ v, g v ∂μ)) := by
  let : ∀ i, TopologicalSpace (α i) := fun _ ↦ ⊥
  let : ∀ i, DiscreteTopology (α i) := fun _ ↦ ⟨rfl⟩
  let L : (∀ i, α i) → Spot u α := fun x ↦ ⟨u.map fun i ↦ ⟨i, x i⟩,
    (Ultrafilter.map_map ..).trans (Ultrafilter.map_id _)⟩
  obtain ⟨μ, hμ, ht, -⟩ := WeakLimit.exists_measure (fun i ↦ (w i).stage) u L isClosed_univ (by simp)
  refine ⟨μ, hμ, fun f C h ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_continuous_limit f C h
  refine ⟨g, g.continuous, ?_, hg, ?_⟩
  · refine (integrable_const C).mono' g.continuous.aestronglyMeasurable
      (Eventually.of_forall fun v ↦ ?_)
    exact le_of_tendsto (hg v).norm ((v.tendsto_fst.eventually h).mono fun a ha ↦ ha a.snd)
  exact ht g (fun i ↦ ⟨fun x ↦ f ⟨i, x⟩, continuous_of_discreteTopology⟩)
    (fun x ↦ (hg (L x)).comp tendsto_map)

private def Weights.mix {X : Type} (p q : Weights X) : Weights X where
  val x := (p.val x + q.val x) / 2
  fin := (p.fin.union q.fin).subset (by
    intro x hx
    contrapose! hx
    simp only [Function.mem_support, Set.mem_union, ne_eq, not_not, not_or] at *
    simp [hx])
  nn x := div_nonneg (add_nonneg (p.nn x) (q.nn x)) (by norm_num)
  total := by
    simp only [div_eq_mul_inv, ← finsum_mul, finsum_add_distrib p.fin q.fin, p.total, q.total]
    norm_num

private lemma Weights.exists_mix {X : Type} (p : ℕ → Weights X) (n : ℕ) :
    ∃ q : Weights X, ∀ m < n, ∀ x, (p m).val x ≤ 2 ^ (m+1) * q.val x := by
  induction n generalizing p with
  | zero => exact ⟨p 0, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih (fun i ↦ p (i+1))
    refine ⟨(p 0).mix q, fun m hm x ↦ ?_⟩
    cases m with
    | zero => simp only [mix, zero_add, pow_one]; linarith [q.nn x]
    | succ m =>
      refine (hq m (by omega) x).trans ?_
      rw [pow_succ _ (m+1), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [mix]
      linarith [(p 0).nn x]

private lemma Weights.exists_normalize {X : Type} [Nonempty X] (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hf' : Function.HasFiniteSupport f) :
    ∃ p : Weights X, ∀ x, f x = (∑ᶠ y, f y) * p.val x := by
  classical
  by_cases h : ∃ x, 0 < f x
  · let t := ∑ᶠ y, f y
    have ht : 0 < t := finsum_pos hf h hf'
    refine ⟨⟨fun x ↦ f x * t⁻¹, hf'.subset (Function.support_mul_subset_left ..),
      fun x ↦ mul_nonneg (hf x) (by positivity), ?_⟩, ?_⟩
    · rw [← finsum_mul, mul_inv_cancel₀ ht.ne']
    intro x
    change f x = t * (f x * t⁻¹)
    rw [mul_left_comm, mul_inv_cancel₀ ht.ne', mul_one]
  · have he : ∀ x, f x = 0 := fun x ↦ le_antisymm (le_of_not_gt (fun hx ↦ h ⟨x, hx⟩)) (hf x)
    let x := Classical.arbitrary X
    exact ⟨⟨fun y ↦ if y = x then 1 else 0,
      (Set.finite_singleton x).subset (by simp [Set.subset_def]), fun y ↦ by split <;> norm_num,
      by rw [finsum_eq_single _ x (fun y hy ↦ ite_eq_right hy), ite_eq_left rfl]⟩, by simp [he]⟩

private lemma exists_density [∀ i, Nonempty (α i)]
    (h : ι → ℝ) (hlim : Tendsto h u atTop)
    (b : (Σ i, α i) → ℝ) (pos : ∀ z, 0 < b z)
    {J : Type} [Nonempty J] [Countable J] (c : J → (Σ i, α i) → ℝ)
    (fin : ∀ j i, Function.HasFiniteSupport (fun x ↦ c j ⟨i, x⟩))
    (bd : ∀ j, ∃ C : ℝ, ∀ᶠ i in u, ∑ᶠ x, b ⟨i, x⟩ * |c j ⟨i, x⟩| ≤ C * h i) :
    ∃ (w : ∀ i, Weights (α i)) (ρ : (Σ i, α i) → ℝ), (∀ z, 0 ≤ ρ z) ∧
      (∀ᶠ i in u, ∀ x, (w i).val x = b ⟨i, x⟩ * ρ ⟨i, x⟩ / h i) ∧
      ∀ j, Controlled u ρ (c j) := by
  obtain ⟨e, he⟩ := exists_surjective_nat J
  let f i j (x : α i) := b ⟨i, x⟩ * |c j ⟨i, x⟩|
  have fn i j x : 0 ≤ f i j x := mul_nonneg (pos _).le (abs_nonneg _)
  have ff i j : Function.HasFiniteSupport (f i j) :=
    (fin j i).subset fun x hx hz ↦ hx (by simp [f, hz])
  choose q hq using fun i j ↦ Weights.exists_normalize (f i j) (fn i j) (ff i j)
  choose w hw using fun i ↦ Weights.exists_mix (fun m ↦ q i (e m)) ⌊h i⌋₊
  let ρ (z : Σ i, α i) := |h z.fst| * (w z.fst).val z.snd / b z
  refine ⟨w, ρ, fun z ↦ div_nonneg (mul_nonneg (abs_nonneg _) ((w _).nn _)) (pos _).le, ?_, ?_⟩
  · filter_upwards [hlim.eventually (eventually_gt_atTop 0)] with i hi x
    simp only [ρ, mul_div_cancel₀ _ (pos ⟨i, x⟩).ne', abs_of_pos hi]
    field_simp
  intro j
  obtain ⟨m, rfl⟩ := he j
  obtain ⟨C, hC⟩ := bd (e m)
  refine ⟨2^(m+1) * |C|, by positivity, ?_⟩
  filter_upwards [hC, (tendsto_nat_floor_atTop.comp hlim).eventually
    (eventually_gt_atTop m)] with i hCi hi x
  apply (mul_le_mul_iff_right₀ (pos ⟨i, x⟩)).mp
  calc
    _ = _ := hq i (e m) x
    _ ≤ (|C| * |h i|) * (2^(m+1) * (w i).val x) := by
      exact mul_le_mul (hCi.trans (by rw [← abs_mul]; exact le_abs_self _))
        (hw i m hi x) ((q _ _).nn _) (by positivity)
    _ = _ := by
      simp only [ρ]
      field_simp [(pos ⟨i, x⟩).ne']

theorem exists_scaled_measure [∀ i, Nonempty (α i)]
    [MeasurableSpace (Spot u α)] [BorelSpace (Spot u α)]
    (h : ι → ℝ) (hlim : Tendsto h u atTop)
    (b : (Σ i, α i) → ℝ) (pos : ∀ z, 0 < b z)
    {J : Type} [Nonempty J] [Countable J] (c : J → (Σ i, α i) → ℝ)
    (fin : ∀ j i, Function.HasFiniteSupport (fun x ↦ c j ⟨i, x⟩))
    (bd : ∀ j, ∃ C : ℝ, ∀ᶠ i in u, ∑ᶠ x, b ⟨i, x⟩ * |c j ⟨i, x⟩| ≤ C * h i) :
    ∃ (ρ s : (Σ i, α i) → ℝ) (μ : Measure (Spot u α)), IsProbabilityMeasure μ ∧
      (∀ z, 0 ≤ ρ z) ∧ (∀ z, ρ z ≤ s z) ∧ (∀ z, 0 < s z) ∧
      (∀ j, Controlled u ρ (c j)) ∧
      ∀ d, Controlled u ρ d →
        ∃ g : Spot u α → ℝ, Integrable g μ ∧
          (∀ v : Spot u α, Tendsto (fun z ↦ d z / s z) v.val (𝓝 (g v))) ∧
          Tendsto (fun i ↦ (∑ᶠ x, b ⟨i, x⟩ * d ⟨i, x⟩) / h i) u
            (𝓝 (∫ v, g v ∂μ)) := by
  obtain ⟨w, ρ, nρ, hw, ctrl⟩ := exists_density h hlim b pos c fin bd
  let s z := if 0 < ρ z then ρ z else 1
  have ge z : ρ z ≤ s z := by unfold s; split <;> linarith
  have gt z : 0 < s z := by unfold s; split <;> linarith
  obtain ⟨μ, hμ, ht⟩ := exists_spot_measure (u := u) w
  refine ⟨ρ, s, μ, hμ, nρ, ge, gt, ctrl, ?_⟩
  rintro d ⟨C, nC, hC⟩
  obtain ⟨g, -, hint, hlim, hglobal⟩ := ht (fun z ↦ d z / s z) C (by
    filter_upwards [hC] with i hi x
    rw [abs_div, abs_of_pos (gt _), div_le_iff₀ (gt _)]
    exact (hi x).trans (mul_le_mul_of_nonneg_left (ge _) nC))
  refine ⟨g, hint, hlim, hglobal.congr' ?_⟩
  filter_upwards [hC, hw] with i hi hm
  rw [div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun x ↦ ?_
  rw [hm]
  rcases (nρ ⟨i, x⟩).eq_or_lt with hz|hp
  · have hd := hi x
    rw [← hz, mul_zero, abs_nonpos_iff] at hd
    simp [hd]
  · rw [show s ⟨i, x⟩ = ρ ⟨i, x⟩ from ite_eq_left hp, div_eq_mul_inv]
    field_simp

end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end
end

-- Source lean/OAI/NumberTheory/Vojta/Geometry/ArithmeticLimit/Density.lean
section
section
noncomputable section

open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

variable {ι : Type} {u : Ultrafilter ι}

namespace Controlled
variable {α : ι → Type} {ρ c d : (Σ i, α i) → ℝ}

lemma zero : Controlled u ρ (fun _ ↦ 0) :=
  ⟨0, le_rfl, by simp⟩

lemma mono (hc : Controlled u ρ c)
    (h : ∀ᶠ i in u, ∀ x, |d ⟨i, x⟩| ≤ |c ⟨i, x⟩|) :
    Controlled u ρ d := by
  obtain ⟨C, nC, hC⟩ := hc
  exact ⟨C, nC, (h.and hC).mono fun _ hi x ↦ (hi.1 x).trans (hi.2 x)⟩

lemma abs (hc : Controlled u ρ c) : Controlled u ρ (fun z ↦ |c z|) :=
  hc.mono (by simp)

lemma neg (hc : Controlled u ρ c) : Controlled u ρ (fun z ↦ - c z) :=
  hc.mono (by simp)

lemma add (hc : Controlled u ρ c) (hd : Controlled u ρ d) :
    Controlled u ρ (fun z ↦ c z + d z) := by
  obtain ⟨C, nC, hC⟩ := hc
  obtain ⟨D, nD, hD⟩ := hd
  refine ⟨C + D, add_nonneg nC nD, ?_⟩
  filter_upwards [hC, hD] with i hc hd x
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add (hc _) (hd _))

lemma sub (hc : Controlled u ρ c) (hd : Controlled u ρ d) :
    Controlled u ρ (fun z ↦ c z - d z) := by
  simpa only [sub_eq_add_neg] using hc.add hd.neg

lemma const_mul (a : ℝ) (hc : Controlled u ρ c) :
    Controlled u ρ (fun z ↦ a * c z) := by
  obtain ⟨C, nC, hC⟩ := hc
  refine ⟨|a| * C, mul_nonneg (abs_nonneg _) nC, hC.mono fun i hi x ↦ ?_⟩
  rw [mul_assoc, abs_mul]
  exact mul_le_mul_of_nonneg_left (hi _) (abs_nonneg _)

variable {J : Type*} [Fintype J] {f : J → (Σ i, α i) → ℝ}

lemma sum (hf : ∀ j, Controlled u ρ (f j)) : Controlled u ρ (fun z ↦ ∑ j, f j z) := by
  choose C nC hC using hf
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ ↦ nC j), ?_⟩
  filter_upwards [eventually_all.mpr hC] with i hi x
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ ↦ hi j x)

lemma cases (hf : ∀ j, Controlled u ρ (f j))
    (h : ∀ᶠ i in u, ∀ x, d ⟨i, x⟩ = 0 ∨ ∃ j, |d ⟨i, x⟩| ≤ |f j ⟨i, x⟩|) :
    Controlled u ρ d := by
  apply (sum fun j ↦ (hf j).abs).mono
  filter_upwards [h] with i hi x
  rcases hi x with hz|⟨j, hj⟩
  · rw [hz, abs_zero]
    exact abs_nonneg _
  · exact hj.trans ((Finset.single_le_sum (f := fun j ↦ |f j ⟨i, x⟩|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (le_abs_self _))

lemma select (hf : ∀ j, Controlled u ρ (f j)) (g : (Σ i, α i) → J) :
    Controlled u ρ (fun z ↦ f (g z) z) :=
  cases hf (Eventually.of_forall fun _ _ ↦ Or.inr ⟨_, le_rfl⟩)

lemma iSup [Nonempty J] (hf : ∀ j, Controlled u ρ (f j)) :
    Controlled u ρ (fun z ↦ ⨆ j, f j z) := by
  apply cases hf
  exact Eventually.of_forall fun i x ↦ Or.inr
    ((exists_eq_ciSup_of_finite (f := fun j ↦ f j ⟨i, x⟩)).imp fun j hj ↦ by rw [hj])

end Controlled

def Ticks (d x : ℝ) : Prop :=
  0 < d → ∃ n : ℤ, Real.log x = n * d

namespace Ticks

variable {d x : ℝ}

lemma le_abs_log (h : Ticks d x) (hx : 0 < x) (hne : x ≠ 1) : d ≤ |Real.log x| := by
  by_cases hd : 0 < d
  · obtain ⟨n, hn⟩ := h hd
    have h0 : n ≠ 0 := by
      rintro rfl
      exact hne (by rw [← Real.exp_log hx, hn]; simp)
    rw [hn, abs_mul, abs_of_pos hd]
    refine le_mul_of_one_le_left hd.le ?_
    exact_mod_cast show (1 : ℤ) ≤ |n| from Int.add_one_le_iff.mpr (abs_pos.mpr h0)
  · exact (le_of_not_gt hd).trans (abs_nonneg _)

end Ticks

section NumberField
variable {K : Type} [Field K] [NumberField K]

lemma step_nonneg (w : Place K) : 0 ≤ step w := by
  cases w with
  | inf _ => exact le_rfl
  | fin v => exact Real.log_nonneg (by exact_mod_cast v.resPrime.prop.one_lt.le)

lemma step_comap {L : Type} [Field L] [NumberField L] (f : K →+* L) (w : Place L) :
    step (w.comap f) = step w := by simp [step]

lemma ticks_fin (w : FinPlace K) (x : K) :
    Ticks (Real.log w.resPrime.val / w.e) (w.abv x) := by
  intro _
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  have hp : 0 < (w.resPrime.val : ℝ) := by exact_mod_cast w.resPrime.prop.pos
  rw [w.abv_eq_step hx, Real.log_zpow, FinPlace.step, Real.log_rpow hp,
    mul_comm ((w.e : ℝ)⁻¹), ← div_eq_mul_inv]
  exact ⟨_, rfl⟩

lemma ticks_rat (w : Place ℚ) (x : ℚ) : Ticks (step w) (w.abv x) := by
  cases w with
  | inf _ => exact fun h ↦ (lt_irrefl (0 : ℝ) h).elim
  | fin v =>
    have he : v.e = 1 := (mul_eq_one.mp (Place.fin v).rat_deg).1
    exact (show Real.log v.resPrime.val / v.e = step (.fin v) by rw [he]; simp [step]) ▸
      ticks_fin v x

lemma ticks_ratCast (w : Place K) (x : ℚ) : Ticks (step w) (w.abv (x : K)) := by
  have h := ticks_rat (w.comap (algebraMap ℚ K)) x
  rw [step_comap, Place.abv_comap] at h
  exact h

end NumberField

variable {F : Type} [Field F] {h : ι → ℝ} {N : ι → Type}
    [∀ i, Field (N i)] [∀ i, NumberField (N i)] {φ : F →+* Ultrafield u N}
    (L : ArithmeticLimit u h N φ)

lemma step_lim {v : L.V} (hv : 0 < L.τ v) :
    Tendsto (fun z ↦ step z.2 / L.scl z) (L.spot v) (𝓝 (L.τ v)) :=
  (L.τ_lim v).resolve_right (fun h ↦ hv.ne' h.1)

lemma eventual_fin {v : L.V} (hv : 0 < L.τ v) :
    ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v, ¬ z.2.IsInf := by
  filter_upwards [(L.step_lim hv).eventually (lt_mem_nhds hv)] with z hz h
  simp [step, show z.2.base = none from h] at hz

lemma ticks_of_limit (v : L.V) {x X} (hX : Ultrafield.mk X = φ x)
    {d : ((Σ i, Place (N i))) → ℝ} {t : ℝ}
    (hd : Tendsto (fun z ↦ d z / L.scl z) (L.spot v) (𝓝 t))
    (htick : ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v, Ticks (d z) (z.2.abv (X z.1))) :
    Ticks t (L.G.abs v x) := by
  intro ht
  obtain ⟨n, hn⟩ := Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto
    ((L.val_lim v hX).div hd ht.ne') (by
      filter_upwards [hd.eventually (lt_mem_nhds ht), htick] with z hz hi
      obtain ⟨n, hn⟩ := hi ((div_pos_iff_of_pos_right (L.scl_pos z)).mp hz)
      exact ⟨n, (eq_div_iff hz.ne').mpr (by dsimp only; rw [hn, mul_div_assoc])⟩)
  exact ⟨n, (div_eq_iff ht.ne').mp hn.symm⟩

lemma ticks_rational {K : Type} [Field K] {σ : K →+* F}
    (hσ : RationalImage u φ σ) (v : L.V) (x : K) :
    Ticks (L.τ v) (L.G.abs v (σ x)) := by
  obtain ⟨X, hX⟩ := hσ x
  exact fun ht ↦ L.ticks_of_limit v hX (d := fun z ↦ step z.2) (L.step_lim ht)
    (Eventually.of_forall fun _ ↦ ticks_ratCast _ _) ht

lemma eventual_pos (v : L.V) {x X} (hX : Ultrafield.mk X = φ x) (hx : x ≠ 0) :
    ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v, 0 < z.2.abv (X z.1) :=
  ((L.proj v).eventually (Ultrafield.mk_ne_zero.mp
    (hX ▸ (map_ne_zero φ).mpr hx))).mono fun z hz ↦ z.2.abv.pos hz

lemma eventual_unit_of_lt (v : L.V) {x X} (hX : Ultrafield.mk X = φ x) (hx : x ≠ 0)
    {d : ((Σ i, Place (N i))) → ℝ} {t : ℝ}
    (ht : |Real.log (L.G.abs v x)| < t)
    (hd : ∀ᶠ z in L.spot v, t ≤ d z / L.scl z)
    (htick : ∀ᶠ z in L.spot v, Ticks (d z) (z.2.abv (X z.1))) :
    ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v, z.2.abv (X z.1) = 1 := by
  filter_upwards [L.eventual_pos v hX hx, hd, htick,
    (L.val_lim v hX).abs.eventually (gt_mem_nhds ht)] with z hp hz hi h
  rw [abs_div, abs_of_pos (L.scl_pos z)] at h
  exact not_not.mp fun hn ↦ ((div_lt_div_iff_of_pos_right (L.scl_pos z)).mp
    (h.trans_le hz)).not_ge (hi.le_abs_log hp hn)

lemma eventual_nonunit (v : L.V) {x X} (hX : Ultrafield.mk X = φ x)
    (hne : L.G.abs v x ≠ 1) :
    ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v, z.2.abv (X z.1) ≠ 1 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, Ultrafield.mk_eq_zero] at hX
    filter_upwards [(L.proj v).eventually hX] with z hz
    simp [hz]
  have hl : Real.log (L.G.abs v x) ≠ 0 :=
    fun e ↦ hne (by rw [← Real.exp_log ((L.G.abs v).pos hx), e, Real.exp_zero])
  filter_upwards [(L.val_lim v hX).eventually (compl_singleton_mem_nhds hl)] with z hz h
  exact hz (by simp [h])

lemma eventual_unit_iff (v : L.V) {x X} (hX : Ultrafield.mk X = φ x)
    {d : ((Σ i, Place (N i))) → ℝ} {t : ℝ}
    (hd : Tendsto (fun z ↦ d z / L.scl z) (L.spot v) (𝓝 t)) (ht : 0 < t)
    (htick : ∀ᶠ z in L.spot v, Ticks (d z) (z.2.abv (X z.1))) :
    ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v, z.2.abv (X z.1) = 1 ↔ L.G.abs v x = 1 := by
  by_cases he : L.G.abs v x = 1
  · have hx : x ≠ 0 := by rintro rfl; simp at he
    simp only [he, iff_true]
    obtain ⟨r, rp, hr⟩ := exists_between ht
    exact L.eventual_unit_of_lt v hX hx (by simpa [he] using rp)
      (hd.eventually (le_mem_nhds hr)) htick
  · simpa only [he, iff_false] using L.eventual_nonunit v hX he

lemma total_limit {c} (hc : Controlled u L.ρ c) {g : L.V → ℝ}
    (hg : ∀ v, Tendsto (fun z ↦ c z / L.scl z) (L.spot v) (𝓝 (g v))) :
    Integrable g L.G.μ ∧
    Tendsto (fun i ↦ (∑ᶠ w : Place (N i), w.weight * c ⟨i, w⟩) / h i) u
      (𝓝 (∫ v, g v ∂L.G.μ)) := by
  obtain ⟨g', hint, hg', ht⟩ := L.integral hc
  have he : g = g' := funext fun v ↦ tendsto_nhds_unique (hg v) (hg' v)
  exact he.symm ▸ And.intro hint ht

end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end
end

-- Source lean/OAI/NumberTheory/Vojta/Geometry/ArithmeticLimit/Construction.lean
section
noncomputable section

open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

section NumberField

variable {K : Type} [Field K] [NumberField K]

lemma abs_log_sum (x : K) :
    ∑ᶠ v : Place K, v.weight * |Real.log (v.abv x)| = 2 * height x := by
  rw [← add_zero (∑ᶠ _, _), ← Place.product_formula x, ← finsum_add_distrib,
    height, affineHeight_eq (Set.finite_range _), Place.logHeight_eq _ (Set.finite_range _),
    mul_finsum]
  · refine finsum_congr fun v ↦ ?_
    let f (o : Option Unit) := v.abv (o.elim 1 fun _ ↦ x)
    have hd : (⨆ o, f o) = max 1 (v.abv x) := by
      apply le_antisymm
      · apply ciSup_le
        rintro (_|_) <;> simp [f]
      · exact max_le
          (by simpa [f] using le_ciSup (Set.finite_range f).bddAbove none)
          (le_ciSup (Set.finite_range f).bddAbove (some ()))
    rw [hd]
    rcases le_total 1 (v.abv x) with h|h
    · rw [max_eq_right h, abs_of_nonneg (Real.log_nonneg h)]
      ring
    · rw [max_eq_left h, abs_of_nonpos (Real.log_nonpos (v.abv.nonneg _) h), Real.log_one]
      ring
  · exact (Place.hasFiniteSupport_log x).subset fun v hv h ↦ hv (by simp [h])
  · exact (Place.hasFiniteSupport_log x).subset fun v hv h ↦ hv (by simp [h])

private lemma rpow_add (w : Place K) (x y : K) {p : ℝ} (hp : 0 ≤ p) :
    (w.abv (x + y)) ^ p ≤ max (1 ^ p : ℝ) (w.abv ((2 : ℕ) : K) ^ p) *
      max (w.abv x ^ p) (w.abv y ^ p) := by
  rw [← Real.rpow_max zero_le_one (w.abv.nonneg _) hp,
    ← Real.rpow_max (w.abv.nonneg _) (w.abv.nonneg _) hp]
  have hm : 0 ≤ max (w.abv x) (w.abv y) := le_max_of_le_left (w.abv.nonneg _)
  rw [← Real.mul_rpow (le_max_of_le_left zero_le_one) hm]
  refine Real.rpow_le_rpow (w.abv.nonneg _) ?_ hp
  cases w with
  | inf v =>
    rw [show (Place.inf v).abv ((2 : ℕ) : K) = 2 by exact (v.map_natCast _).trans (by norm_num),
      max_eq_right (by norm_num), two_mul]
    exact ((Place.inf v).abv.add_le x y).trans (add_le_add (le_max_left ..) (le_max_right ..))
  | fin v => exact (v.isNonarchimedean _ _).trans (le_mul_of_one_le_left hm (le_max_left ..))

end NumberField

variable {ι F : Type} [Field F] {u : Ultrafilter ι} {N : ι → Type}
    [∀ i, Field (N i)] [∀ i, NumberField (N i)]

private lemma makeAbs (φ : F →+* Ultrafield u N)
    (s : ((Σ i, Place (N i))) → ℝ) (hs : ∀ z, 0 < s z) (v : (Spot u (fun i ↦ Place (N i)))) (l : F → ℝ)
    (h : ∀ {x X}, Ultrafield.mk X = φ x →
      Tendsto (fun z ↦ Real.log (z.2.abv (X z.1)) / s z) v.val (𝓝 (l x)))
    (hn : ∀ n : ℕ, l n = 0) :
    ∃ a : AbsoluteValue F ℝ, IsNonarchimedean a ∧
      (∀ x, Real.log (a x) = l x) ∧ ∀ n : ℕ, n ≠ 0 → a (n : F) = 1 := by
  classical
  let f x := if x = 0 then 0 else Real.exp (l x)
  have ht {x X} (hX : Ultrafield.mk X = φ x) :
      Tendsto (fun z ↦ z.2.abv (X z.1) ^ (s z)⁻¹) v.val (𝓝 (f x)) := by
    unfold f
    split
    next hx =>
      subst x
      rw [map_zero, Ultrafield.mk_eq_zero] at hX
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [v.tendsto_fst.eventually hX] with z hz
      rw [hz, map_zero, Real.zero_rpow (inv_ne_zero (hs z).ne')]
    next hx =>
      refine (h hX).rexp.congr' ?_
      have : Ultrafield.mk (u := u) X ≠ 0 := hX ▸ (map_ne_zero φ).mpr hx
      filter_upwards [v.tendsto_fst.eventually (Ultrafield.mk_ne_zero.mp this)] with z hz
      rw [Real.rpow_def_of_pos (z.2.abv.pos hz), div_eq_mul_inv]
  let := φ.charZero
  have nneg x : 0 ≤ f x := by unfold f; split <;> positivity
  have trivial (n : ℕ) (hne : n ≠ 0) : f (n : F) = 1 := by simp [f, hn, hne]
  have hrep x := ht (Ultrafield.mk_rep (φ x))
  have nonarch : IsNonarchimedean f := by
    intro x y
    have h2 := ht (show Ultrafield.mk ((2 : ℕ) : ∀ i, N i) = φ ((2 : ℕ) : F) by
      rw [map_natCast, map_natCast])
    rw [trivial 2 (by decide)] at h2
    have hr := ((tendsto_const_nhds (x := (1 : ℝ))).max h2).mul ((hrep x).max (hrep y))
    rw [max_self, one_mul] at hr
    refine le_of_tendsto_of_tendsto' (ht (X := (φ x).rep + (φ y).rep) (by simp))
      hr (fun z ↦ ?_)
    exact (rpow_add _ _ _ (inv_nonneg.mpr (hs z).le)).trans (by rw [Real.one_rpow]; rfl)
  refine ⟨⟨⟨f, ?_⟩, nneg, fun x ↦ by simp [f], fun _ _ ↦ nonarch.add_le nneg⟩,
    nonarch, ?_, trivial⟩
  · intro x y
    refine tendsto_nhds_unique (ht (X := (φ x).rep * (φ y).rep) (by simp))
      (((hrep x).mul (hrep y)).congr fun z ↦ ?_)
    rw [Pi.mul_apply, map_mul, Real.mul_rpow (z.2.abv.nonneg _) (z.2.abv.nonneg _)]
  · intro x
    change Real.log (f x) = _
    by_cases hx : x = 0
    · simpa [hx, f] using (hn 0).symm
    simp [f, hx]

private lemma makeTau [MeasurableSpace (Spot u (fun i ↦ Place (N i)))] [BorelSpace (Spot u (fun i ↦ Place (N i)))]
    (s : ((Σ i, Place (N i))) → ℝ) (hs : ∀ z, 0 < s z) :
    ∃ τ : (Spot u (fun i ↦ Place (N i))) → ℝ, (∀ v, 0 ≤ τ v) ∧ Measurable τ ∧
      ∀ v : (Spot u (fun i ↦ Place (N i))),
        Tendsto (fun z ↦ step z.2 / s z) v.val (𝓝 (τ v)) ∨
        τ v = 0 ∧ Tendsto (fun z ↦ step z.2 / s z) v.val atTop := by
  let f z := ENNReal.ofReal (step z.2 / s z)
  let g (v : (Spot u (fun i ↦ Place (N i)))) := Ultrafilter.extend f v.val
  refine ⟨fun v ↦ (g v).toReal, fun _ ↦ ENNReal.toReal_nonneg,
    ENNReal.measurable_toReal.comp ((continuous_ultrafilter_extend f).comp
      continuous_subtype_val).measurable, fun v ↦ ?_⟩
  have h : Tendsto f v.val (𝓝 (g v)) := ultrafilter_extend_eq_iff.mp rfl
  by_cases ht : g v = ⊤
  · simp only [ht] at h ⊢
    refine Or.inr ⟨rfl, tendsto_atTop.2 fun r ↦ ?_⟩
    filter_upwards [h.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := r)))] with z hz
    exact le_of_not_gt fun hr ↦ (ENNReal.ofReal_le_ofReal hr.le).not_gt hz
  · exact Or.inl (((ENNReal.tendsto_toReal ht).comp h).congr fun z ↦
      ENNReal.toReal_ofReal (div_nonneg (step_nonneg _) (hs z).le))

theorem construct [Countable F] (h : ι → ℝ) (φ : F →+* Ultrafield u N)
    (hl : Tendsto h u atTop)
    (bd : ∀ x, ∃ C : ℝ, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * h i) :
    Nonempty (ArithmeticLimit u h N φ) := by
  let := borel (Spot u (fun i ↦ Place (N i)))
  have : BorelSpace (Spot u (fun i ↦ Place (N i))) := ⟨rfl⟩
  have : ∀ i, Nonempty (Place (N i)) := fun i ↦ ⟨.inf (Classical.arbitrary _)⟩
  let c : F ⊕ ℕ → ((Σ i, Place (N i))) → ℝ := Sum.elim
    (fun x z ↦ Real.log (z.2.abv ((φ x).rep z.1)))
    (fun n z ↦ h z.1 * Real.log (z.2.abv (n : N z.1)))
  have fin : ∀ j i, Function.HasFiniteSupport (fun w ↦ c j ⟨i, w⟩) := by
    rintro (x|n) i
    · exact Place.hasFiniteSupport_log ((φ x).rep i)
    · exact (Place.hasFiniteSupport_log (n : N i)).subset (Function.support_mul_subset_right ..)
  obtain ⟨ρ, s, μ, -, nρ, -, hs, ctrl, integral⟩ :=
    exists_scaled_measure h hl (fun z : ((Σ i, Place (N i))) ↦ z.2.weight) (fun _ ↦ Place.weight_pos _) c fin (by
      rintro (x|n)
      · obtain ⟨C, hC⟩ := bd x
        refine ⟨2*C, ?_⟩
        filter_upwards [hC] with i hi
        simp only [c, Sum.elim_inl, mul_assoc]
        rw [abs_log_sum ((φ x).rep i)]
        exact mul_le_mul_of_nonneg_left hi (by norm_num)
      · refine ⟨2 * height (n : ℚ), ?_⟩
        filter_upwards [hl.eventually (eventually_ge_atTop 0)] with i hi
        simp only [c, Sum.elim_inr, abs_mul, abs_of_nonneg hi,
          mul_left_comm _ (h i), ← mul_finsum]
        rw [abs_log_sum (n : N i), ← height_map (algebraMap ℚ (N i)) (n : ℚ),
          map_natCast, mul_comm])
  choose l hint hlog hglob using fun x ↦ integral _ (ctrl (.inl x))
  have hlog' (v : (Spot u (fun i ↦ Place (N i)))) {x X} (hX : Ultrafield.mk X = φ x) :
      Tendsto (fun z ↦ Real.log (z.2.abv (X z.1)) / s z) v.val (𝓝 (l x v)) := by
    refine (hlog x v).congr' ?_
    filter_upwards [v.tendsto_fst.eventually (Ultrafield.mk_eq_iff.mp hX)] with z hz
    rw [hz]
    rfl
  have hn (v : (Spot u (fun i ↦ Place (N i)))) (n : ℕ) : l n v = 0 := by
    obtain ⟨_, -, ht, -⟩ := integral _ (ctrl (.inr n))
    refine tendsto_nhds_unique (hlog' v (X := (n : ∀ i, N i)) (by simp))
      (((ht v).div_atTop (hl.comp v.tendsto_fst)).congr' ?_)
    filter_upwards [(hl.comp v.tendsto_fst).eventually (eventually_gt_atTop 0)] with z hz
    simp only [Function.comp_apply, c, Sum.elim_inr, Pi.natCast_apply] at hz ⊢
    rw [div_right_comm, mul_div_cancel_left₀ _ hz.ne']
  choose a hna ha hat using fun v ↦ makeAbs φ s hs v (fun x ↦ l x v) (hlog' v) (hn v)
  obtain ⟨τ, hτ, hm, ht⟩ := makeTau (u := u) s hs
  have hint' x : Integrable (fun v ↦ Real.log (a v x)) μ := by simpa only [ha] using hint x
  have prod x : ∫ v, Real.log (a v x) ∂μ = 0 := by
    simp only [ha]
    exact tendsto_nhds_unique (hglob x) (by
      refine tendsto_const_nhds.congr fun i ↦ ?_
      simp only [c, Sum.elim_inl]
      rw [Place.product_formula ((φ x).rep i), zero_div])
  refine ⟨⟨(Spot u (fun i ↦ Place (N i))), ⟨μ, a, hna, hint', prod, .inl inferInstance⟩, Subtype.val,
    fun v ↦ v.tendsto_fst, s, hs, τ, hτ, hm, ht, ρ, nρ, ?_, ?_, hat, fun hc ↦ integral _ hc⟩⟩
  · intro x X hX
    obtain ⟨C, nC, hC⟩ := ctrl (.inl x)
    refine ⟨C, nC, ?_⟩
    filter_upwards [Ultrafield.mk_eq_iff.mp hX, hC] with i hi hi' w
    simpa only [hi, c, Sum.elim_inl] using hi' w
  · intro v x X hX
    change Tendsto _ _ (𝓝 (Real.log (a v x)))
    rw [ha]
    exact hlog' v hX

end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end

-- Source lean/OAI/NumberTheory/Vojta/Geometry/ArithmeticLimit/Jacobian.lean
section
noncomputable section

open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry
namespace ArithmeticLimit

open Boundary

variable {ι F K : Type} [Field F] [Field K] {u : Ultrafilter ι} {h : ι → ℝ}
    {N : ι → Type} [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    {φ : F →+* Ultrafield u N}

private lemma weighted_rat [NumberField K] (f : Place ℚ → ℝ) :
    (∑ᶠ w : Place K, w.weight * f (w.comap (algebraMap ℚ K))) = ∑ᶠ w, f w := by
  by_cases hf : Function.HasFiniteSupport f
  · simpa only [Place.rat_weight, one_mul] using Place.weighted_comap (algebraMap ℚ K) hf
  rw [finsum_of_infinite_support hf]
  refine finsum_of_infinite_support fun hg ↦ hf
    ((hg.image (Place.comap (algebraMap ℚ K))).subset ?_)
  intro v hv
  obtain ⟨w, rfl⟩ := Place.comap_surjective (algebraMap ℚ K) v
  exact ⟨w, mul_ne_zero w.weight_pos.ne' hv, rfl⟩

private def under (z : ((Σ i, Place (N i)))) : Place ℚ := z.2.comap (algebraMap ℚ _)

variable (L : ArithmeticLimit u h N φ)

private lemma max_transfer (hl : Tendsto h u atTop)
    {A : Type} [Fintype A] [Nonempty A]
    (c : ι → Place ℚ → A → ℝ) (g : L.V → A → ℝ)
    (glob : ∀ ε, 0 < ε → ∀ᶠ i in u, ∀ sel : Place ℚ → A, ∑ᶠ w, c i w (sel w) ≤ ε * h i)
    (ctrl : ∀ a, Controlled u L.ρ (fun z ↦ c z.1 (under z) a))
    (hlim : ∀ v a, Tendsto (fun z ↦ c z.1 (under z) a / L.scl z)
      (L.spot v) (𝓝 (g v a))) :
    ∫ v, (⨆ a, g v a) ∂L.G.μ ≤ 0 := by
  have ht v : Tendsto (fun z ↦ (⨆ a, c z.1 (under z) a) / L.scl z)
      (L.spot v) (𝓝 (⨆ a, g v a)) := by
    obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := g v)
    refine tendsto_order.2 ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rw [← ha] at hr
      exact ((hlim v a).eventually (lt_mem_nhds hr)).mono fun z hz ↦
        hz.trans_le (div_le_div_of_nonneg_right
          (le_ciSup (Set.finite_range _).bddAbove _) (L.scl_pos _).le)
    · filter_upwards [eventually_all.mpr fun a ↦ (hlim v a).eventually
        (gt_mem_nhds ((le_ciSup (Set.finite_range _).bddAbove a).trans_lt hr))] with z hz
      obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := c z.1 (under z))
      rw [← hb]
      exact hz b
  refine le_of_forall_gt_imp_ge_of_dense fun ε he ↦ le_of_tendsto
    (L.total_limit (Controlled.iSup ctrl) ht).2 ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0), glob ε he] with i hi hi'
  simp only [under]
  rw [div_le_iff₀ hi, weighted_rat (fun w ↦ ⨆ a, c i w a)]
  choose sel hs using fun w ↦ exists_eq_ciSup_of_finite (f := c i w)
  exact (finsum_congr (fun w ↦ (hs w).symm)).trans_le (hi' sel)

section Charge
variable {I : Type} [Fintype I]

private lemma under_abv (z : ((Σ i, Place (N i)))) (x : ℚ) :
    (under z).abv x = z.2.abv (x : N z.1) :=
  Place.abv_comap ..

private lemma charge_under (z : ((Σ i, Place (N i)))) (y : I → ℚ) :
    charge (under z) y =
      if ∀ j, z.2.abv (y j : N z.1) = 1 then 0 else step z.2 := by
  have eq (w : Place ℚ) : charge w y = if ∀ j, w.abv (y j) = 1 then 0 else step w := by
    cases w with
    | inf _ => exact (ite_self 0).symm
    | fin _ => simp [charge, step]; congr
  simp only [eq, under_abv]
  rw [under, step_comap]

variable {y : I → F} {Y : I → ι → ℚ}
    (hY : ∀ j, Ultrafield.mk (fun i ↦ (Y j i : N i)) = φ (y j))
    (hy : ∀ j, y j ≠ 0)
include hY hy

private lemma charge_ctrl :
    Controlled u L.ρ (fun z ↦ charge (under z) (fun j ↦ Y j z.1)) := by
  apply Controlled.cases (fun j ↦ L.ctrl (hY j))
  have : ∀ᶠ i in u, ∀ j, (Y j i : N i) ≠ 0 := eventually_all.mpr fun j ↦
    Ultrafield.mk_ne_zero.mp ((hY j) ▸ (map_ne_zero φ).mpr (hy j))
  filter_upwards [this] with i hi w
  rw [charge_under]
  split
  · exact Or.inl rfl
  next hn =>
    obtain ⟨j, hj⟩ := not_forall.mp hn
    rw [abs_of_nonneg (step_nonneg _)]
    exact Or.inr ⟨j, (ticks_ratCast _ _).le_abs_log (w.abv.pos (hi j)) hj⟩

private lemma charge_lim (v : L.V) :
    Tendsto (fun z ↦ charge (under z) (fun j ↦ Y j z.1) / L.scl z) (L.spot v)
      (𝓝 (if ∀ j, L.G.abs v (y j) = 1 then 0 else L.τ v)) := by
  simp only [charge_under]
  have htick j : ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v,
      Ticks (step z.2) (z.2.abv (Y j z.1 : N z.1)) :=
    Eventually.of_forall fun _ ↦ ticks_ratCast _ _
  rcases L.τ_lim v with ht|⟨hz, ht⟩
  · rcases (L.τ_nonneg v).eq_or_lt with hz|hp
    · rw [← hz] at ht ⊢
      rw [ite_self]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun z ↦ ?_) (fun z ↦ ?_)
      · refine div_nonneg ?_ (L.scl_pos _).le
        split
        · exact le_rfl
        · exact step_nonneg _
      · refine div_le_div_of_nonneg_right ?_ (L.scl_pos _).le
        split
        · exact step_nonneg _
        · exact le_rfl
    · have he := eventually_all.mpr fun j ↦ L.eventual_unit_iff v (hY j) ht hp (htick j)
      by_cases hall : ∀ j, L.G.abs v (y j) = 1
      · rw [ite_eq_left hall]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [he] with z hz
        rw [ite_eq_left (fun j ↦ (hz j).mpr (hall j)), zero_div]
      · rw [ite_eq_right hall]
        refine ht.congr' ?_
        filter_upwards [he] with z hz
        rw [ite_eq_right (fun h ↦ hall (fun j ↦ (hz j).mp (h j)))]
  · rw [hz, ite_self]
    have he := eventually_all.mpr fun j ↦ L.eventual_unit_of_lt v (hY j) (hy j)
      (lt_add_one _) (ht.eventually (eventually_ge_atTop _)) (htick j)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with z hz
    rw [ite_eq_left hz, zero_div]

end Charge

private lemma exists_germ_hom (σ : K →+* F) (ev : K → ι → ℚ)
    (he : ∀ x, Ultrafield.mk (fun i ↦ (ev x i : N i)) = φ (σ x)) :
    ∃ ψ : K →+* Germ (u : Filter ι) ℚ, ∀ x, ψ x = (ev x : Germ (u : Filter ι) ℚ) := by
  let f := Ultrafield.map (u := u) (fun i ↦ algebraMap ℚ (N i))
  let g (x : K) := Ultrafield.mk (u := u) (ev x)
  have hg x : f (g x) = φ (σ x) := (Ultrafield.map_mk ..).trans (he x)
  let r : K →+* Ultrafield u (fun _ ↦ ℚ) :=
    { toFun := g
      map_zero' := f.injective (by simp [hg])
      map_one' := f.injective (by simp [hg])
      map_add' := fun _ _ ↦ f.injective (by simp [hg])
      map_mul' := fun _ _ ↦ f.injective (by simp [hg]) }
  exact ⟨(Ultrafield.germEquiv u ℚ).toRingHom.comp r, fun x ↦ Ultrafield.germEquiv_mk ..⟩

private lemma steps (σ : K →+* F) (hσ : RationalImage u φ σ) :
    (restrict L.G σ).Steps L.τ := by
  refine ⟨L.τ_meas.aemeasurable, Eventually.of_forall L.τ_nonneg,
    Eventually.of_forall fun v x ↦ ?_⟩
  change Real.log (L.G.abs v (σ x)) ≤ 0 ∨ L.τ v ≤ Real.log (L.G.abs v (σ x))
  rcases le_or_gt (Real.log (L.G.abs v (σ x))) 0 with hn|hp
  · exact Or.inl hn
  · right
    rw [← abs_of_pos hp]
    have h := (Real.log_pos_iff ((L.G.abs v).nonneg _)).mp hp
    exact (L.ticks_rational hσ v x).le_abs_log (one_pos.trans h) h.ne'

private lemma logJac [CharZero K] (r : RationalLogJacobianBound)
    (hl : Tendsto h u atTop)
    (bd : ∀ x, ∃ C : ℝ, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * h i)
    (σ : K →+* F) (hσ : RationalImage u φ σ) :
    (restrict L.G σ).LogJac ℚ L.τ := by
  intro E I _ _ x hx hx' b A _ _ y hy hj
  let j a := b.det (fun k ↦ dlog ℚ (y a k))
  let s := σ.comp E.val.toRingHom
  have hs : RationalImage u φ s := fun e ↦ hσ (e : K)
  choose ev he using hs
  obtain ⟨ψ, hψ⟩ := exists_germ_hom s ev he
  have bd' (e : E) : ∃ C : ℝ, ∀ᶠ i in u, height (ev e i) ≤ C * h i := by
    obtain ⟨C, hC⟩ := bd (s e)
    refine ⟨C, ?_⟩
    filter_upwards [hC, Ultrafield.mk_eq_iff.mp (he e)] with i hi hi'
    rw [← height_map (algebraMap ℚ (N i))]
    rwa [← hi'] at hi
  let c i (w : Place ℚ) a := Real.log (w.abv (ev (j a) i)) -
    charge w (fun k ↦ ev (y a k) i)
  let g v a := Real.log (L.G.abs v (s (j a))) -
    if (∀ k, L.G.abs v (s (y a k)) = 1) then 0 else L.τ v
  have hy' a k : s (y a k) ≠ 0 := (map_ne_zero s).mpr (hy a k)
  refine L.max_transfer hl c g
    (r ι u h hl E ψ ev hψ bd' I x hx hx' b A y j (fun _ ↦ rfl) hj) ?_ ?_
  · intro a
    simp only [c, under_abv]
    exact (L.ctrl (he (j a))).sub (L.charge_ctrl (fun k ↦ he (y a k)) (hy' a))
  · intro v a
    simp only [c, under_abv, sub_div]
    exact (L.val_lim v (he (j a))).sub (L.charge_lim (fun k ↦ he (y a k)) (hy' a) v)

end ArithmeticLimit

theorem arithLimitTheorem (r : Boundary.RationalLogJacobianBound) : ArithmeticLimitTheorem := by
  intro ι F _ _ u h N _ _ φ hl bd
  obtain ⟨L⟩ := ArithmeticLimit.construct h φ hl bd
  exact ⟨L, fun σ hσ ↦ ⟨L.steps σ hσ, L.logJac r hl bd σ hσ⟩⟩

end OAI.NumberTheory.Vojta.Geometry
end
end
