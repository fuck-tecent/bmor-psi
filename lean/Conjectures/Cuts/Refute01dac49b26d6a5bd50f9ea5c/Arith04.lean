import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Arith01
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior002
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior013
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior030
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior101
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.UrysohnsLemma
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior029
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Valuation.ValuationSubring

-- Section Jac15
section
-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Slope.AdelicMetric
section
section

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

structure GloballyValuedField (K : Type) [Field K] (V : Type) [MeasurableSpace V] where
  μ : Measure V
  abs : V → AbsoluteValue K ℝ
  nonarch (v) : IsNonarchimedean (abs v)
  integrable (x : K) : Integrable (fun v => Real.log (abs v x)) μ
  prod_eq (x : K) : ∫ v, Real.log (abs v x) ∂μ = 0
  small : Countable K ∨ ∀ s : Set V, MeasurableSet s

variable {K : Type} [Field K]

structure UltrametricSeminorm (v : AbsoluteValue K ℝ) (E : Type) [AddCommGroup E] [Module K E] where
  toFun : E → ℝ
  nonneg' (x) : 0 ≤ toFun x
  weakTriangle (x y) : toFun (x+y) ≤ max (toFun x) (toFun y)
  smul' (a : K) (x) : toFun (a • x) = v a * toFun x

namespace UltrametricSeminorm

variable {v : AbsoluteValue K ℝ} {E : Type} [AddCommGroup E] [Module K E]

instance : FunLike (UltrametricSeminorm v E) E ℝ where
  coe := toFun
  coe_injective := by rintro ⟨_⟩ ⟨_⟩ h; cases h; rfl

lemma ext (p q : UltrametricSeminorm v E) (h : ∀ x, p x = q x) : p = q := DFunLike.ext p q h

lemma nonneg (p : UltrametricSeminorm v E) (x) : 0 ≤ p x := p.nonneg' x

lemma add_le (p : UltrametricSeminorm v E) (x y) : p (x+y) ≤ max (p x) (p y) := p.weakTriangle ..

lemma smul (p : UltrametricSeminorm v E) (a : K) (x) : p (a • x) = v a * p x := p.smul' ..

@[simp]
lemma zero (p : UltrametricSeminorm v E) : p 0 = 0 := by simpa using p.smul 0 0

def comp {F : Type} [AddCommGroup F] [Module K F] (p : UltrametricSeminorm v E) (f : F →ₗ[K] E) : UltrametricSeminorm v F where
  toFun x := p (f x)
  nonneg' _ := p.nonneg _
  weakTriangle _ _ := by rw [map_add]; apply p.add_le
  smul' _ _ := by rw [map_smul]; apply p.smul

def det {ι : Type} [Fintype ι] (p : UltrametricSeminorm v E) (x : ι → E) : ℝ := by
  classical
  exact ⨅ b : Basis ι K E, v (b.det x) * ∏ i, p (b i)

def Nondegenerate (p : UltrametricSeminorm v E) : Prop :=
  ∀ f : E →ₗ[K] K, ∃ C : ℝ, ∀ x, v (f x) ≤ C * p x

end UltrametricSeminorm

variable {V : Type} [MeasurableSpace V]

def AdelicMetric (G : GloballyValuedField K V) (E : Type) [AddCommGroup E] [Module K E] :=
  ∀ v : V, UltrametricSeminorm (G.abs v) E

namespace AdelicMetric

variable {G : GloballyValuedField K V} {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]

example (m : AdelicMetric G E) (v : V) (x : E) : ℝ := m v x

structure Good (m : AdelicMetric G E) : Prop where
  measurable (x : E) : AEMeasurable (fun v => m v x) G.μ
  bounded (x : E) : ∃ g : V → ℝ, Integrable g G.μ ∧ ∀ᵐ v ∂G.μ, m v x ≤ Real.exp (g v)
  lower (f : E →ₗ[K] K) : ∃ g : V → ℝ, Integrable g G.μ ∧
    ∀ᵐ v ∂G.μ, ∀ x, G.abs v (f x) ≤ Real.exp (g v) * m v x

def comp (m : AdelicMetric G E) (f : F →ₗ[K] E) : AdelicMetric G F := fun v => (m v).comp f

def sub (m : AdelicMetric G E) (S : Submodule K E) : AdelicMetric G S := m.comp S.subtype

variable [FiniteDimensional K E]

def deg (m : AdelicMetric G E) : ℝ :=
  - ∫ v, Real.log ((m v).det (finBasis K E)) ∂G.μ

def MaxLE (m : AdelicMetric G E) (r : ℝ) : Prop :=
  ∀ S : Submodule K E, (m.sub S).deg ≤ r * finrank K S

def MinGE (m : AdelicMetric G E) (r : ℝ) : Prop :=
  ∀ S : Submodule K E, r * ((finrank K E : ℝ) - finrank K S) ≤ m.deg - (m.sub S).deg

end AdelicMetric
end OAI.NumberTheory.Vojta.Geometry
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Slope.JacobianControl
section
section
noncomputable section

open MeasureTheory Module

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

variable {K V : Type} [Field K] [MeasurableSpace V]

structure Steps (G : GloballyValuedField K V) (τ : V → ℝ) : Prop where
  meas : AEMeasurable τ G.μ
  nonneg : ∀ᵐ v ∂G.μ, 0 ≤ τ v
  discrete : ∀ᵐ v ∂G.μ, ∀ x : K, Real.log (G.abs v x) ≤ 0 ∨ τ v ≤ Real.log (G.abs v x)

def logJacAt (G : GloballyValuedField K V) (τ : V → ℝ)
    {k : Type} [Field k] [Algebra k K] {E : IntermediateField k K}
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι E Ω[E⁄k])
    (y : ι → E) (v : V) : ℝ :=
  Real.log (G.abs v (b.det (fun i => dlog k (y i)) : K)) -
    if (∀ i, G.abs v (y i : K) = 1) then 0 else τ v

def LogJac (G : GloballyValuedField K V) (k : Type) [Field k] [Algebra k K] (τ : V → ℝ) : Prop :=
  ∀ (E : IntermediateField k K) (ι : Type) [Fintype ι] [DecidableEq ι]
    (x : ι → E),
    AlgebraicIndependent k x →
    IntermediateField.adjoin k (Set.range x) = ⊤ →
    ∀ (b : Basis ι E Ω[E⁄k]) (α : Type) [Fintype α] [Nonempty α]
    (y : α → ι → E),
    (∀ a i, y a i ≠ 0) →
    (∀ a, b.det (fun i => dlog k (y a i)) ≠ 0) →
    ∫ v, (⨆ a, G.logJacAt τ b (y a) v) ∂G.μ ≤ 0

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Basic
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

instance {u : Ultrafilter ι} {h : ι → ℝ} {N : ι → Type} [∀ i, Field (N i)] [∀ i, NumberField (N i)] {φ : F →+* Ultrafield u N} (w : ArithmeticLimit u h N φ) : MeasurableSpace w.V := w.meas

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

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Density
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
end

-- Section Jac19
section
-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.MeasureTheory.WeakLimit
section
noncomputable section

namespace OAI.DistancesWeak.WeakLimit

open MeasureTheory Filter Topology

section

variable {Y : Type*} [TopologicalSpace Y]
    (cone : PointedCone ℝ C(Y, ℝ))
    (cone_pos : ∀ f : C(Y, ℝ), (∀ y, 0 ≤ f y) → f ∈ cone)
    (cone_some : ∀ f ∈ cone, ∃ y, 0 ≤ f y)

include cone_pos cone_some

variable [CompactSpace Y]

private lemma extend :
    ∃ F : C(Y, ℝ) →ₗ[ℝ] ℝ, (∀ c, F (ContinuousMap.const _ c) = c) ∧
      ∀ f ∈ cone, 0 ≤ F f := by
  obtain ⟨y, _⟩ := cone_some _ cone.zero_mem
  let D : Submodule ℝ C(Y, ℝ) :=
  { add_mem' := fun p q z => congrArg₂ (· + ·) (p z) (q z)
    carrier := {f | ∀ z, f z = f y}
    zero_mem' := fun _ => rfl
    smul_mem' := fun c _ p z => congrArg (fun b => c • b) (p z) }
  let e := (ContinuousMap.evalCLM ℝ y).toLinearMap.toPMap D
  let C (c) : e.domain := ⟨ContinuousMap.const _ c, fun _ => rfl⟩
  refine (riesz_extension cone e ?_ ?_).imp fun F h =>
    ⟨fun c => h.1 (C c), h.2⟩
  · rintro ⟨f, m⟩ h
    obtain ⟨z, h⟩ := cone_some _ h
    rw [m z] at h
    exact h
  · intro f
    refine ⟨C ‖f‖, cone_pos _ fun x => ?_⟩
    have h := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs, abs_le] at h
    exact neg_le_iff_add_nonneg'.mp h.1

variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
open CompactlySupported

private lemma represent :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧
      ∀ f ∈ cone, 0 ≤ ∫ y, f y ∂μ := by
  obtain ⟨F, c, p⟩ := extend cone cone_pos cone_some
  let Λ : C_c(Y, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => F f.toContinuousMap
      map_add' := fun _ _ => F.map_add _ _
      map_smul' := fun _ _ => F.map_smul _ _
      monotone' := fun _ _ h => sub_nonneg.mp ((map_sub F _ _).symm ▸
        p _ (cone_pos _ fun _ => sub_nonneg.mpr (h _))) }
  let μ := RealRMK.rieszMeasure Λ
  have h (f : C(Y, ℝ)) : ∫ y, f y ∂μ = F f :=
    RealRMK.integral_rieszMeasure Λ ⟨f, .of_compactSpace _⟩
  refine ⟨μ, ⟨?_⟩, fun f m => (h f).symm ▸ p f m⟩
  rw [← ofReal_measureReal]
  have e := (h _).trans (c 1)
  simp only [ContinuousMap.const_apply, integral_const, smul_eq_mul, mul_one] at e
  simp [e]

end

variable {I Y : Type*} {X : I → Type*}
variable [TopologicalSpace Y] [∀ i, TopologicalSpace (X i)]

section

structure Stage (Z : Type*) [TopologicalSpace Z] where
  mean : C(Z, ℝ) →ₗ[ℝ] ℝ
  const (c : ℝ) : mean (ContinuousMap.const _ c) = c
  good : Set Z
  upper (f) : ∃ z ∈ good, mean f ≤ f z

def PointwiseLimit (U : Ultrafilter I) (L : (∀ i, X i) → Y)
    (f : C(Y, ℝ)) (g : ∀ i, C(X i, ℝ)) : Prop :=
  ∀ x, Tendsto (fun i => g i (x i)) U (𝓝 (f (L x)))

def HasWeakLimit (A : ∀ i, Stage (X i)) (U : Ultrafilter I)
    (L : (∀ i, X i) → Y) [MeasurableSpace Y] (μ : Measure Y) : Prop :=
  ∀ (f : C(Y, ℝ)) (g : ∀ i, C(X i, ℝ)), PointwiseLimit U L f g →
    Tendsto (fun i => (A i).mean (g i)) U (𝓝 (∫ y, f y ∂μ))

end

variable (A : ∀ i, Stage (X i)) (U : Ultrafilter I) (L : (∀ i, X i) → Y)

private def cone : PointedCone ℝ C(Y, ℝ) :=
  { add_mem' := by
      rintro a b ⟨g, m, r⟩ ⟨h, n, s⟩
      refine ⟨fun i => g i + h i, ?_, fun x hx => ?_⟩
      · filter_upwards [m, n] with i p q
        rw [map_add]
        exact add_nonneg p q
      · obtain ⟨_, p, t⟩ := r x hx
        obtain ⟨_, q, u⟩ := s x hx
        exact ⟨_, add_le_add p q, t.add u⟩
    carrier := {f | ∃ g : ∀ i, C(X i, ℝ), (∀ᶠ i in U, 0 ≤ (A i).mean (g i)) ∧
      ∀ x, (∀ i, x i ∈ (A i).good) →
        ∃ r ≤ f (L x), Tendsto (fun i => g i (x i)) U (𝓝 r)}
    zero_mem' := ⟨fun _ => 0, by simp, fun _ _ => ⟨0, le_rfl, tendsto_const_nhds⟩⟩
    smul_mem' := by
      rintro ⟨c, hc⟩ a ⟨g, m, r⟩
      refine ⟨fun i => c • g i, ?_, fun x hx => ?_⟩
      · filter_upwards [m] with i p
        rw [map_smul]
        exact mul_nonneg hc p
      · obtain ⟨_, p, t⟩ := r x hx
        exact ⟨_, mul_le_mul_of_nonneg_left p hc, t.const_mul c⟩ }

private lemma cone_pos {f : C(Y, ℝ)}
    (h : ∀ x, (∀ i, x i ∈ (A i).good) → 0 ≤ f (L x)) :
    f ∈ cone A U L :=
  ⟨fun _ => 0, by simp, fun x hx => ⟨0, h x hx, tendsto_const_nhds⟩⟩

private lemma cone_some {f : C(Y, ℝ)} (h : f ∈ cone A U L) :
    ∃ y, 0 ≤ f y := by
  obtain ⟨g, m, r⟩ := h
  choose x hx h using fun i => (A i).upper (g i)
  obtain ⟨_, p, t⟩ := r x hx
  exact ⟨_, le_trans (ge_of_tendsto t (m.mono fun i hi => hi.trans (h i))) p⟩

variable [CompactSpace Y]

variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]

omit [T2Space Y] in
private lemma int (f : C(Y, ℝ)) (μ : Measure Y) [IsFiniteMeasure μ] :
    Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem exists_measure {S : Set Y} (hs : IsClosed S)
    (good : ∀ x, (∀ i, x i ∈ (A i).good) → L x ∈ S) :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ HasWeakLimit A U L μ ∧ μ.support ⊆ S := by
  obtain ⟨μ, hμ, p⟩ := represent (cone A U L)
    (fun _ h => cone_pos _ _ _ fun _ _ => h _) (fun _ => cone_some _ _ _)
  have up (f) (g) (r : PointwiseLimit U L f g) (b : ℝ) (hb : ∫ y, f y ∂μ < b) :
      ∀ᶠ i in U, (A i).mean (g i) < b := by
    by_contra hn
    have m : ∀ᶠ i in U, ¬ (A i).mean (g i) < b := Ultrafilter.compl_mem_iff_notMem.mpr hn
    have h : f - ContinuousMap.const Y b ∈ cone A U L := by
      refine ⟨fun i => g i - ContinuousMap.const _ b, ?_,
        fun x _ => ⟨_, le_rfl, (r x).sub_const b⟩⟩
      filter_upwards [m] with i h
      rwa [map_sub, (A i).const, sub_nonneg, ← not_lt]
    have e := p _ h
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply,
      integral_sub (int f μ) (integrable_const b), integral_const,
      probReal_univ, one_smul, sub_nonneg] at e
    exact hb.not_ge e
  refine ⟨μ, hμ, ?_, ?_⟩
  · intro f g r
    refine tendsto_order.2 ⟨fun b hb => ?_, up f g r⟩
    simpa using up (-f) (fun i => -g i) (fun x => (r x).neg) (-b) (by simpa [integral_neg] using hb)
  · intro y hy
    by_contra hn
    obtain ⟨f, z, o, r⟩ := exists_continuous_zero_one_of_isClosed
      hs isClosed_singleton (Set.disjoint_singleton_right.mpr hn)
    have k := p (-f) (cone_pos _ _ _ fun x hx => by simp [z (good x hx)])
    rw [show (⇑(-f)) = fun y => -f y from rfl, integral_neg, neg_nonneg] at k
    have e := (integral_eq_zero_iff_of_nonneg (fun y => (r y).1) (int f μ)).mp
      (k.antisymm (integral_nonneg fun y => (r y).1))
    have h : f y = 0 := Measure.support_subset_of_isClosed
      (isClosed_eq f.continuous continuous_const) e hy
    rw [o (Set.mem_singleton y)] at h
    exact one_ne_zero h

end OAI.DistancesWeak.WeakLimit
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Places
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

open OAI.DistancesWeak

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

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Construction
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

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Jacobian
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
end

-- Section Jac23
section
-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorInvariants
section
section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Module

variable {K : Type} [Field K]

def Upper {n : ℕ} {E : Type} [AddCommGroup E] [Module K E] (e : Basis (Fin n) K E)
    (b : Fin n → E) : Prop :=
  ∀ j k, j < k → e.repr (b j) k = 0

structure Certificate {ι : Type} [Fintype ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    (n : ι → ℕ) (t : MultilinearMap (RingHom.id K) E K) where
  basis (i : ι) : Basis (Fin (n i)) K (E i)
  w (i : ι) : Fin (n i) → ℕ
  m : ℕ
  m_pos : 0 < m
  w_mono (i : ι) : Monotone (w i)
  w_sum (i : ι) : ∑ j, w i j = m
  q : K
  q_ne : q ≠ 0
  mem (O : ValuationSubring K)
    (b : ∀ i, Basis (Fin (n i)) K (E i))
    (_ : ∀ i, Upper (basis i) (b i))
    (c : K)
    (_ : ∀ j : ∀ i, Fin (n i), c * t (fun i => b i (j i)) ∈ O) :
    c^m * q * ∏ i, ∏ j, ((basis i).repr (b i j) j)^w i j ∈ O
  le (v : AbsoluteValue K ℝ) (_ : IsNonarchimedean v)
    (b : ∀ i, Basis (Fin (n i)) K (E i))
    (_ : ∀ i, Upper (basis i) (b i))
    (d : ∀ i, Fin (n i) → ℝ)
    (c : ℝ)
    (_ : ∀ j : ∀ i, Fin (n i), v (t (fun i => b i (j i))) ≤ c * ∏ i, d i (j i)) :
    v q * ∏ i, ∏ j, v ((basis i).repr (b i j) j)^w i j ≤
      c^m * ∏ i, ∏ j, (d i j)^w i j

structure TensorPrinciple : Prop where
  exists_cert {K ι : Type} [Field K] [CharZero K] [Fintype ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, FiniteDimensional K (E i)]
    (n : ι → ℕ) (hdim : ∀ i, finrank K (E i) = n i)
    {t : MultilinearMap (RingHom.id K) E K} (ht : t ≠ 0) :
    Nonempty (Certificate n t)
  triangulate {K : Type} [Field K]
    {n : ℕ} {E : Type} [AddCommGroup E] [Module K E]
    (O : ValuationSubring K) (e b : Basis (Fin n) K E) :
    ∃ c : Basis (Fin n) K E, Upper e c ∧
      (∀ j k, c.repr (b j) k ∈ O) ∧ (∀ j k, b.repr (c j) k ∈ O)

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Slope.TangentTensorCriterion
section
open MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry

def TensorBound : Prop :=
  ∀ (K V k : Type) [Field k] [CharZero k] [Field K] [Countable K] [Algebra k K]
    [MeasurableSpace V] [FiniteDimensional K (Derivation k K K)]
    (G : GloballyValuedField K V) (τ : V → ℝ),
    (∀ᵐ v ∂G.μ, ∀ x : k, G.abs v (algebraMap k K x) ≤ 1) →
    G.Steps τ →
    G.LogJac k τ →
    ∀ (ι : Type) [Fintype ι] (t : MultilinearMap (RingHom.id K) (fun _ : ι ↦ Derivation k K K) K), t ≠ 0 →
    ∀ (g : V → ℝ), Integrable g G.μ →
    (∀ᵐ v ∂G.μ, ∀ d : ι → Derivation k K K,
      (∀ i x, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (d i x / x) ≤ 1) →
      G.abs v (t d) ≤ Real.exp (g v)) →
    0 ≤ ∫ v, g v ∂G.μ

end OAI.NumberTheory.Vojta.Geometry
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Slope.MultilinearForms
section
section

open MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

def SlopeInequality : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {V : Type} [MeasurableSpace V]
    {G : GloballyValuedField K V} {ι : Type} [Fintype ι]
    {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    [∀ i, FiniteDimensional K (E i)]
    (m : ∀ i, AdelicMetric G (E i)), (∀ i, (m i).Good) →
  ∀ (r : ι → ℝ), (∀ i, (m i).MinGE (r i)) →
  ∀ (t : MultilinearMap (RingHom.id K) E K), t ≠ 0 →
  ∀ (g : V → ℝ), Integrable g G.μ →
  (∀ᵐ v ∂G.μ, ∀ x, G.abs v (t x) ≤ Real.exp (g v) * ∏ i, m i v (x i)) →
  ∑ i, r i ≤ ∫ v, g v ∂G.μ

end OAI.NumberTheory.Vojta.Geometry
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Foliation.Algebraicity
section
section

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]

def UltrametricSeminorm.Strict {v : AbsoluteValue K ℝ} {E : Type} [AddCommGroup E] [Module K E]
    (p : UltrametricSeminorm v E) : Prop :=
  ∀ x, x ≠ 0 → ∀ c : ℝ, 1 < c → ∃ a : K, p x ≤ v a ∧ v a < c * p x

def Foliation.Transfer : Prop :=
  ∀ (k K V : Type) [Field k] [Field K] [Algebra k K] [CharZero K]
    [MeasurableSpace V] [FiniteDimensional K (Derivation k K K)]
    (G : GloballyValuedField K V) (m : AdelicMetric G (Derivation k K K)),
    m.Good →
    (∀ᵐ v ∂G.μ, (m v).Strict ∧
      (∀ D, m v D ≤ 1 → ∀ x, G.abs v x ≤ 1 → G.abs v (D x) ≤ 1) ∧
      (∀ D E, m v D ≤ 1 → m v E ≤ 1 → m v ⁅D, E⁆ ≤ 1)) →

    (∀ (I : Type) [Fintype I] (x : I → K), AlgebraicIndependent k x →
      ∀ S : Submodule K (Derivation k K K),
        (∀ D : Derivation k K K, D ∈ S ↔ ∀ i, D (x i) = 0) →
        (m.sub S).deg ≤ m.deg) →
    m.MinGE 0

end OAI.NumberTheory.Vojta.Geometry
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Slope.TangentSlopeCriterion
section
section

open MeasureTheory Module

namespace OAI.NumberTheory.Vojta.Geometry

def TangentBound : Prop :=
  ∀ (K V k : Type) [Field k] [CharZero k] [Field K] [Countable K] [Algebra k K]
    [MeasurableSpace V] [FiniteDimensional K (Derivation k K K)]
    (G : GloballyValuedField K V) (τ : V → ℝ),
    (∀ᵐ v ∂G.μ, ∀ x : k, G.abs v (algebraMap k K x) ≤ 1) →
    G.Steps τ →
    G.LogJac k τ →
    ∃ m : AdelicMetric G (Derivation k K K), m.Good ∧ m.MinGE 0 ∧
      ∀ᵐ v ∂G.μ, (∀ D, D ≠ 0 → ∀ c : ℝ, 1 < c →
        ∃ a, m v D ≤ G.abs v a ∧ G.abs v a < c * m v D) ∧
        ∀ D c, m v D ≤ c ↔ ∀ x : K, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (D x / x) ≤ c

end OAI.NumberTheory.Vojta.Geometry
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Foliation.Wronskian
section
noncomputable section
open Module Function
namespace OAI.NumberTheory.Vojta.Geometry.Foliation

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {P : Submodule K (Derivation k K K)} {ι : Type}

def constants (P : Submodule K (Derivation k K K)) :
    IntermediateField k K :=
  { add_mem' hx hy d := by rw [map_add, hx d, hy d, add_zero]
    carrier := {x | ∀ d : P, d.1 x = 0}
    mul_mem' hx hy d := by rw [Derivation.leibniz, hx d, hy d]; simp
    algebraMap_mem' x d := by simp
    inv_mem' x hx d := by rw [Derivation.leibniz_inv, hx d]; simp }

def Involutive (P : Submodule K (Derivation k K K)) : Prop :=
  ∀ d e : P, ⁅d.1, e.1⁆ ∈ P

section Multi
variable [Finite ι] {E : Type} [AddCommGroup E] [Module K E]

lemma exists_on_generators (m : MultilinearMap (RingHom.id K) (fun _ : ι ↦ E) K)
    (s : ι → Set E) (x : ι → E) (hx : ∀ i, x i ∈ Submodule.span K (s i))
    (h : m x ≠ 0) : ∃ y : ι → E, (∀ i, y i ∈ s i) ∧ m y ≠ 0 := by
  classical
  cases nonempty_fintype ι
  suffices ∀ S : Finset ι, ∃ y : ι → E, (∀ i ∈ S, y i ∈ s i) ∧
      (∀ i ∉ S, y i = x i) ∧ m y ≠ 0 by simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨x, by simp, by simp, h⟩
  | @insert i S hi ih =>
    obtain ⟨y, hy, hy', h⟩ := ih
    obtain ⟨z, hz, h⟩ : ∃ z ∈ s i, m (update y i z) ≠ 0 := by
      by_contra! bad
      have mem := Submodule.span_le (p := LinearMap.ker (m.toLinearMap y i)) |>.mpr
        (show s i ⊆ _ from fun z hz ↦ bad z hz)
      exact h (by simpa [← hy' i hi] using show m (update y i (x i)) = 0 from mem (hx i))
    refine ⟨_, ?_, ?_, h⟩ <;> intro j hj <;> by_cases hj' : j = i <;> simp_all [update_of_ne]

end Multi

variable (P)

def row (f : ι → K) : List P → ι → K
| [] => f
| d :: l => fun i ↦ d.val (row f l i)

variable (f : ι → K)

private def lower (n : ℕ) :=
  Submodule.span K {x | ∃ l, x = row P f l ∧ l.length < n}

private lemma row_lower (l : List P) {n} (h : l.length < n) :
    row P f l ∈ lower P f n := Submodule.subset_span ⟨l, rfl, h⟩

private lemma lower_mono : Monotone (lower P f) := by
  intro n m h
  refine Submodule.span_mono ?_
  rintro _ ⟨l, rfl, hl⟩
  exact ⟨l, rfl, hl.trans_le h⟩

private lemma diff_lower (d : P) {n : ℕ} {x : ι → K} (hx : x ∈ lower P f n) :
    (fun i ↦ d.val (x i)) ∈ lower P f (n+1) := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l, rfl, hl⟩ := h
    exact row_lower P f (d :: l) (by simpa using hl)
  | zero => simp only [Pi.zero_apply, map_zero]; exact (lower P f _).zero_mem
  | add _ _ _ _ hx hy => simp only [Pi.add_apply, map_add]; exact add_mem hx hy
  | smul a x h hx =>
    have hy := Submodule.smul_mem (lower P f _) (d.val a) (lower_mono P f n.le_succ h)
    convert! add_mem (Submodule.smul_mem _ a hx) hy using 1
    ext; simp [Derivation.leibniz, mul_comm]

private lemma push (d : P) {n : ℕ} (a : K) {x y : ι → K}
    (hy : y ∈ lower P f (n+1)) (h : x - a • y ∈ lower P f n) :
    (fun i ↦ d.val (x i)) - a • (fun i ↦ d.val (y i)) ∈ lower P f (n+1) := by
  convert! add_mem (diff_lower P f d h) (Submodule.smul_mem _ (d.val a) hy) using 1
  ext; simp [Derivation.leibniz]; ring

private lemma row_smul_fun (a : K) (l : List P) :
    row P (a • f) l - a • row P f l ∈ lower P f l.length := by
  induction l with
  | nil => simp [row]
  | cons d l ih => exact push P f d a (row_lower P f l (Nat.lt_succ_self _)) ih

private lemma row_add (l r : List P) (x y : P) :
    row P f (l ++ (x+y) :: r) = row P f (l ++ x :: r) + row P f (l ++ y :: r) := by
  induction l with
  | nil => ext; simp [row]
  | cons d l ih => ext; simp [row, ih]

private lemma row_smul_dir (l r : List P) (a : K) (x : P) :
    row P f (l ++ (a • x) :: r) - a • row P f (l ++ x :: r) ∈
      lower P f (l ++ x :: r).length := by
  induction l with
  | nil =>
    simp only [List.nil_append, row]
    convert! (lower P f _).zero_mem using 1
    ext; simp
  | cons d l ih => exact push P f d a (row_lower P f _ (Nat.lt_succ_self _)) ih

private lemma row_perm (hP : Involutive P) {l r : List P} (h : l.Perm r) :
    row P f l - row P f r ∈ lower P f l.length := by
  induction h with
  | nil => simp
  | cons d h ih =>
    convert! diff_lower P f d ih using 1
    ext; simp [row]
  | swap x y l =>
    let b : P := ⟨_, hP y x⟩
    convert! row_lower P f (b :: l) (show (b :: l).length < (y :: x :: l).length by simp) using 1
  | trans h _ ih ij =>
    rw [← h.length_eq] at ij
    simpa only [sub_add_sub_cancel] using add_mem ih ij

variable [Fintype ι] [DecidableEq ι]

private abbrev det : MultilinearMap (RingHom.id K) (fun _ : ι ↦ ι → K) K :=
  Matrix.detRowAlternating.toMultilinearMap

def wr (w : ι → List P) : K :=
  (Matrix.of fun i ↦ row P f (w i)).det

private def Vanish (n : ℕ) : Prop :=
  ∀ w : ι → List P, (∑ i, (w i).length) < n → wr P f w = 0

private lemma det_zero (n : ι → ℕ) (h : Vanish P f (∑ i, n i)) {x : ι → ι → K}
    (hx : ∀ i, x i ∈ lower P f (n i + 1)) (j : ι) (hj : x j ∈ lower P f (n j)) :
    det x = 0 := by
  by_contra hn
  let m i := if i = j then n i else n i + 1
  have hx' (i) : x i ∈ lower P f (m i) := by
    by_cases he : i = j
    · simpa [m, he] using hj
    · simpa [m, he] using hx i
  obtain ⟨y, hy, hn⟩ := exists_on_generators det _ x hx' hn
  choose w hw hl using hy
  apply hn
  rw [funext hw]
  apply h
  refine Finset.sum_lt_sum ?_ ⟨j, Finset.mem_univ _, by simpa [m] using hl j⟩
  intro i _
  have := hl i
  unfold m at this
  split at this <;> omega

private lemma det_congr (n : ι → ℕ) (h : Vanish P f (∑ i, n i)) {x y : ι → ι → K}
    (hx : ∀ i, x i ∈ lower P f (n i + 1)) (hy : ∀ i, y i - x i ∈ lower P f (n i)) :
    det y = det x := by
  rw [← sub_add_cancel y x, MultilinearMap.map_add_univ, Finset.sum_eq_single ∅]
  · simp
  · intro s _ hs
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    refine det_zero P f n h ?_ j (by simpa [hj] using hy j)
    intro i

    by_cases hi : i ∈ s
    · simpa [hi] using lower_mono P f (Nat.le_succ _) (hy i)
    · simpa [hi] using hx i
  · simp

private lemma split_word {α : Type} {n : ℕ} (v : Fin n → α) (i : Fin n) :
    ∃ l r, ∀ x, List.ofFn (update v i x) = l ++ x :: r := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      exact ⟨[], List.ofFn (fun i ↦ v i.succ), fun x ↦ by simp [List.ofFn_succ]⟩
    | succ i =>
      obtain ⟨l, r, hr⟩ := ih (fun i ↦ v i.succ) i
      refine ⟨v 0 :: l, r, fun x ↦ ?_⟩
      rw [List.ofFn_succ, List.cons_append, ← hr]
      have : (fun j ↦ update v i.succ x j.succ) = update (fun i ↦ v i.succ) i x := by
        ext j
        by_cases e : j = i
        · simp [e]
        · simp [update_of_ne, e]
      rw [this]
      simp [update_of_ne (Ne.symm (Fin.succ_ne_zero i))]

section
variable (n : ι → ℕ)

private def rows (v : (Σ i, Fin (n i)) → P) (i : ι) : ι → K :=
  row P f (List.ofFn (fun j ↦ v ⟨i, j⟩))

omit [Fintype ι] in
private lemma rows_update (v : (Σ i, Fin (n i)) → P) (j : Σ i, Fin (n i)) (x : P) :
    rows P f n (update v j x) = update (rows P f n v) j.1
      (row P f (List.ofFn (update (fun t ↦ v ⟨j.1, t⟩) j.2 x))) := by
  unfold rows
  funext i
  by_cases h : i = j.1
  · subst i
    rw [update_self]
    congr 2
    funext k
    cases j
    simp [update_apply]
  · rw [update_of_ne h]
    congr 2
    funext k
    exact update_of_ne (fun e ↦ h (congrArg Sigma.fst e)) _ _

private def tensor (h : Vanish P f (∑ i, n i)) :
    MultilinearMap (RingHom.id K) (fun _ : (Σ i, Fin (n i)) ↦ ↥P) K := .mk'
  (fun v ↦ det (rows P f n v))
  (by
    intro v j x y
    obtain ⟨l, r, hl⟩ := split_word (fun t ↦ v ⟨j.1, t⟩) j.2
    simp only [rows_update, hl, row_add, MultilinearMap.map_update_add])
  (by
    intro v j a x
    obtain ⟨l, r, hl⟩ := split_word (fun t ↦ v ⟨j.1, t⟩) j.2
    have hlen : (l ++ x :: r).length = n j.1 := by rw [← hl, List.length_ofFn]
    rw [rows_update, rows_update, hl, hl, ← det.map_update_smul]
    apply det_congr P f n h
    · intro i
      by_cases hi : i = j.1
      · rw [hi, update_self]
        exact Submodule.smul_mem _ _ (row_lower _ _ _ (by rw [hlen]; omega))
      · rw [update_of_ne hi]
        exact row_lower _ _ _ (by simp)
    · intro i
      by_cases hi : i = j.1
      · rw [hi, update_self, update_self]
        rw [← hlen]
        exact row_smul_dir P f l r a x
      · rw [update_of_ne hi, update_of_ne hi, sub_self]
        exact Submodule.zero_mem _)
end

private lemma independent (hf : LinearIndependent (constants P) f)
    (s : Finset ι) (c : ι → K) (hc : ∀ i ∉ s, c i = 0)
    (h : ∀ l, ∑ i, c i * row P f l i = 0) : ∀ i, c i = 0 := by
  induction s using Finset.strongInductionOn generalizing c with | _ s ih =>
  intro i
  by_contra hi
  have hi' : i ∈ s := by_contra fun he ↦ hi (hc i he)
  let b j := (c i)⁻¹ * c j
  have bi : b i = 1 := inv_mul_cancel₀ hi
  have hb l : ∑ j, b j * row P f l j = 0 := by
    simp [b, mul_assoc, ← Finset.mul_sum, h]
  have db (d : P) : ∀ j, d.val (b j) = 0 := by
    apply ih _ (Finset.erase_ssubset hi')
    · intro j hj
      by_cases he : j = i
      · simp [he, bi]
      · have : j ∉ s := by simpa [he] using hj
        simp [b, hc j this]
    · intro l
      have := congrArg (d.val ·) (hb l)
      simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_zero,
        Finset.sum_add_distrib] at this
      change (∑ x, b x * row P f (d :: l) x) + _ = 0 at this
      rw [hb (d :: l), zero_add] at this
      simpa [mul_comm] using this
  let v (j) : constants P := ⟨b j, fun d ↦ db d j⟩
  have he : b i = 0 :=
    congrArg Subtype.val ((Fintype.linearIndependent_iff.mp hf) v (hb []) i)
  exact one_ne_zero (bi.symm.trans he)

lemma exists_wr (hf : LinearIndependent (constants P) f) : ∃ w, wr P f w ≠ 0 := by
  have hs : Submodule.span K (Set.range (row P f)) = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    refine le_bot_iff.mp ?_
    intro v hv
    let c i := v (Pi.basisFun K ι i)
    have eq (x : ι → K) : ∑ i, c i * x i = v x := by
      have := congrArg (v ·) ((Pi.basisFun K ι).sum_repr x)
      simpa [map_sum, c, mul_comm] using this
    have hc : ∀ i, c i = 0 := by
      apply independent P f hf Finset.univ c (by simp)
      intro l
      rw [eq]
      exact Submodule.mem_dualAnnihilator _ |>.mp hv _ (Submodule.subset_span ⟨_, rfl⟩)
    rw [Submodule.mem_bot]
    ext x
    simp [← eq, hc]
  let x := (1 : Matrix ι ι K)
  have hx : det x ≠ 0 := show x.det ≠ 0 by simp [x]
  obtain ⟨y, hy, hn⟩ := exists_on_generators det (fun _ ↦ Set.range (row P f)) x (by simp [hs]) hx
  choose w hw using hy
  exact ⟨w, by rwa [← funext hw] at hn⟩

private lemma no_perm (hP : Involutive P) (w : ι → List P)
    (h : Vanish P f (∑ i, (w i).length)) (hn : wr P f w ≠ 0)
    (i j : ι) (hp : (w i).Perm (w j)) : i = j := by
  by_contra hij
  apply hn
  let x := row P f ∘ w
  change det x = 0
  calc
    _ = det (update x i (x j)) := by
      symm
      refine det_congr P f _ h (fun m ↦ row_lower _ _ _ (by exact Nat.lt_succ_self _)) ?_
      intro m
      by_cases hm : m = i
      · rw [hm, update_self, hp.length_eq]
        exact row_perm P f hP hp.symm
      · rw [update_of_ne hm, sub_self]
        exact Submodule.zero_mem _
    _ = 0 := Matrix.detRowAlternating.map_eq_zero_of_eq _ (by simp [Ne.symm hij]) hij

private lemma count_low [FiniteDimensional K P] (hP : Involutive P) (n : ι → ℕ)
    (h : Vanish P f (∑ i, n i)) (v : (Σ i, Fin (n i)) → P)
    (hn : tensor P f n h v ≠ 0) (m : ℕ) :
    Fintype.card {i // n i < m} ≤ m ^ finrank K P := by
  let b := Module.finBasis K P
  obtain ⟨y, hy, hny⟩ := exists_on_generators (tensor P f n h) (fun _ ↦ Set.range b) v
    (fun i ↦ by rw [b.span_eq]; trivial) hn
  choose c hc using hy
  rw [← funext hc] at hny
  let words i := List.ofFn fun t ↦ c ⟨i, t⟩

  let w i := List.ofFn fun t ↦ b (c ⟨i, t⟩)
  let labels (i : {i // n i < m}) (r : Fin (finrank K P)) : Fin m :=
    ⟨(words i.val).count r, lt_of_le_of_lt List.count_le_length (by simpa [words] using i.property)⟩
  have : Injective labels := by
    intro i j he
    refine Subtype.ext (no_perm P f hP w (by simpa [w] using h) hny _ _ ?_)
    have hp : (words i.val).Perm (words j.val) :=
      List.perm_iff_count.mpr fun r ↦ congrArg Fin.val (congrFun he r)
    simpa [words, w, Function.comp_def] using hp.map b
  simpa using Fintype.card_le_of_injective labels this

private lemma wr_smul (w : ι → List P) (h : Vanish P f (∑ i, (w i).length)) (a : K) :
    wr P (a • f) w = a ^ Fintype.card ι * wr P f w := by
  calc
    _ = det (fun i ↦ a • row P f (w i)) := by
      refine det_congr P f _ h ?_ (fun i ↦ row_smul_fun P f a (w i))
      intro i
      exact Submodule.smul_mem _ _ (row_lower _ _ _ (Nat.lt_succ_self _))
    _ = _ := Matrix.det_smul _ _

private lemma count_total [FiniteDimensional K P] (hP : Involutive P) (n : ι → ℕ)
    (h : Vanish P f (∑ i, n i)) (v : (Σ i, Fin (n i)) → P)
    (hn : tensor P f n h v ≠ 0) (m : ℕ) :
    Fintype.card ι * m ≤ Fintype.card (Σ i, Fin (n i)) + m ^ finrank K P * m := by
  have hlo := count_low P f hP n h v hn m
  calc
    _ = ∑ _i : ι, m := by simp
    _ ≤ ∑ i, (n i + if n i < m then m else 0) :=
      Finset.sum_le_sum fun i _ ↦ by split <;> omega
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        ← Fintype.card_subtype]
      exact Nat.add_le_add (by simp [Fintype.card_sigma]) (Nat.mul_le_mul_right m hlo)

theorem exists_tensor [FiniteDimensional K P] (hP : Involutive P)
    (hf : LinearIndependent (constants P) f) :
    ∃ (n : ι → ℕ) (t : MultilinearMap (RingHom.id K) (fun _ : (Σ i, Fin (n i)) ↦ ↥P) K),
      (∃ v, t v ≠ 0) ∧
      (∀ m, Fintype.card ι * m ≤ Fintype.card (Σ i, Fin (n i)) + m ^ finrank K P * m) ∧
      ∀ a : K, ∀ v, a ^ Fintype.card ι * t v =
        wr P (a • f) (fun i ↦ List.ofFn fun j ↦ v ⟨i, j⟩) := by
  classical
  obtain ⟨w₀, hw₀⟩ := exists_wr P f hf
  have hex : ∃ d, ∃ w, wr P f w ≠ 0 ∧ (∑ i, (w i).length) = d := ⟨_, w₀, hw₀, rfl⟩
  obtain ⟨w, hw, hw'⟩ := Nat.find_spec hex
  let n i := (w i).length
  have hv : Vanish P f (∑ i, n i) := by
    unfold n
    rw [hw']
    intro w hlo
    by_contra hn
    exact Nat.find_min hex hlo ⟨w, hn, rfl⟩

  let v (s : Σ i, Fin (n i)) := (w s.1).get s.2
  have hn : tensor P f n hv v ≠ 0 := by
    change wr P f (fun i ↦ List.ofFn (w i).get) ≠ 0
    simpa only [List.ofFn_get]
  refine ⟨_, _, ⟨_, hn⟩, count_total P f hP n hv v hn, fun a v ↦ ?_⟩
  exact (wr_smul P f _ (by simpa using hv) a).symm

end OAI.NumberTheory.Vojta.Geometry.Foliation
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Foliation.UnitBall
section
open Filter Topology
namespace OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}
  {ι : Type} [Fintype ι] {E : ι → Type} [∀ i, AddCommGroup (E i)]
  [∀ i, Module K (E i)] {p : ∀ i, UltrametricSeminorm v (E i)}

lemma multilinear_bound (hs : ∀ i, (p i).Strict)
    {F : Type} [AddCommGroup F] [Module K F] (q : F → ℝ)
    (hz : q 0 = 0) (hsq : ∀ a : K, ∀ y, q (a • y) = v a * q y)
    (t : MultilinearMap (RingHom.id K) E F) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, (∀ i, p i (x i) ≤ 1) → q (t x) ≤ C)
    (x) : q (t x) ≤ C * ∏ i, p i (x i) := by
  by_cases he : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := he
    rw [t.map_coord_zero i hi, hz]
    exact mul_nonneg hC (Finset.prod_nonneg fun i _ ↦ (p i).nonneg _)
  push Not at he
  have ht : Tendsto (fun c ↦ C * ∏ i, c * p i (x i))
      (𝓝[>] (1 : ℝ)) (𝓝 (C * ∏ i, p i (x i))) := by
    have : Continuous (fun c ↦ C * ∏ i, c * p i (x i)) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const]
      fun_prop
    simpa only [one_mul] using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 1) (this.tendsto 1)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with c hc
  change 1 < c at hc
  choose a ha hb using fun i ↦ hs i _ (he i) c hc
  have pa i : 0 < v (a i) := by nlinarith [ha i, hb i]

  have hb' : q (t x) ≤ (∏ i, v (a i)) * C := by
    have sm := t.map_smul_univ (fun i => (a i)⁻¹) x
    simp only [RingHom.id_apply] at sm
    rw [← inv_mul_le_iff₀ (Finset.prod_pos fun i _ ↦ pa i),
      ← map_prod, ← map_inv₀, ← Finset.prod_inv_distrib, ← hsq, ← sm]
    refine h _ (fun i ↦ ?_)
    rw [UltrametricSeminorm.smul, map_inv₀, inv_mul_le_iff₀ (pa i), mul_one]
    exact ha i
  refine hb'.trans ?_
  rw [mul_comm _ C]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ ↦ (pa i).le)
    (fun i _ ↦ (hb i).le)) hC

lemma multilinear_bound_scalar (hs : ∀ i, (p i).Strict)
    (t : MultilinearMap (RingHom.id K) E K) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, (∀ i, p i (x i) ≤ 1) → v (t x) ≤ C)
    (x) : v (t x) ≤ C * ∏ i, p i (x i) :=
  multilinear_bound hs v (map_zero _) (map_mul _) t C hC h x

end OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm
end
end
