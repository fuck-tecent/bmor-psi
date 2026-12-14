import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part065Final
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part001Poisson
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part010Upgrade
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part015Protocol
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Places.ProductFormula
section

/-!
# Product-formula means on ℂ

The places include archimedean embeddings and nonarchimedean absolute values, including ones
trivial on ℚ. The mean acts on all real-valued functions. Positivity is imposed on functions
dominated by sums of absolute logarithms and an archimedean term. Countable additivity is
unnecessary.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

abbrev Arch := ℂ ≃ₐ[ℚ] ℂ

structure FinitePlace where
  abv : AbsoluteValue ℂ ℝ
  nonarch : IsNonarchimedean abv
  nontriv : ∃ x, 1 < abv x

inductive Place
  | arch (σ : Arch)
  | fin (v : FinitePlace)

namespace Place

def a : Place → ℝ
  | .arch _ => 1
  | .fin _ => 0

@[simp] lemma a_arch (σ : Arch) : (arch σ).a = 1 := rfl
@[simp] lemma a_fin (v : FinitePlace) : (fin v).a = 0 := rfl

lemma a_nonneg (v : Place) : 0 ≤ v.a := by cases v <;> simp

def abv : Place → AbsoluteValue ℂ ℝ
  | .arch σ => (IsAbsoluteValue.toAbsoluteValue norm).comp
      (f := σ.toAlgHom.toRingHom) σ.injective
  | .fin v => v.abv

@[simp] lemma abv_arch (σ : Arch) (x : ℂ) : (arch σ).abv x = ‖σ x‖ := rfl
@[simp] lemma abv_fin (v : FinitePlace) : (fin v).abv = v.abv := rfl

/-- Log size with value zero also used at zero. -/
def log (v : Place) (x : ℂ) : ℝ := Real.log (v.abv x)

variable (v : Place)

@[simp] lemma log_zero : v.log 0 = 0 := by simp [log]
@[simp] lemma log_one : v.log 1 = 0 := by simp [log]
@[simp] lemma log_neg (x : ℂ) : v.log (-x) = v.log x := by simp [log]
@[simp] lemma log_inv (x : ℂ) : v.log x⁻¹ = -v.log x := by simp [log]

lemma log_mul {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    v.log (x * y) = v.log x + v.log y := by
  simp only [log, map_mul, Real.log_mul (v.abv.pos hx).ne' (v.abv.pos hy).ne']

lemma log_pow (x : ℂ) (n : ℕ) : v.log (x ^ n) = n * v.log x := by
  simp [log, Real.log_pow]

lemma abv_le_exp_log (x : ℂ) : v.abv x ≤ Real.exp (v.log x) :=
  Real.le_exp_log _

lemma abv_le_exp_iff {x : ℂ} (hx : x ≠ 0) (r : ℝ) :
    v.abv x ≤ Real.exp r ↔ v.log x ≤ r :=
  (Real.log_le_iff_le_exp (v.abv.pos hx)).symm

end Place

/--
The order ideal of real-valued functions dominated in absolute value by
a finite linear combination of `a` (the indicator of infinity) and
absolute log sizes, pulled back along a given map to places.
-/
inductive LogBoundedOn {ι : Type*} (π : ι → Place) : (ι → ℝ) → Prop
  | a : LogBoundedOn π (fun i => (π i).a)
  | log (x : ℂ) : LogBoundedOn π (fun i => (π i).log x)
  | add {f g} : LogBoundedOn π f → LogBoundedOn π g → LogBoundedOn π (fun i => f i + g i)
  | const_mul (c : ℝ) {f} : LogBoundedOn π f → LogBoundedOn π (fun i => c * f i)
  | smaller {f g} : LogBoundedOn π g → (∀ i, |f i| ≤ |g i|) → LogBoundedOn π f

abbrev Light : (Place → ℝ) → Prop := LogBoundedOn id
abbrev ArchLogBounded : (Arch → ℝ) → Prop := LogBoundedOn Place.arch
abbrev FiniteLogBounded : (FinitePlace → ℝ) → Prop := LogBoundedOn Place.fin

namespace LogBoundedOn

variable {ι κ : Type*} {π : ι → Place} {f g : ι → ℝ}

lemma mono_abs (hg : LogBoundedOn π g) (h : ∀ i, |f i| ≤ g i) : LogBoundedOn π f :=
  hg.smaller fun i => (h i).trans (le_abs_self _)

lemma mono (hg : LogBoundedOn π g) (hn : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) :
    LogBoundedOn π f := hg.mono_abs fun i => by rw [abs_of_nonneg (hn i)]; exact h i

lemma zero : LogBoundedOn π (fun _ => 0) := by simpa using (a (π := π)).const_mul 0

lemma neg (hf : LogBoundedOn π f) : LogBoundedOn π (fun i => - f i) := by
  simpa using hf.const_mul (-1)

lemma sub (hf : LogBoundedOn π f) (hg : LogBoundedOn π g) :
    LogBoundedOn π (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mul_const (hf : LogBoundedOn π f) (c : ℝ) : LogBoundedOn π (fun i => f i * c) := by
  simpa only [mul_comm c] using hf.const_mul c

lemma div_const (hf : LogBoundedOn π f) (c : ℝ) : LogBoundedOn π (fun i => f i / c) := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

lemma abs (hf : LogBoundedOn π f) : LogBoundedOn π (fun i => |f i|) :=
  hf.smaller fun _ => le_of_eq (abs_abs _)

lemma sandwich {lo hi : ι → ℝ} (hlo : LogBoundedOn π lo) (hhi : LogBoundedOn π hi)
    (hl : ∀ i, lo i ≤ f i) (hu : ∀ i, f i ≤ hi i) : LogBoundedOn π f := by
  refine (hlo.abs.add hhi.abs).mono_abs fun i => abs_le'.mpr ⟨?_, ?_⟩
  · exact (hu i).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  · exact (neg_le_neg (hl i)).trans
      ((neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _)))

lemma max (hf : LogBoundedOn π f) (hg : LogBoundedOn π g) :
    LogBoundedOn π (fun i => max (f i) (g i)) :=
  hf.sandwich (hf.abs.add hg.abs) (fun _ => le_max_left ..)
    (fun _ => max_le
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))))

lemma min (hf : LogBoundedOn π f) (hg : LogBoundedOn π g) :
    LogBoundedOn π (fun i => min (f i) (g i)) := by
  simpa only [neg_sup, neg_neg] using (hf.neg.max hg.neg).neg

lemma indicator (hf : LogBoundedOn π f) (s : Set ι) :
    LogBoundedOn π (s.indicator f) :=
  hf.smaller fun i => by by_cases h : i ∈ s <;> simp [h]

lemma sum {F : κ → ι → ℝ} (s : Finset κ) (h : ∀ k ∈ s, LogBoundedOn π (F k)) :
    LogBoundedOn π (fun i => ∑ k ∈ s, F k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (π := π))
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma sup' {F : κ → ι → ℝ} {s : Finset κ} (hne : s.Nonempty)
    (h : ∀ k ∈ s, LogBoundedOn π (F k)) :
    LogBoundedOn π (fun i => s.sup' hne fun k => F k i) := by
  refine (sum s fun j hj => (h j hj).abs).mono_abs fun i => ?_
  obtain ⟨k,hk,e⟩ := Finset.exists_mem_eq_sup' hne (fun k => F k i)
  rw [e]
  exact Finset.single_le_sum (f := fun j => |F j i|) (fun _ _ => abs_nonneg _) hk

lemma comp (hf : LogBoundedOn π f) (g : κ → ι) :
    LogBoundedOn (fun k => π (g k)) (fun k => f (g k)) := by
  induction hf with
  | a => exact .a
  | log x => exact .log x
  | add _ _ i j => exact i.add j
  | const_mul c _ i => exact i.const_mul c
  | smaller _ h i => exact i.smaller (fun j => h (g j))

lemma exists_global (hf : LogBoundedOn π f) :
    ∃ g : Place → ℝ, Light g ∧ (∀ v, 0 ≤ g v) ∧ ∀ i, |f i| ≤ g (π i) := by
  induction hf with
  | a => exact ⟨_, .a, Place.a_nonneg, fun _ => (abs_of_nonneg (Place.a_nonneg _)).le⟩
  | log x => exact ⟨_, (log x).abs, fun _ => abs_nonneg _, fun _ => le_rfl⟩
  | add _ _ ih jh =>
    obtain ⟨g,hg,gn,gle⟩ := ih
    obtain ⟨r,hr,rn,rle⟩ := jh
    exact ⟨_, hg.add hr, fun v => add_nonneg (gn v) (rn v),
      fun i => (abs_add_le ..).trans (add_le_add (gle i) (rle i))⟩
  | const_mul c _ ih =>
    obtain ⟨g,hg,gn,gle⟩ := ih
    exact ⟨_, hg.const_mul |c|, fun v => mul_nonneg (abs_nonneg c) (gn v),
      fun i => (abs_mul ..).le.trans (mul_le_mul_of_nonneg_left (gle i) (abs_nonneg c))⟩
  | smaller _ h ih =>
    obtain ⟨g,hg,gn,gle⟩ := ih
    exact ⟨g,hg,gn,fun i => (h i).trans (gle i)⟩

end LogBoundedOn

lemma Light.arch {f} (h : Light f) : ArchLogBounded (fun σ => f (.arch σ)) := h.comp _
lemma Light.fin {f} (h : Light f) : FiniteLogBounded (fun v => f (.fin v)) := h.comp _

lemma ArchLogBounded.const (r : ℝ) : ArchLogBounded (fun _ => r) := by
  have h : ArchLogBounded (fun _ => 1) := .a
  simpa only [mul_one] using h.const_mul r

lemma ArchLogBounded.bdd {f} (r : ℝ) (h : ∀ σ, |f σ| ≤ r) : ArchLogBounded f :=
  (ArchLogBounded.const r).mono_abs h

lemma light_iff (f : Place → ℝ) :
    Light f ↔ ArchLogBounded (fun σ => f (.arch σ)) ∧ FiniteLogBounded (fun v => f (.fin v)) := by
  refine ⟨fun h => ⟨h.arch,h.fin⟩, fun ⟨ha,hf⟩ => ?_⟩
  obtain ⟨g,hg,gn,gle⟩ := ha.exists_global
  obtain ⟨r,hr,rn,rle⟩ := hf.exists_global
  exact (hg.add hr).mono_abs fun
    | .arch σ => (gle σ).trans (le_add_of_nonneg_right (rn _))
    | .fin v => (rle v).trans (le_add_of_nonneg_left (gn _))

/-- Data of a product-formula mean. -/
structure Law where
  arch : (Arch → ℝ) →ₗ[ℝ] ℝ
  fin : (FinitePlace → ℝ) →ₗ[ℝ] ℝ
  arch_nonneg : ∀ {f}, ArchLogBounded f → (∀ σ, 0 ≤ f σ) → 0 ≤ arch f
  fin_nonneg : ∀ {f}, FiniteLogBounded f → (∀ v, 0 ≤ f v) → 0 ≤ fin f
  arch_one : arch (fun _ => 1) = 1
  prod (x : ℂ) :
    arch (fun σ => (Place.arch σ).log x) + fin (fun v => (Place.fin v).log x) = 0

section mean
variable {ι : Type*} (E : (ι → ℝ) →ₗ[ℝ] ℝ)
include E

lemma mean_add (f g : ι → ℝ) : E (fun i => f i + g i) = E f + E g := map_add E f g
lemma mean_sub (f g : ι → ℝ) : E (fun i => f i - g i) = E f - E g := map_sub E f g
lemma mean_neg (f : ι → ℝ) : E (fun i => -f i) = -E f := map_neg E f
lemma mean_zero : E (fun _ => 0) = 0 := map_zero E

lemma mean_const_mul (c : ℝ) (f : ι → ℝ) : E (fun i => c * f i) = c * E f :=
  E.map_smul c f

lemma mean_mul_const (f : ι → ℝ) (c : ℝ) : E (fun i => f i * c) = E f * c := by
  simp only [mul_comm _ c, mean_const_mul]

lemma mean_div_const (f : ι → ℝ) (c : ℝ) : E (fun i => f i / c) = E f / c := by
  simp only [div_eq_mul_inv, mean_mul_const]

lemma mean_sum {κ : Type*} (s : Finset κ) (f : κ → ι → ℝ) :
    E (fun i => ∑ k ∈ s, f k i) = ∑ k ∈ s, E (f k) := by
  simp only [← Finset.sum_apply, map_sum]

end mean

namespace Law
variable (μ : Law)

def mean : (Place → ℝ) →ₗ[ℝ] ℝ :=
  μ.arch.comp (LinearMap.funLeft ℝ ℝ Place.arch) +
  μ.fin.comp (LinearMap.funLeft ℝ ℝ Place.fin)

lemma mean_apply (f : Place → ℝ) :
    μ.mean f = μ.arch (fun σ => f (.arch σ)) + μ.fin (fun v => f (.fin v)) := rfl

lemma arch_mono {f g} (hf : ArchLogBounded f) (hg : ArchLogBounded g) (h : ∀ σ, f σ ≤ g σ) :
    μ.arch f ≤ μ.arch g := by
  rw [← sub_nonneg, ← mean_sub]
  exact μ.arch_nonneg (hg.sub hf) (fun σ => sub_nonneg.mpr (h σ))

lemma fin_mono {f g} (hf : FiniteLogBounded f) (hg : FiniteLogBounded g) (h : ∀ v, f v ≤ g v) :
    μ.fin f ≤ μ.fin g := by
  rw [← sub_nonneg, ← mean_sub]
  exact μ.fin_nonneg (hg.sub hf) (fun v => sub_nonneg.mpr (h v))

lemma mono {f g} (hf : Light f) (hg : Light g) (h : ∀ v, f v ≤ g v) :
    μ.mean f ≤ μ.mean g := add_le_add (μ.arch_mono hf.arch hg.arch (fun _ => h _))

    (μ.fin_mono hf.fin hg.fin (fun _ => h _))

lemma nonneg {f} (hf : Light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ μ.mean f := add_nonneg (μ.arch_nonneg hf.arch (fun _ => h _))

    (μ.fin_nonneg hf.fin (fun _ => h _))

@[simp] lemma arch_const (c : ℝ) : μ.arch (fun _ => c) = c := by
  simpa [μ.arch_one] using mean_const_mul μ.arch c (fun _ => 1)

@[simp] lemma mean_a : μ.mean Place.a = 1 := by
  simp [mean_apply, mean_zero]

@[simp] lemma mean_log (x : ℂ) : μ.mean (fun v => v.log x) = 0 := μ.prod x

/-- Probability mass of an event among the archimedean places. -/
def mass (s : Set Arch) := μ.arch (s.indicator (fun _ => 1))

lemma mass_nonneg (s : Set Arch) : 0 ≤ μ.mass s :=
  μ.arch_nonneg ((ArchLogBounded.const _).indicator s)
    (fun σ => by by_cases h : σ ∈ s <;> simp [h])

lemma mass_mono {s t : Set Arch} (hst : s ⊆ t) : μ.mass s ≤ μ.mass t := by
  refine μ.arch_mono ((ArchLogBounded.const _).indicator s) ((ArchLogBounded.const _).indicator t) fun σ => ?_
  by_cases h : σ ∈ s
  · simp [h, hst h]
  · by_cases ht : σ ∈ t <;> simp [h, ht]

@[simp] lemma mass_univ : μ.mass Set.univ = 1 := by simp [mass]
lemma mass_le_one (s : Set Arch) : μ.mass s ≤ 1 :=
  (μ.mass_mono (Set.subset_univ _)).trans μ.mass_univ.le

/-- Scalar height. -/
def h (x : ℂ) := μ.mean (fun v => max (v.log x) 0)

lemma h_nonneg (x : ℂ) : 0 ≤ μ.h x :=
  μ.nonneg (.max (.log x) .zero) fun _ => le_max_right ..

end Law

/-- Flexibility in selection of the mean. -/
def Adjustable (good : Law → Prop) : Prop :=
  ∀ μ : Law, ∃ ν : Law, good ν ∧ ν.h = μ.h ∧
    ∀ (s : Set Arch) (t : Set ℂ), t.Finite →
      (∀ σ τ : Arch, (∀ x ∈ t, σ x = τ x) → σ ∈ s → τ ∈ s) →
      ν.mass s = μ.mass s

end OAI.NumberTheory.Transcendence.Schanuel.Places

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Defs
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

section
variable {X Y : Type}

/-- Euclidean length -/
def eu [Fintype X] (x : X → ℂ) : ℝ := ‖WithLp.toLp 2 x‖

/-- Read matrix as (output × input) coefficient tensor -/
def vec {R : Type*} (M : Matrix X Y R) (p : X × Y) := M p.1 p.2

/-- Operator norm bound (valid irrespective of matrix norm scopes) -/
def Op [Fintype X] [Fintype Y] (M : Matrix X Y ℂ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ u : Y → ℂ, eu (M *ᵥ u) ≤ b * eu u

end

structure Thermal (t : ℝ) where
  tpos : 0 < t
  ρ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x) : 0 ≤ ρ L x
  pos {X} [Finite X] [Nonempty X] (L : Layout Plane X) {x} : x ≠ 0 → 0 < ρ L x
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  smul {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x) (c : ℂ) :
    ρ L (c • x) = ‖c‖ ^ t * ρ L x
  continuous {X} [Finite X] [Nonempty X] (L : Layout Plane X) : Continuous (ρ L)
  prod {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (x) :
    ρ (Layout.pi L) (tpi x) = ∏ i, ρ (L i) (x i)
  kernel {X Y} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {LX : Layout Plane X} {LY : Layout Plane Y} {M : Matrix X Y ℂ} {a b : ℝ}
    (h : TP (LX.prod LY) (vec M) a) (hop : Op M b) (y) :
    ρ LX (M *ᵥ y) ≤ 2 ^ a * b ^ t * ρ LY y
  sum {X} [Finite X] [Nonempty X] {s : Finset Plane} {L : Layout Plane X}
    {I : Type} [Fintype I] (hs : s.Nonempty) (hL : L.supp ⊆ s) (x : I → X → ℂ) :
    ρ L (∑ i, x i) ^ (width s + t)⁻¹ ≤ ∑ i, ρ L (x i) ^ (width s + t)⁻¹
  direct {X} [Finite X] [Nonempty X] {s : Finset Plane} {L : Layout Plane X}
    {I : Type} [Fintype I] {x : I → X → ℂ} (hx : Profile.Block s L x) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) :
    ρ L (∑ i, x i) ^ (width s + t/2)⁻¹ = ∑ i, ρ L (x i) ^ (width s + t/2)⁻¹

variable {t : ℝ}

/-- Address a price coordinate. -/
structure Coord where
  X : Type
  [fin : Finite X]
  [ne : Nonempty X]
  layout : Layout Plane X
  val : X → ℂ

instance fieldsch19396p0 : OAI.schProjectionType (@Coord.fin) := @Coord.fin
instance fieldsch19396p1 : OAI.schProjectionType (@Coord.ne) := @Coord.ne

def Thermal.eval (P : Thermal t) (c : Coord) : ℝ := P.ρ c.layout c.val

instance : TopologicalSpace (Thermal t) :=
  TopologicalSpace.induced Thermal.eval inferInstance

/-- Log nat, default 0 -/
def Thermal.log (P : Thermal t) {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → ℂ) := Real.log (P.ρ L x)

/-- Thermal upper bounds relative to a profile `v`, an embedding `σ`,
and a subfield `K`. Only the values of σ on K matter. -/
structure ProfileBound (P : Thermal t) (v : Profile) (σ : ℂ → ℂ) (K : Subfield ℂ) : Prop where
  upper {X} [Fintype X] [Nonempty X] (L : Layout Plane X) {x : X → ℂ} (hx : ∀ i, x i ∈ K) :
    P.ρ L (σ ∘ x) ≤ v.ρ L x * eu (σ ∘ x) ^ t
  kernel {X Y} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (LX : Layout Plane X) (LY : Layout Plane Y)
    {M : Matrix X Y ℂ} (h : ∀ i j, M i j ∈ K)
    {b : ℝ} (hop : Op (M.map σ) b) (y : Y → ℂ) :
    P.ρ LX (M.map σ *ᵥ y) ≤ v.ρ (LX.prod LY) (vec M) * b ^ t * P.ρ LY y

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.Score.Basic
section

/-!
# Cold score extension of a plane price

Towards Schanuel, following MH §B7 “Scored tensors and the cold wire”.
Here we extend the Tensor.Flat.Profile API for scores.

Scores on a tensor format are just a function of the index. We
particularly want scores that are sums of per-leg contributions
(`IsScore`). For flexibility some definitions don't require `IsScore`.

Main prices:

* `rate`: exponential units, like Profile's `ρ`. Pairing be much less
  than one even on nonzero tensors (negative scores).
* `fee`: evaluated on **nonzero** tensors, the natural logarithm,
  i.e. MH's H⁎.

Scores are in nats. Beware `Profile.log` in bits.
`Profile.overhead` on a finite set of sites is the temperature/width
parameter, i.e. price in bits of one shared bit. So sharp (direct) sum
rules should use exponent inverse-overhead on exponential prices;
coarse sum incurs fee increment at most overhead × log (term count).

We formulate the sector supremum using all pure masks (and score lower
bounds on the mask's support) for simplicity.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

/-! ### Scores -/

/-- Additive score: sum of per-site contributions (and a constant). -/
def IsScore (L : Layout S X) (s : X → ℝ) : Prop :=
  L.Pure (fun x => Multiplicative.ofAdd (s x))

/-- Scores at a power. -/
abbrev total (s : X → ℝ) (n : ℕ) : (Fin n → X) → ℝ := fun x => ∑ i, s (x i)

namespace IsScore

open Multiplicative
variable {L : Layout S X} {M : Layout S Y} {s : X → ℝ}

theorem const (L : Layout S X) (c : ℝ) : IsScore L (fun _ => c) :=
  L.pure_const _

theorem zero (L : Layout S X) : IsScore L 0 := const L 0

theorem of_at {a : S} (h : L.At a s) : IsScore L s :=
  (h.then_apply ofAdd).pure

theorem atom (a : S) (s : X → ℝ) : IsScore (Layout.atom a X) s :=
  of_at (Layout.at_atom a s)

theorem congr (hs : IsScore L s) {t} (h : ∀ x, s x = t x) : IsScore L t :=
  funext h ▸ hs

theorem add (hs : IsScore L s) {t} (ht : IsScore L t) :
    IsScore L (fun x => s x + t x) :=
  Layout.Pure.mul hs ht

theorem mul (hs : IsScore L s) (c : ℝ) : IsScore L (fun x => c * s x) :=
  Layout.Pure.hom hs
    (⟨⟨fun x => ofAdd (c * x.toAdd), by simp⟩, by simp [mul_add]⟩ :
      Multiplicative ℝ →* Multiplicative ℝ)

theorem neg (hs : IsScore L s) : IsScore L (fun x => -s x) :=
  (hs.mul (-1)).congr (fun _ => neg_one_mul _)

theorem sub (hs : IsScore L s) {t} (ht : IsScore L t) :
    IsScore L (fun x => s x - t x) :=
  (hs.add ht.neg).congr (fun _ => (sub_eq_add_neg _ _).symm)

theorem finset_sum {I : Type*} {B : Finset I} {t : I → X → ℝ}
    (h : ∀ i ∈ B, IsScore L (t i)) :
    IsScore L (fun x => ∑ i ∈ B, t i x) :=
  (Layout.pure_prod h).congr fun _ => by simp

theorem sum {I : Type*} [Fintype I] {t : I → X → ℝ}
    (h : ∀ i, IsScore L (t i)) :
    IsScore L (fun x => ∑ i, t i x) :=
  finset_sum (fun i _ => h i)

theorem pull (hs : IsScore L s) {f : Y → X} (hf : M.Local L f) :
    IsScore M (fun y => s (f y)) :=
  Layout.Pure.pull (T := fun x => ofAdd (s x)) hs hf

theorem prod (hs : IsScore L s) {t} (ht : IsScore M t) :
    IsScore (L.prod M) (fun z => s z.1 + t z.2) :=
  Layout.Pure.tmul hs ht

theorem pi {I : Type} [Fintype I] {A : I → Type} {D : ∀ i, Layout S (A i)}
    {u : ∀ i, A i → ℝ} (h : ∀ i, IsScore (D i) (u i)) :
    IsScore (Layout.pi D) (fun x => ∑ i, u i (x i)) :=
  sum fun i => (h i).pull (Layout.local_eval D i)

theorem pow (hs : IsScore L s) (n : ℕ) : IsScore (L.pow n) (total s n) :=
  pi fun _ => hs

theorem map (hs : IsScore L s) {S' : Type} (f : S → S') : IsScore (L.map f) s :=
  Layout.Pure.map hs f

theorem factor (hs : IsScore L s) (A : Finset S) (hA : L.supp ⊆ A) :
    ∃ c : ℝ, ∃ f : S → X → ℝ, (∀ a, L.At a (f a)) ∧
      ∀ x, s x = c + ∑ a ∈ A, f a x := by
  obtain ⟨c, f, hf, he⟩ := Layout.Pure.factor hs A hA
  refine ⟨c.toAdd, fun a x => (f a x).toAdd, hf, fun x => ?_⟩
  simpa using congrArg toAdd (he x)

end IsScore

/-! ### Rates -/

/-- A price witnessed by a pure mask and lower bound on its scores. -/
def Hit (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ)
    (r : ℝ) : Prop :=
  ∃ (M : X → ℂ) (c : ℝ), L.Pure M ∧
    (∀ x, M x ≠ 0 → c ≤ s x) ∧ r = v.ρ L (T * M) * Real.exp c

/-- Organization of lower bounds on `rate`. -/
def Bid (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ)
    (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ n : ℕ, 0 < n ∧ Hit v (L.pow n) (tpow T n) (total s n) (r ^ n)

/-- Exponential-unit cold price with scores. -/
def rate (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ) : ℝ :=
  sSup {r | Bid v L T s r}

/-- Cold price with scores, for use on **nonzero** tensors.
In natural logarithmic units. -/
def fee (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ) : ℝ :=
  Real.log (rate v L T s)

variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {v : Profile} {L : Layout Plane X} {T : X → ℂ} {s : X → ℝ} {r : ℝ}

lemma Hit.nonneg (h : Hit v L T s r) : 0 ≤ r := by
  obtain ⟨M, c, -, -, rfl⟩ := h
  exact mul_nonneg (v.nonneg ..) (Real.exp_pos _).le

lemma Hit.bound (h : Hit v L T s r) {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    r ≤ v.ρ L T * Real.exp b := by
  obtain ⟨M, c, hM, hc, rfl⟩ := h
  by_cases hz : T * M = 0
  · rw [hz, v.zero, zero_mul]
    exact mul_nonneg (v.nonneg ..) (Real.exp_pos _).le
  obtain ⟨x, hx⟩ : ∃ x, (T * M) x ≠ 0 :=
    not_forall.mp fun e => hz (funext e)
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hx
  exact mul_le_mul (v.mono (Layout.res_mul _ hM))
    (Real.exp_le_exp.mpr ((hc x h2).trans (hb x h1)))
    (Real.exp_pos _).le (v.nonneg ..)

lemma Bid.bound (h : Bid v L T s r) {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    r ≤ v.ρ L T * Real.exp b := by
  obtain ⟨hr,n,hn,hb'⟩ := h
  apply (pow_le_pow_iff_left₀ hr (mul_nonneg (v.nonneg ..) (Real.exp_pos _).le) hn.ne').mp
  rw [mul_pow, ← v.pow, ← Real.exp_nat_mul]
  apply hb'.bound
  intro x hx
  simpa using (Finset.sum_le_sum fun i hi => hb _ (Finset.prod_ne_zero_iff.mp hx i hi))

lemma Hit.pi {I : Type} [Fintype I] {A : I → Type}
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {D : ∀ i, Layout Plane (A i)} {U : ∀ i, A i → ℂ} {t : ∀ i, A i → ℝ} {b : I → ℝ}
    (h : ∀ i, Hit v (D i) (U i) (t i) (b i)) :
    Hit v (Layout.pi D) (tpi U) (fun x => ∑ i, t i (x i)) (∏ i, b i) := by
  choose M c hM hc he using h
  refine ⟨tpi M, ∑ i, c i, Layout.pure_tpi hM, fun x hx => ?_, ?_⟩
  · exact Finset.sum_le_sum fun i hi => hc i _ (Finset.prod_ne_zero_iff.mp hx i hi)
  · have hh : tpi U * tpi M = tpi (fun i => U i * M i) := by
      ext x; simp [Finset.prod_mul_distrib]
    rw [hh, v.prod, Real.exp_sum, ← Finset.prod_mul_distrib]
    simp only [he]

lemma Hit.pow (h : Hit v L T s r) (n : ℕ) :
    Hit v (L.pow n) (tpow T n) (total s n) (r ^ n) := by
  simpa using Hit.pi fun (_ : Fin n) => h

lemma Hit.bid (h : Hit v L T s r) : Bid v L T s r :=
  ⟨h.nonneg, 1, by simp, h.pow _⟩

lemma Bid.le (h : Bid v L T s r) : r ≤ rate v L T s := by
  obtain ⟨x,hx⟩ := Finite.exists_max s
  exact le_csSup ⟨_, fun _ hr => Bid.bound hr (fun y _ => hx y)⟩ h

lemma Hit.le (h : Hit v L T s r) : r ≤ rate v L T s := h.bid.le

lemma Bid.zero : Bid v L T s 0 :=
  Hit.bid ⟨0, 0, L.pure_const _, fun _ h => (h rfl).elim, by rw [mul_zero, v.zero, zero_mul]⟩

lemma rate_le (h : ∀ a, Bid v L T s a → a ≤ r) : rate v L T s ≤ r :=
  csSup_le ⟨_, Bid.zero⟩ h

variable (v L T s)

lemma rate_nonneg : 0 ≤ rate v L T s := Bid.zero.le

lemma rate_le_of_bound {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    rate v L T s ≤ v.ρ L T * Real.exp b :=
  rate_le fun _ hr => hr.bound hb

lemma mask_le_rate {M : X → ℂ} {c} (hM : L.Pure M) (hc : ∀ x, M x ≠ 0 → c ≤ s x) :
    v.ρ L (T * M) * Real.exp c ≤ rate v L T s :=
  Hit.le ⟨M, c, hM, hc, rfl⟩

lemma le_rate {b} (hb : ∀ x, b ≤ s x) : v.ρ L T * Real.exp b ≤ rate v L T s := by
  simpa using mask_le_rate v L T s (M := 1) (L.pure_const _) (fun x _ => hb x)

lemma entry_le_rate (x) (hx : T x ≠ 0) : Real.exp (s x) ≤ rate v L T s := by
  let M : X → ℂ := fun y => if y = x then 1 else 0
  have hM : L.Pure M := Layout.pure_eq L.local_id (L.local_const L x)
  refine le_trans ?_ (mask_le_rate v L T s (c := s x) hM ?_)
  · refine le_mul_of_one_le_left (Real.exp_pos _).le (v.one_le L ?_)
    intro h
    exact hx (by simpa [M] using congrFun h x)
  · simp [M]

lemma rate_const (c : ℝ) : rate v L T (fun _ => c) = v.ρ L T * Real.exp c :=
  le_antisymm (rate_le_of_bound v L T _ (fun _ _ => le_rfl)) (le_rate v L T _ (fun _ => le_rfl))

lemma rate_plain : rate v L T 0 = v.ρ L T :=
  (rate_const v L T 0).trans (by simp)

@[simp] lemma rate_zero : rate v L 0 s = 0 := by
  apply le_antisymm _ (rate_nonneg ..)
  exact (rate_le_of_bound v L 0 s (b := 0) (by simp)).trans (by rw [v.zero, zero_mul])

variable {T}
lemma rate_pos (h : T ≠ 0) : 0 < rate v L T s := by
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := not_forall.mp (fun e => h (funext e))
  exact (Real.exp_pos _).trans_le (entry_le_rate v L T s x hx)

@[simp] lemma rate_eq_zero : rate v L T s = 0 ↔ T = 0 :=
  ⟨fun he => by_contra fun h => (rate_pos v L s h).ne' he, fun he => he ▸ rate_zero ..⟩

lemma exp_fee (h : T ≠ 0) : Real.exp (fee v L T s) = rate v L T s :=
  Real.exp_log (rate_pos v L s h)

variable {v L s} {M : Layout Plane Y} {U : Y → ℂ} {t : Y → ℝ}

lemma Hit.equiv (h : Hit v L T s r)
    (e : Y ≃ X) (he : M.Local L e)
    (hU : ∀ y, U y = T (e y)) (ht : ∀ y, t y = s (e y)) :
    Hit v M U t r := by
  obtain ⟨m,c,hm,hc,rfl⟩ := h
  refine ⟨_, c, hm.pull he, fun y hy => (ht y).symm ▸ hc _ hy, ?_⟩
  symm
  congr 1
  exact v.equiv e he (fun y => by simp [hU])

lemma Hit.equiv_iff
    (e : Y ≃ X) (he : M.Local L e)
    (hU : ∀ y, U y = T (e y)) (ht : ∀ y, t y = s (e y)) :
    Hit v M U t r ↔ Hit v L T s r :=
  ⟨fun h => h.equiv e.symm he.symm (by simp [hU]) (by simp [ht]),
    fun h => h.equiv e he hU ht⟩

lemma rate_equiv (v : Profile)
    (e : Y ≃ X) (he : M.Local L e)
    (hU : ∀ y, U y = T (e y)) (ht : ∀ y, t y = s (e y)) :
    rate v M U t = rate v L T s := by
  unfold rate Bid
  congr 1
  ext r
  refine and_congr_right fun _ => exists_congr fun n => and_congr_right fun _ =>
    Hit.equiv_iff (Equiv.piCongrRight fun _ => e) (fun _ _ _ h i => he _ (h i)) ?_ ?_
  · simp [hU]
  · simp [total, ht]

lemma hit_pow_mul (m n : ℕ) :
    Hit v (L.pow (m*n)) (tpow T (m*n)) (total s (m*n)) r ↔
    Hit v ((L.pow n).pow m) (tpow (tpow T n) m) (total (total s n) m) r := by
  refine Hit.equiv_iff ((finProdFinEquiv.symm.arrowCongr (.refl _)).trans
    (Equiv.curry ..)) (fun _ _ _ h i j => h _) (fun x => ?_) (fun x => ?_)
  · simpa only [Fintype.prod_prod_type] using!
      (finProdFinEquiv.prod_comp (fun i => T (x i))).symm
  · simpa only [Fintype.sum_prod_type] using!
      (finProdFinEquiv.sum_comp (fun i => s (x i))).symm

lemma Hit.repeat {n : ℕ} (h : Hit v (L.pow n) (tpow T n) (total s n) (r ^ n))
    {m : ℕ} (hm : n ∣ m) :
    Hit v (L.pow m) (tpow T m) (total s m) (r ^ m) := by
  obtain ⟨k,rfl⟩ := hm
  rw [mul_comm n, hit_pow_mul, pow_mul']
  exact h.pow k

open Filter Topology

lemma rate_limit (v : Profile) (L : Layout Plane X) (T s) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (rate v L T s)) ∧ ∀ n, Bid v L T s (a n) := by
  obtain ⟨a, -, ht, ha⟩ := exists_seq_tendsto_sSup (S := {r | Bid v L T s r})
    ⟨_,Bid.zero⟩ ⟨_,fun _ => Bid.le⟩
  exact ⟨a,ht,ha⟩

section Product
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
variable {D : ∀ i, Layout Plane (A i)} {V : ∀ i, A i → ℂ} {u : ∀ i, A i → ℝ}

lemma hit_transpose (n : ℕ) :
    Hit v ((Layout.pi D).pow n) (tpow (tpi V) n) (total (fun x => ∑ i, u i (x i)) n) r ↔
    Hit v (Layout.pi fun i => (D i).pow n) (tpi fun i => tpow (V i) n)
      (fun x => ∑ i, total (u i) n (x i)) r :=
  Hit.equiv_iff (Equiv.piComm _) (fun _ _ _ h i j => h j i)
   (fun _ => Finset.prod_comm) (fun _ => Finset.sum_comm)

lemma Bid.pi {b : I → ℝ} (h : ∀ i, Bid v (D i) (V i) (u i) (b i)) :
    Bid v (Layout.pi D) (tpi V) (fun x => ∑ i, u i (x i)) (∏ i, b i) := by
  choose n hn he using fun i => (h i).2
  refine ⟨Finset.prod_nonneg (fun i _ => (h i).1), ∏ i, n i,
    Finset.prod_pos (fun i _ => hn i), ?_⟩
  rw [hit_transpose, ← Finset.prod_pow]
  exact Hit.pi fun i => (he i).repeat (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

variable (v D V u)
lemma le_rate_pi :
    ∏ i, rate v (D i) (V i) (u i) ≤
    rate v (Layout.pi D) (tpi V) (fun x => ∑ i, u i (x i)) := by
  choose a ht ha using fun i => rate_limit v (D i) (V i) (u i)
  exact le_of_tendsto (tendsto_finsetProd _ (fun i _ => ht i))
    (Eventually.of_forall fun n => (Bid.pi fun i => ha i n).le)

end Product

lemma rate_pow (v : Profile) (L : Layout Plane X) (T s) (n : ℕ) :
    rate v (L.pow n) (tpow T n) (total s n) = rate v L T s ^ n := by
  apply le_antisymm
  · rcases eq_or_ne n 0 with rfl | hn
    · apply le_trans (rate_le_of_bound v _ _ _ (b := 0) (by simp [total]))
      simp [v.pow]
    refine rate_le fun r ⟨hr,m,hm,he⟩ => ?_
    let a := r ^ (n : ℝ)⁻¹
    have ha : a ^ n = r := Real.rpow_inv_natCast_pow hr hn
    rw [← ha]
    refine pow_le_pow_left₀ (Real.rpow_nonneg hr _) (Bid.le ?_) _
    refine ⟨Real.rpow_nonneg hr _, m*n, mul_pos hm (Nat.pos_of_ne_zero hn), ?_⟩
    rw [hit_pow_mul, pow_mul', ha]; exact he
  · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      using! le_rate_pi v (fun _ : Fin n => L) (fun _ => T) (fun _ => s)

section Sum
variable {I : Type} [Fintype I] {B : Finset Plane}

/-- Coarse sum estimate from word bounds. -/
lemma sum_words (hL : L.supp ⊆ B) (w : I → X → ℂ) (hr : 0 ≤ r)
    (h : ∀ n (f : Fin n → I),
      rate v (L.pow n) (Profile.word w f) (total s n) ≤ r ^ n) :
    rate v L (∑ i, w i) s ≤ r * 2 ^ (v.overhead B * bits I) := by
  cases isEmpty_or_nonempty I
  · rw [Finset.univ_eq_empty, Finset.sum_empty, rate_zero]; positivity
  refine rate_le fun a ⟨_,n,hn,M,c,hM,hc,he⟩ => ?_
  refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) ?_
  rw [he, Profile.pow_words, Finset.sum_mul, mul_pow,
    ← Real.rpow_mul_natCast (by norm_num), mul_assoc]
  obtain ⟨f,hf⟩ := v.sum ((L.supp_pow n).trans hL) (fun f => Profile.word w f * M)
  apply le_trans (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le)
  rw [mul_right_comm, bits_fun, Nat.card_fin, mul_comm (n : ℝ)]
  gcongr
  exact (mask_le_rate _ _ _ _ hM hc).trans (h n f)

/-- Coarse upper estimate from a decomposition. No score additivity assumptions. -/
lemma rate_le_ticket (hL : L.supp ⊆ B) (w : I → X → ℂ) (hr : 0 ≤ r)
    (hw : ∑ i, w i = T)
    (h : ∀ i, ∃ c, (∀ x, w i x ≠ 0 → s x ≤ c) ∧ v.ρ L (w i) * Real.exp c ≤ r) :
    rate v L T s ≤ r * 2 ^ (v.overhead B * bits I) := by
  rw [← hw]
  choose c hc hp using h
  apply sum_words hL w hr
  intro n f
  refine le_trans (rate_le_of_bound _ _ _ _ (b := ∑ j, c (f j)) ?_) ?_
  · intro x hx
    exact Finset.sum_le_sum fun j hj => hc _ _ (Finset.prod_ne_zero_iff.mp hx j hj)
  · rw [Profile.word, Layout.pow, v.prod, Real.exp_sum, ← Finset.prod_mul_distrib]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun _ _ => mul_nonneg (v.nonneg ..) (Real.exp_pos _).le)
      (fun j _ => hp (f j))

end Sum
end OAI.NumberTheory.Transcendence.PeriodRelations.Score

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Move
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

/-- Cold price (nat log), default 0 -/
def ice {X : Type} (v : Profile) (L : Layout Plane X) (x : X → ℂ) : ℝ :=
  Real.log (v.ρ L x)

def reward (t g : ℝ) : ℝ :=
  (t / 2 - 4 * g) * Real.log 2 - t ^ 2 * Real.log 2 ^ 2 / (2 * g)

def Move {X : Type} (t : ℝ) (L L' : Layout Plane X) (r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (d a b : I → Plane) (A B : I → X → Bool),
    (∀ i, d i ≠ 0 ∧ L.At (a i) (A i) ∧ L.At (b i) (B i)) ∧
    (∀ s x y, L.rel s x y →
      (∀ i, a i + d i = s → A i x = A i y) →
      (∀ i, b i - d i = s → B i x = B i y) →
      L'.rel s x y) ∧
    r ≤ ∑ i, reward t ‖d i‖

namespace Move

lemma refl {X : Type} (t : ℝ) (L : Layout Plane X) : Move t L L 0 :=
  ⟨Empty, inferInstance, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
    isEmptyElim, fun _ _ _ h _ _ => h, by simp⟩

lemma pi {t : ℝ} {J : Type} [Fintype J] {X : J → Type}
    {L L' : ∀ j, Layout Plane (X j)} {r : J → ℝ}
    (h : ∀ j, Move t (L j) (L' j) (r j)) :
    Move t (Layout.pi L) (Layout.pi L') (∑ j, r j) := by
  choose I inst d a b A B h using h
  refine ⟨(j : J) × I j, inferInstance,
    (fun i => d i.1 i.2), (fun i => a i.1 i.2), (fun i => b i.1 i.2),
    (fun i x => A i.1 i.2 (x i.1)), (fun i x => B i.1 i.2 (x i.1)), ?_, ?_, ?_⟩
  · intro i
    obtain ⟨d0,ha,hb⟩ := (h i.1).1 i.2
    exact ⟨d0, fun _ _ he => ha _ _ (he i.1), fun _ _ he => hb _ _ (he i.1)⟩
  · intro s x y he ha hb j
    exact (h j).2.1 s _ _ (he j) (fun i => ha ⟨j,i⟩) (fun i => hb ⟨j,i⟩)
  · rw [Fintype.sum_sigma]
    exact Finset.sum_le_sum fun j _ => (h j).2.2

lemma pow {X : Type} {t : ℝ} {L L' : Layout Plane X} {r : ℝ}
    (h : Move t L L' r) (n : ℕ) :
    Move t (L.pow n) (L'.pow n) (n*r) := by
  simpa using pi (fun _ : Fin n => h)

end Move

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Operator
section

/-! Euclidean and operator norm basics.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
variable {I X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

lemma eu_nonneg (x : X → ℂ) : 0 ≤ eu x := norm_nonneg _

@[simp] lemma eu_zero : eu (0 : X → ℂ) = 0 := norm_zero

lemma eu_pos {x : X → ℂ} (hx : x ≠ 0) : 0 < eu x := norm_pos_iff.mpr (fun h => hx (congrArg WithLp.ofLp h))

lemma eu_add (x y : X → ℂ) : eu (x + y) ≤ eu x + eu y :=
  norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

@[simp] lemma eu_neg (x : X → ℂ) : eu (-x) = eu x := norm_neg (WithLp.toLp 2 x)

lemma eu_smul (c : ℂ) (x : X → ℂ) : eu (c • x) = ‖c‖ * eu x :=
  norm_smul c (WithLp.toLp 2 x)

lemma continuous_eu : Continuous (eu (X := X)) := by unfold eu; fun_prop

lemma eu_sq (x : X → ℂ) : eu x ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x)

lemma norm_le_eu (x : X → ℂ) (i : X) : ‖x i‖ ≤ eu x := by
  rw [← sq_le_sq₀ (norm_nonneg _) (eu_nonneg _), eu_sq]
  exact Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)

lemma eu_sum (s : Finset I) (x : I → X → ℂ) :
    eu (∑ i ∈ s, x i) ≤ ∑ i ∈ s, eu (x i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (eu_add ..).trans (by gcongr)

lemma eu_tmul (x : X → ℂ) (y : Y → ℂ) :
    eu (tmul x y) = eu x * eu y := by
  apply (sq_eq_sq₀ (eu_nonneg _) (mul_nonneg (eu_nonneg _) (eu_nonneg _))).mp
  rw [mul_pow, eu_sq, eu_sq, eu_sq, Fintype.sum_prod_type]
  simp only [tmul, norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]

lemma eu_tpi [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]
    (x : ∀ i, A i → ℂ) : eu (tpi x) = ∏ i, eu (x i) := by
  apply (sq_eq_sq₀ (eu_nonneg _) (Finset.prod_nonneg fun _ _ => eu_nonneg _)).mp
  simp only [eu_sq, ← Finset.prod_pow, Fintype.prod_sum, tpi, norm_prod]

lemma eu_tpow (x : X → ℂ) (n : ℕ) : eu (tpow x n) = eu x ^ n := by
  simp [tpow, eu_tpi]

@[simp]
lemma eu_single [DecidableEq X] (i : X) (c : ℂ) : eu (Pi.single i c : X → ℂ) = ‖c‖ := by
  rw [← sq_eq_sq₀ (eu_nonneg _) (norm_nonneg _), eu_sq, Finset.sum_eq_single i] <;> simp +contextual

@[simp]
lemma eu_conj (x : X → ℂ) : eu (conj ∘ x) = eu x := by
  rw [← sq_eq_sq₀ (eu_nonneg _) (eu_nonneg _), eu_sq, eu_sq]; simp

lemma eu_comp_equiv (x : X → ℂ) (e : Y ≃ X) : eu (x ∘ e) = eu x := by
  rw [← sq_eq_sq₀ (eu_nonneg _) (eu_nonneg _), eu_sq, eu_sq]
  exact e.sum_comp (fun i => ‖x i‖ ^ 2)

lemma eu_comp_le (x : X → ℂ) {f : Y → X} (hf : Function.Injective f) :
    eu (x ∘ f) ≤ eu x := by
  rw [← sq_le_sq₀ (eu_nonneg _) (eu_nonneg _), eu_sq, eu_sq]
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.image f))
    (f := fun i => ‖x i‖ ^ 2) (fun i _ _ => sq_nonneg _)
  rwa [Finset.sum_image hf.injOn] at this

lemma op_iff [DecidableEq Y] (M : Matrix X Y ℂ) (b : ℝ) : Op M b ↔ ‖M‖ ≤ b := by
  constructor
  · rintro ⟨h, hm⟩
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ h (fun v => hm v.ofLp)
  · exact fun h => ⟨(norm_nonneg _).trans h, fun x =>
      (M.l2_opNorm_mulVec _).trans (mul_le_mul_of_nonneg_right h (eu_nonneg _))⟩

namespace Op
variable {M : Matrix X Y ℂ} {a b : ℝ}

lemma norm [DecidableEq Y] (M : Matrix X Y ℂ) : Op M ‖M‖ := (op_iff ..).mpr le_rfl

lemma mono (h : Op M a) (hle : a ≤ b) : Op M b := (op_iff ..).mpr (((op_iff ..).mp h).trans hle)

lemma sq (h : Op M a) (x) : eu (M *ᵥ x) ^ 2 ≤ a ^ 2 * eu x ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (eu_nonneg _) (h.2 x) 2

lemma of_sq (h : 0 ≤ a) (hm : ∀ x, eu (M *ᵥ x) ^ 2 ≤ a ^ 2 * eu x ^ 2) : Op M a :=
  ⟨h, fun x => (sq_le_sq₀ (eu_nonneg _) (mul_nonneg h (eu_nonneg _))).mp (by rw [mul_pow]; exact hm x)⟩

lemma one [DecidableEq X] : Op (1 : Matrix X X ℂ) 1 := ⟨zero_le_one, by simp⟩

lemma mul {N : Matrix Y Z ℂ} (h : Op M a) (g : Op N b) : Op (M * N) (a * b) := by
  rw [op_iff] at *
  exact (M.l2_opNorm_mul N).trans (mul_le_mul h g (norm_nonneg _) ((norm_nonneg _).trans h))

lemma sum (s : Finset I) {M : I → Matrix X Y ℂ} {a : I → ℝ} (h : ∀ i ∈ s, Op (M i) (a i)) :
    Op (∑ i ∈ s, M i) (∑ i ∈ s, a i) := by
  simp only [op_iff] at *
  exact norm_sum_le_of_le _ h

lemma conjTranspose (h : Op M a) : Op Mᴴ a := by
  rwa [op_iff, Matrix.l2_opNorm_conjTranspose, ← op_iff]

lemma conj_map (h : Op M a) : Op (M.map conj) a := by
  refine ⟨h.1, fun x => ?_⟩
  have h' := h.2 (conj ∘ x)
  rw [eu_conj, ← eu_conj (M *ᵥ _)] at h'
  convert h' using 2
  ext; simp [Matrix.mulVec, dotProduct]

lemma transpose (h : Op M a) : Op Mᵀ a := by
  convert h.conj_map.conjTranspose using 1
  ext; simp

lemma diagonal [DecidableEq X] (x : X → ℂ) (hb : 0 ≤ b) (hx : ∀ i, ‖x i‖ ≤ b) :
    Op (Matrix.diagonal x) b := by
  rwa [op_iff, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hb]

lemma reindex (h : Op M a) (e : Z ≃ X) (f : W ≃ Y) : Op (M.submatrix e f) a := by
  refine ⟨h.1, fun x => ?_⟩
  have h' := h.2 (x ∘ f.symm)
  rw [eu_comp_equiv, ← eu_comp_equiv (M *ᵥ _) e] at h'
  rwa [Matrix.submatrix_mulVec_equiv]

lemma col (x : X → ℂ) [Unique Y] :
    Op (Matrix.of (fun i (_ : Y) => x i)) (eu x) := by
  refine ⟨eu_nonneg _, fun y => ?_⟩
  rw [show _ *ᵥ y = y default • x from ?_, eu_smul, mul_comm]
  · exact mul_le_mul_of_nonneg_left (norm_le_eu ..) (eu_nonneg _)
  · ext; simp [Matrix.mulVec, dotProduct, mul_comm]

end Op

omit [Fintype X] in
lemma kronecker_one_mulVec [DecidableEq Z] (M : Matrix X Y ℂ) (y : Y × Z → ℂ) (i : X) (j : Z) :
    ((M ⊗ₖ (1 : Matrix Z Z ℂ)) *ᵥ y) (i,j) = (M *ᵥ (fun k => y (k,j))) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

lemma Op.kronecker_one {M : Matrix X Y ℂ} {a : ℝ} [DecidableEq Z] (h : Op M a) :
    Op (M ⊗ₖ (1 : Matrix Z Z ℂ)) a := by
  refine .of_sq h.1 fun y => ?_
  rw [eu_sq, Fintype.sum_prod_type_right, eu_sq, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [kronecker_one_mulVec]
  simpa only [eu_sq] using h.sq (fun k => y (k,j))

lemma Op.one_kronecker {M : Matrix X Y ℂ} {a : ℝ} [DecidableEq Z] (h : Op M a) :
    Op ((1 : Matrix Z Z ℂ) ⊗ₖ M) a := by
  convert (h.kronecker_one (Z := Z)).reindex (Equiv.prodComm Z X) (Equiv.prodComm Z Y) using 1
  ext; exact mul_comm ..

lemma Op.kronecker {M : Matrix X Y ℂ} {N : Matrix Z W ℂ} {a b : ℝ}
    (h : Op M a) (g : Op N b) :
    Op (M ⊗ₖ N) (a * b) := by
  simpa [← Matrix.mul_kronecker_mul] using h.kronecker_one.mul g.one_kronecker

lemma Op.pi [Fintype I] [DecidableEq I] {A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {M : ∀ i, Matrix (A i) (B i) ℂ} {a : I → ℝ} (h : ∀ i, Op (M i) (a i)) :
    Op (Matrix.of (fun (x : ∀ i, A i) (y : ∀ i, B i) => ∏ i, M i (x i) (y i))) (∏ i, a i) := by
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | ind n IH =>
    rcases isEmpty_or_nonempty I with e|hne
    · simp only [Finset.univ_eq_empty, Finset.prod_empty]
      refine Op.of_sq zero_le_one fun v => ?_
      simp [eu_sq, Matrix.mulVec, dotProduct]
    · obtain ⟨i⟩ := hne
      have lt : Fintype.card {j // j ≠ i} < n := by
        rw [← ‹Fintype.card I = n›]
        exact Fintype.card_subtype_lt (x := i) (by simp)
      have k := IH _ lt (A := fun j => A j.val) (B := fun j => B j.val)
        (fun j : {j // j ≠ i} => h j) rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne a i]
      convert ((h i).kronecker k).reindex (Equiv.piSplitAt i A) (Equiv.piSplitAt i B) using 1
      ext x y
      exact Fintype.prod_eq_mul_prod_subtype_ne (fun j => M j (x j) (y j)) i

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.Score.Sectors
section

/-!
# Sector formula and price comparison

Universal sector decomposition, compatible with all additive scores.
A word has a local type at each site, hence an overall marginal type
`sect` in an index set `Sector` (polynomial size for fixed tensor format).
Each sector gives a pure mask, usable not only at the original
layout but with the sites arbitrarily repositioned.

For additive scores, `rate` is precisely given by MH §B7's sector formula
(version with basis multiplicities), in the sense of
`rate_le_iff_sector`. The lower bound is immediate from the definition;
the upper bound is done via decomposition. This formula allows us,
for instance, to transfer convexity properties from plain prices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

/-- Alphabet on which we count occurrences: site and local leg index. -/
structure Keys (L : Layout S X) where
  site : L.supp
  idx : L.Leg site.1

noncomputable instance [Finite X] (L : Layout S X) : Fintype (Keys L) := by
  haveI : Finite L.supp := L.finite_supp
  haveI : Finite (Keys L) := Finite.of_surjective
    (fun k : Σ a : L.supp, L.Leg a.1 => (⟨k.1,k.2⟩ : Keys L)) (fun k => ⟨⟨k.1,k.2⟩, rfl⟩)
  exact Fintype.ofFinite _

/-- Sector index (including possibly empty sectors). -/
abbrev Sector (L : Layout S X) (n : ℕ) := Keys L → Fin (n+1)

variable {n : ℕ}

/-- Fine sector decomposition by local types. -/
def sect (L : Layout S X) (x : Fin n → X) : Sector L n :=
  fun k => wordType (fun i => L.coord k.1.1 (x i)) k.2

variable {L : Layout S X}

lemma sect_at (k : Keys L) :
    (L.pow n).At k.1.1 (fun x => sect L x k) := by
  intro x y h
  unfold sect
  beta_reduce
  rw [show (fun i => L.coord k.1.1 (x i)) =
      (fun i => L.coord k.1.1 (y i)) from funext fun i => L.at_coord _ _ _ (h i)]

lemma sect_local :
    (L.pow n).Local (Layout.shared (fun k : Keys L => k.1.1) (Fin (n+1))) (sect L) :=
  Layout.local_pi fun k => (sect_at k).local_atom

variable [Finite X]

lemma IsScore.total_eq {s} (hs : IsScore L s) {x y : Fin n → X}
    (h : sect L x = sect L y) : total s n x = total s n y := by
  obtain ⟨c, f, hf, he⟩ := hs.factor L.finite_supp.toFinset (by simp)
  unfold total
  simp only [he, Finset.sum_add_distrib]
  congr 1
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have happ : wordType (fun i => L.coord a (x i)) = wordType (fun i => L.coord a (y i)) :=
    funext fun σ => congrFun h ⟨⟨a,by simpa using ha⟩,σ⟩
  obtain ⟨e,hperm⟩ := perm_of_wordType_eq happ
  exact Fintype.sum_equiv e _ _ fun i => hf a _ _ ((L.coord_eq_iff ..).mp (hperm i).symm)

def mask (K : Type) [Zero K] [One K] (q : Sector L n) (x : Fin n → X) : K :=
  if sect L x = q then 1 else 0

theorem mask_pure (K : Type) [CommMonoidWithZero K] (q : Sector L n) :
    (L.pow n).Pure (mask K q) :=
  Layout.pure_eq sect_local ((L.pow n).local_const _ q)

/-- Representative of a sector (if nonempty). -/
def sample [Nonempty X] (q : Sector L n) : Fin n → X := Function.invFun (sect L) q

lemma total_mask [Nonempty X] {s} (hs : IsScore L s)
    {K : Type} [Zero K] [One K] {q : Sector L n} {x}
    (hx : mask K q x ≠ 0) : total s n x = total s n (sample q) := by
  have he : sect L x = q := by_contra fun h => hx (ite_eq_right h)
  exact hs.total_eq (he.trans (Function.invFun_eq ⟨x,he⟩).symm)

section
variable {K : Type} [CommSemiring K]

theorem sum_mask (U : (Fin n → X) → K) :
    ∑ q : Sector L n, U * mask K q = U := by
  ext x
  simp [mask]

/-- Sector of a power. -/
def piece (q : Sector L n) (T : X → K) := tpow T n * mask K q

theorem sum_piece (L : Layout S X) (T : X → K) (n : ℕ) :
    ∑ q : Sector L n, piece q T = tpow T n := sum_mask _

lemma total_piece [Nonempty X] {s} (hs : IsScore L s)
    {q : Sector L n} {T : X → K} {x} (hx : piece q T x ≠ 0) :
    total s n x = total s n (sample q) :=
  total_mask hs (right_ne_zero_of_mul hx)

lemma piece_ne {q : Sector L n} {T : X → K} {x} (hx : piece q T x ≠ 0) (i : Fin n) :
    T (x i) ≠ 0 := by
  have h : tpow T n x ≠ 0 := left_ne_zero_of_mul hx
  intro e
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) e)

end

/-! ### Sector formula -/

variable [Nonempty X]
variable {v : Profile} {T : X → ℂ} {s : X → ℝ} {b : ℝ}

lemma piece_le_map (v : Profile) (hs : IsScore L s) (f : S → Plane)
    (q : Sector L n) (T : X → ℂ) :
    v.ρ ((L.map f).pow n) (piece q T) * Real.exp (total s n (sample q)) ≤
      rate v (L.map f) T s ^ n := by
  rw [← rate_pow]
  apply mask_le_rate
  · simpa only [Layout.pow, Layout.map_pi] using (mask_pure ℂ q).map f
  · exact fun _ hx => (total_mask hs hx).ge

/-- Asymptotic sector decomposition estimate, also useful with custom
decompositions. -/
lemma rate_le_of_tickets {A : Layout Plane X} (hb : 0 ≤ b) (I : Type) [Finite I]
    (h : ∀ n : ℕ, 0 < n → ∃ (J : Type) (_ : Fintype J) (w : J → (Fin n → X) → ℂ),
      bits J ≤ bits (I → Fin (n+1)) ∧ (∑ i, w i) = tpow T n ∧
      ∀ i, ∃ c, (∀ x, w i x ≠ 0 → total s n x ≤ c) ∧
        v.ρ (A.pow n) (w i) * Real.exp c ≤ b ^ n) :
    rate v A T s ≤ b := by
  let B := A.finite_supp.toFinset
  refine Profile.le_of_slow I hb (v.overhead_nn B) (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, pow_zero, one_mul]
    exact Real.one_le_rpow (by norm_num) (mul_nonneg (v.overhead_nn B) (bits_nonneg _))
  rw [← rate_pow]
  obtain ⟨J, _, w, hJ, hw, he⟩ := h n hn
  have hB : (A.pow n).supp ⊆ B := (A.supp_pow n).trans (by simp [B])
  refine (rate_le_ticket hB w (pow_nonneg hb n) hw he).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left hJ (v.overhead_nn B))) (pow_nonneg hb n)

lemma rate_le_of_sector {A : Layout Plane X} (hs : IsScore L s)
    (hb : 0 ≤ b)
    (h : ∀ n, 0 < n → ∀ q : Sector L n,
      v.ρ (A.pow n) (piece q T) * Real.exp (total s n (sample q)) ≤ b ^ n) :
    rate v A T s ≤ b :=
  rate_le_of_tickets hb (Keys L) fun n hn =>
    ⟨Sector L n, inferInstance, fun q => piece q T, le_rfl, sum_piece ..,
     fun q => ⟨_, fun _ hx => (total_piece hs hx).le, h n hn q⟩⟩

/-- Exact sector formula (fine sectors, abstract layout positioned
by `f`). -/
theorem rate_le_iff_sector_map (hs : IsScore L s) (hb : 0 ≤ b) (f : S → Plane) :
    rate v (L.map f) T s ≤ b ↔
    ∀ n, 0 < n → ∀ q : Sector L n,
      v.ρ ((L.map f).pow n) (piece q T) * Real.exp (total s n (sample q)) ≤ b ^ n :=
  ⟨fun h n _ q => (piece_le_map v hs f q T).trans
    (pow_le_pow_left₀ (rate_nonneg ..) h n), rate_le_of_sector hs hb⟩

variable {A : Layout Plane X}

lemma piece_le (v : Profile) (hs : IsScore A s)
    (q : Sector A n) (T : X → ℂ) :
    v.ρ (A.pow n) (piece q T) * Real.exp (total s n (sample q)) ≤
      rate v A T s ^ n := by
  simpa using piece_le_map v hs id q T

theorem rate_le_iff_sector (hs : IsScore A s) (hb : 0 ≤ b) :
    rate v A T s ≤ b ↔ ∀ n, 0 < n → ∀ q : Sector A n,
      v.ρ (A.pow n) (piece q T) * Real.exp (total s n (sample q)) ≤ b ^ n := by
  simpa using rate_le_iff_sector_map (v := v) (T := T) hs hb id

theorem fee_le_iff_sector_map (hs : IsScore L s) (hT : T ≠ 0)
    (f : S → Plane) :
    fee v (L.map f) T s ≤ b ↔ ∀ n, 0 < n → ∀ q : Sector L n, piece q T ≠ 0 →
      Real.log (v.ρ ((L.map f).pow n) (piece q T)) + total s n (sample q) ≤ n * b := by
  rw [← Real.exp_le_exp, exp_fee _ _ _ hT, rate_le_iff_sector_map hs (Real.exp_pos _).le]
  refine forall_congr' fun n => forall_congr' fun _ => forall_congr' fun q => ?_
  by_cases h : piece q T = 0
  · rw [h, v.zero, zero_mul]
    exact iff_of_true (by positivity) (by simp)
  · have hp : 0 < v.ρ ((L.map f).pow n) (piece q T) :=
      zero_lt_one.trans_le (v.one_le _ h)
    rw [imp_iff_right h, ← Real.exp_nat_mul, ← Real.log_le_log_iff (by positivity)
      (Real.exp_pos _), Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]

theorem fee_le_iff_sector (hs : IsScore A s) (hT : T ≠ 0) :
    fee v A T s ≤ b ↔ ∀ n, 0 < n → ∀ q : Sector A n, piece q T ≠ 0 →
      Real.log (v.ρ (A.pow n) (piece q T)) + total s n (sample q) ≤ n * b := by
  simpa using fee_le_iff_sector_map (v := v) (b := b) hs hT id

/-! ### Convex geometry -/

/-- Conic convexity of a profile (unscored). All layouts are abstract,
positioned by maps into the plane. Includes positive homogeneity:
decomposing `a • p` semi-trivially gives one direction, then writing
`p` in terms of `a • p` gives the reverse. -/
def Conic (v : Profile) : Prop :=
  ∀ {S X : Type} [Finite X] [Nonempty X] (L : Layout S X) (T : X → ℂ)
  (p q : S → Plane) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
    v.log (L.map fun i => a • p i + b • q i) T ≤
      a * v.log (L.map p) T + b * v.log (L.map q) T

lemma fee_plain (v : Profile) (A : Layout Plane X) (T : X → ℂ) :
    fee v A T 0 = Real.log (v.ρ A T) := by rw [fee, rate_plain]

@[simp] lemma fee_zero (v : Profile) (A : Layout Plane X) (s) : fee v A 0 s = 0 := by
  rw [fee, rate_zero, Real.log_zero]

omit [Finite X] [Nonempty X] in
lemma logρ_eq (v : Profile) (A : Layout Plane X) (T) :
    Real.log (v.ρ A T) = v.log A T * Real.log 2 :=
  (div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne').symm

/-- Joint convexity in positions and scores. -/
theorem Conic.fee_joint (hv : Conic v) (hs : IsScore L s) {t} (ht : IsScore L t)
    (T : X → ℂ) (p q : S → Plane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    fee v (L.map fun i => a • p i + b • q i) T (fun x => a * s x + b * t x) ≤
      a * fee v (L.map p) T s + b * fee v (L.map q) T t := by
  by_cases hz : T = 0
  · simp [hz]
  rw [fee_le_iff_sector_map ((hs.mul a).add (ht.mul b)) hz]
  intro n hn k hk
  have h1 := (fee_le_iff_sector_map (v := v) hs hz p).mp le_rfl n hn k hk
  have h2 := (fee_le_iff_sector_map (v := v) ht hz q).mp le_rfl n hn k hk
  have h3 := hv (L.pow n) (piece k T) p q ha hb
  simp only [Layout.pow, Layout.map_pi] at h3
  rw [logρ_eq] at h1 h2 ⊢
  unfold total at h1 h2 ⊢
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Layout.pow] at h1 h2 ⊢
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linear_combination a * h1 + b * h2 + Real.log 2 * h3

lemma logρ_const (v : Profile) (L : Layout S X) (z : Plane) (T : X → ℂ) :
    Real.log (v.ρ (L.map fun _ => z) T) = 0 := by
  by_cases h : T = 0
  · rw [h, v.zero, Real.log_zero]
  have ha : (L.map fun _ => z).At z T := fun _ _ e =>
    congrArg T (L.separate fun i => e i rfl)
  rw [le_antisymm (v.le_one ha.pure) (v.one_le _ h), Real.log_one]

lemma Conic.fee_smul_le (hv : Conic v) (hs : IsScore L s)
    (T : X → ℂ) (p : S → Plane) {a : ℝ} (ha : 0 ≤ a) :
    fee v (L.map fun i => a • p i) T (fun x => a * s x) ≤
      a * fee v (L.map p) T s := by
  simpa using hv.fee_joint hs hs T p p ha (le_refl 0)

theorem Conic.fee_smul (hv : Conic v) (hs : IsScore L s)
    (T : X → ℂ) (p : S → Plane) {a : ℝ} (ha : 0 ≤ a) :
    fee v (L.map fun i => a • p i) T (fun x => a * s x) =
      a * fee v (L.map p) T s := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using! (fee_plain v (L.map fun _ => 0) T).trans (logρ_const ..)
  refine le_antisymm (hv.fee_smul_le hs T p ha.le) ((le_inv_mul_iff₀ ha).mp ?_)
  simpa [ha.ne'] using hv.fee_smul_le (hs.mul a) T (fun i => a • p i) (inv_nonneg.mpr ha.le)

theorem Conic.fee_translate (hv : Conic v) (hs : IsScore L s)
    (T : X → ℂ) (p : S → Plane) (z : Plane) :
    fee v (L.map fun i => p i + z) T s = fee v (L.map p) T s := by
  have h (q : S → Plane) (w : Plane) :
      fee v (L.map fun i => q i + w) T s ≤ fee v (L.map q) T s := by
    simpa [fee_plain, logρ_const] using
      hv.fee_joint hs (IsScore.zero L) T q (fun _ => w) zero_le_one zero_le_one
  refine le_antisymm (h p z) ?_
  simpa using h (fun i => p i + z) (-z)

theorem Conic.log_smul (hv : Conic v)
    (L : Layout S X) (T : X → ℂ) (p : S → Plane) {a : ℝ} (ha : 0 ≤ a) :
    v.log (L.map fun i => a • p i) T = a * v.log (L.map p) T := by
  have h := hv.fee_smul (IsScore.zero L) T p ha
  rw [show (fun x : X => a * (0 : X → ℝ) x) = 0 by ext; simp,
    fee_plain, fee_plain] at h
  unfold Profile.log Real.logb
  rw [h, mul_div_assoc]

theorem Conic.log_translate (hv : Conic v)
    (L : Layout S X) (T : X → ℂ) (p : S → Plane) (z : Plane) :
    v.log (L.map fun i => p i + z) T = v.log (L.map p) T := by
  have h := hv.fee_translate (IsScore.zero L) T p z
  rw [fee_plain, fee_plain] at h
  unfold Profile.log Real.logb
  rw [h]

end OAI.NumberTheory.Transcendence.PeriodRelations.Score

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Places.JointMean
section

/-!
# Joint means on embeddings and prices

The mean is invariant under translation of the tensor sites. Its marginal on embeddings is the
archimedean part of the product-formula mean. A lower bound involving a norm term at the finite
places holds for every tensor.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

open Tensor Tensor.Flat ThermalPrice

namespace Place

variable {X : Type*} (w : Place)

/-- Log max-norm at a place, with default zero. -/
def lmax (x : X → ℂ) : ℝ :=
  Real.log (⨆ i, w.abv (x i))

@[simp] lemma lmax_zero [Nonempty X] : w.lmax (0 : X → ℂ) = 0 := by simp [lmax]

variable [Finite X]

lemma le_exp_lmax (x : X → ℂ) (i : X) : w.abv (x i) ≤ Real.exp (w.lmax x) :=
  (le_ciSup (f := fun i => w.abv (x i)) (Set.finite_range _).bddAbove i).trans
    (Real.le_exp_log _)

lemma lmax_le {x : X → ℂ} (hx : x ≠ 0) {r : ℝ} (hr : ∀ i, w.abv (x i) ≤ Real.exp r) :
    w.lmax x ≤ r := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  let : Nonempty X := ⟨i⟩
  refine (Real.log_le_iff_le_exp ?_).mpr (ciSup_le hr)
  exact (w.abv.pos hi).trans_le
    (le_ciSup (f := fun i => w.abv (x i)) (Set.finite_range _).bddAbove i)

end Place

lemma LogBoundedOn.lmax {ι X : Type*} {π : ι → Place} [Finite X] [Nonempty X] (x : X → ℂ) :
    LogBoundedOn π (fun i => (π i).lmax x) := by
  let := Fintype.ofFinite X
  refine (sum Finset.univ fun j _ => (log (π := π) (x j)).abs).mono_abs fun i => ?_
  obtain ⟨j, e⟩ := exists_eq_ciSup_of_finite (f := fun j => (π i).abv (x j))
  rw [Place.lmax, ← e]
  exact Finset.single_le_sum (f := fun j => |(π i).log (x j)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

structure Sample (v : Profile) (t : ℝ) where
  σ : Arch
  P : Thermal t
  friendly : ProfileBound P v σ ⊤

variable {v : Profile} {t : ℝ}

instance [Small.{0} (Thermal t)] : Small.{0} (Sample v t) :=
  small_of_injective (f := fun s => (s.σ, s.P))
    (by rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; rfl)

abbrev SampleLogBounded : (Sample v t → ℝ) → Prop :=
  LogBoundedOn (fun s => .arch s.σ)

lemma SampleLogBounded.const (c : ℝ) : SampleLogBounded (v := v) (t := t) (fun _ => c) :=
  (ArchLogBounded.const c).comp _

lemma SampleLogBounded.bdd {f : Sample v t → ℝ} (c : ℝ) (h : ∀ s, |f s| ≤ c) :
    SampleLogBounded f :=
  (SampleLogBounded.const c).mono_abs h

structure JointMean (μ : Law) (v : Profile) (t : ℝ) where
  arch : (Sample v t → ℝ) →ₗ[ℝ] ℝ
  nonneg : ∀ {f}, SampleLogBounded f → (∀ s, 0 ≤ f s) → 0 ≤ arch f
  project (f : Arch → ℝ) : arch (fun s => f s.σ) = μ.arch f
  bridge {X : Type} [Finite X] [Nonempty X] {L L' : Layout Plane X} {r : ℝ}
    (h : Move t L L' r) (x : X → ℂ) (hx : x ≠ 0) :
    2 * ice v L' x - ice v L x + r ≤
      arch (fun s => s.P.log L (s.σ ∘ x)) + t * μ.fin (fun w => (Place.fin w).lmax x)
  slide : Plane → Sample v t → Sample v t
  slide_σ (z : Plane) (s : Sample v t) : (slide z s).σ = s.σ
  slide_ρ (z : Plane) (s : Sample v t) {X : Type} [Finite X] [Nonempty X]
    (L : Layout Plane X) (x : X → ℂ) :
    (slide z s).P.ρ L x = s.P.ρ (L.map (z + ·)) x
  stationary (z : Plane) {f} (hf : SampleLogBounded f) :
    arch (fun s => f (slide z s)) = arch f

namespace JointMean

variable {μ : Law} (ℬ : JointMean μ v t)

@[simp] alias projsch19520p0 := slide_σ

@[simp] lemma const (c : ℝ) : ℬ.arch (fun _ => c) = c :=
  (ℬ.project (fun _ => c)).trans (μ.arch_const c)

lemma mono {f g} (hf : SampleLogBounded f) (hg : SampleLogBounded g) (h : ∀ s, f s ≤ g s) :
    ℬ.arch f ≤ ℬ.arch g := by
  rw [← sub_nonneg, ← mean_sub]
  exact ℬ.nonneg (hg.sub hf) (fun s => sub_nonneg.mpr (h s))

lemma light_slide (z : Plane) {f} (hf : SampleLogBounded f) :
    SampleLogBounded (fun s => f (ℬ.slide z s)) := by
  simpa only [slide_σ] using hf.comp (ℬ.slide z)

include ℬ

lemma nonempty : Nonempty (Sample v t) := by
  by_contra! he
  have e : (fun _ : Sample v t => (1:ℝ)) = (fun _ => 0) := Subsingleton.elim ..
  exact one_ne_zero ((ℬ.const 1).symm.trans ((congrArg ℬ.arch e).trans (ℬ.const 0)))

lemma tpos : 0 < t := ℬ.nonempty.some.P.tpos

end JointMean

def Source (v : Profile) (μ : Law) : Prop := ∀ t : ℝ, 0 < t → Nonempty (JointMean μ v t)

end OAI.NumberTheory.Transcendence.Schanuel.Places

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Height
section

/-!
## Bridge theorem and its height input
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open scoped BigOperators

/-- Dyadic smallness, using integral levels. -/
def DyadicNormBound {F X : Type} [Field F] (E : X → F) (b : ℝ) : Prop :=
  ∃ (k : ℤ) (d : ℕ), Odd d ∧ (2 : ℝ) ^ (-k) ≤ b ∧
    ∀ i, IsIntegral ℤ (E i * 2 ^ (-k) * d : F)

/-- Height input: simultaneous archimedean and dyadic obstruction,
with natural log rates. -/
def Height (K : Subfield ℂ) [NumberField K] (v : Profile) : Prop :=
  ∀ {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (T : X → K), T ≠ 0 →
    (∀ i, IsIntegral ℤ (T i)) →
    ∀ (a : (K →+* ℂ) → ℝ) (b δ : ℝ), 0 < δ →
      ∑ σ, (a σ + b) < 0 →
      ¬ ∀ᶠ n : ℕ in atTop,
        let Cheap (E : (Fin n → X) → K) :=
          v.ρ (L.pow n) (K.subtype ∘ (tpow T n - E))
            ≤ Real.exp (n * (ice v L (K.subtype ∘ T) - δ))
        (∀ σ : K →+* ℂ, ∃ E, Cheap E ∧ eu (σ ∘ E) ≤ Real.exp (n * a σ)) ∧
          (∃ E, Cheap E ∧ DyadicNormBound E (Real.exp (n * b)))

def Stable (v : Profile) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X)
    (x : X → ℂ) (z : Plane),
    v.ρ (L.map (z + ·)) x = v.ρ L x

def Bridge (K : Subfield ℂ) [NumberField K] (v : Profile) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {L L' : Layout Plane X}
    {t r : ℝ}, 0 < t → Move t L L' r →
    ∀ T : X → K, T ≠ 0 → (∀ i, IsIntegral ℤ (T i)) →
    ∃ P : (K →+* ℂ) → Thermal t,
      (∀ σ f, (∀ x : K, f (x : ℂ) = σ x) → ProfileBound (P σ) v f K) ∧
      2 * ice v L' (K.subtype ∘ T) - ice v L (K.subtype ∘ T) + r ≤
        (∑ σ : K →+* ℂ, (P σ).log L (σ ∘ T)) / Fintype.card (K →+* ℂ)

/-- Assembly: the Archimedean bridge inequality on each integral test. -/
def BridgeBound : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K], Complex.I ∈ K →
    ∀ (v : Profile), v.Tight → Stable v → Height K v → Bridge K v

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Basic
section

/-! Use of thermal kernel inequality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

variable {X Y : Type}

/-- The incidence matrix for a function (for pullback). -/
def policy (K : Type) [Zero K] [One K] [DecidableEq Y] (f : X → Y) : Matrix X Y K :=
  Matrix.of fun i j => if f i = j then 1 else 0

section
variable [DecidableEq Y] {K : Type} [CommSemiring K]

lemma policy_pure [Finite Y] {LX : Layout Plane X} {LY : Layout Plane Y} {f : X → Y}
    (hl : LX.Local LY f) :
    (LX.prod LY).Pure (vec (policy K f)) :=
  Layout.pure_eq (hl.comp (by apply Layout.local_fst)) (by apply Layout.local_snd)

lemma policy_transpose_pure [Finite Y] {LX : Layout Plane X} {LY : Layout Plane Y} {f : X → Y}
    (hl : LX.Local LY f) :
    (LY.prod LX).Pure (vec (policy K f)ᵀ) :=
  Layout.pure_eq (hl.comp (by apply Layout.local_snd)) (by apply Layout.local_fst)

lemma policy_apply [Fintype Y] (f : X → Y) (y : Y → K) :
    policy K f *ᵥ y = y ∘ f := by
  ext; simp [policy, Matrix.mulVec, dotProduct]

lemma Op.policy [Fintype X] [Fintype Y] {f : X → Y} (hf : Function.Injective f) :
    Op (policy ℂ f) 1 :=
  ⟨zero_le_one, fun x => by rw [policy_apply, one_mul]; exact eu_comp_le x hf⟩

lemma policy_transpose_apply [Fintype X] {f : X → Y} (hf : Function.Injective f)
    (y : Y → K) (hy : ∀ j, j ∉ Set.range f → y j = 0) :
    (policy K f)ᵀ *ᵥ (y ∘ f) = y := by
  ext j
  by_cases h : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := h
    simp [Matrix.mulVec, dotProduct, policy, hf.eq_iff]
  · have h' : ∀ i, f i ≠ j := fun i he => h ⟨i,he⟩
    simp [Matrix.mulVec, dotProduct, policy, h', hy j h]

end

namespace Thermal
variable {t : ℝ} (P : Thermal t) [Nonempty X] [Nonempty Y]

lemma pure_kernel [Fintype X] [Fintype Y]
    {LX : Layout Plane X} {LY : Layout Plane Y} {M : Matrix X Y ℂ} {b : ℝ}
    (h : (LX.prod LY).Pure (vec M)) (hop : Op M b) (y) :
    P.ρ LX (M *ᵥ y) ≤ b ^ t * P.ρ LY y := by
  simpa using P.kernel h.tp hop y

lemma pure_mono [Fintype X] [Fintype Y]
    {LX : Layout Plane X} {LY : Layout Plane Y} {M : Matrix X Y ℂ}
    (h : (LX.prod LY).Pure (vec M)) (hop : Op M 1) (y) :
    P.ρ LX (M *ᵥ y) ≤ P.ρ LY y := by
  simpa using P.pure_kernel h hop y

section
variable [Finite X] [Finite Y] {LX : Layout Plane X} {LY : Layout Plane Y}

lemma pull_le {f : X → Y} (hl : LX.Local LY f) (hf : Function.Injective f) (y) :
    P.ρ LX (y ∘ f) ≤ P.ρ LY y := by
  cases nonempty_fintype X; cases nonempty_fintype Y
  rw [← policy_apply]
  exact P.pure_mono (policy_pure hl) (Op.policy hf) y

lemma pull_eq {f : X → Y} (hl : LX.Local LY f) (hf : Function.Injective f) (y : Y → ℂ)
    (hy : ∀ j, j ∉ Set.range f → y j = 0) :
    P.ρ LX (y ∘ f) = P.ρ LY y := by
  cases nonempty_fintype X; cases nonempty_fintype Y
  apply le_antisymm (P.pull_le hl hf y)
  conv_lhs => rw [← policy_transpose_apply hf y hy]
  exact P.pure_mono (policy_transpose_pure hl) (Op.policy hf).transpose _

lemma equiv {e : X ≃ Y} (hl : LX.Local LY e) (y) :
    P.ρ LX (y ∘ e) = P.ρ LY y :=
  P.pull_eq hl e.injective y (fun j h => (h (e.surjective j)).elim)

lemma comap (L : Layout Plane Y) (e : X ≃ Y) (y) :
    P.ρ (L.comap e) (y ∘ e) = P.ρ L y :=
  P.equiv (L.local_comap e) y

@[simp] lemma pow (L : Layout Plane X) (x) (n : ℕ) :
    P.ρ (L.pow n) (tpow x n) = P.ρ L x ^ n := by
  simp [Layout.pow, tpow, P.prod]

-- As Profile.mul
lemma mul (L : Layout Plane X) (M : Layout Plane Y) (T U) :
    P.ρ (L.prod M) (tmul T U) = P.ρ L T * P.ρ M U := by
  let A (i : Bool) := cond i X Y
  have fa (i) : Finite (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  have ne (i) : Nonempty (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  let l (i : Bool) : Layout Plane (A i) := Bool.rec M L i
  let a (i : Bool) : A i → ℂ := Bool.rec U T i
  let e : (∀ i, A i) ≃ X × Y :=
    ⟨fun b => (b true, b false), fun p i => Bool.rec p.2 p.1 i,
      fun _ => funext (by rintro (_|_) <;> rfl), fun _ => rfl⟩
  have he : (Layout.pi l).Local (L.prod M) e := fun _ _ _ h => ⟨h true, h false⟩
  have ta : tpi a = tmul T U ∘ e := by ext; rw [tpi_apply, Fintype.prod_bool]; rfl
  rw [← P.equiv he, ← ta, P.prod, Fintype.prod_bool]

end

lemma unit (L : Layout Plane Unit) : P.ρ L 1 = 1 := by
  let e : (Fin 0 → Unit) ≃ Unit :=
    ⟨fun _ => (), fun _ _ => (), fun _ => Subsingleton.elim .., fun _ => rfl⟩
  have he : (L.pow 0).Local L e := fun s _ _ _ => L.refl s ()
  rw [← P.equiv he, show (1 : Unit → ℂ) ∘ e = tpow 1 0 by ext; simp [tpow], P.pow, pow_zero]

lemma const (L : Layout Plane Unit) (c : ℂ) : P.ρ L (fun _ => c) = ‖c‖ ^ t := by
  rw [show (fun _ => c) = c • (1 : Unit → ℂ) by ext; simp, P.smul, P.unit, mul_one]

lemma lower [Finite X] (L : Layout Plane X) (x) (i : X) : ‖x i‖ ^ t ≤ P.ρ L x := by
  rw [← P.const (Layout.atom 0 _)]
  exact P.pull_le ((Layout.atom 0 Unit).local_const L i) (fun _ _ _ => rfl) x

lemma upper [Fintype X] {L : Layout Plane X} {x} {a : ℝ} (h : TP L x a) :
    P.ρ L x ≤ 2 ^ a * eu x ^ t := by
  let M : Matrix X Unit ℂ := Matrix.of fun i _ => x i
  let Y := Layout.atom (0 : Plane) Unit
  have k : TP (L.prod Y) (vec M) a := h.pull (L.local_fst Y)
  simpa only [show M *ᵥ 1 = x by ext; simp [Matrix.mulVec, dotProduct, M], P.unit, mul_one]
    using P.kernel k (Op.col _) 1

open scoped ComplexConjugate

lemma pure [Fintype X] {L : Layout Plane X} {x} (hx : L.Pure x) :
    P.ρ L x = eu x ^ t := by
  by_cases h : x = 0
  · simp [h, P.zero, Real.zero_rpow P.tpos.ne']
  apply le_antisymm
  · simpa using P.upper hx.tp
  let M : Matrix Unit X ℂ := Matrix.of fun _ i => conj (x i)
  let Y := Layout.atom (0 : Plane) Unit
  have k : (Y.prod L).Pure (vec M) := (hx.hom conj).pull (Y.local_snd L)
  have hm : Op M (eu x) := (Op.col x (Y := Unit)).conjTranspose
  have c : M *ᵥ x = fun _ => ((eu x ^ 2 : ℝ) : ℂ) := by
    ext; rw [eu_sq]
    simp [Matrix.mulVec, dotProduct, M, Complex.conj_mul']
  have h' := P.pure_kernel k hm x
  rw [c, P.const, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq,
      Real.mul_rpow (eu_nonneg _) (eu_nonneg _)] at h'
  exact le_of_mul_le_mul_left h' (Real.rpow_pos_of_pos (eu_pos h) _)

lemma single [Finite X] [DecidableEq X] (L : Layout Plane X) (i : X) (c : ℂ) :
    P.ρ L (Pi.single i c) = ‖c‖ ^ t := by
  rw [← P.pull_eq ((Layout.atom 0 Unit).local_const L i) (fun _ _ _ => rfl)]
  · simpa [Function.comp_def] using P.const (Layout.atom 0 Unit) c
  · simp +contextual

section
variable [Finite X] (L : Layout Plane X)

lemma neg (x) : P.ρ L (-x) = P.ρ L x := by simpa using P.smul L x (-1)

lemma add {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) (x y) :
    P.ρ L (x+y) ^ (width s + t)⁻¹ ≤
      P.ρ L x ^ (width s + t)⁻¹ + P.ρ L y ^ (width s + t)⁻¹ := by
  simpa [Fintype.sum_bool] using P.sum hs hL (fun b => cond b x y)

lemma dist_le {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) (x y) :
    dist (P.ρ L x ^ (width s + t)⁻¹) (P.ρ L y ^ (width s + t)⁻¹) ≤
      P.ρ L (x-y) ^ (width s + t)⁻¹ := by
  have a := P.add L hs hL (x-y) y
  have b := P.add L hs hL (-(x-y)) x
  rw [P.neg, neg_sub] at b
  rw [sub_add_cancel] at a b
  rw [Real.dist_eq, abs_sub_le_iff]; constructor <;> linarith

lemma exp_log {x} (hx : x ≠ 0) : Real.exp (P.log L x) = P.ρ L x :=
  Real.exp_log (P.pos L hx)

lemma log_pow (x) (n : ℕ) : P.log (L.pow n) (tpow x n) = n * P.log L x := by
  simp [log, Real.log_pow]

lemma log_mul [Finite Y] (LY : Layout Plane Y) {x y} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.log (L.prod LY) (tmul x y) = P.log L x + P.log LY y := by
  unfold log; rw [P.mul, Real.log_mul (P.pos L hx).ne' (P.pos LY hy).ne']

lemma log_smul {c : ℂ} {x} (hc : c ≠ 0) (hx : x ≠ 0) :
    P.log L (c • x) = t * Real.log ‖c‖ + P.log L x := by
  have hc' := norm_pos_iff.mpr hc
  unfold log
  rw [P.smul, Real.log_mul (Real.rpow_pos_of_pos hc' t).ne' (P.pos L hx).ne', Real.log_rpow hc']

end

lemma log_prod {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (L : ∀ i, Layout Plane (A i)) {x} (hx : ∀ i, x i ≠ 0) :
    P.log (Layout.pi L) (tpi x) = ∑ i, P.log (L i) (x i) := by
  unfold log
  rw [P.prod, Real.log_prod (by exact fun i _ => (P.pos _ (hx i)).ne')]

end Thermal

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Places.ConicProfile
section

/-!
# Product-formula means for conic profiles
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

open Tensor Tensor.Flat ThermalPrice

/-- The thermal law within reach, after adjusting any given
product-formula mean. The exact profile is global. -/
def HasConicProfile : Prop :=
  ∃ v : Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧ Adjustable (Source v)

/-! ## Integrability helps -/

variable {X : Type} {v : Profile} {t : ℝ}

lemma conjugated_ne (σ : Arch) {x : X → ℂ} (hx : x ≠ 0) : σ ∘ x ≠ 0 :=
  fun h => hx (funext fun i => σ.injective ((congrFun h i).trans (map_zero σ).symm))

variable [Nonempty X]

lemma Sample.upper [Fintype X] (s : Sample v t) (L : Layout Plane X) (x : X → ℂ) :
    s.P.log L (s.σ ∘ x) ≤ ice v L x + t * Real.log (eu (s.σ ∘ x)) := by
  by_cases hx : x = 0
  · simp [hx, show s.σ ∘ 0 = (0 : X → ℂ) from funext fun _ => map_zero _,
      Thermal.log, s.P.zero, ice, v.zero]
  have hp := zero_lt_one.trans_le (v.one_le L hx)
  have hx' := conjugated_ne s.σ hx
  have he := eu_pos hx'
  rw [ice, ← Real.log_rpow he, ← Real.log_mul hp.ne' (Real.rpow_pos_of_pos he _).ne']
  exact Real.log_le_log (s.P.pos L hx') (s.friendly.upper L (by simp))

lemma ArchLogBounded.eu [Fintype X] (x : X → ℂ) :
    ArchLogBounded (fun σ => Real.log (eu (σ ∘ x))) := by
  classical
  by_cases hx : x = 0
  · subst x
    have e (σ : Arch) : σ ∘ (0 : X → ℂ) = 0 := funext fun _ => map_zero _
    simp_rw [e]
    exact ArchLogBounded.const _
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  refine (LogBoundedOn.log (x i)).sandwich
    ((ArchLogBounded.const (Real.log (Fintype.card X))).add (.lmax x))
    (fun σ => Real.log_le_log ((Place.arch σ).abv.pos hi) (norm_le_eu (σ ∘ x) i)) ?_
  intro σ
  apply (Real.log_le_iff_le_exp (eu_pos (conjugated_ne σ hx))).mpr
  rw [Real.exp_add, Real.exp_log (by positivity)]
  calc
    _ = ThermalPrice.eu (∑ j, Pi.single j (σ (x j))) := by congr 1; funext j; simp [Pi.single_apply]
    _ ≤ _ := by
      refine (eu_sum ..).trans ?_
      simp only [eu_single]
      rw [← nsmul_eq_mul, ← Finset.card_univ]
      exact Finset.sum_le_card_nsmul _ _ _ (fun j _ => (Place.arch σ).le_exp_lmax x j)

lemma SampleLogBounded.eu [Fintype X] (x : X → ℂ) :
    SampleLogBounded (v := v) (t := t) (fun s => Real.log (eu (s.σ ∘ x))) :=
  (ArchLogBounded.eu x).comp _

lemma Sample.lower [Finite X] (s : Sample v t) (L : Layout Plane X) (x : X → ℂ) :
    t * (Place.arch s.σ).lmax x ≤ s.P.log L (s.σ ∘ x) := by
  by_cases hx : x = 0
  · simp [hx, show s.σ ∘ 0 = (0 : X → ℂ) from funext fun _ => map_zero _,
      Thermal.log, s.P.zero]
  rw [← le_div_iff₀' s.P.tpos]
  refine Place.lmax_le _ hx (fun i => ?_)
  rw [div_eq_mul_inv, Real.exp_mul, Thermal.exp_log _ _ (conjugated_ne _ hx)]
  exact (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (s.P.nonneg ..)
    s.P.tpos).mpr (s.P.lower L (s.σ ∘ x) i)

lemma SampleLogBounded.price [Finite X] (L : Layout Plane X) (x : X → ℂ) :
    SampleLogBounded (v := v) (t := t) (fun s => s.P.log L (s.σ ∘ x)) := by
  let := Fintype.ofFinite X
  exact ((LogBoundedOn.lmax x).const_mul t).sandwich
    ((SampleLogBounded.const (ice v L x)).add ((SampleLogBounded.eu x).const_mul t))
    (fun s => s.lower L x) (fun s => s.upper L x)

end OAI.NumberTheory.Transcendence.Schanuel.Places

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Compact
section

/-! Topology and compactness.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

namespace Thermal
variable {t : ℝ} {X : Type} [Finite X] [Nonempty X]

lemma ext {P Q : Thermal t}
    (h : ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x), P.ρ L x = Q.ρ L x) :
    P = Q := by
  cases P; cases Q; congr
  funext _ _ _ L x; exact h L x

lemma embedding : IsEmbedding (eval (t := t)) where
  eq_induced := rfl
  injective _ _ h := ext fun {X} _ _ L x => congrFun h ⟨X,L,x⟩

instance : T2Space (Thermal t) := embedding.t2Space

lemma tendsto_iff {I : Type*} {l : Filter I} {f : I → Thermal t} {P} :
    Tendsto f l (𝓝 P) ↔ ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x),
      Tendsto (fun i => (f i).ρ L x) l (𝓝 (P.ρ L x)) := by
  rw [embedding.tendsto_nhds_iff, tendsto_pi_nhds]
  exact ⟨fun h {X} _ _ L x => h ⟨X,L,x⟩, fun h c => h _ _⟩

lemma continuous_iff {I : Type*} [TopologicalSpace I] {f : I → Thermal t} :
    Continuous f ↔ ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x),
      Continuous (fun i => (f i).ρ L x) := by
  simp only [continuous_iff_continuousAt, ContinuousAt, tendsto_iff]
  exact ⟨fun h _ _ _ L x i => h i L x, fun h i _ _ _ L x => h L x i⟩

instance : Small.{0} (Thermal t) := by
  let f (P : Thermal t) (n : ℕ) [Nonempty (Fin n)] (L : Layout Plane (Fin n)) := P.ρ L
  refine small_of_injective (f := f) ?_
  intro P Q h
  apply ext
  intro X _ _ L x
  cases nonempty_fintype X
  let n := Fintype.card X
  let e := (Fintype.equivFin X).symm
  let : Nonempty (Fin n) := ⟨e.symm (Classical.arbitrary X)⟩
  rw [← P.comap L e x, ← Q.comap L e x]
  exact congrArg (fun g : ∀ n : ℕ, [Nonempty (Fin n)] → Layout Plane (Fin n) → (Fin n → ℂ) → ℝ =>
    g n (L.comap e) (x ∘ e)) h

open PeriodRelations.TensorCost (width_nonneg)

private lemma equi (L : Layout Plane X) {s : Finset Plane}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (ht : 0 < t) :
    Equicontinuous (fun P : Thermal t => fun x => P.ρ L x ^ (width s + t)⁻¹) := by
  cases nonempty_fintype X
  have hw : 0 < (width s + t)⁻¹ := inv_pos.mpr (add_pos_of_nonneg_of_pos (width_nonneg _) ht)
  obtain ⟨p,hp⟩ := exists_tp_format L
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε he
  have h : Continuous (fun y => (2 ^ p * eu (x-y) ^ t) ^ (width s + t)⁻¹ : _ → ℝ) := by
    unfold eu; fun_prop (disch := first | exact hw.le | exact ht.le)
  obtain ⟨δ,hd,H⟩ := Metric.eventually_nhds_iff.mp
    ((h.tendsto x).eventually (gt_mem_nhds (a := ε)
      (by simpa [Real.zero_rpow ht.ne', Real.zero_rpow hw.ne'])))
  exact ⟨δ, hd, fun y hy P => lt_of_le_of_lt ((P.dist_le L hs hL x y).trans
    (Real.rpow_le_rpow (P.nonneg ..) (P.upper (hp _)) hw.le)) (H hy)⟩

lemma tendsto_ρ {I : Type*} {l : Filter I} {f : I → Thermal t} {P} (hf : Tendsto f l (𝓝 P))
    (L : Layout Plane X) {x : I → X → ℂ} {y} (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => (f i).ρ L (x i)) l (𝓝 (P.ρ L y)) := by
  let s := insert 0 L.finite_supp.toFinset
  let w := width s + t
  have hw : 0 < w := add_pos_of_nonneg_of_pos (width_nonneg _) P.tpos
  have h : Tendsto (fun i => (f i).ρ L (x i) ^ w⁻¹) l (𝓝 (P.ρ L y ^ w⁻¹)) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    cases nonempty_fintype X
    obtain ⟨δ,hd,H⟩ := Metric.equicontinuousAt_iff.mp
      (equi L (s := s) (by simp [s]) (by simp [s]) P.tpos y) (ε/2) (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp hx δ hd,
      Metric.tendsto_nhds.mp ((tendsto_iff.mp hf L y).rpow_const
        (.inr (inv_pos.mpr hw).le)) (ε/2) (by positivity)] with i hδ hi
    exact dist_triangle _ ((f i).ρ L y ^ w⁻¹) _ |>.trans_lt
      (add_lt_add ((dist_comm ..).trans_lt (H _ hδ _)) hi |>.trans_eq (add_halves ε))
  simpa only [Real.rpow_inv_rpow (nonneg ..) hw.ne'] using h.rpow_const (.inr hw.le)

lemma continuous_ρ {I : Type*} [TopologicalSpace I] {f : I → Thermal t} (hf : Continuous f)
    (L : Layout Plane X) {x : I → X → ℂ} (hx : Continuous x) :
    Continuous (fun i => (f i).ρ L (x i)) :=
  continuous_iff_continuousAt.mpr fun i => tendsto_ρ (hf.tendsto i) L (hx.tendsto i)

lemma continuous_log (t : ℝ) (L : Layout Plane X) (x : X → ℂ) :
    Continuous (fun P : Thermal t => P.log L x) := by
  by_cases h : x = 0
  · simp [h, log, zero, continuous_const]
  · exact (continuous_ρ continuous_id L continuous_const).log fun P => (P.pos L h).ne'

private lemma continuous_limit (ht : 0 < t) (u : Ultrafilter (Thermal t))
    (L : Layout Plane X) {g : (X → ℂ) → ℝ}
    (h : ∀ x, Tendsto (fun P : Thermal t => P.ρ L x) u (𝓝 (g x))) :
    Continuous g := by
  let s := insert 0 L.finite_supp.toFinset
  let w := width s + t
  have hw : 0 < w := add_pos_of_nonneg_of_pos (width_nonneg _) ht
  have gn x := ge_of_tendsto (h x) (.of_forall fun P => P.nonneg ..)
  have hc : Continuous (fun x => g x ^ w⁻¹) :=
    (tendsto_pi_nhds.mpr (fun x => (h x).rpow_const (.inr (inv_pos.mpr hw).le))).continuous_of_equicontinuous
      (equi L (s := s) (by simp [s]) (by simp [s]) ht)
  simpa only [Real.rpow_inv_rpow (gn _) hw.ne'] using hc.rpow_const (fun _ => .inr hw.le)

private lemma lim_ρ (u : Ultrafilter (Thermal t)) (L : Layout Plane X) (x : X → ℂ) :
    ∃ r, Tendsto (fun P : Thermal t => P.ρ L x) u (𝓝 r) := by
  cases nonempty_fintype X
  obtain ⟨p,hp⟩ := exists_tp_format L
  obtain ⟨r,_,hr⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map (fun P : Thermal t => P.ρ L x))
    (le_principal_iff.mpr (show ∀ᶠ P : Thermal t in u, P.ρ L x ∈ Set.Icc 0 (2 ^ p * eu x ^ t) from
      .of_forall fun P => ⟨P.nonneg L x, P.upper (hp x)⟩))
  exact ⟨r,hr⟩

instance : CompactSpace (Thermal t) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr fun u _ => ?_⟩
  obtain ⟨P₀,_⟩ := u.nonempty_of_mem (show Set.univ ∈ (u : Filter (Thermal t)) from univ_mem)
  have ht := P₀.tpos
  let g {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x) := (lim_ρ u L x).choose
  have h {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x) :
      Tendsto (fun P : Thermal t => P.ρ L x) u (𝓝 (g L x)) :=
    (lim_ρ u L x).choose_spec
  let Q : Thermal t := {
    tpos := ht
    ρ := g
    nonneg := fun L x => ge_of_tendsto (h L x) (.of_forall fun P => P.nonneg L x)
    pos := by
      intro X _ _ L x hx
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
      exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) t).trans_le
        (ge_of_tendsto (h L x) (.of_forall fun P => P.lower L x i))
    zero := fun L => tendsto_nhds_unique_of_eventuallyEq (h L _) tendsto_const_nhds
      (.of_forall fun P => P.zero L)
    smul := fun L x c => tendsto_nhds_unique_of_eventuallyEq (h L _) ((h L x).const_mul _)
      (.of_forall fun P => P.smul L x c)
    continuous := fun L => continuous_limit ht u L (h L)
    prod := fun L x => tendsto_nhds_unique_of_eventuallyEq (h _ _)
      (tendsto_finsetProd Finset.univ (fun i _ => h (L i) (x i)))
      (.of_forall fun P => P.prod L x)
    kernel := fun e k y => le_of_tendsto_of_tendsto (h _ _) ((h _ y).const_mul _)
      (.of_forall fun P => P.kernel e k y)
    sum := by
      intro X _ _ s L I _ hs hL x
      have hw : 0 ≤ (width s + t)⁻¹ := inv_nonneg.mpr (add_nonneg (width_nonneg _) ht.le)
      exact le_of_tendsto_of_tendsto ((h L _).rpow_const (.inr hw))
        (tendsto_finsetSum Finset.univ (fun i _ => (h L (x i)).rpow_const (.inr hw)))
        (.of_forall fun P => P.sum hs hL x)
    direct := by
      intro X _ _ s L I _ x hx hs hL
      have hw : 0 ≤ (width s + t/2)⁻¹ := inv_nonneg.mpr (add_nonneg (width_nonneg _) (by positivity))
      exact tendsto_nhds_unique_of_eventuallyEq ((h L _).rpow_const (.inr hw))
        (tendsto_finsetSum Finset.univ (fun i _ => (h L (x i)).rpow_const (.inr hw)))
        (.of_forall fun P => P.direct hx hs hL) }
  exact ⟨Q, trivial, tendsto_id'.mp (tendsto_iff.mpr h)⟩

end Thermal

lemma isClosed_profileBound (t : ℝ) (v : Profile) (σ : ℂ → ℂ) (K : Subfield ℂ) :
    IsClosed {P : Thermal t | ProfileBound P v σ K} := by
  rw [isClosed_iff_frequently]
  intro P h
  change ∃ᶠ Q in 𝓝 P, ProfileBound Q v σ K at h
  have lim {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x) :=
    Thermal.tendsto_iff.mp (tendsto_id (x := 𝓝 P)) L x
  exact
    { upper := fun L _ hx => le_of_tendsto_of_tendsto_of_frequently (lim L _) tendsto_const_nhds
        (h.mono fun _ hQ => hQ.upper L hx)
      kernel := fun LX LY _ hm _ hop y => le_of_tendsto_of_tendsto_of_frequently (lim LX _)
        ((lim LY y).const_mul _) (h.mono fun _ hQ => hQ.kernel LX LY hm hop y) }

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Scale
section

/-! Translations and dilations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open scoped Pointwise
lemma width_shift (s : Finset Plane) (z : Plane) :
    width (s.image (z + ·)) = width s := by
  rw [← PeriodRelations.TensorCost.width_translate s z]
  congr 1
  ext
  simp only [Finset.mem_add, Finset.mem_singleton, Finset.mem_image, exists_eq_left]

open Cap MeasureTheory in
lemma width_scale (s : Finset Plane) {g : ℝ} (hg : 0 ≤ g) :
    width (s.image (g • ·)) = g * width s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [PeriodRelations.TensorCost.width_empty]
  rw [width_eq, width_eq, mul_left_comm g, ← integral_const_mul g]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  change support _ x = g * support s x
  rw [support, support, dite_eq_left hs, dite_eq_left (hs.image _), Finset.sup'_image,
    Finset.mul₀_sup' hg]
  simp [real_inner_smul_left]

namespace Thermal
variable {t u g : ℝ}

def resize (P : Thermal t) (hg : 0 < g) (hu : u = g * t) (f : Plane → Plane)
    (hd : ∀ a b, dist (f a) (f b) ≤ g⁻¹ * dist a b)
    (hw : ∀ s : Finset Plane, width (s.image f) = g⁻¹ * width s) :
    Thermal u where
  tpos := hu.symm ▸ mul_pos hg P.tpos
  ρ L x := P.ρ (L.map f) x ^ g
  nonneg L x := Real.rpow_nonneg (P.nonneg ..) _
  pos L _ h := Real.rpow_pos_of_pos (P.pos _ h) _
  zero L := by rw [P.zero, Real.zero_rpow hg.ne']
  smul L x c := by
    rw [P.smul, Real.mul_rpow (by positivity) (P.nonneg ..),
      ← Real.rpow_mul (norm_nonneg _), mul_comm t, ← hu]
  continuous L := (P.continuous _).rpow_const fun _ => .inr hg.le
  prod L x := by
    rw [Layout.map_pi, P.prod, Real.finsetProd_rpow _ _ (fun i _ => P.nonneg ..)]
  kernel := by
    intro X Y _ _ _ _ LX LY M a b h hop y
    have ht := h.map f (inv_pos.mpr hg).le hd
    rw [Layout.map_prod] at ht
    apply (Real.rpow_le_rpow (P.nonneg ..) (P.kernel ht hop y) hg.le).trans
    have := hop.1
    rw [Real.mul_rpow (by positivity) (P.nonneg ..), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul this, mul_comm t, ← hu,
      mul_comm (g⁻¹ * a), mul_inv_cancel_left₀ hg.ne']
  sum := by
    intro X _ _ s L I _ hs hL x
    have hw' : g * (width s + u)⁻¹ = (width (s.image f) + t)⁻¹ := by
      rw [← inv_inv g, ← mul_inv, mul_add, hu, inv_mul_cancel_left₀ hg.ne', hw]
    simp only [← Real.rpow_mul (P.nonneg ..), hw']
    refine P.sum (hs.image f) ?_ x
    simpa [Layout.supp_map] using Set.image_mono (f := f) hL
  direct := by
    intro X _ _ s L I _ x hx hs hL
    have hw' : g * (width s + u/2)⁻¹ = (width (s.image f) + t/2)⁻¹ := by
      rw [← inv_inv g, ← mul_inv, mul_add, hu, mul_div_assoc,
        inv_mul_cancel_left₀ hg.ne', hw]
    simp only [← Real.rpow_mul (P.nonneg ..), hw']
    refine P.direct ?_ (hs.image f) ?_
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact fun i j x y h => hx b hb i j x y (h b rfl)
    · simpa [Layout.supp_map] using Set.image_mono (f := f) hL

def translate (P : Thermal t) (z : Plane) : Thermal t :=
  P.resize (show (0:ℝ)<1 by norm_num) (one_mul t).symm (z + ·)
    (by simp) (fun s => by rw [width_shift, inv_one, one_mul])

def dilate (P : Thermal t) (hg : 0 < g) (hu : u = g * t) : Thermal u :=
  P.resize hg hu (g⁻¹ • ·)
    (fun a b => by rw [dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr hg).le])
    (fun s => width_scale s (inv_pos.mpr hg).le)

variable {X : Type} [Finite X] [Nonempty X]

lemma translate_ρ (P : Thermal t) (z) (L : Layout Plane X) (x) :
    (P.translate z).ρ L x = P.ρ (L.map (z + ·)) x :=
  Real.rpow_one _

lemma translate_log (P : Thermal t) (z) (L : Layout Plane X) (x) :
    (P.translate z).log L x = P.log (L.map (z + ·)) x := by
  simp [log, translate_ρ]

lemma dilate_ρ (P : Thermal t) (hg : 0 < g) (hu : u = g * t) (L : Layout Plane X) (x) :
    (P.dilate hg hu).ρ L x = P.ρ (L.map (g⁻¹ • ·)) x ^ g := rfl

lemma dilate_log (P : Thermal t) (hg : 0 < g) (hu : u = g * t) (L : Layout Plane X) (x) :
    (P.dilate hg hu).log L x = g * P.log (L.map (g⁻¹ • ·)) x := by
  by_cases h : x = 0
  · simp [h, log, zero]
  · exact Real.log_rpow (P.pos _ h) _

lemma continuous_translate (z : Plane) : Continuous (fun P : Thermal t => P.translate z) := by
  apply continuous_iff.mpr
  intros
  simp only [translate_ρ]
  exact continuous_ρ continuous_id _ continuous_const

lemma continuous_dilate (hg : 0 < g) (hu : u = g * t) :
    Continuous (fun P : Thermal t => P.dilate hg hu) :=
  continuous_iff.mpr fun _ _ => (continuous_ρ continuous_id _ continuous_const).rpow_const fun _ => .inr hg.le

end Thermal

variable {t u g : ℝ} {P : Thermal t} {v : Profile} {σ : ℂ → ℂ} {K : Subfield ℂ}

lemma ProfileBound.translate (h : ProfileBound P v σ K) (hv : Stable v) (z : Plane) :
    ProfileBound (P.translate z) v σ K where
  upper L _ hx := by
    rw [P.translate_ρ, ← hv L _ z]
    exact h.upper _ hx
  kernel LX LY _ hm _ hop y := by
    rw [P.translate_ρ, P.translate_ρ, ← hv (LX.prod LY) _ z, Layout.map_prod]
    exact h.kernel _ _ hm hop y

lemma ProfileBound.dilate (h : ProfileBound P v σ K) (hg : 0 < g) (hu : u = g * t)
    (hv : ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x),
      v.ρ (L.map (g⁻¹ • ·)) x ^ g = v.ρ L x) :
    ProfileBound (P.dilate hg hu) v σ K where
  upper L _ hx := by
    rw [P.dilate_ρ, ← hv L]
    refine (Real.rpow_le_rpow (P.nonneg ..) (h.upper _ hx) hg.le).trans ?_
    rw [Real.mul_rpow (v.nonneg ..) (Real.rpow_nonneg (eu_nonneg _) _),
        ← Real.rpow_mul (eu_nonneg _), mul_comm t, ← hu]
  kernel LX LY _ hm _ hop y := by
    rw [P.dilate_ρ, P.dilate_ρ, ← hv (LX.prod LY), Layout.map_prod]
    refine (Real.rpow_le_rpow (P.nonneg ..) (h.kernel _ (LY.map (g⁻¹ • ·)) hm hop y) hg.le).trans ?_
    rw [Real.mul_rpow (mul_nonneg (v.nonneg ..) (Real.rpow_nonneg hop.1 _)) (P.nonneg ..),
        Real.mul_rpow (v.nonneg ..) (Real.rpow_nonneg hop.1 _), ← Real.rpow_mul hop.1, mul_comm t, ← hu]

lemma tp_hom {S X : Type} [Dist S] {L : Layout S X} {x} {p} (h : TP L x p)
    {F : Type*} [FunLike F ℂ ℂ] [RingHomClass F ℂ ℂ] (f : F) :
    TP L (f ∘ x) p := by
  intro ε he
  filter_upwards [h ε he] with n hn
  obtain ⟨I,_,U,c,g,r⟩ := hn
  refine ⟨I, inferInstance, fun i => f ∘ U i, c, fun i => ?_, ?_⟩
  · obtain ⟨W,c',s⟩ := g i
    refine ⟨W,c',?_⟩
    convert s.hom f using 1
    · ext; simp [Wires.tensor, wire]
    · rfl
  · rw [show tpow (f ∘ x) n = f ∘ tpow x n by ext; simp [tpow], r]
    ext; simp

open scoped ComplexConjugate

private lemma conj_mv {X Y : Type} [Fintype Y] (M : Matrix X Y ℂ) (y) :
    conj ∘ (M *ᵥ y) = M.map conj *ᵥ (conj ∘ y) := by
  ext; simp [Matrix.mulVec, dotProduct]

def Thermal.conjugate (P : Thermal t) : Thermal t where
  tpos := P.tpos
  ρ L x := P.ρ L (conj ∘ x)
  nonneg L x := P.nonneg ..
  pos L x hx := P.pos _ fun h => hx (by ext i; simpa using congrFun h i)
  zero L := by simpa [Function.comp_def] using! P.zero L
  smul L x c := by
    rw [show conj ∘ (c • x) = conj c • (conj ∘ x) by ext; simp, P.smul]; simp
  continuous L := (P.continuous _).comp (by unfold Function.comp; fun_prop)
  prod L x := by
    rw [show conj ∘ tpi x = tpi (fun i => conj ∘ x i) by ext; simp, P.prod]
  kernel h hop y := by
    rw [conj_mv]
    exact P.kernel (tp_hom h conj) hop.conj_map _
  sum hs hL x := by
    rw [show conj ∘ (∑ i, x i) = ∑ i, conj ∘ x i by ext; simp]
    exact P.sum hs hL _
  direct := by
    intro X _ _ s L I _ x hx hs hL
    rw [show conj ∘ (∑ i, x i) = ∑ i, conj ∘ x i by ext; simp]
    refine P.direct ?_ hs hL
    intro a ha i j x y e he hf
    exact hx a ha i j x y e (by simpa using he) (by simpa using hf)

lemma Thermal.conjugate_ρ (P : Thermal t) {X : Type} [Finite X] [Nonempty X]
    (L : Layout Plane X) (x) :
    P.conjugate.ρ L x = P.ρ L (conj ∘ x) := rfl

lemma Thermal.continuous_conjugate : Continuous (fun P : Thermal t => P.conjugate) :=
  continuous_iff.mpr fun _ _ => continuous_ρ continuous_id _ continuous_const

lemma ProfileBound.conjugate (h : ProfileBound P v σ K) :
    ProfileBound P.conjugate v (conj ∘ σ) K where
  upper L x hx := by
    change _ ≤ _ * eu (conj ∘ σ ∘ x) ^ t
    rw [P.conjugate_ρ, show conj ∘ ((conj ∘ σ) ∘ x) = σ ∘ x by ext; simp,
      eu_conj]
    exact h.upper L hx
  kernel LX LY M hm _ hop y := by
    have hop' := hop.conj_map
    have e : (M.map (conj ∘ σ)).map conj = M.map σ := by ext; simp
    rw [e] at hop'
    rw [P.conjugate_ρ, conj_mv, e]
    exact h.kernel LX LY hm hop' _

lemma ProfileBound.congr (h : ProfileBound P v σ K) {σ' : ℂ → ℂ} (e : ∀ x ∈ K, σ x = σ' x) :
    ProfileBound P v σ' K where
  upper L x hx := by
    rw [← show σ ∘ x = σ' ∘ x from funext fun i => e _ (hx i)]
    exact h.upper L hx
  kernel LX LY M hm _ hop y := by
    rw [← show M.map σ = M.map σ' by ext i j; exact e _ (hm i j)] at hop ⊢
    exact h.kernel LX LY hm hop y

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Bounds
section

/-! Basic thermal bounds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

variable {X I : Type}

lemma eu_mono [Fintype X] {x y : X → ℂ} (h : ∀ i, ‖x i‖ ≤ ‖y i‖) : eu x ≤ eu y := by
  rw [← sq_le_sq₀ (eu_nonneg _) (eu_nonneg _), eu_sq, eu_sq]
  gcongr
  apply h

namespace Thermal
variable {t : ℝ} (P : Thermal t)
variable [Finite X] [Nonempty X] [Fintype I]
variable {L : Layout Plane X} {s : Finset Plane}

lemma sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {x : I → X → ℂ} {b} (h : ∀ i, P.ρ L (x i) ≤ b) :
    P.ρ L (∑ i, x i) ≤ (Fintype.card I : ℝ) ^ (width s + t) * b := by
  have hw := add_pos_of_nonneg_of_pos (PeriodRelations.TensorCost.width_nonneg s) P.tpos
  rcases isEmpty_or_nonempty I with e|hne
  · simp [P.zero, Real.zero_rpow hw.ne']
  have hb := (P.nonneg ..).trans (h (Classical.choice hne))
  rw [← Real.rpow_le_rpow_iff (P.nonneg ..) (by positivity) (inv_pos.mpr hw),
      Real.mul_rpow (by positivity) hb, Real.rpow_rpow_inv (by positivity) hw.ne']
  refine (P.sum hs hL x).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Real.rpow_le_rpow (P.nonneg ..) (h i) (inv_pos.mpr hw).le)

lemma log_sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {x : I → X → ℂ} (hx : ∑ i, x i ≠ 0) {b} (h : ∀ i, x i ≠ 0 → P.log L (x i) ≤ b) :
    P.log L (∑ i, x i) ≤ (width s + t) * Real.log (Fintype.card I) + b := by
  rcases isEmpty_or_nonempty I with e|hne
  · simp at hx
  rw [← Real.exp_le_exp, P.exp_log L hx, Real.exp_add, mul_comm (width s + t),
      ← Real.rpow_def_of_pos (by positivity)]
  apply P.sum_le hs hL
  intro i
  by_cases hi : x i = 0
  · rw [hi, P.zero]; positivity
  · rw [← P.exp_log L hi, Real.exp_le_exp]
    exact h i hi

/-- Multiply entrywise by a mask; pay its TP price and sup norm. -/
lemma mask_tp {m : X → ℂ} {a b} (h : TP L m a) (hb : ∀ i, ‖m i‖ ≤ b) (x) :
    P.ρ L (fun i => m i * x i) ≤ 2 ^ a * b ^ t * P.ρ L x := by
  cases nonempty_fintype X
  rw [show (fun i => m i * x i) = Matrix.diagonal m *ᵥ x by ext; simp [Matrix.mulVec_diagonal]]
  refine P.kernel ?_ (Op.diagonal m ((norm_nonneg _).trans (hb (Classical.arbitrary X))) hb) x
  have p := Layout.pure_eq (K := ℂ) (L.local_fst L) (L.local_snd L)
  rw [← add_zero a]
  apply ((h.pull (L.local_fst L)).mul p.tp).congr
  simp [vec, Matrix.diagonal_apply]

lemma mask_bound {m : X → ℂ} {b} (hm : L.Pure m) (hb : ∀ i, ‖m i‖ ≤ b) (x) :
    P.ρ L (fun i => m i * x i) ≤ b ^ t * P.ρ L x := by
  simpa using P.mask_tp hm.tp hb x

lemma mask {m : X → ℂ} (hm : L.Pure m) (hb : ∀ i, ‖m i‖ ≤ 1) (x) :
    P.ρ L (fun i => m i * x i) ≤ P.ρ L x := by
  simpa using P.mask_bound hm hb x

end Thermal

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Disk
section

/-! Thermal maximum principle. For a holomorphic family continuous up to
the frontier, each tensor power value lies in the closed convex hull
of its frontier values by scalar maximum principle. The dimension
is at most polynomial; pay ordinary sum overhead on convex
combinations shortened by Carathéodory. Pass to the rate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

namespace Thermal

open Bornology

private lemma hull {J : Type} [Fintype J] {S : Set ℂ} (hS : IsBounded S)
    {f : ℂ → J → ℂ} (hf : DiffContOnCl ℂ f S)
    {z} (hz : z ∈ closure S) :
    f z ∈ closure (convexHull ℝ (f '' frontier S)) := by
  by_contra! h
  obtain ⟨ℓ,b,hb,hz'⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (convex_convexHull ℝ _).closure isClosed_closure h
  have g : DiffContOnCl ℂ (fun w => Complex.exp (ℓ (f w))) S := by
    refine ⟨(ℓ.differentiable.comp_differentiableOn hf.1).cexp,
      (ℓ.continuous.comp_continuousOn hf.2).cexp⟩
  apply not_le_of_gt hz'
  change (ℓ (f z)).re ≤ b
  rw [← Real.exp_le_exp, ← Complex.norm_exp]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hS g ?_ hz
  intro w hw
  rw [Complex.norm_exp, Real.exp_le_exp]
  exact le_of_lt (hb (f w) (subset_closure (subset_convexHull _ _ ⟨w, hw, rfl⟩)))

variable {X : Type} [Fintype X] [Nonempty X]
variable {t : ℝ} (P : Thermal t)

private lemma hull_le {J : Type} [Fintype J] (m : X → J) (hm : 2 ≤ Fintype.card J)
    {L : Layout Plane X} {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {U : Set (J → ℂ)} {b} (hb : 0 ≤ b) (h : ∀ y ∈ U, P.ρ L (y ∘ m) ≤ b)
    {x} (hx : x ∈ closure (convexHull ℝ U)) :
    P.ρ L (x ∘ m) ≤ b * 2 ^ ((width s + t) * 3 * bits J) := by
  have hw := add_nonneg (PeriodRelations.TensorCost.width_nonneg s) P.tpos.le
  refine closure_minimal ?_ (isClosed_le
      ((P.continuous L).comp (show Continuous (fun x : J → ℂ => x ∘ m) by
        unfold Function.comp; fun_prop)) continuous_const) hx
  clear hx x
  intro x hx
  change P.ρ L (x ∘ m) ≤ _
  obtain ⟨I,_,z,w,hz,hi,hw',h1,rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hi' := hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  simp [Module.finrank_pi_fintype] at hi'
  rw [show (∑ i, w i • z i) ∘ m = ∑ i, (w i : ℂ) • (z i ∘ m) by ext; simp,
    mul_comm b]
  refine (P.sum_le hs hL (b := b) ?_).trans (mul_le_mul_of_nonneg_right ?_ hb)
  · intro i
    have hw1 : w i ≤ 1 := h1 ▸ Finset.single_le_sum (fun i _ => (hw' i).le) (Finset.mem_univ i)
    rw [P.smul, Complex.norm_real, Real.norm_of_nonneg (hw' i).le]
    exact (mul_le_of_le_one_left (P.nonneg ..)
      (Real.rpow_le_one (hw' i).le hw1 P.tpos.le)).trans (h _ (hz ⟨i,rfl⟩))
  · have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    rw [show (width s + t) * 3 * bits J = bits J * (↑(3:ℕ)) * (width s + t) by push_cast; ring,
      Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), rpow_bits]
    refine Real.rpow_le_rpow (by positivity) ?_ hw
    exact_mod_cast (show Fintype.card I ≤ Fintype.card J ^ 3 by
      nlinarith [Nat.mul_le_mul_left (Fintype.card J ^ 2) hm])

/-- Maximum principle for thermal price. -/
theorem le_of_frontier (L : Layout Plane X)
    {S : Set ℂ} (hS : IsBounded S) {f : ℂ → X → ℂ} (hf : DiffContOnCl ℂ f S)
    {b} (h : ∀ z ∈ frontier S, P.ρ L (f z) ≤ b)
    {z} (hz : z ∈ closure S) :
    P.ρ L (f z) ≤ b := by
  obtain ⟨w,hw,_⟩ := Complex.exists_mem_frontier_isMaxOn_norm hS
    (closure_nonempty_iff.mp ⟨z,hz⟩) hf
  have hb := (P.nonneg ..).trans (h w hw)
  let s := insert 0 L.finite_supp.toFinset
  have hc := add_nonneg (PeriodRelations.TensorCost.width_nonneg s) P.tpos.le
  refine Profile.le_of_slow X hb (show 0 ≤ (width s + t) * 3 by positivity) fun n => ?_
  by_cases h0 : n = 0
  · subst n
    simpa using Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2)
      (mul_nonneg (mul_nonneg hc (by norm_num : (0:ℝ) ≤ 3)) (bits_nonneg (X → Fin 1)))
  let g (w : ℂ) (a : X → Fin (n+1)) := ∏ i, f w i ^ (a i).val
  have hg : DiffContOnCl ℂ g S := by
    have := hf.1; have := hf.2; unfold g
    constructor <;> fun_prop
  have eq (w) : g w ∘ (@wordType X n) = tpow (f w) n := by
    ext x
    simp only [Function.comp_apply, g, tpow, tpi]
    rw [← Fintype.prod_fiberwise x (fun i => f w (x i))]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [show ∀ i : {i // x i = j}, x i.val = j from fun i => i.property,
      wordType, Nat.card_eq_fintype_card]
  rw [← P.pow, ← eq]
  refine P.hull_le _ ?_ (by simp [s]) ((L.supp_pow n).trans (by simp [s]))
    (pow_nonneg hb n) ?_ (hull hS hg hz)
  · rw [Fintype.card_fun, Fintype.card_fin]
    exact (show 2 ≤ n+1 by omega).trans (Nat.le_self_pow Fintype.card_pos.ne' _)
  · rintro _ ⟨w,hw,rfl⟩
    rw [eq, P.pow]
    exact pow_le_pow_left₀ (P.nonneg ..) (h w hw) n

theorem disk (L : Layout Plane X) {c : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → X → ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball c r))
    {b} (h : ∀ z ∈ Metric.sphere c r, P.ρ L (f z) ≤ b)
    {z} (hz : z ∈ Metric.closedBall c r) :
    P.ρ L (f z) ≤ b :=
  P.le_of_frontier L Metric.isBounded_ball hf (by rwa [frontier_ball _ hr.ne'])
    (by rwa [closure_ball _ hr.ne'])

end Thermal

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Motion
section

/-! Movement of sites.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

variable {S X Y : Type} [Finite X] [Nonempty X]

/-- Pay for moving sites. -/
lemma tp_motion [DecidableEq X] (L : Layout S X) (f g : S → Plane) :
    TP ((L.map f).prod (L.map g)) (vec (1 : Matrix X X ℂ))
      (∑ s ∈ L.finite_supp.toFinset, dist (f s) (g s) * bits (L.Leg s)) := by
  have h (s : S) : TP ((L.map f).prod (L.map g))
      (fun p => wire _ ℂ (L.coord s p.1, L.coord s p.2)) (dist (f s) (g s) * bits (L.Leg s)) := by
    apply (tp_wire (f s) (g s) (L.Leg s)).pull
    exact (((L.at_coord s).map f).local_atom.comp (Layout.local_fst _ _)).prod
      (((L.at_coord s).map g).local_atom.comp (Layout.local_snd _ _))
  apply (TP.prod (fun s _ => h s)).congr
  rintro ⟨i,j⟩
  by_cases hij : i = j
  · subst j; simp [wire, vec]
  simp only [vec, Matrix.one_apply, ite_eq_right hij]
  obtain ⟨s,hne⟩ := Function.ne_iff.mp
    ((L.legEquivOn _ Set.Subset.rfl).injective.ne hij)
  exact Finset.prod_eq_zero (L.finite_supp.mem_toFinset.mpr s.2) (ite_eq_right hne)

lemma leg_bits (L : Layout S X) :
    ∑ s ∈ L.finite_supp.toFinset, bits (L.Leg s) = bits X := by
  rw [← Finset.sum_attach]
  let e := L.legEquivOn L.finite_supp.toFinset (by simp)
  rw [Finset.attach_eq_univ, ← bits_pi]
  exact (congrArg (fun n : ℕ => Real.logb 2 n) (Nat.card_congr e.symm))

lemma tp_motion_le [DecidableEq X] (L : Layout S X) (f g : S → Plane)
    {d} (hd : ∀ s ∈ L.supp, dist (f s) (g s) ≤ d) :
    TP ((L.map f).prod (L.map g)) (vec (1 : Matrix X X ℂ)) (d * bits X) := by
  apply (tp_motion L f g).mono
  rw [← leg_bits L, Finset.mul_sum]
  exact Finset.sum_le_sum (fun s hs =>
    mul_le_mul_of_nonneg_right (hd s (by simpa using hs)) (bits_nonneg _))

omit [Nonempty X] in
lemma tp_move_leg [Finite Y] [DecidableEq (X × Y)]
    (L : Layout Plane X) (a b : Plane) :
    TP ((L.prod (Layout.atom a Y)).prod (L.prod (Layout.atom b Y)))
      (vec (1 : Matrix (X × Y) (X × Y) ℂ)) (dist a b * bits Y) := by
  let M := (L.prod (Layout.atom a Y)).prod (L.prod (Layout.atom b Y))
  have hp : TP M (fun p => if p.1.1 = p.2.1 then 1 else 0) 0 :=
    (Layout.pure_eq (L := M) (M := L) (f := fun p => p.1.1) (g := fun p => p.2.1)
       (fun _ _ _ h => h.1.1) (fun _ _ _ h => h.2.1)).tp
  have hq : TP M (fun p => wire _ ℂ (p.1.2,p.2.2)) (dist a b * bits Y) :=
    (tp_wire a b Y).pull (M := M) (f := fun p => (p.1.2,p.2.2)) (fun _ _ _ h => ⟨h.1.2,h.2.2⟩)
  rw [← zero_add (dist a b * _)]
  apply (hp.mul hq).congr
  rintro ⟨⟨i,j⟩,⟨k,l⟩⟩
  by_cases hi : i = k <;> simp [wire, vec, Matrix.one_apply, hi]

namespace Thermal
variable {t : ℝ} (P : Thermal t)

lemma move [DecidableEq X] {L M : Layout Plane X} {a}
    (h : TP (L.prod M) (vec (1 : Matrix X X ℂ)) a) (x) :
    P.ρ L x ≤ 2 ^ a * P.ρ M x := by
  cases nonempty_fintype X
  simpa using P.kernel h Op.one x

lemma log_move [DecidableEq X] {L M : Layout Plane X} {a}
    (h : TP (L.prod M) (vec (1 : Matrix X X ℂ)) a) (x) :
    |P.log L x - P.log M x| ≤ a * Real.log 2 := by
  have hh {L M : Layout Plane X} (k : TP (L.prod M) (vec (1 : Matrix X X ℂ)) a)
      {y} (hy : y ≠ 0) : P.log L y - P.log M y ≤ a * Real.log 2 := by
    rw [sub_le_iff_le_add, ← Real.exp_le_exp, Real.exp_add, P.exp_log L hy, P.exp_log M hy,
      mul_comm a, ← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    exact P.move k _
  have sym : TP (M.prod L) (vec (1 : Matrix X X ℂ)) a := by
    apply (h.pull (M := M.prod L) (f := Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩)).congr
    intro p; simp [vec, Matrix.one_apply, eq_comm]
  by_cases hx : x = 0
  · simp only [hx, log, zero, sub_self, abs_zero]
    exact (abs_nonneg _).trans (abs_sub_le_iff.mpr ⟨hh h one_ne_zero, hh sym one_ne_zero⟩)
  exact abs_sub_le_iff.mpr ⟨hh h hx, hh sym hx⟩

lemma log_motion (L : Layout S X) (f g : S → Plane) {d} (hd : ∀ s ∈ L.supp, dist (f s) (g s) ≤ d)
    (x) :
    |P.log (L.map f) x - P.log (L.map g) x| ≤ d * bits X * Real.log 2 :=
  P.log_move (tp_motion_le L f g hd) x

lemma log_move_leg [Finite Y] [Nonempty Y] (L : Layout Plane X) (a b : Plane) (x) :
    |P.log (L.prod (Layout.atom a Y)) x - P.log (L.prod (Layout.atom b Y)) x| ≤
      dist a b * bits Y * Real.log 2 :=
  P.log_move (tp_move_leg L a b) x

omit P in
lemma continuous_translate_joint {I : Type*} [TopologicalSpace I] {f : I → Thermal t} {z : I → Plane}
    (hf : Continuous f) (hz : Continuous z) :
    Continuous (fun i => (f i).translate (z i)) := by
  apply continuous_iff.mpr
  intro X _ _ L x
  simp only [translate_ρ]
  by_cases hx : x = 0
  · simp [hx, zero, continuous_const]
  suffices c : Continuous (fun i => (f i).log (L.map (z i + ·)) x) by
    simpa only [exp_log _ _ hx] using c.rexp
  rw [continuous_iff_continuousAt]
  intro i
  apply ((continuous_log t (L.map (z i + ·)) x).continuousAt.tendsto.comp
    (hf.tendsto i)).congr_dist
  apply squeeze_zero (fun j => dist_nonneg) (g := fun j => dist (z i) (z j) * bits X * Real.log 2)
  · intro j
    rw [Real.dist_eq]
    exact (f j).log_motion L _ _ (fun s _ => (dist_add_right ..).le) x
  · simpa using ((((tendsto_const_nhds (x := z i)).dist (hz.tendsto i)).mul_const
      (bits X)).mul_const (Real.log 2))

end Thermal

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Estimates
section

/-!
# Disk inequalities and motion estimates for thermal prices
-/

end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Plurisubharmonic
section

/-!
Thermal disk subharmonicity at nonzero.
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open Metric

theorem Thermal.psh_log {t} (P : Thermal t)
    {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X)
    {f : ℂ → X → ℂ} {s : Set ℂ}
    (hc : ∀ i, ContinuousOn (fun z => f z i) s)
    (hd : ∀ i, DifferentiableOn ℂ (fun z => f z i) (interior s))
    (hn : ∀ z ∈ s, f z ≠ 0) :
    Subharmonic (fun z => P.log L (f z)) s := by
  cases nonempty_fintype X
  refine Subharmonic.of_compare (((P.continuous L).comp_continuousOn
    (continuousOn_pi.mpr hc)).log (fun z hz => (P.pos L (hn z hz)).ne')) ?_
  intro c r hr hs F hF h
  let φ := fun z => Complex.exp (-(F z) / (t:ℂ)) • f z
  have hφ : DiffContOnCl ℂ φ (ball c r) :=
    ⟨((hF.differentiableOn.mono ball_subset_closedBall).neg.div_const _).cexp.smul
      ((differentiableOn_pi.mpr hd).mono (interior_maximal (ball_subset_closedBall.trans hs) isOpen_ball)),
     (by
       rw [closure_ball c hr.ne']
       exact (hF.continuousOn.neg.div_const _).cexp.smul ((continuousOn_pi.mpr hc).mono hs))⟩
  have iff (z : ℂ) (hz : z ∈ closedBall c r) :
      P.ρ L (φ z) ≤ 1 ↔ P.log L (f z) ≤ (F z).re := by
    unfold φ
    rw [P.smul, Complex.norm_exp, Complex.div_ofReal_re, Complex.neg_re,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, div_mul_cancel₀ _ P.tpos.ne',
      ← P.exp_log L (hn z (hs hz)), ← Real.exp_add, Real.exp_le_one_iff, add_comm, ← sub_eq_add_neg, sub_nonpos]
  have c0 := mem_closedBall_self (x := c) hr.le
  exact (iff c c0).mp (P.disk L hr hφ
    (fun z hz => (iff z (sphere_subset_closedBall hz)).mpr (h z hz).le) c0)

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end
