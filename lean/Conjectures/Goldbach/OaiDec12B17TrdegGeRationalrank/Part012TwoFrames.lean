import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.Topology.Algebra.MvPolynomial

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PeriodRelations.TateSpan.FrameInterpolation.Basic
section

/-!
# Interpolation on a shell

Paper 7, Lemma U-shell (Interpolation at fixed order).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.TateSpan.FrameInterpolation

open NumberField IsDedekindDomain TensorProduct

variable (F : Type) [Field F] [NumberField F]

/-- The multiplicative label space. -/
abbrev V := ℝ ⊗[ℤ] Additive Fˣ

abbrev Prime := HeightOneSpectrum (𝓞 F)

abbrev Slot (L : ℕ) := {i : InfinitePlace F × Fin (L-1) //
  i.1.IsComplex ∨ Odd (i.2.val + 2)}

variable {F}

def order (v : Prime F) (a : Fˣ) : ℤ := -WithZero.log (v.valuation F a)

def mark (a : Fˣ) : V F := 1 ⊗ₜ[ℤ] Additive.ofMul a

def trackRaw (v : Prime F) : Additive Fˣ →+ ℝ where
  toFun a := order v a.toMul
  map_zero' := by simp [order]
  map_add' a b := by
    simp only [order, toMul_add, Units.val_mul, map_mul]
    rw [WithZero.log_mul (by simp) (by simp), neg_add, Int.cast_add]

def track (v : Prime F) : V F →ₗ[ℝ] ℝ :=
  (trackRaw v).toIntLinearMap.liftBaseChange ℝ

/-- Real polynomiality via arbitrary multilinear forms. -/
inductive RealPoly {E : Type} [AddCommGroup E] [Module ℝ E] : (E → ℝ) → Prop
  | form (n : ℕ) (f : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => E) ℝ) :
      RealPoly (fun x => f (fun _ => x))
  | const (r : ℝ) : RealPoly (fun _ => r)
  | add {f g} : RealPoly f → RealPoly g → RealPoly (fun x => f x + g x)
  | mul {f g} : RealPoly f → RealPoly g → RealPoly (fun x => f x * g x)

def li (n : ℕ) (z : ℂ) : ℂ := ∑' k : ℕ, z^(k+1) / ((k:ℂ)+1)^n

open PowerSeries in
def betas := rescale (2:ℝ) (bernoulliPowerSeries ℝ)

def beta (n : ℕ) := PowerSeries.coeff n betas

def raw (j : ℕ) (z : ℂ) : ℂ :=
  ∑ r ∈ Finset.range j, beta r * (Real.log ‖z‖ : ℂ)^r * li (j-r) z

/-- Classical single-valued polylogarithm, here needed *only*
in a neighborhood of 1/2. -/
def single (j : ℕ) (z : ℂ) : ℝ :=
  if Odd j then (raw j z).re else (raw j z).im

def archList (L : ℕ) (σ : InfinitePlace F → F →+* ℂ) (a : F) (i : Slot F L) : ℝ :=
  single (i.val.2.val + 2) (σ i.val.1 a)

structure OnShell (v : Prime F) (t : ℕ) (x y : V F) : Prop where
  shell : track v x = t
  complementary : track v y = 0
  locus (w : Prime F) (ne : w ≠ v) :
    track w x * track w y * (track w x - track w y) = 0

/-- Interpolation on a valuation shell (Paper 7 Lemma U-shell).
Also records the order, normalization and convergence conventions.
Disk neighborhoods: any radius, hence arbitrarily small. -/
structure Interpolation : Prop where
  interpolation
      (F : Type) [Field F] [NumberField F] (v : Prime F)
      (σ : InfinitePlace F → F →+* ℂ)
      (hσ : ∀ w, InfinitePlace.mk (σ w) = w)
      (L : ℕ) (hL : 2 ≤ L)
      (r : ℝ) (hr : 0 < r) (small : r ≤ 1/4)
      (t : ℕ) (ht : 0 < t) (multiple : 2 * NumberField.classNumber F ∣ t)
      (p : (V F × V F) × (Slot F L → ℝ) → ℝ)
      (poly : RealPoly p)
      (test : ∀ a b : Fˣ, (a : F) + b = 1 → order v a = t →
        (∀ w, dist (σ w a) (1/2) < r) →
        p ((mark a, mark b), archList L σ a) = 0)
      (x y : V F) (where_ : OnShell v t x y)
      (z : Slot F L → ℝ) :
      p ((x, y), z) = 0
  track_mark (F : Type) [Field F] [NumberField F] (v : Prime F) (a : Fˣ) :
      track v (mark a) = order v a
  normalization : betas *
      (PowerSeries.rescale (2:ℝ) (PowerSeries.exp ℝ) - 1) = 2 * PowerSeries.X
  convergence (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
      HasSum (fun k : ℕ => z^(k+1) / ((k:ℂ)+1)^n) (li n z)

end OAI.NumberTheory.Transcendence.PeriodRelations.TateSpan.FrameInterpolation

end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Spec
section

/-!
# Arithmetic interpolation for path generators: statement

An auxiliary theorem for paper 2. It licenses turning polynomial tests on
Kummer labels / continuous archimedean outputs of a Steinberg pair of a
number field into polynomial tests at freely varying inputs (in a particular
degree range).

Related source: OpenAI, Classical polylogarithms, zeta values, and depth over
global fields. Our statement and proof are tailored to the path application.
-/

section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open NumberField
open scoped ComplexConjugate

/-- Polynomiality of bounded degree, by line testing. No finiteness, continuity
or finite-rank assumption is imposed. -/
def DegreeLE {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (d : ℕ) (f : V → W) : Prop :=
  ∀ a b : V, ∃ c : ℕ → W, ∀ t : ℂ, f (a + t • b) =
    ∑ i ∈ Finset.range (d+1), t^i • c i

/-- Archimedean algebra, for totally imaginary fields. -/
abbrev Arch (F : Type*) [Field F] := InfinitePlace F → ℂ

def realize {F : Type*} [Field F] : F →+* Arch F :=
  RingHom.pi InfinitePlace.embedding

abbrev GridIdx (F : Type*) [Field F] (J : Type*) :=
  (Bool × Bool × InfinitePlace F) ⊕ J

/-- Log and continuous outputs. Booleans: `true` for complement,
respectively `true` for conjugation. -/
def grid {F : Type*} [Field F] {J : Type*}
    (f : Arch F → J → ℂ) (z : Arch F) : GridIdx F J → ℂ
  | .inl (b, c, w) =>
    let t := Complex.log (if b then 1 - z w else z w)
    if c then conj t else t
  | .inr j => f z j

/-- Arithmetic interpolation: testing polynomial functionals of degree ≤1
in the second Kummer label, with continuous archimedean outputs. -/
def ArithmeticInterpolation : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    {J : Type} [Finite J]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (x : Additive Fˣ →+ V) (_ : Submodule.span ℂ (Set.range x) = ⊤)
    (O : Set (Arch F)) (_ : IsOpen O)
    (_ : ∀ z ∈ O, ∀ w, z w ≠ 0 ∧ z w ≠ 1)
    (f : Arch F → J → ℂ) (_ : ContinuousOn f O)
    (_ : AlgebraicIndependent ℂ (fun i (z : O) => grid f z.val i))
    (d : ℕ) (p : (V × V) × (J → ℂ) → ℂ) (_ : DegreeLE d p)
    (_ : ∀ a r, DegreeLE 1 (fun b => p ((a, b), r)))
    (_ : ∀ a b : Fˣ, (a : F) + b = 1 → realize (a : F) ∈ O →
      p ((x (.ofMul a), x (.ofMul b)), f (realize (a : F))) = 0),
    ∀ t, p t = 0

end OAI.NumberTheory.Transcendence.MixedTate.Interpolation

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Degree
section

/-!
# Bounded-degree polynomial functions

Elementary API for the line-testing notion in Spec, including the fact that
taking a difference lowers the degree bound.

We work over ℂ as needed for arithmetic interpolation, although much of this
would work unchanged over any infinite field.
-/

section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open Finset
variable {V W U Z ι : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]
variable {d e : ℕ}

namespace DegreeLE

variable {f g : V → W}

/-! ## Closure properties -/

theorem congr (hf : DegreeLE d f) (h : ∀ x, f x = g x) : DegreeLE d g := funext h ▸ hf

theorem mono (hf : DegreeLE d f) (h : d ≤ e) : DegreeLE e f := by
  intro a b
  obtain ⟨c,hc⟩ := hf a b
  refine ⟨fun i => if i ≤ d then c i else 0, fun t => ?_⟩
  dsimp only
  rw [hc, ← sum_subset (range_mono (Nat.succ_le_succ h))]
  · exact sum_congr rfl (fun i hi => by rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))])
  · intro i _ hi
    rw [ite_eq_right (fun hi' => hi (mem_range.mpr (Nat.lt_succ_of_le hi'))), smul_zero]

theorem zero_iff : DegreeLE 0 f ↔ ∀ a b, f a = f b := by
  constructor
  · intro hf a b
    obtain ⟨c,h⟩ := hf b (a-b)
    simp at h
    simpa using (h 1).trans (h 0).symm
  · intro h a b
    exact ⟨fun _ => f 0, fun _ => by simpa using h _ 0⟩

theorem const (c : W) : DegreeLE d (fun _ : V => c) :=
  mono (zero_iff.mpr fun _ _ => rfl) (Nat.zero_le d)

theorem one_iff : DegreeLE 1 f ↔
    ∀ a b, ∃ v, ∀ t : ℂ, f (a + t • b) = f a + t • v := by
  constructor
  · intro hf a b
    obtain ⟨c,h⟩ := hf a b
    simp [sum_range_succ] at h
    exact ⟨c 1, fun t => by rw [h, show f a = c 0 from by simpa using h 0]⟩
  · intro h a b
    obtain ⟨v,hv⟩ := h a b
    exact ⟨fun i => if i = 0 then f a else v, fun t => by simp [sum_range_succ, hv]⟩

theorem id : DegreeLE 1 (fun x : V => x) := one_iff.mpr fun _ b => ⟨b, fun _ => rfl⟩

/-- Precompose with a degree ≤1 function. -/
theorem pre (hf : DegreeLE d f) {h : U → V} (hh : DegreeLE 1 h) :
    DegreeLE d (fun x => f (h x)) := by
  intro a b
  obtain ⟨v,hv⟩ := one_iff.mp hh a b
  simpa only [hv] using hf (h a) v

theorem post (hf : DegreeLE d f) (L : W →ₗ[ℂ] U) :
    DegreeLE d (fun x => L (f x)) := by
  intro a b
  obtain ⟨c,h⟩ := hf a b
  exact ⟨fun i => L (c i), fun t => by simp only [h, map_sum, map_smul]⟩

theorem linear (L : V →ₗ[ℂ] W) : DegreeLE 1 L := id.post L

theorem const_smul (hf : DegreeLE d f) (c : ℂ) : DegreeLE d (fun x => c • f x) :=
  hf.post (c • LinearMap.id)

theorem neg (hf : DegreeLE d f) : DegreeLE d (fun x => -f x) :=
  hf.post (-LinearMap.id)

theorem prodMk (hf : DegreeLE d f) {g : V → U} (hg : DegreeLE d g) :
    DegreeLE d (fun x => (f x, g x)) := by
  intro a b
  obtain ⟨c,h⟩ := hf a b
  obtain ⟨c',h'⟩ := hg a b
  exact ⟨fun i => (c i, c' i), fun t => by ext <;> simp [h,h',Prod.fst_sum,Prod.snd_sum]⟩

theorem fst : DegreeLE 1 (fun x : V × W => x.1) := linear (LinearMap.fst ℂ V W)

theorem snd : DegreeLE 1 (fun x : V × W => x.2) := linear (LinearMap.snd ℂ V W)

theorem add (hf : DegreeLE d f) (hg : DegreeLE d g) :
    DegreeLE d (fun x => f x + g x) :=
  (hf.prodMk hg).post (LinearMap.fst .. + LinearMap.snd ..)

theorem sub (hf : DegreeLE d f) (hg : DegreeLE d g) :
    DegreeLE d (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {s : Finset ι} {p : ι → V → W}
    (h : ∀ i ∈ s, DegreeLE d (p i)) : DegreeLE d (fun x => ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun _ hj => h _ (mem_insert_of_mem hj)))

section
variable {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]

theorem pi {p : V → (i : ι) → M i}
    (h : ∀ i, DegreeLE d (fun x => p x i)) : DegreeLE d p := by
  intro a b
  choose c hc using fun i => h i a b
  exact ⟨fun n i => c i n, fun t => funext fun i => by simpa using hc i t⟩

theorem proj (i : ι) : DegreeLE 1 (fun x : (i : ι) → M i => x i) :=
  one_iff.mpr (fun _ b => ⟨b i, fun _ => rfl⟩)

end

theorem bilinear (B : W →ₗ[ℂ] U →ₗ[ℂ] Z)
    (hf : DegreeLE d f) {g : V → U} (hg : DegreeLE e g) :
    DegreeLE (d+e) (fun x => B (f x) (g x)) := by
  intro a b
  obtain ⟨c,h⟩ := hf a b
  obtain ⟨c',h'⟩ := hg a b
  refine ⟨fun n => ∑ i ∈ range (d+1), ∑ j ∈ range (e+1),
    if n = i+j then B (c i) (c' j) else 0, fun t => ?_⟩
  dsimp only
  rw [h,h',map_sum B,LinearMap.sum_apply]
  simp only [map_sum, smul_sum]
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s := range (d+e+1))]
  refine sum_congr rfl fun j hj => ?_
  have hij : i+j ∈ range (d+e+1) := by simp only [mem_range] at *; omega
  rw [map_smul B,LinearMap.smul_apply,map_smul]
  simp only [smul_ite, smul_zero, sum_ite_eq', ite_eq_left hij, pow_add, mul_smul]

theorem smul {p : V → ℂ} (hp : DegreeLE d p) (hf : DegreeLE e f) :
    DegreeLE (d+e) (fun x => p x • f x) :=
  bilinear (LinearMap.lsmul ℂ W) hp hf

section
variable {A : Type*} [Ring A] [Algebra ℂ A] {p q : V → A}

theorem mul (hp : DegreeLE d p) (hq : DegreeLE e q) :
    DegreeLE (d+e) (fun x => p x * q x) :=
  bilinear (LinearMap.mul ℂ A) hp hq

theorem pow (hp : DegreeLE d p) (k : ℕ) :
    DegreeLE (d*k) (fun x => p x ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const _
  | succ _ ih => simpa only [Nat.mul_succ, pow_succ] using ih.mul hp

end

/-! ## Interpolation of line coefficients -/

open Polynomial in
theorem recover [DecidableEq ι] (s : Finset ι) (v : ι → ℂ)
    (hv : Set.InjOn v s) (hs : d < #s) (c : ℕ → W)
    {n : ℕ} (hn : n ≤ d) :
    ∑ j ∈ s, (Lagrange.basis s v j).coeff n •
      (∑ i ∈ range (d+1), (v j)^i • c i) = c n := by
  simp only [smul_sum,smul_smul]
  rw [sum_comm]
  calc
    _ = ∑ i ∈ range (d+1), (if n = i then 1 else 0 : ℂ) • c i := by
      refine sum_congr rfl fun i hi => ?_
      have hi' : i < #s := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) hs
      have hd : (X^i : ℂ[X]).degree < #s := by rw [degree_X_pow]; exact_mod_cast hi'
      rw [← coeff_X_pow, Lagrange.eq_interpolate hv hd, Lagrange.interpolate_apply,
        finsetSum_coeff, sum_smul]
      simp only [eval_pow, eval_X, coeff_C_mul]
      simp only [mul_comm]
    _ = _ := by simp [ite_smul, Nat.lt_succ_of_le hn]

theorem line_zero (hf : DegreeLE d f) (a b : V) (s : Finset ι) (v : ι → ℂ)
    (hv : Set.InjOn v s) (hs : d < #s) (h : ∀ i ∈ s, f (a + v i • b) = 0)
    (t : ℂ) : f (a + t • b) = 0 := by
  classical
  obtain ⟨c,hc⟩ := hf a b
  rw [hc]
  refine sum_eq_zero fun i hi => ?_
  rw [← recover s v hv hs c (Nat.le_of_lt_succ (mem_range.mp hi)), sum_eq_zero, smul_zero]
  intro j hj
  rw [← hc, h j hj, smul_zero]

theorem line_zero_pos_nat (hf : DegreeLE d f) (a b : V)
    (h : ∀ n : ℕ, f (a + (↑(n+1) : ℂ) • b) = 0)
    (t : ℂ) : f (a + t • b) = 0 :=
  hf.line_zero a b (range (d+1)) (fun n => ↑(n+1))
    (by intro i _ j _; simp) (by simp) (fun n _ => h n) t

/-- Line coefficient (for `i ≤ d`), by interpolation. -/
def lineCoeff (d : ℕ) (f : V → W) (i : ℕ) (a b : V) : W :=
  ∑ j ∈ range (d+1),
    (Lagrange.basis (range (d+1)) (Nat.cast : ℕ → ℂ) j).coeff i •
      f (a + (j : ℂ) • b)

theorem line (hf : DegreeLE d f) (a b : V) (t : ℂ) :
    f (a + t • b) = ∑ i ∈ range (d+1), t^i • lineCoeff d f i a b := by
  obtain ⟨c,hc⟩ := hf a b
  rw [hc]
  refine sum_congr rfl fun i hi => ?_
  congr 1
  simp_rw [lineCoeff, hc]
  exact (recover _ _ Nat.cast_injective.injOn (by simp) c
    (Nat.le_of_lt_succ (mem_range.mp hi))).symm

theorem degree_lineCoeff (hf : DegreeLE d f) (i : ℕ) :
    DegreeLE d (fun x : V × V => lineCoeff d f i x.1 x.2) :=
  sum fun _ _ => (hf.pre (fst.add (snd.const_smul _))).const_smul _

def top (d : ℕ) (f : V → W) (b : V) : W :=
  lineCoeff d f d 0 b

theorem degree_top (hf : DegreeLE d f) : DegreeLE d (top d f) :=
  (hf.degree_lineCoeff d).pre ((const 0).prodMk id)

theorem lineCoeff_eq_top (hf : DegreeLE d f) (a b : V) :
    lineCoeff d f d a b = top d f b := by
  -- Reverse line polynomials; the identity for t ≠ 0 extends to t = 0.
  let g (t : ℂ) (u v : V) :=
    ∑ i ∈ range (d+1), t^(d-i) • lineCoeff d f i u v
  have hg (t : ℂ) (ht : t ≠ 0) (u v : V) :
      t^d • f (u + t⁻¹ • v) = g t u v := by
    rw [hf.line, smul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [smul_smul, inv_pow, ← pow_sub₀ _ ht]
    exact Nat.le_of_lt_succ (mem_range.mp hi)
  have hz (u v : V) : g 0 u v = lineCoeff d f d u v := by
    unfold g
    rw [sum_range_succ, sum_eq_zero]
    · simp
    · intro i hi
      rw [zero_pow (Nat.sub_pos_of_lt (mem_range.mp hi)).ne', zero_smul]
  have dg : {u v : ℂ → V} → DegreeLE 1 u → DegreeLE 1 v →
      DegreeLE (d+d) (fun t => g t (u t) (v t)) :=
    fun hu hv => sum fun i _ =>
      ((id.pow _).smul ((hf.degree_lineCoeff i).pre (hu.prodMk hv))).mono (by omega)
  have h : DegreeLE (d+d) (fun t => g t a b - g t 0 (t • a + b)) :=
    (dg (const a) (const b)).sub
      (dg (const 0) ((id.smul (const (d:=0) a)).add (const b)))
  have hz' (t : ℂ) (ht : t ≠ 0) : g t a b - g t 0 (t • a + b) = 0 := by
    rw [← hg t ht, ← hg t ht, smul_add, inv_smul_smul₀ ht, zero_add, sub_self]
  simpa [hz, top, sub_eq_zero] using h.line_zero_pos_nat 0 1
    (fun n => hz' _ (by rw [zero_add, smul_eq_mul, mul_one]; exact_mod_cast Nat.succ_ne_zero n)) 0

theorem lower (hf : DegreeLE (d+1) f) (h : ∀ b, top (d+1) f b = 0) :
    DegreeLE d f := by
  intro a b
  refine ⟨fun i => lineCoeff (d+1) f i a b, fun t => ?_⟩
  rw [hf.line, sum_range_succ, hf.lineCoeff_eq_top, h, smul_zero, add_zero]

theorem diff (hf : DegreeLE (d+1) f) (x y : V) :
    DegreeLE d (fun v => f (x + v) - f (y + v)) := by
  intro a b
  refine ⟨fun i => lineCoeff (d+1) f i (x+a) b - lineCoeff (d+1) f i (y+a) b, fun t => ?_⟩
  dsimp only
  rw [← add_assoc, ← add_assoc y, hf.line, hf.line, ← sum_sub_distrib]
  simp_rw [← smul_sub]
  rw [sum_range_succ, hf.lineCoeff_eq_top, hf.lineCoeff_eq_top, sub_self, smul_zero, add_zero]

theorem top_zero_of_line_zero (hf : DegreeLE d f) {a b : V}
    (h : ∀ t : ℂ, f (a + t • b) = 0) :
    top d f b = 0 := by
  rw [← hf.lineCoeff_eq_top a]
  simp [lineCoeff, h]

theorem eq_of_top_zero (hf : DegreeLE 0 f) (h : ∀ b, top 0 f b = 0)
    (a : V) : f a = 0 := by
  simpa [hf.lineCoeff_eq_top, h] using hf.line a 0 0

theorem one_line (hf : DegreeLE 1 f) (a b : V) (t : ℂ) :
    f (a + t • b) = f a + t • (f b - f 0) := by
  have h0 (x y : V) : lineCoeff 1 f 0 x y = f x := by
    simpa [sum_range_succ] using (hf.line x y 0).symm
  have h1 (x y : V) (u : ℂ) : f (x + u • y) = f x + u • top 1 f y := by
    simpa [sum_range_succ,h0,hf.lineCoeff_eq_top] using hf.line x y u
  have ht : f b - f 0 = top 1 f b := by
    rw [sub_eq_iff_eq_add, add_comm]
    simpa using h1 0 b 1
  rw [ht,h1]

/-- Extend a zero set along additive directions. -/
theorem extend_zero (hf : DegreeLE d f) {s r : Set V}
    (hr : ∀ a ∈ r, f a = 0)
    (hs : ∀ a ∈ r, ∀ b ∈ s, a + b ∈ r)
    (a : V) (ha : a ∈ r) (b : V) (hb : b ∈ Submodule.span ℂ s) :
    f (a + b) = 0 := by
  let Good (v : V) := ∀ x ∈ r, f (x + v) = 0
  have hz : Good 0 := fun x hx => by rw [add_zero]; exact hr x hx
  suffices h : ∀ v, Good v → ∀ t : ℂ, Good (v + t • b) by
    simpa using h 0 hz 1 a ha
  induction hb using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    intro v hv t
    simpa only [smul_add, ← add_assoc] using hy _ (hx v hv t) t
  | smul u x _ hx =>
    intro v hv t
    simpa only [smul_smul] using hx v hv (t*u)
  | mem y hy =>
    intro v hv t x hx
    rw [← add_assoc]
    apply hf.line_zero_pos_nat
    have h (n : ℕ) : x + n • y ∈ r := by
      induction n with
      | zero => simpa
      | succ _ ih => rw [succ_nsmul, ← add_assoc]; exact hs _ ih _ hy
    intro n
    rw [Nat.cast_smul_eq_nsmul, add_right_comm]
    exact hv _ (h _)

/-! ## Finite-variable restrictions and interpolation -/

open MvPolynomial

/-- Representation on a finite-dimensional family by a multivariate polynomial.
We include a crude bound to obtain a finite-dimensional space. -/
theorem exists_mv {p : V → ℂ} (hp : DegreeLE d p) (s : Finset ι) (v : ι → V) :
    ∃ P : MvPolynomial ι ℂ, P.totalDegree ≤ d * #s ∧
      ∀ a : ι → ℂ, p (∑ i ∈ s, a i • v i) = aeval a P := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty =>
    exact ⟨C (p 0), by simp, by simp⟩
  | @insert i s hi ih =>
    choose P hd he using fun j =>
      ih ((hp.degree_lineCoeff j).pre (id.prodMk (const (v i))))
    refine ⟨∑ j ∈ range (d+1), X i ^ j * P j, totalDegree_finsetSum_le ?_, fun a => ?_⟩
    · intro j hj
      apply (totalDegree_mul ..).trans
      rw [totalDegree_X_pow, card_insert_of_notMem hi, Nat.mul_succ, add_comm _ d]
      exact Nat.add_le_add (Nat.le_of_lt_succ (mem_range.mp hj)) (hd j)
    · rw [sum_insert hi, add_comm, hp.line, map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [he j, smul_eq_mul, map_mul, map_pow, aeval_X]

/-- A finite determining set from any algebraically independent family. Indeed
all evaluations can be written as linear combinations with continuous weights. -/
theorem interpolating_set {I : Type*} [Finite ι] (d : ℕ)
    (g : I → ι → ℂ)
    (hg : AlgebraicIndependent ℂ (fun i x => g x i)) :
    ∃ (s : Finset I) (w : s → (ι → ℂ) → ℂ),
      (∀ j, Continuous (w j)) ∧
      ∀ p : (ι → ℂ) → ℂ, DegreeLE d p → ∀ x, p x = ∑ j, p (g j.val) * w j x := by
  classical
  let := Fintype.ofFinite ι
  let M := restrictTotalDegree ι ℂ (d * Fintype.card ι)
  let e (x : ι → ℂ) : M →ₗ[ℂ] ℂ :=
    (aeval x).toLinearMap.comp M.subtype
  have : WellFoundedLT (Submodule ℂ M) := Submodule.finrank_strictMono.wellFoundedLT
  obtain ⟨s, hs⟩ := exists_inf_le (fun j => (e (g j)).ker)
  let E : M →ₗ[ℂ] (s → ℂ) := LinearMap.pi fun j => e (g j.val)
  have hE : E.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun P h => Subtype.ext (hg ?_)
    rw [Submodule.coe_zero, map_zero]
    funext j
    have h1 : P ∈ (e (g j)).ker :=
      hs j (Submodule.mem_finsetInf.mpr (fun i hi => congrFun h ⟨i,hi⟩))
    exact (comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ => ℂ) j) P.1).trans h1
  obtain ⟨L,hL⟩ := E.exists_leftInverse_of_injective hE
  refine ⟨s, fun j x => e x (L (Pi.single j 1)), ?_, ?_⟩
  · intro j
    change Continuous (fun x => aeval x _)
    simp_rw [aeval_eq_eval]
    exact MvPolynomial.continuous_eval _
  · intro p hp x
    obtain ⟨P,hP,h⟩ := hp.exists_mv univ (fun i => Pi.single i 1)
    let q : M := ⟨P, (mem_restrictTotalDegree ..).mpr (by simpa using hP)⟩
    have pq (a) : p a = e a q := by
      change p a = aeval a P
      simpa only [← Pi.single_smul, smul_eq_mul, mul_one, univ_sum_single] using h a
    calc p x
      _ = e x q := pq x
      _ = e x (L (E q)) := congrArg _ (LinearMap.congr_fun hL q).symm
      _ = _ := by
        rw [← univ_sum_single (E q), map_sum, map_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [pq, ← smul_eq_mul, ← map_smul, ← map_smul, ← Pi.single_smul,
          smul_eq_mul, mul_one]
        rfl

open Filter Topology

/-- Uniform continuity control at each point via the determining set. -/
theorem norming_set {I : Type*} [Finite ι] (d : ℕ)
    (g : I → ι → ℂ)
    (hg : AlgebraicIndependent ℂ (fun i x => g x i)) :
    ∃ s : Finset I,
      (∀ p : (ι → ℂ) → ℂ, DegreeLE d p → (∀ j ∈ s, p (g j) = 0) → ∀ x, p x = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ x,
      ∀ᶠ y in 𝓝 x,
      ∀ p : (ι → ℂ) → ℂ, DegreeLE d p →
      ∀ M : ℝ, 0 ≤ M → (∀ j ∈ s, ‖p (g j)‖ ≤ M) → ‖p x - p y‖ ≤ ε * M := by
  obtain ⟨s,w,c,h⟩ := interpolating_set d g hg
  refine ⟨s, ?_, ?_⟩
  · intro p hp hp0 x
    rw [h p hp x, sum_eq_zero]
    intro j _
    rw [hp0 j.val j.property, zero_mul]
  · intro ε hε x
    let δ y := ∑ j : s, ‖w j x - w j y‖
    have hδ : Continuous δ :=
      continuous_finsetSum _ fun j _ => (continuous_const.sub (c j)).norm
    have hx : δ x < ε := by simpa [δ]
    filter_upwards [hδ.continuousAt.eventually (gt_mem_nhds hx)] with y hy p hp M hM hm
    apply le_trans _ (mul_le_mul_of_nonneg_right hy.le hM)
    rw [h p hp x, h p hp y, ← sum_sub_distrib]
    simp_rw [← mul_sub]
    unfold δ
    rw [mul_comm _ M, mul_sum]
    refine norm_sum_le_of_le _ (fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hm j.val j.property) (norm_nonneg _)

end DegreeLE

end OAI.NumberTheory.Transcendence.MixedTate.Interpolation

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.TateSpan.FrameInterpolation.TwoFrames
section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.TateSpan.FrameInterpolation

open Filter Topology Metric MixedTate Interpolation
open scoped ComplexConjugate

open PowerSeries in
lemma normalized : betas *
    (PowerSeries.rescale (2:ℝ) (PowerSeries.exp ℝ) - 1) = 2 * PowerSeries.X := by
  have := congrArg (rescale (2:ℝ)) (bernoulliPowerSeries_mul_exp_sub_one ℝ)
  simpa [betas,map_ofNat] using this

open PowerSeries in
lemma beta_zero : beta 0 = 1 := by
  simp [beta, betas, bernoulliPowerSeries]

variable {z : ℂ}

private lemma norm_index (k n : ℕ) : 1 ≤ ‖((k:ℂ)+1)^n‖ := by
  rw [norm_pow, ← Nat.cast_add_one, Complex.norm_natCast]
  exact one_le_pow₀ (by simp)

lemma converges (n : ℕ) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => z^(k+1) / ((k:ℂ)+1)^n) (li n z) := by
  refine Summable.hasSum (.of_norm_bounded (summable_geometric_of_lt_one
    (norm_nonneg _) hz) (fun k => ?_))
  rw [norm_div, norm_pow]
  exact (div_le_self (by positivity) (norm_index k n)).trans
    (pow_le_pow_of_le_one (norm_nonneg _) hz.le (by omega))

lemma li_one (hz : ‖z‖ < 1) : li 1 z = -Complex.log (1-z) := by
  have := Complex.hasSum_taylorSeries_neg_log hz
  rw [← hasSum_nat_add_iff' 1] at this
  simpa [li] using this.tsum_eq

lemma li_conj (n : ℕ) : li n (conj z) = conj (li n z) := by
  simp [li, Complex.conj_tsum]

lemma li_deriv (n : ℕ) (hz : ‖z‖ < 1) (ne : z ≠ 0) :
    HasDerivAt (li (n+1)) (li n z / z) z := by
  unfold li
  rw [← tsum_div_const, tsum_congr (g := fun k : ℕ => z^k / ((k:ℂ)+1)^n) (by
    intro k; rw [pow_succ]; field_simp)]
  obtain ⟨r, hz, hr⟩ := exists_between hz
  have rp := (norm_nonneg _).trans_lt hz
  exact hasDerivAt_tsum_of_isPreconnected
    (g' := fun (k : ℕ) (w : ℂ) => w^k / ((k:ℂ)+1)^n)
    (summable_geometric_of_lt_one rp.le hr)
    isOpen_ball (convex_ball _ _).isPreconnected
    (fun k w _ => by
      convert! ((hasDerivAt_id' w).pow (k+1)).div_const _ using 1
      have : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
      rw [pow_succ]; field_simp)
    (fun k w hw => by
      rw [norm_div, norm_pow]
      exact (div_le_self (by positivity) (norm_index k n)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw).le _))
    (mem_ball_self rp) (by simp) (mem_ball_zero_iff.mpr hz)

def mid : ℂ := 2⁻¹

def D := ball (1:ℂ) 1

lemma slit (hz : z ∈ D) : z ∈ Complex.slitPlane := by
  have e := (Complex.abs_re_le_norm (z-1)).trans_lt
    (by rw [← dist_eq_norm]; exact hz : ‖z-1‖ < 1)
  left
  simp [abs_lt] at e
  linarith

lemma nx (hz : z ∈ D) : z ≠ 0 := Complex.slitPlane_ne_zero (slit hz)

lemma midD : mid ∈ D := by norm_num [mid,D,mem_ball, dist_eq_norm]

lemma midMem : mid ∈ ball 0 1 := by norm_num [mid,mem_ball]

lemma mid_ne : mid ≠ 0 := nx midD

lemma mid_flip : 1 - mid = mid := by norm_num [mid]

lemma mid_conj : conj mid = mid := by simp [mid,map_ofNat]

def moment (j : ℕ) (z : ℂ) := z^j / j.factorial

lemma moment_deriv (j : ℕ) (z : ℂ) :
    HasDerivAt (moment (j+1)) (moment j z) z := by
  unfold moment
  convert! ((hasDerivAt_id' z).pow (j+1)).div_const _ using 1
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, mul_one]
  field_simp

/-- Peel one logarithm; the remainder extends to the right disk. -/
lemma extend (j : ℕ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧
      ∀ z ∈ D ∩ ball 0 1, g z = li (j+1) z +
        Complex.log (1-z) * moment j (Complex.log z) := by
  induction j with
  | zero =>
    exact ⟨_, differentiableOn_const 0, fun z hz => by
      rw [li_one (mem_ball_zero_iff.mp hz.2)]
      simp [moment]⟩
  | succ j ih =>
    obtain ⟨g, dg, hg⟩ := ih
    let m := moment (j+1) ∘ Complex.log
    let f z := li (j+1+1) z + Complex.log (1-z) * m z
    let h z := g z / z + dslope m 1 z
    have dm {z} (hz : z ∈ D) := (moment_deriv j _).comp z (Complex.hasDerivAt_log (slit hz))
    have dh : DifferentiableOn ℂ h D :=
      (dg.div differentiableOn_id (fun _ hz => nx hz)).add
        ((Complex.differentiableOn_dslope (ball_mem_nhds _ zero_lt_one)).2
          (fun _ hz => (dm hz).differentiableAt.differentiableWithinAt))
    obtain ⟨a, am, da⟩ := dh.isExactOn_ball.with_val_at mid (f mid)
    refine ⟨a, (fun _ hz => (da _ hz).differentiableAt.differentiableWithinAt), fun z hz => ?_⟩
    have step (w : ℂ) (hw : w ∈ D ∩ ball 0 1) : HasDerivAt (a-f) 0 w := by
      rw [← sub_self (h w)]
      refine (da w hw.1).sub ?_
      have e := mem_ball_zero_iff.mp hw.2
      have q : 1-w ∈ D := by simpa [D,mem_ball,dist_eq_norm]
      convert! (li_deriv (j+1) e (nx hw.1)).add
        ((((hasDerivAt_id' w).const_sub 1).clog (slit q)).mul (dm hw.1)) using 1
      have mw : w ≠ 1 := by rintro rfl; simp at e
      unfold h
      rw [hg _ hw, dslope_of_ne _ mw, slope,
        show m 1 = 0 by simp [m,moment]]
      rw [smul_eq_mul, vsub_eq_sub, ← neg_sub 1 w, inv_neg]
      simp only [m,Function.comp_apply]
      ring
    have := (isOpen_ball.inter isOpen_ball).is_const_of_deriv_eq_zero
      ((convex_ball ..).inter (convex_ball ..)).isPreconnected
      (fun _ hw => (step _ hw).differentiableAt.differentiableWithinAt)
      (fun _ hw => (step _ hw).deriv) hz ⟨midD,midMem⟩
    change a z = f z
    simpa [am, sub_eq_zero] using this

def lens := D ∩ ball 0 1

lemma lens_mid : mid ∈ lens := ⟨midD, midMem⟩

lemma lens_nhds : lens ∈ 𝓝 mid :=
  (isOpen_ball.inter isOpen_ball).mem_nhds lens_mid

def flip (z : ℂ) := 1-z

lemma flip_lens (hz : z ∈ lens) : flip z ∈ lens := by
  constructor
  · simpa [flip,D,mem_ball,dist_eq_norm] using hz.2
  · simpa [flip, D, mem_ball, ← dist_eq_norm, dist_comm 1 z] using hz.1

/-- A log variable separates by the exponential half-plane. -/
lemma unlock (f : ℂ → ℂ → ℂ)
    (deg : ∀ x, ∃ d, DegreeLE d (f x))
    (diff : ∀ t : ℂ, ‖Complex.exp t‖ < 1 →
      DifferentiableAt ℂ (fun u => f (Complex.exp u) u) t)
    (h : ∀ᶠ x in 𝓝 mid, f x (Complex.log x) = 0)
    (x) (hx : x ∈ lens) (y : ℂ) :
    f x y = 0 := by
  let g u := f (Complex.exp u) u
  let S := {u : ℂ | u.re < 0}
  have op : IsOpen S := isOpen_lt Complex.continuous_re continuous_const
  have mem (u) : u ∈ S ↔ ‖Complex.exp u‖ < 1 := by simp [S,Complex.norm_exp]
  have base : Complex.log mid ∈ S := by
    simpa [mem, Complex.exp_log mid_ne] using mem_ball_zero_iff.mp midMem
  have ds : DifferentiableOn ℂ g S := fun u hu =>
    (diff u ((mem u).mp hu)).differentiableWithinAt
  have ev : g =ᶠ[𝓝 (Complex.log mid)] 0 := by
    have exp := Complex.continuous_exp.tendsto (Complex.log mid)
    rw [Complex.exp_log mid_ne] at exp
    have im : (Complex.log mid).im = 0 := by
      rw [show mid = ((2⁻¹:ℝ):ℂ) by simp [mid], ← Complex.ofReal_log (by norm_num)]
      exact Complex.ofReal_im _
    filter_upwards [exp.eventually h,
      (Complex.continuous_im.tendsto _)
        (Ioo_mem_nhds (im.symm ▸ neg_lt_zero.mpr Real.pi_pos)
          (im.symm ▸ Real.pi_pos))] with u eu hu
    rw [Complex.log_exp hu.1 hu.2.le] at eu
    exact eu
  have zero := (ds.analyticOnNhd op).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_lt 0).isPreconnected base ev
  let τ := 2 * Real.pi * Complex.I
  have ne : τ ≠ 0 := by simp [τ,Real.pi_ne_zero]
  let a := Complex.log x
  obtain ⟨d,hd⟩ := deg x
  rw [show y = a + ((y - a)/τ) • τ by rw [smul_eq_mul,div_mul_cancel₀ _ ne]; ring]
  refine hd.line_zero_pos_nat _ _ (fun n => ?_) _
  let u := a + ((n+1:ℕ):ℂ) • τ
  have eu : Complex.exp u = x := by
    rw [show u = Complex.log x + ((n+1:ℕ):ℂ) * τ from rfl,
      Complex.exp_add, Complex.exp_log (nx hx.1),
      Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [show f x u = g u by simp [g,eu]]
  exact zero (by simpa [mem,eu] using mem_ball_zero_iff.mp hx.2)

section

variable {ι κ : Type}

/-- Toy polynomial form. -/
inductive PP : ((ι → ℂ) → ℂ) → Prop
  | c (b : ℂ) : PP (fun _ => b)
  | X (i : ι) : PP (fun u => u i)
  | add {p q} : PP p → PP q → PP (fun u => p u + q u)
  | mul {p q} : PP p → PP q → PP (fun u => p u * q u)

namespace PP

variable {p q : (ι → ℂ) → ℂ}

lemma sub (hp : PP p) (hq : PP q) : PP (fun u => p u - q u) := by
  simpa [sub_eq_add_neg] using hp.add ((c (-1)).mul hq)

lemma div (hp : PP p) (z : ℂ) : PP (fun u => p u / z) := by
  simp only [div_eq_mul_inv]; exact hp.mul (.c _)

lemma pow (hp : PP p) (n : ℕ) : PP (fun u => (p u)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .c _
  | succ n ih => simp only [pow_succ]; exact ih.mul hp

lemma sum (s : Finset κ) {f : κ → (ι → ℂ) → ℂ} (h : ∀ i ∈ s, PP (f i)) :
    PP (fun u => ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .c _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h _ (by simp)) (ih (fun j hj => h j (by simp [hj])))

lemma aeval (P : MvPolynomial ι ℂ) : PP (fun u => MvPolynomial.aeval u P) := by
  induction P using MvPolynomial.induction_on with
  | C => simp; exact .c _
  | add _ _ a b => simp only [map_add]; exact a.add b
  | mul_X _ _ a =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact a.mul (.X _)

lemma comp (hp : PP p) {g : (κ → ℂ) → ι → ℂ}
    (hg : ∀ i, PP (fun u => g u i)) :
    PP (fun u => p (g u)) := by
  induction hp with
  | c => exact .c _
  | X => exact hg _
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

lemma deg (hp : PP p) {E : Type} [AddCommGroup E] [Module ℂ E] {g : E → ι → ℂ}
    (hg : ∀ i, ∃ d, DegreeLE d (fun u => g u i)) :
    ∃ d, DegreeLE d (fun u => p (g u)) := by
  induction hp with
  | c => exact ⟨0,.const _⟩
  | X => exact hg _
  | add _ _ a b =>
    obtain ⟨d,a⟩ := a
    obtain ⟨e,b⟩ := b
    exact ⟨max d e,(a.mono (le_max_left ..)).add (b.mono (le_max_right ..))⟩
  | mul _ _ a b =>
    obtain ⟨d,a⟩ := a
    obtain ⟨e,b⟩ := b
    exact ⟨d+e,a.mul b⟩

lemma diff (hp : PP p) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ι → ℂ} {x : E}
    (hg : ∀ i, DifferentiableAt ℂ (fun u => g u i) x) :
    DifferentiableAt ℂ (fun u => p (g u)) x := by
  induction hp with
  | c => exact differentiableAt_const _
  | X => exact hg _
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

end PP
end

variable {L : ℕ}

/-- Vector of polylogarithms. -/
def hues (L : ℕ) (x : ℂ) (i : Fin L) : ℂ := li (i.val + 1) x

def moments (L : ℕ) (x : ℂ) (i : Fin L) := moment i.val x

lemma hues_diff {x} (lt : ‖x‖ < 1) (ne : x ≠ 0) (i : Fin L) :
    DifferentiableAt ℂ (fun z => hues L z i) x :=
  (li_deriv _ lt ne).differentiableAt

lemma right_move {p : (Fin L → ℂ) → ℂ} (hp : PP p)
    (h : ∀ x ∈ lens, p (hues L x) = 0)
    (x) (hx : x ∈ lens) (s : ℂ) :
    p (hues L x + s • moments L (Complex.log x)) = 0 := by
  choose g dg hg using fun i : Fin L => extend i.val
  let view z u i := g i z - u * moments L (Complex.log z) i
  have eq z (hz : z ∈ lens) :
      view z (Complex.log (1-z)) = hues L z := by
    funext i
    simp [view,hg _ z hz,moments,hues]
  let t := Complex.log (1-x) - s
  have e : hues L x + s • moments L (Complex.log x) = view (1 - flip x) t := by
    rw [← eq x hx,flip, sub_sub_cancel]
    funext i
    simp only [view, t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  refine unlock (fun z u => p (view (1-z) u)) (fun z => ?_) (fun b hb => ?_) ?_
    (flip x) (flip_lens hx) t
  · refine hp.deg (fun i => ?_)
    exact ⟨1, DegreeLE.sub (.const _) (.mul (d:=1) (e:=0) .id (.const _))⟩
  · refine hp.diff (fun i => ?_)
    have mem : 1 - Complex.exp b ∈ D := by simp [D,mem_ball,hb]
    have dz : DifferentiableAt ℂ (fun u => 1 - Complex.exp u) b :=
      (Complex.differentiableAt_exp (x:=b)).const_sub 1
    exact (((dg i).differentiableAt (isOpen_ball.mem_nhds mem)).comp b
      (f := fun u => 1 - Complex.exp u) dz).sub
      (differentiableAt_id.mul (((dz.clog (slit mem)).pow _).div_const _))
  · filter_upwards [lens_nhds] with z hz
    have em := eq (1-z) (flip_lens hz)
    rw [sub_sub_cancel] at em
    rw [em]
    exact h _ (flip_lens hz)

lemma move {p : (Fin L → ℂ) → ℂ} (hp : PP p)
    (h : ∀ x ∈ lens, p (hues L x) = 0)
    (x) (hx : x ∈ lens) (s t : ℂ) :
    p (hues L x + s • moments L t) = 0 := by
  refine unlock (fun z u => p (hues L z + s • moments L u))
    (fun z => ?_) (fun b hb => ?_) ?_ x hx t
  · refine hp.deg (fun i => ?_)
    change ∃ d, DegreeLE d (fun u => hues L z i + s * (u ^ i.val / _))
    simp only [div_eq_mul_inv]
    exact ⟨_, DegreeLE.add (.const _) (.mul (d:=0) (.const _) (.mul (e:=0)
      (.pow .id _) (.const _)))⟩
  · exact hp.diff (fun i => ((hues_diff hb (Complex.exp_ne_zero b) i).comp _
      Complex.differentiableAt_exp).add ((differentiableAt_const _).mul
        ((differentiableAt_id.pow _).div_const _)))
  · filter_upwards [lens_nhds] with z hz
    exact right_move hp h z hz s

lemma ff {p : (Fin L → ℂ) → ℂ} (hp : PP p)
    (h : ∀ x ∈ lens, p (hues L x) = 0) (b) : p b = 0 := by
  let t (i : Fin L) := (i.val : ℂ)
  have surj : Function.Surjective (Matrix.vandermonde t).transpose.mulVec := by
    rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      Matrix.det_transpose, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    intro i j e
    ext
    simpa [t] using e
  let vec := b - hues L mid
  obtain ⟨a,ea⟩ := surj (fun i => vec i * i.val.factorial)
  let shift (s : Finset (Fin L)) := ∑ j ∈ s, a j • moments L (t j)
  have step (s : Finset (Fin L)) :
      ∀ x ∈ lens, p (hues L x + shift s) = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa [shift]
    | @insert j s hj ih =>
      intro x hx
      unfold shift
      rw [Finset.sum_insert hj, ← add_assoc]
      exact move (p := fun y => p (y + shift s))
        (hp.comp (fun _ => PP.add (.X _) (.c _))) ih x hx (a j) (t j)
  have e : shift .univ = vec := by
    funext i
    rw [← mul_div_cancel_right₀ (vec i)
      (show (i.val.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero _), ← congrFun ea i]
    simp [shift, Matrix.mulVec, dotProduct, Finset.sum_div,
      Matrix.vandermonde_apply, moments, moment, mul_div_assoc', mul_comm]
  simpa [e,vec] using step .univ mid lens_mid

/-- Plain-branch data. -/
abbrev Box (L : ℕ) := Option (Fin L)

def pack (u : ℂ) (v : Fin L → ℂ) : Box L → ℂ
  | none => u
  | some i => v i

def panel (L : ℕ) (x : ℂ) := pack (Complex.log x) (hues L x)

lemma panel_diff {x} (hx : x ∈ lens) (i : Box L) :
    DifferentiableAt ℂ (fun z => panel L z i) x := by
  cases i
  · exact (Complex.hasDerivAt_log (slit hx.1)).differentiableAt
  · exact hues_diff (mem_ball_zero_iff.mp hx.2) (nx hx.1) _

/-- Algebraic independence on a germ. -/
lemma panel_free {p : (Box L → ℂ) → ℂ} (hp : PP p)
    (h : ∀ᶠ x in 𝓝 mid, p (panel L x) = 0)
    (b) : p b = 0 := by
  rw [show b = pack (b none) (fun i => b (some i)) by funext i; cases i <;> rfl]
  refine ff (p := fun w => p (pack _ w))
    (hp.comp ?_) (fun x hx => ?_) _
  · rintro (_|_)
    · exact .c _
    · exact .X _
  · refine unlock (fun z u => p (pack u (hues L z))) (fun z => ?_) (fun t ht => ?_) h x hx _
    · refine hp.deg ?_
      rintro (_|_)
      · exact ⟨1,.id⟩
      · exact ⟨0,.const _⟩
    · refine hp.diff ?_
      rintro (_|_)
      · exact differentiableAt_id
      · exact (hues_diff ht (Complex.exp_ne_zero t) _).comp _ Complex.differentiableAt_exp

end OAI.NumberTheory.Transcendence.PeriodRelations.TateSpan.FrameInterpolation

end
end
