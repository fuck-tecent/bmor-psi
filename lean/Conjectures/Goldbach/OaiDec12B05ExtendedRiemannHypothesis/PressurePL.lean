import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finsupp.Interval
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Layercake
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceView

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/PL/Pair.lean -/
section

/- # Sites with intercepts

`Pair` is also an affine functional on the momentum plane:
`p P = ⟪p.site, P⟫ + p.b`. -/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

structure Pair where
  /- Position in the plane. -/
  site : Plane
  /- Intercept. -/
  b : ℝ

namespace Pair

theorem ext {p q : Pair} (h : p.site = q.site) (g : p.b = q.b) : p = q := by
  cases p
  cases q
  congr

def toProd : Pair ≃ Plane × ℝ where
  toFun p := (p.site, p.b)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : NormedAddCommGroup Pair := toProd.normedAddCommGroup
instance : NormedSpace ℝ Pair := toProd.addEquiv.normedSpace ℝ

/- Product coordinates as a linear isometry (max norm). -/
def prodIso : Pair ≃ₗᵢ[ℝ] Plane × ℝ where
  toLinearEquiv := toProd.addEquiv.linearEquiv ℝ
  norm_map' _ := rfl

instance : FiniteDimensional ℝ Pair :=
  prodIso.symm.toLinearEquiv.finiteDimensional

@[simp] lemma prodIso_apply (p : Pair) : prodIso p = (p.site, p.b) := rfl
@[simp] lemma prodIso_symm_apply (x) : prodIso.symm x = ⟨x.1,x.2⟩ := rfl

variable (p q : Pair) (r : ℝ) (P : Plane)

@[simp] lemma zero_site : (0 : Pair).site = 0 := rfl
@[simp] lemma zero_b : (0 : Pair).b = 0 := rfl
@[simp] lemma add_site : (p + q).site = p.site + q.site := rfl
@[simp] lemma add_b : (p + q).b = p.b + q.b := rfl
@[simp] lemma neg_site : (-p).site = -p.site := rfl
@[simp] lemma neg_b : (-p).b = -p.b := rfl
@[simp] lemma sub_site : (p - q).site = p.site - q.site := rfl
@[simp] lemma sub_b : (p - q).b = p.b - q.b := rfl
@[simp] lemma smul_site : (r • p).site = r • p.site := rfl
@[simp] lemma smul_b : (r • p).b = r • p.b := rfl

section
variable {X : Type*} [TopologicalSpace X]

lemma continuous_site {f : X → Pair} (hf : Continuous f) :
    Continuous (fun x => (f x).site) := (prodIso.continuous.comp hf).fst

lemma continuous_b {f : X → Pair} (hf : Continuous f) :
    Continuous (fun x => (f x).b) := (prodIso.continuous.comp hf).snd

lemma continuous_mk {f : X → Plane} {g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => Pair.mk (f x) (g x)) :=
  prodIso.symm.continuous.comp (hf.prodMk hg)

end

/- Affine evaluation. -/
def eval (p : Pair) (P : Plane) : ℝ := ⟪p.site, P⟫ + p.b
instance : CoeFun Pair (fun _ => Plane → ℝ) := ⟨eval⟩

lemma apply_def : p P = ⟪p.site, P⟫ + p.b := rfl

@[simp] lemma mk_apply (x : Plane) (b : ℝ) (P : Plane) :
    Pair.mk x b P = ⟪x, P⟫ + b := rfl

@[simp] lemma apply_zero : p 0 = p.b := by simp [apply_def]
@[simp] lemma zero_apply : (0 : Pair) P = 0 := by simp [apply_def]

@[simp] lemma add_apply : (p + q) P = p P + q P := by
  simp only [apply_def, add_site, add_b, inner_add_left]
  ring

@[simp] lemma neg_apply : (-p) P = -p P := by
  simp only [apply_def, neg_site, neg_b, inner_neg_left]
  ring

@[simp] lemma sub_apply : (p - q) P = p P - q P := by simp [sub_eq_add_neg]

@[simp] lemma smul_apply : (r • p) P = r * p P := by
  simp [apply_def, real_inner_smul_left, mul_add]

lemma continuous_apply {X : Type*} [TopologicalSpace X]
    {f : X → Pair} {g : X → Plane} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x (g x)) := by
  simp_rw [apply_def]
  exact ((continuous_site hf).inner hg).add (continuous_b hf)

/- Linear eval at a fixed momentum. -/
def evalLinear (P : Plane) : Pair →ₗ[ℝ] ℝ where
  toFun p := p P
  map_add' _ _ := add_apply ..
  map_smul' _ _ := smul_apply ..

/- Linear map returning site. -/
def siteLinear : Pair →ₗ[ℝ] Plane where
  toFun := site
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/- Linear map returning intercept. -/
def bLinear : Pair →ₗ[ℝ] ℝ where
  toFun := b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma evalLinear_apply : evalLinear P p = p P := rfl
@[simp] lemma siteLinear_apply : siteLinear p = p.site := rfl
@[simp] lemma bLinear_apply : bLinear p = p.b := rfl

variable {ι : Type*}

@[simp] lemma sum_apply (s : Finset ι) (p : ι → Pair) (P : Plane) :
    (∑ i ∈ s, p i) P = ∑ i ∈ s, p i P := map_sum (evalLinear P) p s

@[simp] lemma sum_site (s : Finset ι) (p : ι → Pair) :
    (∑ i ∈ s, p i).site = ∑ i ∈ s, (p i).site := map_sum siteLinear p s

@[simp] lemma sum_b (s : Finset ι) (p : ι → Pair) :
    (∑ i ∈ s, p i).b = ∑ i ∈ s, (p i).b := map_sum bLinear p s

/- At scale `t > 0`, displayed profile corresponds to physical profile. -/
def rescale (p : Pair) (t : ℝ) : Pair := ⟨p.site, p.b / t⟩

@[simp] lemma rescale_site : (p.rescale r).site = p.site := rfl
@[simp] lemma rescale_b : (p.rescale r).b = p.b / r := rfl

lemma rescale_apply {t : ℝ} (ht : t ≠ 0) (P : Plane) :
    p.rescale t P = p (t • P) / t := by
  simp only [apply_def, rescale_site, rescale_b, real_inner_smul_right]
  field_simp

@[simp] lemma rescale_one : p.rescale 1 = p := by
  exact Pair.ext rfl (div_one _)

lemma rescale_rescale (s t : ℝ) :
    (p.rescale s).rescale t = p.rescale (s * t) :=
  Pair.ext rfl (div_div ..)

lemma lipschitz : LipschitzWith ‖p.site‖₊ p := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [apply_def, add_sub_add_right_eq_sub, ← inner_sub_right,
    dist_eq_norm]
  exact abs_real_inner_le_norm ..

end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/PL/Basic.lean -/
section

/- # Piecewise affine functions

`PL` functions on the momentum plane are by definition built from affine pairs by finite
lattice operations. Here we develop the basic pointwise vector lattice API on `PL`. -/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/- Generated from affine functions by max and min. -/
inductive IsPL : (Plane → ℝ) → Prop
  | pair (p : Pair) : IsPL p
  | sup {f g} : IsPL f → IsPL g → IsPL (f ⊔ g)
  | inf {f g} : IsPL f → IsPL g → IsPL (f ⊓ g)

namespace IsPL

variable {f g : Plane → ℝ}

lemma zero : IsPL 0 := by
  convert pair 0
  ext; simp

lemma add (hf : IsPL f) (hg : IsPL g) : IsPL (f + g) := by
  induction hf with
  | pair p =>
    induction hg with
    | pair q =>
      convert pair (p + q)
      ext; simp
    | sup _ _ h k => rw [add_sup]; exact h.sup k
    | inf _ _ h k => rw [add_inf]; exact h.inf k
  | sup _ _ h k => rw [sup_add]; exact h.sup k
  | inf _ _ h k => rw [inf_add]; exact h.inf k

lemma neg (hf : IsPL f) : IsPL (-f) := by
  induction hf with
  | pair p =>
    convert pair (-p)
    ext; simp
  | sup _ _ h k => rw [neg_sup]; exact h.inf k
  | inf _ _ h k => rw [neg_inf]; exact h.sup k

lemma smul_nonneg (hf : IsPL f) {c : ℝ} (hc : 0 ≤ c) : IsPL (c • f) := by
  induction hf with
  | pair p =>
    convert pair (c • p)
    ext; simp
  | sup _ _ h k =>
    convert h.sup k
    ext; exact mul_max_of_nonneg _ _ hc
  | inf _ _ h k =>
    convert h.inf k
    ext; exact mul_min_of_nonneg _ _ hc

lemma smul (hf : IsPL f) (c : ℝ) : IsPL (c • f) := by
  rcases le_total 0 c with h | h
  · exact hf.smul_nonneg h
  · simpa using (hf.smul_nonneg (neg_nonneg.mpr h)).neg

lemma sub (hf : IsPL f) (hg : IsPL g) : IsPL (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma exists_lipschitz (hf : IsPL f) : ∃ K, LipschitzWith K f := by
  induction hf with
  | pair p => exact ⟨_, p.lipschitz⟩
  | sup _ _ h k => exact ⟨_, h.choose_spec.max k.choose_spec⟩
  | inf _ _ h k => exact ⟨_, h.choose_spec.min k.choose_spec⟩

end IsPL

/- The vector lattice of piecewise affine functions on the momentum plane. -/
structure PL where
  toFun : Plane → ℝ
  prop : IsPL toFun

instance : FunLike PL Plane ℝ where
  coe := PL.toFun
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

/- A pair as a PL function. -/
def Pair.pl (p : Pair) : PL := ⟨p, .pair p⟩

@[simp] lemma Pair.pl_apply (p : Pair) (P : Plane) : p.pl P = p P := rfl

namespace PL
variable (f g : PL) (c : ℝ) (P : Plane)

lemma ext {f g : PL} (h : ∀ P, f P = g P) : f = g := DFunLike.ext _ _ h

@[simp] lemma mk_apply (g : Plane → ℝ) (h) (P) : PL.mk g h P = g P := rfl

lemma isPL : IsPL f := f.prop

instance : Zero PL := ⟨⟨0, .zero⟩⟩
instance : Add PL := ⟨fun f g => ⟨_, f.isPL.add g.isPL⟩⟩
instance : Neg PL := ⟨fun f => ⟨_, f.isPL.neg⟩⟩
instance : Sub PL := ⟨fun f g => ⟨_, f.isPL.sub g.isPL⟩⟩
instance : SMul ℝ PL := ⟨fun c f => ⟨_, f.isPL.smul c⟩⟩
instance : SMul ℕ PL :=
  ⟨fun n f => ⟨n • ⇑f, by simpa only [Nat.cast_smul_eq_nsmul] using f.isPL.smul n⟩⟩
instance : SMul ℤ PL :=
  ⟨fun n f => ⟨n • ⇑f, by simpa only [Int.cast_smul_eq_zsmul] using f.isPL.smul n⟩⟩

instance : AddCommGroup PL :=
  DFunLike.coe_injective.addCommGroup DFunLike.coe rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ PL :=
  Function.Injective.module ℝ
    (⟨⟨DFunLike.coe, rfl⟩, fun _ _ => rfl⟩ : PL →+ (Plane → ℝ))
    DFunLike.coe_injective (fun _ _ => rfl)

instance : Max PL := ⟨fun f g => ⟨_, f.isPL.sup g.isPL⟩⟩
instance : Min PL := ⟨fun f g => ⟨_, f.isPL.inf g.isPL⟩⟩
instance : LE PL := ⟨fun f g => ∀ P, f P ≤ g P⟩
instance : LT PL := ⟨fun f g => ⇑f < ⇑g⟩

instance : DistribLattice PL :=
  DFunLike.coe_injective.distribLattice DFunLike.coe Iff.rfl Iff.rfl
    (fun _ _ => rfl) (fun _ _ => rfl)

lemma le_def : f ≤ g ↔ ∀ P, f P ≤ g P := Iff.rfl

@[simp] lemma zero_apply : (0 : PL) P = 0 := rfl
@[simp] lemma add_apply : (f + g) P = f P + g P := rfl
@[simp] lemma neg_apply : (-f) P = -f P := rfl
@[simp] lemma sub_apply : (f - g) P = f P - g P := rfl
@[simp] lemma smul_apply : (c • f) P = c * f P := rfl
@[simp] lemma nsmul_apply (n : ℕ) : (n • f) P = n • f P := rfl
@[simp] lemma zsmul_apply (n : ℤ) : (n • f) P = n • f P := rfl
@[simp] lemma sup_apply : (f ⊔ g) P = max (f P) (g P) := rfl
@[simp] lemma inf_apply : (f ⊓ g) P = min (f P) (g P) := rfl

instance : IsOrderedAddMonoid PL := { add_le_add_left _ _ h c P := add_le_add_left (h P) (c P) }

instance : IsOrderedModule ℝ PL where
  smul_le_smul_of_nonneg_left _ ha _ _ h P := mul_le_mul_of_nonneg_left (h P) ha
  smul_le_smul_of_nonneg_right _ hf _ _ h P := mul_le_mul_of_nonneg_right h (hf P)

/- Linear evaluation. -/
def evalLinear (P : Plane) : PL →ₗ[ℝ] ℝ where
  toFun f := f P
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/- Evaluation as a lattice homomorphism. -/
def evalLat (P : Plane) : LatticeHom PL ℝ where
  toFun f := f P
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

@[simp] lemma evalLinear_apply : evalLinear P f = f P := rfl
@[simp] lemma evalLat_apply : evalLat P f = f P := rfl

section
variable {ι : Type*}

@[simp] lemma sum_apply (s : Finset ι) (f : ι → PL) (P : Plane) :
    (∑ i ∈ s, f i) P = ∑ i ∈ s, f i P := map_sum (evalLinear P) f s

@[simp] lemma sup'_apply (s : Finset ι) (hs : s.Nonempty) (f : ι → PL) (P : Plane) :
    s.sup' hs f P = s.sup' hs (fun i => f i P) := map_finset_sup' (evalLat P) hs f

@[simp] lemma inf'_apply (s : Finset ι) (hs : s.Nonempty) (f : ι → PL) (P : Plane) :
    s.inf' hs f P = s.inf' hs (fun i => f i P) := map_finset_inf' (evalLat P) hs f

end

/- Constant profile. -/
def const (c : ℝ) : PL := ⟨fun _ => c, by
  convert IsPL.pair ⟨0, c⟩ using 1
  ext; simp⟩

@[simp] lemma const_apply : const c P = c := rfl
@[simp] lemma const_zero : const 0 = 0 := rfl

lemma exists_lipschitz : ∃ K, LipschitzWith K f := f.isPL.exists_lipschitz

lemma continuous : Continuous f := f.exists_lipschitz.choose_spec.continuous

instance : ContinuousMapClass PL Plane ℝ where
  map_continuous := continuous

/- Lattice induction for PL functions. -/

lemma induction {motive : PL → Prop} (f : PL)
    (pair : ∀ p : Pair, motive p.pl)
    (sup : ∀ f g, motive f → motive g → motive (f ⊔ g))
    (inf : ∀ f g, motive f → motive g → motive (f ⊓ g)) : motive f := by
  rcases f with ⟨f, h⟩
  induction h with
  | pair p => exact pair p
  | sup _ _ h k => exact sup _ _ h k
  | inf _ _ h k => exact inf _ _ h k

/- Precompose by a scalar map. -/
def preScale (f : PL) (t : ℝ) : PL := ⟨fun P => f (t • P), by
  induction f using PL.induction with
  | pair p =>
    convert IsPL.pair ⟨t • p.site, p.b⟩ using 1
    ext; simp [Pair.apply_def, real_inner_smul_right, real_inner_smul_left]
  | sup _ _ h k => exact h.sup k
  | inf _ _ h k => exact h.inf k⟩

@[simp] lemma preScale_apply : f.preScale c P = f (c • P) := rfl

/- Change displayed to physical profile at scale `t > 0`. -/
def rescale (f : PL) (t : ℝ) : PL := t⁻¹ • f.preScale t

@[simp] lemma rescale_apply : f.rescale c P = f (c • P) / c :=
  (div_eq_inv_mul ..).symm

@[simp] lemma rescale_one : f.rescale 1 = f := by refine PL.ext fun _ => ?_; simp

lemma rescale_rescale (s t : ℝ) : (f.rescale s).rescale t = f.rescale (s * t) := by
  refine PL.ext fun _ => ?_
  simp only [rescale_apply, smul_smul, div_div]

lemma rescale_mono (hc : 0 ≤ c) : Monotone (fun f : PL => f.rescale c) := by
  intro f g h P
  simp only [rescale_apply]
  exact div_le_div_of_nonneg_right (h _) hc

/- Convex PL: represented by a finite maximum of pairs. -/
def Cvx (f : PL) : Prop :=
  ∃ (s : Finset Pair) (hs : s.Nonempty), f = s.sup' hs Pair.pl

/- Homogeneous of degree 1 under scaling by nonnegative reals. -/
def Homog (f : PL) : Prop :=
  ∀ (a : ℝ), 0 ≤ a → ∀ P, f (a • P) = a * f P

/- Infimal convolution `f * g` bounded below at zero. -/
def FiniteConv (f g : PL) : Prop :=
  ∃ M, ∀ P, M ≤ f P + g (-P)

instance : Inhabited PL := ⟨0⟩

/- Infimal convolution (to be used only when `FiniteConv` holds). -/
def convolution (f g : PL) : PL :=
  Classical.epsilon fun h =>
    (∀ P Q, h (P + Q) ≤ f P + g Q) ∧
    (∀ X, ∃ P Q, P + Q = X ∧ h X = f P + g Q)

end PL

namespace Pair
variable (p q : Pair) (r : ℝ)

lemma cvx : p.pl.Cvx :=
  ⟨{p}, Finset.singleton_nonempty _, by simp⟩

lemma homog (h : p.b = 0) : p.pl.Homog := by
  intro a _ P
  simp [apply_def, h, real_inner_smul_right]

@[simp] lemma pl_zero : (0 : Pair).pl = 0 := by refine PL.ext fun _ => ?_; simp
lemma pl_add : (p + q).pl = p.pl + q.pl := by refine PL.ext fun _ => ?_; simp
lemma pl_neg : (-p).pl = -p.pl := by refine PL.ext fun _ => ?_; simp
lemma pl_sub : (p - q).pl = p.pl - q.pl := by refine PL.ext fun _ => ?_; simp
lemma pl_smul : (r • p).pl = r • p.pl := by refine PL.ext fun _ => ?_; simp

lemma pl_rescale {r : ℝ} (hr : r ≠ 0) : (p.rescale r).pl = p.pl.rescale r := by
  refine PL.ext fun _ => ?_; simp [rescale_apply p hr]

end Pair

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Signal.lean -/
section

/- # Signals

Signals in a Bose system: a polynomial for each label. A few pointwise algebra maps
used throughout ERH Chapters on pressure and its applications. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/- Signals over the coefficient ring `R`, indexed by labels `L`, in row variables `X`. -/
abbrev Signal (R L X : Type) [CommRing R] := L → MvPolynomial X R

namespace Signal

variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]

/- Include ordinary signals (functions on labels) as signals. -/
def C : (L → R) →ₐ[R] Signal R L X :=
  AlgHom.pi fun l =>
    (Algebra.ofId R (MvPolynomial X R)).comp (Pi.evalAlgHom R _ l)

theorem C_apply (f : L → R) (l : L) :
    C (X := X) f l = MvPolynomial.C (f l) := rfl

/- A row variable as a signal. -/
def var (x : X) : Signal R L X := fun _ => MvPolynomial.X x

theorem var_apply (x : X) (l : L) :
    var (R := R) x l = MvPolynomial.X x := rfl

/- Rename row variables. -/
def rename (f : X → Y) : Signal R L X →ₐ[R] Signal R L Y :=
  AlgHom.pi fun l => (MvPolynomial.rename f).comp (Pi.evalAlgHom R _ l)

theorem rename_apply (f : X → Y) (z : Signal R L X) (l : L) :
    rename f z l = MvPolynomial.rename f (z l) := rfl

/- Change the coefficient ring. -/
def map (f : R →+* S) : Signal R L X →+* Signal S L X :=
  RingHom.pi fun l => (MvPolynomial.map f).comp (Pi.evalRingHom _ l)

theorem map_apply (f : R →+* S) (z : Signal R L X) (l : L) :
    map f z l = MvPolynomial.map f (z l) := rfl

/- Pull back on labels. -/
def comap (f : L' → L) : Signal R L X →ₐ[R] Signal R L' X :=
  AlgHom.pi fun l => Pi.evalAlgHom R _ (f l)

theorem comap_apply (f : L' → L) (z : Signal R L X) (l : L') :
    comap f z l = z (f l) := rfl

@[simp]
theorem rename_id (z : Signal R L X) : rename id z = z := by
  funext l
  simp [rename_apply]

theorem rename_rename (f : X → Y) (g : Y → Z) (z : Signal R L X) :
    rename g (rename f z) = rename (g ∘ f) z :=
  funext fun _ => MvPolynomial.rename_rename _ _ _

theorem map_rename (f : X → Y) (g : R →+* S) (z : Signal R L X) :
    map g (rename f z) = rename f (map g z) :=
  funext fun _ => MvPolynomial.map_rename _ _ _

theorem comap_rename (f : X → Y) (g : L' → L) (z : Signal R L X) :
    comap g (rename f z) = rename f (comap g z) := rfl

@[simp]
theorem rename_C (f : X → Y) (z : L → R) : rename f (C z) = C z :=
  funext fun _ => MvPolynomial.rename_C _ _

@[simp]
theorem rename_var (f : X → Y) (x : X) :
    rename (R := R) (L := L) f (var x) = var (f x) :=
  funext fun _ => MvPolynomial.rename_X _ _

@[simp]
theorem map_C (f : R →+* S) (z : L → R) : map (X := X) f (C z) = C (f ∘ z) :=
  funext fun _ => MvPolynomial.map_C _ _

@[simp]
theorem map_var (f : R →+* S) (x : X) : map (L := L) f (var x) = var x :=
  funext fun _ => MvPolynomial.map_X _ _

@[simp]
theorem comap_C (f : L' → L) (z : L → R) : comap (X := X) f (C z) = C (z ∘ f) := rfl

@[simp]
theorem comap_var (f : L' → L) (x : X) : comap (R := R) f (var x) = var x := rfl

/- A linear combination, with constant coefficients. -/
def lin {ι : Type} [Fintype ι] (a : ι → R) (z : ι → Signal R L X) : Signal R L X :=
  ∑ i, a i • z i

@[simp]
theorem rename_lin {ι : Type} [Fintype ι] (f : X → Y)
    (a : ι → R) (z : ι → Signal R L X) :
    rename f (lin a z) = lin a (fun i => rename f (z i)) := by
  simp [lin]

end Signal

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Weight.lean -/
section

/- # Weights

Weights used with Bose systems: one power series for each label. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/- Weights used with a Bose system with labels `L`, over coefficient ring `R`,
in row variables `X`. -/
abbrev BoseWeight (R L X : Type) [CommRing R] := L → MvPowerSeries X R

namespace BoseWeight

variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]

/- Rename row variables. -/
def rename [Finite X] (f : X → Y) : BoseWeight R L X →ₐ[R] BoseWeight R L Y :=
  AlgHom.pi fun l => (MvPowerSeries.rename f).comp (Pi.evalAlgHom R _ l)

theorem rename_apply [Finite X] (f : X → Y) (z : BoseWeight R L X) (l : L) :
    rename f z l = MvPowerSeries.rename f (z l) := rfl

/- Change the coefficient ring. -/
def map (f : R →+* S) : BoseWeight R L X →+* BoseWeight S L X :=
  RingHom.pi fun l => (MvPowerSeries.map f).comp (Pi.evalRingHom _ l)

theorem map_apply (f : R →+* S) (z : BoseWeight R L X) (l : L) :
    map f z l = MvPowerSeries.map f (z l) := rfl

/- Pull back on labels. -/
def comap (f : L' → L) : BoseWeight R L X →ₐ[R] BoseWeight R L' X :=
  AlgHom.pi fun l => Pi.evalAlgHom R _ (f l)

theorem comap_apply (f : L' → L) (z : BoseWeight R L X) (l : L') :
    comap f z l = z (f l) := rfl

@[simp]
theorem rename_id [Finite X] (z : BoseWeight R L X) : rename id z = z := by
  funext l
  simp [rename_apply]

theorem rename_rename [Finite X] [Finite Y] (f : X → Y) (g : Y → Z) (z : BoseWeight R L X) :
    rename g (rename f z) = rename (g ∘ f) z :=
  funext fun _ => MvPowerSeries.rename_rename _ _ _

theorem map_rename [Finite X] (f : X → Y) (g : R →+* S) (z : BoseWeight R L X) :
    map g (rename f z) = rename f (map g z) :=
  funext fun _ => (MvPowerSeries.rename_map _ _ _).symm

theorem comap_rename [Finite X] (f : X → Y) (g : L' → L) (z : BoseWeight R L X) :
    comap g (rename f z) = rename f (comap g z) := rfl

/- Product weight for systems with independent labels and rows. -/
def prod [Finite X] [Finite Y] (w : BoseWeight R L X) (u : BoseWeight R L' Y) :
    BoseWeight R (L × L') (X ⊕ Y) :=
  comap Prod.fst (rename Sum.inl w) * comap Prod.snd (rename Sum.inr u)

@[simp]
theorem prod_one_one [Finite X] [Finite Y] :
    prod (R := R) (L := L) (L' := L') (X := X) (Y := Y) 1 1 = 1 := by
  simp [prod]

end BoseWeight

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Pricing.lean -/
section

/- # Prices to evaluate pressures

Packages a coefficient ring map with unit-ball image with an ordinary plane price. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/- Data to evaluate the pressure of Bose systems with coefficients in `R` (and weights
over the possibly larger field `K`). The integral-map condition is needed so tap-rule
operations remain valid when the price charges for scalars. -/
structure Pricing (R K : Type) [CommRing R] [Field K] where
  v : AbsoluteValue K ℝ
  price : PlanePrice v
  map : R →+* K
  integral (r : R) : v (map r) ≤ 1

variable {R K : Type} [CommRing R] [Field K]

/- Evaluate pressure with coefficients already in a field, using a cold price. -/
def ColdPrice.pricing (P : ColdPrice K) : Pricing K K where
  v := trivAV K
  price := P.toPrice
  map := .id K
  integral r := by
    classical
    change (if r = 0 then 0 else (1 : ℝ)) ≤ 1
    split <;> simp

/- Change coefficient ring. -/
def Pricing.comp {R' : Type} [CommRing R'] (P : Pricing R K) (f : R' →+* R) : Pricing R' K where
  v := P.v
  price := P.price
  map := P.map.comp f
  integral r := P.integral (f r)

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Defs.lean -/
section

section

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/- A Bose system. It specifies a centered label view, rows (for coefficient
extraction), and taps requesting powers of specified polynomials. -/
structure Bose (R L X : Type) [CommRing R] where
  /- Classical data. Always implicitly centered as well, with full label held at
  the origin regardless of whether `label` itself records this. -/
  label : View Plane L
  /- Row locations. -/
  row : X → Pair
  /- Tap index. -/
  I : Type
  [fin : Finite I]
  /- Tap locations. -/
  loc : I → Pair
  /- Tap contents. -/
  tap : I → Signal R L X

instance instBoseFin :
    ∀ {R L X : Type} [inst : CommRing R] (self : Bose R L X), Finite self.I :=
  @Bose.fin

namespace Bose

variable {R S L L' X Y : Type} [CommRing R] [CommRing S]

/- ## Taps and reads -/

/- Tap rules: `T.Taps z a` says that a tap of signal `z` at pair `a` is
available by finitely many such rules. -/
inductive Taps (T : Bose R L X) : Signal R L X → Pair → Prop
  | tap (i : T.I) : Taps T (T.tap i) (T.loc i)
  | row (x : X) : Taps T (Signal.var x) (T.row x)
  | has {z : L → R} {s : Plane} (h : T.label.center.Has s z) :
      Taps T (Signal.C z) ⟨s, 0⟩
  | zero (a : Pair) : Taps T 0 a
  | add {x y : Signal R L X} {a : Pair}
      (hx : Taps T x a) (hy : Taps T y a) : Taps T (x + y) a
  | mul {x y : Signal R L X} {s : Plane} {a b : ℝ}
      (hx : Taps T x ⟨s, a⟩) (hy : Taps T y ⟨s, b⟩) : Taps T (x * y) ⟨s, a + b⟩
  | convex {z : Signal R L X} {a b : Pair}
      (ha : Taps T z a) (hb : Taps T z b) {u v : ℝ}
      (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : u + v = 1) :
      Taps T z (u • a + v • b)
  | lower {z : Signal R L X} {s : Plane} {a b : ℝ}
      (ha : Taps T z ⟨s, a⟩) (h : b ≤ a) : Taps T z ⟨s, b⟩

inductive Read (T : Bose R L X) : Signal R L X → PL → Prop
  | tap {z : Signal R L X} {a : Pair} (h : T.Taps z a) : Read T z a.pl
  | add {x y : Signal R L X} {f g : PL} (hx : Read T x f) (hy : Read T y g) :
      Read T (x + y) (f ⊓ g)
  | sup {z : Signal R L X} {f g : PL} (hf : Read T z f) (hg : Read T z g) :
      Read T z (f ⊔ g)
  | mono {z : Signal R L X} {f g : PL} (hf : Read T z f) (h : g ≤ f) :
      Read T z g

def Tapped (T : Bose R L X) (z : Signal R L X) (f : PL) : Prop :=
  f.Cvx ∧ ∀ a : Pair, a.pl ≤ f → T.Taps z a

/- Embedding of systems, preserving all available taps and reads; `T` is the
weaker one. Renames rows by `f`. -/
structure Embeds (T : Bose R L X) (U : Bose R L Y) (f : X → Y) : Prop where
  inj : Function.Injective f
  label : T.label.center ≤ U.label.center
  row (x : X) : U.row (f x) = T.row x
  tap (i : T.I) : U.Taps (Signal.rename f (T.tap i)) (T.loc i)

/- ## Operations -/

abbrev empty (R : Type) [CommRing R] (V : View Plane L) : Bose R L Empty where
  label := V
  row := Empty.elim
  I := Empty
  loc := Empty.elim
  tap := Empty.elim

/- Add some taps. -/
abbrev addTaps (T : Bose R L X) {J : Type} [Finite J] (a : J → Pair) (z : J → Signal R L X) :
    Bose R L X where
  label := T.label
  row := T.row
  I := T.I ⊕ J
  loc := Sum.elim T.loc a
  tap := Sum.elim T.tap z

/- Add one tap. -/
abbrev addTap (T : Bose R L X) (a : Pair) (z : Signal R L X) : Bose R L X :=
  T.addTaps (fun _ : Unit => a) (fun _ => z)

/- Add fresh rows. -/
abbrev addRows (T : Bose R L X) (r : Y → Pair) : Bose R L (X ⊕ Y) where
  label := T.label
  row := Sum.elim T.row r
  I := T.I
  loc := T.loc
  tap i := Signal.rename Sum.inl (T.tap i)

/- Change the coefficient ring. -/
abbrev map (T : Bose R L X) (f : R →+* S) : Bose S L X where
  label := T.label
  row := T.row
  I := T.I
  loc := T.loc
  tap i := Signal.map f (T.tap i)

/- Pull back on labels. -/
abbrev comap (T : Bose R L X) (f : L' → L) : Bose R L' X where
  label := T.label.comap f
  row := T.row
  I := T.I
  loc := T.loc
  tap i := Signal.comap f (T.tap i)

/- Change the classical data. -/
def setLabel (T : Bose R L X) (V : View Plane L) : Bose R L X :=
  { T with label := V }

/- Product of independent systems. -/
abbrev prod (T : Bose R L X) (U : Bose R L' Y) : Bose R (L × L') (X ⊕ Y) where
  label := T.label.prod U.label
  row := Sum.elim T.row U.row
  I := T.I ⊕ U.I
  loc := Sum.elim T.loc U.loc
  tap := Sum.elim
    (fun i => Signal.comap Prod.fst (Signal.rename Sum.inl (T.tap i)))
    (fun i => Signal.comap Prod.snd (Signal.rename Sum.inr (U.tap i)))

/- Change row and tap locations. -/
abbrev place (T : Bose R L X) (r : X → Pair) (a : T.I → Pair) : Bose R L X :=
  { T with row := r, loc := a }

/- Linear model: a system consisting of rows and taps of linear forms in those rows.
No requirement here on intercepts. -/
abbrev model {I : Type} [Finite I] [Fintype X] (r : X → Pair) (a : I → Pair)
    (A : I → X → R) : Bose R Unit X where
  label := ⊥
  row := r
  I := I
  loc := a
  tap i := Signal.lin (A i) Signal.var

end Bose

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Word.lean -/
section

/- # Words for graded sectors

We encode the finitely many infinite legs by two Finsupps (row and tap powers).
Words are copy-wise degree indices at fixed total; thus finite despite the
infinite legs. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

/- Degree tuple. The split into two blocks is convenient in applications (row and tap
powers). -/
abbrev Deg (X I : Type*) := (X →₀ ℕ) × (I →₀ ℕ)

/- Degree words in `n` copies with total `d`. -/
structure Word (n : ℕ) {D : Type*} [AddCommMonoid D] (d : D) where
  val : Fin n → D
  sum_eq : ∑ i, val i = d

namespace Word

variable {n : ℕ} {D : Type*} [AddCommMonoid D] {d : D}

@[simp] theorem sum_val (a : Word n d) : ∑ i, a.val i = d := a.sum_eq

instance : CoeFun (Word n d) (fun _ => Fin n → D) := ⟨Word.val⟩

theorem ext {a b : Word n d} (h : ∀ i, a i = b i) : a = b := by
  cases a
  cases b
  congr
  exact funext h

theorem le [PartialOrder D] [CanonicallyOrderedAdd D] (a : Word n d) (i : Fin n) :
    a i ≤ d :=
  (Finset.single_le_sum (fun j _ => (zero_le : 0 ≤ a j)) (Finset.mem_univ i)).trans_eq a.sum_eq

private theorem finite [PartialOrder D] [CanonicallyOrderedAdd D] [LocallyFiniteOrderBot D] :
    Finite (Word n d) :=
  .of_injective (fun a i => (⟨a i, a.le i⟩ : Set.Iic d)) <|
    fun _ _ h => ext (fun i => congrArg Subtype.val (congrFun h i))

instance {d : ℕ} : Finite (Word n d) := finite

instance {X I : Type*} {d : Deg X I} : Finite (Word n d) := by
  classical
  exact finite

/- Word on a product tuple resolved into its two blocks. -/
def prodEquiv {D' : Type*} [AddCommMonoid D'] (n : ℕ) (d : D × D') :
    Word n d ≃ (Word n d.1 × Word n d.2) where
  toFun a :=
    (⟨fun i => (a i).1, by rw [← Prod.fst_sum, sum_eq]⟩,
     ⟨fun i => (a i).2, by rw [← Prod.snd_sum, sum_eq]⟩)
  invFun p :=
    ⟨fun i => (p.1 i, p.2 i), Prod.ext
      (by rw [Prod.fst_sum]; exact sum_eq _)
      (by rw [Prod.snd_sum]; exact sum_eq _)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/- Word on a Finsupp resolved into one word per axis. -/
def axesEquiv {I : Type*} [Finite I] (n : ℕ) (d : I →₀ D) :
    Word n d ≃ ((j : I) → Word n (d j)) where
  toFun a j := ⟨fun i => a i j, by rw [← Finsupp.finsetSum_apply, sum_eq]⟩
  invFun p :=
    ⟨fun i => Finsupp.equivFunOnFinite.symm (fun j => p j i), Finsupp.ext fun j =>
      by simp [Finsupp.finsetSum_apply]⟩
  left_inv a := ext fun i => by simp
  right_inv p := by ext; simp

end Word
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Defs.lean -/
section

/- # Sectors and pressure
## Definitions

Graded arrays are placed tensors with two blocks of infinite *degree* legs, each
indexed by `ℕ`, carrying additive degree scores. Their ordinary legs use a centered
label system, matching the application to Bose systems.

*Sectors* are finite tensors with fixed degree totals across any number of copies.
Pressure is the supremum of sector rates over **all** finite powers and sectors;
we use unmarked arrays only. (In the tag argument a scalar can be used in place
of a formal marker.)

Follows ERH §8. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor Graded

/- A graded array. Parameters:
* `K` the coefficient type.
* `L` indexes the classical labels in a centered label tensor. `label` gives the
  view; full knowledge at 0 is implicit, i.e. added automatically in `sectorView`.
* `X` and `I` index the degree legs (row legs and tap legs respectively).
* Labels and leg types `L, X, I` should be finite.

`coeff l d` is the entry at label `l` and degree tuple `d`. In interpreting as a
placed tensor, ordinary leg combinations incompatible with any label have entries
equal to zero. -/

structure Graded (K L X I : Type) where
  label : View Plane L
  row : X → Plane
  tap : I → Plane
  score : Deg X I →+ ℝ
  coeff : L → Deg X I → K

namespace Graded

theorem ext {K L X I : Type} {a b : Graded K L X I}
    (hl : a.label = b.label) (hr : a.row = b.row) (ht : a.tap = b.tap)
    (hs : a.score = b.score) (hc : a.coeff = b.coeff) : a = b := by
  cases a
  cases b
  congr

variable {K L X I : Type} (a : Graded K L X I)

/- Sector entries at `n` labels and a degree word. -/
def sector [CommMonoid K] (n : ℕ) (d : Deg X I)
    (x : (Fin n → L) × Word n d) : K :=
  ∏ i, a.coeff (x.1 i) (x.2 i)

variable [Finite X] [Finite I]

/- Placement of the degree legs only. -/
def degreeView : View Plane (Deg X I) :=
  let place (J : Type) [Finite J] (loc : J → Plane) : View Plane (J →₀ ℕ) :=
    (View.pi (fun j => View.atom (loc j) ℕ)).comap (fun f => f)
  (place X a.row).prod (place I a.tap)

@[simp] theorem degreeView_rel (s : Plane) (d e : Deg X I) :
    a.degreeView.rel s d e ↔
      (∀ x, s = a.row x → d.1 x = e.1 x) ∧
      (∀ i, s = a.tap i → d.2 i = e.2 i) := Iff.rfl

/- Sector placement, with label leg at zero. -/
def sectorView (n : ℕ) (d : Deg X I) : View Plane ((Fin n → L) × Word n d) :=
  (a.label.center.pow n).prod ((a.degreeView.pow n).comap Word.val)

variable [Finite L] [Field K] {v : AbsoluteValue K ℝ}

/- Unscored price of a sector. -/
def cost (p : PlanePrice v) (n : ℕ) (d : Deg X I) : WithBot ℝ :=
  p.cost (a.sectorView n d) (a.sector n d)

/- Sector rate, only used when `n > 0` and sector nonzero. -/
def rate (p : PlanePrice v) (n : ℕ) (d : Deg X I) : ℝ :=
  ((a.cost p n d).unbotD 0 + a.score d) / n

/- Supremum of rates on nonzero sectors. May be infinite. -/
def pressure (p : PlanePrice v) : EReal :=
  ⨆ (n : ℕ) (_ : 0 < n) (d : Deg X I) (_ : a.sector n d ≠ 0), (a.rate p n d : EReal)

end Graded

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Press.lean -/
section

/- # Pressure of a Bose system

Coefficients, scores, and pressure (definitions). The user-facing `press` evaluates
a Bose system under a pricing, using a specified scale and optionally a formal-series
weight. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded

variable {R K L X : Type} [CommRing R] [Field K] (T : Bose R L X)

/- Score at given degrees: summed intercepts (negative on rows),
divided by scale `t` to get physical units. -/
def score (t : ℝ) : Deg X T.I →+ ℝ where
  toFun d :=
    (d.2.sum (fun i n => (n : ℝ) * (T.loc i).b) -
      d.1.sum (fun x n => (n : ℝ) * (T.row x).b)) / t
  map_zero' := by simp
  map_add' d e := by
    rw [Prod.fst_add, Prod.snd_add, Finsupp.sum_add_index', Finsupp.sum_add_index']
    · rw [← add_div]
      congr 1; abel
    all_goals simp [add_mul]

/- Product of powers requested at taps. -/
def powers (d : T.I →₀ ℕ) : Signal R L X :=
  d.prod fun i n => T.tap i ^ n

/- The underlying graded array, over the system's coefficient ring. -/
def graded (t : ℝ) (w : BoseWeight R L X) : Graded R L X T.I where
  label := T.label
  row x := (T.row x).site
  tap i := (T.loc i).site
  score := T.score t
  coeff l d := MvPowerSeries.coeff d.1 (w l * ↑(T.powers d.2 l))

/- Pressure of a Bose system at pricing `P`, scale `t` (normally positive),
and weight `w` (by default the constant 1). -/
def press [Finite L] [Finite X] (P : Pricing R K) (t : ℝ)
    (w : BoseWeight K L X := 1) : EReal :=
  ((T.map P.map).graded t w).pressure P.price

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Shift.lean -/
section

/- # Row translation

Operations on signals and weights. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X Y : Type} [CommRing R]

namespace Signal

/- Translating the `Y` block of rows by signals independent of them. -/
def shiftVar (z : Y → Signal R L X) : X ⊕ Y → Signal R L (X ⊕ Y) :=
  Sum.elim (fun x => var (.inl x)) (fun y => var (.inr y) + rename Sum.inl (z y))

/- Action of a row translation on polynomials. -/
abbrev shift (z : Y → Signal R L X) :
    Signal R L (X ⊕ Y) →ₐ[R] Signal R L (X ⊕ Y) :=
  AlgHom.pi fun l =>
    (MvPolynomial.aeval (fun i => shiftVar z i l)).comp (Pi.evalAlgHom R _ l)

end Signal

/- Apply a row translation to all taps of a system. -/
abbrev Bose.shift (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X) :
    Bose R L (X ⊕ Y) :=
  { T with tap := fun i => Signal.shift z (T.tap i) }

/- Apply a row translation to a series. We will only use this when
all the shifts have zero constant coefficient; formal substitution
then converges. -/
def BoseWeight.shift (z : Y → Signal R L X) (w : BoseWeight R L (X ⊕ Y)) :
    BoseWeight R L (X ⊕ Y) :=
  fun l => MvPowerSeries.subst
    (fun i => (↑(Signal.shiftVar z i l) : MvPowerSeries (X ⊕ Y) R)) (w l)

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Basic.lean -/
section

/- # Sector rates and optimizing over sectors -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I : Type} (a : Graded K L X I)
    {n : ℕ} {d : Deg X I}

theorem sector_apply [CommMonoid K] (z : (Fin n → L) × Word n d) :
    a.sector n d z = ∏ i, a.coeff (z.1 i) (z.2 i) := rfl

/- Scalar change for all sectors (e.g., extension or reduction). -/
theorem sector_map {K' : Type} [CommMonoid K] [CommMonoid K']
    {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (b : Graded K' L X I) (φ : F)
    (h : ∀ l d, b.coeff l d = φ (a.coeff l d))
    (z : (Fin n → L) × Word n d) :
    b.sector n d z = φ (a.sector n d z) := by
  simp only [sector_apply, h, map_prod]

variable [Finite X] [Finite I]

theorem degreeView_separates : a.degreeView.Separates := by
  intro d e h
  exact Prod.ext (Finsupp.ext fun x => (h (a.row x)).1 x rfl)
    (Finsupp.ext fun i => (h (a.tap i)).2 i rfl)

theorem sectorView_separates (n : ℕ) (d : Deg X I) :
    (a.sectorView n d).Separates := by
  intro x y h
  exact Prod.ext
    (funext fun i => ((h 0).1 i).2 rfl)
    (Word.ext fun i => a.degreeView_separates (fun s => (h s).2 i))

variable [Field K] [Finite L] {v : AbsoluteValue K ℝ}

/- Upper bound from a bound on all nonzero sectors. -/
theorem pressure_le {p : PlanePrice v} {e : EReal}
    (h : ∀ n, 0 < n → ∀ d, a.sector n d ≠ 0 → (a.rate p n d : EReal) ≤ e) :
    a.pressure p ≤ e := by
  simpa only [pressure, iSup_le_iff] using h

theorem lt_pressure_iff {p : PlanePrice v} {e : EReal} :
    e < a.pressure p ↔
    ∃ n : ℕ, 0 < n ∧ ∃ d : Deg X I, a.sector n d ≠ 0 ∧ e < a.rate p n d := by
  simp only [pressure, lt_iSup_iff, exists_prop]

theorem rate_le_pressure (p : PlanePrice v) (hn : 0 < n) (h : a.sector n d ≠ 0) :
    (a.rate p n d : EReal) ≤ a.pressure p := by
  exact le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le d (le_iSup_of_le h le_rfl)))

theorem pressure_eq_bot (p : PlanePrice v) :
    a.pressure p = ⊥ ↔ a.coeff = 0 := by
  constructor
  · intro h
    funext l d
    have hs : a.sector 1 d = 0 := by
      by_contra hne
      have := a.rate_le_pressure p (by decide) hne
      rw [h, le_bot_iff] at this
      exact EReal.coe_ne_bot _ this
    simpa [sector_apply] using congrFun hs (fun _ => l, ⟨fun _ => d, by simp⟩)
  · intro h
    apply le_bot_iff.mp
    apply pressure_le
    intro n hn d hs
    exfalso
    apply hs
    funext z
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) (by rw [h]; rfl)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Law.lean -/
section

/- # The sector calculus
## API

The heavier results are packaged in `Graded.Law` to separate proof dependencies. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {K : Type}

/- Split degrees into two independent factors. -/
def split {X I Y J : Type} : Deg (X ⊕ Y) (I ⊕ J) ≃+ Deg X I × Deg Y J :=
  (AddEquiv.prodCongr Finsupp.sumFinsuppAddEquivProdFinsupp
    Finsupp.sumFinsuppAddEquivProdFinsupp).trans (.prodProdProdComm ..)

/- Tensor product of graded arrays. -/
def prod {L X I L' Y J : Type} [Mul K] (a : Graded K L X I) (b : Graded K L' Y J) :
    Graded K (L × L') (X ⊕ Y) (I ⊕ J) where
  label := a.label.prod b.label
  row := Sum.elim a.row b.row
  tap := Sum.elim a.tap b.tap
  score := (a.score.coprod b.score).comp split.toAddMonoidHom
  coeff l d := a.coeff l.1 (split d).1 * b.coeff l.2 (split d).2

variable [Field K] {v : AbsoluteValue K ℝ}

/- API for a fixed price. -/
structure Laws (p : PlanePrice v) : Prop where
  /- Additivity under tensor products, including the extended-value cases. -/
  prod {L X I L' Y J} [Finite L] [Finite X] [Finite I] [Finite L'] [Finite Y] [Finite J]
    (a : Graded K L X I) (b : Graded K L' Y J) :
    (a.prod b).pressure p = a.pressure p + b.pressure p

  /- No degree legs: pressure is ordinary price. -/
  finite {L X I} [Finite L] [Finite X] [Finite I] [Subsingleton (Deg X I)]
      (a : Graded K L X I) (h : a.coeff ≠ 0) :
    a.pressure p = ((p.cost a.label.center (fun l => a.coeff l 0)).unbotD 0 : ℝ)

  /- Change label type and degree presentation. -/
  reindex {L X I L' Y J} [Finite L] [Finite X] [Finite I] [Finite L'] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L' Y J)
      (f : L ≃ L') (g : Deg X I ≃+ Deg Y J)
      (hl : a.label.center = b.label.center.comap f)
      (hg : a.degreeView = b.degreeView.comap g)
      (hcoeff : ∀ l d, a.coeff l d = b.coeff (f l) (g d))
      (hscore : ∀ d, a.score d = b.score (g d)) :
    a.pressure p = b.pressure p

  /- Weaken holdings. -/
  label {L X I} [Finite L] [Finite X] [Finite I]
      (a : Graded K L X I) (B : View Plane L) (h : B.center ≤ a.label.center) :
    ({ a with label := B }).pressure p ≤ a.pressure p

  /- Discard all but the low-weight face. -/
  face {L X I} [Finite L] [Finite X] [Finite I]
      (a : Graded K L X I)
      (w : Deg X I →+ ℝ) (hw : ∀ l d, a.coeff l d ≠ 0 → 0 ≤ w d) :
    ({ a with coeff := fun l d => if w d = 0 then a.coeff l d else 0 }).pressure p
      ≤ a.pressure p

  /- Diagonal maps on the degree legs of the source, and reindex target degrees.
  The valuation cost is compared on individual entries of the diagonal. -/
  diagonal {L X I Y J} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L Y J)
      (r : Deg Y J ≃+ Deg X I)
      (u : Deg X I → K)
      (hu : a.degreeView.Pure u)
      (hr : b.degreeView = a.degreeView.comap r)
      (hl : b.label.center ≤ a.label.center)
      (hcoeff : ∀ l e, b.coeff l e = a.coeff l (r e) * u (r e))
      {η : ℝ}
      (hscore : ∀ e, u (r e) ≠ 0 →
        b.score e + Real.log (v (u (r e))) ≤ a.score (r e) + η) :
    b.pressure p ≤ a.pressure p + η

  /- Coefficient kernel comparison. `U` gives a product of local matrices over
  an auxiliary ring of integral coefficients. The label is preserved.
  Only finitely many source degrees contribute for each label and target degree.
  Scores are compared for non-vanishing contributions only. -/
  kernel {L X I Y J} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L Y J)
      {R : Type} [CommSemiring R] (φ : R →+* K) (hv : ∀ x, v (φ x) ≤ 1)
      (U : L → Deg X I → Deg Y J → R)
      (hl : b.label.center ≤ a.label.center)
      (hp : (a.label.center.prod (a.degreeView.prod b.degreeView)).Pure
        (fun z => U z.1 z.2.1 z.2.2))
      (hfin : ∀ l e, (Function.support (fun d => a.coeff l d * φ (U l d e))).Finite)
      (hcoeff : ∀ l e, b.coeff l e = ∑ᶠ d, a.coeff l d * φ (U l d e))
      {η : ℝ}
      (hscore : ∀ l d e, a.coeff l d * φ (U l d e) ≠ 0 → b.score e ≤ a.score d + η) :
    b.pressure p ≤ a.pressure p + η

  /- More general kernel comparison: change labels along a local map (`f`) and
  produce an additional copy. Contributing degrees need only be finite for each
  source label, target degree and copy index. -/
  kernel_copy {L X I L' Y J} [Finite L] [Finite X] [Finite I] [Finite L'] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L' Y J)
      {R : Type} [CommSemiring R] (φ : R →+* K) (hv : ∀ x, v (φ x) ≤ 1)
      (f : L → L') (B : View Plane L')
      (hf : B.comap f ≤ a.label.center)
      {Q : Type} (s : Plane) (g : L' → Q)
      (hl : b.label.center ≤ B ⊔ View.copy s g)
      (U : L → Deg X I → Deg Y J → Q → R)
      (hp : (a.label.center.prod (a.degreeView.prod (b.degreeView.prod (View.atom s Q)))).Pure
        (fun z => U z.1 z.2.1 z.2.2.1 z.2.2.2))
      (hfin : ∀ l e j, (Function.support (fun d => a.coeff l d * φ (U l d e j))).Finite)
      (hcoeff : ∀ l' e j, (if g l' = j then b.coeff l' e else 0) =
        ∑ᶠ l : {l // f l = l'}, ∑ᶠ d, a.coeff l d * φ (U l d e j))
      {η : ℝ}
      (hscore : ∀ l d e j, a.coeff l d * φ (U l d e j) ≠ 0 → b.score e ≤ a.score d + η) :
    b.pressure p ≤ a.pressure p + η

  /- Joint convexity in placements of degree legs and in scores. -/
  convex {L X I} [Finite L] [Finite X] [Finite I]
      (a b c : Graded K L X I)
      (hc₁ : c.coeff = a.coeff)
      (hc₂ : c.coeff = b.coeff)
      (hl₁ : c.label = a.label)
      (hl₂ : c.label = b.label)
      {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
      (hr : ∀ x, c.row x = s • a.row x + t • b.row x)
      (ha : ∀ i, c.tap i = s • a.tap i + t • b.tap i)
      (hscore : ∀ d, c.score d ≤ s * a.score d + t * b.score d) :
    c.pressure p ≤ s * a.pressure p + t * b.pressure p

  /- Translation invariance, all degree legs (use with trivial label set). -/
  translate {L X I} [Finite L] [Finite X] [Finite I] [Subsingleton L]
      (a : Graded K L X I) (c : Plane) :
    ({ a with row := fun x => a.row x + c, tap := fun i => a.tap i + c }).pressure p =
      a.pressure p

  /- Exact one-row one-tap wire pressure. -/
  wire {L X I} [Finite L] [Finite X] [Finite I] [Subsingleton L] [Nonempty L]
      [Subsingleton X] [Subsingleton I]
      (a : Graded K L X I) (x : X) (i : I)
      (hcoeff : ∀ l d, a.coeff l d = if d.1 x = d.2 i then 1 else 0)
      {b : ℝ} (hb : b < 0)
      (hscore : ∀ d : Deg X I, d.1 x = d.2 i → a.score d = b * d.1 x) :
    a.pressure p =
      (‖a.tap i - a.row x‖ * Real.log (1 / (1 - Real.exp (b / ‖a.tap i - a.row x‖))) : ℝ)

/- Sector calculus. -/
class Law : Prop where
  press {K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v) : Laws p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Law.lean -/
section

/- # Bose pressure laws

An interface to the pressure properties used downstream. See
the proof modules for derivation. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor

/- Laws at a fixed pricing and scale. -/
structure LawAt {R K : Type} [CommRing R] [Field K] (P : Pricing R K) (t : ℝ) : Prop where
  /- Pressure with no rows and no taps is ordinary label cost. -/
  press_empty {L : Type} [Finite L] [Nonempty L] (V : View Plane L) :
    (empty R V).press P t = ↑(P.price.center V)
  /- Invariance under bijective relabeling. -/
  press_comap {L L' X : Type} [Finite L] [Finite L'] [Finite X]
      (T : Bose R L X) (e : L' ≃ L) (w : BoseWeight K L X) :
    (T.comap e).press P t (BoseWeight.comap e w) = T.press P t w
  /- Additivity on independent products. -/
  press_prod {L L' X Y : Type} [Finite L] [Finite L'] [Finite X] [Finite Y]
      (T : Bose R L X) (U : Bose R L' Y) (w : BoseWeight K L X) (u : BoseWeight K L' Y) :
    (T.prod U).press P t (BoseWeight.prod w u) = T.press P t w + U.press P t u
  /- Rows alone confer no cost. -/
  press_addRows {L X Y : Type} [Finite L] [Finite X] [Finite Y]
      (T : Bose R L X) (r : Y → Pair) (w : BoseWeight K L X) :
    (T.addRows r).press P t (BoseWeight.rename Sum.inl w) = T.press P t w
  /- Tap monotonicity. In particular a derivable tap can be added for free,
  with no assumptions on the weight. Also records placement-reindexing
  invariance as a special case. -/
  press_mono {L X Y : Type} [Finite L] [Finite X] [Finite Y]
      {T : Bose R L X} {U : Bose R L Y} {f : X → Y} (h : T.Embeds U f)
      (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t (BoseWeight.rename f w)
  /- Convexity in leg positions and intercepts. -/
  press_convex {L X : Type} [Finite L] [Finite X]
      (T : Bose R L X) (r₁ r₂ : X → Pair) (a₁ a₂ : T.I → Pair)
      {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
      (w : BoseWeight K L X) :
    (T.place (u • r₁ + v • r₂) (u • a₁ + v • a₂)).press P t w ≤
      (u : EReal) * (T.place r₁ a₁).press P t w + (v : EReal) * (T.place r₂ a₂).press P t w
  /- Row substitution bound in the case of topologically nilpotent shifts. -/
  shift_le {L X Y : Type} [Finite L] [Finite X] [Finite Y]
      (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)
      (htap : ∀ y, T.Taps (Signal.rename Sum.inl (z y)) (T.row (.inr y)))
      (hzero : ∀ y l, MvPolynomial.constantCoeff (z y l) = 0)
      (w : BoseWeight K L (X ⊕ Y)) :
    (T.shift z).press P t (BoseWeight.shift (fun y => Signal.map P.map (z y)) w) ≤
      T.press P t w
  /- Model pressure is unchanged by translating every pair. -/
  model_translate {X I : Type} [Fintype X] [Finite I]
      (r : X → Pair) (a : I → Pair) (A : I → X → R) (s : Pair) :
    (model (fun x => r x + s) (fun i => a i + s) A).press P t =
      (model r a A).press P t
  /- Affine taps bounded below by their linear parts. -/
  affine_lower {L X Y I : Type} [Finite L] [Finite X] [Fintype Y] [Finite I]
      (T : Bose R L X) (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
      (z : I → Signal R L X) (w : BoseWeight K L X) :
    T.press P t w + (model r a A).press P t ≤
      ((T.addRows r).addTaps a (fun i =>
        Signal.lin (A i) (fun y => Signal.var (.inr y)) +
        Signal.rename Sum.inl (z i))).press P t (BoseWeight.rename Sum.inl w)
  /- Universal increment for adding linear taps to a model. When the model's
  input rows and old taps are available in a system, the model upper bounds
  the system's increase in pressure from adding the same new taps. -/
  increment {L X Y I J : Type} [Finite L] [Finite X] [Fintype Y] [Finite I] [Finite J]
      (T : Bose R L X) (r : Y → Pair) (a : I → Pair) (b : J → Pair)
      (A : I → Y → R) (B : J → Y → R)
      (z : Y → Signal R L X) (hr : ∀ y, T.Taps (z y) (r y))
      (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i))
      (w : BoseWeight K L X) :
    (T.addTaps b (fun j => Signal.lin (B j) z)).press P t w + (model r a A).press P t ≤
      T.press P t w +
        ((model r a A).addTaps b (fun j => Signal.lin (B j) Signal.var)).press P t
  /- One-row, one-tap formula. -/
  wire (r a : Pair) (h : a.b < r.b) :
    (model (fun _ : Unit => r) (fun _ : Unit => a) (fun _ _ => 1)).press P t =
      (‖a.site - r.site‖ *
        Real.log (1 / (1 - Real.exp ((a.b - r.b) / t / ‖a.site - r.site‖))) : ℝ)

/- Sector calculus and Bose tap laws. -/
class Law : Prop extends Graded.Law where
  at_scale {R K : Type} [CommRing R] [Field K] (P : Pricing R K) {t : ℝ} (ht : 0 < t) :
    LawAt P t

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Coeff.lean -/
section

/- # Basic identities on coefficients and scores -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

theorem coe_map {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) :
    ↑(MvPolynomial.map φ p) = MvPowerSeries.map φ (p : MvPowerSeries σ R) := by
  ext
  simp [MvPolynomial.coeff_map]

open Graded

variable {R S S' K L X : Type} [CommRing R] [CommRing S] [CommRing S'] [Field K]
  (T : Bose R L X)

theorem ext {T U : Bose R L X} (label : T.label = U.label) (row : T.row = U.row)
    (I : T.I = U.I) (loc : T.loc ≍ U.loc) (tap : T.tap ≍ U.tap) : T = U := by
  cases T; cases U; dsimp at *
  cases I
  cases loc; cases tap
  subst_vars
  rfl

lemma map_map (φ : R →+* S) (ψ : S →+* S') :
    (T.map φ).map ψ = T.map (ψ.comp φ) :=
  ext rfl rfl rfl HEq.rfl (heq_of_eq <|
    funext fun _ => funext fun _ => MvPolynomial.map_map ..)

lemma map_id : T.map (RingHom.id R) = T :=
  ext rfl rfl rfl HEq.rfl (heq_of_eq <|
    funext fun _ => funext fun _ => MvPolynomial.map_id ..)

@[simp] lemma powers_zero : T.powers 0 = 1 := by simp [powers]

lemma powers_single (i : T.I) (n : ℕ) :
    T.powers (Finsupp.single i n) = T.tap i ^ n :=
  Finsupp.prod_single_index (pow_zero _)

lemma powers_add (d e : T.I →₀ ℕ) : T.powers (d + e) = T.powers d * T.powers e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..)

lemma powers_map (φ : R →+* S) (d : T.I →₀ ℕ) :
    (T.map φ).powers d = Signal.map φ (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]

lemma powers_comap {L' : Type} (f : L' → L) (d : T.I →₀ ℕ) :
    (T.comap f).powers d = Signal.comap f (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]

lemma powers_addRows {Y : Type} (r : Y → Pair) (d : T.I →₀ ℕ) :
    (T.addRows r).powers d = Signal.rename Sum.inl (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]

lemma map_addRows {Y : Type} (r : Y → Pair) (φ : R →+* S) :
    (T.addRows r).map φ = (T.map φ).addRows r :=
  ext rfl rfl rfl HEq.rfl (heq_of_eq <| funext fun _ => Signal.map_rename ..)

variable (t : ℝ)

lemma graded_coeff (w : BoseWeight R L X) (l : L) (d : Deg X T.I) :
    (T.graded t w).coeff l d =
      MvPowerSeries.coeff d.1 (w l * (T.powers d.2 l : MvPowerSeries X R)) := rfl

lemma graded_map_coeff (φ : R →+* S) (w : BoseWeight R L X) (l : L) (d : Deg X T.I) :
    ((T.map φ).graded t (BoseWeight.map φ w)).coeff l d = φ ((T.graded t w).coeff l d) := by
  erw [graded_coeff, BoseWeight.map_apply, powers_map, Signal.map_apply, coe_map,
    ← map_mul, MvPowerSeries.coeff_map]

variable [Finite L] [Finite X]

/- Pressure after changing coefficient ring. -/
lemma press_map (T : Bose R L X) (φ : R →+* S) (P : Pricing S K) (t : ℝ)
    (w : BoseWeight K L X) :
    (T.map φ).press P t w = T.press (P.comp φ) t w :=
  congrArg (fun U : Bose K L X => (U.graded t w).pressure P.price) (T.map_map φ P.map)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Split.lean -/
section

/- # Splitting tap and row degrees

When adding a family of taps, `Graded.splitTaps` splits the new degrees into
the old degrees and a finsupp of degrees for the new taps. `splitTap` is
the one-tap version with a natural-number index. Similarly `splitRows` splits
off new row degrees. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Graded

variable {X I J : Type}

/- Split off the degrees for a new batch of taps. -/
def splitTaps : Deg X (I ⊕ J) ≃+ Deg X I × (J →₀ ℕ) :=
  (AddEquiv.prodCongr (.refl _) Finsupp.sumFinsuppAddEquivProdFinsupp).trans
    AddEquiv.prodAssoc.symm

@[simp] lemma splitTaps_row (d : Deg X (I ⊕ J)) : (splitTaps d).1.1 = d.1 := rfl

@[simp] lemma splitTaps_tap (d : Deg X (I ⊕ J)) (i : I) :
    (splitTaps d).1.2 i = d.2 (.inl i) := rfl

@[simp] lemma splitTaps_new (d : Deg X (I ⊕ J)) (j : J) :
    (splitTaps d).2 j = d.2 (.inr j) := rfl

lemma splitTaps_symm (d : Deg X I × (J →₀ ℕ)) :
    splitTaps.symm d = (d.1.1, d.1.2.sumElim d.2) := rfl

/- Split off the degree for a single new tap. -/
def splitTap : Deg X (I ⊕ Unit) ≃+ Deg X I × ℕ :=
  splitTaps.trans (AddEquiv.prodCongr (.refl _) (Finsupp.uniqueAddEquiv ()))

@[simp] lemma splitTap_row (d : Deg X (I ⊕ Unit)) : (splitTap d).1.1 = d.1 := rfl

@[simp] lemma splitTap_tap (d : Deg X (I ⊕ Unit)) (i : I) :
    (splitTap d).1.2 i = d.2 (.inl i) := rfl

@[simp] lemma splitTap_new (d : Deg X (I ⊕ Unit)) :
    (splitTap d).2 = d.2 (.inr ()) := rfl

lemma splitTap_symm (d : Deg X I × ℕ) :
    splitTap.symm d = (d.1.1, d.1.2.sumElim (Finsupp.single () d.2)) := rfl

variable {Y : Type}

/- Split off the degrees for a new batch of rows. -/
def splitRows : Deg (X ⊕ Y) I ≃+ Deg X I × (Y →₀ ℕ) :=
  (AddEquiv.prodComm.trans splitTaps).trans (.prodCongr .prodComm (.refl _))

@[simp] lemma splitRows_row (d : Deg (X ⊕ Y) I) (x : X) :
    (splitRows d).1.1 x = d.1 (.inl x) := rfl

@[simp] lemma splitRows_tap (d : Deg (X ⊕ Y) I) : (splitRows d).1.2 = d.2 := rfl

@[simp] lemma splitRows_new (d : Deg (X ⊕ Y) I) (y : Y) :
    (splitRows d).2 y = d.1 (.inr y) := rfl

lemma splitRows_symm (d : Deg X I × (Y →₀ ℕ)) :
    splitRows.symm d = (d.1.1.sumElim d.2, d.1.2) := rfl

end Graded

namespace Bose

open Graded

variable {R S L X : Type} [CommRing R] [CommRing S] (T : Bose R L X)

section
variable {J : Type} [Finite J] (a : J → Pair) (z : J → Signal R L X)

lemma map_addTaps (φ : R →+* S) :
    (T.addTaps a z).map φ = (T.map φ).addTaps a (fun j => Signal.map φ (z j)) := by
  simp only [map, addTaps]
  congr 1
  funext i
  cases i <;> rfl

lemma powers_addTaps (e : T.I →₀ ℕ) (n : J →₀ ℕ) :
    (T.addTaps a z).powers (e.sumElim n) =
      T.powers e * n.prod (fun j k => z j ^ k) :=
  Finsupp.prod_sumElim ..

lemma score_addTaps (t : ℝ) (d : Deg X T.I) (n : J →₀ ℕ) :
    (T.addTaps a z).score t (splitTaps.symm (d, n)) =
      T.score t d + n.sum (fun j k => k * (a j).b) / t := by
  change
    ((d.2.sumElim n).sum (fun i k => (k : ℝ) * (Sum.elim T.loc a i).b) -
      d.1.sum (fun x k => (k : ℝ) * (T.row x).b)) / t = _
  rw [Finsupp.sum_sumElim, add_sub_right_comm, add_div]
  rfl

end

section
variable (a : Pair) (z : Signal R L X)

lemma map_addTap (φ : R →+* S) :
    (T.addTap a z).map φ = (T.map φ).addTap a (Signal.map φ z) :=
  T.map_addTaps _ _ φ

lemma powers_addTap (e : T.I →₀ ℕ) (n : ℕ) :
    (T.addTap a z).powers (e.sumElim (Finsupp.single () n)) =
      T.powers e * z ^ n := by
  unfold addTap
  rw [powers_addTaps, Finsupp.prod_single_index (by simp)]

lemma score_addTap (t : ℝ) (d : Deg X T.I) (n : ℕ) :
    (T.addTap a z).score t (splitTap.symm (d, n)) =
      T.score t d + n * a.b / t := by
  refine (T.score_addTaps (fun _ => a) (fun _ => z) t d (Finsupp.single () n)).trans ?_
  rw [Finsupp.sum_single_index (by simp)]

end

lemma score_addRows {Y : Type} (r : Y → Pair) (t : ℝ) (d : Deg X T.I) (n : Y →₀ ℕ) :
    (T.addRows r).score t (splitRows.symm (d, n)) =
      T.score t d - n.sum (fun y k => k * (r y).b) / t := by
  change
    (d.2.sum (fun i k => (k : ℝ) * (T.loc i).b) -
      (d.1.sumElim n).sum (fun x k => (k : ℝ) * (Sum.elim T.row r x).b)) / t = _
  rw [Finsupp.sum_sumElim, sub_add_eq_sub_sub, sub_div]
  rfl

end Bose

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Basic.lean -/
section

/- # Elementary tap rules

Functoriality of taps under embeddings, coefficient maps and label pullbacks,
and elementary closure properties. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor

variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]
  {T : Bose R L X} {U : Bose R L Y}
  {x y : Signal R L X} {a : Pair} {f g : PL}

/- ## Functoriality -/

section transport

variable {V : Bose S L' Y}

/- Transport tap derivations when primitive taps can be transported. -/
lemma Taps.transport (hx : T.Taps x a) (F : Signal R L X →+* Signal S L' Y)
    (ht : ∀ i, V.Taps (F (T.tap i)) (T.loc i))
    (hr : ∀ x, V.Taps (F (Signal.var x)) (T.row x))
    (hc : ∀ {z : L → R} {s}, T.label.center.Has s z → V.Taps (F (Signal.C z)) ⟨s, 0⟩) :
    V.Taps (F x) a := by
  induction hx with
  | tap i => exact ht i
  | row x => exact hr x
  | has hz => exact hc hz
  | zero => rw [map_zero]; exact .zero _
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | mul _ _ ix iy => rw [map_mul]; exact .mul ix iy
  | convex _ _ hu hv huv ia ib => exact .convex ia ib hu hv huv
  | lower _ h ix => exact .lower ix h

lemma Read.transport (hx : T.Read x f) (F : Signal R L X →+ Signal S L' Y)
    (ht : ∀ {x a}, T.Taps x a → V.Taps (F x) a) :
    V.Read (F x) f := by
  induction hx with
  | tap h => exact .tap (ht h)
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | sup _ _ ix iy => exact .sup ix iy
  | mono _ h ix => exact .mono ix h

end transport

lemma Embeds.taps {e : X → Y} (h : T.Embeds U e) (hx : T.Taps x a) :
    U.Taps (Signal.rename e x) a := by
  refine hx.transport (Signal.rename e).toRingHom h.tap (fun u => ?_) (fun hz => ?_)
  · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Signal.rename_var, ← h.row]
    exact .row _
  · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Signal.rename_C]
    exact .has fun _ _ hr => hz (h.label hr)

lemma Embeds.read {e : X → Y} (h : T.Embeds U e) (hx : T.Read x f) :
    U.Read (Signal.rename e x) f :=
  hx.transport (Signal.rename e).toAddMonoidHom h.taps

lemma Embeds.tapped {e : X → Y} (h : T.Embeds U e) (hx : T.Tapped x f) :
    U.Tapped (Signal.rename e x) f :=
  ⟨hx.1, fun _ ha => h.taps (hx.2 _ ha)⟩

lemma Taps.map (hx : T.Taps x a) (φ : R →+* S) :
    (T.map φ).Taps (Signal.map φ x) a := by
  refine hx.transport _ (fun i => Taps.tap (T := T.map φ) i) (fun u => ?_) (fun hz => ?_)
  · rw [Signal.map_var]
    exact Taps.row (T := T.map φ) u
  · rw [Signal.map_C]
    exact .has fun _ _ hr => congrArg φ (hz hr)

lemma Read.map (hx : T.Read x f) (φ : R →+* S) :
    (T.map φ).Read (Signal.map φ x) f :=
  hx.transport (Signal.map φ).toAddMonoidHom fun h => h.map φ

lemma Taps.comap (hx : T.Taps x a) (c : L' → L) :
    (T.comap c).Taps (Signal.comap c x) a := by
  refine hx.transport (Signal.comap c).toRingHom
    (fun i => Taps.tap (T := T.comap c) i) (fun u => Taps.row (T := T.comap c) u)
    (fun {z s} hz => ?_)
  change (T.comap c).Taps (Signal.C (z ∘ c)) _
  exact .has fun _ _ hr => hz ⟨hr.1, fun e => congrArg c (hr.2 e)⟩

lemma Read.comap (hx : T.Read x f) (c : L' → L) :
    (T.comap c).Read (Signal.comap c x) f :=
  hx.transport (Signal.comap c).toAddMonoidHom fun h => h.comap c

/- ## Embeddings -/

lemma embeds_id {T' : Bose R L X}
    (hl : T.label.center ≤ T'.label.center) (hr : T'.row = T.row)
    (ht : ∀ i, T'.Taps (T.tap i) (T.loc i)) :
    T.Embeds T' id where
  inj := Function.injective_id
  label := hl
  row u := congrFun hr u
  tap i := by simpa only [Signal.rename_id] using ht i

lemma Embeds.refl (T : Bose R L X) : T.Embeds T id := embeds_id le_rfl rfl Taps.tap

lemma Embeds.trans {V : Bose R L Z} {e : X → Y} {d : Y → Z}
    (h : T.Embeds U e) (h' : U.Embeds V d) : T.Embeds V (d ∘ e) where
  inj := h'.inj.comp h.inj
  label := h.label.trans h'.label
  row u := (h'.row _).trans (h.row _)
  tap i := by rw [← Signal.rename_rename]; exact h'.taps (h.tap i)

lemma embeds_addRows (T : Bose R L X) (r : Y → Pair) :
    T.Embeds (T.addRows r) Sum.inl where
  inj := Sum.inl_injective
  label := le_rfl
  row _ := rfl
  tap i := Taps.tap (T := T.addRows r) i

lemma Embeds.addRows {r : Z → Pair} {e : X ⊕ Z → Y}
    (h : T.Embeds U (e ∘ Sum.inl)) (hi : Function.Injective e)
    (hr : ∀ z, U.row (e (.inr z)) = r z) : (T.addRows r).Embeds U e where
  inj := hi
  label := h.label
  row := Sum.rec h.row hr
  tap i := by
    change U.Taps (Signal.rename e (Signal.rename Sum.inl (T.tap i))) (T.loc i)
    rw [Signal.rename_rename]
    exact h.tap i

section
variable {J : Type} [Finite J] (T : Bose R L X) (b : J → Pair) (z : J → Signal R L X)

lemma embeds_addTaps : T.Embeds (T.addTaps b z) id :=
  embeds_id le_rfl rfl fun i => Taps.tap (T := T.addTaps b z) (Sum.inl i)

lemma taps_addTaps (j : J) : (T.addTaps b z).Taps (z j) (b j) :=
  Taps.tap (T := T.addTaps b z) (Sum.inr j)

end

lemma Embeds.addTaps {J : Type} [Finite J] {b : J → Pair} {z : J → Signal R L X}
    {e : X → Y} (h : T.Embeds U e)
    (ht : ∀ j, U.Taps (Signal.rename e (z j)) (b j)) :
    (T.addTaps b z).Embeds U e where
  inj := h.inj
  label := h.label
  row := h.row
  tap := by
    rintro (i | j)
    · exact h.tap i
    · exact ht j

lemma embeds_setLabel {V : View Plane L} (h : T.label.center ≤ V.center) :
    T.Embeds (T.setLabel V) id :=
  embeds_id h rfl fun i => Taps.tap (T := T.setLabel V) i

/- ## Linear operations -/

lemma Taps.center (z : L → R) : T.Taps (Signal.C z) 0 :=
  .has fun _ _ hr => congrArg z (hr.2 rfl)

lemma Taps.smul (hx : T.Taps x a) (r : R) : T.Taps (r • x) a := by
  have h : T.Taps (algebraMap R (Signal R L X) r) ⟨a.site, 0⟩ :=
    Taps.has (z := fun _ => r) (fun _ _ _ => rfl)
  rw [Algebra.smul_def]
  simpa only [zero_add] using Taps.mul (b := a.b) h hx

lemma Taps.neg (hx : T.Taps x a) : T.Taps (-x) a := by
  simpa using hx.smul (-1 : R)

lemma Taps.sub (hx : T.Taps x a) (hy : T.Taps y a) : T.Taps (x - y) a := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma Taps.sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, T.Taps (z i) a) : T.Taps (∑ i ∈ s, z i) a :=
  Finset.sum_induction _ (fun x => T.Taps x a) (fun _ _ => Taps.add) (.zero _) h

lemma Taps.lin {ι : Type} [Fintype ι] (c : ι → R) {z : ι → Signal R L X}
    (h : ∀ i, T.Taps (z i) a) : T.Taps (Signal.lin c z) a :=
  Taps.sum fun _ _ => (h _).smul _

lemma Read.smul (hx : T.Read x f) (r : R) : T.Read (r • x) f :=
  hx.transport (DistribSMul.toAddMonoidHom _ r) fun h => h.smul r

lemma Read.neg (hx : T.Read x f) : T.Read (-x) f := by
  simpa using hx.smul (-1 : R)

lemma Read.sub (hx : T.Read x f) (hy : T.Read y g) : T.Read (x - y) (f ⊓ g) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/API.lean -/
section

/- # Using the Bose laws

Some specializations, including additivity on adding a linear model. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R K L L' X Y I J : Type} [CommRing R] [Field K]
  {P : Pricing R K} {t : ℝ}

section model

variable [Fintype Y] [Finite I] (T : Bose R L X)
  (r : Y → Pair) (a : I → Pair) (A : I → Y → R)

lemma model_addTaps [Finite J] (b : J → Pair) (B : J → Y → R) :
    (model r a A).addTaps b (fun j => Signal.lin (B j) Signal.var) =
      model r (Sum.elim a b) (Sum.elim A B) := by
  refine ext rfl rfl rfl HEq.rfl (heq_of_eq (funext ?_))
  rintro (i | j) <;> rfl

lemma prod_model :
    (T.prod (model r a A)).comap (Equiv.prodPUnit L).symm =
      (T.addRows r).addTaps a (fun i => Signal.lin (A i) (fun y => Signal.var (.inr y))) := by
  refine ext ?_ rfl rfl HEq.rfl (heq_of_eq (funext ?_))
  · exact View.ext fun _ _ _ => and_iff_left trivial
  · rintro (i | j)
    · rfl
    · change Signal.comap (fun _ => ()) (Signal.rename Sum.inr (Signal.lin (A j) Signal.var)) =
        Signal.lin (A j) (fun y => Signal.var (.inr y))
      simp [Signal.lin]

end model

lemma comap_weight_one [Finite X] [Finite Y] (w : BoseWeight K L X) :
    BoseWeight.comap (Equiv.prodPUnit L).symm (BoseWeight.prod w (Y := Y) (L' := Unit) 1) =
      BoseWeight.rename Sum.inl w := by
  rw [BoseWeight.prod, map_one, map_one, mul_one]
  rfl

namespace LawAt

variable [Finite L] [Finite X] (h : LawAt P t)
include h

/- Adding independent rows with linear taps adds the pressure of that model. -/
lemma press_addModel [Fintype Y] [Finite I] (T : Bose R L X)
    (r : Y → Pair) (a : I → Pair) (A : I → Y → R) (w : BoseWeight K L X) :
    ((T.addRows r).addTaps a (fun i => Signal.lin (A i) (fun y => Signal.var (.inr y)))).press
        P t (BoseWeight.rename Sum.inl w) =
      T.press P t w + (model r a A).press P t := by
  rw [← prod_model, ← comap_weight_one, h.press_comap, h.press_prod]

lemma press_mono_id {T U : Bose R L X} (e : T.Embeds U id) (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t w := by
  simpa only [BoseWeight.rename_id] using h.press_mono e w

lemma press_addTaps [Finite J] {T : Bose R L X}
    {b : J → Pair} {z : J → Signal R L X} (hz : ∀ j, T.Taps (z j) (b j)) (w : BoseWeight K L X) :
    (T.addTaps b z).press P t w = T.press P t w := by
  refine le_antisymm (h.press_mono_id ?_ w) (h.press_mono_id (T.embeds_addTaps b z) w)
  exact (Embeds.refl T).addTaps fun j => by simpa using hz j

lemma press_comap_one [Finite L'] (T : Bose R L X) (e : L' ≃ L) :
    (T.comap e).press P t = T.press P t := by
  simpa only [map_one] using h.press_comap T e 1

variable [Finite Y]

lemma press_mono_one {T : Bose R L X} {U : Bose R L Y} {f : X → Y} (e : T.Embeds U f) :
    T.press P t ≤ U.press P t := by
  simpa only [map_one] using h.press_mono e 1

lemma press_addRows_one (T : Bose R L X) (r : Y → Pair) :
    (T.addRows r).press P t = T.press P t := by
  simpa only [map_one] using h.press_addRows T r 1

lemma press_prod_one [Finite L'] (T : Bose R L X) (U : Bose R L' Y) :
    (T.prod U).press P t = T.press P t + U.press P t := by
  simpa only [BoseWeight.prod_one_one] using h.press_prod T U 1 1

end LawAt

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Axes.lean -/
section

/- # Word axes

A sector's view on the degree word is an actual layout. In particular, local
matrices are available as usual for appending such axes. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I : Type} [Finite X] [Finite I] (a : Graded K L X I)
    (n : ℕ) (d : Deg X I)

/- Layout for the word only: one word leg per axis. -/
def wordLayout : Layout Plane (Word n d) :=
  let rows := Layout.pi fun x => Layout.atom (a.row x) (Word n (d.1 x))
  let taps := Layout.pi fun i => Layout.atom (a.tap i) (Word n (d.2 i))
  (rows.prod taps).comap <| (Word.prodEquiv n d).trans <|
    Equiv.prodCongr (Word.axesEquiv ..) (Word.axesEquiv ..)

theorem view_wordLayout :
    (a.wordLayout n d).view = (a.degreeView.pow n).comap Word.val := by
  refine View.ext fun s u v => ?_
  constructor
  · intro h i
    exact ⟨fun x e => congrArg (fun w => Word.val w i) (h.1 x e),
      fun j e => congrArg (fun w => Word.val w i) (h.2 j e)⟩
  · intro h
    exact ⟨fun x e => Word.ext fun i => (h i).1 x e,
      fun j e => Word.ext fun i => (h i).2 j e⟩

theorem sectorView_eq :
    a.sectorView n d = (a.label.center.pow n).prod (a.wordLayout n d).view := by
  rw [view_wordLayout]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/PL/FinSup.lean -/
section

/- # Finite nonempty extrema over a type

Tiny wrapper around `Finset.sup'`, independent of a `Fintype` instance. Used
for finite nonempty envelopes/clauses of piecewise affine profiles. API as
for `iSup` / `iInf`, but the codomain need only be a semilattice. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {α ι : Type*}

/- Supremum over a finite nonempty type. -/

def finSup [SemilatticeSup α] [Finite ι] [Nonempty ι] (f : ι → α) : α :=
  letI := Fintype.ofFinite ι
  Finset.univ.sup' Finset.univ_nonempty f

lemma finSup_eq_sup' [SemilatticeSup α] [Fintype ι] [Nonempty ι] (f : ι → α) :
    finSup f = Finset.univ.sup' Finset.univ_nonempty f := by
  exact congrArg (fun (inst : Fintype ι) => Finset.univ.sup' Finset.univ_nonempty f)
    (Subsingleton.elim (Fintype.ofFinite ι) ‹Fintype ι›)

section Semilattice

variable [SemilatticeSup α] [Finite ι] [Nonempty ι] {a : α} {f : ι → α}

@[simp] lemma finSup_le_iff : finSup f ≤ a ↔ ∀ i, f i ≤ a := by
  let := Fintype.ofFinite ι
  simp [finSup_eq_sup']

lemma finSup_le (h : ∀ i, f i ≤ a) : finSup f ≤ a := finSup_le_iff.mpr h

lemma le_finSup (f : ι → α) (i : ι) : f i ≤ finSup f :=
  finSup_le_iff.mp le_rfl i

lemma le_finSup_of_le (i : ι) (h : a ≤ f i) : a ≤ finSup f :=
  h.trans (le_finSup f i)

lemma finSup_mono {g : ι → α} (h : ∀ i, f i ≤ g i) : finSup f ≤ finSup g :=
  finSup_le fun i => le_finSup_of_le i (h i)

@[simp] lemma finSup_const (a : α) : (finSup fun _ : ι => a) = a :=
  le_antisymm (finSup_le fun _ => le_rfl) (le_finSup (fun _ => a) (Classical.arbitrary ι))

lemma finSup_induction {P : α → Prop}
    (hs : ∀ a b, P a → P b → P (a ⊔ b)) (hf : ∀ i, P (f i)) : P (finSup f) := by
  let := Fintype.ofFinite ι
  rw [finSup_eq_sup']
  exact Finset.sup'_induction _ f (fun a ha b hb => hs a b ha hb) (fun i _ => hf i)

lemma apply_finSup {β : Type*} [SemilatticeSup β]
    (g : α → β) (hg : ∀ a b, g (a ⊔ b) = g a ⊔ g b) :
    g (finSup f) = finSup (fun i => g (f i)) := by
  let := Fintype.ofFinite ι
  rw [finSup_eq_sup', finSup_eq_sup']
  exact Finset.apply_sup'_eq_sup'_comp _ _ hg

lemma finSup_equiv {κ : Type*} [Finite κ] [Nonempty κ]
    (e : ι ≃ κ) {g : κ → α} (h : ∀ i, f i = g (e i)) : finSup f = finSup g := by
  apply eq_of_forall_ge_iff
  intro a
  rw [finSup_le_iff, finSup_le_iff]
  simp_rw [h]
  exact ⟨fun H y => by simpa using H (e.symm y), fun H x => H (e x)⟩

end Semilattice

section LinearOrder

variable [LinearOrder α] [Finite ι] [Nonempty ι] {a : α} {f : ι → α}

lemma exists_eq_finSup (f : ι → α) : ∃ i, f i = finSup f :=
  finSup_induction (P := fun b => ∃ i, f i = b)
    (fun a b ha hb => (le_total a b).elim
      (fun h => (sup_of_le_right h).symm ▸ hb)
      (fun h => (sup_of_le_left h).symm ▸ ha))
    (fun i => ⟨i, rfl⟩)

lemma le_finSup_iff : a ≤ finSup f ↔ ∃ i, a ≤ f i := by
  constructor
  · obtain ⟨i, hi⟩ := exists_eq_finSup f
    exact fun h => ⟨i, hi.symm ▸ h⟩
  · rintro ⟨i, hi⟩
    exact le_finSup_of_le i hi

lemma lt_finSup_iff : a < finSup f ↔ ∃ i, a < f i := by
  rw [← not_le, finSup_le_iff]
  simp only [not_forall, not_le]

lemma finSup_lt_iff : finSup f < a ↔ ∀ i, f i < a := by
  rw [← not_le, le_finSup_iff]
  simp only [not_exists, not_le]

lemma monotone_finSup {β : Type*} [SemilatticeSup β] {g : α → β}
    (hg : Monotone g) : g (finSup f) = finSup (fun i => g (f i)) :=
  apply_finSup g hg.map_sup

end LinearOrder

/- The order-dual statements used to evaluate finite lower envelopes. -/
def finInf [SemilatticeInf α] [Finite ι] [Nonempty ι] (f : ι → α) : α :=
  finSup (α := OrderDual α) f

section Infimum

variable [SemilatticeInf α] [Finite ι] [Nonempty ι] {a : α} {f : ι → α}

@[simp] lemma le_finInf_iff : a ≤ finInf f ↔ ∀ i, a ≤ f i :=
  finSup_le_iff (α := OrderDual α) (a := a) (f := f)

lemma le_finInf (h : ∀ i, a ≤ f i) : a ≤ finInf f := le_finInf_iff.mpr h

lemma finInf_le (f : ι → α) (i : ι) : finInf f ≤ f i :=
  le_finInf_iff.mp le_rfl i

lemma apply_finInf {β : Type*} [SemilatticeInf β]
    (g : α → β) (hg : ∀ a b, g (a ⊓ b) = g a ⊓ g b) :
    g (finInf f) = finInf (fun i => g (f i)) :=
  apply_finSup (α := OrderDual α) (β := OrderDual β) (f := f) g hg

end Infimum

section LinearInfimum

variable [LinearOrder α] [Finite ι] [Nonempty ι] {a : α} {f : ι → α}

lemma exists_eq_finInf (f : ι → α) : ∃ i, f i = finInf f :=
  exists_eq_finSup (α := OrderDual α) f

lemma lt_finInf_iff : a < finInf f ↔ ∀ i, a < f i :=
  finSup_lt_iff (α := OrderDual α) (a := a) (f := f)

lemma monotone_finInf {β : Type*} [SemilatticeInf β] {g : α → β}
    (hg : Monotone g) : g (finInf f) = finInf (fun i => g (f i)) :=
  apply_finInf g hg.map_inf

end LinearInfimum

open OAI.NumberTheory.Transcendence.Tensor
variable [Finite ι] [Nonempty ι]

@[simp] theorem PL.finSup_apply (f : ι → PL) (x : Plane) :
    finSup f x = finSup (fun i => f i x) :=
  apply_finSup (fun g : PL => g x) (fun _ _ => rfl)

@[simp] theorem PL.finInf_apply (f : ι → PL) (x : Plane) :
    finInf f x = finInf (fun i => f i x) :=
  apply_finInf (fun g : PL => g x) (fun _ _ => rfl)

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Mask/Basic.lean -/
section

/- # Masks for symmetric-algebra pressures

Masks are auxiliary independent rows with taps. When applied
to a signal they provide a decomposition into shares (each a polynomial),
tapped according to the respective clause profiles.

Here are bare masks and their profile calculus, independent of the signal. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/- A mask. Each clause is a finite nonempty maximum of affine facets.
There is one **head clause** and a (possibly empty) family of
**side clauses** indexed by the row type `Y`.

Each side clause has a distinguished facet, the row's own pair, with
strictly maximal intercept. The head clause starts strictly below
every side clause at the origin. Facets need not be essential.

When applied to a signal the mask introduces one fresh row per side clause.
Every facet (except the distinguished ones) represents a tap. The
signal tapped by a side clause is the corresponding row variable;
the head clause taps the remaining difference. -/
structure Mask where
  /- Row / side-clause index type. -/
  Y : Type
  /- Head facet index type. -/
  I : Type
  /- Side facet index types (other than the distinguished facet). -/
  J : Y → Type
  [fintypeY : Fintype Y]
  [finiteI : Finite I]
  [finiteJ : ∀ y, Finite (J y)]
  [nonemptyI : Nonempty I]
  row : Y → Pair
  head : I → Pair
  side : ∀ y, J y → Pair
  head_lt : ∀ i y, (head i).b < (row y).b
  side_lt : ∀ y j, (side y j).b < (row y).b

instance instMaskFintypeY :
    (self : Mask) → Fintype self.Y :=
  @Mask.fintypeY

instance instMaskFiniteI :
    ∀ (self : Mask), Finite self.I :=
  @Mask.finiteI

instance instMaskFiniteJ :
    ∀ (self : Mask) (y : self.Y), Finite (self.J y) :=
  @Mask.finiteJ

instance instMaskNonemptyI :
    ∀ (self : Mask), Nonempty self.I :=
  @Mask.nonemptyI

namespace Mask

variable (M : Mask)

/- All side clause facets, including the row's own pair. -/
def sideFacet (y : M.Y) : Option (M.J y) → Pair :=
  fun i => i.elim (M.row y) (M.side y)

@[simp] lemma sideFacet_none (y : M.Y) :
    M.sideFacet y none = M.row y := rfl

@[simp] lemma sideFacet_some (y : M.Y) (j : M.J y) :
    M.sideFacet y (some j) = M.side y j := rfl

/- Head clause profile. -/
def headProfile : PL := finSup fun i => (M.head i).pl

/- Side clause profile. -/
def sideProfile (y : M.Y) : PL := finSup fun j => (M.sideFacet y j).pl

/- All clause profiles. -/
def clause : Option M.Y → PL :=
  fun i => i.elim M.headProfile M.sideProfile

@[simp] lemma clause_none : M.clause none = M.headProfile := rfl

@[simp] lemma clause_some (y : M.Y) :
    M.clause (some y) = M.sideProfile y := rfl

/- Mask profile (minimum over clauses). -/
def profile : PL := finInf M.clause

lemma profile_le_head : M.profile ≤ M.headProfile :=
  finInf_le M.clause none

lemma profile_le_side (y : M.Y) : M.profile ≤ M.sideProfile y :=
  finInf_le M.clause (some y)

lemma head_le (i : M.I) : (M.head i).pl ≤ M.headProfile :=
  le_finSup (fun i => (M.head i).pl) i

lemma side_le (y : M.Y) (j : M.J y) :
    (M.side y j).pl ≤ M.sideProfile y :=
  le_finSup (fun j => (M.sideFacet y j).pl) (some j)

lemma row_le (y : M.Y) : (M.row y).pl ≤ M.sideProfile y :=
  le_finSup (fun j => (M.sideFacet y j).pl) none

lemma headProfile_lt (y : M.Y) :
    M.headProfile 0 < (M.row y).b := by
  rw [headProfile, PL.finSup_apply, finSup_lt_iff]
  intro i
  simpa using M.head_lt i y

@[simp] lemma sideProfile_zero (y : M.Y) :
    M.sideProfile y 0 = (M.row y).b := by
  apply le_antisymm
  · rw [sideProfile, PL.finSup_apply]
    apply finSup_le
    rintro (_ | j)
    · simp
    · simpa using (M.side_lt y j).le
  · simpa using M.row_le y 0

@[simp] lemma profile_zero :
    M.profile 0 = M.headProfile 0 := by
  apply le_antisymm (M.profile_le_head 0)
  rw [profile, PL.finInf_apply]
  apply le_finInf
  rintro (_ | y)
  · exact le_rfl
  · simpa using (M.headProfile_lt y).le

/- Dummy mask integrand, independent of the signal/model/field. -/
def dummyProfile : PL :=
  M.headProfile - M.profile + ∑ y, (M.sideProfile y - (M.row y).pl)

/- New tap indices of the mask. -/
abbrev Tap := M.I ⊕ (Σ y : M.Y, M.J y)

/- Their pairs. -/
def tapLoc : M.Tap → Pair :=
  Sum.elim M.head fun p => M.side p.1 p.2

/- Add the same constant to every intercept of the mask. -/
abbrev shift (c : ℝ) : Mask :=
  { M with
    row y := M.row y + ⟨0, c⟩
    head i := M.head i + ⟨0, c⟩
    side y j := M.side y j + ⟨0, c⟩
    head_lt i y := by simpa using M.head_lt i y
    side_lt y j := by simpa using M.side_lt y j }

/- Scale all locations and intercepts by the same positive scalar. -/
abbrev scale (r : ℝ) (hr : 0 < r) : Mask :=
  { M with
    row y := r • M.row y
    head i := r • M.head i
    side y j := r • M.side y j
    head_lt i y := by simpa using mul_lt_mul_of_pos_left (M.head_lt i y) hr
    side_lt y j := by simpa using mul_lt_mul_of_pos_left (M.side_lt y j) hr }

end Mask
end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Mask/Apply.lean -/
section

/- # Applying masks

Adding one mask or a finite family to a Bose system. When adding
a family, the inputs of the masks must all be signals of the original
system (hence no input depends on the new rows of another mask). -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X α : Type} [CommRing R]

namespace Mask

variable (M : Mask)

/- The summands of a masked decomposition, in any ambient system. Here
`j` specifies the row indices of the mask. -/
def share (j : M.Y → X) (z : Signal R L X) :
    Option M.Y → Signal R L X :=
  fun c => c.elim (z - ∑ y, Signal.var (j y)) (fun y => Signal.var (j y))

@[simp]
lemma share_none (j : M.Y → X) (z : Signal R L X) :
    M.share j z none = z - ∑ y, Signal.var (j y) := rfl

@[simp]
lemma share_some (j : M.Y → X) (z : Signal R L X) (y : M.Y) :
    M.share j z (some y) = Signal.var (j y) := rfl

lemma sum_share (j : M.Y → X) (z : Signal R L X) :
    ∑ c, M.share j z c = z := by
  rw [Fintype.sum_option]
  simp

/- Signals of the new taps. -/
def tapSig (j : M.Y → X) (z : Signal R L X) :
    M.Tap → Signal R L X :=
  Sum.elim (fun _ => M.share j z none) (fun p => Signal.var (j p.1))

end Mask

namespace Bose

variable (T : Bose R L X)

/- Apply one mask to `z`, adding new rows and taps. -/
def mask (M : Mask) (z : Signal R L X) : Bose R L (X ⊕ M.Y) :=
  (T.addRows M.row).addTaps M.tapLoc
    (M.tapSig Sum.inr (Signal.rename Sum.inl z))

/- Apply a family of masks in parallel, adding new rows and taps. -/
def masks [Finite α] (M : α → Mask) (z : α → Signal R L X) :
    Bose R L (X ⊕ (Σ i, (M i).Y)) :=
  (T.addRows (fun y => (M y.1).row y.2)).addTaps
    (fun t : Σ i, (M i).Tap => (M t.1).tapLoc t.2)
    (fun t => (M t.1).tapSig (fun y => Sum.inr ⟨t.1, y⟩) (Signal.rename Sum.inl (z t.1)) t.2)

end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Measure/Defs.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Real MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace BoseMeasure

/- We use a 3D radial density whose projection onto a coordinate axis agrees
with the target marginal density `g : x ↦ 1 / (4 t² sinh²(x/(2t)))`. Specifically
`kernel t r = -g'(r)/(2πr)` for `r > 0`, `t > 0`. -/
def kernel (t r : ℝ) : ℝ :=
  cosh (r / (2 * t)) / (8 * π * t ^ 3 * r * sinh (r / (2 * t)) ^ 3)

/- Associated density for projection onto the plane (integrate out last coordinate). -/
def density (t : ℝ) (p : Plane) : ENNReal :=
  ∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(‖p‖ ^ 2 + z ^ 2)))

end BoseMeasure

/- Bose integration measure at scale `t > 0`. This is `νₜ` in the manuscript,
in particular `bose 1` corresponds to `ν`. Defined to be zero for nonpositive scales. -/
def bose (t : ℝ) : Measure Plane :=
  if 0 < t then volume.withDensity (BoseMeasure.density t) else 0

theorem BoseMeasure.bose_def {t : ℝ} (ht : 0 < t) :
    bose t = volume.withDensity (BoseMeasure.density t) :=
  ite_eq_left ht

theorem bose_of_nonpos {t : ℝ} (ht : t ≤ 0) : bose t = 0 :=
  ite_eq_right ht.not_gt

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Universal.lean -/
section

/- # Universal properties of Bose system constructions

Embeddings out of a system extended by new rows or taps are specified
simply by exhibiting an embedding of the old system and the corresponding
rows or taps in the target system. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R L X Y Z J : Type} [CommRing R] [Finite J]
  {T : Bose R L X} {U : Bose R L Y}

lemma addRows_embeds_iff {r : Z → Pair} {e : X ⊕ Z → Y} (he : Function.Injective e) :
    (T.addRows r).Embeds U e ↔
      T.Embeds U (e ∘ Sum.inl) ∧ ∀ z, U.row (e (.inr z)) = r z :=
  ⟨fun h => ⟨(T.embeds_addRows r).trans h, fun z => h.row (.inr z)⟩,
    fun h => h.1.addRows he h.2⟩

lemma addTaps_embeds_iff {b : J → Pair} {z : J → Signal R L X} {e : X → Y} :
    (T.addTaps b z).Embeds U e ↔
      T.Embeds U e ∧ ∀ j, U.Taps (Signal.rename e (z j)) (b j) :=
  ⟨fun h => ⟨(T.embeds_addTaps b z).trans h, fun j => h.tap (.inr j)⟩,
    fun h => h.1.addTaps h.2⟩

lemma addTap_embeds_iff {b : Pair} {z : Signal R L X} {e : X → Y} :
    (T.addTap b z).Embeds U e ↔
      T.Embeds U e ∧ U.Taps (Signal.rename e z) b := by
  simp [addTap, addTaps_embeds_iff]

/- Embedding a product is embedding each factor (after pulling the
labels back along projections). -/
theorem prod_embeds_iff {L' : Type} {U : Bose R L' Y} {V : Bose R (L × L') Z}
    {e : X ⊕ Y → Z} (he : Function.Injective e) :
    (T.prod U).Embeds V e ↔
      (T.comap Prod.fst).Embeds V (e ∘ Sum.inl) ∧
      (U.comap Prod.snd).Embeds V (e ∘ Sum.inr) := by
  constructor
  · intro h
    refine ⟨⟨he.comp Sum.inl_injective,
        fun _ _ _ k => ⟨(h.label k).1.1, (h.label k).2⟩,
        fun x => h.row (.inl x), ?_⟩,
      ⟨he.comp Sum.inr_injective,
        fun _ _ _ k => ⟨(h.label k).1.2, (h.label k).2⟩,
        fun y => h.row (.inr y), ?_⟩⟩
    · intro i
      rw [← Signal.rename_rename]
      exact h.tap (Sum.inl i)
    · intro i
      rw [← Signal.rename_rename]
      exact h.tap (Sum.inr i)
  · rintro ⟨h, g⟩
    refine ⟨he, fun _ _ _ k => ⟨⟨(h.label k).1, (g.label k).1⟩, (h.label k).2⟩,
      Sum.rec h.row g.row, ?_⟩
    rintro (i | j) <;> simp only [prod, Sum.elim_inl, Sum.elim_inr,
      Signal.comap_rename, Signal.rename_rename]
    · exact h.tap i
    · exact g.tap j

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Yoneda.lean -/
section

/- # A reindexing shortcut for pressure

One often wants to show two systems, presented somewhat differently,
are isomorphic and so have the same pressure. Instead of chasing
explicit isomorphisms on the tap indices or constructing embeddings
each way, it is convenient to do this by a Yoneda trick, comparing
existence of embeddings into arbitrary other systems. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.LawAt

variable {R K L X Y : Type} [CommRing R] [Field K] [Finite L] [Finite X] [Finite Y]
  {P : Pricing R K} {t : ℝ} (law : LawAt P t)
  {T : Bose R L X} {U : Bose R L Y}

include law

/- Two Bose systems have equal pressure if existence of embeddings
to arbitrary other systems is equivalent, over a fixed row equivalence
carrying one weight to the other. -/
lemma press_yoneda {w : BoseWeight K L X} {v : BoseWeight K L Y}
    (e : X ≃ Y) (hw : BoseWeight.rename e w = v)
    (h : ∀ {Z : Type} [Finite Z] (V : Bose R L Z) (f : Y → Z), Function.Injective f →
      (T.Embeds V (f ∘ e) ↔ U.Embeds V f)) :
    T.press P t w = U.press P t v := by
  subst v
  apply le_antisymm
  · exact law.press_mono ((h U id Function.injective_id).mpr (.refl _)) w
  · have ht : U.Embeds T e.symm := (h T e.symm e.symm.injective).mp (by
      simpa using Embeds.refl T)
    simpa [BoseWeight.rename_rename] using law.press_mono ht (BoseWeight.rename e w)

/- Yoneda trick on a fixed row index type. -/
lemma press_yoneda_id {w : BoseWeight K L X} {T' : Bose R L X}
    (h : ∀ {Z : Type} [Finite Z] (V : Bose R L Z) (f : X → Z), Function.Injective f →
      (T.Embeds V f ↔ T'.Embeds V f)) :
    T.press P t w = T'.press P t w :=
  law.press_yoneda (.refl X) (BoseWeight.rename_id w) h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.LawAt

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Mask/ProofModel.lean -/
section

/- # Model cost: setup

We work at a fixed pricing and scale throughout the proof of the
mask theorem. The main object studied is the pressure of a linear
model - rows tapped along linear forms. We start with elementary
comparison lemmas. -/

noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

/- Common parameters in the proof of the mask theorem. -/
structure Setup (R K : Type) [CommRing R] [Field K] where
  P : Pricing R K
  t : ℝ
  ht : 0 < t
  law : LawAt P t

variable {R K L X Y I J : Type} [CommRing R] [Field K]

/- Coordinate linear form. -/
def coord (y : Y) : Y → R := by
  classical
  exact Pi.single y 1

lemma coord_ne {x y : Y} (h : x ≠ y) : coord (R := R) y x = 0 := by
  classical
  exact Pi.single_eq_of_ne h _

lemma coord_unit : coord (R := R) () = fun _ => 1 := by
  funext ⟨⟩
  simp [coord]

variable [Fintype Y] [Finite I] [Finite J]

@[simp]
lemma lin_coord (y : Y) (z : Y → Signal R L X) :
    Signal.lin (coord y) z = z y := by
  classical
  simp [Signal.lin, coord, Pi.single_apply, ite_smul]

@[simp]
lemma lin_unit (z : Unit → Signal R L X) :
    Signal.lin (fun _ => 1) z = z () := by
  simp [Signal.lin]

variable (S : Setup R K) (r : Y → Pair) (a : I → Pair) (A : I → Y → R)

lemma model_taps (i : I) : (model r a A).Taps (Signal.lin (A i) Signal.var) (a i) :=
  Taps.tap (T := model r a A) i

section
variable {r a A}

lemma model_taps_of_mem {b : Pair} {B : Y → R} (h : ∃ i, a i = b ∧ A i = B) :
    (model r a A).Taps (Signal.lin B Signal.var) b := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact model_taps r a A i

end

lemma model_row (y : Y) : (model r a A).Taps (Signal.var y) (r y) :=
  Taps.row (T := model r a A) y

lemma model_embeds_iff {V : Bose R Unit X} {f : Y → X} (hf : Function.Injective f) :
    (model r a A).Embeds V f ↔
      (∀ y, V.row (f y) = r y) ∧
      ∀ i, V.Taps (Signal.lin (A i) (fun y => Signal.var (f y))) (a i) := by
  constructor
  · intro h
    refine ⟨h.row, fun i => ?_⟩
    simpa using h.taps (model_taps r a A i)
  · rintro ⟨hr, ht⟩
    refine ⟨hf, sup_le_sup bot_le le_rfl, hr, fun i => ?_⟩
    change V.Taps (Signal.rename f (Signal.lin (A i) Signal.var)) (a i)
    simpa using ht i

namespace Setup

-- Deliberately explicit in r, a and A lest the many models be confused.
def cost (S : Setup R K) (r : Y → Pair) (a : I → Pair) (A : I → Y → R) : EReal :=
  (model r a A).press S.P S.t

section
variable {r a A}

lemma cost_mono {b : J → Pair} {B : J → Y → R}
    (h : ∀ i, (model r b B).Taps (Signal.lin (A i) Signal.var) (a i)) :
    S.cost r a A ≤ S.cost r b B :=
  S.law.press_mono_one (embeds_id le_rfl rfl h)

lemma cost_mono_reindex {b : J → Pair} {B : J → Y → R}
    (h : ∀ i, ∃ j, b j = a i ∧ B j = A i) :
    S.cost r a A ≤ S.cost r b B :=
  S.cost_mono fun i => model_taps_of_mem (h i)

end

lemma cost_eq_zero
    (h : ∀ (X : Type) (z : Y → Signal R Unit X) (T : Bose R Unit X),
      (∀ y, T.Taps (z y) (r y)) → ∀ i, T.Taps (Signal.lin (A i) z) (a i)) :
    S.cost r a A = 0 := by
  let T := Bose.empty R (⊥ : View _ Unit)
  have e := S.law.press_addModel T r a A 1
  rw [S.law.press_addTaps (h _ _ (T.addRows r) (fun y =>
      Taps.row (T := T.addRows r) (.inr y))), S.law.press_addRows, S.law.press_empty] at e
  have ee := congrArg (· - (↑(S.P.price.center (⊥ : View _ Unit)) : EReal)) e.symm
  rw [EReal.add_sub_cancel_left, ← EReal.coe_sub, sub_self, EReal.coe_zero] at ee
  exact ee

lemma cost_empty [IsEmpty I] : S.cost r a A = 0 :=
  S.cost_eq_zero r a A fun _ _ _ _ => isEmptyElim

lemma cost_nonneg : 0 ≤ S.cost r a A := by
  rw [← S.cost_empty r Empty.elim Empty.elim]
  exact S.cost_mono isEmptyElim

/- Model increment principle, written with an amalgamated tap family. -/
lemma increment [Finite L] [Finite X] (b : J → Pair) (B : J → Y → R)
    (T : Bose R L X) (z : Y → Signal R L X) (w : BoseWeight K L X)
    (hr : ∀ y, T.Taps (z y) (r y))
    (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i)) :
    (T.addTaps b (fun j => Signal.lin (B j) z)).press S.P S.t w + S.cost r a A ≤
      T.press S.P S.t w + S.cost r (Sum.elim a b) (Sum.elim A B) := by
  unfold cost
  rw [← model_addTaps]
  exact S.law.increment T r a b A B z hr ha w

/- The model cost for a single row with all tapped forms equal
to that row coordinate. -/
def scalar (c : Pair) (a : I → Pair) : EReal :=
  S.cost (fun _ : Unit => c) a (fun _ _ => 1)

lemma scalar_nonneg (c : Pair) (a : I → Pair) : 0 ≤ S.scalar c a :=
  S.cost_nonneg ..

lemma scalar_base (c : Pair) (a : I → Pair) (h : ∀ i, a i = c) : S.scalar c a = 0 := by
  refine S.cost_eq_zero _ _ _ fun _ _ _ hr i => ?_
  rw [lin_unit, h i]
  exact hr ()

lemma scalar_increment [Finite L] [Finite X] (c : Pair) (a : I → Pair) (b : J → Pair)
    (T : Bose R L X) (z : Signal R L X) (w : BoseWeight K L X)
    (hc : T.Taps z c) (ha : ∀ i, T.Taps z (a i)) :
    (T.addTaps b (fun _ => z)).press S.P S.t w + S.scalar c a ≤
      T.press S.P S.t w + S.scalar c (Sum.elim a b) := by
  have h := S.increment (fun _ : Unit => c) a (fun _ _ => 1) b (fun _ _ => 1) T
    (fun _ => z) w (fun _ => hc) (by simpa using ha)
  have he : (Sum.elim (fun _ _ => 1) (fun _ _ => 1) : I ⊕ J → Unit → R) =
      (fun _ _ => 1) := by funext i; cases i <;> rfl
  simpa only [scalar, he, lin_unit] using h

/- Diagonal models factor into one-row models. -/
lemma diagonal {ι : Y → Type} [∀ y, Finite (ι y)] (d : ∀ y, ι y → Pair) :
    S.cost r (fun p : Σ y, ι y => d p.1 p.2) (fun p => coord p.1) =
      ∑ y, S.scalar (r y) (d y) := by
  classical
  induction h : Nat.card Y using Nat.strong_induction_on generalizing Y with
  | ind n ih =>
    cases isEmpty_or_nonempty Y with
    | inl _ => rw [S.cost_empty, Fintype.sum_empty]
    | inr hY =>
      obtain ⟨y⟩ := hY
      let Z := {z // z ≠ y}
      have hlt : Nat.card Z < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hy => hy rfl
      -- Peel off the row y. By induction it suffices to add this
      -- one row as a separate model.
      rw [Fintype.sum_eq_add_sum_subtype_ne _ y,
        ← ih _ hlt (fun z : Z => r z) (fun z => d z) rfl, add_comm]
      symm
      unfold scalar cost
      rw [← S.law.press_addModel, map_one]
      let e : Z ⊕ Unit ≃ Y :=
        (Equiv.optionEquivSumPUnit Z).symm.trans (Equiv.optionSubtypeNe y)
      apply S.law.press_yoneda e (map_one _)
      intro X _ V f hf
      rw [addTaps_embeds_iff, addRows_embeds_iff (hf.comp e.injective),
        model_embeds_iff _ _ _ ((hf.comp e.injective).comp Sum.inl_injective),
        model_embeds_iff _ _ _ hf]
      simp only [lin_coord, lin_unit, Signal.rename_var, Sigma.forall,
        e.surjective.forall, Sum.forall, Unique.forall_iff (α := Unit)]
      rw [and_assoc]
      exact and_and_and_comm

end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Measure/Hyperbolic.lean -/
section

/- ## Scalar calculations for Bose density -/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure

open Real Filter Set
open scoped Topology

/- Projected density. -/
def axis (t x : ℝ) : ℝ := 1 / (4 * t ^ 2 * sinh (x / (2 * t)) ^ 2)

/- Mass above a projection threshold (positive). -/
def tail (t x : ℝ) : ℝ := (1 / (exp (x / t) - 1)) / t

/- Expected hinge at threshold. -/
def potential (t x : ℝ) : ℝ := -log (1 - exp (-(x / t)))

variable {t x : ℝ}

theorem kernel_nonneg (ht : 0 < t) (hx : 0 ≤ x) : 0 ≤ kernel t x := by
  unfold kernel
  have : 0 ≤ sinh (x / (2 * t)) := sinh_nonneg_iff.mpr (by positivity)
  positivity

theorem hasDerivAt_neg_axis (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -axis t x) (2 * π * x * kernel t x) x := by
  have : 0 < sinh (x / (2 * t)) := sinh_pos_iff.mpr (by positivity)
  convert! ((hasDerivAt_const x (1 : ℝ)).div
    (((((hasDerivAt_id' x).div_const (2 * t)).sinh).fun_pow 2).const_mul (4 * t ^ 2))
    (by dsimp; positivity)).neg using 1
  unfold kernel
  field_simp
  ring

theorem hasDerivAt_neg_tail (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -tail t x) (axis t x) x := by
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have hs : 0 < sinh (x / (2 * t)) := sinh_pos_iff.mpr (by positivity)
  convert! (((hasDerivAt_const x (1 : ℝ)).div
    (((hasDerivAt_id' x).div_const t).exp.sub_const 1) he.ne').div_const t).neg using 1
  unfold axis
  field_simp
  rw [sinh_eq, exp_neg, show exp (x / t) = exp (x / (2 * t)) ^ 2 by
    rw [← exp_nat_mul]; congr 1; ring]
  field_simp
  ring

theorem tail_nonneg (ht : 0 < t) (hx : 0 < x) : 0 ≤ tail t x := by
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  unfold tail
  positivity

theorem hasDerivAt_neg_potential (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -potential t x) (tail t x) x := by
  have h : 0 < x / t := by positivity
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr h)
  have he' : 0 < 1 - exp (-(x / t)) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr h))
  simp only [potential, neg_neg]
  convert! (((hasDerivAt_id' x).div_const t).neg.exp.const_sub 1).log he'.ne' using 1
  unfold tail
  dsimp
  field_simp
  rw [exp_neg]
  field_simp

theorem tendsto_axis (ht : 0 < t) : Tendsto (axis t) atTop (𝓝 0) := by
  have hs : Tendsto sinh atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact self_le_sinh_iff.mpr hx
  refine tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by positivity) ?_)
  exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (hs.comp (tendsto_id.atTop_div_const (by positivity)))

theorem tendsto_tail (ht : 0 < t) : Tendsto (tail t) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_atTop_add_const_right _ (-1) (tendsto_exp_atTop.comp (tendsto_id.atTop_div_const ht)))
  unfold tail
  simpa [sub_eq_add_neg] using h.div_const t

theorem tendsto_potential (ht : 0 < t) : Tendsto (potential t) atTop (𝓝 0) := by
  have h := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const ht))
  unfold potential
  simpa using ((h.const_sub 1).log (by norm_num)).neg

/- Hyperbolic Lazarević inequality in the form needed for the sharp bound. -/
private theorem mul_cosh_le (hx : 0 ≤ x) : x ^ 3 * cosh x ≤ sinh x ^ 3 := by
  let r (x : ℝ) := cosh x ^ (1 / 3 : ℝ)
  have rc (x) : r x ^ 3 = cosh x := by
    unfold r
    rw [← rpow_mul_natCast (cosh_pos x).le]; norm_num
  have rp (x) : 0 < r x := rpow_pos_of_pos (cosh_pos x) _
  have rd (x) : HasDerivAt r (sinh x * (1 / 3) * (r x / cosh x)) x := by
    convert! (hasDerivAt_cosh x).rpow_const (p := 1 / 3) (.inl (cosh_pos x).ne') using 1
    rw [rpow_sub_one (cosh_pos x).ne']
  have d (x) : HasDerivAt (fun x => sinh x / r x - x)
      ((r x ^ 2 - 1) ^ 2 * (2 * r x ^ 2 + 1) / (3 * cosh x * r x)) x := by
    convert! ((hasDerivAt_sinh x).div (rd x) (rp x).ne').sub (hasDerivAt_id' x) using 1
    rw [← rc]
    have := rp x
    field_simp
    have h := cosh_sq_sub_sinh_sq x
    rw [← rc] at h
    linear_combination -h
  have h := monotone_of_hasDerivAt_nonneg d (fun x => by have := rp x; dsimp; positivity) hx
  simp only [sinh_zero, zero_div, sub_zero, sub_nonneg] at h
  rw [← rc, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hx (rp x).le) ((le_div_iff₀ (rp x)).mp h) _

theorem kernel_le (ht : 0 < t) (hx : 0 < x) :
    kernel t x ≤ 1 / (π * x ^ 4) := by
  have hy : 0 < x / (2 * t) := by positivity
  have : 0 < sinh (x / (2 * t)) := sinh_pos_iff.mpr hy
  have h := mul_cosh_le hy.le
  unfold kernel
  field_simp at h ⊢
  linear_combination h

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Measure/Projection.lean -/
section

/- # Unit projections and hinge integrals -/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure

open Real Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {t a x : ℝ}

private theorem ftc {f g : ℝ → ℝ}
    (hd : ∀ x ∈ Ici a, HasDerivAt (fun x => -f x) (g x) x)
    (hp : ∀ x ∈ Ioi a, 0 ≤ g x) (hl : Tendsto f atTop (𝓝 0)) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (g x) = ENNReal.ofReal (f a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_deriv_of_nonneg' hd hp hl.neg)
    ((ae_restrict_mem measurableSet_Ioi).mono hp), integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl.neg]
  simp

private theorem radial_sq {f : ℝ → ℝ} (hf : Measurable f) :
    ∫⁻ y : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (f (y ^ 2 + z ^ 2)) =
      ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (2 * π * r * f (r ^ 2)) := by
  rw [← lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (f (p.1 ^ 2 + p.2 ^ 2))) (by fun_prop [kernel]),
    ← Measure.volume_eq_prod, ← lintegral_comp_polarCoord_symm, polarCoord_target]
  simp only [polarCoord_symm_apply, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, smul_eq_mul]
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop [kernel])]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  dsimp only
  rw [setLIntegral_const, volume_Ioo, sub_neg_eq_add, ← two_mul,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π * r), ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π)]
  ac_rfl

private theorem measurable_kernel (t) : Measurable (kernel t) := by
  unfold kernel
  fun_prop [kernel]

private theorem lintegral_kernel (ht : 0 < t) (hx : x ≠ 0) :
    ∫⁻ y : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(x ^ 2 + y ^ 2 + z ^ 2))) =
      ENNReal.ofReal (axis t |x|) := by
  simp_rw [add_assoc]
  rw [radial_sq (f := fun r => kernel t (√(x ^ 2 + r))) (by fun_prop [kernel]),
    ftc (f := fun r => axis t (√(x ^ 2 + r ^ 2)))]
  · simp [sqrt_sq_eq_abs]
  · intro r hr
    have h : 0 < x ^ 2 + r ^ 2 := by positivity
    convert! (hasDerivAt_neg_axis ht (sqrt_pos_of_pos h)).comp r
      ((((hasDerivAt_id' r).fun_pow 2).const_add (x ^ 2)).sqrt h.ne') using 1
    dsimp
    field_simp
  · intro r (hr : 0 < r)
    exact mul_nonneg (by positivity) (kernel_nonneg ht (sqrt_nonneg _))
  · exact (tendsto_axis ht).comp (tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _
      (tendsto_pow_atTop (by decide))))

variable {u : Plane}

private theorem coordinates (hu : ‖u‖ = 1) {f : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ P, f ⟪u, P⟫ (‖P‖ ^ 2) = ∫⁻ x : ℝ, ∫⁻ y : ℝ, f x (x ^ 2 + y ^ 2) := by
  obtain ⟨e, he⟩ : ∃ e : Plane ≃ₗᵢ[ℝ] ℂ, e u = 1 := by
    let e := Complex.orthonormalBasisOneI.repr.symm
    exact ⟨e.trans (ℝ ∙ (e u - 1))ᗮ.reflection, Submodule.reflection_sub (by simp [hu])⟩
  have hm : Measurable (fun p : ℝ × ℝ => f p.1 (p.1 ^ 2 + p.2 ^ 2)) :=
    hf.comp (f := fun p : ℝ × ℝ => (p.1, p.1 ^ 2 + p.2 ^ 2)) (by fun_prop [kernel])
  rw [← lintegral_prod _ hm.aemeasurable, ← Measure.volume_eq_prod,
    ← (Complex.volume_preserving_equiv_real_prod.comp e.measurePreserving).lintegral_comp hm]
  refine lintegral_congr fun P => ?_
  rw [← e.inner_map_map, he, Complex.inner, map_one, mul_one, ← e.norm_map P,
    Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  rfl

theorem measurable_density (t) : Measurable (density t) := by
  unfold density
  fun_prop [kernel]

/- Unit projection has density `axis`. -/
theorem projection (ht : 0 < t) (hu : ‖u‖ = 1)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ P, f ⟪u, P⟫ ∂(bose t) = ∫⁻ x, ENNReal.ofReal (axis t |x|) * f x := by
  rw [bose_def ht, lintegral_withDensity_eq_lintegral_mul _ (measurable_density t) (by fun_prop [kernel])]
  apply (coordinates hu (f := fun x r =>
    (∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(r + z ^ 2)))) * f x) (by fun_prop [kernel])).trans
  apply lintegral_congr_ae
  have : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [this] with x hx
  rw [lintegral_mul_const _ (by fun_prop [kernel]), lintegral_kernel ht hx]

theorem mass (ht : 0 < t) (hu : ‖u‖ = 1) (ha : 0 < a) :
    bose t {P | a < ⟪u, P⟫} = ENNReal.ofReal (tail t a) := by
  have h := projection ht hu (f := (Ioi a).indicator 1) (measurable_one.indicator measurableSet_Ioi)
  simp only [← indicator_comp_right (fun P => ⟪u, P⟫),
    ← indicator_mul_right _ (fun x => ENNReal.ofReal (axis t |x|)), Pi.one_apply, mul_one] at h
  rw [lintegral_indicator measurableSet_Ioi] at h
  refine (lintegral_indicator_one (by measurability)).symm.trans (h.trans ?_)
  apply ftc _ _ (tendsto_tail ht)
  · intro x hx
    rw [abs_of_pos (ha.trans_le hx)]
    exact hasDerivAt_neg_tail ht (ha.trans_le hx)
  · intro x _
    unfold axis
    positivity

private theorem unit_hinge (ht : 0 < t) (hu : ‖u‖ = 1) (ha : 0 < a) :
    ∫⁻ P, ENNReal.ofReal (⟪u, P⟫ - a)⁺ ∂(bose t) = ENNReal.ofReal (potential t a) := by
  rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall fun _ => posPart_nonneg _) (by fun_prop [kernel])]
  calc
    _ = ∫⁻ x in Ioi 0, ENNReal.ofReal (tail t (x + a)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
      simp only [posPart_def, lt_sup_iff, lt_sub_iff_add_lt, hx.not_gt, or_false]
      exact mass ht hu (by positivity)
    _ = _ := by
      rw [ftc (f := fun x => potential t (x + a)), zero_add]
      · intro x hx
        exact (hasDerivAt_neg_potential ht (add_pos_of_nonneg_of_pos hx ha)).comp_add_const x a
      · exact fun _ hx => tail_nonneg ht (add_pos hx ha)
      · exact (tendsto_potential ht).comp (tendsto_atTop_add_const_right _ _ tendsto_id)

theorem lintegral_hinge (ht : 0 < t) (u : Plane) (ha : 0 < a) :
    ∫⁻ P, ENNReal.ofReal (⟪u, P⟫ - a)⁺ ∂(bose t) = ENNReal.ofReal (‖u‖ * potential t (a / ‖u‖)) := by
  by_cases h : u = 0
  · simp [h, posPart_eq_zero.mpr (neg_nonpos.mpr ha.le)]
  have hu : 0 < ‖u‖ := by positivity
  have h1 : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hu.ne']
  rw [ENNReal.ofReal_mul hu.le, ← unit_hinge ht h1 (div_pos ha hu), ← lintegral_const_mul _ (by fun_prop [kernel])]
  refine lintegral_congr fun P => ?_
  simp only [← ENNReal.ofReal_mul hu.le, posPart_def, real_inner_smul_left]
  rw [mul_max_of_nonneg _ _ hu.le, mul_zero, mul_sub, mul_inv_cancel_left₀ hu.ne',
    mul_div_cancel₀ _ hu.ne']

theorem integrable_hinge (t : ℝ) (u : Plane) (ha : 0 < a) :
    Integrable (fun P => (⟪u, P⟫ - a)⁺) (bose t) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [bose_of_nonpos ht]
  refine ⟨by fun_prop [kernel], (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ => posPart_nonneg _)).mpr ?_⟩
  rw [lintegral_hinge ht u ha]
  exact ENNReal.ofReal_lt_top

theorem potential_nonneg (ht : 0 < t) (ha : 0 ≤ a) : 0 ≤ potential t a :=
  neg_nonneg.mpr (log_nonpos
    (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (sub_le_self _ (by positivity)))

theorem integral_hinge (ht : 0 < t) (u : Plane) (ha : 0 < a) :
    ∫ P, (⟪u, P⟫ - a)⁺ ∂(bose t) = ‖u‖ * potential t (a / ‖u‖) := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => posPart_nonneg _) (by fun_prop [kernel]),
    lintegral_hinge ht u ha, ENNReal.toReal_ofReal
      (mul_nonneg (norm_nonneg _) (potential_nonneg ht (by positivity)))]

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure

end

end
