import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part038Existence
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part009FinitePlace
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part023ShearDiskBound

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ValuationSection
section

/-!
# A multiplicative section of the log norm

Precompose the log norm on nonzero complex numbers with the complex
exponential and section the resulting rational-linear map.
-/

section
noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup

open UltrametricAbsoluteValue
variable [HasFullValueGroup]

private theorem exists_splitter :
    ∃ f : ℝ →ₗ[ℚ] ℂ, ∀ x, ν (Complex.exp (f x)) = Real.exp x := by
  have hp (z : ℂ) : 0 < ν (Complex.exp z) := ν.pos (Complex.exp_ne_zero _)
  let q : ℂ →ₗ[ℚ] ℝ := AddMonoidHom.toRatLinearMap {
    toFun := fun z => Real.log (ν (Complex.exp z))
    map_zero' := by simp
    map_add' := by
      intro z w
      simp only [Complex.exp_add, map_mul, Real.log_mul (hp z).ne' (hp w).ne']
  }
  have hs (x : ℝ) : ∃ z, q z = x := by
    obtain ⟨a, ha⟩ := HasFullValueGroup.surj x
    have ha' : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at ha
      exact (Real.exp_ne_zero _) ha.symm
    exact ⟨Complex.log a, show Real.log (ν (Complex.exp _)) = x by
      rw [Complex.exp_log ha', ha, Real.log_exp]⟩
  obtain ⟨f, hf⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  exact ⟨f, fun x =>
    (Real.exp_log (hp _)).symm.trans (congrArg Real.exp (DFunLike.congr_fun hf x))⟩

/-- A chosen homomorphic lift of exp through ν. -/
def exp (r : ℝ) : ℂ := Complex.exp (exists_splitter.choose r)

@[simp] theorem ν_exp (r : ℝ) : ν (exp r) = Real.exp r :=
  exists_splitter.choose_spec _

@[simp] theorem exp_zero : exp 0 = 1 := by simp [exp]

@[simp] theorem exp_ne_zero (r : ℝ) : exp r ≠ 0 :=
  Complex.exp_ne_zero _

theorem exp_add (r s : ℝ) : exp (r + s) = exp r * exp s := by simp [exp, Complex.exp_add]

theorem exp_sub (r s : ℝ) : exp (r - s) = exp r / exp s := by simp [exp, Complex.exp_sub]

theorem exp_neg (r : ℝ) : exp (-r) = (exp r)⁻¹ := by simp [exp, Complex.exp_neg]

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ValuedPresentations
section

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Valued presentations and their maps

Families of presentations indexed by an ultrafilter have controlled row
count relative to the dimension scale and controlled site radius relative
to the growth scale. Literal arrows are witnessed by column operators
with bounded coefficient tensor cost and logarithmic operator norm.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Parameters`,
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Representative`,
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.ArrowLaws`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation
open Filter Topology

/-- A family of temperatures λ (here `t`), nonarchimedean prices, and hub
directions, as the large parameter goes to infinity along an ultrafilter.
We distinguish `eps` (typically the inverse square root of the replication
parameter) from the temperature, which may be even smaller. -/
structure ValuedEnvironment (ι : Type) extends Pace ι where
  t : ι → ℝ
  price : ∀ i, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice ℂ (t i)
  side : ι → Side
  t_le (i) : t i ≤ eps i

variable {ι : Type}

namespace ValuedEnvironment

variable (W : ValuedEnvironment ι)

lemma t_pos (i) : 0 < W.t i := (W.price i).tpos

lemma t_zero : Tendsto W.t W.U (𝓝 0) :=
  squeeze_zero (fun i => (W.t_pos i).le) W.t_le W.eps_zero

/-- Reflect the hub direction. -/
abbrev opp : ValuedEnvironment ι := { W with side i := (W.side i).flip }

@[simp] lemma opp_opp : W.opp.opp = W := by simp [opp]

end ValuedEnvironment
end OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker

open Filter Topology

/-- A bound on expense of a column operator between modems. When
`t` is the parameter λ of the nonarchimedean price, this gives expense
at most 2a: the two budgets are each bounded by a (in bits per unit
site-length for TP, in temperature-scaled nats for norm). -/
structure ValuedColumnCost (t : ℝ) (m n : PortLayout) (E : Matrix n.port m.port ℂ) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  tp : TP ((n.net.map wall).prod (m.net.map wall)) (ThermalPrice.vec E) a
  op : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound E (Real.exp (a / t))

variable {ι : Type}

/-- Presentation representative. -/
structure ValuedPresentation (W : ValuedEnvironment ι) (d : Bulk ι) (X : Frame ι) where
  pp : ∀ i, PP (X i)
  size : W.Mild (fun i => (pp i).size / d i)
  rad : W.Mild (fun i => (pp i).portLayout.rad / W.eps i)

namespace ValuedPresentation

variable {W : ValuedEnvironment ι} {d e : Bulk ι} {X Y Z : Frame ι}

lemma ext {p q : ValuedPresentation W d X} (h : ∀ i, p.pp i = q.pp i) : p = q := by
  cases p
  cases q
  cases funext h
  rfl

/-- Literal arrow: can map solutions by inexpensive column operators
for almost all parameters. -/
def Lit (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (M : Mats Y X) : Prop :=
  ∃ a : ι → ℝ, W.Mild (fun i => a i / W.eps i) ∧ ∀ᶠ i in W.U, ∃ E,
    ValuedColumnCost (W.t i) (p.pp i).portLayout (q.pp i).portLayout E (a i) ∧
    (p.pp i).Action (q.pp i) (M i) E

lemma dim (p : ValuedPresentation W d X) : W.Mild (fun i => X.dim i / d i) :=
  p.size.of_le fun i =>
    div_le_div_of_nonneg_right (p.pp i).dim_le_size (d.pos i).le

/-- Enlarge dimension scale. -/
abbrev rescale (p : ValuedPresentation W d X) (h : W.Fits d e) : ValuedPresentation W e X :=
  ⟨p.pp, p.size.rescale h, p.rad⟩

lemma Lit.rescale {p : ValuedPresentation W d X} {q : ValuedPresentation W d Y} {M : Mats Y X}
    (h : p.Lit q M) (s : W.Fits d e) :
    (p.rescale s).Lit (q.rescale s) M := h

/-- From a family of generators. -/
abbrev ofGen (X : Frame ι) (g : ∀ i, Gen (X i)) (hs : W.Mild (fun i => X.dim i / d i))
    (hr : W.Mild (fun i => (g i).portLayout.rad / W.eps i)) : ValuedPresentation W d X where
  pp i := (g i).pp
  size := by simpa only [PP.size_pp, Frame.dim] using hs
  rad := hr

/-- Single-leg wire, varying position. -/
abbrev wire (W : ValuedEnvironment ι) (X : Reg ι) (y : ι → ℝ)
    (h : W.Mild (fun i => |y i| / W.eps i)) : ValuedPresentation W X.bulk X :=
  ofGen X (fun i => Gen.wire (y i) (X i))
    (by simpa [div_self (X.dim_pos _).ne'] using W.mild_const 1)
    (h.of_le fun i =>
      div_le_div_of_nonneg_right (PortLayout.rad_atom_le ..) (W.eps_pos i).le)

abbrev origin (W : ValuedEnvironment ι) (X : Reg ι) : ValuedPresentation W X.bulk X :=
  wire W X (fun _ => 0) (by simpa using W.mild_const 0)

abbrev reindex (p : ValuedPresentation W d X) (Y : Frame ι) (s : ∀ i, X i ≃ Y i) : ValuedPresentation W d Y where
  pp i := (p.pp i).reindex (s i)
  size := by simpa using p.size
  rad := p.rad

abbrev push (p : ValuedPresentation W d X) (Y : Frame ι) (M : Mats Y X) (h : ∀ i, Surj (M i)) :
    ValuedPresentation W d Y where
  pp i := (p.pp i).push (M i) (h i)
  size := p.size.of_le fun i =>
    div_le_div_of_nonneg_right (PP.size_push_le ..) (d.pos i).le
  rad := p.rad

abbrev pull (q : ValuedPresentation W d Y) (X : Frame ι) (M : Mats Y X) (h : ∀ i, Inj (M i)) :
    ValuedPresentation W d X where
  pp i := (q.pp i).pull (M i) (h i)
  size := by simpa only [PP.size_pull] using q.size
  rad := q.rad

abbrev sum (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) : ValuedPresentation W d (X.sum Y) where
  pp i := (p.pp i).sum (q.pp i)
  size := by simpa [add_div] using p.size.add q.size
  rad := (p.rad.max q.rad).of_le fun i => by
    rw [max_div_div_right (W.eps_pos i).le]
    exact div_le_div_of_nonneg_right (PP.rad_sum_le ..) (W.eps_pos i).le

abbrev merge (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (M : Mats Y X) : ValuedPresentation W d Y :=
  (p.sum q).push Y _ (fun i => Surj.codiag (M i))

abbrev guardAlong (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (M : Mats Y X) : ValuedPresentation W d X :=
  (p.sum q).pull X _ (fun i => Inj.graph (M i))

abbrev prod (p : ValuedPresentation W d X) (q : ValuedPresentation W e Y) : ValuedPresentation W (d * e) (X.prod Y) where
  pp i := (p.pp i).prod (q.pp i)
  size := by
    simpa [div_mul_div_comm] using p.size.mul q.size
      (fun i => div_nonneg (q.pp i).size_nonneg (e.pos i).le)
  rad := (p.rad.max q.rad).of_le fun i => by
    rw [max_div_div_right (W.eps_pos i).le]
    exact div_le_div_of_nonneg_right (PortLayout.rad_prod_le ..) (W.eps_pos i).le

end ValuedPresentation

/-- Scalar matrix for a shift. -/
def dilationₚ (t s : ℝ) (X : Type) [DecidableEq X] : Matrix X X ℂ :=
  (HasFullValueGroup.exp (s / t) : ℂ) • (1 : Matrix X X ℂ)

@[simp] theorem dilation_mulVecₚ (t s : ℝ) {X : Type} [DecidableEq X] [Fintype X]
    (v : X → ℂ) : dilationₚ t s X *ᵥ v = (HasFullValueGroup.exp (s / t) : ℂ) • v := by
  rw [dilationₚ, smul_mulVec, one_mulVec]

lemma Surj.dilationₚ (t s : ℝ) (X : Type) [DecidableEq X] [Fintype X] :
    Surj (dilationₚ t s X) := fun v =>
  ⟨(HasFullValueGroup.exp (s / t) : ℂ)⁻¹ • v, by
    rw [dilation_mulVecₚ]
    exact smul_inv_smul₀ (HasFullValueGroup.exp_ne_zero _) v⟩

abbrev PP.shiftₚ {X : Type} [DecidableEq X] [Fintype X] (p : PP X) (t s : ℝ) : PP X :=
  p.push _ (Surj.dilationₚ t s X)

namespace ValuedPresentation

variable {W : ValuedEnvironment ι} {d : Bulk ι} {X Y : Frame ι}

abbrev shift (p : ValuedPresentation W d X) (s : ℝ) : ValuedPresentation W d X :=
  p.push X _ (fun i => Surj.dilationₚ (W.t i) s (X i))

/-! Unfolding API for pp projection. -/

variable (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (i : ι)

@[simp] theorem sum_pp : (p.sum q).pp i = (p.pp i).sum (q.pp i) := rfl
@[simp] theorem merge_pp (M : Mats Y X) :
    (p.merge q M).pp i = (p.pp i).merge (q.pp i) (M i) := rfl
@[simp] theorem guardAlong_pp (M : Mats Y X) :
    (p.guardAlong q M).pp i = (p.pp i).guardAlong (q.pp i) (M i) := rfl
@[simp] theorem shift_pp (s : ℝ) : (p.shift s).pp i = (p.pp i).shiftₚ (W.t i) s := rfl

@[simp] theorem reindex_pp (s : ∀ i, X i ≃ Y i) :
    (p.reindex Y s).pp i = (p.pp i).reindex (s i) := rfl
@[simp] theorem push_pp (M : Mats Y X) (h : ∀ i, Surj (M i)) :
    (p.push Y M h).pp i = (p.pp i).push (M i) (h i) := rfl
@[simp] theorem pull_pp (M : Mats Y X) (h : ∀ i, Inj (M i)) :
    (q.pull X M h).pp i = (q.pp i).pull (M i) (h i) := rfl
@[simp] theorem prod_pp {e} (r : ValuedPresentation W e Y) :
    (p.prod r).pp i = (p.pp i).prod (r.pp i) := rfl
@[simp] theorem rescale_pp {e} (h : W.Fits d e) : (p.rescale h).pp i = p.pp i := rfl

@[simp] theorem ofGen_pp (g : ∀ i, Gen (X i)) hs hr :
    (ofGen (W := W) (d := d) X g hs hr).pp i = (g i).pp := rfl

@[simp] theorem wire_pp (R : Reg ι) (y : ι → ℝ) h :
    (wire W R y h).pp i = PP.wire (y i) (R i) := rfl

@[simp] theorem origin_pp (R : Reg ι) :
    (origin W R).pp i = PP.wire 0 (R i) := rfl

end ValuedPresentation
end OAI.NumberTheory.Transcendence.Schanuel.Presentation

/-!
# Elementary literal-arrow calculus for cloud representatives

`ValuedArrowLaws` is an assembly interface containing composition and the
elementary universal properties. No volume is involved.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker

variable {ι : Type} {W : ValuedEnvironment ι} {d : Bulk ι} {X Y Z : Frame ι}

/-- Elementary laws at one scale. -/
structure ValuedArrowLawsAt (W : ValuedEnvironment ι) (d : Bulk ι) : Prop where
  zero {X Y : Frame ι} (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) : p.Lit q 0
  scalar {X : Frame ι} (p : ValuedPresentation W d X) (c : ι → ℂ) (hc : ∀ i, ν (c i) ≤ 1) :
    p.Lit p (fun i => c i • (1 : Matrix (X i) (X i) ℂ))
  comp {X Y Z : Frame ι} {p : ValuedPresentation W d X} {q : ValuedPresentation W d Y} {r : ValuedPresentation W d Z}
    {N : Mats Z Y} {M : Mats Y X} :
    q.Lit r N → p.Lit q M → p.Lit r (fun i => N i * M i)
  rows {X Y Z : Frame ι} {p : ValuedPresentation W d X} {q : ValuedPresentation W d Y} {r : ValuedPresentation W d Z}
    {M : Mats Y X} {N : Mats Z X} :
    p.Lit (q.sum r) (fun i => fromRows (M i) (N i)) ↔ p.Lit q M ∧ p.Lit r N
  cols {X Y Z : Frame ι} {p : ValuedPresentation W d X} {q : ValuedPresentation W d Y} {r : ValuedPresentation W d Z}
    {M : Mats Z X} {N : Mats Z Y} :
    (p.sum q).Lit r (fun i => fromCols (M i) (N i)) ↔ p.Lit r M ∧ q.Lit r N

class ValuedArrowLaws : Prop where
  identity {t : ℝ} (m : PortLayout) [DecidableEq m.port] :
    ValuedColumnCost t m m 1 0
  laws {ι : Type} {W : ValuedEnvironment ι} {d : Bulk ι} : ValuedArrowLawsAt W d

namespace ValuedPresentation

open Filter

variable {p : ValuedPresentation W d X} {q : ValuedPresentation W d Y} {r : ValuedPresentation W d Z}
  {M : Mats Y X} {N : Mats Z Y}

lemma Lit.congr {M' : Mats Y X} (h : p.Lit q M)
    (e : ∀ᶠ i in W.U, M i = M' i) : p.Lit q M' := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,(h.and e).mono fun i hi => by rw [← hi.2]; exact hi.1⟩

lemma lit_of_cost_zero
    (h : ∀ i, ∃ E, ValuedColumnCost (W.t i) (p.pp i).portLayout (q.pp i).portLayout E 0 ∧
        (p.pp i).Action (q.pp i) (M i) E) :
    p.Lit q M :=
  ⟨fun _ => 0, by simpa using W.mild_const 0, .of_forall h⟩

lemma push_lit {hm : ∀ i, Surj (M i)} :
    (p.push Y M hm).Lit r N ↔ p.Lit r (fun i => N i * M i) := by
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨a,ha,h.mono ?_⟩
    rintro i ⟨E,hE,h⟩
    refine ⟨E,hE,fun v x hx => ?_⟩
    rw [← mulVec_mulVec]
    exact h ((PP.sol_push _ _ (hm i) ..).mpr ⟨_,hx,rfl⟩)
  · rintro ⟨a,ha,h⟩
    refine ⟨a,ha,h.mono ?_⟩
    rintro i ⟨E,hE,h⟩
    refine ⟨E,hE,fun v y hy => ?_⟩
    obtain ⟨x,hx,rfl⟩ := (PP.sol_push (p.pp i) _ (hm i) ..).mp hy
    rw [mulVec_mulVec]
    exact h hx

lemma lit_pull {hn : ∀ i, Inj (N i)} :
    p.Lit (r.pull Y N hn) M ↔ p.Lit r (fun i => N i * M i) := by
  simp only [Lit, pull_pp, PP.Action, PP.sol_pull, mulVec_mulVec]


variable [ValuedArrowLaws]

lemma lit_zero (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) : p.Lit q 0 :=
  ValuedArrowLaws.laws.zero p q

lemma Lit.comp (h : q.Lit r N) (k : p.Lit q M) :
    p.Lit r (fun i => N i * M i) := ValuedArrowLaws.laws.comp h k

lemma lit_one (p : ValuedPresentation W d X) : p.Lit p 1 := by
  simpa using! ValuedArrowLaws.laws.scalar p (fun _ => 1) (by simp)

lemma lit_rows {T : Mats Z X} :
    p.Lit (q.sum r) (fun i => fromRows (M i) (T i)) ↔ p.Lit q M ∧ p.Lit r T :=
  ValuedArrowLaws.laws.rows

lemma lit_cols {T : Mats Z X} :
    (p.sum q).Lit r (fun i => fromCols (T i) (N i)) ↔ p.Lit r T ∧ q.Lit r N :=
  ValuedArrowLaws.laws.cols

lemma Lit.add {T : Mats Y X} (h : p.Lit q M) (k : p.Lit q T) :
    p.Lit q (M + T) := by
  simpa [fromCols_mul_fromRows] using!
    (lit_cols.mpr ⟨h,k⟩).comp (lit_rows.mpr ⟨lit_one p,lit_one p⟩)

lemma Lit.neg (h : p.Lit q M) : p.Lit q (-M) := by
  simpa using! h.comp (ValuedArrowLaws.laws.scalar p (fun _ => -1) (by simp))

lemma lit_push (p : ValuedPresentation W d X) (Y : Frame ι) (M : Mats Y X)
    (hm : ∀ i, Surj (M i)) : p.Lit (p.push Y M hm) M := by
  simpa using push_lit.mp (lit_one (p.push Y M hm))

lemma pull_lit (q : ValuedPresentation W d Y) (X : Frame ι) (M : Mats Y X)
    (hm : ∀ i, Inj (M i)) : (q.pull X M hm).Lit q M := by
  simpa using lit_pull.mp (lit_one (q.pull X M hm))

lemma merge_lit :
    (p.merge q M).Lit r N ↔ p.Lit r (fun i => N i * M i) ∧ q.Lit r N := by
  simp only [merge, push_lit, mul_fromCols, Matrix.mul_one, lit_cols]

lemma lit_guardAlong :
    p.Lit (q.guardAlong r N) M ↔ p.Lit q M ∧ p.Lit r (fun i => N i * M i) := by
  simp only [guardAlong, lit_pull, fromRows_mul, Matrix.one_mul, lit_rows]

lemma lit_merge_left (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (M : Mats Y X) :
    p.Lit (p.merge q M) M := by
  simpa using (merge_lit.mp (lit_one (p.merge q M))).1

lemma lit_merge_right (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (M : Mats Y X) :
    q.Lit (p.merge q M) 1 := (merge_lit.mp (lit_one (p.merge q M))).2

lemma guardAlong_lit_left (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (M : Mats Y X) :
    (p.guardAlong q M).Lit p 1 :=
  (lit_guardAlong.mp (lit_one (p.guardAlong q M))).1

lemma guardAlong_lit_right (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (M : Mats Y X) :
    (p.guardAlong q M).Lit q M := by
  simpa using (lit_guardAlong.mp (lit_one (p.guardAlong q M))).2

lemma Lit.pre {p' : ValuedPresentation W d X} (h : p.Lit q M) (k : p'.Lit p 1) :
    p'.Lit q M := by simpa using h.comp k

lemma Lit.post {q' : ValuedPresentation W d Y} (h : p.Lit q M) (k : q.Lit q' 1) :
    p.Lit q' M := by simpa using k.comp h

end ValuedPresentation

section

variable {A B : Type} [Fintype A] [DecidableEq A]

omit [Fintype A] in
@[simp] lemma dilation_zeroₚ (t : ℝ) :
    dilationₚ t 0 A = 1 := by simp [dilationₚ]

lemma dilation_mulₚ [Fintype B] [DecidableEq B] (t s : ℝ) (M : Matrix B A ℂ) :
    dilationₚ t s B * M = M * dilationₚ t s A := by
  simp [dilationₚ]

lemma dilation_compₚ (t s u : ℝ) :
    dilationₚ t u A * dilationₚ t s A = dilationₚ t (s + u) A := by
  simp [dilationₚ, add_div, HasFullValueGroup.exp_add, smul_smul]

end

lemma ValuedPresentation.lit_shift [ValuedArrowLaws] (p : ValuedPresentation W d X) {s t : ℝ} (h : s ≤ t) :
    (p.shift s).Lit (p.shift t) 1 := by
  rw [ValuedPresentation.shift, ValuedPresentation.push_lit]
  have hs : p.Lit p (fun i => dilationₚ (W.t i) (s - t) (X i)) := by
    apply ValuedArrowLaws.laws.scalar
    intro i
    rw [HasFullValueGroup.ν_exp, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (W.t_pos i).le
  simpa [ValuedPresentation.shift, dilation_compₚ] using
    (p.lit_push X _ (fun i => Surj.dilationₚ (W.t i) t _)).comp hs

end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.GeneratorVolume
section

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Volumes of generators over a valued field

Hold the port layout, coefficient matrix, temperature and direction fixed.
The normalized log cost of realizing the generator at distance tending to
infinity defines the volume. Multiplying by the number of rows gives the total.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Volume`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor ThermalPrice Filter Topology
open scoped Classical

structure ValuedVolumeData where
  /-- λ, thermal parameter -/
  t : ℝ
  price : NonarchimedeanPrice ℂ t
  side : Side

def ValuedVolumeData.flip (b : ValuedVolumeData) : ValuedVolumeData := { b with side := b.side.flip }
def ValuedVolumeData.hub (b : ValuedVolumeData) (h : ℝ) : Plane := b.side.hub h

theorem ValuedVolumeData.tpos (b : ValuedVolumeData) : 0 < b.t := b.price.tpos

@[simp] theorem ValuedVolumeData.flip_t (b : ValuedVolumeData) : b.flip.t = b.t := rfl
@[simp] theorem ValuedVolumeData.flip_price (b : ValuedVolumeData) : b.flip.price = b.price := rfl
@[simp] theorem ValuedVolumeData.flip_side (b : ValuedVolumeData) : b.flip.side = b.side.flip := rfl

@[simp] theorem ValuedVolumeData.flip_flip (b : ValuedVolumeData) : b.flip.flip = b := by simp [ValuedVolumeData.flip]

namespace Gen

variable {X : Type}

/-- Exponential price at a finite hub. -/
def faceₚ (g : Gen X) [Finite X] (b : ValuedVolumeData) (h : ℝ) : ℝ :=
  if _ : Nonempty X then
    b.price.ρ (g.portLayout.scene (b.hub h) X) (vec g.mat)
  else 0

/-- Prelimit expression. -/
def feeₚ (g : Gen X) [Fintype X] (b : ValuedVolumeData) (h : ℝ) : ℝ :=
  Real.log (g.faceₚ b h) - h * Real.log (Fintype.card X)

/-- Volume per dimension, infimum along the hub line; zero for empty register. -/
def volₚ (g : Gen X) [Fintype X] (b : ValuedVolumeData) : ℝ :=
  ⨅ h, g.feeₚ b h

/-- Total volume. -/
def totalₚ (g : Gen X) [Fintype X] (b : ValuedVolumeData) : ℝ :=
  Fintype.card X * g.volₚ b

variable (g : Gen X) (b : ValuedVolumeData) (h : ℝ)

theorem face_eqₚ [Finite X] [Nonempty X] :
    g.faceₚ b h = b.price.ρ (g.portLayout.scene (b.hub h) X) (vec g.mat) :=
  dite_eq_left ‹_›

theorem face_posₚ [Finite X] [Nonempty X] : 0 < g.faceₚ b h := by
  rw [face_eqₚ]
  exact b.price.pos _ g.vec_ne

theorem face_emptyₚ [Finite X] [IsEmpty X] : g.faceₚ b h = 0 := by
  rw [faceₚ, dite_eq_right (not_nonempty_iff.mpr ‹_›)]

variable [Fintype X]

theorem fee_emptyₚ [IsEmpty X] : g.feeₚ b h = 0 := by
  simp [feeₚ, face_emptyₚ]

theorem vol_emptyₚ [IsEmpty X] : g.volₚ b = 0 := by
  simp [volₚ, fee_emptyₚ]

theorem total_emptyₚ [IsEmpty X] : g.totalₚ b = 0 := by
  simp [totalₚ]

theorem fee_massₚ {w : ℝ} (hw : 0 < w) :
    SumAsymptotics.mass (Fintype.card X) (g.feeₚ b h) w h = g.faceₚ b h ^ w⁻¹ := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [face_emptyₚ, Real.zero_rpow, hw.ne']
  · exact SumAsymptotics.mass_rpow (by positivity) (g.face_posₚ b h) hw

end Gen

end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ColumnCosts
section

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Cost bounds for column operations

Composition is subadditive by tensor contraction. For sums, the bound uses the
diameter of the wall segment and a term proportional to the temperature.
Separating summands by tags incurs no cost.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker

namespace ValuedColumnCost

variable {t a b : ℝ} {m n k : PortLayout} {E : Matrix n.port m.port ℂ}

lemma mono (h : ValuedColumnCost t m n E a) (ht : 0 < t) (he : a ≤ b) : ValuedColumnCost t m n E b :=
  ⟨h.nonneg.trans he,h.tp.mono he,h.op.mono (by gcongr)⟩

lemma norm_le (h : ValuedColumnCost t m n E a) : matrixMaxNorm E ≤ Real.exp (a / t) :=
  (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.entrywiseNormBound_iff ..).mp h.op

lemma tpBank (h : ValuedColumnCost t m n E a) : TP (n.bank.prod m.bank) (ThermalPrice.vec E) a := h.tp

lemma zero (t : ℝ) (m n : PortLayout) : ValuedColumnCost t m n 0 0 where
  nonneg := le_rfl
  tp := TP.zero _ _
  op := by simp [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.entrywiseNormBound_iff]

lemma of_pure (t : ℝ) (ho : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound E 1) (hp : (n.bank.prod m.bank).Pure (ThermalPrice.vec E)) :
    ValuedColumnCost t m n E 0 :=
  ⟨le_rfl,hp.tp,by simpa using ho⟩

lemma one (t : ℝ) (m : PortLayout) [DecidableEq m.port] : ValuedColumnCost t m m 1 0 := by
  apply of_pure _ OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.one
  unfold ThermalPrice.vec
  simp only [Matrix.one_apply]
  exact Layout.pure_eq (m.bank.local_fst m.bank) (m.bank.local_snd m.bank)

lemma atom (t y : ℝ) {X Y : Type} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] {E : Matrix Y X ℂ} (he : matrixMaxNorm E ≤ 1) :
    ValuedColumnCost t (.atom y X) (.atom y Y) E 0 := by
  apply of_pure _ ((OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.entrywiseNormBound_iff E _).mpr he)
  rw [PortLayout.atom_bank, PortLayout.atom_bank]
  apply Layout.At.pure (s := wall y)
  exact fun _ _ h => congrArg _ (Prod.ext (h.1 rfl) (h.2 rfl))

lemma smul (h : ValuedColumnCost t m n E a) {c : ℂ} (hc : ν c ≤ 1) : ValuedColumnCost t m n (c • E) a where
  nonneg := h.nonneg
  tp := h.tp.smul c
  op := by
    rw [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.entrywiseNormBound_iff, matrixMaxNorm_smul]
    exact (mul_le_of_le_one_left (matrixMaxNorm_nonneg _) hc).trans h.norm_le

lemma neg (h : ValuedColumnCost t m n E a) : ValuedColumnCost t m n (-E) a := by
  simpa using h.smul (c := -1) (by simp)

lemma transpose (h : ValuedColumnCost t m n E a) : ValuedColumnCost t n m Eᵀ a where
  nonneg := h.nonneg
  tp := h.tp.pull (f := Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩)
  op := h.op.transpose

lemma mul {F : Matrix m.port k.port ℂ} (h : ValuedColumnCost t m n E a) (g : ValuedColumnCost t k m F b) :
    ValuedColumnCost t k n (E * F) (a + b) where
  nonneg := add_nonneg h.nonneg g.nonneg
  tp := by
    let L := (n.bank.prod k.bank).prod m.bank
    have he : L.Local (n.bank.prod m.bank) (fun p => (p.1.1,p.2)) :=
      fun _ _ _ h => ⟨h.1.1,h.2⟩
    have hf : L.Local (m.bank.prod k.bank) (fun p => (p.2,p.1.2)) :=
      fun _ _ _ h => ⟨h.2,h.1.2⟩
    exact ((h.tpBank.pull he).mul (g.tpBank.pull hf)).contract
  op := by
    rw [add_div, Real.exp_add]
    exact h.op.mul g.op

lemma sum' {I : Type} [Fintype I] [Nonempty I] {F : I → Matrix n.port m.port ℂ} {r : ℝ}
    (ht : 0 < t) (htr : t ≤ r) (hr : 2 * max n.rad m.rad ≤ r)
    (h : ∀ i, ValuedColumnCost t m n (F i) a) : ValuedColumnCost t m n (∑ i, F i) (a + r * bits I) where
  nonneg := add_nonneg (h Classical.ofNonempty).nonneg
    (mul_nonneg (ht.le.trans htr) (bits_nonneg _))
  tp := (TP.sum ((n.pairWidth m).mono hr) (fun i => (h i).tpBank)).congr
    (fun _ => (Matrix.sum_apply ..).symm)
  op := (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.sum_same _ (Real.exp_pos _).le (fun i _ => (h i).op)).mono (by
    gcongr
    exact le_add_of_nonneg_right (mul_nonneg (ht.le.trans htr) (bits_nonneg _)))

lemma sum {I : Type} [Fintype I] [Nonempty I] {F : I → Matrix n.port m.port ℂ}
    (ht : 0 < t) (h : ∀ i, ValuedColumnCost t m n (F i) a) :
    ValuedColumnCost t m n (∑ i, F i) (a + (2 * max m.rad n.rad + t) * bits I) := by
  have hr : 0 ≤ max m.rad n.rad := le_max_of_le_left m.rad_nonneg
  exact sum' ht (le_add_of_nonneg_left (by positivity))
    (by rw [max_comm]; exact le_add_of_nonneg_right ht.le) h

lemma add {F : Matrix n.port m.port ℂ}
    (h : ValuedColumnCost t m n E a) (g : ValuedColumnCost t m n F b) (ht : 0 < t) :
    ValuedColumnCost t m n (E + F) (max a b + (2 * max m.rad n.rad + t)) := by
  have k : ∀ i : Bool, ValuedColumnCost t m n (bif i then E else F) (max a b)
    | false => g.mono ht (le_max_right ..)
    | true => h.mono ht (le_max_left ..)
  simpa using sum ht k

end ValuedColumnCost

lemma probe_opₚ {X Y : Type} (f : X → Y) : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound (probe f) 1 :=
  OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.one.submatrix _ _

lemma ValuedColumnCost.probe (t : ℝ) {m n : PortLayout} {f : m.port → n.port}
    (hl : m.net.Local n.net f) :
    ValuedColumnCost t n m (probe f) 0 :=
  .of_pure t (probe_opₚ f) (probe_pure (hl.map wall))

variable {I : Type} [Fintype I] [Nonempty I]

lemma ValuedColumnCost.tagOut (t : ℝ) (m : I → PortLayout) (i : I) :
    ValuedColumnCost t (PortLayout.sigma m) (m i) (PortLayout.tagOut m i) 0 :=
  .probe t (PortLayout.tag_local m i)

lemma ValuedColumnCost.tagIn (t : ℝ) (m : I → PortLayout) (i : I) :
    ValuedColumnCost t (m i) (PortLayout.sigma m) (PortLayout.tagIn m i) 0 :=
  (tagOut ..).transpose

open Filter
variable {ι : Type} {W : ValuedEnvironment ι} {d : Bulk ι} {X Y Z : Frame ι}

lemma ValuedEnvironment.mild_t (W : ValuedEnvironment ι) : W.Mild (fun i => W.t i / W.eps i) :=
  (W.mild_const 1).of_le fun i => (div_le_one (W.eps_pos i)).mpr (W.t_le i)

namespace ValuedPresentation

variable {p : ValuedPresentation W d X} {q : ValuedPresentation W d Y} {r : ValuedPresentation W d Z}
  {M M' : Mats Y X} {N : Mats Z Y} {T : Mats Z X}

private lemma lit_comp_proof (h : q.Lit r N) (g : p.Lit q M) :
    p.Lit r (fun i => N i * M i) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,g⟩ := g
  refine ⟨fun i => a i + b i, by simpa [add_div] using ha.add hb, ?_⟩
  filter_upwards [h,g]
  rintro i ⟨E,hE,h⟩ ⟨F,hF,g⟩
  exact ⟨_,hE.mul hF,h.mul g⟩

private lemma lit_add_proof (h : p.Lit q M) (g : p.Lit q M') :
    p.Lit q (fun i => M i + M' i) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,g⟩ := g
  refine ⟨fun i => max (a i) (b i) +
    (2 * max (p.pp i).portLayout.rad (q.pp i).portLayout.rad + W.t i), ?_, ?_⟩
  · simp only [add_div, mul_div_assoc, ← max_div_div_right (W.eps_pos _).le]
    exact (ha.max hb).add (((p.rad.max q.rad).const_mul (by norm_num)).add W.mild_t)
  · filter_upwards [h,g]
    rintro i ⟨E,hE,h⟩ ⟨F,hF,g⟩
    exact ⟨_,hE.add hF (W.t_pos i),h.add g⟩

lemma lit_sum_fst (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) :
    (p.sum q).Lit p (fun _ => fromCols 1 0) :=
  lit_of_cost_zero fun i => ⟨_,
    ValuedColumnCost.tagOut _ ((p.pp i).pairLayout (q.pp i)) false, PP.sum_fst ..⟩

lemma lit_sum_snd (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) :
    (p.sum q).Lit q (fun _ => fromCols 0 1) :=
  lit_of_cost_zero fun i => ⟨_,
    ValuedColumnCost.tagOut _ ((p.pp i).pairLayout (q.pp i)) true, PP.sum_snd ..⟩

lemma lit_sum_inl (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) :
    p.Lit (p.sum q) (fun _ => fromRows 1 0) :=
  lit_of_cost_zero fun i => ⟨_,
    ValuedColumnCost.tagIn _ ((p.pp i).pairLayout (q.pp i)) false, PP.sum_inl ..⟩

lemma lit_sum_inr (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) :
    q.Lit (p.sum q) (fun _ => fromRows 0 1) :=
  lit_of_cost_zero fun i => ⟨_,
    ValuedColumnCost.tagIn _ ((p.pp i).pairLayout (q.pp i)) true, PP.sum_inr ..⟩

private lemma lit_rows_proof :
    p.Lit (q.sum r) (fun i => fromRows (M i) (T i)) ↔ p.Lit q M ∧ p.Lit r T := by
  constructor
  · intro h
    exact ⟨by simpa [fromCols_mul_fromRows] using lit_comp_proof (lit_sum_fst q r) h,
           by simpa [fromCols_mul_fromRows] using lit_comp_proof (lit_sum_snd q r) h⟩
  · rintro ⟨h,g⟩
    refine (lit_add_proof (lit_comp_proof (lit_sum_inl q r) h)
      (lit_comp_proof (lit_sum_inr q r) g)).congr (.of_forall fun i => ?_)
    ext (_|_) <;> simp [fromRows_mul]

private lemma lit_cols_proof :
    (p.sum q).Lit r (fun i => fromCols (T i) (N i)) ↔ p.Lit r T ∧ q.Lit r N := by
  constructor
  · intro h
    exact ⟨by simpa [fromCols_mul_fromRows] using lit_comp_proof h (lit_sum_inl p q),
           by simpa [fromCols_mul_fromRows] using lit_comp_proof h (lit_sum_inr p q)⟩
  · rintro ⟨h,g⟩
    refine (lit_add_proof (lit_comp_proof h (lit_sum_fst p q))
      (lit_comp_proof g (lit_sum_snd p q))).congr (.of_forall fun i => ?_)
    ext x (_|_) <;> simp [mul_fromCols]

end ValuedPresentation

theorem ValuedArrowLaws.sound : ValuedArrowLaws where
  identity _ _ := ValuedColumnCost.one ..
  laws := {
    zero _ _ := ValuedPresentation.lit_of_cost_zero fun _ => ⟨_,ValuedColumnCost.zero ..,PP.action_zero ..⟩
    scalar _ _ hc := ValuedPresentation.lit_of_cost_zero fun i =>
      ⟨_,(ValuedColumnCost.one ..).smul (hc i),(PP.action_one _).smul _⟩
    comp := ValuedPresentation.lit_comp_proof
    rows := ValuedPresentation.lit_rows_proof
    cols := ValuedPresentation.lit_cols_proof }

end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end
end
