import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Sym.Card
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part013Grid
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part040Spec
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Shape
section

/-!
# The four-site outer interface for P6

Tensor arrays, local maps, restrictions, in coordinates. We work over arbitrary
commutative semirings (eventually polynomial rings). The parameterization of restriction
maps is used for universal-coefficient arguments: all local entries independently
variable.

This is just a convenience wrapper keyed to sites W, A, B, C. For pricing we'll
use the common Tensor library (ShapePrice).

* `Shape`: format. `T : X.Idx → R`: tensor of shape X.
* `Shape.act`: apply tuple of local maps (in `X.Local Y R`).
* `Shape.Res T U` when T can realize U (U is a restriction of T).
* `Shape.tmul`: tensor product grouping at the sites, on shape `X.prod Y`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

structure Shape where
  W : Type
  A : Type
  B : Type
  C : Type
  [finW : Fintype W]
  [finA : Fintype A]
  [finB : Fintype B]
  [finC : Fintype C]

namespace Shape

instance fieldbpi28p0 : OAI.piProjectionType (@finW) := @finW
instance fieldbpi28p1 : OAI.piProjectionType (@finA) := @finA
instance fieldbpi28p2 : OAI.piProjectionType (@finB) := @finB
instance fieldbpi28p3 : OAI.piProjectionType (@finC) := @finC

abbrev Idx (X : Shape) := X.W × X.A × X.B × X.C

abbrev Param (X Y : Shape) :=
  X.W × Y.W ⊕ X.A × Y.A ⊕ X.B × Y.B ⊕ X.C × Y.C

abbrev Local (X Y : Shape) (R : Type) := X.Param Y → R

variable {X Y Z X' Y' Z' : Shape} {R S : Type}

namespace Local

/-- Assemble a family of local maps from four matrices (indexed input, output). -/
def mk (w : X.W → Y.W → R) (a : X.A → Y.A → R) (b : X.B → Y.B → R) (c : X.C → Y.C → R) :
    X.Local Y R :=
  Sum.elim (Function.uncurry w) <| Sum.elim (Function.uncurry a) <|
    Sum.elim (Function.uncurry b) (Function.uncurry c)

def w (p : X.Local Y R) (i : X.W) (j : Y.W) : R :=
  p (.inl (i, j))

def a (p : X.Local Y R) (i : X.A) (j : Y.A) : R :=
  p (.inr (.inl (i, j)))

def b (p : X.Local Y R) (i : X.B) (j : Y.B) : R :=
  p (.inr (.inr (.inl (i, j))))

def c (p : X.Local Y R) (i : X.C) (j : Y.C) : R :=
  p (.inr (.inr (.inr (i, j))))

section
variable (w : X.W → Y.W → R) (a : X.A → Y.A → R) (b : X.B → Y.B → R) (c : X.C → Y.C → R)

@[simp] theorem w_mk : (mk w a b c).w = w := rfl
@[simp] theorem a_mk : (mk w a b c).a = a := rfl
@[simp] theorem b_mk : (mk w a b c).b = b := rfl
@[simp] theorem c_mk : (mk w a b c).c = c := rfl
end

end Local

section act

variable [CommSemiring R]

def Local.kernel (p : X.Local Y R) (x : X.Idx) (y : Y.Idx) : R :=
  p.w x.1 y.1 * p.a x.2.1 y.2.1 * p.b x.2.2.1 y.2.2.1 * p.c x.2.2.2 y.2.2.2

def act (p : X.Local Y R) (T : X.Idx → R) (y : Y.Idx) : R :=
  ∑ x, T x * p.kernel x y

def Res (T : X.Idx → R) (U : Y.Idx → R) : Prop :=
  ∃ p : X.Local Y R, U = act p T

section map
variable [CommSemiring S] (f : R →+* S) (p : X.Local Y R) (T : X.Idx → R)

theorem map_kernel (x y) : f (p.kernel x y) = Local.kernel (f ∘ p) x y := by
  simp only [Local.kernel, map_mul]
  rfl

theorem map_act (y) : f (act p T y) = act (f ∘ p) (f ∘ T) y := by
  simp only [act, map_sum, map_mul, map_kernel, Function.comp_apply]

theorem Res.map {T : X.Idx → R} {U : Y.Idx → R} (h : Res T U) :
    Res (f ∘ T) (f ∘ U) := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨_, funext (map_act f q T)⟩

end map

/-- Composition; left map applied first. -/
def Local.thenMap (p : X.Local Y R) (q : Y.Local Z R) : X.Local Z R :=
  .mk
    (fun i k => ∑ j, p.w i j * q.w j k)
    (fun i k => ∑ j, p.a i j * q.a j k)
    (fun i k => ∑ j, p.b i j * q.b j k)
    (fun i k => ∑ j, p.c i j * q.c j k)

private theorem pair_factor {I J : Type} [Fintype I] [Fintype J] (f : I → R) (g : J → R) :
    (∑ i, f i) * ∑ j, g j = ∑ p : I × J, f p.1 * g p.2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]

theorem Local.kernel_thenMap (p : X.Local Y R) (q : Y.Local Z R)
    (x : X.Idx) (z : Z.Idx) :
    (p.thenMap q).kernel x z = ∑ y, p.kernel x y * q.kernel y z := by
  simp only [kernel, thenMap, w_mk, a_mk, b_mk, c_mk]
  rw [mul_assoc, mul_assoc, pair_factor, pair_factor, pair_factor]
  refine Finset.sum_congr rfl fun y _ => ?_
  ac_rfl

theorem act_thenMap (p : X.Local Y R) (q : Y.Local Z R) (T : X.Idx → R) :
    act (p.thenMap q) T = act q (act p T) := by
  funext z
  simp only [act, Local.kernel_thenMap, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem Res.trans {T : X.Idx → R} {U : Y.Idx → R} {V : Z.Idx → R}
    (h : Res T U) (h' : Res U V) : Res T V := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, rfl⟩ := h'
  exact ⟨_, (act_thenMap p q T).symm⟩

open Classical in
/-- Local selector from each leg to a source leg value, with a weight. -/
theorem res_select (T : X.Idx → R)
    (w : Y.W → X.W) (kw : Y.W → R)
    (a : Y.A → X.A) (ka : Y.A → R)
    (b : Y.B → X.B) (kb : Y.B → R)
    (c : Y.C → X.C) (kc : Y.C → R) :
    Res T (fun y : Y.Idx =>
      T (w y.1, a y.2.1, b y.2.2.1, c y.2.2.2) *
        (kw y.1 * ka y.2.1 * kb y.2.2.1 * kc y.2.2.2)) := by
  let p : X.Local Y R := .mk
    (fun i j => if i = w j then kw j else 0)
    (fun i j => if i = a j then ka j else 0)
    (fun i j => if i = b j then kb j else 0)
    (fun i j => if i = c j then kc j else 0)
  refine ⟨p, funext fun y => Eq.symm ?_⟩
  simp [act, Fintype.sum_prod_type, Local.kernel, p, ite_mul, mul_ite]

theorem res_pull {T : X.Idx → R} {U : Y.Idx → R}
    (w : Y.W → X.W) (a : Y.A → X.A) (b : Y.B → X.B) (c : Y.C → X.C)
    (h : ∀ y : Y.Idx, U y = T (w y.1, a y.2.1, b y.2.2.1, c y.2.2.2)) : Res T U := by
  rw [show U = _ from funext h]
  simpa only [mul_one] using
    res_select T (Y := Y) w (fun _ => 1) a (fun _ => 1) b (fun _ => 1) c (fun _ => 1)

theorem res_refl (T : X.Idx → R) : Res T T :=
  res_pull id id id id (fun _ => rfl)

end act

/-- Joint outer format (product with legs paired). -/
abbrev prod (X Y : Shape) : Shape :=
  ⟨X.W × Y.W, X.A × Y.A, X.B × Y.B, X.C × Y.C⟩

/-- Interpret a joint assignment as a pair. -/
def split (X Y : Shape) : (X.prod Y).Idx ≃ X.Idx × Y.Idx where
  toFun z :=
    ((z.1.1, z.2.1.1, z.2.2.1.1, z.2.2.2.1),
     (z.1.2, z.2.1.2, z.2.2.1.2, z.2.2.2.2))
  invFun p :=
    ((p.1.1, p.2.1), (p.1.2.1, p.2.2.1), (p.1.2.2.1, p.2.2.2.1), (p.1.2.2.2, p.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def pair (x : X.Idx) (y : Y.Idx) : (X.prod Y).Idx :=
  (split X Y).symm (x, y)

def tmul [Mul R] (T : X.Idx → R) (U : Y.Idx → R) (z : (X.prod Y).Idx) : R :=
  T (split X Y z).1 * U (split X Y z).2

@[simp] theorem tmul_pair [Mul R] (T : X.Idx → R) (U : Y.Idx → R) (x y) :
    tmul T U (pair x y) = T x * U y := rfl

theorem sum_pair [AddCommMonoid R] (f : (X.prod Y).Idx → R) :
    ∑ z, f z = ∑ x, ∑ y, f (pair x y) := by
  rw [← (split X Y).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

theorem card_prod_idx (X Y : Shape) :
    Fintype.card (X.prod Y).Idx = Fintype.card X.Idx * Fintype.card Y.Idx := by
  rw [Fintype.card_congr (split X Y), Fintype.card_prod]

section
variable [CommSemiring R]

def Local.parallel (p : X.Local X' R) (q : Y.Local Y' R) :
    (X.prod Y).Local (X'.prod Y') R :=
  .mk
    (fun i j => p.w i.1 j.1 * q.w i.2 j.2)
    (fun i j => p.a i.1 j.1 * q.a i.2 j.2)
    (fun i j => p.b i.1 j.1 * q.b i.2 j.2)
    (fun i j => p.c i.1 j.1 * q.c i.2 j.2)

theorem Local.kernel_parallel (p : X.Local X' R) (q : Y.Local Y' R) (x y x' y') :
    (p.parallel q).kernel (pair x y) (pair x' y') = p.kernel x x' * q.kernel y y' := by
  simp only [kernel, parallel, w_mk, a_mk, b_mk, c_mk]
  ac_rfl

theorem pair_induction {motive : (X.prod Y).Idx → Prop} (z) (h : ∀ x y, motive (pair x y)) :
    motive z :=
  h (split X Y z).1 (split X Y z).2

theorem act_parallel (p : X.Local X' R) (q : Y.Local Y' R)
    (T : X.Idx → R) (U : Y.Idx → R) :
    act (p.parallel q) (tmul T U) = tmul (act p T) (act q U) := by
  funext z
  induction z using pair_induction with
  | _ x y =>
    rw [tmul_pair]
    unfold act
    rw [Fintype.sum_mul_sum, sum_pair]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [tmul_pair, Local.kernel_parallel]
    ac_rfl

theorem Res.prod {T : X.Idx → R} {U : Y.Idx → R}
    {T' : X'.Idx → R} {U' : Y'.Idx → R}
    (h : Res T T') (k : Res U U') :
    Res (tmul T U) (tmul T' U') := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, rfl⟩ := k
  exact ⟨_, (act_parallel p q T U).symm⟩

variable (T : X.Idx → R) (U : Y.Idx → R) (V : Z.Idx → R)

theorem res_comm : Res (tmul T U) (tmul U T) :=
  res_pull Prod.swap Prod.swap Prod.swap Prod.swap
    (fun _ => mul_comm _ _)

theorem res_assoc : Res (tmul (tmul T U) V) (tmul T (tmul U V)) :=
  res_pull
    (fun x => ((x.1, x.2.1), x.2.2))
    (fun x => ((x.1, x.2.1), x.2.2))
    (fun x => ((x.1, x.2.1), x.2.2))
    (fun x => ((x.1, x.2.1), x.2.2))
    (fun _ => (mul_assoc _ _ _).symm)

theorem res_assoc' : Res (tmul T (tmul U V)) (tmul (tmul T U) V) :=
  res_pull
    (fun x => (x.1.1, x.1.2, x.2))
    (fun x => (x.1.1, x.1.2, x.2))
    (fun x => (x.1.1, x.1.2, x.2))
    (fun x => (x.1.1, x.1.2, x.2))
    (fun _ => mul_assoc _ _ _)

theorem map_tmul [CommSemiring S] (f : R →+* S) :
    f ∘ tmul T U = tmul (f ∘ T) (f ∘ U) :=
  funext (fun _ => map_mul f _ _)

end

abbrev unitFmt : Shape := ⟨Unit, Unit, Unit, Unit⟩

theorem card_unitFmt : Fintype.card unitFmt.Idx = 1 := by
  change Fintype.card (Unit × Unit × Unit × Unit) = _
  simp

section
variable [CommSemiring R] (T : X.Idx → R)

def one : unitFmt.Idx → R := fun _ => 1

theorem res_unit : Res (tmul T one) T :=
  res_pull (fun x => (x, ())) (fun x => (x, ())) (fun x => (x, ())) (fun x => (x, ()))
    (fun _ => (mul_one _).symm)

theorem res_unit' : Res T (tmul T one) :=
  res_pull Prod.fst Prod.fst Prod.fst Prod.fst
    (fun _ => mul_one _)

end

section pi
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev pi (D : I → Shape) : Shape where
  W := ∀ i, (D i).W
  A := ∀ i, (D i).A
  B := ∀ i, (D i).B
  C := ∀ i, (D i).C

def splitPi (D : I → Shape) : (pi D).Idx ≃ (∀ i, (D i).Idx) where
  toFun z i := (z.1 i, z.2.1 i, z.2.2.1 i, z.2.2.2 i)
  invFun z :=
    (fun i => (z i).1, fun i => (z i).2.1, fun i => (z i).2.2.1, fun i => (z i).2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_pi_idx (D : I → Shape) :
    Fintype.card (pi D).Idx = ∏ i, Fintype.card (D i).Idx := by
  rw [Fintype.card_congr (splitPi D), Fintype.card_pi]

variable [CommSemiring R] {D D' : I → Shape}

def tpi (T : ∀ i, (D i).Idx → R) (z : (pi D).Idx) : R :=
  ∏ i, T i (splitPi D z i)

def Local.prodPi (p : ∀ i, (D i).Local (D' i) R) : (pi D).Local (pi D') R :=
  .mk
    (fun x y => ∏ i, (p i).w (x i) (y i))
    (fun x y => ∏ i, (p i).a (x i) (y i))
    (fun x y => ∏ i, (p i).b (x i) (y i))
    (fun x y => ∏ i, (p i).c (x i) (y i))

theorem Local.kernel_prodPi (p : ∀ i, (D i).Local (D' i) R)
    (x : (pi D).Idx) (y : (pi D').Idx) :
    (prodPi p).kernel x y = ∏ i, (p i).kernel (splitPi _ x i) (splitPi _ y i) := by
  simp only [kernel, Finset.prod_mul_distrib]; rfl

theorem act_prodPi (p : ∀ i, (D i).Local (D' i) R)
    (T : ∀ i, (D i).Idx → R) :
    act (Local.prodPi p) (tpi T) = tpi (fun i => act (p i) (T i)) := by
  funext y
  simp only [tpi, act, Local.kernel_prodPi]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (splitPi D) _ _ (fun x => ?_)
  exact Finset.prod_mul_distrib.symm

theorem res_pi {T : ∀ i, (D i).Idx → R} {T' : ∀ i, (D' i).Idx → R}
    (h : ∀ i, Res (T i) (T' i)) :
    Res (tpi T) (tpi T') := by
  choose p hp using h
  rw [show T' = _ from funext hp, ← act_prodPi]
  exact ⟨_, rfl⟩

theorem map_tpi [CommSemiring S] (f : R →+* S) (T : ∀ i, (D i).Idx → R) :
    f ∘ tpi T = tpi (fun i => f ∘ T i) :=
  funext (fun _ => map_prod f _ _)

end pi

end Shape
end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Basic
section

/-!
# The P6 seed

Counterpart of `sec:i8`. The carrier containing many clocks from A to C is the
*scalar register*. Here we use **dual clocks**: polynomials in the ordinary
monomial basis on the input side; a shift translates them. On top of
this translation one may apply small divided derivatives and monomial
multiplications. The translation steps depend on a family of variables
indexed by `Pace.Vars`, the same variables in every stage of descent.

`scalar` is a four-site polynomial tensor carrying this register with
the choice of operation at B. `Bundle.tensor` is an auxiliary tensor
**without** variables. One such bundle is available for each step of
descent; think of it as a dormant package, containing slow clocks on
a simplex and some free labels/wires.

Crucially these are raw resources: they do not specify a final outer
format or local restrictions. Actual tensor terms can then be built by
taking their products, tensoring passive wires (or other already-bounded
tensors), and restricting by local maps.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed

open Pace

/-! ## Indices -/

/-- Simplex of slow-clock monomial indices. -/
structure Simplex (d : Type) [Fintype d] (n : ℕ) where
  val : d → ℕ
  bound : ∑ j, val j ≤ n

namespace Simplex

variable {d : Type} [Fintype d] {n : ℕ}

theorem ext {u v : Simplex d n} (h : u.val = v.val) : u = v := by cases u; cases v; congr

theorem le (x : Simplex d n) (j) : x.val j ≤ n := by
  apply le_trans _ x.bound
  exact Finset.single_le_sum (f := x.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

instance : Nonempty (Simplex d n) :=
  ⟨⟨(fun _ => 0), by simp⟩⟩

instance : Fintype (Simplex d n) := by
  classical
  let f (x : Simplex d n) (j : d) : Fin (n+1) := ⟨x.val j, Nat.lt_succ_of_le (x.le j)⟩
  exact Fintype.ofInjective f fun x y h =>
    Simplex.ext (funext fun j => congrArg Fin.val (congrFun h j))

theorem card (d : Type) [Fintype d] (n : ℕ) :
    Fintype.card (Simplex d n) = (n + Fintype.card d).choose (Fintype.card d) := by
  classical
  let e : Simplex d n ≃ {f : Option d → ℕ // ∑ j, f j = n} := {
    toFun x := ⟨fun s => Option.elim s (n - ∑ j, x.val j) x.val, by
      simpa [Fintype.sum_option] using (Nat.sub_add_cancel x.bound)⟩
    invFun y := ⟨(fun j => y.val (some j)), by
      have := y.2
      rw [Fintype.sum_option] at this
      omega⟩
    left_inv x := rfl
    right_inv y := by
      apply Subtype.ext
      funext j
      cases j with
      | none =>
        change n - ∑ j, y.val (some j) = y.val none
        have := y.2
        rw [Fintype.sum_option] at this
        omega
      | some _ => rfl
  }
  rw [Fintype.card_congr (e.trans (Sym.equivNatSumOfFintype _ _).symm),
    Sym.card_sym_eq_choose, Fintype.card_option,
    show Fintype.card d + 1 + n - 1 = n + Fintype.card d by omega]
  exact Nat.choose_symm_add

end Simplex

/-- Orders (divided derivative, multiplication), constrained in
differential order and in amount of degree increase. -/
structure Orders (growth extra : ℕ) where
  deriv : ℕ
  mul : ℕ
  deriv_le : deriv ≤ growth
  mul_le : mul ≤ deriv + extra

namespace Orders
variable {g e : ℕ}

theorem ext {u v : Orders g e} (h : u.deriv = v.deriv) (k : u.mul = v.mul) : u = v := by cases u; cases v; congr

instance : Nonempty (Orders g e) :=
  ⟨⟨0, 0, Nat.zero_le _, Nat.zero_le _⟩⟩

def bound : Orders g e ↪ Fin (g+1) × Fin (g+e+1) where
  toFun t :=
    (⟨t.deriv, Nat.lt_succ_of_le t.deriv_le⟩,
     ⟨t.mul, Nat.lt_succ_of_le (t.mul_le.trans (Nat.add_le_add_right t.deriv_le e))⟩)
  inj' _ _ h :=
    Orders.ext (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h)

instance : Fintype (Orders g e) := by
  classical
  exact Fintype.ofInjective _ Orders.bound.injective

end Orders

/-! ## Scalar register -/

def pascal {R : Type} [CommSemiring R] (x : R) (k i : ℕ) : R :=
  (i.choose k : R) * x ^ (i-k)

/-- Coefficient of u^k in u^b ∂^[a] (u+x)^i. -/
def op {R : Type} [CommSemiring R] (x : R) (a b k i : ℕ) : R :=
  if b ≤ k then
    ((k-b+a).choose a : R) * pascal x (k-b+a) i
  else 0

variable {L : ℕ}

def extra (p : Pace L) (i : Samples L) : ℕ :=
  p.D i / 2 ^ (L ^ 2)

def growth (p : Pace L) (s : ℕ) (i : Samples L) : ℕ :=
  extra p i + s * (p.D i / (2 ^ (L ^ 2)) ^ 2)

def Dplus (p : Pace L) (i : Samples L) : ℕ :=
  p.D i + extra p i

abbrev Cells (L : ℕ) := Fin (m L)

/-- Offset vector for one cell. -/
abbrev Offset (L s : ℕ) :=
  Lane L → ↥(Set.Icc (-(K L s : ℤ)) (K L s : ℤ))

def Offset.zero (L s : ℕ) : Offset L s :=
  fun _ => ⟨0, neg_nonpos.mpr (Int.natCast_nonneg _), Int.natCast_nonneg _⟩

abbrev CellOps (p : Pace L) (s : ℕ) :=
  Offset L s × (∀ i : Samples L, Orders (growth p s i) (extra p i))

abbrev scalarShape (p : Pace L) (s : ℕ) : Shape where
  W := Unit
  A := Cells L → ∀ i, Fin (p.D i)
  B := Cells L → CellOps p s
  C := Cells L → ∀ i, Fin (Dplus p i)

theorem scalar_nonempty (p : Pace L) (s : ℕ) :
    Nonempty (scalarShape p s).Idx :=
  ⟨((), fun _ i => ⟨0, p.D_pos i⟩,
    fun _ => (Offset.zero L s, Classical.ofNonempty),
    fun _ i => ⟨0, lt_of_lt_of_le (p.D_pos i) (Nat.le_add_right ..)⟩)⟩

def step {R : Type} [CommRing R] {s : ℕ} (x : Vars L → R)
    (z : Offset L s) (i : Samples L) : R :=
  ∑ l, ((z l).val : R) * x (l, i)

/-- Scalar register over arbitrary coefficients. -/
def scalarAt {R : Type} [CommRing R] (p : Pace L) (s : ℕ) (x : Vars L → R)
    (e : (scalarShape p s).Idx) : R :=
  let input := e.2.1
  let off := fun c => (e.2.2.1 c).1
  let ord := fun c => (e.2.2.1 c).2
  let output := e.2.2.2
  ∏ c : Cells L, ∏ i : Samples L,
    op (step x (off c) i) (ord c i).deriv (ord c i).mul
      (output c i).val (input c i).val

/-- The polynomial version. -/
def scalar (p : Pace L) (s : ℕ) : (scalarShape p s).Idx → MvPolynomial (Vars L) ℂ :=
  scalarAt p s MvPolynomial.X

theorem map_op {R S : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : R) (a b k i : ℕ) :
    f (op x a b k i) = op (f x) a b k i := by
  simp [op, pascal, apply_ite f]

theorem map_scalarAt {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (p : Pace L) (s : ℕ) (x : Vars L → R)
    (e : (scalarShape p s).Idx) :
    f (scalarAt p s x e) = scalarAt p s (f ∘ x) e := by
  simp [scalarAt, step, map_op]

/-! ## Slow clock and bundles -/

def slowLen (p : Pace L) (i : Samples L) : ℕ :=
  m L ^ 100 * p.D i

def slowGrowth (p : Pace L) (i : Samples L) : ℕ :=
  slowLen p i / (2 ^ (L ^ 2)) ^ 5

abbrev SlowMono (p : Pace L) (d : Type) [Fintype d] :=
  ∀ i : Samples L, Simplex d (slowLen p i)

abbrev SlowOps (p : Pace L) (d : Type) [Fintype d] :=
  ∀ i : Samples L, Simplex d (slowGrowth p i) × Simplex d (slowGrowth p i)

def slow {R : Type} [CommSemiring R] {p : Pace L} {d : Type} [Fintype d]
    (b : SlowOps p d) (k i : SlowMono p d) : R :=
  ∏ s : Samples L, ∏ j : d, op 0 ((b s).1.val j) ((b s).2.val j) ((k s).val j) ((i s).val j)

/-- Bundle metadata (two free label types). -/
structure Bundle where
  A : Type
  W : Type
  [finA : Fintype A]
  [finW : Fintype W]
  [neA : Nonempty A]
  [neW : Nonempty W]

namespace Bundle
instance fieldbpi29p0 : OAI.piProjectionType (@finA) := @finA
instance fieldbpi29p1 : OAI.piProjectionType (@finW) := @finW
instance fieldbpi29p2 : OAI.piProjectionType (@neA) := @neA
instance fieldbpi29p3 : OAI.piProjectionType (@neW) := @neW

def Small (b : Bundle) (p : Pace L) : Prop :=
  (Fintype.card b.A : ℝ) * Fintype.card b.W ≤ Real.exp (p.light / 100)

variable (b : Bundle) (p : Pace L) (d : Type) [Fintype d]

abbrev shape : Shape where
  W := b.W
  A := SlowMono p d × b.A
  B := SlowOps p d × b.A × b.A
  C := SlowMono p d × b.A × b.W

theorem nonempty : Nonempty (b.shape p d).Idx :=
  inferInstanceAs (Nonempty (b.W × (SlowMono p d × b.A) ×
    (SlowOps p d × b.A × b.A) × SlowMono p d × b.A × b.W))

open Classical in
/-- Payload: A–B label and B–C label. Through: W–C label. Plus slow clocks. -/
def tensorOver (R : Type) [CommSemiring R] (e : (b.shape p d).Idx) : R :=
  let i := e.2.1
  let a := e.2.2.1
  let k := e.2.2.2
  if i.2 = a.2.1 ∧ a.2.2 = k.2.1 ∧ e.1 = k.2.2 then slow a.1 k.1 i.1 else 0

def tensor : (b.shape p d).Idx → ℂ :=
  b.tensorOver p d ℂ

theorem map_tensorOver {R S : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (e) :
    f (b.tensorOver p d R e) = b.tensorOver p d S e := by
  simp [tensorOver, apply_ite f, slow, map_op]

end Bundle
end OAI.NumberTheory.Transcendence.CurvePeriods.Seed

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Seed.ShapePrice
section

/-!
# The four sites and pricing language in P6

We use a bent triangle as in §i7. Here we take BC and WB a little
longer; this helps an optional move involving a catalyst, to get a
particularly simple equality-label target whose price is the full
gathering cost.

Also in this file: degeneration (ordinary closure of restrictions),
and size & price conditions used in the seed proofs.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Shape

open OAI.NumberTheory.Transcendence.Tensor (bits Plane Layout TP IsTarget)

/-! ## The four sites -/

def angleBudget (L : ℕ) := min (Pace.bend L) 1

theorem angleBudget_nonneg (L : ℕ) : 0 ≤ angleBudget L := by
  unfold angleBudget Pace.bend
  positivity

theorem angleBudget_le (L : ℕ) : angleBudget L ≤ 1 :=
  min_le_right ..

def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private theorem dist_sq_point (x y x' y' : ℝ) :
    dist (point x y) (point x' y') ^ 2 = (x - x') ^ 2 + (y - y') ^ 2 := by
  rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
  simp [point, Real.dist_eq]

def aX (L : ℕ) := (401 - (21 - angleBudget L)^2) / 40

def siteA (L : ℕ) : Plane :=
  point (aX L) (Real.sqrt (1 - aX L ^ 2))

def siteW : Plane := point (-20) 0
def siteB : Plane := point 0 0
def siteC : Plane := point 20 0

theorem dist_WB : dist siteW siteB = 20 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num)).mp
  rw [siteW, siteB, dist_sq_point]
  norm_num

theorem dist_BC : dist siteB siteC = 20 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num)).mp
  rw [siteB, siteC, dist_sq_point]
  norm_num

theorem dist_WC : dist siteW siteC = 40 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num)).mp
  rw [siteW, siteC, dist_sq_point]
  norm_num

section
variable (L : ℕ)

private theorem aX_sq : 0 ≤ 1 - aX L ^ 2 := by
  have lo : -1 ≤ aX L := by
    unfold aX
    nlinarith [angleBudget_nonneg L, angleBudget_le L]
  have hi : aX L ≤ 1 := by
    unfold aX
    nlinarith [angleBudget_nonneg L, angleBudget_le L]
  nlinarith

private theorem dist_sq_A (x : ℝ) :
    dist (siteA L) (point x 0) ^ 2 = x^2 - 2*x*aX L + 1 := by
  rw [siteA, dist_sq_point, sub_zero, Real.sq_sqrt (aX_sq L)]
  ring

theorem dist_AB : dist (siteA L) siteB = 1 := by
  apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
  rw [siteB, dist_sq_A]
  ring

theorem dist_AC : dist (siteA L) siteC = 21 - angleBudget L := by
  apply (sq_eq_sq₀ dist_nonneg (by linarith [angleBudget_le L])).mp
  rw [siteC, dist_sq_A, aX]
  ring

theorem dist_WA_le : dist siteW (siteA L) ≤ 19 + 1.11 * Pace.bend L := by
  have hg := angleBudget_nonneg L
  calc dist siteW (siteA L)
    _ ≤ 19 + 1.11 * angleBudget L := by
      apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
      rw [dist_comm, siteW, dist_sq_A, aX]
      linarith [sq_nonneg (angleBudget L)]
    _ ≤ _ := by
      have gle : angleBudget L ≤ Pace.bend L := min_le_left ..
      linarith
end

/-! ## Degeneration -/

variable {X Y Z X' Y' : Shape} {I : Type}

def Deg (T : X.Idx → ℂ) (U : Y.Idx → ℂ) : Prop :=
  U ∈ closure {U' | Res T U'}

variable {T : X.Idx → ℂ} {U : Y.Idx → ℂ} {V : Z.Idx → ℂ}

theorem Res.deg (h : Res T U) : Deg T U :=
  subset_closure h

theorem deg_refl (T : X.Idx → ℂ) : Deg T T :=
  (res_refl T).deg

theorem continuous_act (p : X.Local Y ℂ) : Continuous (act p) := by
  unfold act
  apply continuous_pi
  intro y
  exact continuous_finsetSum _ fun x _ => (continuous_apply x).mul continuous_const

theorem Deg.trans (h : Deg T U) (k : Deg U V) : Deg T V := by
  refine closure_minimal ?_ isClosed_closure k
  rintro _ ⟨q, rfl⟩
  exact map_mem_closure (continuous_act q) h (fun _ h' => Res.trans h' ⟨q, rfl⟩)

theorem Deg.prod {T' : X'.Idx → ℂ} {U' : Y'.Idx → ℂ}
    (h : Deg T T') (k : Deg U U') : Deg (tmul T U) (tmul T' U') := by
  have mem : (T', U') ∈ closure ({A | Res T A} ×ˢ {B | Res U B}) := by
    rw [closure_prod_eq]
    exact ⟨h, k⟩
  refine map_mem_closure (f := fun x => tmul x.1 x.2) ?_ mem ?_
  · unfold tmul
    apply continuous_pi
    intro z
    exact ((continuous_apply _).comp continuous_fst).mul ((continuous_apply _).comp continuous_snd)
  · intro p hp
    exact Res.prod (T' := p.1) (U' := p.2) hp.1 hp.2

variable [Fintype I] [DecidableEq I] {D D' : I → Shape}

theorem deg_pi {t : ∀ i, (D i).Idx → ℂ} {t' : ∀ i, (D' i).Idx → ℂ}
    (h : ∀ i, Deg (t i) (t' i)) : Deg (tpi t) (tpi t') := by
  have mem : t' ∈ closure (Set.univ.pi fun i => {x | Res (t i) x}) := by
    rw [closure_pi_set]
    exact fun i _ => h i
  refine map_mem_closure (f := tpi) ?_ mem (t := {x | Res (tpi t) x})
    (fun _ hw => res_pi fun i => hw i (Set.mem_univ i))
  unfold tpi
  apply continuous_pi
  intro z
  exact continuous_finsetProd _ fun i _ => (continuous_apply _).comp (continuous_apply i)

/-! ## Price and resource conditions -/

def layout (L : ℕ) (X : Shape) : Layout Plane X.Idx :=
  (Layout.atom siteW X.W).prod <| (Layout.atom (siteA L) X.A).prod <|
    (Layout.atom siteB X.B).prod (Layout.atom siteC X.C)

/-- Price bound. -/
def Price (L : ℕ) (T : X.Idx → ℂ) (cost : ℝ) : Prop :=
  TP (layout L X) T cost

/-- Cost of transporting every leg to B. -/
def gather (X : Shape) : ℝ :=
  20 * bits X.W + bits X.A + 20 * bits X.C

/-- A resource with controlled size of the format and of the entries,
integral, and with an upper bound for its price. -/
structure Passive (L : ℕ) (T : X.Idx → ℂ) (size cost : ℝ) : Prop where
  card : (Fintype.card X.Idx : ℝ) ≤ Real.exp size
  norm (x) : ‖T x‖ ≤ Real.exp size
  integer (x) : T x ∈ (⊥ : Subring ℂ)
  price : Price L T cost

/-- With a budgeted catalyst, we can degenerate to an equality-label
target at nearly the source gathering cost plus the catalyst price.
The target should have price *exactly* the cost of gathering its legs. -/
def Starts (L : ℕ) (T : X.Idx → ℂ) (size loss : ℝ) : Prop :=
  ∃ (K : Shape) (cat : K.Idx → ℂ) (c : ℝ), Passive L cat size c ∧
  ∃ (Y : Shape) (U : Y.Idx → ℂ),
    (Fintype.card Y.Idx : ℝ) ≤ Real.exp size ∧
    IsTarget (layout L Y) U Y.gather ∧
    X.gather + c - loss ≤ Y.gather ∧
    Deg (tmul T cat) U

/-! ## Layout basics -/

theorem layout_rel (L : ℕ) (X : Shape) (s : Plane) (x y : X.Idx) :
    (layout L X).rel s x y ↔
      (s = siteW → x.1 = y.1) ∧
      (s = siteA L → x.2.1 = y.2.1) ∧
      (s = siteB → x.2.2.1 = y.2.2.1) ∧
      (s = siteC → x.2.2.2 = y.2.2.2) :=
  Iff.rfl

theorem supp_layout (L : ℕ) (X : Shape) :
    (layout L X).supp ⊆ {siteW, siteA L, siteB, siteC} := by
  rintro s ⟨x, y, h⟩
  by_contra hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
  exact h (by simp [layout_rel, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2])

theorem layout_split (L : ℕ) (X Y : Shape) (s : Plane) (x y : (X.prod Y).Idx) :
    (layout L (X.prod Y)).rel s x y ↔
      ((layout L X).prod (layout L Y)).rel s (split X Y x) (split X Y y) := by
  simp only [Layout.rel_prod, layout_rel, split, Equiv.coe_fn_mk]
  simp only [Prod.ext_iff, forall_and]
  apply iff_of_eq
  ac_rfl

theorem layout_splitPi (L : ℕ) (D : I → Shape) (s : Plane) (x y : (pi D).Idx) :
    (layout L (pi D)).rel s x y ↔
      (Layout.pi fun i => layout L (D i)).rel s (splitPi D x) (splitPi D y) := by
  simp only [Layout.rel_pi, layout_rel, splitPi, Equiv.coe_fn_mk, forall_and]
  simp only [funext_iff]
  exact and_congr forall_comm (and_congr forall_comm (and_congr forall_comm forall_comm))

/-! ## Four-wire mesh -/

section
variable (WA WB AB BC : Type) [Fintype WA] [Fintype WB] [Fintype AB] [Fintype BC]

abbrev mesh : Shape where
  W := WA × WB
  A := WA × AB
  B := AB × WB × BC
  C := BC

open Classical in
def meshTensorOver (R : Type) [Zero R] [One R] (x : (mesh WA WB AB BC).Idx) : R :=
  if x.1.1 = x.2.1.1 ∧ x.1.2 = x.2.2.1.2.1 ∧ x.2.1.2 = x.2.2.1.1 ∧ x.2.2.1.2.2 = x.2.2.2
    then 1 else 0

def meshTensor : (mesh WA WB AB BC).Idx → ℂ :=
  meshTensorOver WA WB AB BC ℂ

theorem map_meshTensorOver {R S : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x) :
    f (meshTensorOver WA WB AB BC R x) = meshTensorOver WA WB AB BC S x := by
  simp [meshTensorOver, apply_ite f]
end

end OAI.NumberTheory.Transcendence.CurvePeriods.Shape

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Spec
section

/-!
# Seed interface

`Seed.Results` gathers the seed properties needed by the descent:

* Entry size and support bounds;
* an initial-stage copy-label degradation (§i9; here a true
  degeneration to the target, i.e., approximation as closely
  as desired, thanks to intervention in staging the clocks);
* price savings when polynomial dependence is trimmed to a few
  heavy lanes (§i10).

The assertions are for individual resources, before taking joint
products with other spectators, and before outer local maps.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed

open Filter Pace Shape
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {L : ℕ}

/-- Height & support bounds, also for a trimmed scalar register. -/
structure Controlled (p : Pace L) {I : Type} (t : I → MvPolynomial (Vars L) ℂ) : Prop where
  norm (z) : ‖t z‖ ≤ Real.exp p.light
  integer (z) : t z ∈ (MvPolynomial.map (Int.castRingHom ℂ)).range
  mass (z) (d) : d ∈ (t z).support →
    ∑ l, ∑ i, (p.w i : ℝ) * d (l, i) ≤ (m L : ℝ)^2 * p.N

structure Works (p : Pace L) (d : Type) [Fintype d] : Prop where
  bundle (b : Bundle) (hb : b.Small p) :
    Passive L (b.tensor p d) p.light (b.shape p d).gather
  bundleStart (b : Bundle) (hb : b.Small p) :
    Starts L (b.tensor p d) p.light ((L : ℝ)^10)
  card (s : ℕ) (hs : s ≤ depth L) :
    (Fintype.card (scalarShape p s).Idx : ℝ) ≤ Real.exp p.light
  controlled (s : ℕ) (hs : s ≤ depth L) :
    Controlled p (scalar p s)
  scalarStart :
    ∃ x, Starts L (MvPolynomial.eval x ∘ scalar p 0) p.light (0.60 * R L)
  finish (s : ℕ) (hs : s ≤ depth L) (heavy : Finset (Lane L)) (hh : heavy.card ≤ L^3) :
    ∃ trim : (scalarShape p s).Idx → MvPolynomial (Vars L) ℂ, Controlled p trim ∧
      (∀ z β, β ∈ (scalar p s z - trim z).support →
        lam L * p.N ≤ ∑ l ∈ heavyᶜ, ∑ i, (p.w i : ℝ) * β (l, i)) ∧
      (∀ x, Price L (MvPolynomial.eval x ∘ trim)
        ((scalarShape p s).gather - 0.85 * R L))

class Results : Prop where
  works (d : Type) [Fintype d] :
    ∀ᶠ L : ℕ in atTop, ∀ᶠ p in fast L, Works p d

theorem scalarShape_gather (p : Pace L) (s : ℕ) :
    (scalarShape p s).gather = (scalarShape p 0).gather :=
  rfl

theorem eval_scalar (p : Pace L) (s : ℕ) (x : Vars L → ℂ) (z) :
    MvPolynomial.eval x (scalar p s z) = scalarAt p s x z := by
  rw [scalar, map_scalarAt]
  simp [Function.comp_def]

end OAI.NumberTheory.Transcendence.CurvePeriods.Seed

end
end
end
