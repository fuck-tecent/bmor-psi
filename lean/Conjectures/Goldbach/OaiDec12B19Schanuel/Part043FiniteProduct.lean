import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part033TailLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part039Decoding

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.Bundle
section

/-!
# Bundles of wires

Circuits in the world of alphabets (`Type`). The finite tensor `packPi` of
states. To prove coherence we embed each type's states in a commutative monoid,
the state labels indexed by that alphabet (`Label`); labeling with a packed
state gives exactly the product of labels.

This is also a useful **proof technique**: to prove an equality of states
which is essentially rearranging tensor factors, open `BundleLabels`, use `label_injective`,
then simplify by `label_pack`, `label_run`, `label_packPi`. You are left with a
commutative monoid problem (`∏ i, _`); inspecting the atoms requires
checking equalities of functions.

See also the `circuit` tactic (which does much more for binary tensors,
and works in other worlds).

-/

section
namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

universe v

noncomputable section
variable {X : Type → Type v} [Wires X] {A B C : Type}

namespace BundleLabels

structure Ticket (X : Type → Type v) (Ω : Type) where
  reg : Type
  f : Ω → reg
  x : X reg

namespace Ticket

variable {Ω : Type}

instance : Setoid (Ticket X Ω) where
  r a b := ∃ e : a.reg ≃ b.reg, (∀ ω, e (a.f ω) = b.f ω) ∧ run e a.x = b.x
  iseqv := {
    refl _ := ⟨.refl _, fun _ => rfl, run_id _⟩
    symm := by
      rintro a b ⟨e, he, hx⟩
      exact ⟨e.symm, fun ω => e.symm_apply_eq.mpr (he ω).symm,
        hx ▸ run_inv e a.x⟩
    trans := by
      rintro a b c ⟨e, he, hx⟩ ⟨e', he', hx'⟩
      exact ⟨e.trans e', fun ω => (congrArg e' (he ω)).trans (he' ω),
        (run_seq e e' a.x).trans (hx ▸ hx')⟩
  }

def pair (a b : Ticket X Ω) : Ticket X Ω := ⟨_, fun ω => (a.f ω, b.f ω), (Wiring.pack a.x b.x)⟩

end Ticket

/-- Labels indexed by `Ω`: a state `x` on some alphabet, and a letter for each `ω`;
up to alphabet equivalence. -/
def Label (X : Type → Type v) [Wires X] (Ω : Type) := Quotient (α := Ticket X Ω) inferInstance

variable {Ω Ω' : Type}

def label (f : Ω → A) (x : X A) : Label X Ω := Quotient.mk _ ⟨A, f, x⟩

theorem label_injective : Function.Injective (label (X:=X) (@id A)) := by
  intro x y h
  change Quotient.mk' (Ticket.mk A id x) = Quotient.mk' (Ticket.mk A id y) at h
  obtain ⟨e, he, hx⟩ := Quotient.exact h
  have ee : e = .refl A := Equiv.ext he
  subst e
  exact (run_id _).symm.trans hx

instance : CommMonoid (Label X Ω) where
  one := label (fun _ => ()) (vac (X:=X))
  mul := Quotient.map₂ Ticket.pair <| by
    rintro a a' ⟨e, he, hx⟩ b b' ⟨e', he', hx'⟩
    exact ⟨Equiv.prodCongr e e', fun ω => Prod.ext (he ω) (he' ω),
      (run_par e e' a.x b.x).trans (congrArg₂ pack hx hx')⟩
  one_mul := Quotient.ind fun a => Quotient.sound ⟨Equiv.punitProd _, fun _ => rfl, run_left a.x⟩
  mul_one := Quotient.ind fun a => Quotient.sound ⟨Equiv.prodPUnit _, fun _ => rfl, run_right a.x⟩
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun a b c =>
    Quotient.sound ⟨Equiv.prodAssoc _ _ _, fun _ => rfl, run_assoc a.x b.x c.x⟩
  mul_comm a b := Quotient.inductionOn₂ a b fun a b =>
    Quotient.sound ⟨Equiv.prodComm a.reg b.reg, fun _ => rfl, run_swap a.x b.x⟩

@[simp]
theorem label_vac (f : Ω → unitR) : label f (vac (X:=X)) = 1 := rfl

@[simp]
theorem label_pack (f : Ω → (GateSystem.pair A B)) (x : X A) (y : X B) :
    label f ((Wiring.pack x y)) = label (fun ω => (f ω).1) x * label (fun ω => (f ω).2) y := rfl

@[simp]
theorem label_run (f : Ω → B) (e : (GateSystem.Gate A B)) (x : X A) :
    label f (run e x) = label (fun ω => (e : A ≃ B).symm (f ω)) x :=
  Eq.symm (Quotient.sound ⟨e, fun _ => Equiv.apply_symm_apply e _, rfl⟩)

end BundleLabels

open BundleLabels
variable {Ω : Type}
variable {I J : Type} {S : I → Type}

theorem exists_packPi [fi : Fintype I] (x : ∀ i, X (S i)) :
    ∃ y : X (∀ i, S i), ∀ (Ω) (f : Ω → ∀ i, S i),
      label f y = ∏ i, label (fun ω => f ω i) (x i) := by
  revert S
  revert I
  refine @Fintype.induction_empty_option _ ?of_equiv ?h_empty ?h_option
  case h_empty =>
    intro S x
    let e : Unit ≃ ∀ i, S i := Equiv.ofUnique _ _
    exact ⟨run e (vac (X:=X)), fun _ _ => by simp; rfl⟩
  case h_option =>
    intro I _ ih S x
    obtain ⟨y, hy⟩ := ih (fun i => x (some i))
    refine ⟨run Equiv.piOptionEquivProd.symm ((Wiring.pack (x none) y)), fun Ω f => ?_⟩
    rw [label_run, label_pack, hy, Fintype.prod_option]
    rfl
  case of_equiv =>
    intro I J _ e ih S x
    let := Fintype.ofEquiv _ e.symm
    obtain ⟨y, hy⟩ := ih (fun i => x (e i))
    refine ⟨run (Equiv.piCongrLeft S e) y, fun Ω f => ?_⟩
    rw [label_run, hy]
    exact e.prod_comp (fun j => label (fun ω => f ω j) (x j))

/-- The canonical finite tensor. -/
def packPi [Finite I] (x : ∀ i, X (S i)) : X (∀ i, S i) :=
  letI := Fintype.ofFinite I
  (exists_packPi x).choose

theorem label_packPi [fi : Fintype I] (f : Ω → ∀ i, S i) (x : ∀ i, X (S i)) :
    label f (packPi x) = ∏ i, label (fun ω => f ω i) (x i) := by
  unfold packPi
  conv_rhs => rw [← Subsingleton.elim (Fintype.ofFinite I) fi]
  let := Fintype.ofFinite I
  exact (exists_packPi x).choose_spec _ _

/-! ## Tensor rules -/

variable [Finite I] [Finite J]

theorem packPi_empty [IsEmpty I] (x : ∀ i, X (S i)) :
    packPi x = run (Equiv.ofUnique Unit (∀ i, S i)) (vac (X:=X)) := by
  let := Fintype.ofFinite I
  apply label_injective
  rw [label_run, label_packPi]
  simp

theorem packPi_reindex (x : ∀ i, X (S i)) (e : J ≃ I) :
    packPi x = run (Equiv.piCongrLeft S e) (packPi fun j => x (e j)) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  apply label_injective
  rw [label_run, label_packPi, label_packPi, ← e.prod_comp]
  rfl

theorem packPi_option {S : Option I → Type} (x : ∀ i, X (S i)) :
    packPi x = run Equiv.piOptionEquivProd.symm
      ((Wiring.pack (x none) (packPi fun i => x (some i)))) := by
  let := Fintype.ofFinite I
  apply label_injective
  rw [label_run, label_pack, label_packPi, label_packPi, Fintype.prod_option]
  rfl

theorem packPi_splitAt [DecidableEq I] (x : ∀ i, X (S i)) (i : I) :
    packPi x = run (Equiv.piSplitAt i S).symm
      ((Wiring.pack (x i) (packPi fun j : {j // j ≠ i} => x j))) := by
  let := Fintype.ofFinite I
  apply label_injective
  rw [label_run, label_pack, label_packPi, label_packPi, Fintype.prod_eq_mul_prod_subtype_ne _ i]
  rfl

theorem packPi_split (x : ∀ i, X (S i)) (p : I → Prop) [DecidablePred p] :
    packPi x = run (Equiv.piEquivPiSubtypeProd p S).symm
      ((Wiring.pack (packPi fun i : Subtype p => x i) (packPi fun i : {i // ¬p i} => x i))) := by
  let := Fintype.ofFinite I
  apply label_injective
  rw [label_run, label_pack, label_packPi, label_packPi, label_packPi,
    ← Fintype.prod_subtype_mul_prod_subtype p]
  rfl

theorem packPi_sum {S : I ⊕ J → Type} (x : ∀ i, X (S i)) :
    packPi x = run (Equiv.sumPiEquivProdPi S).symm
      ((Wiring.pack ((packPi fun i => x (.inl i))) (packPi fun j => x (.inr j)))) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  apply label_injective
  rw [label_run, label_pack, label_packPi, label_packPi, label_packPi, Fintype.prod_sum_type]
  rfl

theorem packPi_sigma {J : I → Type} [∀ i, Finite (J i)] {S : Sigma J → Type}
    (x : ∀ i, X (S i)) :
    packPi x = run (Equiv.piCurry fun i j => S ⟨i,j⟩).symm
      (packPi fun i => packPi fun j => x ⟨i,j⟩) := by
  let := Fintype.ofFinite I
  let := fun i => Fintype.ofFinite (J i)
  apply label_injective
  rw [label_run, label_packPi, label_packPi, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun _ _ => (label_packPi ..).symm

theorem packPi_run {T : I → Type} (e : ∀ i, S i ≃ T i) (x : ∀ i, X (S i)) :
    packPi (fun i => run (e i) (x i)) = run (Equiv.piCongrRight e) (packPi x) := by
  let := Fintype.ofFinite I
  apply label_injective
  rw [label_run, label_packPi, label_packPi]
  exact Finset.prod_congr rfl fun _ _ => label_run ..

theorem packPi_pack {T : I → Type} (x : ∀ i, X (S i)) (y : ∀ i, X (T i)) :
    packPi (fun i => (Wiring.pack (x i) (y i))) =
      run (Equiv.arrowProdEquivProdArrow I S T).symm ((Wiring.pack (packPi x) (packPi y))) := by
  let := Fintype.ofFinite I
  apply label_injective
  rw [label_run, label_pack, label_packPi, label_packPi, label_packPi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => label_pack ..

/-! ## Tensor induction

Combine `nary_induction` with `packPi_splitAt`. No need to account for
reindexing; the only cases are empty, and splitting off one element.
-/

theorem nary_induction
    {motive : (I : Type) → Fintype I → Prop}
    (empty : ∀ (I : Type) [f : Fintype I] [IsEmpty I], motive I f)
    (peel : ∀ (I : Type) [f : Fintype I] [DecidableEq I] (i : I),
      motive {j // j ≠ i} inferInstance → motive I f)
    (I : Type) (f : Fintype I) : motive I f := by
  classical
  cases isEmpty_or_nonempty I with
  | inl => exact empty I
  | inr h =>
    obtain ⟨i⟩ := h
    have : Fintype.card {j // j ≠ i} < Fintype.card I :=
      Fintype.card_subtype_lt (x:=i) (not_not_intro rfl)
    exact peel I i (@nary_induction motive empty peel _ _)
termination_by Fintype.card I

theorem nary_induction_fin
    {motive : (I : Type) → Finite I → Prop}
    (empty : ∀ (I : Type) [f : Finite I] [IsEmpty I], motive I f)
    (peel : ∀ (I : Type) [f : Finite I] [DecidableEq I] (i : I),
      motive {j // j ≠ i} inferInstance → motive I f)
    (I : Type) (f : Finite I) : motive I f := by
  exact @nary_induction (fun j _ => motive j inferInstance)
    (fun i _ _ => empty i) (fun i _ _ => peel i) I (Fintype.ofFinite I)

/-- Example of `nary_induction_fin`. -/
theorem packPi_mem
    (P : ∀ {A}, X A → Prop)
    (hv : P vac)
    (hp : ∀ {A B} {x : X A} {y : X B}, P x → P y → P ((Wiring.pack x y)))
    (hr : ∀ {A B} (e : (GateSystem.Gate A B)) {x : X A}, P x → P (run e x))
    {I : Type} [f : Finite I] {S : I → Type} (x : ∀ i, X (S i)) (h : ∀ i, P (x i)) :
    P (packPi x) := by
  induction I, f using nary_induction_fin with
  | empty => rw [packPi_empty]; exact hr _ hv
  | peel I i ih =>
    rw [packPi_splitAt x i]
    exact hr _ (hp (h i) (ih _ fun j => h j))

end

end OAI.NumberTheory.Transcendence.Schanuel.Circuit

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.LabelLimit
section

/-!
# Bundle labels modulo small distance

When working on a limit of classical circuit spaces, one can use this
to label states up to infinitesimal distance, retaining a commutative
monoid in which tensor products go to products.

-/

section
namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

noncomputable section
open Filter
open scoped Topology
universe u v

namespace BundleLabels

section
variable {X : Type → Type v} [Wires X] {A B C Ω : Type}

theorem label_eq {f : Ω → A} {x : X A} {g : Ω → B} {y : X B} :
    label f x = label g y ↔ ∃ e : A ≃ B, (∀ ω, e (f ω) = g ω) ∧ run e x = y := by
  change Quotient.mk' (Ticket.mk A f x) = Quotient.mk' (Ticket.mk B g y) ↔ _
  constructor
  · intro h; exact Quotient.exact h
  · intro h; apply Quotient.sound; exact h

variable [∀ A, MetricSpace (X A)]

def Gap (a b : Label X Ω) (r : ℝ) : Prop :=
  ∃ (A : Type) (f : Ω → A) (x y : X A), label f x = a ∧ label f y = b ∧ dist x y ≤ r

theorem gap_refl (a : Label X Ω) : Gap a a 0 := by
  refine Quotient.inductionOn a ?_
  rintro ⟨A,f,x⟩
  exact ⟨A,f,x,x,rfl,rfl,(dist_self _).le⟩

namespace Gap
variable {a b c d : Label X Ω} {r s : ℝ}

theorem symm (h : Gap a b r) : Gap b a r := by
  obtain ⟨A,f,x,y,rfl,rfl,l⟩ := h
  exact ⟨A,f,y,x,rfl,rfl,(dist_comm ..).trans_le l⟩

variable [IsometricGates X]

theorem closer {f : Ω → A} {x : X A} (h : Gap (label f x) b r) :
    ∃ y : X A, label f y = b ∧ dist x y ≤ r := by
  obtain ⟨B,g,x',y,hx,rfl,l⟩ := h
  obtain ⟨e,he,rfl⟩ := label_eq.mp hx
  exact ⟨run e y, (label_eq.mpr ⟨e,he,rfl⟩).symm,
    (dist_run ..).trans_le l⟩

theorem id_le {x y : X A} (h : Gap (label id x) (label id y) r) :
    dist x y ≤ r := by
  obtain ⟨y',h',l⟩ := h.closer
  rwa [label_injective h'] at l

theorem trans (h : Gap a b r) (g : Gap b c s) : Gap a c (r+s) := by
  obtain ⟨A,f,x,y,rfl,rfl,l⟩ := h
  obtain ⟨z,rfl,k⟩ := g.closer
  exact ⟨A,f,x,z,rfl,rfl,(dist_triangle ..).trans (add_le_add l k)⟩

theorem mul (h : Gap a b r) (g : Gap c d s) : Gap (a*c) (b*d) (r+s) := by
  obtain ⟨A,f,x,y,rfl,rfl,l⟩ := h
  obtain ⟨B,e,z,w,rfl,rfl,k⟩ := g
  exact ⟨(GateSystem.pair A B),fun i => (f i,e i),(Wiring.pack x z),(Wiring.pack y w),rfl,rfl,
    (dist_pack_le ..).trans (add_le_add l k)⟩

end Gap
end

section

variable {I : Type u} (l : Filter I)
variable (X : I → Type → Type v) [∀ i, Wires (X i)] [∀ i A, MetricSpace (X i A)]
  [∀ i, IsometricGates (X i)] (Ω : I → Type)

def smallGap : Con (∀ i, Label (X i) (Ω i)) where
  r a b := ∃ r, Tendsto r l (𝓝 0) ∧ ∀ᶠ i in l, Gap (a i) (b i) (r i)
  iseqv := {
    refl _ := ⟨_, tendsto_const_nhds, .of_forall (fun _ => gap_refl _)⟩
    symm := by rintro a b ⟨r,t,h⟩; exact ⟨r,t,h.mono (fun _ g => g.symm)⟩
    trans := by
      rintro a b c ⟨r,t,h⟩ ⟨s,t',h'⟩
      exact ⟨fun i => r i + s i, by simpa using t.add t',
        (h.and h').mono (fun _ g => g.1.trans g.2)⟩
  }
  mul' := by
    rintro a b c d ⟨r,t,h⟩ ⟨s,t',h'⟩
    exact ⟨fun i => r i + s i, by simpa using t.add t',
      (h.and h').mono (fun _ g => g.1.mul g.2)⟩

abbrev LimitLabel := (smallGap l X Ω).Quotient

abbrev cut := (smallGap l X Ω).mk'

variable {Ω} {A B : I → Type}

/-- Labeling a sequence of states, modulo infinitesimal distance -/
def limitLabel (f : ∀ i, Ω i → A i) (x : ∀ i, X i (A i)) :
    LimitLabel l X Ω := cut l X Ω (fun i => label (f i) (x i))

variable {l X} {x y : ∀ i, X i (A i)}

theorem limitLabel_congr (f : ∀ i, Ω i → A i)
    (h : Tendsto (fun i => dist (x i) (y i)) l (𝓝 0)) :
    limitLabel l X f x = limitLabel l X f y :=
  (smallGap l X Ω).eq.mpr
    ⟨_, h, .of_forall (fun i => ⟨_, f i, x i, y i, rfl, rfl, le_rfl⟩)⟩

theorem limitLabel_inj (h : limitLabel l X (fun _ => id) x =
      limitLabel l X (fun _ => id) y) :
    Tendsto (fun i => dist (x i) (y i)) l (𝓝 0) := by
  obtain ⟨r,t,h⟩ := (smallGap l X A).eq.mp h
  exact squeeze_zero' (.of_forall (fun _ => dist_nonneg))
    (h.mono (fun _ g => g.id_le)) t

end
end BundleLabels
end

end OAI.NumberTheory.Transcendence.Schanuel.Circuit

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Laws
section

/-!
# Finite wire calculus (§D2-6)

Coordinates are **labels**; the shear action used in defect is minus. $D(y,x)$ is the
defect from x to y, first argument target. Hence this vanishes when x dominates y.

Theorems on the interface below use an instance [StateSpace.Facts], supplied as assembly step.
Individual classes (if imported in a signature) are implied by this one. Names are
available by opening StateSpace.
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT Filter Topology
open scoped unitInterval NNReal

namespace StateSpace

/-! ## Entropy and readings -/

section

variable {A : StateSpace} {X Y : Type}

/-- Entropy $h_x(f)$ is the Busemann function for reading $f$.
Its sign is opposite to length in the case of total reading. -/
def entropy (x : A X) (f : X → Y) : ℝ :=
  letI := A.alphabet x
  (A.readRay f).bus x

end

class Reading : Prop where
  entropy_congr {A : StateSpace} {X Y Z : Type} (x : A X) {f : X → Y} {g : X → Z}
      (h : Refines f g) (h' : Refines g f) :
      entropy x f = entropy x g
  entropy_id {A : StateSpace} {X : Type} (x : A X) :
      entropy x id = - A.length x
  entropy_const {A : StateSpace} {X Y : Type} (x : A X) (c : Y) :
      entropy x (fun _ => c) = 0
  entropy_anchor (A : StateSpace) {X Y : Type} [Alphabet X] (s : ℝ) (f : X → Y) :
      entropy (A.anchor X s) f = -s * shannon f
  lipschitz_entropy {A : StateSpace} {X Y : Type} [Alphabet X] (f : X → Y) :
      LipschitzWith ⟨√(shannon f), Real.sqrt_nonneg _⟩ (fun x : A X => entropy x f)
  continuous_entropy {A : StateSpace} {X Y : Type} (f : X → Y) :
      Continuous (fun x : A X => entropy x f)
  entropy_shift {A : StateSpace} {X Y : Type} [Alphabet X] (x : A X) (s : ℝ) (f : X → Y) :
      entropy (A.shift x s) f = entropy x f - s * shannon f
  entropy_chord {A : StateSpace} {X Y : Type} (x y : A X) (t : I) (f : X → Y) :
      entropy (chord x y t) f ≤ (1 - t : ℝ) * entropy x f + t * entropy y f
  entropy_wCenter {A : StateSpace} {X Y : Type} (x : C(Circle,A X)) (f : X → Y) :
      entropy (wCenter x) f ≤ ∫ z, entropy (x z) f ∂circleMeasure
  entropy_pack {A : StateSpace} {X Y Z W : Type} (x : A X) (y : A Y) (f : X → Z) (g : Y → W) :
      entropy ((Wiring.pack x y)) (Prod.map f g) = entropy x f + entropy y g
  entropy_pack_left {A : StateSpace} {X Y Z : Type} (x : A X) (y : A Y) (f : X → Z) :
      entropy ((Wiring.pack x y)) (fun p => f p.1) = entropy x f
  entropy_pack_right {A : StateSpace} {X Y Z : Type} (x : A X) (y : A Y) (f : Y → Z) :
      entropy ((Wiring.pack x y)) (fun p => f p.2) = entropy y f
  entropy_run {A : StateSpace} {X Y Z : Type} (e : X ≃ Y) (x : A X) (f : Y → Z) :
      entropy (run e x) f = entropy x (fun z => f (e z))
  entropy_refines_lip {A : StateSpace} {X Y Z : Type} [Alphabet X]
      {f : X → Y} {g : X → Z} (h : Refines f g) (x y : A X) :
      entropy x f - entropy x g ≤ entropy y f - entropy y g +
      √(shannon f - shannon g) * dist x y
  entropy_pair_le {A : StateSpace} {X Y Z W : Type} (x : A X) (e : X ≃ (Y × Z) × W) :
      entropy x (fun p => (e p).1) ≤
      entropy x (fun p => (e p).1.1) + entropy x (fun p => (e p).1.2)
  entropy_total_le {A : StateSpace} {X Y Z W : Type} (x : A X) (e : X ≃ (Y × Z) × W) :
      entropy x (fun p => (e p).2) - A.length x ≤
      entropy x (fun p => ((e p).1.1, (e p).2)) +
        entropy x (fun p => ((e p).1.2, (e p).2))
  entropy_axes {A : StateSpace} {X Q K : Type} (x : A X) (e : X ≃ Q × K) :
      - A.length x ≤ entropy x (fun p => (e p).1) + entropy x (fun p => (e p).2)
  dist_shift_left {A : StateSpace} {X Y : Type}
      (z : A (X × Y)) (x : A X) (y : A Y) {s : ℝ} (hs : 0 ≤ s) :
      dist z ((Wiring.pack (A.shift x s) y)) ^ 2 ≤ dist z ((Wiring.pack x y)) ^ 2 +
      2 * s * (entropy z Prod.fst + A.length x) + s ^ 2 * width X
  dist_shift_right {A : StateSpace} {X Y : Type}
      (z : A (X × Y)) (x : A X) (y : A Y) {s : ℝ} (hs : 0 ≤ s) :
      dist z ((Wiring.pack x (A.shift y s))) ^ 2 ≤ dist z ((Wiring.pack x y)) ^ 2 +
      2 * s * (entropy z Prod.snd + A.length y) + s ^ 2 * width Y

export Reading (
  entropy_congr entropy_id entropy_const entropy_anchor lipschitz_entropy continuous_entropy
  entropy_shift entropy_chord entropy_wCenter entropy_pack entropy_pack_left entropy_pack_right
  entropy_run entropy_refines_lip entropy_pair_le entropy_total_le entropy_axes dist_shift_left
  dist_shift_right)

/-! ## Shear defects -/

section

variable {A : StateSpace} {X Y : Type} [AddCommGroup Y]

/-- Defect: by the entropy of the sheared reading. -/
def defect (f : X → Y) (x : A X) (y : A Y) : ℝ :=
  entropy ((Wiring.pack x y)) (fun p => p.2 - f p.1) + A.length y

/-- Identity defect; argument order **target**, then **source**. -/
def D (target source : A Y) : ℝ := defect id source target

/-- Distance moved by shear (un-squared). -/
def displacement (f : X → Y) (x : A X) (y : A Y) : ℝ :=
  dist (run (shear f) ((Wiring.pack x y))) ((Wiring.pack x y))

end

class DefectLaw : Prop where
  defect_nonneg {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
      0 ≤ defect f x y
  defect_zero {A : StateSpace} {X Y : Type} [AddCommGroup Y] (x : A X) (y : A Y) :
      defect (fun _ => 0) x y = 0
  defect_eq_zero {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y)
      (h : run (shear f) ((Wiring.pack x y)) = (Wiring.pack x y)) :
      defect f x y = 0
  defect_shift {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) (s : ℝ) :
      defect f (A.shift x s) (A.shift y s) = defect f x y
  D_sub {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :
      D x y - D y x = A.length x - A.length y
  continuous_defect {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) :
      Continuous (fun p : A X × A Y => defect f p.1 p.2)
  defect_chord {A : StateSpace} {X Y : Type} [AddCommGroup Y]
      (f : X → Y) (x x' : A X) (y y' : A Y) (t : I) :
      defect f (chord x x' t) (chord y y' t) ≤
      (1 - t : ℝ) * defect f x y + t * defect f x' y'
  defect_wCenter {A : StateSpace} {X Y : Type} [AddCommGroup Y]
      (f : X → Y) (x : C(Circle,A X)) (y : C(Circle,A Y)) :
      defect f (wCenter x) (wCenter y) ≤ ∫ z, defect f (x z) (y z) ∂circleMeasure
  defect_run {A : StateSpace} {X Y Z : Type} [AddCommGroup Y]
      (e : X ≃ Z) (x : A X) (y : A Y) (f : Z → Y) :
      defect f (run e x) y = defect (fun p => f (e p)) x y
  defect_run_target {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
      (e : Y ≃+ Z) (x : A X) (y : A Y) (f : X → Z) :
      defect f x (run e.toEquiv y) = defect (fun p => e.symm (f p)) x y
  defect_pack {A : StateSpace} {X Y Z W : Type} [AddCommGroup Z] [AddCommGroup W]
      (f : X → Z) (g : Y → W) (x : A X) (y : A Y) (z : A Z) (w : A W) :
      defect (Prod.map f g) ((Wiring.pack x y)) ((Wiring.pack z w)) = defect f x z + defect g y w
  defect_pack_src {A : StateSpace} {X Y Z : Type} [AddCommGroup Z]
      (f : X → Z) (x : A X) (y : A Y) (z : A Z) :
      defect (fun p => f p.1) ((Wiring.pack x y)) z = defect f x z
  defect_pack_tgt {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
      (f : X → Y) (x : A X) (y : A Y) (z : A Z) :
      defect (fun p => (f p, 0)) x ((Wiring.pack y z)) = defect f x y
  defect_row {A : StateSpace} {X Y Z : Type} [AddCommGroup Z]
      (f : X → Z) (g : Y → Z) (x : A X) (y : A Y) (z : A Z) :
      defect (fun p => f p.1 + g p.2) ((Wiring.pack x y)) z ≤ defect f x z + defect g y z
  defect_col {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
      (f : X → Y) (g : X → Z) (x : A X) (y : A Y) (z : A Z) :
      defect (fun p => (f p,g p)) x ((Wiring.pack y z)) ≤ defect f x y + defect g x z
  entropy_key {A : StateSpace} {X Q K Y : Type} [AddCommGroup Y]
      (x : A X) (y : A Y) (e : X ≃ Q × K) (f : X → Y) (g : Y → Equiv.Perm Q) :
      entropy x (fun p => (e p).1) ≤
      entropy ((Wiring.pack x y)) (fun p => g (p.2 - f p.1) (e p.1).1) + defect f x y
  defect_triangle {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
      (f : X → Y) (g : Y → Z) (h : X → Z)
      (x : A X) (y : A Y) (z : A Z) :
      defect h x z ≤ defect f x y +
      defect (fun p => h p.1 + g (p.2 - f p.1)) ((Wiring.pack x y)) z
  defect_comp {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
      (f : X → Y) (g : Y →+ Z) (x : A X) (y : A Y) (z : A Z) :
      defect (fun p => g (f p)) x z ≤ defect f x y + defect g y z
  defect_add {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f g : X → Y) (x : A X) (y z : A Y) :
      defect (fun p => f p + g p) x y ≤ defect f x y + defect g x z + D y z

export DefectLaw (
  defect_nonneg defect_zero defect_eq_zero defect_shift D_sub continuous_defect defect_chord
  defect_wCenter defect_run defect_run_target defect_pack defect_pack_src defect_pack_tgt
  defect_row defect_col entropy_key defect_triangle defect_comp defect_add)

/-! ## Caps and shear test -/

section

variable {A : StateSpace} {X : Type}

/-- Lower cap $l$: controls arbitrary permutations of fresh labels at temperature $l$. -/
def Lower (l : ℝ) (x : A X) : Prop :=
  ∀ {Y : Type} [Alphabet Y] (f : X → Equiv.Perm Y),
    run (byKey f) ((Wiring.pack x (A.anchor Y l))) = (Wiring.pack x (A.anchor Y l))

variable [AddCommGroup X]

/-- Upper cap $u$: allows translations controlled by fresh labels at temperature $u$. -/
def Upper (u : ℝ) (x : A X) : Prop :=
  ∀ {Y : Type} [Alphabet Y] (f : Y → X),
    run (shear f) ((Wiring.pack (A.anchor Y u) x)) = (Wiring.pack (A.anchor Y u) x)

structure Caps (l u : ℝ) (x : A X) : Prop where
  ordered : l ≤ u
  lower : Lower l x
  upper : Upper u x

end

class ControlLaw : Prop where
  Lower_mono {A : StateSpace} {X : Type} {l k : ℝ} {x : A X} (h : Lower l x) (hk : k ≤ l) :
      Lower k x
  Upper_mono {A : StateSpace} {X : Type} [AddCommGroup X]
      {u k : ℝ} {x : A X} (h : Upper u x) (hk : u ≤ k) :
      Upper k x
  Caps_mono {A : StateSpace} {X : Type} [AddCommGroup X]
      {l u l' u' : ℝ} {x : A X} (h : Caps l u x) (hl : l' ≤ l) (hu : u ≤ u') :
      Caps l' u' x
  lower_pack {A : StateSpace} {X Y : Type} (l : ℝ) (x : A X) (y : A Y) :
      Lower l ((Wiring.pack x y)) ↔ Lower l x ∧ Lower l y
  isClosed_lower {A : StateSpace} {X : Type} (t : ℝ) :
      IsClosed {x : A X | Lower t x}
  Lower_pack {A : StateSpace} {X Y : Type}
      {t : ℝ} {x : A X} {y : A Y} (hx : Lower t x) (hy : Lower t y) :
      Lower t ((Wiring.pack x y))
  Lower_run {A : StateSpace} {X Y : Type} {t : ℝ} {x : A X} (hx : Lower t x) (e : X ≃ Y) :
      Lower t (run e x)
  Lower_shift {A : StateSpace} {X : Type} {t : ℝ} {x : A X} (hx : Lower t x) (s : ℝ) :
      Lower (t+s) (A.shift x s)
  upper_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
      (t : ℝ) (x : A X) (y : A Y) :
      Upper t (show A (X × Y) from Wiring.pack x y) ↔ Upper t x ∧ Upper t y
  isClosed_upper {A : StateSpace} {X : Type} [AddCommGroup X] (t : ℝ) :
      IsClosed {x : A X | Upper t x}
  Upper_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
      {t : ℝ} {x : A X} {y : A Y} (hx : Upper t x) (hy : Upper t y) :
      Upper t (show A (X × Y) from Wiring.pack x y)
  Upper_run {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
      {t : ℝ} {x : A X} (hx : Upper t x) (e : X ≃+ Y) :
      Upper t (run e.toEquiv x)
  Upper_shift {A : StateSpace} {X : Type} [AddCommGroup X] {t : ℝ} {x : A X} (hx : Upper t x) (s : ℝ) :
      Upper (t+s) (A.shift x s)
  caps_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
      (l u : ℝ) (x : A X) (y : A Y) :
      Caps l u (show A (X × Y) from Wiring.pack x y) ↔ Caps l u x ∧ Caps l u y
  isClosed_caps {A : StateSpace} {X : Type} [AddCommGroup X] (l u : ℝ) :
      IsClosed {x : A X | Caps l u x}
  Caps_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
      {l u : ℝ} {x : A X} {y : A Y} (hx : Caps l u x) (hy : Caps l u y) :
      Caps l u (show A (X × Y) from Wiring.pack x y)
  Caps_run {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
      {l u : ℝ} {x : A X} (hx : Caps l u x) (e : X ≃+ Y) :
      Caps l u (run e.toEquiv x)
  Caps_shift {A : StateSpace} {X : Type} [AddCommGroup X]
      {l u : ℝ} {x : A X} (hx : Caps l u x) (s : ℝ) :
      Caps (l+s) (u+s) (A.shift x s)
  Lower_chord {A : StateSpace} {X : Type} {v : ℝ} {x y : A X}
      (hx : Lower v x) (hy : Lower v y) (t : I) :
      Lower v (chord x y t)
  lower_wCenter {A : StateSpace} {X : Type} {v : ℝ} (x : C(Circle,A X))
      (hx : ∀ z, Lower v (x z)) :
      Lower v (wCenter x)
  Upper_chord {A : StateSpace} {X : Type} [AddCommGroup X] {v : ℝ} {x y : A X}
      (hx : Upper v x) (hy : Upper v y) (t : I) :
      Upper v (chord x y t)
  upper_wCenter {A : StateSpace} {X : Type} [AddCommGroup X] {v : ℝ} (x : C(Circle,A X))
      (hx : ∀ z, Upper v (x z)) :
      Upper v (wCenter x)
  Caps_chord {A : StateSpace} {X : Type} [AddCommGroup X] {l u : ℝ} {x y : A X}
      (hx : Caps l u x) (hy : Caps l u y) (t : I) :
      Caps l u (chord x y t)
  caps_wCenter {A : StateSpace} {X : Type} [AddCommGroup X] {l u : ℝ} (x : C(Circle,A X))
      (hx : ∀ z, Caps l u (x z)) :
      Caps l u (wCenter x)
  lower_iff {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X] (l : ℝ) (x : A X) :
      Lower l x ↔ run (shear id) ((Wiring.pack x (A.anchor X l))) = (Wiring.pack x (A.anchor X l))
  upper_iff {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X] (u : ℝ) (x : A X) :
      Upper u x ↔ run (shear id) ((Wiring.pack (A.anchor X u) x)) = (Wiring.pack (A.anchor X u) x)
  lower_anchor (A : StateSpace) {X : Type} [Alphabet X] (t : ℝ) :
      Lower t (A.anchor X t)
  upper_anchor (A : StateSpace) {X : Type} [AddCommGroup X] [Alphabet X] (t : ℝ) :
      Upper t (A.anchor X t)
  caps_anchor (A : StateSpace) {X : Type} [AddCommGroup X] [Alphabet X]
      {l u t : ℝ} (hl : l ≤ t) (hu : t ≤ u) :
      Caps l u (A.anchor X t)
  lower_read (A : StateSpace) {X Y : Type} [Alphabet X] (f : X → Y) {t : ℝ} (ht : 0 ≤ t) :
      Lower 0 (A.read f t)
  Lower_le_length {A : StateSpace} {X : Type} {l : ℝ} {x : A X} (h : Lower l x) :
      l * width X ≤ A.length x
  Upper_length_le {A : StateSpace} {X : Type} [AddCommGroup X] {u : ℝ} {x : A X} (h : Upper u x) :
      A.length x ≤ u * width X
  displacement_sq_le {A : StateSpace} {X Y : Type} [AddCommGroup Y]
      (f : X → Y) {l u : ℝ} {x : A X} {y : A Y}
      (hx : Lower l x) (hy : Upper u y) (hl : l ≤ u) :
      displacement f x y ^ 2 ≤ 2 * (u-l) * defect f x y
  fix_shear {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) {l : ℝ} {x : A X} {y : A Y}
      (hx : Lower l x) (hy : Upper l y) :
      run (shear f) ((Wiring.pack x y)) = (Wiring.pack x y)
  defect_eq_zero_of_caps {A : StateSpace} {X Y : Type} [AddCommGroup Y]
      (f : X → Y) {l : ℝ} {x : A X} {y : A Y}
      (hx : Lower l x) (hy : Upper l y) :
      defect f x y = 0
  defect_le {A : StateSpace} {X Y : Type} [Alphabet X] [AddCommGroup Y]
      (f : X → Y) {l u : ℝ} {x : A X} {y : A Y}
      (hx : Lower l x) (hy : Upper u y) (hl : l ≤ u) :
      defect f x y ≤ 8 * (u-l) * shannon f
  defect_le_perturb {A : StateSpace} {X Y : Type} [Alphabet X] [AddCommGroup Y]
      (f g : X → Y) {l u : ℝ} {x : A X} {y : A Y}
      (hx : Lower l x) (hy : Upper u y) (hl : l ≤ u) :
      defect f x y ≤ defect g x y + 8 * (u-l) * shannon (fun p => f p - g p)
  D_anchor (A : StateSpace) {X : Type} [AddCommGroup X] [Alphabet X] (t s : ℝ) :
      D (A.anchor X t) (A.anchor X s) = width X * max (t-s) 0
  Caps_eq_anchor {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X]
      {l : ℝ} {x : A X} (h : Caps l l x) :
      x = A.anchor X l
  entropy_le_perturb {A : StateSpace} {X K Y : Type} [Alphabet X] [AddCommGroup Y] [Alphabet Y]
      (e : X × Y ≃ Y × K) (f : X → Y)
      {l u : ℝ} {x : A X} {y : A Y} (hx : Lower l x) (hy : Caps l u y) :
      entropy ((Wiring.pack x y)) (fun p => (e p).1) ≤
      entropy ((Wiring.pack x y)) (fun p => p.2 - f p.1) +
        8 * (u-l) * shannon (fun p => (e p).1 - (p.2 - f p.1))
  dist_le_displacement {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :
      dist x y ≤ 2 * displacement id x y + displacement id y x
  Caps_dist_lower {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X]
      {x : A X} {l u : ℝ} (hx : Caps l u x) :
      dist x (A.anchor X l) ^ 2 ≤ (u-l) * (A.length x - l * width X)
  Caps_dist_upper {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X]
      {x : A X} {l u : ℝ} (hx : Caps l u x) :
      dist x (A.anchor X u) ^ 2 ≤ (u-l) * (u * width X - A.length x)
  displacement_neg {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
      displacement (fun p => - f p) x y = displacement f x y

export ControlLaw (
  lower_pack isClosed_lower upper_pack isClosed_upper caps_pack isClosed_caps lower_wCenter
  upper_wCenter caps_wCenter lower_iff upper_iff lower_anchor upper_anchor caps_anchor
  lower_read displacement_sq_le fix_shear defect_eq_zero_of_caps defect_le defect_le_perturb
  D_anchor entropy_le_perturb dist_le_displacement displacement_neg)

alias Lower.mono := ControlLaw.Lower_mono
alias Upper.mono := ControlLaw.Upper_mono
alias Caps.mono := ControlLaw.Caps_mono
alias Lower.pack := ControlLaw.Lower_pack
alias Lower.run := ControlLaw.Lower_run
alias Lower.shift := ControlLaw.Lower_shift
alias Upper.pack := ControlLaw.Upper_pack
alias Upper.run := ControlLaw.Upper_run
alias Upper.shift := ControlLaw.Upper_shift
alias Caps.pack := ControlLaw.Caps_pack
alias Caps.run := ControlLaw.Caps_run
alias Caps.shift := ControlLaw.Caps_shift
alias Lower.chord := ControlLaw.Lower_chord
alias Upper.chord := ControlLaw.Upper_chord
alias Caps.chord := ControlLaw.Caps_chord
alias Lower.le_length := ControlLaw.Lower_le_length
alias Upper.length_le := ControlLaw.Upper_length_le
alias Caps.eq_anchor := ControlLaw.Caps_eq_anchor
alias Caps.dist_lower := ControlLaw.Caps_dist_lower
alias Caps.dist_upper := ControlLaw.Caps_dist_upper

/-! ## Splitting -/

section
variable {A : StateSpace} {Q K : Type}

/-- Both sides of a register split are themselves registers. -/
lemma alphabets (x : A (Q × K)) : Alphabet Q ∧ Alphabet K :=
  letI := A.alphabet x
  ⟨Alphabet.of_dvd (Y := Q × K) (by rw [Nat.card_prod]; exact dvd_mul_right ..),
   Alphabet.of_dvd (Y := Q × K) (by rw [Nat.card_prod]; exact dvd_mul_left ..)⟩

/-- Components of the projection onto products. -/
def splitPair (x : A (Q × K)) : A Q × A K := by
  classical
  letI := (alphabets x).1
  letI := (alphabets x).2
  exact if h : ∃ p : A Q × A K, ∀ (q : A Q) (k : A K),
      dist x ((Wiring.pack p.1 p.2)) ≤ dist x ((Wiring.pack q k))
    then h.choose else (A.anchor Q 0, A.anchor K 0)

def splitQ (x : A (Q × K)) : A Q := (splitPair x).1

def splitK (x : A (Q × K)) : A K := (splitPair x).2

def splitState (x : A (Q × K)) : A (Q × K) :=
  (Wiring.pack (splitQ x) (splitK x))

end

class SplitLaw : Prop where
  split_proj {A : StateSpace} {Q K : Type} (x : A (Q × K)) (q : A Q) (k : A K) :
      dist x (splitState x) ^ 2 + dist (splitState x) ((Wiring.pack q k)) ^ 2 ≤ dist x ((Wiring.pack q k)) ^ 2
  dist_split {A : StateSpace} {Q K : Type} (x y : A (Q × K)) :
      dist (splitState x) (splitState y) ≤ dist x y
  split_pack {A : StateSpace} {Q K : Type} (q : A Q) (k : A K) :
      splitState ((Wiring.pack q k)) = (Wiring.pack q k)
  split_length {A : StateSpace} {Q K : Type} (x : A (Q × K)) :
      A.length (splitState x) = A.length x
  split_shift {A : StateSpace} {Q K : Type} (x : A (Q × K)) (t : ℝ) :
      splitState (A.shift x t) = A.shift (splitState x) t
  split_run {A : StateSpace} {Q K R L : Type} (x : A (Q × K)) (e : Q ≃ R) (d : K ≃ L) :
      splitState (run (e.prodCongr d) x) = run (e.prodCongr d) (splitState x)
  split_tensor {A : StateSpace} {Q K R L : Type} (x : A (Q × K)) (y : A (R × L)) :
      splitState (run (Equiv.prodProdProdComm ..) ((Wiring.pack x y))) =
      run (Equiv.prodProdProdComm ..) ((Wiring.pack (splitState x) (splitState y)))
  split_swap {A : StateSpace} {Q K : Type} (x : A (Q × K)) :
      splitState (run (Equiv.prodComm ..) x) = run (Equiv.prodComm ..) (splitState x)
  split_preserves {A : StateSpace} {Q K : Type}
      {s : Set (A (Q × K))} (hc : IsClosed s) (hg : Geoconvex s)
      (hf : ∀ n, Set.MapsTo (A.flipPair n) s s) :
      Set.MapsTo splitState s s

export SplitLaw (
  split_proj dist_split split_pack split_length split_shift split_run split_tensor split_swap
  split_preserves)

/-! ## Grading -/

section
variable {A : StateSpace} {X Q K : Type}

/-- Asymptotic translation towards quotient reading. -/
def raise (s : ℝ≥0) (x : A (Q × K)) : A (Q × K) :=
  letI := A.alphabet x
  (A.readRay Prod.fst).flow s x

/-- Finite-time grading circuit. -/
def gradeStep (s : ℝ≥0) (x : A (Q × K)) : A (Q × K) :=
  (Wiring.pack (A.shift (splitQ (raise s x)) (-s)) (splitK (raise s x)))

/-- Infinite-time grading circuit. -/
def grade (x : A (Q × K)) : A (Q × K) :=
  letI : Nonempty (A (Q × K)) := ⟨x⟩
  limUnder atTop (fun s => gradeStep s x)

/-- Quotient output in chart $e$. -/
def gradeQuotient (e : X ≃ Q × K) (x : A X) : A Q :=
  splitQ (grade (run e x))

/-- Kernel output in chart $e$. -/
def gradeKernel (e : X ≃ Q × K) (x : A X) : A K :=
  splitK (grade (run e x))

end

class GradeLaw : Prop where
  tendsto_grade {A : StateSpace} {Q K : Type} (x : A (Q × K)) :
      Tendsto (fun s => gradeStep s x) atTop (𝓝 (grade x))
  grade_pack {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) :
      grade (run e x) = (Wiring.pack (gradeQuotient e x) (gradeKernel e x))
  grade_length {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) :
      A.length (gradeQuotient e x) + A.length (gradeKernel e x) = A.length x
  gradeQuotient_length {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) :
      A.length (gradeQuotient e x) = - entropy x (fun p => (e p).1)
  dist_grade {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x y : A X) :
      dist (gradeQuotient e x) (gradeQuotient e y) ^ 2 + dist (gradeKernel e x) (gradeKernel e y) ^ 2 ≤ dist x y ^ 2
  gradeQuotient_allQ {A : StateSpace} {X : Type} (x : A X) :
      gradeQuotient (allQ X) x = x
  gradeKernel_allK {A : StateSpace} {X : Type} (x : A X) :
      gradeKernel (allK X) x = x
  dist_gradeQuotient {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x y : A X) :
      dist (gradeQuotient e x) (gradeQuotient e y) ≤ dist x y
  gradeQuotient_shift {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) (s : ℝ) :
      gradeQuotient e (A.shift x s) = A.shift (gradeQuotient e x) s
  gradeQuotient_pack {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (q : A Q) (k : A K) :
      gradeQuotient e (run e.symm ((Wiring.pack q k))) = q
  gradeQuotient_anchor (A : StateSpace) {X Q K : Type} [Alphabet X] [Alphabet Q] (e : X ≃ Q × K) (s : ℝ) :
      gradeQuotient e (A.anchor X s) = A.anchor Q s
  gradeQuotient_zip {A : StateSpace} {X Q K Y R L : Type}
      (e : X ≃ Q × K) (d : Y ≃ R × L) (x : A X) (y : A Y) :
      gradeQuotient (zipChart e d) ((Wiring.pack x y)) = (Wiring.pack (gradeQuotient e x) (gradeQuotient d y))
  dist_gradeKernel {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x y : A X) :
      dist (gradeKernel e x) (gradeKernel e y) ≤ dist x y
  gradeKernel_shift {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (x : A X) (s : ℝ) :
      gradeKernel e (A.shift x s) = A.shift (gradeKernel e x) s
  gradeKernel_pack {A : StateSpace} {X Q K : Type} (e : X ≃ Q × K) (q : A Q) (k : A K) :
      gradeKernel e (run e.symm ((Wiring.pack q k))) = k
  gradeKernel_anchor (A : StateSpace) {X Q K : Type} [Alphabet X] [Alphabet K] (e : X ≃ Q × K) (s : ℝ) :
      gradeKernel e (A.anchor X s) = A.anchor K s
  gradeKernel_zip {A : StateSpace} {X Q K Y R L : Type}
      (e : X ≃ Q × K) (d : Y ≃ R × L) (x : A X) (y : A Y) :
      gradeKernel (zipChart e d) ((Wiring.pack x y)) = (Wiring.pack (gradeKernel e x) (gradeKernel d y))
  gradeQuotient_run {A : StateSpace} {X Q K Y R L : Type} (e : X ≃ Q × K) (d : Y ≃ R × L)
      (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
      (H : ∀ q k, d (f (e.symm (q,k))) = (g q,h k)) (x : A X) :
      gradeQuotient d (run f x) = run g (gradeQuotient e x)
  gradeKernel_run {A : StateSpace} {X Q K Y R L : Type} (e : X ≃ Q × K) (d : Y ≃ R × L)
      (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
      (H : ∀ q k, d (f (e.symm (q,k))) = (g q,h k)) (x : A X) :
      gradeKernel d (run f x) = run h (gradeKernel e x)
  raise_pack {A : StateSpace} {Q K : Type} (q : A Q) (k : A K) (s : ℝ≥0) :
      raise s ((Wiring.pack q k)) = (Wiring.pack (A.shift q s) k)
  entropy_grade {A : StateSpace} {X Q K R L : Type} (e : X ≃ Q × K) (x : A X) (f : Q → R) (g : K → L) :
      entropy (gradeQuotient e x) f + entropy (gradeKernel e x) g ≤
      entropy x (fun p => (f (e p).1, g (e p).2))
  entropy_gradeQuotient {A : StateSpace} {X Q K R : Type} (e : X ≃ Q × K) (x : A X) (f : Q → R) :
      entropy (gradeQuotient e x) f ≤ entropy x (fun p => f (e p).1)
  entropy_gradeKernel {A : StateSpace} {X Q K R : Type} (e : X ≃ Q × K) (x : A X) (f : K → R) :
      entropy (gradeKernel e x) f ≤ entropy x (fun p => f (e p).2)

export GradeLaw (
  tendsto_grade grade_pack grade_length gradeQuotient_length dist_grade gradeQuotient_allQ gradeKernel_allK
  dist_gradeQuotient gradeQuotient_shift gradeQuotient_pack gradeQuotient_anchor gradeQuotient_zip dist_gradeKernel gradeKernel_shift
  gradeKernel_pack gradeKernel_anchor gradeKernel_zip gradeQuotient_run gradeKernel_run raise_pack entropy_grade
  entropy_gradeQuotient entropy_gradeKernel)

/-! ## D4 and consequences -/

/-- Lower output of comparator on (x,y). -/
def lowOut {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) : A X :=
  gradeQuotient (diffChart X) ((Wiring.pack x y))

/-- Higher output. -/
def highOut {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) : A X :=
  gradeKernel (diffChart X) ((Wiring.pack x y))

class FlagLaw : Prop where
  defect_grade {A : StateSpace} {X Q K Y R L : Type} [AddCommGroup Y] [AddCommGroup R] [AddCommGroup L]
      {e : X ≃ Q × K} {d : Y ≃ R × L}
      {f : X → Y} {g : Q → R} {h : K → L} (hd : GoodChart d)
      (H : Triangular e d f g h) {x : A X} {y : A Y}
      {l u : ℝ} (hx : Lower l x) (hy : Caps l u y) :
      defect g (gradeQuotient e x) (gradeQuotient d y) +
      defect h (gradeKernel e x) (gradeKernel d y) ≤ defect f x y
  displacement_grade {A : StateSpace} {X Q K Y R L : Type}
      [AddCommGroup Y] [AddCommGroup R] [AddCommGroup L]
      {e : X ≃ Q × K} {d : Y ≃ R × L}
      {f : X → Y} {g : Q → R} {h : K → L} (hd : GoodChart d)
      (H : Triangular e d f g h) {x : A X} {y : A Y}
      {l u : ℝ} (hx : Lower l x) (hy : Caps l u y) :
      displacement g (gradeQuotient e x) (gradeQuotient d y) ^ 2 +
      displacement h (gradeKernel e x) (gradeKernel d y) ^ 2 ≤ displacement f x y ^ 2
  Lower_gradeQuotient {A : StateSpace} {X Q K : Type} {l : ℝ} {x : A X} (hx : Lower l x) (e : X ≃ Q × K) :
      Lower l (gradeQuotient e x)
  Lower_gradeKernel {A : StateSpace} {X Q K : Type} {l : ℝ} {x : A X} (hx : Lower l x) (e : X ≃ Q × K) :
      Lower l (gradeKernel e x)
  upper_gradeQuotient_mix {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X)
      {u : ℝ} {y : A Y} (hy : Upper u y) :
      Upper u (gradeQuotient (mixQuot f) ((Wiring.pack x y)))
  Caps_gradeQuotient {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
      {l u : ℝ} {x : A X} (hx : Caps l u x)
      {e : X ≃ Q × K} (he : GoodChart e) :
      Caps l u (gradeQuotient e x)
  gradeQuotient_section {A : StateSpace} {X Q K Y R L : Type}
      [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
      {e : X ≃ Q × K} (he : GoodChart e)
      (d : Y ≃ R × L) (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
      (H : Triangular d e f.symm g.symm h.symm)
      {x : A X} {l u : ℝ} (hx : Caps l u x) :
      gradeQuotient d (run f x) = run g (gradeQuotient e x)
  Caps_gradeKernel {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
      {l u : ℝ} {x : A X} (hx : Caps l u x)
      {e : X ≃ Q × K} (he : GoodChart e) :
      Caps l u (gradeKernel e x)
  gradeKernel_section {A : StateSpace} {X Q K Y R L : Type}
      [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
      {e : X ≃ Q × K} (he : GoodChart e)
      (d : Y ≃ R × L) (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
      (H : Triangular d e f.symm g.symm h.symm)
      {x : A X} {l u : ℝ} (hx : Caps l u x) :
      gradeKernel d (run f x) = run h (gradeKernel e x)
  length_lowOut {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :
      A.length (lowOut x y) = A.length x - D x y
  length_highOut {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :
      A.length (highOut x y) = A.length y + D x y
  Caps_lowOut {A : StateSpace} {X : Type} [AddCommGroup X] {l u l' u' : ℝ} {x y : A X}
      (hx : Caps l u x) (hy : Caps l' u' y) :
      Caps (min l l') (min u u') (lowOut x y)
  Caps_highOut {A : StateSpace} {X : Type} [AddCommGroup X] {l u l' u' : ℝ} {x y : A X}
      (hx : Caps l u x) (hy : Caps l' u' y) :
      Caps (max l l') (max u u') (highOut x y)
  dist_gradeQuotient_mix {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X]
      {l : ℝ} {x : A X} (hx : Lower l x) (t : ℝ) :
      dist (gradeQuotient (mixQuot id) ((Wiring.pack x (A.anchor X t)))) x ≤ displacement id (A.anchor X t) x
  separation {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
      {l u : ℝ} {e : X ≃ Q × K} (he : GoodChart e)
      {x : A X} (hx : Caps l u x) {s : ℝ≥0} (hs : u-l ≤ s) :
      dist (raise s (run e x)) ((Wiring.pack (A.shift (gradeQuotient e x) s) (gradeKernel e x))) ≤ 6 * displacement id x x
  defect_gradeQuotient_out {A : StateSpace} {X Q K Y : Type} [AddCommGroup Y]
      (e : X ≃ Q × K) (x : A X) (y : A Y) (f : Q → Y) :
      defect f (gradeQuotient e x) y ≤ defect (fun p => f (e p).1) x y
  defect_gradeKernel_in {A : StateSpace} {X Q K Y : Type} [AddCommGroup Q] [AddCommGroup K] [AddCommGroup Y]
      {e : Y ≃ Q × K} (he : GoodChart e)
      (x : A X) (y : A Y) (f : X → K) :
      defect f x (gradeKernel e y) ≤ defect (fun p => e.symm (0, f p)) x y
  defect_gradeQuotient_in {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
      {e : X ≃ Q × K} (he : GoodChart e)
      {l u : ℝ} {x : A X} (hx : Caps l u x) :
      defect (fun p => (e p).1) x (gradeQuotient e x) ≤ D x x
  defect_gradeKernel_out {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
      {e : X ≃ Q × K} (he : GoodChart e)
      {l u : ℝ} {x : A X} (hx : Caps l u x) :
      defect (fun k => e.symm (0, k)) (gradeKernel e x) x ≤ D x x
  dist_capUpper {A : StateSpace} {X Y : Type} [AddCommGroup Y] [Alphabet Y]
      (e : X ≃ Y) {l : ℝ} {x : A X} (hx : Lower l x) (t : ℝ) :
      dist (gradeQuotient (mixQuot e) ((Wiring.pack x (A.anchor Y t)))) (run e x) ≤
      displacement id (A.anchor Y t) (run e x)

export FlagLaw (
  defect_grade displacement_grade upper_gradeQuotient_mix gradeQuotient_section gradeKernel_section length_lowOut
  length_highOut dist_gradeQuotient_mix separation defect_gradeQuotient_out defect_gradeKernel_in defect_gradeQuotient_in
  defect_gradeKernel_out dist_capUpper)

alias Lower.gradeQuotient := FlagLaw.Lower_gradeQuotient
alias Lower.gradeKernel := FlagLaw.Lower_gradeKernel
alias Caps.gradeQuotient := FlagLaw.Caps_gradeQuotient
alias Caps.gradeKernel := FlagLaw.Caps_gradeKernel
alias Caps.lowOut := FlagLaw.Caps_lowOut
alias Caps.highOut := FlagLaw.Caps_highOut

/-- Calculus theorem bundle. Assembly node. -/
class Facts : Prop extends Reading, DefectLaw, ControlLaw, SplitLaw, GradeLaw, FlagLaw

end StateSpace

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.StateSpace.FiniteProduct
section

/-!
# Lengths and distances in finite products of states
-/

section
noncomputable section
/-- Additive split at a coordinate. -/
def OAI.NumberTheory.Transcendence.Schanuel.Circuit.peelAdd {J : Type} (i : J) (X : J → Type)
    [DecidableEq J] [∀ j, Add (X j)] :
    (∀ j, X j) ≃+ X i × (∀ j : {j // j ≠ i}, X j) :=
  { Equiv.piSplitAt i X with map_add' := fun _ _ => rfl }

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace

open Circuit CAT
open scoped unitInterval

variable {J : Type} {X Y : J → Type} {Z : Type}

theorem anchor_pi (A : StateSpace) [fi : Finite J] (X : J → Type) [∀ j, Alphabet (X j)] (t : ℝ) :
    A.anchor (∀ j, X j) t = packPi (fun j => A.anchor (X j) t) := by
  induction J, fi using nary_induction_fin with
  | empty => exact Subsingleton.elim _ _
  | peel J i ih =>
    rw [packPi_splitAt _ i, ← ih (fun j => X j), ← A.anchor_prod]
    exact (A.run_anchor (Equiv.piSplitAt i X).symm t).symm

theorem shift_packPi (A : StateSpace) [fi : Finite J] (x : ∀ j, A (X j)) (t : ℝ) :
    A.shift (packPi x) t = packPi (fun j => A.shift (x j) t) := by
  induction J, fi using nary_induction_fin with
  | empty => exact Subsingleton.elim _ _
  | peel J i ih =>
    rw [packPi_splitAt (fun j => A.shift (x j) t) i, packPi_splitAt x i,
      ← A.run_shift, A.shift_pack, ih]

theorem length_packPi (A : StateSpace) [fi : Fintype J] (x : ∀ j, A (X j)) :
    A.length (packPi x) = ∑ j, A.length (x j) := by
  induction J, fi using nary_induction with
  | empty =>
    let := A.alphabet (packPi x)
    rw [Subsingleton.elim (packPi x) (A.anchor _ 0), A.length_anchor]
    simp
  | peel J i ih =>
    rw [packPi_splitAt x i, length_run, length_pack, ih,
      Fintype.sum_eq_add_sum_subtype_ne (fun j => A.length (x j)) i]

variable {A : StateSpace}

theorem chord_packPi [fi : Finite J] (x y : ∀ j, A (X j)) (t : I) :
    chord (packPi x) (packPi y) t = packPi (fun j => chord (x j) (y j) t) := by
  induction J, fi using nary_induction_fin with
  | empty => exact Subsingleton.elim _ _
  | peel J i ih =>
    rw [packPi_splitAt (fun j => chord (x j) (y j) t) i, packPi_splitAt x i, packPi_splitAt y i,
      ← run_chord, chord_pack, ih]

theorem sq_packPi [fi : Fintype J] (x y : ∀ j, A (X j)) :
    dist (packPi x) (packPi y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  induction J, fi using nary_induction with
  | empty => rw [Subsingleton.elim (packPi x) (packPi y)]; simp
  | peel J i ih =>
    rw [packPi_splitAt x i, packPi_splitAt y i, dist_run, sq_pack, ih,
      Fintype.sum_eq_add_sum_subtype_ne (fun j => dist (x j) (y j) ^ 2) i]

theorem displacement_packPi_sq [Fintype J] [∀ j, AddCommGroup (Y j)]
    (f : ∀ j, X j → Y j) (x : ∀ j, A (X j)) (y : ∀ j, A (Y j)) :
    displacement (fun p j => f j (p j)) (packPi x) (packPi y) ^ 2 =
    ∑ j, displacement (f j) (x j) (y j) ^ 2 := by
  let e := (Equiv.arrowProdEquivProdArrow J X Y).symm
  have zip :
      GateSystem.seq (R := Type) (shear (fun p : ∀ j, X j => fun j => f j (p j))) e =
      GateSystem.seq (R := Type) e (Equiv.piCongrRight (fun j => shear (f j))) := rfl
  have pack : run e ((Wiring.pack (packPi x) (packPi y))) = packPi (fun j => (Wiring.pack (x j) (y j))) :=
    (packPi_pack x y).symm
  unfold displacement
  rw [← dist_run e, ← run_seq, zip, run_seq, pack, ← packPi_run, sq_packPi]

variable [Facts]

theorem lower_packPi [fi : Finite J]
    (t : ℝ) (x : ∀ j, A (X j)) :
    Lower t (packPi x) ↔ ∀ j, Lower t (x j) := by
  constructor
  · intro h i
    classical
    rw [packPi_splitAt x i] at h
    have g : Lower t _ := h.run (invG (R := Type) (Equiv.piSplitAt i X).symm)
    rw [run_inv, lower_pack] at g
    exact @And.left _ _ g
  · induction J, fi using nary_induction_fin with
    | empty =>
      let := A.alphabet (packPi x)
      rw [Subsingleton.elim (packPi x) (A.anchor _ t)]
      exact fun _ => lower_anchor A t
    | peel J i ih =>
      intro h
      rw [packPi_splitAt x i]
      exact Lower.run (Lower.pack (h i) (ih _ (fun j => h j))) (Equiv.piSplitAt i X).symm

theorem Lower.packPi [Finite J]
    {t : ℝ} {x : ∀ j, A (X j)} (h : ∀ j, Lower t (x j)) : Lower t (Circuit.packPi x) :=
  (lower_packPi ..).mpr h

theorem upper_packPi [fi : Finite J] [∀ j, AddCommGroup (X j)]
    (t : ℝ) (x : ∀ j, A (X j)) :
    Upper t (packPi x) ↔ ∀ j, Upper t (x j) := by
  constructor
  · intro h i
    classical
    rw [packPi_splitAt x i] at h
    have g : Upper t _ := h.run (peelAdd i X)
    erw [show (peelAdd i X).toEquiv = invG (R := Type) (Equiv.piSplitAt i X).symm from rfl,
      run_inv, upper_pack] at g
    exact @And.left _ _ g
  · induction J, fi using nary_induction_fin with
    | empty =>
      let := A.alphabet (packPi x)
      rw [Subsingleton.elim (packPi x) (A.anchor _ t)]
      exact fun _ => upper_anchor A t
    | peel J i ih =>
      intro h
      rw [packPi_splitAt x i]
      exact Upper.run (Upper.pack (h i) (ih _ (fun j => h j))) (peelAdd i X).symm

theorem Upper.packPi [Finite J] [∀ j, AddCommGroup (X j)]
    {t : ℝ} {x : ∀ j, A (X j)} (h : ∀ j, Upper t (x j)) : Upper t (Circuit.packPi x) :=
  (upper_packPi ..).mpr h

theorem caps_packPi [Finite J] [∀ j, AddCommGroup (X j)] (l u : ℝ) (x : ∀ j, A (X j)) :
    Caps l u (packPi x) ↔ l ≤ u ∧ ∀ j, Caps l u (x j) := by
  constructor
  · rintro ⟨hle, hlo, hup⟩
    rw [lower_packPi] at hlo
    rw [upper_packPi] at hup
    exact ⟨hle, fun j => ⟨hle, hlo j, hup j⟩⟩
  · rintro ⟨hle, h⟩
    exact ⟨hle, Lower.packPi fun j => (h j).lower, Upper.packPi fun j => (h j).upper⟩

theorem Caps.packPi [Finite J] [∀ j, AddCommGroup (X j)] {l u : ℝ} (hle : l ≤ u)
    {x : ∀ j, A (X j)} (h : ∀ j, Caps l u (x j)) : Caps l u (Circuit.packPi x) :=
  (caps_packPi ..).mpr ⟨hle, h⟩

variable [∀ j, AddCommGroup (Y j)]

private theorem defect_split [DecidableEq J] [Finite J] (f : Z → ∀ j, Y j)
    (z : A Z) (y : ∀ j, A (Y j)) (i : J) :
    defect f z (packPi y) = defect (fun p => peelAdd i Y (f p)) z
      ((Wiring.pack (y i) (packPi fun j : {j // j ≠ i} => y j))) := by
  rw [packPi_splitAt y i]
  exact defect_run_target (peelAdd i Y).symm ..

private theorem defect_subsingle {W : Type} [AddCommGroup W] [Subsingleton W]
    (f : Z → W) (z : A Z) (w : A W) : defect f z w = 0 := by
  rw [Subsingleton.elim f (fun _ => 0), defect_zero]

theorem defect_col_pi [fi : Fintype J] (f : Z → ∀ j, Y j)
    (z : A Z) (y : ∀ j, A (Y j)) :
    defect f z (packPi y) ≤ ∑ j, defect (fun p => f p j) z (y j) := by
  induction J, fi using nary_induction with
  | empty => rw [defect_subsingle]; simp
  | peel J i ih =>
    rw [defect_split _ _ _ i, Fintype.sum_eq_add_sum_subtype_ne _ i]
    exact (defect_col (fun p => f p i) (fun p (j : {j // j ≠ i}) => f p j) ..).trans
      (add_le_add le_rfl (ih _ _))

theorem defect_row_pi [fi : Fintype J] [AddCommGroup Z]
    (f : ∀ j, X j → Z) (x : ∀ j, A (X j)) (z : A Z) :
    defect (fun p => ∑ j, f j (p j)) (packPi x) z ≤ ∑ j, defect (f j) (x j) z := by
  induction J, fi using nary_induction with
  | empty => simp [defect_zero]
  | peel J i ih =>
    have he : (fun p => ∑ j, f j ((Equiv.piSplitAt i X).symm p j)) =
        (fun p => f i p.1 + ∑ j : {j // j ≠ i}, f j (p.2 j)) := by
      funext p
      obtain ⟨r, rfl⟩ := (Equiv.piSplitAt i X).surjective p
      rw [Equiv.symm_apply_apply]
      exact Fintype.sum_eq_add_sum_subtype_ne _ i
    erw [packPi_splitAt x i, defect_run, he]
    conv_rhs => rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    exact (defect_row (f i) (fun q : ∀ j : {j // j ≠ i}, X j =>
        ∑ j : {j // j ≠ i}, f j (q j)) ..).trans
      (add_le_add le_rfl (ih (fun j => f j) _))

theorem defect_packPi [fi : Fintype J] (f : ∀ j, X j → Y j)
    (x : ∀ j, A (X j)) (y : ∀ j, A (Y j)) :
    defect (fun p j => f j (p j)) (packPi x) (packPi y) =
      ∑ j, defect (f j) (x j) (y j) := by
  induction J, fi using nary_induction with
  | empty => rw [defect_subsingle]; simp
  | peel J i ih =>
    have he : (fun p => peelAdd i Y (fun j => f j ((Equiv.piSplitAt i X).symm p j))) =
        Prod.map (f i) (fun (q : ∀ j : {j // j ≠ i}, X j) (j : {j // j ≠ i}) => f j (q j)) := by
      funext p
      obtain ⟨r, rfl⟩ := (Equiv.piSplitAt i X).surjective p
      rw [Equiv.symm_apply_apply]
      rfl
    erw [defect_split _ _ _ i, packPi_splitAt x i, defect_run, he, defect_pack]
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun j => defect (f j) (x j) (y j)) i]
    exact congrArg (defect (f i) (x i) (y i) + ·) (ih (fun j => f j) (fun j => x j) (fun j => y j))



theorem D_packPi [Fintype J] (x y : ∀ j, A (Y j)) :
    D (packPi x) (packPi y) = ∑ j, D (x j) (y j) :=
  defect_packPi (fun _ => id) y x

theorem defect_packPi_src [Finite J] [AddCommGroup Z] (i : J) (f : X i → Z)
    (x : ∀ j, A (X j)) (z : A Z) :
    defect (fun p => f (p i)) (packPi x) z = defect f (x i) z := by
  classical
  have he : (fun p => f ((Equiv.piSplitAt i X).symm p i)) = fun p => f p.1 := by
    funext p
    exact congrArg (fun q => f q.1) ((Equiv.piSplitAt i X).apply_symm_apply _)
  erw [packPi_splitAt x i, defect_run, he, defect_pack_src]

theorem defect_packPi_tgt [Finite J] [DecidableEq J] (i : J) (f : Z → Y i)
    (z : A Z) (y : ∀ j, A (Y j)) :
    defect (fun p => Pi.single i (f p)) z (packPi y) = defect f z (y i) := by
  have he : (fun p => peelAdd i Y (Pi.single i (f p))) =
      fun p => (f p, 0) := by
    funext p
    exact Prod.ext (Pi.single_eq_same ..) (funext fun j => Pi.single_eq_of_ne j.2 _)
  rw [defect_split _ _ _ i, he, defect_pack_tgt]

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace

end
end
end
