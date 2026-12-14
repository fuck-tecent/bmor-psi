import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Basic.Finite.Prod
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.SharedMvPolynomial
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceJoint
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorRateNoFork

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Label/Holds.lean -/
section

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace View
variable {E : Type}

/- Closure of the `Has` relation under local computation and convexity. -/
inductive Holds (V : View Plane E) : Plane → {X : Type} → (E → X) → Prop
  | actual {s : Plane} {X : Type} {x : E → X} (h : V.Has s x) : V.Holds s x
  | combine {s : Plane} {X Y Z : Type} {x : E → X} {y : E → Y} {z : E → Z}
      (hx : V.Holds s x) (hy : V.Holds s y)
      (h : ∀ e e', x e = x e' → y e = y e' → z e = z e') : V.Holds s z
  | segment {s t : Plane} {X : Type} {x : E → X}
      (hs : V.Holds s x) (ht : V.Holds t x)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      V.Holds (a • s + b • t) x

variable {E' X Y Z : Type}

/- Holding at each point. -/
def HoldsOn (V : View Plane E) (S : Set Plane) (x : E → X) : Prop :=
  ∀ s ∈ S, V.Holds s x

variable {V W : View Plane E} {s : Plane} {x : E → X} {y : E → Y}

lemma Has.holds (h : V.Has s x) : V.Holds s x :=
  .actual h

namespace Holds

lemma pair (hx : V.Holds s x) (hy : V.Holds s y) :
    V.Holds s (fun e => (x e, y e)) :=
  hx.combine hy fun _ _ ex ey => Prod.ext ex ey

lemma of_fiber (hx : V.Holds s x) (h : ∀ e e', x e = x e' → y e = y e') :
    V.Holds s y :=
  hx.combine hx fun _ _ e _ => h _ _ e

lemma map (hx : V.Holds s x) (f : X → Y) : V.Holds s (fun e => f (x e)) :=
  hx.of_fiber fun _ _ e => congrArg f e

lemma map₂ (hx : V.Holds s x) (hy : V.Holds s y) (f : X → Y → Z) :
    V.Holds s (fun e => f (x e) (y e)) :=
  (hx.pair hy).map (fun z => f z.1 z.2)

lemma congr (hx : V.Holds s x) {x' : E → X} (h : ∀ e, x e = x' e) :
    V.Holds s x' :=
  funext h ▸ hx

lemma mono (hx : V.Holds s x) (h : V ≤ W) : W.Holds s x := by
  induction hx with
  | actual hx => exact .actual fun _ _ e => hx (h e)
  | combine _ _ hz hx hy => exact hx.combine hy hz
  | segment _ _ ha hb hab hs ht => exact hs.segment ht ha hb hab

lemma comap (hx : V.Holds s x) (f : E' → E) :
    (V.comap f).Holds s (fun e => x (f e)) := by
  induction hx with
  | actual hx => exact .actual fun _ _ e => hx e
  | combine _ _ hz hx hy => exact hx.combine hy fun _ _ => hz _ _
  | segment _ _ ha hb hab hs ht => exact hs.segment ht ha hb hab

lemma pull {f : E' → E} {W : View Plane E'}
    (hx : V.Holds s x) (h : V.comap f ≤ W) :
    W.Holds s (fun e => x (f e)) :=
  (hx.comap f).mono h

/- Combining a finite family. -/
lemma pi {ι : Type} [Finite ι] {X : ι → Type} {x : ∀ i, E → X i}
    (hx : ∀ i, V.Holds s (x i)) :
    V.Holds s (fun e i => x i e) := by
  classical
  cases nonempty_fintype ι
  have aux (t : Finset ι) : V.Holds s (fun e (i : t) => x i e) := by
    induction t using Finset.induction_on with
    | empty =>
      apply actual
      intro _ _ _
      funext i
      exact (Finset.notMem_empty _ i.property).elim
    | @insert i t _ ih =>
      apply combine (hx i) ih
      intro e e' hi ht
      funext j
      obtain ⟨j, hj⟩ := j
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hi
      · exact congrFun ht ⟨j, h⟩
  exact (aux Finset.univ).map fun u i => u ⟨i, Finset.mem_univ _⟩

lemma pull_center {f : E' → E} {W : View Plane E'}
    (hx : V.center.Holds s x) (h : V.comap f ≤ W.center) :
    W.center.Holds s (fun e => x (f e)) :=
  hx.pull fun _ _ _ hw => ⟨h hw, fun hs => congrArg f (hw.2 hs)⟩

end Holds

lemma holds_const (V : View Plane E) (s : Plane) (x : X) : V.Holds s (fun _ => x) :=
  .actual fun _ _ _ => rfl

lemma holds_zero (V : View Plane E) (x : E → X) : V.center.Holds 0 x :=
  .actual fun _ _ h => congrArg x (h.2 rfl)

lemma convex_holds (V : View Plane E) (x : E → X) :
    Convex ℝ {s | V.Holds s x} :=
  fun _ hs _ ht _ _ => Holds.segment hs ht

namespace HoldsOn
variable {S : Set Plane}

lemma pair (hx : V.HoldsOn S x) (hy : V.HoldsOn S y) :
    V.HoldsOn S (fun e => (x e, y e)) :=
  fun s hs => (hx s hs).pair (hy s hs)

lemma of_fiber (hx : V.HoldsOn S x) (h : ∀ e e', x e = x e' → y e = y e') :
    V.HoldsOn S y :=
  fun s hs => (hx s hs).of_fiber h

lemma map (hx : V.HoldsOn S x) (f : X → Y) : V.HoldsOn S (fun e => f (x e)) :=
  fun s hs => (hx s hs).map f

lemma map₂ (hx : V.HoldsOn S x) (hy : V.HoldsOn S y) (f : X → Y → Z) :
    V.HoldsOn S (fun e => f (x e) (y e)) :=
  fun s hs => (hx s hs).map₂ (hy s hs) f

lemma congr (hx : V.HoldsOn S x) {x' : E → X} (h : ∀ e, x e = x' e) :
    V.HoldsOn S x' :=
  funext h ▸ hx

lemma mono (hx : V.HoldsOn S x) (h : V ≤ W) : W.HoldsOn S x :=
  fun s hs => (hx s hs).mono h

lemma comap (hx : V.HoldsOn S x) (f : E' → E) :
    (V.comap f).HoldsOn S (fun e => x (f e)) :=
  fun s hs => (hx s hs).comap f

lemma pull {f : E' → E} {W : View Plane E'}
    (hx : V.HoldsOn S x) (h : V.comap f ≤ W) :
    W.HoldsOn S (fun e => x (f e)) :=
  (hx.comap f).mono h

lemma subset {T : Set Plane} (hx : V.HoldsOn S x) (h : T ⊆ S) : V.HoldsOn T x :=
  fun s hs => hx s (h hs)

lemma union {T : Set Plane} (hs : V.HoldsOn S x) (ht : V.HoldsOn T x) :
    V.HoldsOn (S ∪ T) x :=
  fun s h => Or.elim h (hs s) (ht s)

lemma convexHull (hx : V.HoldsOn S x) : V.HoldsOn (convexHull ℝ S) x :=
  fun _ hs => convexHull_min (fun {_} h => hx _ h) (V.convex_holds x) hs

lemma pi {ι : Type} [Finite ι] {X : ι → Type} {x : ∀ i, E → X i}
    (hx : ∀ i, V.HoldsOn S (x i)) :
    V.HoldsOn S (fun e i => x i e) :=
  fun s hs => Holds.pi fun i => hx i s hs

lemma pull_center {f : E' → E} {W : View Plane E'}
    (hx : V.center.HoldsOn S x) (h : V.comap f ≤ W.center) :
    W.center.HoldsOn S (fun e => x (f e)) :=
  fun _ hs => (hx _ hs).pull_center h

lemma insert_zero (hx : V.center.HoldsOn S x) :
    V.center.HoldsOn (insert 0 S) x := by
  rintro s (rfl | hs)
  · exact V.holds_zero _
  · exact hx s hs

end HoldsOn

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Label/CenteredPrice.lean -/
section

/- # Pricing centered label tensors

Specialize the cost API to a tensor presented as a sum of basis terms,
coefficient one, including a copy of the full label of the term at the
origin (so no cancellation). For any finite nonempty collection of
labels this yields a finite, nonnegative price `Price.center`.

Here we work at the generality of abstract site sets, leaving plane
geometry to later modules. -/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

lemma lift_unbotD {x : WithBot ℝ} (hx : x ≠ ⊥) : (↑(x.unbotD 0) : WithBot ℝ) = x := by
  lift x to ℝ using hx; rfl

namespace View

variable {S E : Type} [Zero S]

lemma rel_center_zero (V : View S E) (a b : E) :
    V.center.rel 0 a b ↔ a = b :=
  ⟨fun h => h.2 rfl, fun e => e ▸ V.center.refl ..⟩

lemma center_ext {V W : View S E}
    (h : ∀ s, s ≠ 0 → ∀ a b, V.rel s a b ↔ W.rel s a b) :
    V.center = W.center := by
  refine View.ext fun s _ _ => ?_
  by_cases hs : s = 0
  · rw [hs, rel_center_zero, rel_center_zero]
  rw [rel_center, rel_center, h _ hs]

end View

namespace Price

variable {S E F K : Type} [Zero S] [Field K] {w : Finset S → ℝ}
  {v : AbsoluteValue K ℝ} (p : Price w v) [Finite E] [Finite F]

lemma cost_center_ne_bot [Nonempty E] (V : View S E) : p.cost V.center 1 ≠ ⊥ :=
  (p.cost_eq_bot_of_separates V.separates_center).not.mpr one_ne_zero

lemma coe_center [Nonempty E] (V : View S E) :
    (↑(p.center V) : WithBot ℝ) = p.cost V.center 1 :=
  lift_unbotD (p.cost_center_ne_bot V)

@[simp]
lemma center_center (V : View S E) : p.center V.center = p.center V := by
  simp [center]

lemma center_isEmpty [IsEmpty E] (V : View S E) : p.center V = 0 := by
  rw [center, show (1 : E → K) = 0 from Subsingleton.elim .., cost_zero, WithBot.unbotD_bot]

@[simp]
lemma center_bot : p.center (⊥ : View S E) = 0 := by
  cases isEmpty_or_nonempty E
  · exact p.center_isEmpty ⊥
  · simp [center, cost_atom_one]

lemma center_mono {V W : View S E} (h : V ≤ W) :
    p.center V ≤ p.center W := by
  cases isEmpty_or_nonempty E
  · simp [center_isEmpty]
  exact WithBot.unbotD_mono (p.cost_center_ne_bot V) (p.cost_mono (View.center_mono h) 1)

lemma center_nonneg (V : View S E) : 0 ≤ p.center V :=
  p.center_bot.symm.trans_le (p.center_mono bot_le)

/- Restrict or even repeat terms as desired, thanks to their labels
at the center. -/
lemma center_comap_le (V : View S E) (f : F → E) :
    p.center (V.comap f) ≤ p.center V := by
  cases isEmpty_or_nonempty F
  · rw [center_isEmpty]; exact p.center_nonneg V
  exact WithBot.unbotD_mono (p.cost_center_ne_bot _) (p.cost_center_comap V f 1)

/- Equality of price on repeating labels (if surjective). -/
lemma center_comap (V : View S E) (f : F → E) (hf : Function.Surjective f) :
    p.center (V.comap f) = p.center V := by
  refine le_antisymm (p.center_comap_le ..) ?_
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  simpa only [View.comap_comap, show f ∘ g = id from funext hg, View.comap_id]
    using p.center_comap_le (V.comap f) g

lemma center_comap_equiv (V : View S E) (f : F ≃ E) :
    p.center (V.comap f) = p.center V :=
  p.center_comap V f f.surjective

lemma center_congr {V : View S E} {W : View S F}
    (f : E → F) (hf : Function.Surjective f)
    (h : (W.comap f).center = V.center) : p.center V = p.center W := by
  rw [← center_center, ← h, center_center, center_comap _ _ _ hf]

lemma center_prod [Nonempty E] [Nonempty F] (V : View S E) (W : View S F) :
    p.center (V.prod W) = p.center V + p.center W := by
  rw [← WithBot.coe_eq_coe, WithBot.coe_add,
    coe_center, coe_center, coe_center, View.center_prod, cost_prod_one]

lemma center_pi {ι : Type} [Fintype ι] {A : ι → Type}
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] (V : ∀ i, View S (A i)) :
    p.center (View.pi V) = ∑ i, p.center (V i) := by
  rw [← WithBot.coe_eq_coe]
  simp only [WithBot.coe_sum, coe_center, View.center_pi, cost_pi_one]

lemma center_pow [Nonempty E] (V : View S E) (n : ℕ) :
    p.center (V.pow n) = n * p.center V := by
  simp [View.pow, center_pi]

/- Contexts with coupled labels do not cost more than independent ones. -/
lemma center_sup_le (V W : View S E) :
    p.center (V ⊔ W) ≤ p.center V + p.center W := by
  cases isEmpty_or_nonempty E
  · simp [center_isEmpty]
  rw [← center_prod]
  exact p.center_comap_le (V.prod W) (fun e => (e, e))

lemma center_finset_sup_le {ι : Type*} (t : Finset ι) (V : ι → View S E) :
    p.center (t.sup V) ≤ ∑ i ∈ t, p.center (V i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert]
    exact (p.center_sup_le ..).trans (by gcongr)

lemma center_join_le {ι : Type*} [Fintype ι] (V : ι → View S E) :
    p.center (View.join V) ≤ ∑ i, p.center (V i) := by
  rw [View.join_eq_sup]
  exact p.center_finset_sup_le _ _

variable [DecidableEq S]

lemma center_copies (E : Type) [Finite E] (s : Finset S) :
    p.center (View.copies s (id : E → E)) = w (insert 0 s) * Real.log (Nat.card E) := by
  cases isEmpty_or_nonempty E
  · simp [center_isEmpty]
  have e : (View.copies s (id : E → E)).center = View.copies (insert 0 s) id := by
    refine View.ext fun _ _ _ => ?_; simp only [View.rel_center, View.rel_copies, id_eq,
      Finset.mem_insert, or_imp]; exact and_comm
  rw [← WithBot.coe_eq_coe, coe_center, e, cost_copies p (Finset.insert_nonempty ..)]

lemma center_copies_le (s : Finset S) (x : E → F) :
    p.center (View.copies s x) ≤ w (insert 0 s) * Real.log (Nat.card F) := by
  rw [← p.center_copies]
  exact p.center_comap_le (View.copies s id) x

lemma center_copy_le (s : S) (x : E → F) :
    p.center (View.copy s x) ≤ w {0, s} * Real.log (Nat.card F) := by
  simpa only [View.copies_singleton] using p.center_copies_le {s} x

/- Exact price in terms of actual number of values of the signal. -/
lemma center_copies_range (s : Finset S) {A : Type} (x : E → A) :
    p.center (View.copies s x) =
      w (insert 0 s) * Real.log (Nat.card (Set.range x)) := by
  rw [← p.center_copies,
    ← p.center_comap _ (Set.rangeFactorization x) Set.rangeFactorization_surjective]
  congr 1
  refine View.ext fun _ _ _ => ?_
  simp

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Label/Restriction.lean -/
section

/- # Context prices under field restriction -/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {S K A E : Type} [Field K] [Field A] {W : Finset S → ℝ}
    {v : AbsoluteValue A ℝ} {w : AbsoluteValue K ℝ} [Finite E]

lemma Price.restrict_cost (p : Price W v) (i : K →+* A) (h : ∀ x, v (i x) = w x)
    (V : View S E) (T : E → K) :
    (p.restrict i h).cost V T = p.cost V (i ∘ T) := by
  simp only [cost, restrict_val, View.expand_hom]

lemma Price.restrict_center [Zero S] (p : Price W v) (i : K →+* A) (h : ∀ x, v (i x) = w x)
    (V : View S E) :
    (p.restrict i h).center V = p.center V := by
  rw [center, center, restrict_cost, show i ∘ (1 : E → K) = 1 from funext fun _ => map_one i]

lemma ColdPrice.restrict_cost (p : ColdPrice A) (i : K →+* A)
    (V : View Plane E) (T : E → K) :
    (p.restrict i).cost V T = p.cost V (i ∘ T) := by
  simp only [ColdPrice.restrict, Price.restrict_cost]

lemma ColdPrice.restrict_center (p : ColdPrice A) (i : K →+* A)
    (V : View Plane E) :
    (p.restrict i).center V = p.center V := by
  simp only [ColdPrice.restrict, Price.restrict_center]

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Label/Shares.lean -/
section

/- # Labels for finite reads

A label comprises the original label `base` and shares summing to its
signal. `ι` should be finite and nonempty when specifying a read. -/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/- Label with shares of a signal. -/

structure Shares (ι : Type) {E G : Type} [AddCommGroup G] (x : E → G) where
  base : E
  part : ι → G
  sum_part : ∑ᶠ i, part i = x base

namespace Shares
variable {ι E G : Type} [AddCommGroup G] {x : E → G}

theorem ext {a b : Shares ι x} (h : a.base = b.base) (g : a.part = b.part) : a = b := by
  cases a
  cases b
  congr

instance [Finite ι] [Finite E] [Finite G] : Finite (Shares ι x) :=
  Finite.of_injective (fun z => (z.base, z.part))
    fun _ _ h => Shares.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

lemma base_surjective [Nonempty ι] : Function.Surjective (base : Shares ι x → E) := by
  classical
  intro e
  inhabit ι
  refine ⟨⟨e, fun i => if i = default then x e else 0, ?_⟩, rfl⟩
  rw [finsum_eq_single _ default (fun _ h => ite_eq_right h), ite_eq_left rfl]

instance [Nonempty ι] [Nonempty E] : Nonempty (Shares ι x) :=
  (base_surjective (Classical.ofNonempty : E)).nonempty

end Shares
end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Label/Read.lean -/
section

/- # Finite additive reads

A read on a list of
polytopes replaces each label (indexing the summation giving the
tensor) with labels including shares of the signal; the share `i` is
copied to the `i`th polytope.

Here the finite nonempty list is indexed by an arbitrary finite
nonempty type and each polytope represented by a finite list of
sites (adjoin 0 and take convex hull). We also allow vector signals
via direct product groups. -/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {ι E G K : Type}

namespace View

/- Extended view including copies of the additive shares. The sites
used are the origin and those in the list. -/
def read [Finite ι] [AddCommGroup G] (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane) : View Plane (Shares ι x) :=
  V.comap Shares.base ⊔
    (copy 0 Shares.part ⊔
      join fun i => copies (s i) fun z => z.part i)

/- An already available decomposition on `V.center`. -/
def Shared [AddCommGroup G] (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane) : Prop :=
  ∃ p : ι → E → G, (∀ e, ∑ᶠ i, p i e = x e) ∧
    ∀ i, V.center.HoldsOn (s i) (p i)

section
variable [Finite ι] [AddCommGroup G] (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane)

@[simp]
lemma rel_read (t : Plane) (a b : Shares ι x) :
    (V.read x s).rel t a b ↔ V.rel t a.base b.base ∧
      (t = 0 → a.part = b.part) ∧ ∀ i, t ∈ s i → a.part i = b.part i :=
  Iff.rfl

lemma comap_le_read : V.comap Shares.base ≤ V.read x s :=
  le_sup_left

lemma has_read_part (i : ι) (t : Plane) (ht : t ∈ s i) :
    (V.read x s).Has t (fun z => z.part i) :=
  fun _ _ h => h.2.2 i ht

lemma shared_read :
    (V.read x s).Shared (fun z => x z.base) s :=
  ⟨fun i z => z.part i, Shares.sum_part, fun i t ht =>
    ((V.has_read_part x s i t ht).holds).mono le_sup_left⟩

/- The origin label after reading is supplied by the old origin
label and the shares. -/
lemma center_read :
    (V.read x s).center = V.center.read x s := by
  refine View.ext fun t a b => ?_
  constructor
  · rintro ⟨⟨h, h'⟩, ht⟩
    exact ⟨⟨h, fun he => congrArg Shares.base (ht he)⟩, h'⟩
  · rintro ⟨⟨h, ht⟩, hp, h'⟩
    exact ⟨⟨h, hp, h'⟩, fun he => Shares.ext (ht he) (hp he)⟩

end

namespace Shared

variable [AddCommGroup G] {V : View Plane E} {x : E → G} {s : ι → Finset Plane}

lemma pull {F : Type} {f : F → E} {W : View Plane F}
    (hx : V.Shared x s) (h : V.comap f ≤ W.center) :
    W.Shared (fun e => x (f e)) s := by
  obtain ⟨u, hu, ht⟩ := hx
  exact ⟨fun i e => u i (f e), fun _ => hu _, fun i => (ht i).pull_center h⟩

lemma mono {W : View Plane E} (hx : V.Shared x s) (h : V ≤ W) : W.Shared x s :=
  hx.pull (f := id) (le_trans (show V.comap id ≤ W from h) le_sup_left)

lemma single (i : ι) (hx : V.center.HoldsOn (s i) x) : V.Shared x s := by
  classical
  refine ⟨fun j => if j = i then x else fun _ => 0, ?_, ?_⟩
  · intro e
    rw [finsum_eq_single _ i (by intro j hj; simp [hj])]
    simp
  · intro j
    dsimp only
    split
    · rename_i e
      exact e.symm ▸ hx
    · exact fun a _ => holds_const _ _ _

end Shared

end View

namespace Price
variable [Field K] {v : AbsoluteValue K ℝ}

/- Baseline of a read. -/
def baseline [Finite ι] (p : PlanePrice v) (G : Type) [AddCommGroup G] [Finite G]
    (s : ι → Finset Plane) : ℝ :=
  p.center ((⊥ : View Plane Unit).read (fun _ => (0 : G)) s)

/- Increment minus baseline for centered contexts. -/
def maskCost [Finite ι] [Finite E] [AddCommGroup G] [Finite G]
    (p : PlanePrice v) (V : View Plane E) (x : E → G) (s : ι → Finset Plane) : ℝ :=
  p.center (V.read x s) - p.center V - p.baseline G s

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Label/ReadEquiv.lean -/
section

/- # Changes of labels for reads

Pulling back a signal, swapping two reads, adding an independent
context, and subtracting an available share decomposition. -/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Shares

variable {E F G H : Type} [AddCommGroup G] [AddCommGroup H]

/- Same shares, changing the base label. -/
def mapBase {ι : Type} (f : F → E) {x : E → G} :
    Shares ι (x ∘ f) → Shares ι x :=
  fun a => ⟨f a.base, a.part, a.sum_part⟩

@[simp] lemma mapBase_base {ι : Type} (f : F → E) {x : E → G} (a : Shares ι (x ∘ f)) :
    (mapBase f a).base = f a.base := rfl

@[simp] lemma mapBase_part {ι : Type} (f : F → E) {x : E → G} (a : Shares ι (x ∘ f)) :
    (mapBase f a).part = a.part := rfl

lemma mapBase_surjective {ι : Type} {f : F → E} (hf : Function.Surjective f) (x : E → G) :
    Function.Surjective (mapBase f : _ → Shares ι x) := by
  rintro ⟨e, p, hp⟩
  obtain ⟨a, rfl⟩ := hf e
  exact ⟨⟨a, p, hp⟩, rfl⟩

/- Swap reads along two signals of the same base label. -/
def swap (ι κ : Type) (x : E → G) (y : E → H) :
    Shares κ (fun a : Shares ι x => y a.base) ≃
      Shares ι (fun a : Shares κ y => x a.base) where
  toFun a := ⟨⟨a.base.base, a.part, a.sum_part⟩, a.base.part, a.base.sum_part⟩
  invFun b := ⟨⟨b.base.base, b.part, b.sum_part⟩, b.base.part, b.base.sum_part⟩
  left_inv _ := rfl
  right_inv _ := rfl

/- Read the first of two independent factors. -/
def prod (ι : Type) (x : E → G) (F : Type) :
    Shares ι (fun e : E × F => x e.1) ≃ Shares ι x × F where
  toFun a := (⟨a.base.1, a.part, a.sum_part⟩, a.base.2)
  invFun b := ⟨(b.1.base, b.2), b.1.part, b.1.sum_part⟩
  left_inv _ := rfl
  right_inv _ := rfl

/- Subtract a given share decomposition of `x`. -/
def subtract {ι : Type} [Finite ι] {x : E → G}
    (u : ι → E → G) (hu : ∀ e, ∑ᶠ i, u i e = x e) :
    Shares ι x ≃ E × Shares ι (fun _ : Unit => (0 : G)) where
  toFun a := (a.base, ⟨(), fun i => a.part i - u i a.base, by
    cases nonempty_fintype ι
    rw [finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, ← finsum_eq_sum_of_fintype,
      ← finsum_eq_sum_of_fintype, a.sum_part, hu, sub_self]⟩)
  invFun b := ⟨b.1, fun i => b.2.part i + u i b.1, by
    cases nonempty_fintype ι
    rw [finsum_eq_sum_of_fintype, Finset.sum_add_distrib, ← finsum_eq_sum_of_fintype,
      ← finsum_eq_sum_of_fintype, b.2.sum_part, hu, zero_add]⟩
  left_inv a := Shares.ext rfl (funext fun i => sub_add_cancel ..)
  right_inv b := Prod.ext rfl (Shares.ext rfl (funext fun i => add_sub_cancel_right ..))

end Shares

namespace View

variable {ι κ E F G H : Type} [Finite ι] [Finite κ] [AddCommGroup G] [AddCommGroup H]

lemma read_comap (f : F → E) (V : View Plane E) (x : E → G) (s : ι → Finset Plane) :
    (V.comap f).read (x ∘ f) s = (V.read x s).comap (Shares.mapBase f) := rfl

lemma read_swap (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
    (y : E → H) (t : κ → Finset Plane) :
    (V.read x s).read (fun a => y a.base) t =
      ((V.read y t).read (fun b => x b.base) s).comap (Shares.swap ι κ x y) := by
  refine View.ext fun _ _ _ => ?_
  simp only [rel_read, rel_comap]
  exact ⟨fun ⟨⟨h, hx⟩, hy⟩ => ⟨⟨h, hy⟩, hx⟩, fun ⟨⟨h, hy⟩, hx⟩ => ⟨⟨h, hx⟩, hy⟩⟩

lemma read_prod (V : View Plane E) (W : View Plane F) (x : E → G)
    (s : ι → Finset Plane) :
    (V.prod W).read (fun a => x a.1) s =
      ((V.read x s).prod W).comap (Shares.prod ι x F) := by
  refine View.ext fun _ _ _ => ?_
  simp only [rel_read, rel_prod, rel_comap]
  exact ⟨fun ⟨⟨h, w⟩, hx⟩ => ⟨⟨h, hx⟩, w⟩, fun ⟨⟨h, hx⟩, w⟩ => ⟨⟨h, w⟩, hx⟩⟩

lemma read_subtract (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
    (u : ι → E → G) (hu : ∀ e, ∑ᶠ i, u i e = x e)
    (h₀ : ∀ i, V.Has 0 (u i)) (h : ∀ i t, t ∈ s i → V.Has t (u i)) :
    V.read x s =
      (V.prod ((⊥ : View Plane Unit).read (fun _ => (0 : G)) s)).comap (Shares.subtract u hu) := by
  refine View.ext fun t a b => ?_
  simp only [rel_read, rel_prod, rel_comap, rel_bot, true_and]
  constructor
  · rintro ⟨hV, ha, ht⟩
    refine ⟨hV, ?_, fun i hi => congrArg₂ (· - ·) (ht i hi) (h i t hi hV)⟩
    rintro rfl
    exact funext fun i => congrArg₂ (· - ·) (congrFun (ha rfl) i) (h₀ i hV)
  · rintro ⟨hV, ha, ht⟩
    change V.rel t a.base b.base at hV
    refine ⟨hV, ?_, ?_⟩
    · rintro rfl
      funext i
      have e : a.part i - u i a.base = b.part i - u i b.base := congrFun (ha rfl) i
      rw [h₀ i hV] at e
      exact sub_left_inj.mp e
    · intro i hi
      have e : a.part i - u i a.base = b.part i - u i b.base := ht i hi
      rw [h i t hi hV] at e
      exact sub_left_inj.mp e

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Label/MaskCost.lean -/
section

/- # Price identities for finite additive reads

Invariance under label changes, swapping the order of two reads,
independence under tensor product with another context.

Also a raw-price lemma: if the signal can be written as a sum of
parts that are already available at their respective sites
(and at the origin), the cost of reading is exactly the baseline. -/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Price

variable {ι κ E F G H K : Type}
  [Finite ι] [Finite κ] [Finite E] [Finite F] [Finite G] [Finite H]
  [AddCommGroup G] [AddCommGroup H]
  [Field K] {v : AbsoluteValue K ℝ}

variable (p : PlanePrice v)

lemma baseline_nonneg (G : Type) [AddCommGroup G] [Finite G] (s : ι → Finset Plane) :
    0 ≤ p.baseline G s :=
  p.center_nonneg _

@[simp]
lemma maskCost_center (V : View Plane E) (x : E → G) (s : ι → Finset Plane) :
    p.maskCost V.center x s = p.maskCost V x s := by
  simp only [maskCost, ← V.center_read, center_center]

lemma maskCost_comap (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
    (f : F → E) (hf : Function.Surjective f) :
    p.maskCost (V.comap f) (x ∘ f) s = p.maskCost V x s := by
  rw [maskCost, maskCost, View.read_comap,
    center_comap _ _ _ (Shares.mapBase_surjective hf x), center_comap _ _ _ hf]

lemma maskCost_swap (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
    (y : E → H) (t : κ → Finset Plane) :
    p.maskCost V x s + p.maskCost (V.read x s) (fun a => y a.base) t =
      p.maskCost V y t + p.maskCost (V.read y t) (fun a => x a.base) s := by
  unfold maskCost
  rw [V.read_swap, center_comap_equiv]
  abel

lemma maskCost_prod_fst [Nonempty ι] [Nonempty E] [Nonempty F]
    (V : View Plane E) (W : View Plane F) (x : E → G) (s : ι → Finset Plane) :
    p.maskCost (V.prod W) (fun a => x a.1) s = p.maskCost V x s := by
  rw [maskCost, maskCost, V.read_prod, center_comap_equiv, center_prod, center_prod]
  abel

lemma maskCost_prod_snd [Nonempty ι] [Nonempty E] [Nonempty F]
    (V : View Plane E) (W : View Plane F) (x : F → G) (s : ι → Finset Plane) :
    p.maskCost (V.prod W) (fun a => x a.2) s = p.maskCost W x s := by
  rw [← maskCost_comap _ _ _ _ _ (Equiv.prodComm F E).surjective,
    show (V.prod W).comap (Equiv.prodComm F E) = W.prod V from View.ext fun _ _ _ => and_comm]
  exact p.maskCost_prod_fst W V x s

variable [Nonempty ι]

lemma coe_baseline (G : Type) [AddCommGroup G] [Finite G] (s : ι → Finset Plane) :
    (↑(p.baseline G s) : WithBot ℝ) =
      p.cost ((⊥ : View Plane Unit).read (fun _ => (0 : G)) s) 1 := by
  rw [baseline, coe_center, View.center_read]
  have h : (⊥ : View Plane Unit).center = ⊥ := by refine View.ext fun _ _ _ => ?_; simp
  rw [h]

lemma cost_read_of_has (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane)
    (u : ι → E → G) (hu : ∀ e, ∑ᶠ i, u i e = x e)
    (h₀ : ∀ i, V.Has 0 (u i)) (h : ∀ i t, t ∈ s i → V.Has t (u i)) :
    p.cost (V.read x s) (T ∘ Shares.base) = p.cost V T + ↑(p.baseline G s) := by
  rw [coe_baseline, ← cost_tmul]
  refine p.cost_equiv _ (V.read_subtract x s u hu h₀ h).symm ?_
  exact fun _ => mul_one _

lemma cost_read_of_has_single (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane) (i : ι)
    (h₀ : V.Has 0 x) (h : ∀ t, t ∈ s i → V.Has t x) :
    p.cost (V.read x s) (T ∘ Shares.base) = p.cost V T + ↑(p.baseline G s) := by
  classical
  apply cost_read_of_has _ _ _ _ _ (fun j => if j = i then x else fun _ => 0)
  · intro e
    rw [finsum_eq_single _ i (by intro j hj; simp [hj]), ite_eq_left rfl]
  · intro j; split
    · exact h₀
    · exact V.has_const _ _
  · intro j t ht; split
    · subst j; exact h t ht
    · exact V.has_const _ _

lemma maskCost_eq_zero_of_has [Nonempty E] (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane)
    (u : ι → E → G) (hu : ∀ e, ∑ᶠ i, u i e = x e)
    (h : ∀ i t, t ∈ s i → V.center.Has t (u i)) :
    p.maskCost V x s = 0 := by
  rw [maskCost, sub_eq_zero, sub_eq_iff_eq_add', ← WithBot.coe_eq_coe, WithBot.coe_add,
    coe_center, coe_center, View.center_read]
  exact p.cost_read_of_has V.center 1 x s u hu (fun _ => V.has_center_zero _) h

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Label/Convexity.lean -/
section

/- # Placement convexity and free insertions

If a value is held, an actual copy can be supplied without affecting
the price. This works also after extending the context and is uniform
in all coefficients, for any plane price. -/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
variable {S E K : Type} [Field K] {v : AbsoluteValue K ℝ} [Finite E]

namespace Price

/- ## Varying the placement of an addition to the context -/

variable (p : PlanePrice v)

omit [Finite E] in
private lemma sup_map (V : View Plane E) (W : View S E) (f : S → Plane) :
    V ⊔ W.map f = (V.map Sum.inl ⊔ W.map Sum.inr).map (Sum.elim id f) := by
  rw [View.map_sup, View.map_map, View.map_map,
    show Sum.elim id f ∘ Sum.inl = id from rfl, View.map_id]; rfl

lemma cost_sup_map_eq_bot (V : View Plane E) (W : View S E)
    (T : E → K) (f g : S → Plane) :
    p.cost (V ⊔ W.map f) T = ⊥ ↔ p.cost (V ⊔ W.map g) T = ⊥ := by
  rw [sup_map V W f, cost_map_eq_bot, sup_map V W g, cost_map_eq_bot]

lemma convexOn_cost_sup_map (V : View Plane E) (W : View S E) (T : E → K) :
    ConvexOn ℝ Set.univ (fun f => (p.cost (V ⊔ W.map f) T).unbotD 0) := by
  refine ⟨convex_univ, ?_⟩
  intro f _ g _ a b ha hb hab
  have h : Sum.elim id (a • f + b • g) = a • Sum.elim id f + b • Sum.elim id g := by
    funext i; cases i <;> simp [← add_smul, hab]
  dsimp only
  rw [sup_map, h, sup_map V W f, sup_map V W g]
  exact (p.convexOn_cost _ T).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

lemma convexOn_cost_sup_scale (V W : View Plane E) (T : E → K) :
    ConvexOn ℝ Set.univ
      (fun r : ℝ => (p.cost (V ⊔ W.map (r • ·)) T).unbotD 0) := by
  refine ⟨convex_univ, ?_⟩
  intro r _ s _ a b ha hb hab
  have h : (fun x : Plane => (a • r + b • s) • x) =
      a • (fun x : Plane => r • x) + b • (fun x : Plane => s • x) := by
    funext x; simp only [smul_eq_mul, add_smul, mul_smul]; rfl
  dsimp only
  rw [h]
  exact (p.convexOn_cost_sup_map ..).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

lemma convex_free (V : View Plane E) (W : View S E) (T : E → K) :
    Convex ℝ {f | p.cost (V ⊔ W.map f) T = p.cost V T} := by
  intro f hf g hg a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hf hg ⊢
  refine le_antisymm ?_ (p.cost_mono le_sup_left _)
  rcases eq_or_ne (p.cost V T) ⊥ with he | he
  · exact ((p.cost_sup_map_eq_bot V W T _ f).mpr (hf.trans he)).le.trans bot_le
  have h := (p.convexOn_cost_sup_map V W T).2 (Set.mem_univ f) (Set.mem_univ g) ha hb hab
  dsimp only at h
  rw [hf, hg, ← add_smul, hab, one_smul] at h
  exact (WithBot.le_coe_unbotD _ _).trans ((WithBot.coe_le_coe.mpr h).trans (lift_unbotD he).le)

set_option maxHeartbeats 1600000 in
lemma convex_free_copy (V : View Plane E) {X : Type} (x : E → X) (T : E → K) :
    Convex ℝ {s | p.cost (V ⊔ View.copy s x) T = p.cost V T} := by
  have h := p.convex_free V (View.copy () x) T
  simp only [View.map_copy] at h
  intro s hs t ht
  exact h (show (fun _ => s) ∈ _ from hs) (show (fun _ => t) ∈ _ from ht)

/- ## Free insertions and holdings -/

variable {V : View Plane E} {X : Type}

private lemma cost_sup_copy_aux (T : E → K)
    {s : Plane} {x : E → X} (h : V.Holds s x) :
    ∀ W : View Plane E, V ≤ W → p.cost (W ⊔ View.copy s x) T = p.cost W T := by
  induction h with
  | actual hx =>
    intro W h
    rw [sup_eq_left.mpr (hx.copy_le.trans h)]
  | @combine s _ _ _ x y z _ _ h ihx ihy =>
    intro W hw
    refine le_antisymm ?_ (p.cost_mono le_sup_left _)
    calc
      _ ≤ p.cost (W ⊔ View.copy s x ⊔ View.copy s y) T := by
        apply p.cost_mono
        exact fun _ _ _ ⟨⟨hw', hx⟩, hy⟩ => ⟨hw', fun e => h _ _ (hx e) (hy e)⟩
      _ = p.cost W T := by rw [ihy _ (hw.trans le_sup_left), ihx _ hw]
  | segment _ _ ha hb hab ihs iht =>
    intro W hw
    exact p.convex_free_copy W _ T (ihs W hw) (iht W hw) ha hb hab

lemma cost_sup_copy (T : E → K) {s : Plane} {x : E → X} (h : V.Holds s x) :
    p.cost (V ⊔ View.copy s x) T = p.cost V T :=
  p.cost_sup_copy_aux T h V le_rfl

private lemma cost_sup_eq (T : E → K)
    {ι : Type*} (t : Finset ι) (U : ι → View Plane E)
    (h : ∀ i ∈ t, ∀ W : View Plane E, V ≤ W → p.cost (W ⊔ U i) T = p.cost W T) :
    p.cost (V ⊔ t.sup U) T = p.cost V T := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t _ ih =>
    rw [Finset.sup_insert, sup_comm (U i), ← sup_assoc,
      h i (Finset.mem_insert_self ..) _ le_sup_left]
    exact ih fun j hj => h j (Finset.mem_insert_of_mem hj)

lemma cost_sup_copies (T : E → K) {s : Finset Plane} {x : E → X} (h : V.HoldsOn s x) :
    p.cost (V ⊔ View.copies s x) T = p.cost V T := by
  rw [View.copies_eq_sup]
  exact p.cost_sup_eq T _ _ (fun i hi => p.cost_sup_copy_aux T (h i hi))

lemma cost_sup_join_copies (T : E → K) {ι : Type*} [Finite ι] {X : ι → Type}
    (s : ι → Finset Plane) (x : ∀ i, E → X i)
    (h : ∀ i, V.HoldsOn (s i) (x i)) :
    p.cost (V ⊔ View.join fun i => View.copies (s i) (x i)) T = p.cost V T := by
  cases nonempty_fintype ι
  rw [View.join_eq_sup]
  exact p.cost_sup_eq T _ _ (fun i _ _ hw => p.cost_sup_copies T ((h i).mono hw))

/- ## Centered prices -/

lemma center_sup_copy {s : Plane} {x : E → X} (h : V.center.Holds s x) :
    p.center (V ⊔ View.copy s x) = p.center V := by
  rw [center, center, View.center_sup_left, p.cost_sup_copy 1 h]

lemma center_sup_copies {s : Finset Plane} {x : E → X} (h : V.center.HoldsOn s x) :
    p.center (V ⊔ View.copies s x) = p.center V := by
  rw [center, center, View.center_sup_left, p.cost_sup_copies 1 h]

lemma center_sup_join_copies {ι : Type*} [Finite ι] {X : ι → Type}
    (s : ι → Finset Plane) (x : ∀ i, E → X i)
    (h : ∀ i, V.center.HoldsOn (s i) (x i)) :
    p.center (V ⊔ View.join fun i => View.copies (s i) (x i)) = p.center V := by
  rw [center, center, View.center_sup_left, p.cost_sup_join_copies 1 s x h]

lemma convexOn_center (U : View S E) :
    ConvexOn ℝ Set.univ (fun f => p.center (U.map f)) := by
  simp only [center, View.center, sup_comm _ (View.atom _ _)]
  exact p.convexOn_cost_sup_map ..

lemma center_map_zero (V : View S E) :
    p.center (V.map (fun _ => 0)) = 0 := by
  have h : (V.map (fun _ => (0 : Plane))).center = (⊥ : View Plane E).center := by
    refine View.center_ext fun s hs a b => ?_
    simp [hs.symm]
  rw [← p.center_center, h, p.center_center, center_bot]

end Price

namespace ColdPrice

lemma center_hom (p : ColdPrice K) (V : View Plane E) {a : ℝ} (ha : 0 ≤ a) :
    p.center (V.map (a • ·)) = a * p.center V := by
  rcases ha.eq_or_lt with rfl | h
  · simp [Price.center_map_zero]
  rw [Price.center, Price.center, ← V.map_center _ (smul_zero a),
    p.cost_hom _ _ h]
  cases p.cost V.center 1
  · exact (mul_zero _).symm
  · rfl

lemma center_map_add_le (p : ColdPrice K) (V : View S E) (f g : S → Plane) :
    p.center (V.map (f + g)) ≤ p.center (V.map f) + p.center (V.map g) := by
  have hm : (0 : ℝ) ≤ 1/2 := by norm_num
  have h := (p.convexOn_center V).2 (Set.mem_univ f) (Set.mem_univ g) hm hm (by norm_num)
  dsimp only at h
  rw [← smul_add, show (1/2 : ℝ) • (f + g) = ((1/2 : ℝ) • ·) ∘ (f + g) from rfl,
    ← View.map_map, p.center_hom _ hm, smul_eq_mul, smul_eq_mul] at h
  linarith

end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Label/MaskConvexity.lean -/
section

/- # The cost of finite reads: convexity, zeros, nonnegativity

Foundational parts of `t:read`. The rest (closed-form baseline,
profile dependence, etc.) is in the finite read lemmas.

The convexity is stated for the single scale of a read in a fixed
context, as needed; underlying it is joint convexity of raw cost
for placement (`Price.convexOn_center`) together with linearity
of each baseline cost individually.

We also prove the nonnegativity result for reads without assuming
a full label at the origin, with arbitrary coefficients. -/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {ι E G K : Type} [Finite ι] [AddCommGroup G] [Field K]
  {v : AbsoluteValue K ℝ}

/- ## Adding copies to the base before reading -/

lemma View.sup_read (V W : View Plane E) (x : E → G) (s : ι → Finset Plane) :
    (V ⊔ W).read x s = V.read x s ⊔ W.comap Shares.base :=
  sup_right_comm (V.comap _) (W.comap _) _

namespace Price

variable [Finite E] [Finite G] (p : PlanePrice v)

lemma maskCost_eq_zero [Nonempty E] [Nonempty ι]
    {V : View Plane E} {x : E → G} {s : ι → Finset Plane} (h : V.Shared x s) :
    p.maskCost V x s = 0 := by
  obtain ⟨u, hu, h⟩ := h
  let U := View.join fun i => View.copies (s i) (u i)
  have h₁ : p.center (V ⊔ U) = p.center V := p.center_sup_join_copies _ _ h
  have h₂ : p.center ((V ⊔ U).read x s) = p.center (V.read x s) := by
    rw [View.sup_read]
    exact p.center_sup_join_copies s (fun i => u i ∘ Shares.base) fun i =>
      (h i).pull_center ((V.comap_le_read x s).trans (V.read x s).le_center)
  have hh : p.maskCost (V ⊔ U) x s = 0 := by
    apply p.maskCost_eq_zero_of_has _ _ _ u hu
    exact fun i t ht _ _ e => e.1.2 i ht
  simpa only [maskCost, h₁, h₂] using hh

end Price

open scoped Classical

/- ## Scaling -/

/- Scale each set of holding sites. -/
def scaleSites (s : ι → Finset Plane) (r : ℝ) : ι → Finset Plane :=
  fun i => (s i).image (r • ·)

omit [Finite ι] in
@[simp] lemma scaleSites_one (s : ι → Finset Plane) : scaleSites s 1 = s := by
  funext i
  simp [scaleSites]

omit [Finite ι] in
lemma eq_zero_of_mem_scale {s : ι → Finset Plane} {i : ι} {t : Plane}
    (h : t ∈ scaleSites s 0 i) : t = 0 := by
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
  exact zero_smul _ _

lemma View.read_scaleSites_bot (x : E → G) (s : ι → Finset Plane) (r : ℝ) :
    (⊥ : View Plane E).read x (scaleSites s r) =
      ((⊥ : View Plane E).read x s).map (r • ·) := by
  simp [View.read, View.map_sup, View.map_copy, View.map_join, View.map_copies, scaleSites]

lemma View.read_scaleSites (V : View Plane E) (x : E → G) (s : ι → Finset Plane) (r : ℝ) :
    V.read x (scaleSites s r) =
      V.comap Shares.base ⊔ ((⊥ : View Plane E).read x s).map (r • ·) := by
  rw [← View.read_scaleSites_bot]
  simp [View.read]

variable [Finite E] [Finite G]

lemma Price.convexOn_cost_read (p : PlanePrice v)
    (V : View Plane E) (T : E → K) (x : E → G) (s : ι → Finset Plane) :
    ConvexOn ℝ Set.univ (fun r =>
      (p.cost (V.read x (scaleSites s r)) (T ∘ Shares.base)).unbotD 0) := by
  simp only [V.read_scaleSites]
  exact p.convexOn_cost_sup_scale ..

lemma Price.convexOn_center_read (p : PlanePrice v)
    (V : View Plane E) (x : E → G) (s : ι → Finset Plane) :
    ConvexOn ℝ Set.univ (fun r => p.center (V.read x (scaleSites s r))) := by
  simp only [Price.center, V.center_read]
  exact p.convexOn_cost_read V.center 1 x s

namespace ColdPrice

variable (p : ColdPrice K)

lemma baseline_image_smul (G : Type) [AddCommGroup G] [Finite G]
    (s : ι → Finset Plane) {r : ℝ} (hr : 0 ≤ r) :
    p.baseline G (scaleSites s r) = r * p.baseline G s := by
  rw [Price.baseline, Price.baseline, View.read_scaleSites_bot, p.center_hom _ hr]

lemma convexOn_maskCost (V : View Plane E) (x : E → G) (s : ι → Finset Plane) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r => p.maskCost V x (scaleSites s r)) := by
  refine ⟨convex_Ici _, ?_⟩
  intro r hr t ht a b ha hb hab
  have h := (p.convexOn_center_read V x s).2 (Set.mem_univ r) (Set.mem_univ t) ha hb hab
  have hmix : 0 ≤ a • r + b • t := (convex_Ici 0) hr ht ha hb hab
  simp only [Price.maskCost, p.baseline_image_smul G s hr, p.baseline_image_smul G s ht,
    p.baseline_image_smul G s hmix]
  simp only [smul_eq_mul] at h ⊢
  linarith only [h, congrArg (· * p.center V) hab]

variable [Nonempty ι]

/- ## Secant bound -/

/- Reading at scale 0 incurs no cost at all, if `x` known at the center. -/
private lemma at_zero (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane) (hx : V.Has 0 x) :
    p.cost (V.read x (scaleSites s 0)) (T ∘ Shares.base) = p.cost V T := by
  rw [p.cost_read_of_has_single V T x _ Classical.ofNonempty hx
      (fun t ht => (eq_zero_of_mem_scale ht).symm ▸ hx),
    baseline_image_smul _ _ _ le_rfl, zero_mul, WithBot.coe_zero, add_zero]

private lemma read_ne_bot (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane) (hx : V.Has 0 x) (h : p.cost V T ≠ ⊥) :
    p.cost (V.read x s) (T ∘ Shares.base) ≠ ⊥ := by
  rw [← p.at_zero V T x s hx, V.read_scaleSites] at h
  rw [← scaleSites_one s, V.read_scaleSites]
  exact (p.cost_sup_map_eq_bot ..).not.mpr h

/- Nonnegativity by interpolation if copies available at a small scale. -/
private lemma secant (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane) (hx : V.Has 0 x) (h : p.cost V T ≠ ⊥)
    (i : ι) (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hsmall : ∀ z ∈ scaleSites s t i, V.Has z x) :
    (p.cost V T).unbotD 0 + p.baseline G s ≤
      (p.cost (V.read x s) (T ∘ Shares.base)).unbotD 0 := by
  have hc := (p.convexOn_cost_read V T x s).2 (Set.mem_univ 0) (Set.mem_univ 1)
    (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel ..)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, scaleSites_one] at hc
  rw [p.at_zero V T x s hx, p.cost_read_of_has_single V T x _ i hx hsmall,
      p.baseline_image_smul G s ht.1.le, ← lift_unbotD h,
      ← WithBot.coe_add, WithBot.unbotD_coe, WithBot.unbotD_coe] at hc
  exact le_of_mul_le_mul_left (by linarith only [hc]) ht.1

/- ## Shrink the extra copies -/

open Filter Topology

private lemma shrink (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane) (hx : V.Has 0 x) (h : p.cost V T ≠ ⊥) :
    (p.cost V T).unbotD 0 + p.baseline G s ≤
      (p.cost (V.read x s) (T ∘ Shares.base)).unbotD 0 := by
  let i : ι := Classical.ofNonempty
  let Vt (t : ℝ) := V ⊔ View.copies (scaleSites s t i) x
  have h₀ : Vt 0 = V := sup_eq_left.mpr <| View.copies_le_iff.mpr fun _ hz =>
    (eq_zero_of_mem_scale hz).symm ▸ hx
  let F (t : ℝ) := (p.cost ((Vt t).read x s) (T ∘ Shares.base)).unbotD 0
  have hF : Continuous F := by
    have hC : ConvexOn ℝ Set.univ F := by
      simp only [F, Vt, View.sup_read, View.comap_map, scaleSites, ← View.map_copies]
      exact p.convexOn_cost_sup_scale ..
    exact continuousOn_univ.mp (hC.continuousOn isOpen_univ)
  have hl : Tendsto F (𝓝[>] 0) (𝓝 ((p.cost (V.read x s) (T ∘ Shares.base)).unbotD 0)) := by
    simpa only [F, h₀] using (hF.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply ge_of_tendsto hl
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have hm : p.cost V T ≤ p.cost (Vt t) T := p.cost_mono le_sup_left T
  refine le_trans ?_ (p.secant (Vt t) T x s (hx.mono le_sup_left)
    (ne_bot_of_le_ne_bot h hm) i t ht
    (fun z hz => (View.has_copies hz x).mono le_sup_right))
  exact add_le_add_left (WithBot.unbotD_mono h hm) _

/- Nonnegativity, for arbitrary contexts. -/
lemma le_cost_read_aux (V : View Plane E) (T : E → K) (x : E → G) (s : ι → Finset Plane) :
    p.cost V T + ↑(p.baseline G s) ≤ p.cost (V.read x s) (T ∘ Shares.base) := by
  -- Reduce to the case the signal is already available at the center.
  let W := V ⊔ View.copy 0 x
  have hw : W.Has 0 x := (View.has_copy _ _).mono le_sup_right
  have e : W.read x s = V.read x s := by
    rw [View.sup_read, View.comap_copy]
    apply sup_eq_left.mpr
    apply View.copy_le_iff.mpr
    intro a b h
    exact a.sum_part.symm.trans ((congrArg (fun p => ∑ᶠ i, p i) (h.2.1 rfl)).trans b.sum_part)
  rw [← e]
  refine le_trans (add_le_add_left (p.cost_mono (show V ≤ W from le_sup_left) T) _) ?_
  rcases eq_or_ne (p.cost W T) ⊥ with hc | hc
  · simp [hc]
  rw [← lift_unbotD hc, ← WithBot.coe_add, ← lift_unbotD (p.read_ne_bot W T x s hw hc),
    WithBot.coe_le_coe]
  exact p.shrink W T x s hw hc

lemma maskCost_nonneg [Nonempty E] (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane) :
    0 ≤ p.maskCost V x s := by
  rw [Price.maskCost, sub_nonneg, le_sub_iff_add_le', ← WithBot.coe_le_coe,
    WithBot.coe_add, Price.coe_center, Price.coe_center, View.center_read]
  exact p.le_cost_read_aux V.center 1 x s

end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Label/Cell.lean -/
section

/- # Holding a signal on a polytope

The convexity lemma in `Holds` means we can reason with the
`Cell` operations ignoring the particular choice of generating
set or the particular copies introduced. -/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace View

variable {E X : Type} {V : View Plane E} {x : E → X}

lemma holdsOn_hull_iff {s : Finset Plane} :
    V.center.HoldsOn (Cell.hull s) x ↔ V.center.HoldsOn s x :=
  ⟨fun h => h.subset (fun _ => Cell.mem_hull), fun h => h.insert_zero.convexHull⟩

lemma holdsOn_vertices_iff {K : Cell} :
    V.HoldsOn K.vertices x ↔ V.HoldsOn K x := by
  refine ⟨fun h => ?_, fun h => h.subset K.vertices_subset⟩
  simpa only [K.convexHull_vertices] using h.convexHull

lemma holdsOn_seg_iff {s : Plane} :
    V.center.HoldsOn (Cell.seg s) x ↔ V.center.Holds s x := by
  rw [Cell.seg, holdsOn_hull_iff]
  simp [HoldsOn]

lemma holdsOn_sup_iff {K L : Cell} :
    V.HoldsOn (↑(K ⊔ L : Cell)) x ↔ V.HoldsOn K x ∧ V.HoldsOn L x :=
  ⟨fun h => ⟨h.subset (show K ≤ _ from le_sup_left), h.subset (show L ≤ _ from le_sup_right)⟩,
   fun h => (h.1.union h.2).convexHull⟩

lemma holdsOn_zero (V : View Plane E) (x : E → X) : V.center.HoldsOn (0 : Cell) x := by
  rintro s (h : s = 0)
  subst s
  exact V.holds_zero _

lemma holdsOn_of_copies {s : Finset Plane} (h : copies s x ≤ V.center) :
    V.center.HoldsOn (Cell.hull s) x :=
  holdsOn_hull_iff.mpr (fun _ hs => .actual (fun _ _ ht => h ht hs))

lemma holdsOn_copies (s : Finset Plane) (x : E → X) :
    (copies s x).center.HoldsOn (Cell.hull s) x :=
  holdsOn_of_copies le_sup_left

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/SpectralPrice/TensorPrice.lean -/
section

/- # From prices to spectral spaces

For any sites, `Price.toRates` turns a price with trivial absolute value
into compatible logarithmic spectral prices. The map `Price.toTensorPrice`
realizes the same conversion for fields that are not number fields,
including finite fields.

Both maps convert natural logarithms to binary logarithms and preserve
width, even when the width is zero. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open TensorPrice (Raw Obj)
open scoped Classical

variable {S K : Type} [Field K] {W : Finset S → ℝ}

variable (p : Price W (trivAV K))

/- Descend evaluation along the quotient by format isomorphism
(with all zeros identified). -/
private def quoteVal : Obj K S → WithBot ℝ :=
  Quotient.lift (fun r => p.val r.lay r.val) (by
    intro r s h
    change Raw.Rel r s at h
    exact le_antisymm (p.val_le_of_res h.symm.res)
      (p.val_le_of_res h.res))

private lemma quoteVal_bot {x} : p.quoteVal x = ⊥ ↔ x = 0 := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact p.val_eq_bot.trans Raw.obj_zero.symm

private lemma quoteVal_res {x y : Obj K S} (h : x.Res y) :
    p.quoteVal y ≤ p.quoteVal x := by
  obtain ⟨_, rfl⟩ := x.exists_rep
  obtain ⟨_, rfl⟩ := y.exists_rep
  exact p.val_le_of_res (Obj.res_obj.mp h)

private lemma quoteVal_mul (x y : Obj K S) :
    p.quoteVal (x * y) = p.quoteVal x + p.quoteVal y := by
  obtain ⟨_, rfl⟩ := x.exists_rep
  obtain ⟨_, rfl⟩ := y.exists_rep
  exact p.val_tmul ..

private lemma quoteVal_one : p.quoteVal 1 = 0 :=
  p.val_one (.subsingle S Unit)

private lemma quoteVal_label {I : Type} [Finite I] [Nonempty I]
    (g : I → S) (X : Type) [Finite X] [Nonempty X] :
    p.quoteVal (Raw.label K g X).obj =
      ↑(W (Set.finite_range g).toFinset * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite I
  rw [show (Set.finite_range g).toFinset = Finset.univ.image g by ext; simp]
  exact p.val_shared g X

/- The IsPoint case after normalizing by positive width. -/
private lemma quoteVal_point {s : Finset S} (hs : s.Nonempty) (hW : 0 < W s) :
    IsPoint (fun x => expBot (scaleBot (W s)⁻¹
      (p.quoteVal (Obj.map (Subtype.val : s → S) x)))) where
  nonneg _ := expBot_nonneg _
  zero := by rw [map_zero, p.quoteVal_bot.mpr rfl, scaleBot_bot, expBot_bot]
  one := by rw [map_one, p.quoteVal_one, scaleBot_zero, expBot_zero]
  res h := expBot_le_expBot.mpr <|
    scaleBot_mono (inv_nonneg.mpr hW.le) <| p.quoteVal_res (h.map _)
  mul _ _ := by rw [map_mul, p.quoteVal_mul, scaleBot_add, expBot_add]
  direct L t hr := by
    let M := L.map (Subtype.val : s → S)
    change expBot (scaleBot (W s)⁻¹ (p.val M (∑ j, t j))) =
      ∑ j, expBot (scaleBot (W s)⁻¹ (p.val M (t j)))
    have hm : M.supp ⊆ s := by
      unfold M
      rw [Layout.supp_map]
      rintro _ ⟨a, _, rfl⟩
      exact a.property
    have ht : IsBlock s M t :=
      fun a ha _ _ _ _ h h₁ h₂ =>
        hr ⟨a, ha⟩ _ _ _ _ h₁ h₂ (h ⟨a, ha⟩ rfl)
    rw [p.direct hs hm ht, expBot_soft hW.ne']

/- At width zero, all nonzero tensors cost zero.
They are sandwiched between unit and full label. -/
private lemma quoteVal_zero {s : Finset S} (h : s.Nonempty → W s = 0)
    {x : Obj K s} (hx : x ≠ 0) :
    p.quoteVal (Obj.map (Subtype.val : s → S) x) = 0 := by
  let F := Obj.map (K := K) (Subtype.val : s → S)
  apply le_antisymm
  · by_cases hs : s.Nonempty
    · have := hs.to_subtype
      obtain ⟨r, rfl⟩ := x.exists_rep
      obtain ⟨i, _⟩ := r.exists_ne hx
      have : Nonempty r.X := ⟨i⟩
      have ef := (Raw.format id r (by simp)).map (Subtype.val : s → S)
      refine (p.quoteVal_res ef).trans ?_
      rw [← Raw.map_obj, Raw.map_label, Function.comp_id, p.quoteVal_label]
      simp [h hs]
    · have : Subsingleton (↥s) := ⟨fun a => (hs ⟨a, a.property⟩).elim⟩
      have e : (F 1).Res (F x) := (res_lone one_ne_zero x).map _
      simpa only [map_one, p.quoteVal_one] using p.quoteVal_res e
  · have e : (F x).Res (F 1) := (Obj.Res.one hx).map _
    simpa only [map_one, p.quoteVal_one] using p.quoteVal_res e

private lemma quoteVal_isRates :
    IsRates (fun x => (p.quoteVal x).unbotD 0 / Real.log 2) := by
  intro s
  by_cases h : s.Nonempty ∧ 0 < W s
  · refine Or.inr ⟨⟨_, p.quoteVal_point h.1 h.2⟩, _, h.2, fun x => ?_⟩
    suffices ∀ y : WithBot ℝ, y.unbotD 0 / Real.log 2 =
        W s * Real.logb 2 (expBot (scaleBot (W s)⁻¹ y)) from this _
    intro y
    cases y with
    | bot =>
      change (0 : ℝ) / Real.log 2 = W s * Real.logb 2 0
      simp
    | coe y =>
      change y / Real.log 2 = W s * Real.logb 2 (Real.exp ((W s)⁻¹ * y))
      rw [Real.logb, Real.log_exp, ← mul_div_assoc, mul_inv_cancel_left₀ h.2.ne']
  · have hz : s.Nonempty → W s = 0 :=
      fun hs => le_antisymm (le_of_not_gt fun hw => h ⟨hs, hw⟩) (p.width_nonneg _ hs)
    refine Or.inl fun x => ?_
    dsimp only
    by_cases hx : x = 0
    · rw [hx, map_zero, p.quoteVal_bot.mpr rfl, WithBot.unbotD_bot, zero_div]
    · rw [p.quoteVal_zero hz hx]
      exact zero_div _

/- A price with trivial absolute value gives compatible log-spectral prices. -/
def toRates : Rates K S := ⟨_, p.quoteVal_isRates⟩

/- Conversion of log-price. Both zero at zero. -/
theorem toRates_apply {X : Type} [Finite X] (L : Layout S X) (t : X → K) :
    p.toRates (Raw.of L t).obj = p.real L t / Real.log 2 := Eq.refl _

/- Agreement of width. -/
theorem toRates_width {I : Type} [Finite I] [Nonempty I] (g : I → S) :
    p.toRates.width g = W (Set.finite_range g).toFinset := by
  change (p.quoteVal (Raw.label K g (Fin 2)).obj).unbotD 0 / Real.log 2 = _
  rw [p.quoteVal_label, WithBot.unbotD_coe, Nat.card_fin, Nat.cast_ofNat,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']

local instance instPriceCorrespondence :
    PriceCorrespondence :=
  @priceCorrespondence

/- The tensor price corresponding to a price with trivial absolute value. -/
def toTensorPrice (hn : ¬ NumberField K) : TensorPrice.Price K S :=
  ⟨_, PriceCorrespondence.price hn p.toRates⟩

/- Conversion of log-price. Both zero at zero. -/
theorem toTensorPrice_apply (hn : ¬ NumberField K) {X : Type} [Finite X]
    (L : Layout S X) (t : X → K) :
    p.toTensorPrice hn (Raw.of L t).obj = p.real L t / Real.log 2 := Eq.refl _

/- Agreement of width. -/
theorem toTensorPrice_width (hn : ¬ NumberField K) {I : Type}
    [Finite I] [Nonempty I] (g : I → S) :
    (p.toTensorPrice hn).width g = W (Set.finite_range g).toFinset :=
  p.toRates_width g

/- Agreement of distance on the plane. -/
theorem toTensorPrice_d (q : PlanePrice (trivAV K)) (hn : ¬ NumberField K) :
    (q.toTensorPrice hn).d = dist := by
  funext a b
  rw [TensorPrice.Price.d, Raw.edge_label]
  let f (i : Bool) := if i = true then b else a
  change (q.toTensorPrice hn).width f = _
  have e : (Set.finite_range f).toFinset = {a, b} := by
    ext
    simp [f, eq_comm]
  rw [q.toTensorPrice_width, e, Flat.Cap.width_pair]

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/SpectralPrice/Reveal.lean -/
section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence Tensor Schanuel OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open TensorPrice (Raw)

variable {S K : Type} [Field K] {W : Finset S → ℝ}

/- Cost of adding copies of a signal readable at every site in `s`. -/
theorem val_reveal (p : Price W (trivAV K))
    {X A : Type} [Finite X] [Finite A] [Nonempty A]
    (L : Layout S X) (T : X → K) (x : X → A)
    [DecidableEq S] [DecidableEq A]
    (s t : Finset S) (hs : s.Nonempty)
    (hx : ∀ i ∈ s, ∀ a b, T a ≠ 0 → T b ≠ 0 → L.rel i a b → x a = x b) :
    p.val (L.prod (Layout.shared (fun i : t => i.val) A))
      (fun z => if ∀ i, z.2 i = x z.1 then T z.1 else 0)
      ≤ p.val L T + ↑((W (s ∪ t) - W s) * Real.log (Nat.card A)) := by
  let := Fintype.ofFinite A
  have := hs.to_subtype
  let a := Subtype.val (p := (· ∈ s))
  let b := Subtype.val (p := (· ∈ t))
  let M := L.prod (Layout.shared b A)
  let U (z : X × (↥t → A)) := if ∀ i, z.2 i = x z.1 then T z.1 else 0
  change p.val M U ≤ _
  by_cases hU : U = 0
  · rw [p.val_eq_bot.mpr hU]
    exact bot_le
  have hT : T ≠ 0 := fun h => hU (by ext; simp [U, h])

  obtain ⟨E, _, σ, _, _, q, hq⟩ := p.toRates.big
  have cost {Y : Type} [Finite Y] (N : Layout S Y) (v : Y → K) :
      q (Raw.of N (σ ∘ v)).obj = p.real N v / Real.log 2 :=
    (hq (Raw.of N v).obj).trans (p.toRates_apply N v)
  have width {I : Type} [Finite I] [Nonempty I] (g : I → S) :
      q.width g = W (Set.finite_range g).toFinset :=
    (hq.width g).trans (p.toRates_width g)
  have hw : q.width (Sum.elim a b) = W (s ∪ t) := by
    rw [width]
    congr 1
    ext
    simp [a, b]
  have hw' : q.width a = W s := by rw [width]; simp [a]

  have h : q (Raw.of M (σ ∘ U)).obj ≤ q (Raw.of L (σ ∘ T)).obj +
      (q.width (Sum.elim a b) - q.width a) * bits A := by
    refine Eq.le ?_ |>.trans (Copy.Mask.many q a b L (σ ∘ T) x
      (fun i j k hj hk => hx i i.property j k
        (fun e => hj (by simp [e])) (fun e => hk (by simp [e]))))
    refine congrArg (fun v => q (Raw.of M v).obj) ?_
    funext z
    simp only [Function.comp_apply, U]
    split_ifs <;> simp
  rw [cost, cost, hw, hw', bits, Real.logb, ← mul_div_assoc, ← add_div,
    div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))] at h
  rw [p.val_eq_real _ hU, p.val_eq_real _ hT,
    ← WithBot.coe_add, WithBot.coe_le_coe]
  exact h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Marginal/LocalCost.lean -/
section

/- # Cost to reveal locally available information

We transfer `Price.val_reveal` to the view language. This realizes t:reveal
for our price axioms (nats) and context convention: expand every summand
in coordinates on the non-classical legs too, keeping track of the original
summand via the view label. If x is only readable on the support, one can
use `val_reveal` directly. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor

/- If x is available on the sites s, reveal it to sites t at a cost
controlled by the width increment. -/
theorem cost_reveal {S K X A : Type} [Field K] [Finite X]
    [Finite A] [Nonempty A] [DecidableEq S] {W : Finset S → ℝ}
    (p : Price W (trivAV K))
    (V : View S X) (T : X → K) (x : X → A)
    (s t : Finset S) (hs : s.Nonempty) (hx : ∀ i ∈ s, V.Has i x) :
    p.cost (V ⊔ View.copies t x) T ≤
      p.cost V T + ↑((W (s ∪ t) - W s) * Real.log (Nat.card A)) := by
  classical
  obtain ⟨i, hi⟩ := hs
  -- Read x using site i to extend it to the layout indices.
  let x' : V.Space → A := fun z => Quotient.lift x (fun _ _ h => hx i hi h) (z i)
  have x'e (a) : x' (V.encode a) = x a := rfl
  let f (z : V.Space) := (z, fun _ : t => x' z)
  let L := V.layout.prod (Layout.shared (fun j : t => j.val) A)
  have hView : V ⊔ View.copies t x = (L.view.comap f).comap V.encode := by
    refine View.ext fun j a b => ?_
    simp only [View.rel_sup, View.rel_copies, View.rel_comap, L, f, Layout.rel_view,
      Layout.rel_prod, View.rel_layout_encode, Layout.shared, Layout.rel_pi, Layout.rel_atom,
      x'e]
    constructor
    · rintro ⟨h, g⟩
      refine ⟨h, ?_⟩
      rintro k rfl
      exact g k.property
    · rintro ⟨h, g⟩
      exact ⟨h, fun hj => g ⟨j, hj⟩ rfl⟩
  -- Factor the relabeling through V's layout, then attach copies.
  have hpush : View.push f (V.expand T) = fun z =>
      if ∀ j, z.2 j = x' z.1 then V.expand T z.1 else 0 := by
    funext ⟨a, b⟩
    let := Fintype.ofFinite V.Space
    rw [View.push_apply, Finset.sum_eq_single a]
    · simp [f, funext_iff, eq_comm]
    · intro c _ h
      exact ite_eq_right (fun e => h (congrArg Prod.fst e))
    · simp
  rw [hView, cost_comap, cost_comap, cost_view, ← View.expand, hpush]
  -- At all eligible sites, x' is readable on the support of V.expand T.
  refine p.val_reveal V.layout (V.expand T) x' s t ⟨i, hi⟩ ?_
  intro j hj a b ha hb hab
  obtain ⟨a, rfl, _⟩ := V.expand_apply_ne_zero ha
  obtain ⟨b, rfl, _⟩ := V.expand_apply_ne_zero hb
  rw [x'e, x'e]
  exact hx j hj ((V.rel_layout_encode ..).mp hab)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Marginal/LinearView.lean -/
section

/- # Marginal bound (statement) -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

variable {S : Type}

/- Copies of signals L at the specified sites s. -/
def observe {X I G : Type} [Finite I] (s : I → S) (L : I → X → G) : View S X :=
  View.join (fun i => View.copy (s i) (L i))

/- A list of integer linear signals copied at specified sites. -/
def LinearView {A G : Type} [Fintype A] [AddCommGroup G] (U : View S (A → G)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (s : I → S) (L : I → (A → G) → G),
    (∀ i, ∃ c : A → ℤ, ∀ v, L i v = ∑ a, c a • v a) ∧ U = observe s L

variable [Zero S] {K : Type} [Field K] {W : Finset S → ℝ}

/- Marginal bound for copying additional linear signals.

In V, the center has a label determining the tuple x; copies of the old
signals are already available at their specified sites. Compare the cost
of appending new signals to the cost of appending them in the fresh context
where x ranges freely at center, with only the old signals previously copied. -/
def Bound (p : Price W (trivAV K)) (G : Type) [AddCommGroup G] [Finite G] : Prop :=
  ∀ ⦃E A : Type⦄ [Finite E] [Fintype A] (V : View S E) (T : E → K)
    (x : E → A → G) (U U' : View S (A → G)),
    LinearView U → LinearView U' → V.Has 0 x → U.comap x ≤ V →
    p.cost (V ⊔ U'.comap x) T ≤ p.cost V T + ↑(p.center (U ⊔ U') - p.center U)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Marginal/Kernel.lean -/
section

/- # Local interpolation kernels for the marginal bound

Let `L` (old) and `M` (added) be signal families on X.
To realize the marginal degeneration we need, for each n,
local factors (depending also on a degeneration parameter t):

* `center`: depends on original n-tuple x, fresh m-tuple y, and
  replacement n-tuple u, of labels in X.
* `old` at signal `L i`: depends on `L i` of x and of y, and a
  dedicated output index `o i`.
* `added` at signal `M j`: depends on `M j` of y, and a dedicated
  output index `p j`.

Summing out y, for t ≠ 0 their product must yield polynomial
values in t. At zero the polynomials must give the indicator
that the output indices are the old signals of u and the added
signals of x, i.e., the desired copies. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

variable {I J G X : Type} [Fintype I] [Fintype J] [Fintype X]

open scoped Classical in
/- A kernel as in t:marginal, witnessing degeneration
with m fresh inputs for n originals. -/
structure Kernel (F : Type) [Field F]
    (L : I → X → G) (M : J → X → G) (n m : ℕ) where
  center (t : F) (x : Fin n → X) (y : Fin m → X) (u : Fin n → X) : F
  old (t : F) (lx : Fin n → G) (ly : Fin m → G) (o : Fin n → G) : F
  added (t : F) (my : Fin m → G) (p : Fin n → G) : F
  poly (x u : Fin n → X) (o : I → Fin n → G) (p : J → Fin n → G) : Polynomial F
  eval (x u o p) {t : F} (ht : t ≠ 0) :
    (poly x u o p).eval t = ∑ y, center t x y u *
      ((∏ i, old t (L i ∘ x) (L i ∘ y) (o i)) *
        (∏ j, added t (M j ∘ y) (p j)))
  at_zero (x u o p) :
    (poly x u o p).eval 0 =
      if (∀ i, L i ∘ u = o i) ∧ (∀ j, M j ∘ x = p j) then 1 else 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Marginal/WittPacking.lean -/
section

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking

variable {q e : ℕ} [Fact q.Prime]

section Naturality

variable {R S : Type} [CommRing R] [CommRing S]
open WittVector (truncate truncate_surjective)

private def via (g : WittVector q R →+* S) (f : (TruncatedWittVector q e) R → S)
    (h : ∀ x, f (truncate e x) = g x) : (TruncatedWittVector q e) R →+* S where
  toFun := f
  map_zero' := by rw [← map_zero (truncate e (R := R)), h, map_zero]
  map_one' := by rw [← map_one (truncate e (R := R)), h, map_one]
  map_add' x y := by
    obtain ⟨x, rfl⟩ := truncate_surjective q e R x
    obtain ⟨y, rfl⟩ := truncate_surjective q e R y
    rw [← map_add, h, h, h, map_add]
  map_mul' x y := by
    obtain ⟨x, rfl⟩ := truncate_surjective q e R x
    obtain ⟨y, rfl⟩ := truncate_surjective q e R y
    rw [← map_mul, h, h, h, map_mul]

/- Apply a homomorphism coefficientwise in truncated Witt vectors. -/
def map (f : R →+* S) : (TruncatedWittVector q e) R →+* (TruncatedWittVector q e) S :=
  via ((truncate e).comp (WittVector.map f))
    (fun x => .mk q (fun i => f (x.coeff i))) (by intro x; ext; simp)

@[simp]
theorem coeff_map (f : R →+* S) (x : (TruncatedWittVector q e) R) (i) :
    (map f x).coeff i = f (x.coeff i) := by rfl

private theorem pow_zero [CharP R q] : (q : (TruncatedWittVector q e) R) ^ e = 0 := by
  rw [← map_natCast (truncate e), ← map_pow, ← RingHom.mem_ker, WittVector.mem_ker_truncate]
  exact fun _ h => WittVector.coeff_p_pow_eq_zero _ _ h.ne

variable (q e) in
/- Truncated Teichmüller. -/
def teich : R →*₀ (TruncatedWittVector q e) R where
  toFun x := truncate e (WittVector.teichmuller q x)
  map_one' := by simp
  map_mul' := by simp
  map_zero' := by simp

@[simp]
theorem map_teich (f : R →+* S) (x : R) :
    map f (teich q e x) = teich q e (f x) := by
  change map _ (truncate _ (WittVector.teichmuller _ x)) =
    truncate _ (WittVector.teichmuller _ _)
  rw [← WittVector.map_teichmuller]
  ext
  simp only [coeff_map, WittVector.coeff_truncate, WittVector.map_coeff]

end Naturality

/- ## A basis lifted from characteristic q -/

section Approximation

variable {R ι : Type} [CommRing R] [CharP R q] [PerfectRing R q] [Algebra (ZMod q) R]
variable (b : Module.Basis ι (ZMod q) R)
open WittVector (teichmuller constantCoeff truncate)

/- Lift one digit of a Witt vector: after correcting by a combination
of basis lifts, the constant coefficient vanishes so we can divide by q. -/
private theorem approxStep [Fintype ι] (x : WittVector q R) :
    ∃ (a : ι → ℕ) (y : WittVector q R), x = (∑ i, a i * teichmuller q (b i)) + q * y := by
  let z := constantCoeff x
  let a i := (b.repr z i).val
  have lift (i) : (a i : R) = algebraMap (ZMod q) R (b.repr z i) := by
    rw [← map_natCast (algebraMap (ZMod q) R)]
    congr 1
    exact ZMod.natCast_zmod_val _
  use a
  have : (q : WittVector q R) ∣ x - ∑ i, a i * teichmuller q (b i) := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker]
    rw [map_sub, map_sum, sub_eq_zero]
    simp only [map_mul, map_natCast, lift]
    change z = ∑ i, _ * b i
    simp_rw [← Algebra.smul_def]
    exact (b.sum_repr z).symm
  obtain ⟨y, hy⟩ := this
  exact ⟨y, sub_eq_iff_eq_add'.mp hy⟩

private theorem approx [Fintype ι] (x : WittVector q R) (d : ℕ) :
    ∃ (a : ι → ℕ) (y : WittVector q R),
      x = (∑ i, a i * teichmuller q (b i)) + (q : WittVector q R) ^ d * y := by
  induction d generalizing x with
  | zero => exact ⟨0, x, by simp⟩
  | succ d ih =>
    obtain ⟨a, y, rfl⟩ := approxStep b x
    obtain ⟨a', z, rfl⟩ := ih y
    refine ⟨fun i => a i + q * a' i, z, ?_⟩
    simp only [Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, mul_add, ← add_assoc, ← mul_assoc, pow_succ']

include b in
variable (e) in
/- The `(ℤ/q^e)^ι` coordinates surject onto the Witt vectors via basis lifts. -/
private theorem exists_pack_surjective [Finite ι] :
    ∃ f : (ι → ZMod (q ^ e)) →+ (TruncatedWittVector q e) R, Function.Surjective f := by
  let := Fintype.ofFinite ι
  let c : ZMod (q ^ e) →+* (TruncatedWittVector q e) R :=
    ZMod.castHom (ringChar.dvd (by rw [Nat.cast_pow, pow_zero])) _
  refine ⟨{ toFun := fun a => ∑ i, c (a i) * teich q e (b i)
            map_zero' := by simp
            map_add' := by simp [add_mul, Finset.sum_add_distrib] }, ?_⟩
  intro x
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective q e R x
  obtain ⟨a, y, rfl⟩ := approx b x e
  refine ⟨fun i => a i, ?_⟩
  change (∑ i, c (a i) * teich q e (b i)) = _
  simp only [map_natCast, map_add, map_sum, map_mul, map_pow, pow_zero, zero_mul, add_zero]
  rfl

end Approximation

variable (q e) in
/- Pack the prime-power labels bijectively onto a finite Witt grid. -/
theorem galois_pack {n : ℕ} (hn : n ≠ 0) :
    Nonempty ((Fin n → ZMod (q ^ e)) ≃+ (TruncatedWittVector q e) (GaloisField q n)) := by
  let := Fintype.ofFinite (GaloisField q n)
  obtain ⟨f, hf⟩ := exists_pack_surjective e
    (Module.finBasisOfFinrankEq _ _ (GaloisField.finrank q hn))
  refine ⟨AddEquiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨hf, ?_⟩)⟩
  rw [TruncatedWittVector.card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ hn, pow_right_comm]

/- ## The grid seen in a fixed algebraically closed field -/

/- A Witt grid encoding n-tuples. -/
structure Grid (q : ℕ) [Fact q.Prime] (e n : ℕ) (F : Type) [Field F] where
  /- The `q^n`-element scalar grid. -/
  grid : Finset F
  card : grid.card = q ^ n
  unit_pow : ∀ {x y}, x ∈ grid → y ∈ grid → x ≠ y → (x - y) ^ (q ^ n - 1) = 1
  /- Encode a prime-power n-tuple as one truncated Witt vector. -/
  enc : (Fin n → ZMod (q ^ e)) →+ TruncatedWittVector q e F
  injective : Function.Injective enc
  inside : ∀ x i, (enc x).coeff i ∈ grid
  covers : ∀ y : TruncatedWittVector q e F, (∀ i, y.coeff i ∈ grid) → y ∈ Set.range enc

variable (q e) in
/- Embed the Galois field in F to construct the grid. -/
theorem grid_nonempty (F : Type) [Field F] [IsAlgClosed F] [CharP F q] {n : ℕ}
    (hn : n ≠ 0) : Nonempty (Grid q e n F) := by
  classical
  let := Fintype.ofFinite (GaloisField q n)
  have card := GaloisField.card q _ hn
  rw [Nat.card_eq_fintype_card] at card
  let := ZMod.algebra F q
  let f : GaloisField q n →+* F := (IsAlgClosed.lift (R := ZMod q)).toRingHom
  obtain ⟨b⟩ := galois_pack q e hn
  refine ⟨{ grid := Finset.univ.image f
            card := ?_
            unit_pow := ?_
            enc := (map f).toAddMonoidHom.comp b.toAddMonoidHom
            injective := ?_
            inside := ?_
            covers := ?_ }⟩
  · rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, card]
  · intro x y hx hy h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hy
    have : x - y ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne f h)
    rw [← map_sub, ← map_pow, ← card, FiniteField.pow_card_sub_one_eq_one _ this, map_one]
  · intro x y h
    change map f (b x) = map f (b y) at h
    apply b.injective
    ext i
    apply f.injective
    rw [← coeff_map, h, coeff_map]
  · intro x i
    change (map f (b x)).coeff i ∈ _
    rw [coeff_map]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro y hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
    choose x hx using hy
    refine ⟨b.symm (.mk q x), ?_⟩
    change map f (b _) = y
    rw [AddEquiv.apply_symm_apply]
    ext i
    rw [coeff_map, TruncatedWittVector.coeff_mk, hx]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Marginal/WittInterpolation.lean -/
section

/- # Interpolation on Witt grids

For integer forms `L_i`, we simultaneously interpolate products of selectors
`∏ᵢ sel (a_i * L_i(y) - b_i)` (with arbitrary Witt-vector parameters).
For n>0 the selector is a cardinal polynomial: one at zero, vanishing
elsewhere on the q^n-grid. Multiplied by `q^c` the grid side is then large
enough to interpolate these products, since Witt operations in coordinates
are fixed polynomials.

We invoke `OAI.NumberTheory.Transcendence.Grid.eval_mvL_interp` for multivariate interpolation. -/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking

variable {q e n : ℕ} [Fact q.Prime]

variable {R S F : Type} [CommRing R] [CommRing S] [Field F]

/- Indicator of zero on the `q^n` grid (for n > 0). -/
def sel (n : ℕ) (x : (TruncatedWittVector q e) R) : R :=
  ∏ i, (1 - x.coeff i ^ (q ^ n - 1))

theorem map_sel (f : R →+* S) (n : ℕ) (x : (TruncatedWittVector q e) R) :
    f (sel n x) = sel n (map f x) := by
  simp [sel]

theorem sel_sub_enc (hn : n ≠ 0) (g : Grid q e n F)
    (x y : Fin n → (ZMod (q ^ e))) :
    sel n (g.enc x - g.enc y) = if x = y then 1 else 0 := by
  have hq : q ^ n - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ (Fact.out : q.Prime).one_lt hn)
  split
  · rename_i h
    simp [h, sel, hq]
  rename_i h
  rw [← map_sub]
  have : g.enc (x - y) ≠ 0 := by
    rw [map_sub]
    exact sub_ne_zero.mpr (fun e => h (g.injective e))
  rw [ne_eq, TruncatedWittVector.ext_iff, not_forall] at this
  obtain ⟨i, hi⟩ := this
  rw [TruncatedWittVector.coeff_zero] at hi
  have h0 : 0 ∈ g.grid := by simpa using g.inside 0 i
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have h1 := g.unit_pow (g.inside (x - y) i) h0 hi
  rw [sub_zero] at h1
  exact sub_eq_zero.mpr h1.symm

variable {A I : Type}

private def coords (x : A → (TruncatedWittVector q e) F) (i : A × Fin e) : F :=
  (x i.1).coeff i.2

open MvPolynomial hiding map

section Degree

variable [Fintype A] [Fintype I]

omit [Fact q.Prime] [Fintype A] in
private theorem degree_sel (f : I → (TruncatedWittVector q e) ((MvPolynomial (A × Fin e)) R)) :
    totalDegree (∏ i, sel n (f i)) ≤ q ^ n * ∑ i, ∑ j, totalDegree ((f i).coeff j) := by
  refine (totalDegree_finsetProd ..).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold sel
  refine (totalDegree_finsetProd ..).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (totalDegree_sub ..).trans (max_le (by simp) ?_)
  exact (totalDegree_pow ..).trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))

variable (q e F) in
/- Choose a degree bound uniform in the parameters by first working
over a coefficient ring of *all* functions on the parameter space. -/
private theorem degree_bound (L : I → A → ℤ) :
    ∃ d : ℕ, ∀ n (a b : I → (TruncatedWittVector q e) F),
      ∃ p : (MvPolynomial (A × Fin e)) F, p.totalDegree ≤ q ^ n * d ∧
        ∀ y, eval (coords y) p =
          ∏ i, sel n (a i * (∑ j, L i j • y j) - b i) := by
  let B := (I → (TruncatedWittVector q e) F) × (I → (TruncatedWittVector q e) F)
  let R := B → F
  let const (f : B → (TruncatedWittVector q e) F) : (TruncatedWittVector q e) ((MvPolynomial (A × Fin e)) R) :=
    .mk q fun j => C (fun u => (f u).coeff j)
  let Y (i : A) : (TruncatedWittVector q e) ((MvPolynomial (A × Fin e)) R) := .mk q fun j => X (i, j)
  let v (i : I) : (TruncatedWittVector q e) ((MvPolynomial (A × Fin e)) R) :=
    const (fun u => u.1 i) * (∑ j, L i j • Y j) - const (fun u => u.2 i)
  refine ⟨∑ i, ∑ j, totalDegree ((v i).coeff j), fun n a b => ?_⟩
  let p := ∏ i, sel n (v i)
  let specialize := Pi.evalRingHom (fun _ : B => F) (a, b)
  refine ⟨MvPolynomial.map specialize p, ?_, ?_⟩
  · refine le_trans ?_ (degree_sel v)
    unfold totalDegree
    exact Finset.sup_mono (support_map_subset ..)
  intro y
  let ev := (eval (coords y)).comp (MvPolynomial.map specialize)
  have econst (f : B → (TruncatedWittVector q e) F) : map ev (const f) = f (a, b) := by
    ext j
    rw [coeff_map]
    change eval _ (MvPolynomial.map _ (C _)) = _
    rw [map_C, eval_C]
    rfl
  have eY (i : A) : map ev (Y i) = y i := by
    ext j
    rw [coeff_map]
    change eval _ (MvPolynomial.map _ (X _)) = _
    rw [map_X, eval_X]
    rfl
  change ev (∏ i, sel n (v i)) = _
  simp only [map_prod, map_sel, v, map_sub, map_mul, econst, map_sum, map_zsmul, eY]

end Degree

/- Encode an n-tuple of labels, componentwise. -/

def Grid.vec (g : Grid q e n F) (y : Fin n → A → (ZMod (q ^ e))) (j : A) : (TruncatedWittVector q e) F :=
  g.enc (fun i => y i j)

private def nodes (g : Grid q e n F) :
    (Fin n → A → (ZMod (q ^ e))) ≃ (A × Fin e → g.grid) :=
  Equiv.ofBijective (fun y ij => ⟨coords (g.vec y) ij, g.inside ..⟩)
    ⟨by
      intro x y h
      funext i j
      have : g.vec x j = g.vec y j := by
        ext k
        exact congrArg Subtype.val (congrFun h (j, k))
      exact congrFun (g.injective this) i,
    by
      intro z
      let v (i : A) : (TruncatedWittVector q e) F := .mk q (fun j => (z (i, j)).val)
      choose x hx using fun i => g.covers (v i) (fun j => (z (i, j)).property)
      refine ⟨fun i j => x j i, ?_⟩
      funext ⟨i, j⟩
      apply Subtype.ext
      change (g.enc (x i)).coeff j = _
      rw [hx]
      rfl⟩

open OAI.NumberTheory.Transcendence.Grid

variable [Fintype A] [DecidableEq A]

private theorem interpolation_kernel (g : Grid q e n F) (z : A → (TruncatedWittVector q e) F) :
    ∃ k : (Fin n → A → (ZMod (q ^ e))) → F, ∀ p : (MvPolynomial (A × Fin e)) F, p.totalDegree < q ^ n →
      ∑ y, k y * eval (coords (g.vec y)) p = eval (coords z) p := by
  let node (_ : A × Fin e) (i : g.grid) := i.val
  refine ⟨(fun y => eval (coords z) (mvL node (nodes g y))), ?_⟩
  intro p hp
  have hdeg (b) : degreeOf b p < Fintype.card g.grid := by
    rw [Fintype.card_coe, g.card]
    exact (degreeOf_le_totalDegree ..).trans_lt hp
  refine Eq.trans ?_ (eval_mvL_interp (z := node) (fun _ => Subtype.val_injective) hdeg _)
  apply Fintype.sum_equiv (nodes g)
  intro y
  exact mul_comm ..

variable (q e F) in
/- For products of selectors on the n-grid, interpolate from the (n+c)-grid,
with fixed c. The weights are independent of the parameters a,b. -/
theorem interpolation [Fintype I] (L : I → A → ℤ) :
    ∃ c : ℕ, ∀ n (g : Grid q e (n + c) F) (z : A → (TruncatedWittVector q e) F),
      ∃ k : (Fin (n + c) → A → (ZMod (q ^ e))) → F, ∀ (a b : I → (TruncatedWittVector q e) F),
        (∑ y, k y * ∏ i, sel n (a i * (∑ j, L i j • g.vec y j) - b i)) =
          ∏ i, sel n (a i * (∑ j, L i j • z j) - b i) := by
  have hq : q.Prime := Fact.out
  obtain ⟨d, hd⟩ := degree_bound q e F L
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt d hq.one_lt
  refine ⟨c, fun n g z => ?_⟩
  obtain ⟨k, hk⟩ := interpolation_kernel g z
  refine ⟨k, fun a b => ?_⟩
  obtain ⟨p, hdeg, hp⟩ := hd n a b
  simp_rw [← hp]
  apply hk
  rw [pow_add]
  exact hdeg.trans_lt (Nat.mul_lt_mul_of_pos_left hc (pow_pos hq.pos _))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Marginal/Interpolation.lean -/
section

/- # The marginal interpolation

We construct the kernels from t:marginal. We use selector polynomials
instead of taking moments then inverting Vandermonde, and implement
degree arguments by naturality in the coefficient ring. -/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

open WittPacking
open Polynomial hiding map

variable {I J A F : Type} {q e n : ℕ} [Fact q.Prime] [Field F]

/- Selector for an added signal after substitution. -/
private def slope (n : ℕ) (u x z : (TruncatedWittVector q e F)) : Polynomial F :=
  sel n ((teich q e) X * map C u + map C x - map C z)

private theorem eval_slope (u x z : (TruncatedWittVector q e F)) (t : F) :
    (slope n u x z).eval t = sel n ((teich q e) t * u + x - z) := by
  have spec (w : (TruncatedWittVector q e F)) : map (evalRingHom t) (map C w) = w := by ext; simp
  change evalRingHom t (sel n _) = _
  rw [map_sel, map_sub, map_add, map_mul, map_teich, spec, spec, spec]
  simp

/- The central substitution, with degeneration parameter t. -/
private def point (g : Grid q e n F) (t : F) (x u : Fin n → A → (ZMod (q ^ e))) (a : A) : (TruncatedWittVector q e F) :=
  g.vec u a + (teich q e) t⁻¹ * g.vec x a

variable [Fintype A]

private theorem pack (g : Grid q e n F)
    {L : (A → (ZMod (q ^ e))) → (ZMod (q ^ e))} {l : A → ℤ} (h : ∀ v, L v = ∑ a, l a • v a)
    (x : Fin n → A → (ZMod (q ^ e))) :
    ∑ a, l a • g.vec x a = g.enc (L ∘ x) := by
  have : L ∘ x = ∑ a, l a • (fun i => x i a) := by
    funext i
    rw [Finset.sum_apply]
    exact h _
  rw [this, map_sum]
  simp only [map_zsmul, Grid.vec]

private theorem at_point (g : Grid q e n F)
    {L : (A → (ZMod (q ^ e))) → (ZMod (q ^ e))} {l : A → ℤ} (h : ∀ v, L v = ∑ a, l a • v a)
    (t : F) (x u : Fin n → A → (ZMod (q ^ e))) :
    ∑ a, l a • point g t x u a = g.enc (L ∘ u) + (teich q e) t⁻¹ * g.enc (L ∘ x) := by
  simp only [point, smul_add, Finset.sum_add_distrib]
  rw [← pack g h, ← pack g h, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => (mul_smul_comm ..).symm

variable [DecidableEq A] [Fintype I] [Fintype J]
variable (F) [IsAlgClosed F] [CharP F q]

/- Marginal interpolation kernels for integer signals. The excess number
of fresh inputs can be chosen constant. -/
theorem kernels (L : I → (A → (ZMod (q ^ e))) → (ZMod (q ^ e))) (M : J → (A → (ZMod (q ^ e))) → (ZMod (q ^ e)))
    (hL : ∀ i, ∃ c : A → ℤ, ∀ v, L i v = ∑ a, c a • v a)
    (hM : ∀ j, ∃ c : A → ℤ, ∀ v, M j v = ∑ a, c a • v a) :
    ∃ c, ∀ n, n ≠ 0 → Nonempty (Kernel F L M n (n + c)) := by
  choose l hl using hL
  choose m hm using hM
  obtain ⟨c, hc⟩ := interpolation q e F (Sum.elim l m)
  refine ⟨c, fun n hn => ?_⟩
  obtain ⟨g⟩ := grid_nonempty q e F hn
  obtain ⟨g'⟩ := grid_nonempty q e F (show n + c ≠ 0 by omega)
  choose k hk using hc n g'
  refine ⟨{
    center t x y u := k (point g t x u) y
    old t lx ly o := sel n (g'.enc ly - ((teich q e) t⁻¹ * g.enc lx + g.enc o))
    added t my p := sel n ((teich q e) t * g'.enc my - g.enc p)
    poly x u o p :=
      (∏ i, C (sel n (g.enc (L i ∘ u) - g.enc (o i)))) *
        (∏ j, slope n (g.enc (M j ∘ u)) (g.enc (M j ∘ x)) (g.enc (p j)))
    eval := ?_
    at_zero := ?_
  }⟩
  · intro x u o p t ht
    simp only [eval_mul, eval_prod, eval_C, eval_slope]
    have h := hk (point g t x u) (Sum.elim (fun _ => 1) (fun _ => (teich q e) t))
      (Sum.elim (fun i => (teich q e) t⁻¹ * g.enc (L i ∘ x) + g.enc (o i)) (fun j => g.enc (p j)))
    -- On the big grid, both factors can locally use their signal of y.
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul,
      fun i => pack g' (hl i), fun j => pack g' (hm j)] at h
    rw [h]
    apply congrArg₂ (· * ·)
    · -- Old signal: the divergent contribution cancels.
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [at_point g (hl i), ← sub_sub, add_sub_cancel_right]
    · -- Added signal: the growing term gives x, the other is scaled by [t].
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [at_point g (hm j), mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one,
        one_mul]
  · intro x u o p
    simp only [eval_mul, eval_prod, eval_C, eval_slope]
    simp [sel_sub_enc hn, Finset.prod_boole, ← ite_and, and_comm]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/SpectralPrice/Polynomial.lean -/
section

/- # Polynomial degeneration for TensorRate prices

Given a polynomial curve of tensors, if the tensors away from 0 come from
one tensor by local maps, the tensor at 0 also cannot cost more. This is
the special case of Zariski degeneration needed for `t:margdeg`. Interpolate
the nth tensor power from a polynomial number of nodes. The ordinary sum
inequality charges for the number of nodes logarithmically, hence costing
only o(n). -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Filter

variable {K S X : Type} [Field K]

/- Tensor power interpolation identity. -/
private theorem interpolate {I : Type} [Fintype I] [DecidableEq I]
    (v : I → K) (hv : Function.Injective v)
    (f : X → Polynomial K)
    (D : ℕ) (hd : ∀ x, (f x).natDegree ≤ D)
    (n : ℕ) (hn : n * D < Fintype.card I) :
    tpow (fun x => (f x).eval 0) n =
      ∑ i : I, fun y => tpow (fun x => (f x).eval (v i)) n y *
        (Lagrange.basis Finset.univ v i).eval 0 := by
  funext y
  let p := ∏ j, f (y j)
  have hpd : p.natDegree ≤ n * D := by
    calc
      _ ≤ ∑ j, (f (y j)).natDegree := Polynomial.natDegree_prod_le ..
      _ ≤ ∑ _ : Fin n, D := Finset.sum_le_sum (fun _ _ => hd _)
      _ = _ := by simp
  have hp : p.degree < (Finset.univ : Finset I).card := by
    apply Polynomial.degree_le_natDegree.trans_lt
    rw [Finset.card_univ]
    exact_mod_cast hpd.trans_lt hn
  have e := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate hv.injOn hp)
  simpa only [p, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, tpow_apply, Finset.sum_apply] using e

/- Polynomial degeneration cannot increase price. -/
theorem polynomial_curve [Finite X]
    (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) (u : Obj K S) (M : Layout S X) (f : X → Polynomial K)
    (hf : {t | u.Res (Raw.of M (fun x => (f x).eval t)).obj}.Infinite)
    (hz : (Raw.of M (fun x => (f x).eval 0)).obj ≠ 0) :
    u ≠ 0 ∧ p (Raw.of M (fun x => (f x).eval 0)).obj ≤ p u := by
  classical
  let := Fintype.ofFinite X
  let O := M.finite_supp.toFinset
  let g := (Subtype.val : O → S)
  let w := p.width g
  have hw : 0 ≤ w := p.width_nonneg _
  let r (t : K) := Raw.of M (fun x => (f x).eval t)
  suffices h : ∀ ε > (0 : ℝ), u ≠ 0 ∧ p (r 0).obj ≤ p u + w * ε by
    refine ⟨(h 1 one_pos).1, le_of_forall_pos_le_add fun ε he => ?_⟩
    refine ((h (ε / (w + 1)) (by positivity)).2.trans ?_)
    gcongr
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  intro ε he
  let D := Finset.univ.sup (fun x => (f x).natDegree)
  obtain ⟨n, hn, hbits⟩ :=
    ((eventually_gt_atTop D).and (eventually_bits_types (Fin 2) he)).exists
  have hn' : 0 < n := Nat.zero_le D |>.trans_lt hn
  let I := Fin 2 → Fin (n + 1)
  obtain ⟨v, hv, hres⟩ : ∃ v : I → K, Function.Injective v ∧ ∀ i, u.Res (r (v i)).obj := by
    obtain ⟨a, ha⟩ := Countable.exists_injective_nat I
    let e := Set.Infinite.natEmbedding _ hf
    exact ⟨Subtype.val ∘ e ∘ a, Subtype.val_injective.comp (e.injective.comp ha),
      fun i => (e (a i)).property⟩
  let m (i : I) := (Lagrange.basis Finset.univ v i).eval 0
  let t (i : I) (y : Fin n → X) := tpow (fun x => (f x).eval (v i)) n y * m i
  have e : (Raw.of (M.pow n) (∑ i, t i)).obj = (r 0).obj ^ n := by
    have hsize : n * D < Fintype.card I := by
      simp only [I, Fintype.card_fun, Fintype.card_fin]
      nlinarith
    rw [show ∑ i, t i = _ from (interpolate v hv f D
      (fun x => Finset.le_sup (f := fun x => (f x).natDegree) (Finset.mem_univ x)) n hsize).symm]
    exact (r 0).power_obj n
  have hs : (M.pow n).supp ⊆ Set.range g :=
    (M.supp_pow n).trans (by simp [g, O])
  obtain ⟨i, hi, hp⟩ := p.sum_hit _ t g hs (e.symm ▸ pow_ne_zero _ hz)
  have hri : (u ^ n).Res (Raw.of (M.pow n) (t i)).obj := by
    apply ((hres i).pow n).trans
    rw [← Raw.power_obj]
    exact Obj.res_obj.mpr (Layout.res_mul _ ((M.pow n).pure_const (m i)))
  refine ⟨fun h => hri.ne hi (by rw [h, zero_pow hn'.ne']), ?_⟩
  rw [e, p.pow] at hp
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by positivity)
  rw [mul_add, ← p.pow u, mul_comm _ (w * ε), mul_assoc]
  exact hp.trans (add_le_add (p.res hri) (mul_le_mul_of_nonneg_left hbits hw))

end OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/SpectralPrice/Specialization.lean -/
section

/- # Polynomial degeneration after extension of scalars -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence Tensor Schanuel OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open TensorPrice (Raw Obj)

variable {S K : Type} [Field K] {W : Finset S → ℝ}

/- Specialization inequality. If over an infinite extension a
polynomial family of restrictions of `T` specializes to `U`
(restriction relation not assumed to hold at the limit), then
the price of `U` is at most the price of `T`. -/
theorem val_specialize (p : Price W (trivAV K))
    {E : Type} [Field E] [Infinite E] (σ : K →+* E)
    {X Y : Type} [Finite X] [Finite Y]
    (L : Layout S X) (T : X → K)
    (M : Layout S Y) (U : Y → K)
    (f : Y → Polynomial E)
    (hf : ∀ t : E, t ≠ 0 → L.Res (σ ∘ T) M (fun y => (f y).eval t))
    (hz : ∀ y, (f y).eval 0 = σ (U y)) :
    p.val M U ≤ p.val L T := by
  by_cases hU : U = 0
  · rw [p.val_eq_bot.mpr hU]
    exact bot_le

  obtain ⟨F, _, τ, hn, _⟩ := exists_big E
  let ι := τ.comp σ
  let t := Obj.base ι (Raw.of L T).obj
  let u := Obj.base ι (Raw.of M U).obj
  obtain ⟨q, hq⟩ := p.toRates.2.lift ι hn
  have hu : u ≠ 0 := (Obj.base_eq_zero ..).not.mpr (Raw.obj_ne.mpr hU)
  have hz' : (fun y => ((f y).map τ).eval 0) = ι ∘ U := by
    rw [← map_zero τ]
    funext y
    rw [Polynomial.eval_map_apply, hz]
    rfl
  have h : t ≠ 0 ∧ q u ≤ q t := by
    have step : {z : F | t.Res (Raw.of M (fun y => ((f y).map τ).eval z)).obj}.Infinite := by
      apply ((Set.finite_singleton 0).infinite_compl.image τ.injective.injOn).mono
      rintro _ ⟨z, hz, rfl⟩
      simp only [Set.mem_ofPred_eq, Polynomial.eval_map_apply]
      exact (hf z hz).hom τ
    have hpoly := SpectralPrice.polynomial_curve q t M (fun y => (f y).map τ) step
    rw [hz'] at hpoly
    exact hpoly hu
  have hT : T ≠ 0 := Raw.obj_ne.mp ((Obj.base_eq_zero ..).not.mp h.1)
  have h' := h.2
  unfold u t at h'
  rw [hq, hq, toRates_apply, toRates_apply,
    div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))] at h'
  rw [p.val_eq_real _ hU, p.val_eq_real _ hT,
    WithBot.coe_le_coe]
  exact h'

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Marginal/Bound.lean -/
section

/- # Pricing the marginal degeneration

The inequality associated to Eq. t:margdeg follows by polynomial
specialization in views over an infinite extension (`Kernel.step`).
The amplification limit gives t:marginal (`bound`). -/

section

/- ## Polynomial specialization -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {S K X Y : Type}

/- Variant of `View.ires_kernel` over the ambient ring. -/
theorem View.res_kernel {Z : Type} [CommRing K] [Finite X] [Fintype Y] [Finite Z]
    {V : View S X} {W : View S Y} {L : Layout S Z}
    {T : X × Y → K} {U : X × Z → K} {k : X × Y × Z → K}
    (hk : (V.prod (W.prod L.view)).Pure k)
    (h : ∀ x z, U (x, z) = ∑ y, T (x, y) * k (x, y, z)) :
    (V.prod W).Res T (V.prod L.view) U := by
  let i : K →+* (⊤ : Subring K) := (RingHom.id K).codRestrict ⊤ (by simp)
  exact ires_kernel (hk.hom i) h

/- Price inequality for degeneration after extension of scalars,
formulated on views. -/
theorem Price.cost_specialize [Field K] [Finite X] [Finite Y] {W : Finset S → ℝ}
    (p : Price W (trivAV K)) {E : Type} [Field E] [Infinite E] (σ : K →+* E)
    (V : View S X) (T : X → K)
    (V' : View S Y) (U : Y → K)
    (f : Y → Polynomial E)
    (hf : ∀ t : E, t ≠ 0 → V.Res (σ ∘ T) V' (fun y => (f y).eval t))
    (hz : ∀ y, (f y).eval 0 = σ (U y)) :
    p.cost V' U ≤ p.cost V T := by
  apply p.val_specialize σ _ _ _ _ (V'.expand f)
  · intro t ht
    change V.layout.Res _ _ (Polynomial.evalRingHom t ∘ V'.expand f)
    rw [← View.expand_hom, ← View.expand_hom]
    exact Layout.ires_top.mp (hf t ht)
  · suffices Polynomial.evalRingHom 0 ∘ V'.expand f = σ ∘ V'.expand U from congrFun this
    rw [← View.expand_hom, ← View.expand_hom]
    exact congrArg _ (funext hz)

end OAI.NumberTheory.ExtendedRiemannHypothesis

/- ## Pricing a single degeneration -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

open OAI.NumberTheory.Transcendence.Tensor

variable {S E X G I J K F : Type} [Zero S] [Field K] [Field F] [Infinite F]
variable [Finite E] [Finite G] [Fintype X] [Fintype I] [Fintype J]
variable {L : I → X → G} {M : J → X → G}
variable {n m : ℕ} {W : Finset S → ℝ}

/- Cost comparison for a single degeneration, using m fresh inputs
for n originals. -/
theorem Kernel.step (k : Kernel F L M n m) (p : Price W (trivAV K)) (σ : K →+* F)
    (s : I → S) (r : J → S) (V : View S E) (T : E → K) (x : E → X)
    (hx : V.Has 0 x) (hold : (observe s L).comap x ≤ V) :
    n • p.cost (V ⊔ (observe r M).comap x) T + n • p.cost (observe s L).center 1 ≤
      n • p.cost V T + m • p.cost (observe s L ⊔ observe r M).center 1 := by
  classical
  simp only [← Price.cost_tpow, ← Price.cost_tmul]
  -- Reindex the target in the format:
  -- original n-tuple e; replacement n-tuple u; L outputs; M outputs.
  let out := (Layout.atom 0 (Fin n → X)).prod
    ((Layout.shared s (Fin n → G)).prod (Layout.shared r (Fin n → G)))
  let graph (z : (Fin n → E) × (Fin n → X)) :=
    (z.1, z.2, (fun i => L i ∘ z.2), (fun j => M j ∘ x ∘ z.1))
  have hgraph : ((V ⊔ (observe r M).comap x).pow n).prod ((observe s L).center.pow n) =
      ((V.pow n).prod out.view).comap graph := by
    refine View.ext fun _ _ _ => ?_
    constructor
    · rintro ⟨h, g⟩
      exact ⟨fun l => (h l).1, fun h0 => funext fun l => (g l).2 h0,
        fun i hi => funext fun l => (g l).1 i hi,
        fun j hj => funext fun l => (h l).2 j hj⟩
    · rintro ⟨h, h0, hL, hM⟩
      exact ⟨fun l => ⟨h l, fun j hj => congrFun (hM j hj) l⟩,
        fun l => ⟨fun i hi => congrFun (hL i hi) l, fun h => congrFun (h0 h) l⟩⟩
  rw [hgraph, Price.cost_comap]
  -- Degenerate in this format.
  apply p.cost_specialize σ _ _ _ _ (fun ⟨e, u, a, b⟩ =>
    Polynomial.C (σ (tpow T n e)) * k.poly (x ∘ e) u a b)
  · -- Nonzero parameter: restriction keeping e; kernel factors locally.
    intro t ht
    apply View.res_kernel (k := fun ⟨e, y, u, a, b⟩ =>
      k.center t (x ∘ e) y u *
        ((∏ i, k.old t (L i ∘ x ∘ e) (L i ∘ y) (a i)) *
          (∏ j, k.added t (M j ∘ y) (b j))))
    · refine View.Pure.mul ?_ (View.Pure.mul (View.pure_prod ?_) (View.pure_prod ?_))
      · apply View.Has.pure (s := 0)
        rintro a b ⟨h, g, h0, _⟩
        exact congr (congrArg₂ (k.center t) (funext fun l => hx (h l))
          (funext fun l => (g l).2 rfl)) (h0 rfl)
      · intro i _
        apply View.Has.pure (s := s i)
        rintro a b ⟨h, g, _, hL, _⟩
        exact congr (congrArg₂ (k.old t) (funext fun l => hold (h l) i rfl)
          (funext fun l => (g l).1.1 i rfl)) (hL i rfl)
      · intro j _
        apply View.Has.pure (s := r j)
        rintro a b ⟨_, g, _, _, hM⟩
        exact congrArg₂ (k.added t) (funext fun l => (g l).1.2 j rfl) (hM j rfl)
    · intro e z
      rw [Polynomial.eval_mul, Polynomial.eval_C, k.eval _ _ _ _ ht, Finset.mul_sum]
      simp [tpow]
  · -- At zero: supported on the graph, retaining the coefficients from T.
    let := Fintype.ofFinite E
    rintro ⟨e, u, a, b⟩
    rw [Polynomial.eval_mul, Polynomial.eval_C, k.at_zero]
    rw [View.push_apply, Finset.sum_eq_single (e, u)]
    · simp [graph, apply_ite σ, funext_iff, tpow]
    · intro z _ hz
      exact ite_eq_right fun h => hz (congrArg (fun z => (z.1, z.2.1)) h)
    · simp

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

/- ## The marginal bound -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

private lemma amplifying {x y : WithBot ℝ} {u v : ℝ} (c : ℕ)
    (h : ∀ (n : ℕ), n ≠ 0 → n • y + n • (u : WithBot ℝ) ≤ n • x + (n + c) • (v : WithBot ℝ)) :
    y ≤ x + ↑(v - u) := by
  induction y
  · exact bot_le
  rename_i y
  induction x
  · simpa [← WithBot.coe_add] using h 1 one_ne_zero
  rename_i x
  simp only [← WithBot.coe_nsmul, ← WithBot.coe_add, WithBot.coe_le_coe] at h ⊢
  by_contra! hx
  obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.mpr hx) (c • v)
  specialize h (n + 1) (by simp)
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hn h
  linarith

variable {S K : Type} [Zero S] [Field K] {W : Finset S → ℝ}

/- Marginal bound (t:marginal), with scalar field of characteristic q.
Also allows e = 0, arbitrary site systems, and arbitrary views in which
the tuple x is readable at zero; costs may even be negative infinity. -/
theorem bound (p : Price W (trivAV K)) (q e : ℕ) [Fact q.Prime] [CharP K q] :
    Bound p (ZMod (q ^ e)) := by
  classical
  rintro E A _ _ V T x _ _ ⟨I, _, s, L, hL, rfl⟩ ⟨J, _, r, M, hM, rfl⟩ hx hold
  obtain ⟨c, hc⟩ := kernels (AlgebraicClosure K) L M hL hM
  apply amplifying c
  intro n hn
  obtain ⟨k⟩ := hc n hn
  rw [p.coe_center, p.coe_center]
  exact k.step p (algebraMap K _) s r V T x hx hold

/- In particular the bound at the level of centered views and real costs. -/
theorem Bound.center {p : Price W (trivAV K)}
    {G E A : Type} [AddCommGroup G] [Finite G] [Finite E] [Nonempty E] [Fintype A]
    (hb : Bound p G) (V : View S E) (x : E → A → G) (U U' : View S (A → G))
    (hU : LinearView U) (hU' : LinearView U') (hold : U.comap x ≤ V.center) :
    p.center (V ⊔ U'.comap x) - p.center V ≤ p.center (U ⊔ U') - p.center U := by
  rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, p.coe_center, p.coe_center,
    View.center_sup_left]
  exact hb V.center 1 x U U' hU hU' (V.has_center_zero x) hold

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Marginal/ThirdRead.lean -/
section

/- # Comparing a third read with the fresh context

Application of the marginal lemma. For a fresh z,
consider its three reads. Instead of the paper's choice of coordinates
(z and all-but-one shares in each list), we use redundant variables:
a tuple indexed by *all* the fresh labelings, giving coefficients for a
linear combination of those labelings. The resulting parametrization is
linear (for the shares) and surjective (unit vectors). Nothing is lost,
since pulling back a centered view along a surjective relabeling does not
change its price. -/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Marginal

variable {E ι κ ν : Type} [Finite ι] [Finite κ] [Finite ν] {q e : ℕ}

/- ## Fresh labelings -/

variable (ι κ ν) in
/- Labelings for three reads. -/
private abbrev Triple (x : E → (ZMod (q ^ e))) :=
  Shares ν (fun z : Shares κ (fun w : Shares ι x => x w.base) => x z.base.base)

/- Project to a fresh labeling. -/
private def fresh (x : E → (ZMod (q ^ e))) : Triple ι κ ν x → (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) :=
  let f := Shares.mapBase (ι := ι) x (x := id)
  let g := Shares.mapBase (ι := κ) f (x := Shares.base)
  Shares.mapBase (ι := ν) g (x := fun z => z.base.base)

private theorem share_combo {α : Type} [Fintype α] (w : α → (ZMod (q ^ e)))
    {x : E → (ZMod (q ^ e))} (z : α → Shares ι x) :
    ∑ᶠ i, ∑ a, (z a).part i * w a = ∑ a, x (z a).base * w a := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, Shares.sum_part]

/- Parametrize by linear combinations of labelings. -/
private def combo [Fintype (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e))))] (w : (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) → (ZMod (q ^ e))) : (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) :=
  { base :=
      { base :=
          { base := ∑ a, a.base.base.base * w a
            part := fun i => ∑ a, a.base.base.part i * w a
            sum_part := share_combo w (fun a => a.base.base) }
        part := fun j => ∑ a, a.base.part j * w a
        sum_part := share_combo w Shares.base }
    part := fun k => ∑ a, a.part k * w a
    sum_part := share_combo w (fun a => a) }

private theorem combo_surjective [Fintype (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e))))] : Function.Surjective (combo : _ → (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e))))) := by
  classical
  intro a
  refine ⟨fun b => if b = a then 1 else 0, ?_⟩
  apply Shares.ext
  · apply Shares.ext
    · apply Shares.ext
      · simp [combo]
      · funext i; simp [combo]
    · funext j; simp [combo]
  · funext k; simp [combo]

/- ## Copying the linear shares -/

/- The information adjoined by a read. -/
private def copies (s : ι → Finset Plane) (f : E → ι → (ZMod (q ^ e))) : View Plane E :=
  View.copy 0 f ⊔ View.join fun i => View.copies (s i) (fun z => f z i)

private theorem LinearView.copies_combo {α : Type} [Fintype α] (s : ι → Finset Plane)
    (c : α → ι → (ZMod (q ^ e))) :
    LinearView (copies s (fun w : α → (ZMod (q ^ e)) => fun i => ∑ a, c a i * w a)) := by
  classical
  let := Fintype.ofFinite ι
  let f (w : α → (ZMod (q ^ e))) (i) := ∑ a, c a i * w a
  refine ⟨(i : ι) × ↥(insert 0 (s i)), inferInstance, fun j => j.2.val, fun j w => f w j.1, ?_, ?_⟩
  · intro j
    choose z hz using fun a => ZMod.intCast_surjective (c a j.1)
    exact ⟨z, fun _ => Finset.sum_congr rfl fun a _ => by rw [zsmul_eq_mul, hz]⟩
  · change copies s f = _
    refine View.ext fun t x y => ?_
    constructor
    · rintro ⟨h0, hs⟩ ⟨i, u, hu⟩ rfl
      rcases Finset.mem_insert.mp hu with hu | hu
      · exact congrFun (h0 hu) i
      exact hs i hu
    · intro h
      refine ⟨?_, ?_⟩
      · rintro rfl
        funext i
        exact h ⟨i, 0, Finset.mem_insert_self ..⟩ rfl
      · exact fun i ht => h ⟨i, t, Finset.mem_insert_of_mem ht⟩ rfl

private theorem LinearView.sup {S B α : Type} [AddCommGroup B] [Fintype α]
    {U V : View S (α → B)} (hU : LinearView U) (hV : LinearView V) :
    LinearView (U ⊔ V) := by
  obtain ⟨I, _, s, L, hL, rfl⟩ := hU
  obtain ⟨J, _, t, M, hM, rfl⟩ := hV
  refine ⟨I ⊕ J, inferInstance, Sum.elim s t, Sum.elim L M, ?_, ?_⟩
  · exact Sum.forall.mpr ⟨hL, hM⟩
  · refine View.ext fun _ _ _ => ?_
    simp [observe, Sum.forall]

/- ## Third read -/

variable {K : Type} [Field K]
variable [Fact q.Prime] [CharP K q]
variable [Finite E] [Nonempty E] [Nonempty ι] [Nonempty κ] [Nonempty ν]

/- Normalized cost of a third read in a centered view: it is at most
the normalized cost of that third read in the fresh setting (also with
the same two reads already performed). -/
theorem maskCost_marginal (p : PlanePrice (trivAV K))
    (V : View Plane E) (x : E → (ZMod (q ^ e)))
    (s : ι → Finset Plane) (t : κ → Finset Plane) (r : ν → Finset Plane) :
    p.maskCost ((V.read x s).read (fun z => x z.base) t) (fun z => x z.base.base) r ≤
      p.maskCost (((⊥ : View Plane (ZMod (q ^ e))).read (fun z => z) s).read (fun z => z.base) t)
        (fun z => z.base.base) r := by
  let := Fintype.ofFinite (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e))))
  -- Extend each old context (two reads performed) with variables for
  -- the third shares, at the center only.
  let V₀ : View Plane (Triple ι κ ν x) :=
    ((V.read x s).read (fun z => x z.base) t).comap Shares.base
  let U : View Plane (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) :=
    (((⊥ : View Plane (ZMod (q ^ e))).read (fun z => z) s).read (fun z => z.base) t).comap Shares.base
  let U' : View Plane (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) := copies r Shares.part
  -- Both the old and new copies are linear on the parameter space.
  have hu : LinearView (U.comap combo) := by
    simp only [U, View.read, View.comap_sup, View.comap_bot]
    rw [bot_sup_eq]
    exact (LinearView.copies_combo s (fun z : (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) => z.base.base.part)).sup
      (LinearView.copies_combo t (fun z : (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) => z.base.part))
  have hu' : LinearView (U'.comap combo) :=
    LinearView.copies_combo r (fun z : (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) => z.part)
  -- Choose parameters representing the shares of the actual reads.
  -- Hence the old copies are indeed available.
  choose vars hv using fun z : Triple ι κ ν x => combo_surjective (fresh x z)
  have hv' : combo ∘ vars = fresh x := funext hv
  have hav : (U.comap combo).comap vars ≤ V₀.center := by
    rw [View.comap_comap, hv']
    intro i a b h
    exact ⟨⟨trivial, h.1.1.2⟩, h.1.2⟩
  -- Marginal bound; on its fresh side, ranging over all parameters
  -- costs the same as ranging over A.
  have h := (bound p q e).center V₀ vars _ _ hu hu' hav
  rw [View.comap_comap, hv', ← View.comap_sup U U',
    p.center_comap _ _ combo_surjective, p.center_comap _ _ combo_surjective] at h
  -- Before revealing the third shares, forget the extra variables.
  dsimp only [V₀, U] at h
  rw [p.center_comap _ _ Shares.base_surjective,
    p.center_comap _ _ Shares.base_surjective] at h
  unfold Price.maskCost
  exact sub_le_sub_right h _

end Marginal

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/SpectralPrice/Laws.lean -/
section

/- # Spectral-space inputs

The class `SpectralPrice` collects the spectral comparison and geometry laws.

Tensor rates use binary logarithms. Plane prices use natural logarithms.
We set the rate of the zero tensor to zero, so comparisons of logarithmic
values concern nonzero tensors unless specified otherwise. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

/- Shared parameters. The class fields can be used as instances via
`open scoped SpectralPrice` when given an instance of `SpectralPrice`. -/
class SpectralPrice : Prop where
  canon : PriceCorrespondence
  world : PriceHull
  placements : Placements
  flat : FlatLaw
  copy : CopyLaw
  joint : JointConvexity
  triangle : TriangleWidthLaw
  cloning : LabelCopyBound
  widthScale : WidthScale
  spectral : Spectral

namespace SpectralPrice

scoped instance instCanon :
    ∀ [self : SpectralPrice], PriceCorrespondence :=
  @canon

scoped instance instWorld :
    ∀ [self : SpectralPrice], PriceHull :=
  @world

scoped instance instPlacements :
    ∀ [self : SpectralPrice], Placements :=
  @placements

scoped instance instCloning :
    ∀ [self : SpectralPrice], LabelCopyBound :=
  @cloning

scoped instance instWidthScale :
    ∀ [self : SpectralPrice], WidthScale :=
  @widthScale

scoped instance instSpectral :
    ∀ [self : SpectralPrice], Spectral :=
  @spectral

end SpectralPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/SpectralPrice/Existence.lean -/
section

/- # Unconditional spectral-space inputs

The tensor rate estimates imply all the spectral comparison laws. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

local instance instPriceHull :
    PriceHull :=
  @priceHull

local instance instLabelCopyBound :
    LabelCopyBound :=
  @labelCopyBound

theorem spectralPrice : SpectralPrice where
  canon := priceCorrespondence
  world := priceHull
  placements := placementRules
  flat := flatLaw_of_jointConvexity jointConvexity triangleWidthLaw
  copy := entropyCopyLaw
  joint := jointConvexity
  triangle := triangleWidthLaw
  cloning := labelCopyBound
  widthScale := widthScale
  spectral := spectralComparison

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
