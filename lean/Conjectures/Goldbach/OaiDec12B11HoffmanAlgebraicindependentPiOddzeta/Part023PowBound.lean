import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FunProp
import Mathlib.Topology.UniformSpace.Matrix
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part013Grid

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Basic
section

/-! # Common field -/

namespace OAI.NumberTheory.Transcendence

/-- The algebraic numbers, inside ℂ. Use `↥qbar` or just `qbar` as type. -/
noncomputable abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ

-- Bridge for instance synthesis with the default ℚ-algebra instance (diamond
-- with the IntermediateField instance; defeq at default transparency).
instance : IsAlgClosure ℚ qbar := algebraicClosure.isAlgClosure ℚ ℂ
instance : IsAlgClosed qbar := IsAlgClosure.isAlgClosed ℚ

end OAI.NumberTheory.Transcendence

end

-- OAI.NumberTheory.Transcendence.Curves.Paths.TWordsCore
section

/-!
# Noncommutative series and truncated word algebras

Coordinates are indexed by words (lists) in an alphabet `α`. Multiplication uses
concatenation. There is a single type for both possibly infinite series `Words` and
series `TWords` truncated **after** length `n`; we package the cutoff as `b : Bound`.
No finiteness hypothesis on the alphabet here.

Scalar actions on coefficients lift to series. As with Pi types, avoid creating a
diamond on self-smul; e.g., don't install a scalar action of series on coefficients.

Function coercion takes coefficients, extended by zero on overly long words.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

/-- Length cutoff (inclusive). A dedicated type to avoid coercions. -/
inductive Bound where
  | fin (n : ℕ)
  | top
deriving DecidableEq

variable {α R S T : Type*} {b c : Bound} {m n : ℕ}

namespace Bound

def Allows (b : Bound) (n : ℕ) : Prop :=
  match b with
  | .fin m => n ≤ m
  | .top => True

instance : Decidable (b.Allows n) := by cases b <;> unfold Allows <;> infer_instance

@[simp] theorem fin_allows : (fin m).Allows n ↔ n ≤ m := Iff.rfl

@[simp] theorem top_allows : top.Allows n := trivial

theorem Allows.mono (h : b.Allows n) (hle : m ≤ n) : b.Allows m := by
  cases b
  · exact hle.trans h
  · trivial

@[simp] theorem allows_zero (b : Bound) : b.Allows 0 := by cases b <;> simp

instance : PartialOrder Bound where
  le b c := ∀ ⦃n⦄, b.Allows n → c.Allows n
  le_refl _ _ := id
  le_trans _ _ _ hf hg _ h := hg (hf h)
  le_antisymm b c h g := by
    cases b <;> cases c
    · rename_i m n
      exact congrArg fin (Nat.le_antisymm (@h m le_rfl) (@g n le_rfl))
    · rename_i m
      exact (Nat.not_succ_le_self m (@g (m+1) trivial)).elim
    · rename_i n
      exact (Nat.not_succ_le_self n (@h (n+1) trivial)).elim
    · rfl

@[simp] theorem le_top (b : Bound) : b ≤ top := fun _ _ => trivial

@[simp] theorem fin_le : fin n ≤ b ↔ b.Allows n :=
  ⟨fun h => @h n le_rfl, fun h _ hi => h.mono hi⟩

theorem Allows.of_le (h : b.Allows n) (hle : b ≤ c) : c.Allows n := hle h

end Bound

/-- A word satisfying a length cutoff. -/

structure BWord (α : Type*) (b : Bound) where
  val : List α
  isLe : b.Allows val.length
deriving DecidableEq

lemma BWord.ext {α : Type*} {b : Bound} {u v : BWord α b} (h0 : @u.val = @v.val) : u = v := by
  cases u; cases v; cases h0; rfl

lemma BWord.ext_iff {α : Type*} {b : Bound} {u v : BWord α b} : u = v ↔ @u.val = @v.val :=
  ⟨fun h => by rw [h], fun h => BWord.ext h⟩

instance : CoeOut (BWord α b) (List α) := ⟨BWord.val⟩
instance : Inhabited (BWord α b) := ⟨⟨[], b.allows_zero⟩⟩

/-- A word of length at most n. -/
abbrev Word (α : Type*) (n : ℕ) := BWord α (.fin n)

@[simp] theorem BWord.allows_length (w : BWord α b) : b.Allows w.val.length := w.isLe

@[simp] theorem Word.length_le (w : Word α n) : w.val.length ≤ n := w.isLe

/-- Algebra of (possibly truncated) series of words. -/
structure Series (R : Type*) (α : Type*) (b : Bound) where
  ofFn ::
  coeff : BWord α b → R

/-- Noncommutative power series. -/
abbrev Words (R : Type*) (α : Type*) := Series R α .top

/-- Series truncated after length n. -/
abbrev TWords (R : Type*) (α : Type*) (n : ℕ) := Series R α (.fin n)

namespace Series

variable {l : List α}

def coeffEquiv : Series R α b ≃ (BWord α b → R) where
  toFun := coeff
  invFun := ofFn

theorem coeff_injective : Function.Injective (coeff : Series R α b → _) := coeffEquiv.injective

/-- Make series from function on all words, by truncation. -/
def of (f : List α → R) : Series R α b := ⟨fun w => f w⟩

section
variable [Zero R] (f : Series R α b)

def get (l : List α) : R := if h : b.Allows l.length then f.coeff ⟨l, h⟩ else 0

instance : CoeFun (Series R α b) (fun _ => List α → R) := ⟨get⟩

@[simp] theorem coeff_eq (w : BWord α b) : f.coeff w = f w :=
  by rw [get, dite_eq_left w.isLe]

theorem apply_long (hl : ¬ b.Allows l.length) : f l = 0 := dite_eq_right hl

theorem ext {f g : Series R α b}
    (h : ∀ (l : List α), b.Allows l.length → f l = g l) : f = g :=
  coeff_injective <| funext fun w => by rw [coeff_eq, coeff_eq]; exact h _ w.isLe

@[simp] theorem of_apply (p : List α → R) (hl : b.Allows l.length) :
    (of p : Series R α b) l = p l := dite_eq_left hl

@[simp] theorem of_get : (of f : Series R α b) = f :=
  ext fun _ hl => of_apply _ hl

@[simp] theorem ofFn_apply (p : BWord α b → R) (w : BWord α b) :
    ofFn p w = p w := (coeff_eq _ w).symm

theorem get_injective : Function.Injective (get : Series R α b → _) :=
  fun _ _ h => ext fun _ _ => congrFun h _

end

/-! ## Additive structure -/

instance [Zero R] : Zero (Series R α b) := ⟨⟨0⟩⟩

instance [Zero R] : Inhabited (Series R α b) := ⟨0⟩

instance [Add R] : Add (Series R α b) := ⟨fun f g => ⟨f.coeff + g.coeff⟩⟩

instance [Neg R] : Neg (Series R α b) := ⟨fun f => ⟨-f.coeff⟩⟩

instance [Sub R] : Sub (Series R α b) := ⟨fun f g => ⟨f.coeff - g.coeff⟩⟩

instance [SMul S R] : SMul S (Series R α b) := ⟨fun s f => ⟨s • f.coeff⟩⟩

instance [AddCommMonoid R] : AddCommMonoid (Series R α b) :=
  Function.Injective.addCommMonoid coeff coeff_injective rfl
    (fun _ _ => rfl) (fun _ _ => rfl)

instance [AddCommGroup R] : AddCommGroup (Series R α b) :=
  Function.Injective.addCommGroup coeff coeff_injective rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance [AddCommMonoid R] [Semiring S] [Module S R] : Module S (Series R α b) :=
  Function.Injective.module S (M := BWord α b → R)
    { toFun := coeff, map_zero' := rfl, map_add' := fun _ _ => rfl }
    coeff_injective (fun _ _ => rfl)

instance [SMul S T] [SMul S R] [SMul T R] [IsScalarTower S T R] :
    IsScalarTower S T (Series R α b) where
  smul_assoc s t f := coeff_injective <| smul_assoc s t f.coeff

instance [SMul S R] [SMul T R] [SMulCommClass S T R] :
    SMulCommClass S T (Series R α b) where
  smul_comm s t f := coeff_injective <| smul_comm s t f.coeff

@[simp] theorem zero_apply [Zero R] (l : List α) : (0 : Series R α b) l = 0 := by
  unfold get; split <;> rfl

@[simp] theorem add_apply [AddZeroClass R] (f g : Series R α b) (l : List α) :
    (f + g) l = f l + g l := by
  unfold get; split
  · rfl
  · rw [add_zero]

@[simp] theorem neg_apply [AddGroup R] (f : Series R α b) (l : List α) :
    (-f) l = -f l := by
  unfold get; split
  · rfl
  · rw [neg_zero]

@[simp] theorem sub_apply [AddGroup R] (f g : Series R α b) (l : List α) :
    (f - g) l = f l - g l := by
  unfold get; split
  · rfl
  · rw [sub_zero]

@[simp] theorem smul_apply [Zero R] [SMulZeroClass S R] (s : S)
    (f : Series R α b) (l : List α) : (s • f) l = s • f l := by
  unfold get; split
  · rfl
  · rw [smul_zero]

@[simp] theorem sum_apply [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → Series R α b) (l : List α) :
    (∑ i ∈ s, f i) l = ∑ i ∈ s, f i l :=
  map_sum (⟨⟨fun f => f l, zero_apply l⟩, fun _ _ => add_apply _ _ _⟩ :
    Series R α b →+ R) f s

/-! ## Splittings of words -/

open scoped Classical in
/-- All pairs whose concatenation gives the specified word. -/
def splits (l : List α) : Finset (List α × List α) :=
  (Finset.range (l.length + 1)).image (fun i => (l.take i, l.drop i))

@[simp] theorem mem_splits {p : List α × List α} :
    p ∈ splits l ↔ p.1 ++ p.2 = l := by
  classical
  obtain ⟨x, y⟩ := p
  rw [splits, Finset.mem_image]
  constructor
  · rintro ⟨_, _, h⟩; cases h; simp
  · rintro rfl; exact ⟨x.length, by simp [Nat.lt_succ_iff], by simp⟩

@[simp] theorem splits_nil : splits ([] : List α) = {([], [])} := by
  classical
  simp [splits]

theorem split_lengths {p : List α × List α} (hp : p ∈ splits l) :
    p.1.length + p.2.length = l.length := by rw [← mem_splits.mp hp, List.length_append]

theorem allows_split (hl : b.Allows l.length)
    {p : List α × List α} (hp : p ∈ splits l) :
    b.Allows p.1.length ∧ b.Allows p.2.length := by
  rw [← split_lengths hp] at hl
  exact ⟨hl.mono (Nat.le_add_right ..), hl.mono (Nat.le_add_left ..)⟩

private theorem splits_injOn (l : List α) :
    Set.InjOn (fun i => (l.take i, l.drop i))
      (Finset.range (l.length + 1) : Set ℕ) := by
  intro i hi j hj h
  simpa only [List.length_take,
      min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
      min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))] using
    congrArg (fun p => p.1.length) h

@[simp] theorem card_splits (l : List α) : (splits l).card = l.length + 1 := by
  classical
  rw [splits, Finset.card_image_of_injOn (splits_injOn l), Finset.card_range]

section
variable [AddCommMonoid R]

theorem sum_splits (l : List α) (f : List α × List α → R) :
    ∑ p ∈ splits l, f p = ∑ i ∈ Finset.range (l.length+1), f (l.take i, l.drop i) := by
  classical
  exact Finset.sum_image (splits_injOn l)

theorem sum_splits_cons (a : α) (l : List α) (f : List α × List α → R) :
    ∑ p ∈ splits (a::l), f p =
      f ([], a::l) + ∑ p ∈ splits l, f (a::p.1, p.2) := by
  rw [sum_splits, sum_splits, List.length_cons, Finset.sum_range_succ', add_comm]
  simp

theorem sum_splits_assoc (l : List α) (f : List α → List α → List α → R) :
    ∑ p ∈ splits l, ∑ q ∈ splits p.1, f q.1 q.2 p.2 =
      ∑ p ∈ splits l, ∑ q ∈ splits p.2, f p.1 q.1 q.2 := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    simp only [sum_splits_cons, splits_nil, Finset.sum_singleton, Finset.sum_add_distrib]
    rw [ih (fun x y z => f (a::x) y z), ← add_assoc]

end

/-! ## Multiplication -/

section
variable [Semiring R]

instance : Mul (Series R α b) :=
  ⟨fun f g => of fun l => ∑ p ∈ splits l, f p.1 * g p.2⟩

theorem mul_apply (f g : Series R α b) (hl : b.Allows l.length) :
    (f * g) l = ∑ p ∈ splits l, f p.1 * g p.2 :=
  of_apply _ hl

@[simp] theorem mul_apply_nil (f g : Series R α b) :
    (f * g) [] = f [] * g [] := by simp [mul_apply]

private theorem assoc (f g h : Series R α b) : f * g * h = f * (g * h) := by
  apply Series.ext; intro l hl
  rw [mul_apply _ _ hl, mul_apply _ _ hl]
  refine Eq.trans ?_ ((sum_splits_assoc l (fun x y z => f x * g y * h z)).trans ?_)
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [mul_apply _ _ (allows_split hl hp).1, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [mul_apply _ _ (allows_split hl hp).2, Finset.mul_sum]
    simp_rw [mul_assoc]

/-- Constant (scalar) series. -/
def const (r : R) : Series R α b :=
  of (fun l => match l with
    | [] => r
    | _ => 0)

@[simp] theorem const_apply_nil (r : R) : (const r : Series R α b) [] = r := by simp [const]

@[simp] theorem const_apply_cons (r : R) (a : α) (l : List α) :
    (const r : Series R α b) (a::l) = 0 := by
  by_cases h : b.Allows (a :: l).length
  · exact of_apply _ h
  · exact apply_long _ h

theorem const_apply (r : R) (l : List α) :
    (const r : Series R α b) l = if l = [] then r else 0 := by cases l <;> simp

@[simp] theorem const_mul_apply (r : R) (f : Series R α b) (l : List α) :
    (const r * f : Series R α b) l = r * f l := by
  by_cases h : b.Allows l.length
  · rw [mul_apply _ _ h, Finset.sum_eq_single_of_mem ([], l) (by simp)]
    · simp
    · rintro ⟨_|_, q⟩ hp hne
      · simp only [mem_splits, List.nil_append] at hp; subst q; contradiction
      · simp
  · rw [apply_long _ h, apply_long _ h, mul_zero]

@[simp] theorem mul_const_apply (f : Series R α b) (r : R) (l : List α) :
    (f * const r : Series R α b) l = f l * r := by
  by_cases h : b.Allows l.length
  · rw [mul_apply _ _ h, Finset.sum_eq_single_of_mem (l, []) (by simp)]
    · simp
    · rintro ⟨q, _|_⟩ hp hne
      · simp only [mem_splits, List.append_nil] at hp; subst q; contradiction
      · simp
  · rw [apply_long _ h, apply_long _ h, zero_mul]

instance : One (Series R α b) := ⟨const 1⟩

@[simp] theorem const_zero : const (0 : R) = (0 : Series R α b) := by apply Series.ext; intro l _hw; simp [const_apply]

@[simp] theorem const_add (r s : R) :
    const (r+s) = (const r + const s : Series R α b) := by
  apply Series.ext; intro l _hw
  cases l <;> simp

@[simp] theorem const_one : const (1 : R) = (1 : Series R α b) := rfl

@[simp] theorem const_mul (r s : R) :
    const (r*s) = (const r * const s : Series R α b) := by
  apply Series.ext; intro l _hw
  cases l <;> simp

@[simp] theorem one_apply (l : List α) : (1 : Series R α b) l = if l = [] then 1 else 0 :=
  const_apply 1 l

instance : Semiring (Series R α b) where
  mul_assoc := by exact assoc
  one_mul f := by apply Series.ext; intro w _hw; rw [← const_one, const_mul_apply, one_mul]
  mul_one f := by apply Series.ext; intro w _hw; rw [← const_one, mul_const_apply, mul_one]
  zero_mul f := by apply Series.ext; intro l h; rw [mul_apply _ _ h]; simp
  mul_zero f := by apply Series.ext; intro l h; rw [mul_apply _ _ h]; simp
  left_distrib f g h := by
    apply Series.ext; intro l hl
    simp only [add_apply, mul_apply _ _ hl, mul_add, Finset.sum_add_distrib]
  right_distrib f g h := by
    apply Series.ext; intro l hl
    simp only [add_apply, mul_apply _ _ hl, add_mul, Finset.sum_add_distrib]
  natCast n := const n
  natCast_zero := by change const _ = _; simp
  natCast_succ n := by change const _ = const _ + _; simp

/-- Constant series. -/
def C : R →+* Series R α b where
  toFun := const
  map_add' := const_add
  map_zero' := const_zero
  map_mul' := const_mul
  map_one' := const_one

instance [CommSemiring S] [Algebra S R] : Algebra S (Series R α b) where
  algebraMap := C.comp (algebraMap S R)
  commutes' s f := by
    change (const _ * f : Series R α b) = f * const _
    apply Series.ext; intro w _hw; rw [const_mul_apply, mul_const_apply, Algebra.commutes]
  smul_def' s f := by
    change _ = (const _ * f : Series R α b)
    apply Series.ext; intro w _hw; rw [const_mul_apply, smul_apply, Algebra.smul_def]

theorem algebraMap_eq [CommSemiring S] [Algebra S R] (s : S) :
    algebraMap S (Series R α b) s = const (algebraMap S R s) := rfl

@[simp] theorem algebraMap_apply [CommSemiring S] [Algebra S R] (s : S) (l : List α) :
    algebraMap S (Series R α b) s l = if l = [] then algebraMap S R s else 0 :=
  const_apply _ _

@[simp] theorem natCast_apply (n : ℕ) (l : List α) :
    (n : Series R α b) l = if l = [] then (n : R) else 0 :=
  const_apply _ _

instance [Nontrivial R] : Nontrivial (Series R α b) :=
  ⟨0, 1, fun he => by simpa using congrArg (fun f => f []) he⟩

end

instance [Ring R] : Ring (Series R α b) where
  intCast n := const n
  intCast_ofNat n := by change const _ = _; rw [Int.cast_natCast]; rfl
  intCast_negSucc n := by
    change const _ = - const _
    apply Series.ext; intro l _hw; cases l <;> simp

@[simp] theorem intCast_apply [Ring R] (n : ℤ) (l : List α) :
    (n : Series R α b) l = if l = [] then (n : R) else 0 :=
  const_apply _ _

section
variable [Semiring R]

@[simp] theorem ofNat_apply (n : ℕ) [n.AtLeastTwo] (l : List α) :
    (ofNat(n) : Series R α b) l = if l = [] then ofNat(n) else 0 :=
  natCast_apply n l

open scoped Classical in
/-- A word as a series (zero if too long). -/
def W (l : List α) : Series R α b := of (fun q => if l = q then 1 else 0)

@[simp] theorem W_apply [DecidableEq α] (l q : List α) :
    (W l : Series R α b) q = if l = q ∧ b.Allows q.length then 1 else 0 := by
  by_cases h : b.Allows q.length
  · rw [W, of_apply _ h]
    by_cases hl : l = q <;> simp [hl, h]
  · rw [apply_long _ h]; simp [h]

theorem W_long (hl : ¬ b.Allows l.length) : W l = (0 : Series R α b) := by
  classical
  apply Series.ext; intro q hq
  have hne : l ≠ q := by rintro rfl; contradiction
  simp [hne]

@[simp] theorem W_nil : W [] = (1 : Series R α b) := by
  classical
  apply Series.ext; intro q _hw
  cases q <;> simp

@[simp] theorem W_mul_W (l q : List α) :
    (W l * W q : Series R α b) = W (l ++ q) := by
  classical
  apply Series.ext; intro s hs
  rw [mul_apply _ _ hs]
  calc
    _ = ∑ p ∈ splits s, if (l,q) = p then (1 : R) else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨h1,h2⟩ := allows_split hs hp
      simp [h1, h2, Prod.ext_iff, and_comm, ← ite_and]
    _ = _ := by simp [hs]

/-- A single letter. -/
def X (a : α) : Series R α b := W [a]

theorem W_singleton (a : α) : (W [a] : Series R α b) = X a := rfl

@[simp] theorem X_apply [DecidableEq α] (a : α) (q : List α) :
    (X a : Series R α b) q = if [a] = q ∧ b.Allows q.length then 1 else 0 :=
  W_apply _ _

@[simp] theorem X_apply_nil (a : α) : (X a : Series R α b) [] = 0 := by
  classical
  simp

theorem W_cons (a : α) (l : List α) : W (a :: l) = (X a * W l : Series R α b) :=
  (W_mul_W [a] l).symm

@[simp] theorem prod_X (l : List α) :
    (l.map X).prod = (W l : Series R α b) := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [List.map_cons, List.prod_cons, ih, W_cons]

end

section
variable [CommSemiring R]

/-- Augmentation: take the constant term. -/
def aug : Series R α b →ₐ[R] R where
  toFun f := f []
  map_zero' := by simp
  map_one' := by simp
  map_add' := by simp
  map_mul' := by simp
  commutes' := by simp

theorem aug_apply (f : Series R α b) : aug f = f [] := rfl

@[simp] theorem aug_X (a : α) : aug (X a : Series R α b) = 0 := X_apply_nil _

@[simp] theorem aug_W (l : List α) :
    aug (W l : Series R α b) = if l = [] then 1 else 0 := by
  classical
  simp [aug_apply]

end

/-! ## Mapping coefficients -/

section
variable [Semiring R] [Semiring S] [Semiring T]

def map (φ : R →+* S) : Series R α b →+* Series S α b where
  toFun f := of (fun l => φ (f l))
  map_zero' := by apply Series.ext; intro _ h; simp [h]
  map_one' := by apply Series.ext; intro _ h; simp [h, apply_ite φ]
  map_add' _ _ := by apply Series.ext; intro _ h; simp [h]
  map_mul' f g := by
    apply Series.ext; intro _ h
    rw [of_apply _ h, mul_apply _ _ h, mul_apply _ _ h, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [map_mul, of_apply _ (allows_split h hp).1, of_apply _ (allows_split h hp).2]

@[simp] theorem map_apply (φ : R →+* S) (f : Series R α b) (l : List α) :
    map φ f l = φ (f l) := by
  by_cases h : b.Allows l.length
  · exact of_apply (fun l => φ (f l)) h
  · rw [apply_long _ h, apply_long _ h, map_zero]

@[simp] theorem map_id (f : Series R α b) : map (.id R) f = f := by apply Series.ext; intro w _hw; simp

theorem map_map (ψ : S →+* T) (φ : R →+* S) (f : Series R α b) :
    map ψ (map φ f) = map (ψ.comp φ) f := by apply Series.ext; intro w _hw; simp

@[simp] theorem map_W (φ : R →+* S) (l : List α) :
    map φ (W l : Series R α b) = W l := by
  classical
  apply Series.ext; intro w _hw; simp [apply_ite φ]

@[simp] theorem map_X (φ : R →+* S) (a : α) :
    map φ (X a : Series R α b) = X a := map_W _ _

theorem map_smul_coeff (φ : R →+* S) (r : R) (f : Series R α b) :
    map φ (r • f) = φ r • map φ f := by apply Series.ext; intro w _hw; simp

@[simp] theorem map_const (φ : R →+* S) (r : R) :
    map φ (const r : Series R α b) = const (φ r) := by apply Series.ext; intro l _hw; cases l <;> simp

theorem map_injective {φ : R →+* S} (h : Function.Injective φ) :
    Function.Injective (map φ : Series R α b → _) := by
  intro f g he
  apply Series.ext; intro l _hw
  apply h
  rw [← map_apply, ← map_apply, he]

theorem map_surjective {φ : R →+* S} (h : Function.Surjective φ) :
    Function.Surjective (map φ : Series R α b → _) := by
  intro f
  choose g hg using fun l => h (f l)
  exact ⟨of g, ext fun l hl => by rw [map_apply, of_apply _ hl, hg]⟩

end

def mapₐ [CommSemiring T] [Semiring R] [Semiring S] [Algebra T R] [Algebra T S]
    (φ : R →ₐ[T] S) : Series R α b →ₐ[T] Series S α b where
  __ := map φ.toRingHom
  toFun := map φ.toRingHom
  commutes' t := by rw [algebraMap_eq, map_const, algebraMap_eq]; simp

@[simp] theorem mapₐ_apply [CommSemiring T] [Semiring R] [Semiring S]
    [Algebra T R] [Algebra T S] (φ : R →ₐ[T] S) (f : Series R α b) :
    mapₐ φ f = map φ.toRingHom f := rfl

@[simp] theorem aug_map [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : Series R α b) : aug (map φ f) = φ (aug f) := map_apply _ _ _

/-! ## Truncation -/

variable [CommSemiring R]

def trunc (h : b ≤ c) : Series R α c →ₐ[R] Series R α b where
  toFun f := of f
  map_zero' := by apply Series.ext; intro _ hl; simp [hl]
  map_one' := by apply Series.ext; intro _ hl; simp [hl]
  map_add' _ _ := by apply Series.ext; intro _ hl; simp [hl]
  commutes' _ := by apply Series.ext; intro _ hl; simp [hl]
  map_mul' _ _ := by
    apply Series.ext; intro _ hl
    rw [of_apply _ hl, mul_apply _ _ (hl.of_le h), mul_apply _ _ hl]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [of_apply _ (allows_split hl hp).1, of_apply _ (allows_split hl hp).2]

@[simp] theorem trunc_apply (h : b ≤ c) (f : Series R α c) (hl : b.Allows l.length) :
    trunc h f l = f l := of_apply _ hl

@[simp] theorem trunc_refl (f : Series R α b) : trunc (le_refl b) f = f := of_get _

@[simp] theorem trunc_trunc {d : Bound} (g : b ≤ c) (h : c ≤ d) (f : Series R α d) :
    trunc g (trunc h f) = trunc (le_trans g h) f := by
  apply Series.ext; intro _ hl; simp [hl, hl.of_le g]

@[simp] theorem trunc_of (h : b ≤ c) (f : List α → R) :
    trunc h (of f) = of f := by
  apply Series.ext; intro _ hl; simp [hl, hl.of_le h]

theorem trunc_surjective (h : b ≤ c) :
    Function.Surjective (trunc h : Series R α c → _) :=
  fun f => ⟨of f, by rw [trunc_of, of_get]⟩

@[simp] theorem trunc_W (h : b ≤ c) (l : List α) :
    trunc h (W l : Series R α c) = W l := trunc_of _ _

@[simp] theorem trunc_X (h : b ≤ c) (a : α) :
    trunc h (X a : Series R α c) = X a := trunc_W _ _

@[simp] theorem trunc_const (h : b ≤ c) (r : R) :
    trunc h (const r : Series R α c) = const r := trunc_of _ _

@[simp] theorem aug_trunc (h : b ≤ c) (f : Series R α c) :
    aug (trunc h f) = aug f := trunc_apply _ _ (by simp)

@[simp] theorem trunc_map [CommSemiring S] (h : b ≤ c) (φ : R →+* S)
    (f : Series R α c) : trunc h (map φ f) = map φ (trunc h f) := by
  apply Series.ext; intro _ hl; simp [hl]

theorem trunc_ext {f g : Series R α b}
    (h : ∀ n (hn : Bound.fin n ≤ b), trunc hn f = trunc hn g) : f = g := by
  apply Series.ext; intro l hl
  have hle := Bound.fin_le.mpr hl
  rw [← trunc_apply hle f (Bound.fin_allows.mpr le_rfl), h]
  exact trunc_apply _ _ le_rfl

/-- Assemble a series from compatible truncations. -/
def ofTrunc (f : ∀ n, Bound.fin n ≤ b → TWords R α n) : Series R α b :=
  ofFn (fun w => f w.val.length (Bound.fin_le.mpr w.isLe) w.val)

theorem trunc_ofTrunc (f : ∀ n, Bound.fin n ≤ b → TWords R α n)
    (hf : ∀ m n (g : Bound.fin m ≤ .fin n) (h : Bound.fin n ≤ b),
      trunc g (f n h) = f m (g.trans h))
    (n : ℕ) (hn : Bound.fin n ≤ b) :
    trunc hn (ofTrunc f) = f n hn := by
  apply Series.ext; intro l hl
  have hle := Bound.fin_le.mpr hl
  rw [trunc_apply _ _ hl, get, dite_eq_left (hl.of_le hn)]
  change f l.length _ l = _
  rw [← hf _ _ hle hn]
  exact trunc_apply _ _ le_rfl

/-- Truncate a power series after length `n`. -/
abbrev cut (n : ℕ) : Words R α →ₐ[R] TWords R α n := trunc (Bound.le_top _)

theorem cut_ext {f g : Words R α} (h : ∀ n, cut n f = cut n g) : f = g :=
  trunc_ext fun n _ => h n

end Series

end OAI.NumberTheory.Transcendence.Curves

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Integrals.Intertwine
section

/-!
# Recovering coefficients of a conjugator

`B * R = L * B`, where `R` has a unit linear coefficient at a letter `i`.
The pure coefficients of `B` at that letter determine all the others; more
precisely there is a reconstruction through degree `n` from the equation
through degree `n+1`. This works over rings and preserves integrality.

We phrase reconstruction in terms of membership in any additive group of
coefficients stable under multiplication by each coefficient of `R` or `L`,
and saturated at the leading unit.
-/

section

namespace OAI.NumberTheory.Transcendence.Curves.Series

variable {α K : Type*} [CommRing K] {b : Bound}
variable {B L R : Series K α b} {i : α}

private theorem recover_step {S : Type*} [SetLike S K] [AddSubgroupClass S K] (M : S)
    (he : B * R = L * B) (ha : aug L = aug R)
    (hl : ∀ w, ∀ z ∈ M, L w * z ∈ M)
    (hr : ∀ w, ∀ z ∈ M, z * R w ∈ M)
    (hi : ∀ z, z * R [i] ∈ M → z ∈ M)
    (a : α) (l : List α) (hb : b.Allows (l.length+2))
    (short : ∀ w : List α, w.length ≤ l.length → B w ∈ M)
    (rot : B (l ++ [i]) ∈ M) : B (a::l) ∈ M := by
  let w := (a::l) ++ [i]
  -- Drop the terminal and initial scalar terms.
  classical
  have hw : w.length = l.length+2 := by simp [w]
  have hb' : b.Allows w.length := hw.symm ▸ hb
  have hm : (B * R) w - B w * R [] ∈ M := by
    rw [he, mul_apply _ _ hb', ← aug_apply, ← ha, mul_comm (B w)]
    change (∑ p ∈ splits (a::(l++[i])), L p.1 * B p.2)
      - L [] * B (a::(l++[i])) ∈ M
    rw [sum_splits_cons, add_sub_cancel_left]
    refine sum_mem ?_
    rintro ⟨u, v⟩ hv
    apply hl
    cases u with
    | nil => simp at hv; subst v; exact rot
    | cons =>
      have h := split_lengths hv
      simp at h
      exact short v (by omega)
  rw [mul_apply _ _ hb', sum_splits, Finset.sum_range_succ,
    List.take_length, List.drop_length, add_sub_cancel_right, hw,
    Finset.sum_range_succ] at hm
  have hs : ∑ x ∈ Finset.range (l.length+1), B (w.take x) * R (w.drop x) ∈ M :=
    sum_mem (fun x hx => hr _ _ (short _ (by
      simp only [List.length_take]; have := Finset.mem_range.mp hx; omega)))
  apply hi
  have h := sub_mem hm hs
  simpa [w] using h

theorem recover {S : Type*} [SetLike S K] [AddSubgroupClass S K] (M : S)
    (he : B * R = L * B) (ha : aug L = aug R)
    (hl : ∀ w, ∀ z ∈ M, L w * z ∈ M)
    (hr : ∀ w, ∀ z ∈ M, z * R w ∈ M)
    (hi : ∀ z, z * R [i] ∈ M → z ∈ M)
    (l : List α) (hb : b.Allows (l.length+1))
    (hp : ∀ n ≤ l.length, B (List.replicate n i) ∈ M) : B l ∈ M := by
  induction l using WellFounded.induction (measure List.length).wf with
  | h l ih =>
    have short (w : List α) (hw : w.length < l.length) : B w ∈ M :=
      ih w hw (hb.mono (by omega)) (fun n hn => hp n (by omega))
    have main (u : List α) (n : ℕ) (e : u.length + n = l.length) :
        B (u ++ List.replicate n i) ∈ M := by
      induction u generalizing n with
      | nil => exact hp _ (by simp [← e])
      | cons a u rec =>
        simp only [List.length_cons] at e
        rw [List.cons_append]
        refine recover_step M he ha hl hr hi a _ (hb.mono (by
          simp only [List.length_append, List.length_replicate]; omega))
          (fun w hw => short w (by simp at hw; omega)) ?_
        simpa [List.replicate_succ', List.append_assoc] using rec (n+1) (by omega)
    simpa using main l 0 (by simp)

theorem recover_ring {S : Type*} [SetLike S K] [SubringClass S K] (M : S)
    (he : B * R = L * B) (ha : aug L = aug R)
    (hl : ∀ w, L w ∈ M)
    (hr : ∀ w, R w ∈ M)
    (hi : ∃ t ∈ M, R [i] * t = 1)
    (l : List α) (hb : b.Allows (l.length+1))
    (hp : ∀ n ≤ l.length, B (List.replicate n i) ∈ M) : B l ∈ M := by
  obtain ⟨t, ht, e⟩ := hi
  exact recover (i := i) M he ha
    (fun w _ hz => mul_mem (hl w) hz)
    (fun w _ hz => mul_mem hz (hr w))
    (fun z hz => show z ∈ M by
      simpa [mul_assoc, e] using mul_mem (show z * R [i] ∈ M from hz) ht) l hb hp

theorem intertwine_unique {B' : Series K α b}
    (he : B * R = L * B) (he' : B' * R = L * B') (ha : aug L = aug R)
    (hi : IsUnit (R [i]))
    (l : List α) (hb : b.Allows (l.length+1))
    (hp : ∀ n ≤ l.length, B (List.replicate n i) = B' (List.replicate n i)) :
    B l = B' l := by
  rw [← sub_eq_zero, ← sub_apply]
  change (B-B') l ∈ (⊥ : AddSubgroup K)
  refine recover (i := i) ⊥ (by rw [sub_mul, mul_sub, he, he']) ha ?_ ?_ ?_ l hb ?_ <;>
    simp [hi.mul_left_eq_zero, sub_eq_zero]
  exact hp

end OAI.NumberTheory.Transcendence.Curves.Series

namespace OAI.NumberTheory.Transcendence.Curves.Series

variable {R S α : Type*} [Semiring R] [Semiring S] {b : Bound}

theorem exists_map_iff (φ : R →+* S) (g : Series S α b) :
    (∃ f, map φ f = g) ↔ ∀ l, g l ∈ Set.range φ := by
  constructor
  · rintro ⟨f, rfl⟩ l
    rw [map_apply]
    exact Set.mem_range_self _
  · intro h
    choose u hu using h
    exact ⟨of u, ext fun l hl => by rw [map_apply, of_apply _ hl, hu]⟩

theorem mul_mem_coeff {T : Type*} [SetLike T R] [SubsemiringClass T R] (M : T)
    {f g : Series R α b} (hf : ∀ l, f l ∈ M) (hg : ∀ l, g l ∈ M) (l : List α) :
    (f * g) l ∈ M := by
  by_cases hl : b.Allows l.length
  · rw [mul_apply _ _ hl]
    exact sum_mem (fun _ _ => mul_mem (hf _) (hg _))
  · rw [apply_long _ hl]; exact zero_mem _

end OAI.NumberTheory.Transcendence.Curves.Series

end
end

-- OAI.NumberTheory.Transcendence.Shared.TaylorSeries
section

/-!
# Taylor series (formal) of a holomorphic function

`OAI.NumberTheory.Transcendence.taylorSeries x f` is a `PowerSeries ℂ`, the series whose
evaluation at `z - x` is supposed to give `f z`. This is the same
convention as `HasFPowerSeriesAt`, in the case of scalar-valued functions
of one variable. This file establishes the connection with that Mathlib
API, and the basic algebra, differentiation, order, Cauchy bounds etc.
We provide e.g. `taylorSeries_mul` for multiplicativity on `AnalyticAt`
functions and also a bundled algebra morphism `taylorSeriesHom`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Filter PowerSeries Metric
open scoped Topology

/-- Taylor series at a point. Canonical interpretation for analytic functions. -/
def taylorSeries (x : ℂ) (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f x / n.factorial

variable {x : ℂ} {f g : ℂ → ℂ} {ι : Type*}

lemma coeff_taylorSeries (x f) (n : ℕ) :
    coeff n (taylorSeries x f) = iteratedDeriv n f x / n.factorial :=
  coeff_mk ..

@[simp] lemma constantCoeff_taylorSeries (x f) :
    constantCoeff (taylorSeries x f) = f x := by
  rw [← coeff_zero_eq_constantCoeff, coeff_taylorSeries]
  simp

@[simp] lemma coeff_one_taylorSeries (x f) :
    coeff 1 (taylorSeries x f) = deriv f x := by
  simp [coeff_taylorSeries]

lemma iteratedDeriv_eq_factorial_mul_coeff_taylorSeries (n : ℕ) (f) (x) :
    iteratedDeriv n f x = n.factorial * coeff n (taylorSeries x f) := by
  rw [coeff_taylorSeries]
  field_simp [Nat.factorial_ne_zero]

lemma taylorSeries_congr (h : f =ᶠ[𝓝 x] g) : taylorSeries x f = taylorSeries x g := by
  ext
  rw [coeff_taylorSeries, coeff_taylorSeries, h.iteratedDeriv_eq]

@[simp] lemma taylorSeries_const (x c) :
    taylorSeries x (fun _ => c) = C c := by
  ext n
  cases n <;> simp [coeff_taylorSeries, coeff_C, iteratedDeriv_const]

@[simp] lemma taylorSeries_zero (x) : taylorSeries x 0 = 0 :=
  (taylorSeries_const x 0).trans (map_zero _)
@[simp] lemma taylorSeries_one (x) : taylorSeries x 1 = 1 :=
  (taylorSeries_const x 1).trans (map_one _)

@[simp] lemma taylorSeries_id (x) :
    taylorSeries x id = X + C x := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_id, map_add, coeff_X, coeff_C]
  match n with
  | 0 | 1 | _ + 2 => simp

@[simp] lemma taylorSeries_fun_id (x) :
    taylorSeries x (fun z => z) = X + C x := taylorSeries_id x

lemma taylorSeries_smul (x) (c : ℂ) (f) :
    taylorSeries x (c • f) = c • taylorSeries x f := by
  ext
  simp [coeff_taylorSeries, iteratedDeriv_const_smul_field, mul_div_assoc]

lemma taylorSeries_const_mul (x c f) :
    taylorSeries x (fun z => c * f z) = C c * taylorSeries x f := by
  rw [← smul_eq_C_mul]
  exact taylorSeries_smul ..

@[simp] lemma taylorSeries_neg (x f) :
    taylorSeries x (-f) = -taylorSeries x f := by simpa using taylorSeries_smul x (-1) f

lemma taylorSeries_add (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f + g) = taylorSeries x f + taylorSeries x g := by
  ext
  simp only [coeff_taylorSeries, iteratedDeriv_add hf.contDiffAt hg.contDiffAt, map_add, add_div]

lemma taylorSeries_sub (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f - g) = taylorSeries x f - taylorSeries x g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, taylorSeries_add hf hg.neg, taylorSeries_neg]

@[simp] lemma taylorSeries_fun_sub_center (x) :
    taylorSeries x (fun z => z - x) = X := by
  change taylorSeries x (id - fun _ => x) = X
  rw [taylorSeries_sub analyticAt_id analyticAt_const, taylorSeries_id,
    taylorSeries_const, add_sub_cancel_right]

lemma taylorSeries_mul (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f * g) = taylorSeries x f * taylorSeries x g := by
  -- As in UpperHalfPlane.qExpansion_mul
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_taylorSeries, coeff_taylorSeries, Nat.cast_choose _
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  field_simp [Nat.factorial_ne_zero]

lemma taylorSeries_pow (hf : AnalyticAt ℂ f x) (n : ℕ) :
    taylorSeries x (f ^ n) = taylorSeries x f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, taylorSeries_mul (hf.pow n) hf, ih, pow_succ]

lemma taylorSeries_deriv (x f) :
    taylorSeries x (deriv f) = PowerSeries.derivative (taylorSeries x f) := by
  ext n
  rw [coeff_taylorSeries, coeff_derivative, coeff_taylorSeries, iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, ← Nat.cast_succ]
  field_simp

lemma taylorSeries_inv (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) :
    taylorSeries x f⁻¹ = (taylorSeries x f)⁻¹ := by
  apply left_inv_eq_right_inv _ (PowerSeries.mul_inv_cancel _ (by simpa))
  rw [← taylorSeries_mul (hf.inv hn) hf, ← taylorSeries_one x]
  refine taylorSeries_congr ?_
  filter_upwards [hf.continuousAt.eventually_ne hn] with _ h using inv_mul_cancel₀ h

lemma taylorSeries_div (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hn : g x ≠ 0) :
    taylorSeries x (f / g) = taylorSeries x f * (taylorSeries x g)⁻¹ := by
  rw [div_eq_mul_inv, taylorSeries_mul hf (hg.inv hn), taylorSeries_inv hg hn]

lemma taylorSeries_prod {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (∏ i ∈ s, f i) = ∏ i ∈ s, taylorSeries x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      taylorSeries_mul h.1 (s.analyticAt_prod h.2), ih h.2]

lemma taylorSeries_sum {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (∑ i ∈ s, f i) = ∑ i ∈ s, taylorSeries x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      taylorSeries_add h.1 (s.analyticAt_sum h.2), ih h.2]

lemma taylorSeries_fun_add (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z + g z) = taylorSeries x f + taylorSeries x g :=
  taylorSeries_add hf hg

lemma taylorSeries_fun_sub (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z - g z) = taylorSeries x f - taylorSeries x g :=
  taylorSeries_sub hf hg

lemma taylorSeries_fun_mul (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z * g z) = taylorSeries x f * taylorSeries x g :=
  taylorSeries_mul hf hg

lemma taylorSeries_fun_div (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hn : g x ≠ 0) :
    taylorSeries x (fun z => f z / g z) = taylorSeries x f * (taylorSeries x g)⁻¹ :=
  taylorSeries_div hf hg hn

lemma taylorSeries_fun_pow (hf : AnalyticAt ℂ f x) (n : ℕ) :
    taylorSeries x (fun z => f z ^ n) = taylorSeries x f ^ n :=
  taylorSeries_pow hf n

lemma taylorSeries_fun_inv (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) :
    taylorSeries x (fun z => (f z)⁻¹) = (taylorSeries x f)⁻¹ :=
  taylorSeries_inv hf hn

lemma taylorSeries_fun_neg (x f) :
    taylorSeries x (fun z => -f z) = -taylorSeries x f :=
  taylorSeries_neg x f

/-- Functions analytic at a point, as a subalgebra of the function space. -/
def analyticAtSubalgebra (x : ℂ) : Subalgebra ℂ (ℂ → ℂ) := {
  carrier := {f | AnalyticAt ℂ f x}
  , add_mem' := AnalyticAt.add
  mul_mem' := AnalyticAt.mul
  algebraMap_mem' _ := analyticAt_const }

@[simp] lemma mem_analyticAtSubalgebra : f ∈ analyticAtSubalgebra x ↔ AnalyticAt ℂ f x := .rfl

/-- Taylor series of a function analytic at a point. -/
def taylorSeriesHom (x : ℂ) : analyticAtSubalgebra x →ₐ[ℂ] PowerSeries ℂ where
  toFun f := taylorSeries x f
  map_one' := taylorSeries_one x
  map_zero' := taylorSeries_zero x
  map_mul' f g := taylorSeries_mul f.2 g.2
  map_add' f g := taylorSeries_add f.2 g.2
  commutes' r := taylorSeries_const x r

lemma taylorSeriesHom_apply (x f) : taylorSeriesHom x f = taylorSeries x f := rfl

lemma natCast_le_analyticOrderAt_iff_coeff_taylorSeries (hf : AnalyticAt ℂ f x) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt f x ↔ ∀ i < n, coeff i (taylorSeries x f) = 0 := by
  simp [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf, coeff_taylorSeries,
    div_eq_zero_iff, Nat.factorial_ne_zero]

lemma order_taylorSeries (hf : AnalyticAt ℂ f x) :
    (taylorSeries x f).order = analyticOrderAt f x := by
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  rw [natCast_le_analyticOrderAt_iff_coeff_taylorSeries hf]
  exact ⟨fun h i hi => coeff_of_lt_order i ((Nat.cast_lt.mpr hi).trans_le h), nat_le_order _ _⟩

lemma taylorSeries_eq_zero_iff (hf : AnalyticAt ℂ f x) :
    taylorSeries x f = 0 ↔ f =ᶠ[𝓝 x] 0 := by
  rw [← order_eq_top, order_taylorSeries hf, analyticOrderAt_eq_top]
  rfl

lemma taylorSeries_eq_iff (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x f = taylorSeries x g ↔ f =ᶠ[𝓝 x] g := by
  rw [← sub_eq_zero, ← taylorSeries_sub hf hg, taylorSeries_eq_zero_iff (hf.sub hg)]
  simp [EventuallyEq, sub_eq_zero]

variable {r C₀ : ℝ}

lemma norm_coeff_taylorSeries_le (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball x r))
    (hC : ∀ z ∈ sphere x r, ‖f z‖ ≤ C₀) (n : ℕ) :
    ‖coeff n (taylorSeries x f)‖ ≤ C₀ / r ^ n := by
  rw [coeff_taylorSeries, norm_div, Complex.norm_natCast, div_le_iff₀' (by positivity),
    ← mul_div_assoc]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hC

lemma hasSum_taylorSeries (hf : DifferentiableOn ℂ f (ball x r)) {z : ℂ} (hz : z ∈ ball x r) :
    HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z) := by
  simpa [coeff_taylorSeries, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    using Complex.hasSum_taylorSeries_on_ball hf hz

open scoped NNReal ENNReal

variable {a : ℕ → ℂ}

/-- Holomorphy from a convergent scalar series on an open disk of positive radius. -/
lemma hasFPowerSeriesOnBall_of_hasSum {r : ℝ≥0} (hr : 0 < r)
    (h : ∀ z ∈ ball x (r : ℝ), HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) x r := by
  constructor
  · refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
    apply FormalMultilinearSeries.le_radius_of_summable
    have hs' : x + s ∈ ball x (r : ℝ) := by simpa [mem_ball, dist_eq_norm] using hs
    simpa [FormalMultilinearSeries.ofScalars_norm] using (h _ hs').summable.norm
  · positivity
  · intro y hy
    have hy' : x + y ∈ ball x (r : ℝ) := by
      simpa [eball_coe, mem_ball, dist_eq_norm] using hy
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, add_sub_cancel_left]
      using h _ hy'

lemma analyticOnNhd_ball_of_hasSum
    (h : ∀ z ∈ ball x r, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    AnalyticOnNhd ℂ f (ball x r) := by
  intro z hz
  have hr := pos_of_mem_ball hz
  lift r to ℝ≥0 using hr.le
  exact (hasFPowerSeriesOnBall_of_hasSum hr h).analyticOnNhd z (by rwa [eball_coe])

lemma eventually_hasSum_taylorSeries (hf : AnalyticAt ℂ f x) :
    ∀ᶠ z in 𝓝 x, HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z) := by
  obtain ⟨r, hr, ha⟩ := nhds_basis_ball.eventually_iff.mp hf.eventually_analyticAt
  exact mem_of_superset (ball_mem_nhds _ hr) fun z hz =>
    hasSum_taylorSeries (AnalyticOnNhd.differentiableOn ha) hz

lemma hasFPowerSeriesAt_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) x := by
  obtain ⟨r, hr, h⟩ := nhds_basis_ball.eventually_iff.mp h
  lift r to ℝ≥0 using hr.le
  exact (hasFPowerSeriesOnBall_of_hasSum hr (fun _ hz => h hz)).hasFPowerSeriesAt

lemma hasFPowerSeriesAt_taylorSeries (hf : AnalyticAt ℂ f x) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ
      (fun n => coeff n (taylorSeries x f))) x :=
  hasFPowerSeriesAt_of_eventually_hasSum (eventually_hasSum_taylorSeries hf)

lemma coeff_taylorSeries_of_hasFPowerSeriesAt {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (h : HasFPowerSeriesAt f p x) (n : ℕ) :
    coeff n (taylorSeries x f) = p.coeff n := by
  rw [h.eq_formalMultilinearSeries (hasFPowerSeriesAt_taylorSeries h.analyticAt),
    FormalMultilinearSeries.coeff_ofScalars]

lemma analyticAt_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    AnalyticAt ℂ f x := (hasFPowerSeriesAt_of_eventually_hasSum h).analyticAt

lemma coeff_taylorSeries_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) (n : ℕ) :
    coeff n (taylorSeries x f) = a n := by
  rw [coeff_taylorSeries_of_hasFPowerSeriesAt (hasFPowerSeriesAt_of_eventually_hasSum h),
    FormalMultilinearSeries.coeff_ofScalars]

lemma eventually_hasSum_iff {p : PowerSeries ℂ} :
    (∀ᶠ z in 𝓝 x, HasSum (fun n => coeff n p * (z - x) ^ n) (f z)) ↔
      AnalyticAt ℂ f x ∧ taylorSeries x f = p := by
  constructor
  · exact fun h => ⟨analyticAt_of_eventually_hasSum h,
      PowerSeries.ext (coeff_taylorSeries_of_eventually_hasSum h)⟩
  · rintro ⟨hf, rfl⟩
    exact eventually_hasSum_taylorSeries hf

lemma taylorSeries_comp_const_add (x c f) :
    taylorSeries x (fun z => f (c + z)) = taylorSeries (c + x) f := by
  ext; rw [coeff_taylorSeries, coeff_taylorSeries, iteratedDeriv_comp_const_add]

lemma taylorSeries_comp_add_const (x c f) :
    taylorSeries x (fun z => f (z + c)) = taylorSeries (x + c) f := by
  ext; rw [coeff_taylorSeries, coeff_taylorSeries, iteratedDeriv_comp_add_const]

lemma taylorSeries_zero_polynomial (p : Polynomial ℂ) :
    taylorSeries 0 (fun z => p.eval z) = p := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    simp only [Polynomial.eval_add, Polynomial.coe_add]
    rw [taylorSeries_fun_add (AnalyticOnNhd.eval_polynomial p 0 trivial)
      (AnalyticOnNhd.eval_polynomial q 0 trivial), ip, iq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    rw [taylorSeries_const_mul, taylorSeries_fun_pow (f := fun z => z) analyticAt_id]
    simp

lemma taylorSeries_polynomial (x) (p : Polynomial ℂ) :
    taylorSeries x (fun z => p.eval z) = Polynomial.taylor x p := by
  rw [← taylorSeries_zero_polynomial]
  simp_rw [Polynomial.taylor_eval]
  simpa using (taylorSeries_comp_add_const 0 x (fun z => p.eval z)).symm

/-! ## Composition -/

private lemma split_center (hf : AnalyticAt ℂ f x) :
    ∃ h, AnalyticAt ℂ h x ∧ f =ᶠ[𝓝 x] (fun z => f x + (z - x) * h z) := by
  have ha : AnalyticAt ℂ (fun z => f z - f x) x := hf.sub analyticAt_const
  have ho : (1 : ℕ) ≤ analyticOrderAt (fun z => f z - f x) x := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
    simp
  obtain ⟨h, hh, eq⟩ := (natCast_le_analyticOrderAt ha).mp ho
  refine ⟨h, hh, ?_⟩
  simpa [EventuallyEq, sub_eq_iff_eq_add'] using eq

lemma taylorSeries_comp (hf : AnalyticAt ℂ f (g x)) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f ∘ g) =
      (taylorSeries (g x) f).subst (taylorSeries x g - C (g x)) := by
  let b := taylorSeries x g - C (g x)
  have b0 : constantCoeff b = 0 := by simp [b]
  have hb : HasSubst b := HasSubst.of_constantCoeff_zero b0
  change taylorSeries x (f ∘ g) = (taylorSeries (g x) f).subst b
  ext n
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    obtain ⟨h, hh, he⟩ := split_center hf
    have e1 : taylorSeries (g x) f =
        C (f (g x)) + X * taylorSeries (g x) h := by
      have ha : AnalyticAt ℂ (fun z => z - g x) (g x) := analyticAt_id.sub analyticAt_const
      rw [taylorSeries_congr he, taylorSeries_fun_add analyticAt_const (ha.fun_mul hh),
        taylorSeries_const, taylorSeries_fun_mul ha hh, taylorSeries_fun_sub_center]
    have e2 : taylorSeries x (f ∘ g) =
        C (f (g x)) + b * taylorSeries x (h ∘ g) := by
      have ha : AnalyticAt ℂ (fun z => g z - g x) x := hg.sub analyticAt_const
      rw [taylorSeries_congr (he.comp_tendsto hg.continuousAt)]
      change taylorSeries x (fun z => _ + _ * (h ∘ g) z) = _
      rw [taylorSeries_fun_add analyticAt_const (ha.fun_mul (hh.comp hg)),
        taylorSeries_const, taylorSeries_fun_mul ha (hh.comp hg),
        taylorSeries_fun_sub hg analyticAt_const, taylorSeries_const]
    have e3 : ((taylorSeries (g x) f).subst b : PowerSeries ℂ) =
        C (f (g x)) + b * ((taylorSeries (g x) h).subst b : PowerSeries ℂ) := by
      rw [e1, subst_add hb, subst_mul hb, subst_C, subst_X hb]
      rfl
    rw [e2, e3, map_add, map_add, coeff_mul, coeff_mul]
    congr 1
    refine Finset.sum_congr rfl ?_
    rintro ⟨i, j⟩ hij
    have : i + j = n := Finset.mem_antidiagonal.mp hij
    by_cases hi : i = 0
    · simp [hi, b0]
    · rw [ih j (by omega) hh]

lemma taylorSeries_comp_zero (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g x)
    (h : g x = 0) :
    taylorSeries x (f ∘ g) = (taylorSeries 0 f).subst (taylorSeries x g) := by
  rw [taylorSeries_comp (h.symm ▸ hf) hg, h, map_zero, sub_zero]

variable {R : Type*} [CommSemiring R] [Algebra R ℂ]

lemma taylorSeries_aeval_polynomial (hf : AnalyticAt ℂ f x) (p : Polynomial R) :
    taylorSeries x (fun z => Polynomial.aeval (f z) p) =
      Polynomial.aeval (taylorSeries x f) p := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    simp_rw [map_add]
    rw [taylorSeries_fun_add (hf.aeval_polynomial p) (hf.aeval_polynomial q), ip, iq]
  | monomial n c =>
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X]
    rw [taylorSeries_const_mul, taylorSeries_fun_pow hf, PowerSeries.algebraMap_apply]

lemma taylorSeries_aeval_mvPolynomial {f : ℂ → ι → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (fun z => f z i) x) (p : MvPolynomial ι R) :
    taylorSeries x (fun z => MvPolynomial.aeval (f z) p) =
      MvPolynomial.aeval (fun i => taylorSeries x (fun z => f z i)) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp [PowerSeries.algebraMap_apply]
  | add p q ip iq =>
    simp_rw [map_add]
    rw [taylorSeries_fun_add (.aeval_mvPolynomial hf p) (.aeval_mvPolynomial hf q), ip, iq]
  | mul_X p i ih =>
    simp_rw [map_mul, MvPolynomial.aeval_X]
    rw [taylorSeries_fun_mul (.aeval_mvPolynomial hf p) (hf i), ih]

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.MatOp
section

/-!
## Estimates for the ℓ∞ operator norm on rectangular matrices

The norm here is Mathlib's `Matrix.Norms.Operator`: supremum over rows of
the sum of entrywise norms. The row or column type may be empty.

See also `Matrix.linfty_opNorm_mul` for the rectangular product estimate.
-/

section

noncomputable section

open scoped Matrix Matrix.Norms.Operator Kronecker
open Finset

namespace Matrix

variable {m n p q r s R S : Type*}

section Block

/-- View a rectangular matrix as blocks (first factor is block index
on both sides). Convenient spelling of `Matrix.comp.symm`. -/
def prodBlock (A : Matrix (m × p) (n × q) R) : Matrix m n (Matrix p q R) :=
  (comp ..).symm A

variable (A B : Matrix (m × p) (n × q) R) (i : m) (j : n)

theorem prodBlock_injective :
    Function.Injective (prodBlock (m := m) (n := n) (p := p) (q := q) (R := R)) :=
  (comp ..).symm.injective

theorem prodBlock_ext {A B : Matrix (m × p) (n × q) R}
    (h : ∀ i j, A.prodBlock i j = B.prodBlock i j) : A = B :=
  prodBlock_injective (Matrix.ext h)

@[simp] 
theorem prodBlock_apply (k l) : A.prodBlock i j k l = A (i, k) (j, l) := rfl

theorem prodBlock_zero [Zero R] : (0 : Matrix (m × p) (n × q) R).prodBlock i j = 0 := rfl

theorem prodBlock_add [Add R] :
    (A + B).prodBlock i j = A.prodBlock i j + B.prodBlock i j := rfl

theorem prodBlock_sub [Sub R] :
    (A - B).prodBlock i j = A.prodBlock i j - B.prodBlock i j := rfl

theorem prodBlock_smul [SMul S R] (a : S) :
    (a • A).prodBlock i j = a • A.prodBlock i j := rfl

theorem prodBlock_sum {ι : Type*} [AddCommMonoid R]
    (t : Finset ι) (F : ι → Matrix (m × p) (n × q) R) (i : m) (j : n) :
    (∑ k ∈ t, F k).prodBlock i j = ∑ k ∈ t, (F k).prodBlock i j := by
  ext; simp only [prodBlock_apply, Matrix.sum_apply]

theorem prodBlock_one [DecidableEq m] [DecidableEq p] [Zero R] [One R] (i' : m) :
    (1 : Matrix (m × p) (m × p) R).prodBlock i i' = if i = i' then 1 else 0 := by
  ext
  by_cases h : i = i' <;> simp [h, Matrix.one_apply]

theorem prodBlock_mul [Fintype n] [Fintype q] [AddCommMonoid R] [Mul R]
    (B : Matrix (n × q) (r × s) R) (i : m) (j : r) :
    (A * B).prodBlock i j = ∑ k, A.prodBlock i k * B.prodBlock k j := by
  ext; simp only [prodBlock_apply, Matrix.mul_apply, Matrix.sum_apply,
    Fintype.sum_prod_type]

theorem prodBlock_kronecker [Semiring R]
    (A : Matrix m n R) (B : Matrix p q R) (i : m) (j : n) :
    (A ⊗ₖ B).prodBlock i j = A i j • B := rfl

end Block

variable [Fintype m] [Fintype n] [Fintype p] [Fintype q] {c : ℝ}

section Basic

variable [SeminormedAddCommGroup R] [SeminormedAddCommGroup S]

theorem opNorm_le_iff {A : Matrix m n R} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ i, ∑ j, ‖A i j‖ ≤ c := by
  change ‖A‖₊ ≤ ⟨c, hc⟩ ↔ _
  erw [linfty_opNNNorm_def, Finset.sup_le_iff]
  simp only [mem_univ, forall_const]
  refine forall_congr' fun i => ?_
  constructor
  · intro h
    have h' : (↑(∑ j, ‖A i j‖₊) : ℝ) ≤ c := NNReal.coe_le_coe.mpr h
    rw [NNReal.coe_sum] at h'
    exact h'
  · intro h
    have h' : (↑(∑ j, ‖A i j‖₊) : ℝ) ≤ c := by
      rw [NNReal.coe_sum]
      exact h
    exact NNReal.coe_le_coe.mp h'

theorem row_le_opNorm (A : Matrix m n R) (i : m) :
    ∑ j, ‖A i j‖ ≤ ‖A‖ :=
  (opNorm_le_iff (norm_nonneg _)).mp le_rfl i

theorem entry_le_opNorm (A : Matrix m n R) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ :=
  le_trans (single_le_sum (fun k _ => norm_nonneg (A i k)) (mem_univ j)) (A.row_le_opNorm i)

theorem opNorm_le_card {A : Matrix m n R} (hc : 0 ≤ c) (h : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A‖ ≤ Fintype.card n * c := by
  refine (opNorm_le_iff (by positivity)).mpr (fun i => ?_)
  simpa [nsmul_eq_mul] using sum_le_card_nsmul univ _ c (fun j _ => h i j)

theorem opNorm_mono {A : Matrix m n R} {B : Matrix m n S}
    (h : ∀ i j, ‖A i j‖ ≤ ‖B i j‖) : ‖A‖ ≤ ‖B‖ :=
  (opNorm_le_iff (norm_nonneg _)).mpr fun i =>
    (sum_le_sum fun j _ => h i j).trans (B.row_le_opNorm i)

theorem opNorm_map_le (A : Matrix m n R) (f : R → S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    ‖A.map f‖ ≤ ‖A‖ :=
  opNorm_mono fun _ _ => hf _

theorem opNorm_one_le [One R] [NormOneClass R] [DecidableEq m] :
    ‖(1 : Matrix m m R)‖ ≤ 1 := by
  change ‖diagonal (fun _ : m => (1 : R))‖ ≤ 1
  rw [linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => norm_one.le

theorem opNorm_transpose_le (A : Matrix m n R) :
    ‖Aᵀ‖ ≤ Fintype.card m * ‖A‖ :=
  opNorm_le_card (norm_nonneg _) fun _ _ => A.entry_le_opNorm _ _

theorem opNorm_submatrix_le (A : Matrix m n R) (u : p → m) {v : q → n} (hv : Function.Injective v) :
    ‖A.submatrix u v‖ ≤ ‖A‖ := by
  refine (opNorm_le_iff (norm_nonneg _)).mpr fun i => le_trans ?_ (A.row_le_opNorm (u i))
  classical
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (image v univ))
    (fun _ _ _ => norm_nonneg _))
  rw [sum_image hv.injOn]
  exact le_rfl

theorem opNorm_submatrix_equiv (A : Matrix m n R) (u : p ≃ m) (v : q ≃ n) :
    ‖A.submatrix u v‖ = ‖A‖ := by
  refine le_antisymm (A.opNorm_submatrix_le _ v.injective) ?_
  simpa using (A.submatrix u v).opNorm_submatrix_le u.symm v.symm.injective

theorem opNorm_reindex (A : Matrix m n R) (u : m ≃ p) (v : n ≃ q) :
    ‖reindex u v A‖ = ‖A‖ :=
  A.opNorm_submatrix_equiv u.symm v.symm

theorem opNorm_comp_le (A : Matrix m n (Matrix p q R)) :
    ‖comp _ _ _ _ _ A‖ ≤ ‖A‖ := by
  refine (opNorm_le_iff (norm_nonneg _)).mpr fun i => le_trans ?_ (A.row_le_opNorm i.1)
  rw [Fintype.sum_prod_type]
  exact sum_le_sum (fun j _ => (A i.1 j).row_le_opNorm i.2)

theorem opNorm_le_prodBlock (A : Matrix (m × p) (n × q) R) :
    ‖A‖ ≤ ‖A.prodBlock‖ :=
  A.prodBlock.opNorm_comp_le

theorem opNorm_le_card_block {A : Matrix (m × p) (n × q) R} (hc : 0 ≤ c)
    (h : ∀ i j, ‖A.prodBlock i j‖ ≤ c) :
    ‖A‖ ≤ Fintype.card n * c :=
  A.opNorm_le_prodBlock.trans (opNorm_le_card hc h)

theorem opNorm_block_le (A : Matrix (m × p) (n × q) R) (i j) :
    ‖A.prodBlock i j‖ ≤ ‖A‖ :=
  A.opNorm_submatrix_le (Prod.mk i) (v := Prod.mk j) (fun _ _ => congrArg Prod.snd)

theorem opNorm_fromRows_le (A : Matrix m n R) (B : Matrix p n R) :
    ‖fromRows A B‖ ≤ max ‖A‖ ‖B‖ := by
  rw [opNorm_le_iff (by positivity)]
  rintro (i | i)
  · exact (A.row_le_opNorm i).trans (le_max_left _ _)
  · exact (B.row_le_opNorm i).trans (le_max_right _ _)

theorem opNorm_fromCols_le (A : Matrix m n R) (B : Matrix m q R) :
    ‖fromCols A B‖ ≤ ‖A‖ + ‖B‖ := by
  rw [opNorm_le_iff (by positivity)]
  intro i
  rw [Fintype.sum_sum_type]
  exact add_le_add (A.row_le_opNorm i) (B.row_le_opNorm i)

theorem opNorm_fromBlocks_le (A : Matrix m n R) (B : Matrix m q R)
    (C : Matrix p n R) (D : Matrix p q R) :
    ‖fromBlocks A B C D‖ ≤ max (‖A‖ + ‖B‖) (‖C‖ + ‖D‖) := by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact (opNorm_fromRows_le ..).trans
    (max_le_max (opNorm_fromCols_le A B) (opNorm_fromCols_le C D))

theorem opNorm_blockDiagonal_le [DecidableEq p] {A : p → Matrix m n R}
    (hc : 0 ≤ c) (h : ∀ i, ‖A i‖ ≤ c) :
    ‖blockDiagonal A‖ ≤ c := by
  rw [opNorm_le_iff hc]
  rintro ⟨i, k⟩
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (((A k).row_le_opNorm i).trans (h k))
  simp [blockDiagonal_apply, apply_ite (‖·‖)]

theorem opNorm_blockDiagonal'_le [DecidableEq p] {ι κ : p → Type*}
    [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    {A : ∀ i, Matrix (ι i) (κ i) R}
    (hc : 0 ≤ c) (h : ∀ i, ‖A i‖ ≤ c) :
    ‖blockDiagonal' A‖ ≤ c := by
  rw [opNorm_le_iff hc]
  rintro ⟨k, i⟩
  rw [Fintype.sum_sigma, sum_eq_single_of_mem k (mem_univ _)]
  · simp only [blockDiagonal'_apply_eq]
    exact ((A k).row_le_opNorm i).trans (h k)
  intro k' _ hk
  simp only [blockDiagonal'_apply_ne _ _ _ hk.symm, norm_zero, sum_const_zero]

end Basic

theorem opNorm_kronecker_le [NonUnitalSeminormedRing R]
    (A : Matrix m n R) (B : Matrix p q R) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (opNorm_le_iff (by positivity)).mpr fun i =>
    le_trans ?_ (mul_le_mul (A.row_le_opNorm i.1) (B.row_le_opNorm i.2)
      (sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => norm_mul_le _ _

namespace Norms.Operator

/-- Help instance search match the uniform space underlying the operator norm. -/
scoped instance opCompleteSpace [SeminormedAddCommGroup R] [CompleteSpace R] :
    @CompleteSpace (Matrix m n R) Matrix.linftyOpSeminormedAddCommGroup.toUniformSpace :=
  (inferInstance : CompleteSpace (m → n → R))

end Norms.Operator

section Analytic

variable {K E : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup E] [NormedSpace K E] {x : E}

theorem analyticAt_op_iff [NormedAddCommGroup R] [NormedSpace K R] {f : E → Matrix m n R} :
    AnalyticAt K f x ↔ ∀ i j, AnalyticAt K (fun z => f z i j) x := by
  have ha : AnalyticAt K f x ↔ AnalyticAt K (fun z i j => f z i j) x := by
    let e : Matrix m n R ≃L[K] (m → n → R) := ContinuousLinearEquiv.refl K _
    constructor
    · exact fun h => (e.analyticAt _).comp h
    · exact fun h => (e.symm.analyticAt _).comp (f := fun z i j => f z i j) h
  rw [ha, analyticAt_pi_iff (f := fun i z j => f z i j)]
  exact forall_congr' fun i => analyticAt_pi_iff (f := fun j z => f z i j)

theorem AnalyticAt.op_apply [NormedAddCommGroup R] [NormedSpace K R]
    {f : E → Matrix m n R} (h : AnalyticAt K f x) (i j) :
    AnalyticAt K (fun z => f z i j) x :=
  analyticAt_op_iff.mp h i j

theorem AnalyticAt.op_mul [NormedRing R] [NormedAlgebra K R]
    {f : E → Matrix m n R} {g : E → Matrix n p R}
    (h : AnalyticAt K f x) (k : AnalyticAt K g x) :
    AnalyticAt K (fun z => f z * g z) x :=
  analyticAt_op_iff.mpr fun i j =>
    Finset.analyticAt_fun_sum _ fun t _ => (Matrix.AnalyticAt.op_apply h i t).fun_mul (Matrix.AnalyticAt.op_apply k t j)

theorem AnalyticAt.op_inv [NormedCommRing R] [NormedAlgebra K R] [CompleteSpace R]
    [DecidableEq m] {f : E → Matrix m m R} (h : AnalyticAt K f x) (k : IsUnit (f x)) :
    AnalyticAt K (fun z => (f z)⁻¹) x := by
  simp only [nonsing_inv_eq_ringInverse]
  exact (analyticAt_inverse k.unit).comp (f := f) (x := x) h

end Analytic
end Matrix

namespace OAI.NumberTheory.Transcendence.MatrixApprox

variable {m n R : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup R]
  {A : Matrix m n R} {c : ℝ}

theorem MatSmall.of_op (h : ‖A‖ ≤ Real.exp c) : MatSmall c A :=
  fun i j => (A.entry_le_opNorm i j).trans h

theorem MatSmall.op (h : MatSmall c A) :
    ‖A‖ ≤ Fintype.card n * Real.exp c :=
  Matrix.opNorm_le_card (Real.exp_pos c).le h

end OAI.NumberTheory.Transcendence.MatrixApprox

namespace AnalyticAt
alias op_apply := Matrix.AnalyticAt.op_apply
alias op_mul := Matrix.AnalyticAt.op_mul
alias op_inv := Matrix.AnalyticAt.op_inv
end AnalyticAt

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.ProdSwap
section

/-!
# Swapping registers of matrices
-/

section

open scoped Kronecker

variable {m n k p q r R : Type*}

namespace Matrix

/-- Exchange two registers for a matrix. -/
def prodSwap (A : Matrix (m × p) (n × q) R) :
    Matrix (p × m) (q × n) R :=
  A.submatrix Prod.swap Prod.swap

variable (A B : Matrix (m × p) (n × q) R)

@[simp] theorem prodSwap_apply (i j) :
    A.prodSwap i j = A i.swap j.swap := rfl

@[simp] theorem prodSwap_prodSwap : A.prodSwap.prodSwap = A := rfl

theorem prodSwap_injective :
    Function.Injective (prodSwap (m := m) (n := n) (p := p) (q := q) (R := R)) :=
  Function.LeftInverse.injective (g := prodSwap) prodSwap_prodSwap

theorem prodSwap_zero [Zero R] :
    (0 : Matrix (m × p) (n × q) R).prodSwap = 0 := rfl

theorem prodSwap_add [Add R] :
    (A + B).prodSwap = A.prodSwap + B.prodSwap := rfl

theorem prodSwap_sub [Sub R] :
    (A - B).prodSwap = A.prodSwap - B.prodSwap := rfl

theorem prodSwap_smul {S : Type*} [SMul S R] (x : S) :
    (x • A).prodSwap = x • A.prodSwap := rfl

theorem prodSwap_sum {ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → Matrix (m × p) (n × q) R) :
    (∑ i ∈ s, f i).prodSwap = ∑ i ∈ s, (f i).prodSwap := by
  ext
  simp only [prodSwap_apply, Matrix.sum_apply]

theorem prodSwap_mul [Fintype n] [Fintype q] [AddCommMonoid R] [Mul R]
    (C : Matrix (n × q) (k × r) R) :
    (A * C).prodSwap = A.prodSwap * C.prodSwap :=
  (submatrix_mul_equiv A C _ (Equiv.prodComm ..) _).symm

theorem prodSwap_one [DecidableEq m] [DecidableEq p] [Zero R] [One R] :
    (1 : Matrix (m × p) (m × p) R).prodSwap = 1 := by
  ext
  simp [Matrix.one_apply]

theorem prodSwap_kron [CommMonoid R] (a : Matrix m n R) (b : Matrix p q R) :
    (a ⊗ₖ b).prodSwap = b ⊗ₖ a :=
  Matrix.ext fun _ _ => mul_comm _ _

variable [Semiring R]

theorem prodBlock_one_kron [DecidableEq m] (b : Matrix p q R) (i j : m) :
    ((1 : Matrix m m R) ⊗ₖ b).prodBlock i j = if i = j then b else 0 := by
  rw [prodBlock_kronecker, Matrix.one_apply]
  split <;> simp

theorem prodBlock_mul_one_kron [Fintype n] [Fintype q] [DecidableEq n]
    (b : Matrix q r R) (i : m) (j : n) :
    (A * ((1 : Matrix n n R) ⊗ₖ b)).prodBlock i j = A.prodBlock i j * b := by
  rw [prodBlock_mul, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [prodBlock_one_kron]
  · intro _ _ h
    rw [prodBlock_one_kron, ite_eq_right h, Matrix.mul_zero]

theorem prodBlock_one_kron_mul [Fintype m] [Fintype p] [DecidableEq m]
    (b : Matrix r p R) (i : m) (j : n) :
    (((1 : Matrix m m R) ⊗ₖ b) * A).prodBlock i j = b * A.prodBlock i j := by
  rw [prodBlock_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [prodBlock_one_kron]
  · intro _ _ h
    rw [prodBlock_one_kron, ite_eq_right h.symm, Matrix.zero_mul]

theorem sum_kron_prodBlock [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    ∑ i, ∑ j, single i j 1 ⊗ₖ A.prodBlock i j = A := by
  ext
  simp [Matrix.sum_apply, single_apply, ite_mul, ite_and, Finset.sum_ite_irrel]

end Matrix

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (log)
variable [NormedField R] {A B : Matrix (m × p) (n × q) R} {a b : ℝ}

theorem Near.prodSwap [Fintype n] [Fintype q] (h : Near a b A B) :
    Near a b A.prodSwap B.prodSwap :=
  h.submatrix _ _

namespace MatSmall

theorem prodSwap (h : MatSmall a A) : MatSmall a A.prodSwap :=
  h.submatrix _ _

theorem prodSwap_iff : MatSmall a A.prodSwap ↔ MatSmall a A :=
  ⟨fun h => h.prodSwap, prodSwap⟩

theorem prodBlock (h : MatSmall a A) (i j) : MatSmall a (A.prodBlock i j) :=
  h.submatrix _ _

theorem prodBlock_iff : MatSmall a A ↔ ∀ i j, MatSmall a (A.prodBlock i j) :=
  ⟨prodBlock, fun h i j => h i.1 j.1 i.2 j.2⟩

theorem mul_one_kron [Fintype n] [Fintype q] [DecidableEq n]
    {c : Matrix q r R} (h : MatSmall a A) (hc : MatSmall b c) :
    MatSmall (a+b + log (Fintype.card q)) (A * ((1 : Matrix n n R) ⊗ₖ c)) := by
  refine prodBlock_iff.mpr fun i j => ?_
  rw [prodBlock_mul_one_kron]
  exact (h.prodBlock i j).mul hc

theorem one_kron_mul [Fintype m] [Fintype p] [DecidableEq m]
    {c : Matrix r p R} (hc : MatSmall b c) (h : MatSmall a A) :
    MatSmall (b+a + log (Fintype.card p)) (((1 : Matrix m m R) ⊗ₖ c) * A) := by
  refine prodBlock_iff.mpr fun i j => ?_
  rw [prodBlock_one_kron_mul]
  exact hc.mul (h.prodBlock i j)

theorem mul_kron_one [Fintype n] [Fintype q] [DecidableEq q]
    {c : Matrix n k R} (h : MatSmall a A) (hc : MatSmall b c) :
    MatSmall (a+b + log (Fintype.card n)) (A * (c ⊗ₖ (1 : Matrix q q R))) := by
  rw [← prodSwap_iff, prodSwap_mul, prodSwap_kron]
  exact h.prodSwap.mul_one_kron hc

theorem kron_one_mul [Fintype m] [Fintype p] [DecidableEq p]
    {c : Matrix k m R} (hc : MatSmall b c) (h : MatSmall a A) :
    MatSmall (b+a + log (Fintype.card m)) ((c ⊗ₖ (1 : Matrix p p R)) * A) := by
  rw [← prodSwap_iff, prodSwap_mul, prodSwap_kron]
  exact hc.one_kron_mul h.prodSwap

end MatSmall
end OAI.NumberTheory.Transcendence.MatrixApprox

end
end

-- OAI.NumberTheory.Transcendence.Shared.InHull
section

/-!
# Mass-bounded complex linear combinations

Used especially for path sums in continuation lemmas, where it is helpful
to retain control of coefficients while taking sums and products.
-/

section

namespace OAI.NumberTheory.Transcendence
variable {E F G : Type*}

section
variable [AddCommGroup E] [Module ℂ E]

/-- A combination from `S` with sum of coefficient norms at most the given cost. -/
inductive InHull (S : Set E) : ℝ → E → Prop where
| zero : InHull S 0 0
| atom {x : E} (hx : x ∈ S) (a : ℂ) : InHull S ‖a‖ (a • x)
| add {x y : E} {s t : ℝ} :
    InHull S s x → InHull S t y → InHull S (s+t) (x+y)
| mono {x : E} {s t : ℝ} :
    InHull S s x → s ≤ t → InHull S t x

namespace InHull
variable {S S' : Set E} {s t : ℝ} {x : E}

theorem of_mem (hx : x ∈ S) : InHull S 1 x := by simpa using atom hx 1

theorem nonneg (h : InHull S s x) : 0 ≤ s := by
  induction h with
  | zero => exact le_rfl
  | atom => exact norm_nonneg _
  | add _ _ ih jh => exact add_nonneg ih jh
  | mono _ le ih => exact ih.trans le

theorem widen (h : InHull S s x) (hS : S ⊆ S') : InHull S' s x := by
  induction h with
  | zero => exact zero
  | atom hx a => exact atom (hS hx) a
  | add _ _ ih jh => exact ih.add jh
  | mono _ le ih => exact ih.mono le

theorem smul (h : InHull S s x) (a : ℂ) : InHull S (‖a‖ * s) (a • x) := by
  induction h with
  | zero => rw [mul_zero, smul_zero]; exact zero
  | atom hx b => rw [← norm_mul, smul_smul]; exact atom hx _
  | add _ _ ih jh => rw [mul_add, smul_add]; exact ih.add jh
  | mono _ le ih => exact ih.mono (mul_le_mul_of_nonneg_left le (norm_nonneg _))

theorem neg (h : InHull S s x) : InHull S s (-x) := by simpa using h.smul (-1)

theorem smul_real [SMul ℝ E] [IsScalarTower ℝ ℂ E]
    (h : InHull S s x) (ht : 0 ≤ t) : InHull S (t * s) (t • x) := by
  rw [← IsScalarTower.algebraMap_smul ℂ t x]
  have := h.smul (t : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg ht] at this
  exact this

theorem convex [SMul ℝ E] [IsScalarTower ℝ ℂ E] (S : Set E) (s : ℝ) :
    Convex ℝ {x | InHull S s x} := by
  intro x hx y hy a b ha hb hab
  have := (smul_real hx ha).add (smul_real hy hb)
  rw [← add_mul, hab, one_mul] at this
  exact this

theorem sum {ι : Type*} {w : Finset ι} {r : ι → ℝ} {f : ι → E}
    (h : ∀ i ∈ w, InHull S (r i) (f i)) :
    InHull S (∑ i ∈ w, r i) (∑ i ∈ w, f i) := by
  classical
  induction w using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | insert i w hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mem_span (h : InHull S s x) : x ∈ Submodule.span ℂ S := by
  induction h with
  | zero => exact Submodule.zero_mem _
  | atom hx a => exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
  | add _ _ ih jh => exact Submodule.add_mem _ ih jh
  | mono _ _ ih => exact ih

variable [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]
  {T : Set F} {U : Set G}

theorem map_mul (h : InHull S s x) (f : E →ₗ[ℂ] F) (ht : 0 ≤ t)
    (hf : ∀ z ∈ S, InHull T t (f z)) :
    InHull T (s * t) (f x) := by
  induction h with
  | zero => rw [zero_mul, map_zero]; exact zero
  | atom hx a => rw [map_smul]; exact (hf _ hx).smul _
  | add _ _ ih jh => rw [map_add, add_mul]; exact ih.add jh
  | mono _ le ih => exact ih.mono (mul_le_mul_of_nonneg_right le ht)

theorem map (h : InHull S s x) (f : E →ₗ[ℂ] F)
    (hf : ∀ z ∈ S, f z ∈ T) : InHull T s (f x) := by
  simpa only [mul_one] using h.map_mul f zero_le_one (fun z hz => of_mem (hf z hz))

theorem map₂ {y : F} (h : InHull S s x) (k : InHull T t y) (f : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hf : ∀ z ∈ S, ∀ w ∈ T, f z w ∈ U) : InHull U (s * t) (f x y) :=
  h.map_mul (f.flip y) k.nonneg (fun z hz => k.map (f z) (hf z hz))

/-- Extraction when the atoms are enumerated by a fixed finite type. -/
theorem coefficients {ι : Type*} [Fintype ι] (h : InHull S s x)
    (v : ι → E) (hv : S ⊆ Set.range v) :
    ∃ c : ι → ℂ, ∑ i, ‖c i‖ ≤ s ∧ ∑ i, c i • v i = x := by
  classical
  induction h with
  | zero => exact ⟨fun _ => 0, by simp, by simp⟩
  | atom hx a =>
    obtain ⟨i, rfl⟩ := hv hx
    exact ⟨fun j => if j = i then a else 0, by simp [apply_ite], by simp [ite_smul]⟩
  | add _ _ ih jh =>
    obtain ⟨c, hc, he⟩ := ih
    obtain ⟨d, hd, hf⟩ := jh
    refine ⟨fun i => c i + d i, ?_, by simp only [add_smul, Finset.sum_add_distrib, he, hf]⟩
    exact (Finset.sum_le_sum fun i _ => norm_add_le (c i) (d i)).trans
      (by rw [Finset.sum_add_distrib]; exact add_le_add hc hd)
  | mono _ le ih =>
    obtain ⟨c, hc, he⟩ := ih
    exact ⟨c, hc.trans le, he⟩

end InHull
end

theorem InHull.norm_le [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} {s t : ℝ} {x : E} (h : InHull S s x) (ht : 0 ≤ t)
    (hS : ∀ z ∈ S, ‖z‖ ≤ t) : ‖x‖ ≤ s * t := by
  induction h with
  | zero => simp
  | atom hx a =>
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hS _ hx) (norm_nonneg _)
  | add _ _ ih jh =>
    rw [add_mul]
    exact (norm_add_le ..).trans (add_le_add ih jh)
  | mono _ le ih => exact ih.trans (mul_le_mul_of_nonneg_right le ht)

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Shared.HullApprox
section

/-!
# Approximate combinations

For tracking bounded expansions and their error with a common precision budget.
-/

section
namespace OAI.NumberTheory.Transcendence

open Real (exp log)

variable {E F G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

/-- Norm-bounded and approximable by a combination, with precision
relative to the bound. Natural logarithmic conventions. -/
def HullApprox (S : Set E) (h p : ℝ) (x : E) : Prop :=
  ‖x‖ ≤ exp h ∧ ∃ y, InHull S (exp h) y ∧ ‖y‖ ≤ exp h ∧ ‖x - y‖ ≤ exp (h - p)

namespace HullApprox
variable {S : Set E} {h p : ℝ} {x : E}

theorem norm_le (hx : HullApprox S h p x) : ‖x‖ ≤ exp h := hx.1

theorem mono (hx : HullApprox S h p x) {g q : ℝ} (hg : h ≤ g) (hq : q ≤ p) :
    HullApprox S g q x := by
  obtain ⟨hn, y, hy, hb, he⟩ := hx
  have hg' := Real.exp_le_exp.mpr hg
  exact ⟨hn.trans hg', y, hy.mono hg', hb.trans hg',
    he.trans (Real.exp_le_exp.mpr (sub_le_sub hg hq))⟩

theorem weaken (hx : HullApprox S h p x) {g : ℝ} (hg : h ≤ g) : HullApprox S g p x :=
  hx.mono hg le_rfl

theorem widen (hx : HullApprox S h p x) {T : Set E} (hst : S ⊆ T) :
    HullApprox T h p x := by
  obtain ⟨hn, y, hy, hb, he⟩ := hx
  exact ⟨hn, y, hy.widen hst, hb, he⟩

theorem of_hull (hx : InHull S (exp h) x) (hb : ‖x‖ ≤ exp h) :
    HullApprox S h p x :=
  ⟨hb, x, hx, hb, by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le⟩

theorem zero : HullApprox S h p 0 :=
  of_hull (.mono .zero (Real.exp_pos _).le) (by rw [norm_zero]; exact (Real.exp_pos _).le)

theorem of_mem (hx : x ∈ S) (hh : 0 ≤ h) (hb : ‖x‖ ≤ exp h) :
    HullApprox S h p x :=
  of_hull ((InHull.of_mem hx).mono (Real.one_le_exp_iff.mpr hh)) hb

theorem sum_smul {ι : Type*} {s : Finset ι} {g : ι → ℝ} {f : ι → E} {c : ι → ℂ}
    (hf : ∀ i ∈ s, HullApprox S (g i) p (f i))
    (hc : ∑ i ∈ s, ‖c i‖ * exp (g i) ≤ exp h) :
    HullApprox S h p (∑ i ∈ s, c i • f i) := by
  choose! y hy hyb hye using fun i hi => (hf i hi).2
  have bd (z : ι → E) (b : ι → ℝ) (hz : ∀ i ∈ s, ‖z i‖ ≤ b i) :
      ‖∑ i ∈ s, c i • z i‖ ≤ ∑ i ∈ s, ‖c i‖ * b i := by
    exact norm_sum_le_of_le s fun i hi =>
      (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left (hz i hi) (norm_nonneg _))
  refine ⟨(bd _ _ fun i hi => (hf i hi).1).trans hc, ∑ i ∈ s, c i • y i,
    (InHull.sum fun i hi => (hy i hi).smul _).mono hc, (bd _ _ hyb).trans hc, ?_⟩
  simp only [← Finset.sum_sub_distrib, ← smul_sub]
  refine (bd _ _ hye).trans ?_
  simp only [sub_eq_add_neg, Real.exp_add, ← mul_assoc, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le

theorem smul (hx : HullApprox S h p x) {a : ℂ} {g : ℝ} (ha : ‖a‖ ≤ exp g) :
    HullApprox S (g + h) p (a • x) := by
  have hd : ∑ _ : Unit, ‖a‖ * exp h ≤ exp (g + h) := by
    rw [Real.exp_add]
    simpa using mul_le_mul_of_nonneg_right ha (Real.exp_pos h).le
  simpa using sum_smul (fun (_ : Unit) _ => hx) hd

theorem sum {ι : Type*} {s : Finset ι} {f : ι → E}
    (hf : ∀ i ∈ s, HullApprox S h p (f i)) :
    HullApprox S (h + log s.card) p (∑ i ∈ s, f i) := by
  have hd : ∑ _ ∈ s, ‖(1 : ℂ)‖ * exp h ≤ exp (h + log s.card) := by
    rw [Real.exp_add, mul_comm (exp h)]
    simpa using mul_le_mul_of_nonneg_right (Real.le_exp_log s.card) (Real.exp_pos h).le
  simpa using sum_smul hf hd

theorem convex [SMul ℝ E] [IsScalarTower ℝ ℂ E] (S : Set E) (h p : ℝ) :
    Convex ℝ {x | HullApprox S h p x} := by
  intro x hx y hy a b ha hb hab
  have hz : ∀ i ∈ Finset.univ, HullApprox S h p (cond i x y) := by
    rintro (_|_) <;> intro <;> assumption
  have hd : ∑ i, ‖cond i (a : ℂ) (b : ℂ)‖ * exp h ≤ exp h := by
    rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ← add_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hab, one_mul]
  have := sum_smul hz hd
  rw [Fintype.sum_bool] at this
  rw [← IsScalarTower.algebraMap_smul ℂ a x, ← IsScalarTower.algebraMap_smul ℂ b y]
  exact this

variable [SeminormedAddCommGroup F] [NormedSpace ℂ F] [SeminormedAddCommGroup G]
  [NormedSpace ℂ G] {T : Set F} {U : Set G}

theorem map (hx : HullApprox S h p x) (f : E →ₗ[ℂ] F)
    (hle : ∀ z, ‖f z‖ ≤ ‖z‖) (hf : ∀ z ∈ S, f z ∈ T) :
    HullApprox T h p (f x) := by
  obtain ⟨hn, y, hy, hb, he⟩ := hx
  exact ⟨(hle _).trans hn, _, hy.map f hf, (hle _).trans hb,
    by rw [← map_sub]; exact (hle _).trans he⟩

theorem map₂ (hx : HullApprox S h p x) {g : ℝ} {y : F}
    (hy : HullApprox T g p y) (f : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hle : ∀ z w, ‖f z w‖ ≤ ‖z‖ * ‖w‖)
    (hf : ∀ z ∈ S, ∀ w ∈ T, f z w ∈ U) :
    HullApprox U (h + g + 1) p (f x y) := by
  obtain ⟨hn, a, ha, ha', he⟩ := hx
  obtain ⟨hm, b, hb, hb', hd⟩ := hy
  have hle' := Real.exp_le_exp.mpr (le_add_of_nonneg_right (a := h + g) zero_le_one)
  have bound {z w r t} (hz : ‖z‖ ≤ exp r) (hw : ‖w‖ ≤ exp t) :
      ‖f z w‖ ≤ exp (r + t) := by
    rw [Real.exp_add]
    exact (hle ..).trans (mul_le_mul hz hw (norm_nonneg _) (Real.exp_pos _).le)
  refine ⟨(bound hn hm).trans hle', _, (ha.map₂ hb f hf).mono
    (by rw [← Real.exp_add]; exact hle'), (bound ha' hb').trans hle', ?_⟩
  rw [← sub_add_sub_cancel (f x y) (f x b), ← map_sub, ← LinearMap.sub_apply, ← map_sub]
  refine (norm_add_le ..).trans ((add_le_add (bound hn hd) (bound he hb')).trans ?_)
  rw [← add_sub_assoc, sub_add_eq_add_sub, add_sub_right_comm _ 1, Real.exp_add _ 1]
  simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp 1) (Real.exp_pos (h + g - p)).le

end HullApprox
end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Shared.BlockHull
section

/-!
# Approximate combinations, blockwise

Tracking approximate expansions on a state space when an extra register
is present. Blocks are operators on the state space.
-/

section

namespace OAI.NumberTheory.Transcendence

open Real (exp log)
open Matrix
open scoped Matrix.Norms.Operator Kronecker

variable {m n k X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

def BlockHull (S : Set (Matrix X Y ℂ)) (h p : ℝ)
    (A : Matrix (m × X) (n × Y) ℂ) : Prop :=
  ∀ i j, HullApprox S h p (A.prodBlock i j)

namespace BlockHull
variable {S : Set (Matrix X Y ℂ)} {A : Matrix (m × X) (n × Y) ℂ}
  {h p : ℝ}

theorem mono (ha : BlockHull S h p A) {g q : ℝ}
    (hg : h ≤ g) (hq : q ≤ p) : BlockHull S g q A :=
  fun i j => (ha i j).mono hg hq

theorem weaken (ha : BlockHull S h p A) {g : ℝ}
    (hg : h ≤ g) : BlockHull S g p A :=
  ha.mono hg le_rfl

theorem widen (ha : BlockHull S h p A) {S' : Set (Matrix X Y ℂ)}
    (hle : S ⊆ S') : BlockHull S' h p A :=
  fun i j => (ha i j).widen hle

theorem zero : BlockHull S h p (0 : Matrix (m × X) (n × Y) ℂ) :=
  fun _ _ => HullApprox.zero

theorem kron_of_small {a : Matrix m n ℂ} {b : Matrix X Y ℂ} {g : ℝ}
    (ha : MatrixApprox.MatSmall h a)
    (hb : HullApprox S g p b) :
    BlockHull S (h + g) p (a ⊗ₖ b) := by
  intro i j
  rw [prodBlock_kronecker]
  exact hb.smul (ha i j)

theorem kron [Fintype m] [Fintype n] {a : Matrix m n ℂ}
    {b : Matrix X Y ℂ} {g : ℝ}
    (ha : ‖a‖ ≤ exp h)
    (hb : HullApprox S g p b) :
    BlockHull S (h + g) p (a ⊗ₖ b) :=
  kron_of_small (.of_op ha) hb

theorem one [DecidableEq m] [DecidableEq X] {S : Set (Matrix X X ℂ)}
    (hS : 1 ∈ S) : BlockHull S 0 p (1 : Matrix (m × X) (m × X) ℂ) := by
  intro i j
  rw [prodBlock_one]
  split
  · exact .of_mem hS le_rfl (by rw [Real.exp_zero]; exact opNorm_one_le)
  · exact .zero

variable [Fintype n]

theorem mul (ha : BlockHull S h p A) {T : Set (Matrix Y Z ℂ)}
    {U : Set (Matrix X Z ℂ)} {B : Matrix (n × Y) (k × Z) ℂ} {g : ℝ}
    (hb : BlockHull T g p B)
    (hle : ∀ a ∈ S, ∀ b ∈ T, a * b ∈ U) :
    BlockHull U (h + g + 1 + log (Fintype.card n)) p (A * B) := by
  intro i j
  rw [prodBlock_mul, ← Finset.card_univ]
  apply HullApprox.sum
  intro t _
  exact (ha i t).map₂ (hb t j) (mulLinearMap ℂ) linfty_opNorm_mul hle

theorem right [DecidableEq Y] (ha : BlockHull S h p A)
    {b : Matrix n k ℂ} {g : ℝ} (hb : MatrixApprox.MatSmall g b) :
    BlockHull S (g + h + log (Fintype.card n)) p (A * (b ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  intro i j
  rw [prodBlock_mul, ← Finset.card_univ]
  apply HullApprox.sum
  intro t _
  rw [prodBlock_kronecker, Matrix.mul_smul, Matrix.mul_one]
  exact (ha i t).smul (hb t j)

omit [Fintype n] in
theorem left [DecidableEq X] [Fintype m] [Fintype k]
    (ha : BlockHull S h p A)
    {b : Matrix k m ℂ} {g : ℝ} (hb : ‖b‖ ≤ exp g) :
    BlockHull S (g + h) p ((b ⊗ₖ (1 : Matrix X X ℂ)) * A) := by
  intro i j
  rw [prodBlock_mul]
  simp only [prodBlock_kronecker, Matrix.smul_mul, Matrix.one_mul]
  refine HullApprox.sum_smul (fun t _ => ha t j) ?_
  rw [Real.exp_add, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((b.row_le_opNorm i).trans hb) (Real.exp_nonneg _)

variable [Fintype m]

private theorem bound
    (hb : ∀ i j, ‖A.prodBlock i j‖ ≤ exp h) :
    ‖A‖ ≤ exp (h + log (Fintype.card n)) := by
  rw [Real.exp_add, mul_comm]
  exact (opNorm_le_card_block (Real.exp_nonneg _) hb).trans
    (mul_le_mul_of_nonneg_right (Real.le_exp_log _) (Real.exp_nonneg _))

theorem norm_le (ha : BlockHull S h p A) :
    ‖A‖ ≤ exp (h + log (Fintype.card n)) :=
  bound fun i j => (ha i j).1

theorem approx (ha : BlockHull S h p A) :
    ∃ B : Matrix (m × X) (n × Y) ℂ,
      (∀ i j, InHull S (exp h) (B.prodBlock i j)) ∧
      ‖B‖ ≤ exp (h + log (Fintype.card n)) ∧
      ‖A - B‖ ≤ exp (h + log (Fintype.card n) - p) := by
  choose b hb hn he using fun i j => (ha i j).2
  refine ⟨comp m n X Y ℂ (Matrix.of b), hb, bound hn, ?_⟩
  rw [add_sub_right_comm]
  exact bound he

theorem extract {ι : Type*} [Fintype ι]
    (ha : BlockHull S h p A) (v : ι → Matrix X Y ℂ)
    (hv : S ⊆ Set.range v) :
    ∃ c : ι → Matrix m n ℂ,
      (∀ a, MatrixApprox.MatSmall h (c a)) ∧
      ‖∑ a, c a ⊗ₖ v a‖ ≤ exp (h + log (Fintype.card n)) ∧
      ‖A - ∑ a, c a ⊗ₖ v a‖ ≤ exp (h + log (Fintype.card n) - p) := by
  obtain ⟨B, hb, hB⟩ := ha.approx
  choose d hd he using fun i j => (hb i j).coefficients v hv
  let c (a) := Matrix.of (fun i j => d i j a)
  have eqn : ∑ a, c a ⊗ₖ v a = B := by
    refine prodBlock_ext fun i j => ?_
    simp only [prodBlock_sum, prodBlock_kronecker]
    exact he i j
  exact ⟨c, fun a i j => (Finset.single_le_sum
    (fun k _ => norm_nonneg (d i j k)) (Finset.mem_univ a)).trans (hd i j), eqn.symm ▸ hB⟩

end BlockHull
end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Shared.HullCauchy
section

/-!
# Hull costs of Taylor coefficients

Approximate combinations are convex predicates, hence well-behaved under Cauchy averaging.
-/

section
namespace OAI.NumberTheory.Transcendence

open Real (exp)
open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] {r : ℝ} {z : ℂ} {f : ℂ → E}

theorem circleAverage_mem_closure [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set E} (hs : Convex ℝ s) (hr : 0 ≤ r)
    (hf : ContinuousOn f (sphere z r)) (hm : ∀ w ∈ sphere z r, f w ∈ s) :
    Real.circleAverage f z r ∈ closure s := by
  rw [Real.circleAverage_eq_intervalAverage]
  apply hs.set_average_mem_closure
  · rw [Set.uIoc_of_le Real.two_pi_pos.le, Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  · rw [Set.uIoc_of_le Real.two_pi_pos.le, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  · exact .of_forall fun θ => hm _ (circleMap_mem_sphere _ hr θ)
  · rw [Set.uIoc_of_le Real.two_pi_pos.le]
    exact (hf.circleIntegrable hr).1

variable [NormedSpace ℂ E]
  {S : Set E} {h p : ℝ}

theorem HullApprox.of_mem_closure {x : E}
    (hx : x ∈ closure {z | HullApprox S h p z}) {h' : ℝ} (hh : h < h') :
    HullApprox S h' p x := by
  have hb := Real.exp_lt_exp.mpr hh
  have he := Real.exp_lt_exp.mpr (sub_lt_sub_right hh p)
  obtain ⟨z, ⟨hz, y, hy, hy', herr⟩, hdist⟩ := Metric.mem_closure_iff.mp hx _
    (lt_min (sub_pos.mpr hb) (sub_pos.mpr he))
  rw [dist_eq_norm, lt_min_iff, lt_sub_iff_add_lt, lt_sub_iff_add_lt] at hdist
  exact ⟨by
    rw [← sub_add_cancel x z]
    exact (norm_add_le ..).trans ((add_le_add le_rfl hz).trans hdist.1.le),
    y, hy.mono hb.le, hy'.trans hb.le, by
      rw [← sub_add_sub_cancel x z y]
      exact (norm_add_le ..).trans ((add_le_add le_rfl herr).trans hdist.2.le)⟩

variable [CompleteSpace E]

theorem iteratedDeriv_coeff_eq_circleAverage (hr : 0 < r) (n : ℕ)
    (hf : DiffContOnCl ℂ f (ball z r)) :
    (n.factorial : ℂ)⁻¹ • iteratedDeriv n f z =
      Real.circleAverage (fun w => ((w-z)^n)⁻¹ • f w) z r := by
  rw [Real.circleAverage_eq_circleIntegral hr.ne']
  have hh := hf.circleIntegral_one_div_sub_center_pow_smul hr n
  simp only [one_div, pow_succ, mul_inv_rev] at hh
  simp only [smul_smul]
  rw [hh, smul_smul, div_eq_mul_inv, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]

/-- If circle values have bounded expansions, so do Taylor coefficients
(after paying a Cauchy factor). -/
theorem hullApprox_iteratedDeriv (n : ℕ) {k : ℝ} (hr : exp (-k) ≤ r)
    (hf : DiffContOnCl ℂ f (ball z r))
    (hb : ∀ w ∈ sphere z r, HullApprox S h p (f w)) :
    HullApprox S (n * k + h + 1) p ((n.factorial : ℂ)⁻¹ • iteratedDeriv n f z) := by
  have hr' := (Real.exp_pos _).trans_le hr
  have hw {w} (h : w ∈ sphere z r) : ‖w - z‖ = r := by
    rw [← dist_eq_norm]; exact h
  rw [iteratedDeriv_coeff_eq_circleAverage hr' _ hf]
  refine HullApprox.of_mem_closure ?_ (lt_add_of_pos_right _ zero_lt_one)
  refine circleAverage_mem_closure (HullApprox.convex S _ _) hr'.le ?_ ?_
  · exact ContinuousOn.smul
      (((continuousOn_id.sub continuousOn_const).pow n).inv₀ fun _ h =>
        pow_ne_zero _ (norm_pos_iff.mp (hr'.trans_eq (hw h).symm)))
      (hf.continuousOn_ball.mono sphere_subset_closedBall)
  · intro w hm
    refine (hb w hm).smul ?_
    rw [norm_inv, norm_pow, hw hm, ← inv_pow, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (inv_nonneg.mpr hr'.le) ?_ n
    simpa only [Real.exp_neg, inv_inv] using inv_anti₀ (Real.exp_pos _) hr

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Shared.PowBound
section

/-!
# Tracking polynomial growth

Similar to `ExpBound` but for absorbing costs into a polynomial in
the scale. Also works if the scale is bounded.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Filter

variable {α : Type*}

/-- Absolute value is bounded by a polynomial in a scale. -/
def PowBound (f B : α → ℝ) : Prop :=
  ∃ n : ℕ, ∀ x, |f x| ≤ (max 2 |B x|)^n

namespace PowBound

variable {B f g : α → ℝ}

lemma eventual (hf : PowBound f B) :
    ∀ᶠ n : ℕ in atTop, ∀ x, |f x| ≤ (max 2 |B x|)^n := by
  obtain ⟨n,h⟩ := hf
  filter_upwards [eventually_ge_atTop n] with n' hn x
  exact (h x).trans (pow_le_pow_right₀ (le_max_of_le_left one_le_two) hn)

lemma bound (hf : PowBound f B) :
    ∀ᶠ n : ℕ in atTop, ∀ x, 2 ≤ B x → f x ≤ B x ^ n := by
  filter_upwards [hf.eventual] with n h x hx
  have hx' : 0 ≤ B x := zero_le_two.trans hx
  simpa [abs_of_nonneg hx', max_eq_right hx] using (le_abs_self _).trans (h x)

lemma self (B : α → ℝ) : PowBound (B := B) B :=
  ⟨1, fun _ => by simp⟩

lemma arg : PowBound (fun x : ℝ => x) (fun x => x) := self _

lemma const (c : ℝ) : PowBound (B := B) (fun _ => c) := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt |c| one_lt_two
  exact ⟨n, fun _ => h.le.trans (pow_le_pow_left₀ zero_le_two (le_max_left ..) _)⟩

lemma mono (hg : PowBound g B) (h : ∀ x, |f x| ≤ |g x|) : PowBound f B :=
  hg.imp fun _ hn x => (h x).trans (hn x)

lemma of_le (hg : PowBound g B) (h₀ : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) : PowBound f B :=
  hg.mono fun x => by rw [abs_of_nonneg (h₀ x)]; exact (h x).trans (le_abs_self _)

lemma add (hf : PowBound f B) (hg : PowBound g B) :
    PowBound (B := B) (fun x => f x + g x) := by
  obtain ⟨n,h,k⟩ := (hf.eventual.and hg.eventual).exists
  refine ⟨n+1, fun x => (abs_add_le ..).trans ((add_le_add (h x) (k x)).trans ?_)⟩
  rw [← two_mul, pow_succ']
  exact mul_le_mul_of_nonneg_right (le_max_left ..)
    (pow_nonneg (le_max_of_le_left zero_le_two) _)

lemma neg (hf : PowBound f B) : PowBound (B := B) (fun x => -f x) :=
  hf.mono fun x => by simp

lemma sub (hf : PowBound f B) (hg : PowBound g B) :
    PowBound (B := B) (fun x => f x - g x) := by
  simp_rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma mul (hf : PowBound f B) (hg : PowBound g B) :
    PowBound (B := B) (fun x => f x * g x) := by
  obtain ⟨m,h⟩ := hf
  obtain ⟨n,k⟩ := hg
  refine ⟨m+n, fun x => ?_⟩
  rw [abs_mul, pow_add]
  exact mul_le_mul (h x) (k x) (abs_nonneg _) ((abs_nonneg _).trans (h x))

lemma pow (hf : PowBound f B) (m : ℕ) :
    PowBound (B := B) (fun x => f x ^ m) := by
  obtain ⟨n,h⟩ := hf
  refine ⟨n*m, fun x => ?_⟩
  rw [abs_pow, pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (h x) _

lemma abs (hf : PowBound f B) : PowBound (B := B) (fun x => |f x|) :=
  hf.mono fun x => by simp

lemma max (hf : PowBound f B) (hg : PowBound g B) :
    PowBound (B := B) (fun x => max (f x) (g x)) := by
  obtain ⟨n,h,k⟩ := (hf.eventual.and hg.eventual).exists
  refine ⟨n, fun x => ?_⟩
  beta_reduce
  rcases le_total (f x) (g x) with hle | hle
  · rw [max_eq_right hle]; exact k x
  · rw [max_eq_left hle]; exact h x

lemma ceil (hf : PowBound f B) :
    PowBound (B := B) (fun x => ⌈f x⌉₊) :=
  (hf.abs.add (const 1)).of_le (fun _ => Nat.cast_nonneg _) fun _ =>
    (Nat.cast_le.mpr (Nat.ceil_mono (le_abs_self _))).trans (Nat.ceil_lt_add_one (abs_nonneg _)).le

lemma comp {β : Type*} (hf : PowBound f B) (u : β → α) :
    PowBound (fun x => f (u x)) (fun x => B (u x)) :=
  hf.imp fun _ h x => h (u x)

lemma trans (hf : PowBound f g) (hg : PowBound g B) :
    PowBound f B := by
  obtain ⟨n,h⟩ := hf
  exact (((const 2).max hg.abs).pow n).mono
    fun x => (h x).trans (le_abs_self _)

end PowBound

end OAI.NumberTheory.Transcendence

end
end
end
