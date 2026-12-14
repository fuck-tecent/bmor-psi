import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.PowerSeries.Log
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Curves.Paths.TWordsBasis
section

/-!
# Word basis, universal property, filtration and substitution

For finite alphabets, `Series.eval` is the universal property of the finite
truncations. In the infinite length case, homomorphisms taking letters
to the augmentation ideal are automatically filtration-continuous
(since we only have finitely many letters). We deduce an extensionality
lemma and construct substitution.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

variable {α β γ R S T : Type*} {b c d : Bound} {l : List α} {m n : ℕ}

def Word.equiv : Word α n ≃ (Σ i : Fin (n+1), List.Vector α i.val) where
  toFun w := ⟨⟨w.val.length, Nat.lt_succ_iff.mpr w.isLe⟩, w.val, rfl⟩
  invFun
    | ⟨i, v⟩ => ⟨v.val, by rw [v.property]; exact Nat.lt_succ_iff.mp i.isLt⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨_,_⟩, l, h⟩
    cases h
    rfl

instance [Finite α] : Fintype (Word α n) := by
  letI := Fintype.ofFinite α
  exact Fintype.ofEquiv _ Word.equiv.symm

theorem Word.card [Fintype α] :
    Fintype.card (Word α n) =
      ∑ i : Fin (n+1), Fintype.card α ^ i.val := by
  rw [Fintype.card_congr Word.equiv]
  simp

namespace Series

instance [Finite α] [Finite R] : Fintype (TWords R α n) := by
  classical
  letI := Fintype.ofFinite R
  exact Fintype.ofEquiv _ coeffEquiv.symm

theorem card [Finite α] [Fintype R] :
    Fintype.card (TWords R α n) = Fintype.card R ^ Fintype.card (Word α n) := by
  classical
  rw [Fintype.card_congr coeffEquiv, Fintype.card_fun]

section
variable (S) [Semiring S] [AddCommMonoid R] [Module S R]

def coeffEquivₗ : Series R α b ≃ₗ[S] (BWord α b → R) where
  __ := coeffEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coeffEquivₗ_apply (f : Series R α b) : coeffEquivₗ S f = f.coeff := rfl

@[simp] theorem coeffEquivₗ_symm_apply (f : BWord α b → R) :
    (coeffEquivₗ S).symm f = ofFn f := rfl

def coeffₗ (l : List α) : Series R α b →ₗ[S] R where
  toFun f := f l
  map_add' _ _ := add_apply ..
  map_smul' _ _ := smul_apply ..

@[simp] theorem coeffₗ_apply (l : List α) (f : Series R α b) : coeffₗ S l f = f l := rfl

instance [Finite α] [Module.Finite S R] : Module.Finite S (TWords R α n) :=
  Module.Finite.equiv (coeffEquivₗ S).symm

end

theorem W_of_length_gt [Semiring R] (hl : n < l.length) :
    W l = (0 : TWords R α n) := W_long (by simpa using hl)

theorem apply_of_length_gt [Zero R] (f : TWords R α n) (hl : n < l.length) :
    f l = 0 := apply_long _ (by simpa using hl)

section
variable [Semiring R] [Finite α]

/-- Basis of words. -/
def basis (R α : Type*) [Semiring R] [Finite α] (n : ℕ) :
    Module.Basis (Word α n) R (TWords R α n) :=
  Module.Basis.ofEquivFun (coeffEquivₗ R)

instance : Module.Free R (TWords R α n) := Module.Free.of_basis (basis R α n)

@[simp] theorem basis_repr (f : TWords R α n) (w : Word α n) :
    (basis R α n).repr f w = f w := by
  simp [basis, Module.Basis.ofEquivFun_repr_apply]

@[simp] theorem basis_equivFun :
    (basis R α n).equivFun = coeffEquivₗ R := Module.Basis.equivFun_ofEquivFun _

@[simp] theorem basis_apply (w : Word α n) :
    basis R α n w = W w := by
  classical
  apply (basis R α n).ext_elem
  intro q
  rw [Module.Basis.repr_self_apply, basis_repr, W_apply]
  simp [BWord.ext_iff]

theorem sum_W (f : TWords R α n) :
    ∑ w : Word α n, f w • W w = f := by
  simpa using (basis R α n).sum_repr f

theorem induction {P : TWords R α n → Prop}
    (zero : P 0) (add : ∀ f g, P f → P g → P (f+g))
    (smul : ∀ (r : R) f, P f → P (r • f))
    (word : ∀ (l : List α), l.length ≤ n → P (W l))
    (f : TWords R α n) : P f := by
  rw [← sum_W f]
  exact Finset.sum_induction _ _ add zero (fun w _ => smul _ _ (word _ w.isLe))

variable {M : Type*} [AddCommMonoid M] [Module R M]

theorem linear_ext {f g : TWords R α n →ₗ[R] M}
    (h : ∀ (l : List α), l.length ≤ n → f (W l) = g (W l)) : f = g :=
  (basis R α n).ext fun w => by rw [basis_apply]; exact h _ w.isLe

/-- Specify a linear map via the finite word basis. -/
def constr (x : Word α n → M) : TWords R α n →ₗ[R] M :=
  (basis R α n).constr ℕ x

@[simp] theorem constr_W (x : Word α n → M) (hl : l.length ≤ n) :
    (constr x : TWords R α n →ₗ[R] M) (W l) = x ⟨l, hl⟩ := by
  simpa [constr] using (basis R α n).constr_basis ℕ x ⟨l, hl⟩

theorem constr_apply (x : Word α n → M) (f : TWords R α n) :
    constr x f = ∑ w : Word α n, f w • x w := by
  simp [constr]

end

section
variable [CommSemiring R] [Finite α] [Semiring S] [Algebra R S]

theorem alg_ext {f g : TWords R α n →ₐ[R] S}
    (h : ∀ a, f (X a) = g (X a)) : f = g := by
  apply AlgHom.toLinearMap_injective
  refine linear_ext fun l hl => ?_
  clear hl
  change f (W l) = g (W l)
  induction l with
  | nil => simp
  | cons a l ih => rw [W_cons, map_mul, map_mul, h, ih]

variable (x : α → S) (hx : ∀ (l : List α), n < l.length → (l.map x).prod = 0)
include hx

private theorem eval_aux (l : List α) :
    constr (fun w => (w.val.map x).prod) (W l : TWords R α n) = (l.map x).prod := by
  by_cases h : l.length ≤ n
  · rw [constr_W _ h]
  · rw [W_of_length_gt (Nat.lt_of_not_ge h), map_zero, hx _ (Nat.lt_of_not_ge h)]

/-- Universal property of the truncated algebra. -/
def eval : TWords R α n →ₐ[R] S :=
  .ofLinearMap (constr (fun w => (w.val.map x).prod))
    (by rw [← W_nil, eval_aux x hx]; rfl)
    (by
      intro f g
      induction f using Series.induction with
      | zero => simp
      | add _ _ i j => rw [add_mul, map_add, map_add, add_mul, i, j]
      | smul _ _ i => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, i]
      | word l _ =>
        induction g using Series.induction with
        | zero => simp
        | add _ _ i j => rw [mul_add, map_add, map_add, mul_add, i, j]
        | smul _ _ i => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, i]
        | word _ _ => simp only [W_mul_W, eval_aux x hx, List.map_append, List.prod_append])

@[simp] theorem eval_W (l : List α) :
    eval x hx (W l : TWords R α n) = (l.map x).prod := eval_aux x hx l

@[simp] theorem eval_X (a : α) :
    eval x hx (X a : TWords R α n) = x a := by simp [X]

theorem eval_apply (f : TWords R α n) :
    eval x hx f = ∑ w : Word α n, f w • (w.val.map x).prod := constr_apply _ _

end

/-! ## Filtration by word length -/

/-- All terms of length less than n vanish. -/
def OrderGE [Zero R] (f : Series R α b) (n : ℕ) : Prop :=
  ∀ l : List α, l.length < n → f l = 0

section
variable [Zero R] {f : Series R α b}

@[simp] theorem orderGE_zero (f : Series R α b) : f.OrderGE 0 :=
  fun _ h => (Nat.not_lt_zero _ h).elim

theorem OrderGE.mono (hf : f.OrderGE n) (hm : m ≤ n) : f.OrderGE m :=
  fun l hl => hf l (hl.trans_le hm)

@[simp] theorem OrderGE.zero (n : ℕ) : (0 : Series R α b).OrderGE n :=
  fun _ _ => zero_apply _

theorem OrderGE.eq_zero (hf : f.OrderGE n) (h : ¬ b.Allows n) : f = 0 :=
  ext fun l hl => by rw [hf l (lt_of_not_ge (fun hle => h (hl.mono hle))), zero_apply]

@[simp] theorem orderGE_succ_iff (f : TWords R α n) : f.OrderGE (n+1) ↔ f = 0 :=
  ⟨fun h => h.eq_zero (by simp), by rintro rfl; simp⟩

theorem orderGE_one_nil : f.OrderGE 1 ↔ f [] = 0 := by
  simp [OrderGE]

end

@[simp] theorem orderGE_one [CommSemiring R] {f : Series R α b} :
    f.OrderGE 1 ↔ aug f = 0 := orderGE_one_nil

namespace OrderGE

variable {f g : Series R α b}

theorem add [AddZeroClass R] (hf : f.OrderGE n) (hg : g.OrderGE n) :
    (f+g).OrderGE n := fun l hl => by rw [add_apply, hf _ hl, hg _ hl, add_zero]

theorem neg [AddGroup R] (hf : f.OrderGE n) :
    (-f).OrderGE n := fun l hl => by rw [neg_apply, hf _ hl, neg_zero]

theorem sub [AddGroup R] (hf : f.OrderGE n) (hg : g.OrderGE n) :
    (f-g).OrderGE n := fun l hl => by rw [sub_apply, hf _ hl, hg _ hl, sub_zero]

theorem sum [AddCommMonoid R] {ι : Type*} {s : Finset ι} {f : ι → Series R α b}
    (h : ∀ i ∈ s, (f i).OrderGE n) : (∑ i ∈ s, f i).OrderGE n := by
  intro l hl
  rw [sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi _ hl

theorem smul [Zero R] [SMulZeroClass S R] (hf : f.OrderGE n) (s : S) :
    (s • f).OrderGE n := fun l hl => by rw [smul_apply, hf _ hl, smul_zero]

variable [Semiring R]

theorem mul (hf : f.OrderGE m) (hg : g.OrderGE n) :
    (f*g).OrderGE (m+n) := by
  intro l hl
  by_cases h : b.Allows l.length
  · rw [mul_apply _ _ h]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases hm : p.1.length < m
    · rw [hf _ hm, zero_mul]
    · rw [hg _ (by have := split_lengths hp; omega), mul_zero]
  · exact apply_long _ h

theorem mul_right (hf : f.OrderGE n) (g : Series R α b) :
    (f*g).OrderGE n := hf.mul (orderGE_zero _)

theorem mul_left (hg : g.OrderGE n) (f : Series R α b) :
    (f*g).OrderGE n := by simpa using (orderGE_zero f).mul hg

theorem pow (hf : f.OrderGE m) (n : ℕ) : (f^n).OrderGE (m*n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hf

theorem map [Semiring S] (hf : f.OrderGE n) (φ : R →+* S) :
    (map φ f).OrderGE n := fun l hl => by rw [map_apply, hf _ hl, map_zero]

end OrderGE

section
variable [Semiring R]

@[simp] theorem orderGE_W (l : List α) : (W l : Series R α b).OrderGE l.length := by
  classical
  intro q hq
  have : l ≠ q := by rintro rfl; exact lt_irrefl _ hq
  simp [this]

theorem orderGE_X (a : α) : (X a : Series R α b).OrderGE 1 := orderGE_W [a]

end

section
variable [CommSemiring R]

theorem OrderGE.trunc {f : Series R α b} (hf : f.OrderGE n) (h : c ≤ b) :
    (trunc h f).OrderGE n := by
  intro l hl
  by_cases h' : c.Allows l.length
  · rw [trunc_apply _ _ h', hf _ hl]
  · exact apply_long _ h'

theorem trunc_eq_zero (h : Bound.fin n ≤ b) {f : Series R α b} :
    trunc h f = 0 ↔ f.OrderGE (n+1) := by
  constructor
  · intro hf l hl
    have hm : (Bound.fin n).Allows l.length := Nat.lt_succ_iff.mp hl
    rw [← trunc_apply h f hm, hf, zero_apply]
  · intro hf
    exact (hf.trunc h).eq_zero (by simp)

theorem orderGE_pow {f : Series R α b} (hf : aug f = 0) (n : ℕ) :
    (f^n).OrderGE n := by simpa using (orderGE_one.mpr hf).pow n

theorem pow_eq_zero {f : TWords R α n} (hf : aug f = 0) :
    f^(n+1) = 0 := (orderGE_succ_iff _).mp (orderGE_pow hf _)

theorem orderGE_prod {x : β → Series R α b} (hx : ∀ i, aug (x i) = 0) (l : List β) :
    (l.map x).prod.OrderGE l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact (orderGE_one.mpr (hx i)).mul ih

theorem prod_eq_zero {x : β → TWords R α n} (hx : ∀ i, aug (x i) = 0)
    (l : List β) (hl : n < l.length) : (l.map x).prod = 0 :=
  (orderGE_prod hx l).eq_zero (by simpa)

end

/-! ## Splitting off a first letter -/

section
variable [Semiring R] [DecidableEq α]

theorem X_mul_apply_cons (a a' : α) (f : Series R α b)
    (hl : b.Allows (a' :: l).length) :
    (X a * f : Series R α b) (a' :: l) = if a = a' then f l else 0 := by
  have hb : b.Allows 1 := hl.mono (by simp)
  rw [mul_apply _ _ hl, sum_splits_cons, X_apply_nil, zero_mul, zero_add]
  rw [Finset.sum_eq_single_of_mem ([],l) (by simp)]
  · by_cases ha : a = a' <;> simp [ha, hb]
  · rintro ⟨_|_, q⟩ hp hne
    · simp at hp; subst q; contradiction
    · simp

end

section
variable [CommSemiring R]

/-- Remove a first letter. -/
def tail (a : α) : Series R α b →ₗ[R] Series R α b where
  toFun f := of (fun l => f (a :: l))
  map_add' _ _ := by apply Series.ext; intro _ h; simp [h]
  map_smul' _ _ := by apply Series.ext; intro _ h; simp [h]

@[simp] theorem tail_apply (a : α) (f : Series R α b) (l : List α) :
    tail a f l = f (a :: l) := by
  by_cases h : b.Allows l.length
  · exact of_apply (fun l => f (a :: l)) h
  · rw [apply_long _ h, apply_long _ (fun h' => h (h'.mono (by simp)))]

theorem OrderGE.tail {f : Series R α b} (hf : f.OrderGE (n+1)) (a : α) :
    (tail a f).OrderGE n := fun l hl => by rw [tail_apply, hf _ (by simpa)]

theorem split_tail [Fintype α] (f : Series R α b) :
    const (aug f) + ∑ a : α, X a * tail a f = f := by
  classical
  apply Series.ext; intro l hl
  cases l with
  | nil => simp [aug_apply]
  | cons _ _ => simp [X_mul_apply_cons _ _ _ hl]

end

/-! ## Automatic continuity and extensionality -/

section
variable [CommSemiring R] [CommSemiring S] [Finite α]

theorem OrderGE.hom (φ : Series R α b →+* Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0)
    {f : Series R α b} (hf : f.OrderGE n) : (φ f).OrderGE n := by
  let := Fintype.ofFinite α
  induction n generalizing f with
  | zero => exact orderGE_zero _
  | succ n ih =>
    have hz : aug f = 0 := hf [] (by simp)
    rw [← split_tail f, hz, const_zero, zero_add, map_sum]
    refine OrderGE.sum fun i _ => ?_
    rw [map_mul, Nat.add_comm]
    exact (orderGE_one.mpr (hx i)).mul (ih (hf.tail i))

theorem ring_ext_aug {φ ψ : Series R α b →+* Series S β c}
    (hC : ∀ r, φ (const r) = ψ (const r)) (hX : ∀ i, φ (X i) = ψ (X i))
    (h : ∀ i, aug (φ (X i)) = 0) : φ = ψ := by
  let := Fintype.ofFinite α
  suffices hm : ∀ n (f : Series R α b) (l : List β), l.length < n → φ f l = ψ f l from
    RingHom.ext fun f => ext fun l _ => hm _ f l (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro f l hl
    by_cases hc : c.Allows l.length
    · rw [← split_tail f, map_add, map_add, hC, map_sum, map_sum, add_apply, add_apply,
          sum_apply, sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, ← hX, mul_apply _ _ hc, mul_apply _ _ hc]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hp0 : p.1 = []
      · rw [hp0, ← aug_apply, h, zero_mul, zero_mul]
      · have : p.2.length < n := by
          have hne : 0 < p.1.length := Nat.pos_of_ne_zero (by simpa)
          have := split_lengths hp
          omega
        rw [ih _ _ this]
    · rw [apply_long _ hc, apply_long _ hc]

variable [Algebra R S]

omit [Finite α] in
theorem alg_const (φ : Series R α b →ₐ[R] Series S β c) (r : R) :
    φ (const r) = const (algebraMap R S r) :=
  φ.commutes r

theorem alg_ext_aug {φ ψ : Series R α b →ₐ[R] Series S β c}
    (hX : ∀ i, φ (X i) = ψ (X i))
    (h : ∀ i, aug (φ (X i)) = 0) : φ = ψ :=
  AlgHom.coe_ringHom_injective <|
    ring_ext_aug (fun r => (alg_const φ r).trans (alg_const ψ r).symm) hX h

theorem OrderGE.alg (φ : Series R α b →ₐ[R] Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0)
    {f : Series R α b} (hf : f.OrderGE n) : (φ f).OrderGE n := hf.hom φ.toRingHom hx

theorem aug_alg (φ : Series R α b →ₐ[R] Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0) (f : Series R α b) :
    aug (φ f) = algebraMap R S (aug f) := by
  let := Fintype.ofFinite α
  have hc (s : S) : aug (const s : Series S β c) = s := const_apply_nil _
  conv_lhs => rw [← split_tail f]
  simp [hx, alg_const, hc]

end

/-! ## Substitution -/

section
variable [CommSemiring R] [Semiring S] [Algebra R S]
variable (f : ∀ n, Bound.fin n ≤ b → S →ₐ[R] TWords R α n)
  (hf : ∀ m n (g : Bound.fin m ≤ .fin n) (h : Bound.fin n ≤ b) (s : S),
    trunc g (f n h s) = f m (g.trans h) s)
include hf

/-- Assemble an algebra homomorphism from compatible truncations. -/
def ofTruncAlg : S →ₐ[R] Series R α b where
  toFun s := ofTrunc (fun n h => f n h s)
  map_zero' := trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..), map_zero, map_zero])
  map_one' := trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..), map_one, map_one])
  map_add' s t := trunc_ext (by
    intro n h
    rw [map_add, trunc_ofTrunc, trunc_ofTrunc, trunc_ofTrunc, map_add] <;>
      exact fun _ _ _ _ => hf ..)
  map_mul' s t := trunc_ext (by
    intro n h
    rw [map_mul, trunc_ofTrunc, trunc_ofTrunc, trunc_ofTrunc, map_mul] <;>
      exact fun _ _ _ _ => hf ..)
  commutes' r := trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..), AlgHom.commutes, AlgHom.commutes])

theorem trunc_ofTruncAlg (n : ℕ) (h : Bound.fin n ≤ b) (s : S) :
    trunc h (ofTruncAlg f hf s) = f n h s :=
  trunc_ofTrunc (fun n h => f n h s) (fun _ _ _ _ => hf ..) n h

end

section
variable [CommSemiring R] [Finite α]
variable (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
include hx

/-- Simultaneous substitution of series with zero augmentation for letters. -/
def subst : Series R α b →ₐ[R] Series R β b :=
  ofTruncAlg
    (fun n h => (eval (fun i => trunc h (x i)) (prod_eq_zero (by simp [hx]))).comp (trunc h))
    (by
      intro m n g h f
      rw [← AlgHom.comp_apply]
      apply DFunLike.congr_fun
      apply alg_ext_aug
      · simp
      · simp [hx])

@[simp] theorem subst_X (i : α) : subst x hx (X i) = x i := by
  refine trunc_ext fun n h => ?_
  rw [subst, trunc_ofTruncAlg, AlgHom.comp_apply, trunc_X, eval_X]

@[simp] theorem aug_subst (f : Series R α b) : aug (subst x hx f) = aug f :=
  aug_alg _ (by simp [hx]) _

@[simp] theorem subst_const (r : R) : subst x hx (const r) = const r := alg_const _ _

@[simp] theorem subst_W (l : List α) : subst x hx (W l) = (l.map x).prod := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [W_cons, map_mul, subst_X, ih, List.map_cons, List.prod_cons]

theorem OrderGE.subst {f : Series R α b} (hf : f.OrderGE n) :
    (subst x hx f).OrderGE n := hf.alg _ (by simp [hx])

theorem trunc_subst (h : c ≤ b) (f : Series R α b) :
    trunc h (subst x hx f) =
      subst (fun i => trunc h (x i)) (by simp [hx]) (trunc h f) := by
  simp only [← AlgHom.comp_apply]
  apply DFunLike.congr_fun
  apply alg_ext_aug
  · simp
  · simp [hx]

theorem subst_subst [Finite β] (y : β → Series R γ b) (hy : ∀ i, aug (y i) = 0)
    (f : Series R α b) :
    subst y hy (subst x hx f) = subst (fun i => subst y hy (x i)) (by simp [hx]) f := by
  rw [← AlgHom.comp_apply]
  apply DFunLike.congr_fun
  apply alg_ext_aug
  · simp
  · simp [hx]

theorem map_subst [CommSemiring S] (φ : R →+* S) (f : Series R α b) :
    map φ (subst x hx f) =
      subst (fun i => map φ (x i)) (by simp [hx]) (map φ f) := by
  let y := fun i => map φ (x i)
  have hy : ∀ i, aug (y i) = 0 := by simp [y, hx]
  suffices h : (map φ).comp (subst x hx).toRingHom =
      (subst y hy).toRingHom.comp (map φ) from DFunLike.congr_fun h f
  apply ring_ext_aug
  · simp
  · simp [y]
  · simp [hx]

omit hx in
@[simp] theorem subst_id (f : Series R α b) :
    subst X aug_X f = f :=
  DFunLike.congr_fun (g := AlgHom.id R _) (alg_ext_aug (by simp) (by simp)) f

end

section
variable [CommSemiring R] [Finite α]

theorem subst_fin (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0) :
    subst x hx = eval x (prod_eq_zero hx) := alg_ext (by simp)

theorem subst_fin_apply (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0)
    (f : TWords R α n) :
    subst x hx f = ∑ w : Word α n, f w • (w.val.map x).prod := by
  rw [subst_fin, eval_apply]

theorem subst_apply (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) (l : List β) :
    subst x hx f l = ∑ w : Word α l.length, f w • (w.val.map x).prod l := by
  by_cases hl : b.Allows l.length
  · have h := Bound.fin_le.mpr hl
    have h' : (Bound.fin l.length).Allows l.length := le_rfl
    rw [← trunc_apply h _ h', trunc_subst, subst_fin_apply, sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_apply, trunc_apply _ _ w.isLe, ← trunc_apply h (w.val.map x).prod h',
        map_list_prod, List.map_map, Function.comp_def]
  · simp [apply_long _ hl]

end

/-! ## Units -/

/-- Invertible elements commute with homomorphisms as regards inversion. -/
theorem map_ring_inverse {M N F : Type*} [MonoidWithZero M] [MonoidWithZero N]
    [FunLike F M N] [MonoidHomClass F M N] (φ : F) {x : M} (h : IsUnit x) :
    φ (Ring.inverse x) = Ring.inverse (φ x) :=
  left_inv_eq_right_inv (by rw [← map_mul, Ring.inverse_mul_cancel _ h, map_one])
    (Ring.mul_inverse_cancel _ (h.map φ))

variable [CommRing R]

private theorem geom {f : TWords R α n} (hf : aug f = 1) :
    let g := ∑ i ∈ Finset.range (n+1), (1 - f)^i
    f * g = 1 ∧ g * f = 1 := by
  have hz : (1-f)^(n+1) = 0 := pow_eq_zero (by simp [hf])
  constructor
  · simpa [hz] using mul_neg_geom_sum (1-f) (n+1)
  · simpa [hz] using geom_sum_mul_neg (1-f) (n+1)

private theorem unit_fin {f : TWords R α n} (hf : aug f = 1) : IsUnit f :=
  isUnit_iff_exists.mpr ⟨_, geom hf⟩

theorem isUnit_of_aug_one {f : Series R α b} (hf : aug f = 1) : IsUnit f := by
  let g := ofTrunc (fun _ h => Ring.inverse (trunc h f))
  have hu (n) (h : Bound.fin n ≤ b) : IsUnit (trunc h f) := unit_fin (by simp [hf])
  have hg (n) (h : Bound.fin n ≤ b) : trunc h g = Ring.inverse (trunc h f) :=
    trunc_ofTrunc _ (fun _ _ _ _ => by rw [map_ring_inverse _ (hu ..), trunc_trunc]) n h
  refine isUnit_iff_exists.mpr ⟨g, trunc_ext fun n h => ?_, trunc_ext fun n h => ?_⟩
  · rw [map_mul, map_one, hg, Ring.mul_inverse_cancel _ (hu n h)]
  · rw [map_mul, map_one, hg, Ring.inverse_mul_cancel _ (hu n h)]

theorem isUnit_iff {f : Series R α b} : IsUnit f ↔ IsUnit (aug f) := by
  refine ⟨fun h => h.map aug, ?_⟩
  rintro ⟨u, hu⟩
  have h : aug (C (↑(u⁻¹ : Rˣ) : R) * f) = 1 := by
    rw [map_mul, ← hu]
    rw [show aug (C (↑(u⁻¹ : Rˣ) : R) : Series R α b) = _ from const_apply_nil _]
    exact Units.inv_mul u
  simpa [← mul_assoc, ← map_mul] using
    (u.isUnit.map C).mul (isUnit_of_aug_one h)

theorem inverse_eq_sum {f : TWords R α n} (hf : aug f = 1) :
    Ring.inverse f = ∑ i ∈ Finset.range (n+1), (1-f)^i :=
  left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (isUnit_of_aug_one hf)) (geom hf).1

@[simp] theorem aug_inverse (f : Series R α b) :
    aug (Ring.inverse f) = Ring.inverse (aug f) := by
  by_cases h : IsUnit f
  · exact map_ring_inverse _ h
  · rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ (mt isUnit_iff.mpr h), map_zero]

@[simp] theorem trunc_inverse (h : c ≤ b) (f : Series R α b) :
    trunc h (Ring.inverse f) = Ring.inverse (trunc h f) := by
  by_cases hu : IsUnit f
  · exact map_ring_inverse _ hu
  · have hu' : ¬ IsUnit (trunc h f) := by simpa [isUnit_iff] using hu
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', map_zero]

@[simp] theorem subst_inverse [Finite α] (x : α → Series R β b)
    (hx : ∀ i, aug (x i) = 0) (f : Series R α b) :
    subst x hx (Ring.inverse f) = Ring.inverse (subst x hx f) := by
  by_cases hu : IsUnit f
  · exact map_ring_inverse _ hu
  · have hu' : ¬ IsUnit (subst x hx f) := by simpa [isUnit_iff] using hu
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', map_zero]

/-- Group of series with augmentation one. -/
def principal (R α : Type*) [CommRing R] (b : Bound) : Submonoid (Series R α b) where
  carrier := {f | aug f = 1}
  one_mem' := map_one aug
  mul_mem' := by simp +contextual

@[simp] theorem mem_principal {f : Series R α b} :
    f ∈ principal R α b ↔ aug f = 1 := Iff.rfl

@[simp] theorem aug_principal (f : principal R α b) : aug (f : Series R α b) = 1 := f.property

instance : Group (principal R α b) where
  inv f := ⟨Ring.inverse f.val, by simp [Ring.inverse_one]⟩
  inv_mul_cancel f := Subtype.ext (Ring.inverse_mul_cancel _ (isUnit_of_aug_one f.property))

@[simp] theorem coe_principal_inv (f : principal R α b) :
    ((f⁻¹ : principal R α b) : Series R α b) = Ring.inverse f.val := rfl

end Series

end OAI.NumberTheory.Transcendence.Curves

end
end
end

-- OAI.NumberTheory.Transcendence.Groups.Structure.Jordan
section

/-!
# Jordan decomposition of an invertible matrix over a perfect field

We pass between matrices and endomorphisms and between the additive and multiplicative
forms of the decomposition. We also prove compatibility with field embeddings, useful e.g.
for comparison of Frobenius classes.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Polynomial

variable {K L n : Type*} [Field K] [Field L] [Fintype n] [DecidableEq n]

/-- Semisimplicity of a matrix, acting on columns. -/
def IsSS (A : Matrix n n K) : Prop := Module.End.IsSemisimple (Matrix.toLinAlgEquiv' A)

/-- Unipotence. -/
def IsUnip (g : GL n K) : Prop := IsNilpotent (g.val - 1)

/-- A group of unipotent matrices. -/
def Unipotent (G : Subgroup (GL n K)) : Prop := ∀ ⦃g⦄, g ∈ G → IsUnip g

private abbrev matEnd : Matrix n n K ≃ₐ[K] Module.End K (n → K) := Matrix.toLinAlgEquiv'

theorem isSS_iff_exists_annihilator {A : Matrix n n K} :
    IsSS A ↔ ∃ p : K[X], Squarefree p ∧ aeval A p = 0 := by
  change Module.End.IsSemisimple (matEnd A) ↔ _
  constructor
  · intro h
    refine ⟨_, h.minpoly_squarefree, matEnd.injective ?_⟩
    rw [← aeval_algHom_apply, minpoly.aeval, map_zero]
  · rintro ⟨p, hp, h⟩
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp
    rw [aeval_algHom_apply, h, map_zero]

theorem isSS_one : IsSS (1 : Matrix n n K) := by
  change Module.End.IsSemisimple (matEnd (1 : Matrix n n K))
  rw [map_one]
  exact Module.End.isSemisimple_id

theorem isUnip_one : IsUnip (1 : GL n K) := by simp [IsUnip]

theorem IsSS.map [PerfectField K] {A : Matrix n n K} (h : IsSS A) (σ : K →+* L) :
    IsSS (A.map σ) := by
  obtain ⟨p, hp, h⟩ := isSS_iff_exists_annihilator.mp h
  have hc : (algebraMap L (Matrix n n L)).comp σ =
      σ.mapMatrix.comp (algebraMap K (Matrix n n K)) := by
    ext a i j
    simp [Matrix.algebraMap_matrix_apply, apply_ite σ]
  refine isSS_iff_exists_annihilator.mpr
    ⟨p.map σ, ((PerfectField.separable_iff_squarefree.mpr hp).map).squarefree, ?_⟩
  change aeval (σ.mapMatrix A) _ = _
  rw [← map_aeval_eq_aeval_map hc, h, map_zero]

theorem IsUnip.map {g : GL n K} (h : IsUnip g) (σ : K →+* L) :
    IsUnip (GeneralLinearGroup.map σ g) := by
  have hn := IsNilpotent.map h σ.mapMatrix
  rw [map_sub, map_one] at hn
  exact hn

section Perfect
variable [PerfectField K]

/-- Additive matrix Jordan decomposition. -/
theorem matrix_additive_jordan_exists (A : Matrix n n K) :
    ∃ S : Matrix n n K, IsSS S ∧ IsNilpotent (A - S) ∧ Commute A S := by
  obtain ⟨N, -, S, hSm, hN, hS, h⟩ := Module.End.exists_isNilpotent_isSemisimple
    (f := matEnd A)
  have hNS : matEnd A - S = N := sub_eq_iff_eq_add.mpr h
  refine ⟨matEnd.symm S, ?_, ?_, ?_⟩
  · change Module.End.IsSemisimple (matEnd (matEnd.symm S))
    simpa only [AlgEquiv.apply_symm_apply] using hS
  · rw [← hNS] at hN
    simpa using hN.map matEnd.symm
  · have hc := Algebra.commute_of_mem_adjoin_singleton_of_commute hSm (.refl _)
    simpa using hc.map matEnd.symm

theorem matrix_additive_jordan_unique {A S T : Matrix n n K}
    (hs : IsSS S) (hns : IsNilpotent (A - S)) (hcs : Commute A S)
    (ht : IsSS T) (hnt : IsNilpotent (A - T)) (hct : Commute A T) : S = T := by
  apply matEnd.injective
  refine (Module.End.isNilpotent_isSemisimple_unique (hns.map matEnd) hs (hnt.map matEnd) ht
    ((hcs.sub_left (.refl _)).map matEnd) ((hct.sub_left (.refl _)).map matEnd) ?_).2
  simp

theorem exists_ssPart (g : GL n K) :
    ∃ s : GL n K, IsSS s.val ∧ IsNilpotent (g.val - s.val) ∧ Commute g s := by
  obtain ⟨S, hs, hn, hc⟩ := matrix_additive_jordan_exists g.val
  have hu : IsUnit S := by
    have := hn.neg.isUnit_add_right_of_commute g.isUnit
      (((Commute.refl _).sub_left hc.symm).neg_left)
    simpa using this
  exact ⟨hu.unit, hs, hn, Commute.units_val_iff.mp hc⟩

/-- Semisimple part. -/
def ssPart (g : GL n K) : GL n K := (exists_ssPart g).choose

/-- Unipotent part. -/
def uPart (g : GL n K) : GL n K := (ssPart g)⁻¹ * g

theorem isSS_ssPart (g : GL n K) : IsSS (ssPart g).val :=
  (exists_ssPart g).choose_spec.1

theorem isNilpotent_sub_ssPart (g : GL n K) : IsNilpotent (g.val - (ssPart g).val) :=
  (exists_ssPart g).choose_spec.2.1

theorem commute_ssPart (g : GL n K) : Commute g (ssPart g) :=
  (exists_ssPart g).choose_spec.2.2

theorem isUnip_uPart (g : GL n K) : IsUnip (uPart g) := by
  have := (((commute_ssPart g).symm.units_val.sub_right (.refl _)).units_inv_left).isNilpotent_mul_left
    (isNilpotent_sub_ssPart g)
  simpa [mul_sub, IsUnip, uPart] using this

theorem commute_parts (g : GL n K) : Commute (ssPart g) (uPart g) :=
  (Commute.refl _).inv_right.mul_right (commute_ssPart g).symm

theorem ssPart_mul_uPart (g : GL n K) : ssPart g * uPart g = g := mul_inv_cancel_left _ _

theorem jordan_unique {g s u : GL n K} (hs : IsSS s.val) (hu : IsUnip u) (h : Commute s u)
    (he : s * u = g) :
    ssPart g = s ∧ uPart g = u := by
  subst g
  have he : ssPart (s * u) = s := by
    apply Units.ext
    refine matrix_additive_jordan_unique (isSS_ssPart _) (isNilpotent_sub_ssPart _)
      (commute_ssPart _).units_val hs ?_ (((Commute.refl _).mul_left h.symm).units_val)
    simpa [mul_sub] using (h.units_val.sub_right (.one_right _)).isNilpotent_mul_left hu
  exact ⟨he, by rw [uPart, he, inv_mul_cancel_left]⟩

theorem IsSS.ssPart_eq {g : GL n K} (h : IsSS g.val) :
    ssPart g = g :=
  (jordan_unique h isUnip_one (.one_right _) (mul_one _)).1

theorem IsUnip.ssPart_eq {g : GL n K} (h : IsUnip g) :
    ssPart g = 1 :=
  (jordan_unique (g := g) (s := 1) isSS_one h (.one_left _) (one_mul _)).1

theorem IsUnip.eq_one_of_isSS {g : GL n K} (h : IsUnip g) (hs : IsSS g.val) :
    g = 1 :=
  hs.ssPart_eq.symm.trans h.ssPart_eq

theorem ssPart_map [PerfectField L] (σ : K →+* L) (g : GL n K) :
    ssPart (GeneralLinearGroup.map σ g) = GeneralLinearGroup.map σ (ssPart g) := by
  refine (jordan_unique (s := GeneralLinearGroup.map σ (ssPart g))
    ((isSS_ssPart g).map σ) ((isUnip_uPart g).map σ)
    ((commute_parts g).map (GeneralLinearGroup.map σ)) ?_).1
  rw [← map_mul, ssPart_mul_uPart]

theorem uPart_map [PerfectField L] (σ : K →+* L) (g : GL n K) :
    uPart (GeneralLinearGroup.map σ g) = GeneralLinearGroup.map σ (uPart g) := by
  rw [uPart, uPart, map_mul, map_inv, ssPart_map]

end Perfect

end OAI.NumberTheory.Transcendence.Groups

end
end

-- OAI.NumberTheory.Transcendence.Groups.Structure.NilExp
section

/-!
# Nilpotent exponential and logarithm

Building on `IsNilpotent.exp`, we also use the inverse finite series log(1+x)
for arbitrary nilpotent x. We do the formal calculations in ℚ⟦X⟧ and then
evaluate. For matrices we bundle exponential with values in GL.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

namespace NilSeries

open PowerSeries

/-! ## Inverse series -/

private theorem log_exp : (log ℚ).subst (exp ℚ - 1) = X :=
  subst_log_exp_sub_one ℚ

private theorem exp_log : (exp ℚ - 1).subst (log ℚ) = X := by
  rw [subst_sub HasSubst.log, subst_exp_log ℚ,
    ← coe_substAlgHom HasSubst.log, map_one, add_sub_cancel_left]

/-! ## Evaluating formal series at a nilpotent -/

variable {A : Type*} [Ring A] [Algebra ℚ A] {a : A}

private theorem exists_hom (h : IsNilpotent a) :
    ∃ f : ℚ⟦X⟧ →ₐ[ℚ] A, f X = a := by
  obtain ⟨m, hm⟩ := h
  have ht (p : Polynomial ℚ) :
      Polynomial.aeval a (trunc (m+2) (p : ℚ⟦X⟧)) = Polynomial.aeval a p := by
    have hd : Polynomial.X ^ (m+2) ∣ trunc (m+2) (p : ℚ⟦X⟧) - p :=
      Polynomial.X_pow_dvd_iff.mpr fun i hi => by simp [coeff_trunc, hi]
    obtain ⟨q, hq⟩ := hd
    rw [← sub_eq_zero, ← map_sub, hq, map_mul, map_pow, Polynomial.aeval_X,
      pow_add, hm, zero_mul, zero_mul]
  let f : ℚ⟦X⟧ →ₐ[ℚ] A := {
    toFun x := Polynomial.aeval a (trunc (m+2) x)
    map_one' := by rw [trunc_one, map_one]
    map_zero' := by rw [map_zero, map_zero]
    map_add' := by intros; rw [map_add, map_add]
    map_mul' := by
      intro x y
      rw [← trunc_trunc_mul_trunc, ← Polynomial.coe_mul, ht, map_mul]
    commutes' := by
      intro q
      change Polynomial.aeval a (trunc _ (C q)) = _
      rw [trunc_C, Polynomial.aeval_C]
  }
  refine ⟨f, ?_⟩
  change Polynomial.aeval a (trunc _ X) = _
  rw [trunc_X, Polynomial.aeval_X]

private theorem hom_eq_sum (f : ℚ⟦X⟧ →ₐ[ℚ] A) {n : ℕ} (hn : f X ^ n = 0) (s : ℚ⟦X⟧) :
    f s = ∑ i ∈ Finset.range n, coeff i s • f X ^ i := by
  let t := ∑ i ∈ Finset.range n, coeff i s • (X : ℚ⟦X⟧) ^ i
  have hd : X ^ n ∣ s - t := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    simp [t, coeff_X_pow, hi]
  have h : f s = f t := by
    obtain ⟨q, hq⟩ := hd
    rw [← sub_eq_zero, ← map_sub, hq, map_mul, map_pow, hn, zero_mul]
  rw [h]
  simp [t]

private theorem hom_exp (f : ℚ⟦X⟧ →ₐ[ℚ] A) (h : IsNilpotent (f X)) :
    f (exp ℚ) = IsNilpotent.exp (f X) := by
  obtain ⟨n, hn⟩ := h
  rw [hom_eq_sum f hn, IsNilpotent.exp_eq_sum hn]
  simp [coeff_exp]

/-- The finite log(1+x) series (for nilpotent x). -/
def logOnePlus (a : A) : A :=
  ∑ i ∈ Finset.range (nilpotencyClass a), ((-1 : ℚ) ^ (i+1) / i) • a ^ i

private theorem hom_log_aux (f : ℚ⟦X⟧ →ₐ[ℚ] A) {n : ℕ} (hn : f X ^ n = 0) :
    f (log ℚ) = ∑ i ∈ Finset.range n, ((-1 : ℚ) ^ (i+1) / i) • f X ^ i := by
  rw [hom_eq_sum f hn]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = 0 <;> simp [h]

private theorem hom_log (f : ℚ⟦X⟧ →ₐ[ℚ] A) (h : IsNilpotent (f X)) :
    f (log ℚ) = logOnePlus (f X) :=
  hom_log_aux f (pow_nilpotencyClass h)

theorem logOnePlus_eq_sum {n : ℕ} (hn : a ^ n = 0) :
    logOnePlus a = ∑ i ∈ Finset.range n, ((-1 : ℚ) ^ (i+1) / i) • a ^ i := by
  have h : IsNilpotent a := ⟨n, hn⟩
  obtain ⟨f, rfl⟩ := exists_hom h
  rw [← hom_log f h, hom_log_aux f hn]

theorem isNilpotent_log (h : IsNilpotent a) : IsNilpotent (logOnePlus a) := by
  obtain ⟨f, rfl⟩ := exists_hom h
  obtain ⟨s, hs⟩ := X_dvd_iff.mpr (constantCoeff_log (A := ℚ))
  rw [← hom_log f h, hs, map_mul]
  exact ((Commute.all X s).map f).isNilpotent_mul_right h

theorem logOnePlus_exp_sub_one (h : IsNilpotent a) :
    logOnePlus (IsNilpotent.exp a - 1) = a := by
  obtain ⟨f, rfl⟩ := exists_hom h
  let g := f.comp (substAlgHom HasSubst.exp_sub_one)
  have hg : g X = IsNilpotent.exp (f X) - 1 := by
    dsimp only [g]
    rw [AlgHom.comp_apply, substAlgHom_X, map_sub, map_one, hom_exp f h]
  rw [← hg, ← hom_log g (hg.symm ▸ h.isNilpotent_exp_sub_one)]
  dsimp only [g]
  rw [AlgHom.comp_apply, coe_substAlgHom, log_exp]

theorem exp_logOnePlus (h : IsNilpotent a) :
    IsNilpotent.exp (logOnePlus a) = a + 1 := by
  obtain ⟨f, rfl⟩ := exists_hom h
  let g := f.comp (substAlgHom HasSubst.log)
  have hg : g X = logOnePlus (f X) := by
    dsimp only [g]
    rw [AlgHom.comp_apply, substAlgHom_X, hom_log f h]
  rw [← hg, ← hom_exp g (hg.symm ▸ isNilpotent_log h), ← sub_eq_iff_eq_add, ← map_one g,
    ← map_sub]
  dsimp only [g]
  rw [AlgHom.comp_apply, coe_substAlgHom, exp_log]

end NilSeries

/-! ## Matrices -/

open Matrix

variable {K L n : Type*} [Field K] [Field L] [Fintype n] [DecidableEq n]
variable {X Y : Matrix n n K} {g h : GL n K}

theorem isNilpotent_iff_pow_card : IsNilpotent X ↔ X ^ Fintype.card n = 0 := by
  refine ⟨fun h => ?_, fun h => ⟨_, h⟩⟩
  have he := X.aeval_self_charpoly
  rw [sub_eq_zero.mp (isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero,
    map_pow, Polynomial.aeval_X] at he
  exact he

variable [CharZero K] [CharZero L]

open Classical in
/-- Exponential on nilpotent matrices, extended by the identity element. -/
def nilExp (X : Matrix n n K) : GL n K :=
  if h : IsNilpotent X then h.isUnit_exp.unit else 1

/-- Logarithm on unipotent matrices, globally defined via a truncated series. -/
def nilLog (g : GL n K) : Matrix n n K :=
  ∑ i ∈ Finset.range (Fintype.card n),
    ((-1 : ℚ) ^ (i+1) / i) • (g.val - 1) ^ i

theorem nilExp_val (hX : IsNilpotent X) : (nilExp X).val = IsNilpotent.exp X := by
  rw [nilExp, dite_eq_left hX, IsUnit.unit_spec]

theorem nilExp_val_sum (hX : IsNilpotent X) :
    (nilExp X).val =
      ∑ i ∈ Finset.range (Fintype.card n), (i.factorial : ℚ)⁻¹ • X ^ i :=
  (nilExp_val hX).trans (IsNilpotent.exp_eq_sum (isNilpotent_iff_pow_card.mp hX))

theorem isUnip_nilExp (X : Matrix n n K) : IsUnip (nilExp X) := by
  by_cases h : IsNilpotent X
  · rw [IsUnip, nilExp_val h]
    exact h.isNilpotent_exp_sub_one
  · rw [nilExp, dite_eq_right h]
    exact isUnip_one

theorem nilLog_eq (hg : IsUnip g) :
    nilLog g = NilSeries.logOnePlus (g.val - 1) :=
  (NilSeries.logOnePlus_eq_sum (isNilpotent_iff_pow_card.mp hg)).symm

theorem isNilpotent_nilLog (hg : IsUnip g) : IsNilpotent (nilLog g) := by
  rw [nilLog_eq hg]
  exact NilSeries.isNilpotent_log hg

theorem nilLog_nilExp (hX : IsNilpotent X) : nilLog (nilExp X) = X := by
  rw [nilLog_eq (isUnip_nilExp X), nilExp_val hX]
  exact NilSeries.logOnePlus_exp_sub_one hX

theorem nilExp_nilLog (hg : IsUnip g) : nilExp (nilLog g) = g := by
  apply Units.ext
  rw [nilExp_val (isNilpotent_nilLog hg), nilLog_eq hg,
    NilSeries.exp_logOnePlus hg, sub_add_cancel]

@[simp] 
theorem nilExp_zero : nilExp (0 : Matrix n n K) = 1 := by
  apply Units.ext
  rw [nilExp_val IsNilpotent.zero, IsNilpotent.exp_zero]
  rfl

@[simp] 
theorem nilLog_one : nilLog (1 : GL n K) = 0 := by
  rw [← nilExp_zero, nilLog_nilExp IsNilpotent.zero]

theorem nilExp_add (hX : IsNilpotent X) (hY : IsNilpotent Y) (h : Commute X Y) :
    nilExp (X + Y) = nilExp X * nilExp Y := by
  apply Units.ext
  rw [nilExp_val (h.isNilpotent_add hX hY), Units.val_mul, nilExp_val hX, nilExp_val hY]
  exact IsNilpotent.exp_add_of_commute h hX hY

theorem nilExp_neg (X : Matrix n n K) :
    nilExp (-X) = (nilExp X)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  by_cases h : IsNilpotent X
  · rw [← nilExp_add h.neg h (.neg_left (.refl _)), neg_add_cancel, nilExp_zero]
  · simp [nilExp, h]

theorem nilExp_add_smul (hX : IsNilpotent X) (s t : K) :
    nilExp ((s+t) • X) = nilExp (s • X) * nilExp (t • X) := by
  rw [add_smul]
  exact nilExp_add (hX.smul _) (hX.smul _) (((Commute.refl _).smul_left _).smul_right _)

theorem nilExp_natCast_smul (hX : IsNilpotent X) (m : ℕ) :
    nilExp ((m : K) • X) = nilExp X ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, nilExp_add_smul hX, ih, one_smul, pow_succ]

theorem commute_nilLog (h : Commute X g.val) : Commute X (nilLog g) :=
  Commute.sum_right _ _ _ fun _ _ =>
    ((h.sub_right (.one_right _)).pow_right _).smul_right _

theorem commute_nilExp (h : Commute X Y) : Commute X (nilExp Y).val := by
  by_cases hY : IsNilpotent Y
  · rw [nilExp_val_sum hY]
    exact Commute.sum_right _ _ _ fun _ _ => (h.pow_right _).smul_right _
  · rw [nilExp, dite_eq_right hY]
    exact Commute.one_right _

theorem nilLog_mul (hg : IsUnip g) (hh : IsUnip h) (hc : Commute g h) :
    nilLog (g * h) = nilLog g + nilLog h := by
  have he := commute_nilLog (commute_nilLog hc.symm.units_val).symm
  have h₁ := isNilpotent_nilLog hg
  have h₂ := isNilpotent_nilLog hh
  have heq := nilExp_add h₁ h₂ he
  rw [nilExp_nilLog hg, nilExp_nilLog hh] at heq
  rw [← heq]
  exact nilLog_nilExp (he.isNilpotent_add h₁ h₂)

theorem nilLog_inv (hg : IsUnip g) : nilLog g⁻¹ = -nilLog g := by
  have he := nilExp_neg (nilLog g)
  rw [nilExp_nilLog hg] at he
  rw [← he, nilLog_nilExp (isNilpotent_nilLog hg).neg]

section Map

variable (f : Matrix n n K →+* Matrix n n L)

theorem map_nilLog (g : GL n K) :
    f (nilLog g) = nilLog (Units.map f.toMonoidHom g) := by
  simp [nilLog, map_rat_smul]

theorem map_nilExp (hf : Function.Injective f) (X : Matrix n n K) :
    Units.map f.toMonoidHom (nilExp X) = nilExp (f X) := by
  by_cases h : IsNilpotent X
  · apply Units.ext
    change f (nilExp X).val = _
    rw [nilExp_val h, nilExp_val (h.map f)]
    exact h.map_exp f
  · have h' : ¬ IsNilpotent (f X) := by
      rintro ⟨k, hk⟩
      exact h ⟨k, hf (by rw [map_pow, hk, map_zero])⟩
    simp [nilExp, h, h']

end Map

theorem nilLog_map (σ : K →+* L) (g : GL n K) :
    nilLog (GeneralLinearGroup.map σ g) = (nilLog g).map σ :=
  (map_nilLog σ.mapMatrix g).symm

theorem nilExp_map (σ : K →+* L) (X : Matrix n n K) :
    nilExp (X.map σ) = GeneralLinearGroup.map σ (nilExp X) :=
  (map_nilExp σ.mapMatrix (Matrix.map_injective σ.injective) X).symm

end OAI.NumberTheory.Transcendence.Groups

end
end

-- OAI.NumberTheory.Transcendence.Curves.Paths.TWordsExp
section

/-!
# Antipode and exponential/logarithm

The antipode used here is the one with letters *primitive*: signed reversal
of words. The exp function applies to series with augmentation zero, log
to those with augmentation one. We extend each to all series by adjusting
the constant term first.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Series

variable {α β R S : Type*} {b c : Bound} {m n : ℕ}
variable [CommRing R] [CommRing S]

/-! ## Antipode -/

/-- Signed reversal. -/
def antipode : Series R α b →ₗ[R] Series R α b where
  toFun f := of (fun l => (-1)^l.length * f l.reverse)
  map_add' _ _ := by apply Series.ext; intro _ hl; simp [hl, mul_add]
  map_smul' _ _ := by apply Series.ext; intro _ hl; simp [hl, mul_left_comm]

@[simp] theorem antipode_apply (f : Series R α b) (l : List α) :
    antipode f l = (-1)^l.length * f l.reverse := by
  by_cases hl : b.Allows l.length
  · exact of_apply (fun l => (-1)^l.length * f l.reverse) hl
  · rw [apply_long _ hl, apply_long _ (by simpa), mul_zero]

@[simp] theorem aug_antipode (f : Series R α b) :
    aug (antipode f) = aug f := by simp [aug_apply]

@[simp] theorem antipode_one : antipode (1 : Series R α b) = 1 := by
  apply Series.ext; intro l _; cases l <;> simp

@[simp] theorem antipode_const (r : R) :
    antipode (const r : Series R α b) = const r := by
  apply Series.ext; intro l _; cases l <;> simp [const_apply]

@[simp] theorem antipode_antipode (f : Series R α b) :
    antipode (antipode f) = f := by
  apply Series.ext; intro l _; simp [← mul_assoc, ← mul_pow]

@[simp] theorem antipode_W (l : List α) :
    antipode (W l : Series R α b) = ((-1 : R)^l.length) • W l.reverse := by
  classical
  apply Series.ext; intro q hq
  by_cases h : l = q.reverse
  · subst l; simp [hq]
  · have : l.reverse ≠ q := by rintro rfl; simp at h
    simp [h, this]

@[simp] theorem antipode_X (a : α) :
    antipode (X a : Series R α b) = - X a := by simp [X]

omit [CommRing R] in
theorem sum_splits_reverse [AddCommMonoid R] (l : List α)
    (f : List α × List α → R) :
    ∑ p ∈ splits l.reverse, f p = ∑ p ∈ splits l, f (p.2.reverse, p.1.reverse) := by
  symm
  let g : List α × List α → List α × List α := fun p => (p.2.reverse, p.1.reverse)
  refine Finset.sum_nbij' g g ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp; simp [g, ← List.reverse_append, mem_splits.mp hp]
  · intro p hp; simp [g, ← List.reverse_append, mem_splits.mp hp]
  · simp [g]
  · simp [g]

@[simp] theorem antipode_mul (f g : Series R α b) :
    antipode (f*g) = antipode g * antipode f := by
  apply Series.ext; intro l hl
  have hr : b.Allows l.reverse.length := by simpa
  rw [antipode_apply, mul_apply _ _ hr, mul_apply _ _ hl, sum_splits_reverse, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [antipode_apply, antipode_apply, ← split_lengths hp, pow_add]
  dsimp
  ac_rfl

@[simp] theorem antipode_pow (f : Series R α b) (n : ℕ) :
    antipode (f^n) = antipode f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, antipode_mul, ih, pow_succ']

@[simp] theorem trunc_antipode (h : c ≤ b) (f : Series R α b) :
    trunc h (antipode f) = antipode (trunc h f) := by
  apply Series.ext; intro _ hl; simp [hl]

@[simp] theorem map_antipode (φ : R →+* S) (f : Series R α b) :
    map φ (antipode f) = antipode (map φ f) := by apply Series.ext; intro l _; simp

/-! ## Single-variable series in a series -/

/-- Drop the constant term. -/
def pos : Series R α b →ₗ[R] Series R α b :=
  LinearMap.id - (Algebra.linearMap R (Series R α b)).comp aug.toLinearMap

theorem pos_eq (f : Series R α b) : pos f = f - const (aug f) := rfl

@[simp] theorem aug_pos (f : Series R α b) : aug (pos f) = 0 := by
  simp [aug_apply, pos_eq]

@[simp] theorem pos_of_aug_zero {f : Series R α b} (hf : aug f = 0) : pos f = f := by
  simp [pos_eq, hf]

theorem pos_of_aug_one {f : Series R α b} (hf : aug f = 1) : pos f = f - 1 := by
  simp [pos_eq, hf]

@[simp] theorem pos_one : pos (1 : Series R α b) = 0 := by simp [pos_eq]

@[simp] theorem trunc_pos (h : c ≤ b) (f : Series R α b) :
    trunc h (pos f) = pos (trunc h f) := by simp [pos_eq]

@[simp] theorem map_pos (φ : R →+* S) (f : Series R α b) :
    map φ (pos f) = pos (map φ f) := by simp [pos_eq]

@[simp] theorem subst_pos [Finite α] (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) :
    subst x hx (pos f) = pos (subst x hx f) := by simp [pos_eq]

@[simp] theorem antipode_pos (f : Series R α b) :
    antipode (pos f) = pos (antipode f) := by simp [pos_eq]

/-- Apply a single-variable power series to the positive-length part. -/
def univariate (a : ℕ → R) (f : Series R α b) : Series R α b :=
  of (fun l => (∑ i ∈ Finset.range (l.length+1), a i • (pos f)^i : Series R α b) l)

theorem univariate_apply (a : ℕ → R) (f : Series R α b) (l : List α) :
    univariate a f l =
      (∑ i ∈ Finset.range (l.length+1), a i • (pos f)^i : Series R α b) l := by
  by_cases hl : b.Allows l.length
  · rw [univariate, of_apply _ hl]
  · rw [apply_long _ hl, apply_long _ hl]

theorem univariate_fin (a : ℕ → R) (f : TWords R α n) :
    univariate a f = ∑ i ∈ Finset.range (n+1), a i • (pos f)^i := by
  apply Series.ext; intro l hl
  rw [univariate_apply, sum_apply, sum_apply]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hl)) fun i _ hi => ?_
  exact (orderGE_pow (aug_pos f) i).smul (a i) l (by simpa [Nat.lt_succ_iff] using hi)

@[simp] theorem aug_univariate (a : ℕ → R) (f : Series R α b) :
    aug (univariate a f) = a 0 := by simp [aug_apply, univariate_apply]

@[simp] theorem trunc_univariate (h : c ≤ b) (a : ℕ → R) (f : Series R α b) :
    trunc h (univariate a f) = univariate a (trunc h f) := by
  apply Series.ext; intro l hl
  rw [trunc_apply _ _ hl, univariate_apply, univariate_apply, ← trunc_apply h _ hl]
  simp only [map_sum, map_smul, map_pow, trunc_pos]

theorem map_univariate (φ : R →+* S) (a : ℕ → R) (f : Series R α b) :
    map φ (univariate a f) = univariate (fun i => φ (a i)) (map φ f) := by
  apply trunc_ext
  intro n h
  simp [univariate_fin, map_smul_coeff]

@[simp] theorem antipode_univariate (a : ℕ → R) (f : Series R α b) :
    antipode (univariate a f) = univariate a (antipode f) := by
  apply trunc_ext
  intro n h
  simp [univariate_fin]

@[simp] theorem subst_univariate [Finite α] (x : α → Series R β b)
    (hx : ∀ i, aug (x i) = 0) (a : ℕ → R) (f : Series R α b) :
    subst x hx (univariate a f) = univariate a (subst x hx f) := by
  apply trunc_ext
  intro n h
  simp [trunc_subst, univariate_fin]

theorem commute_univariate {f g : Series R α b} (h : Commute f g) (a : ℕ → R) :
    Commute f (univariate a g) := by
  change f * univariate a g = univariate a g * f
  refine trunc_ext fun n hn => ?_
  rewrite [map_mul, map_mul, trunc_univariate, univariate_fin]
  have hp : Commute (trunc hn f) (pos (trunc hn g)) :=
    (h.map (trunc hn)).sub_right (Algebra.commutes (aug (trunc hn g)) _).symm
  change Commute (trunc hn f) (∑ i ∈ Finset.range (n+1), a i • (pos (trunc hn g))^i)
  exact Commute.sum_right _ _ _ (fun i _ => (hp.pow_right i).smul_right (a i))

/-! ## Exponential and logarithm -/

variable [Algebra ℚ R] [Algebra ℚ S]

def exp (f : Series R α b) : Series R α b :=
  univariate (fun i => algebraMap ℚ R (i.factorial : ℚ)⁻¹) f

def log (f : Series R α b) : Series R α b :=
  univariate (fun i => algebraMap ℚ R ((-1 : ℚ)^(i+1) / i)) f

@[simp] theorem aug_exp (f : Series R α b) : aug (exp f) = 1 := by simp [exp]

@[simp] theorem aug_log (f : Series R α b) : aug (log f) = 0 := by simp [log]

@[simp] theorem trunc_exp (h : c ≤ b) (f : Series R α b) :
    trunc h (exp f) = exp (trunc h f) := trunc_univariate ..

@[simp] theorem subst_exp [Finite α] (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) : subst x hx (exp f) = exp (subst x hx f) := subst_univariate ..

@[simp] theorem antipode_exp (f : Series R α b) :
    antipode (exp f) = exp (antipode f) := antipode_univariate ..

theorem commute_exp {f g : Series R α b} (h : Commute f g) :
    Commute f (exp g) := commute_univariate h _

@[simp] theorem map_exp (φ : R →+* S) (f : Series R α b) :
    map φ (exp f) = exp (map φ f) := by
  simp [exp, map_univariate, RingHom.map_rat_algebraMap]

@[simp] theorem trunc_log (h : c ≤ b) (f : Series R α b) :
    trunc h (log f) = log (trunc h f) := trunc_univariate ..

@[simp] theorem subst_log [Finite α] (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) : subst x hx (log f) = log (subst x hx f) := subst_univariate ..

@[simp] theorem antipode_log (f : Series R α b) :
    antipode (log f) = log (antipode f) := antipode_univariate ..

theorem commute_log {f g : Series R α b} (h : Commute f g) :
    Commute f (log g) := commute_univariate h _

@[simp] theorem map_log (φ : R →+* S) (f : Series R α b) :
    map φ (log f) = log (map φ f) := by
  simp [log, map_univariate, RingHom.map_rat_algebraMap]

theorem exp_fin (f : TWords R α n) :
    exp f = ∑ i ∈ Finset.range (n+1), (i.factorial : ℚ)⁻¹ • (pos f)^i := by
  simp [exp, univariate_fin]

theorem log_fin (f : TWords R α n) :
    log f = ∑ i ∈ Finset.range (n+1), ((-1 : ℚ)^(i+1)/i) • (pos f)^i := by
  simp [log, univariate_fin]

omit [Algebra ℚ R] in
theorem nilpotent_pos (f : TWords R α n) : IsNilpotent (pos f) :=
  ⟨_, pow_eq_zero (aug_pos f)⟩

theorem exp_eq_nilpotent_exp_pos (f : TWords R α n) :
    exp f = IsNilpotent.exp (pos f) := by
  rw [exp_fin, IsNilpotent.exp_eq_sum (pow_eq_zero (aug_pos f))]

theorem exp_eq_nilpotent_exp {f : TWords R α n} (hf : aug f = 0) :
    exp f = IsNilpotent.exp f := by rw [exp_eq_nilpotent_exp_pos, pos_of_aug_zero hf]

open Groups.NilSeries

private theorem log_eq_nil_pos (f : TWords R α n) :
    log f = logOnePlus (pos f) := by
  rw [log_fin, logOnePlus_eq_sum (pow_eq_zero (aug_pos f))]

theorem log_exp_eq (f : Series R α b) : log (exp f) = pos f := by
  refine trunc_ext fun n h => ?_
  rw [trunc_log, trunc_exp, trunc_pos, log_eq_nil_pos, pos_of_aug_one (aug_exp _),
      exp_eq_nilpotent_exp_pos, logOnePlus_exp_sub_one (nilpotent_pos _)]

theorem exp_log_eq (f : Series R α b) : exp (log f) = pos f + 1 := by
  refine trunc_ext fun n h => ?_
  rw [trunc_exp, trunc_log, map_add, trunc_pos, map_one, exp_eq_nilpotent_exp (aug_log _),
      log_eq_nil_pos, exp_logOnePlus (nilpotent_pos _)]

@[simp] theorem log_exp {f : Series R α b} (hf : aug f = 0) :
    log (exp f) = f := (log_exp_eq _).trans (pos_of_aug_zero hf)

@[simp] theorem exp_log {f : Series R α b} (hf : aug f = 1) :
    exp (log f) = f := by rw [exp_log_eq, pos_of_aug_one hf, sub_add_cancel]

@[simp] theorem exp_zero : exp (0 : Series R α b) = 1 := by
  refine trunc_ext fun _ _ => ?_
  rw [trunc_exp, map_zero, map_one, exp_eq_nilpotent_exp (map_zero _), IsNilpotent.exp_zero]

@[simp] theorem log_one : log (1 : Series R α b) = 0 := by
  rw [← exp_zero, log_exp (map_zero _)]

omit [Algebra ℚ R] in
theorem commute_pos {f g : Series R α b} (h : Commute f g) :
    Commute f (pos g) := h.sub_right (Algebra.commutes (aug g) _).symm

theorem exp_add {f g : Series R α b} (h : Commute f g) :
    exp (f+g) = exp f * exp g := by
  refine trunc_ext fun n hn => ?_
  rewrite [map_mul, trunc_exp, trunc_exp, trunc_exp, map_add,
      exp_eq_nilpotent_exp_pos, exp_eq_nilpotent_exp_pos,
      exp_eq_nilpotent_exp_pos, map_add]
  exact IsNilpotent.exp_add_of_commute
    (commute_pos (commute_pos (h.symm.map (trunc hn))).symm)
    (nilpotent_pos _) (nilpotent_pos _)

@[simp] theorem inverse_exp (f : Series R α b) :
    Ring.inverse (exp f) = exp (-f) := by
  refine left_inv_eq_right_inv
    (Ring.inverse_mul_cancel _ (isUnit_of_aug_one (aug_exp f))) ?_
  rw [← exp_add (Commute.refl f).neg_right, add_neg_cancel, exp_zero]

theorem log_mul {f g : Series R α b} (hf : aug f = 1) (hg : aug g = 1)
    (h : Commute f g) :
    log (f*g) = log f + log g := by
  have hc := commute_log (commute_log h.symm).symm
  have he := exp_add hc
  rw [exp_log hf, exp_log hg] at he
  rw [← he, log_exp (by simp)]

@[simp] theorem log_inverse {f : Series R α b} (hf : aug f = 1) :
    log (Ring.inverse f) = -log f := by
  conv_lhs => rw [← exp_log hf, inverse_exp, log_exp (by simp)]

theorem exp_nsmul (n : ℕ) (f : Series R α b) :
    exp (n • f) = exp f ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, exp_add ((Commute.refl f).smul_left _), ih, pow_succ]

theorem log_pow {f : Series R α b} (hf : aug f = 1) (n : ℕ) :
    log (f^n) = n • log f := by
  conv_lhs => rw [← exp_log hf, ← exp_nsmul, log_exp (by simp)]

@[simp] theorem exp_apply_singleton (f : Series R α b) (i : α) :
    exp f [i] = f [i] := by
  rw [exp, univariate_apply]
  simp [Finset.sum_range_succ, pos_eq]

@[simp] theorem log_apply_singleton (f : Series R α b) (i : α) :
    log f [i] = f [i] := by
  rw [log, univariate_apply]
  simp [Finset.sum_range_succ, pos_eq]

omit [Algebra ℚ R] in
theorem X_pow (i : α) (n : ℕ) :
    (X i : Series R α b)^n = W (List.replicate n i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ih, List.replicate_succ, W_cons]

omit [Algebra ℚ R] in
theorem univariate_smul_X_apply [DecidableEq α]
    (a : ℕ → R) (r : R) (i : α) (l : List α) :
    univariate a (r • X i : Series R α b) l =
      if List.replicate l.length i = l ∧ b.Allows l.length then
        a l.length * r^l.length
      else 0 := by
  rw [univariate_apply, pos_of_aug_zero (by simp), sum_apply,
      Finset.sum_eq_single_of_mem l.length (by simp)]
  · simp [smul_pow, X_pow]
  · intro j _ hj
    have : List.replicate j i ≠ l := by rintro rfl; simp at hj
    simp [smul_pow, X_pow, this]

omit [Algebra ℚ R] in
theorem univariate_intertwine {f g u : Series R α b}
    (h : u * f = g * u) (ha : aug f = aug g) (a : ℕ → R) :
    u * univariate a f = univariate a g * u := by
  have hp : SemiconjBy u (pos f) (pos g) := by
    rw [pos_eq, pos_eq, ha]
    exact SemiconjBy.sub_right h (Algebra.commutes (aug g) u).symm
  refine trunc_ext fun n hn => ?_
  rewrite [map_mul, map_mul, trunc_univariate, trunc_univariate,
      univariate_fin, univariate_fin, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← trunc_pos, ← trunc_pos,
      ((hp.map (trunc hn)).pow_right i).eq]

theorem exp_intertwine {f g u : Series R α b}
    (h : u * f = g * u) (ha : aug f = aug g) :
    u * exp f = exp g * u := univariate_intertwine h ha _

theorem log_intertwine {f g u : Series R α b}
    (h : u * f = g * u) (ha : aug f = aug g) :
    u * log f = log g * u := univariate_intertwine h ha _

end OAI.NumberTheory.Transcendence.Curves.Series

end
end
end
