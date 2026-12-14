import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DirectionalCS
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DirectionalLoss

/-! Algebra of the two directional squares. The test is kept separate
from the long product so the final average over targets is available. -/
noncomputable section
namespace ShortAP.Directional
open Finset
open scoped BigOperators Classical

variable {m a b : ℕ}

def dup (A : Vec m → Fin a → ℤ) (c h : ℤ) (l : Vec m) (i : Bool × Fin a) : ℤ :=
  if i.1 then A l i.2 + c*h else A l i.2

def block {ι : Type} [Fintype ι] (A : ι → ℤ) (W : ℤ) (f : ℤ → ℝ) (x : ℤ) :=
  ∏ i, f (x+W*A i)

theorem block_dup (A : Vec m → Fin a → ℤ) {r : ℤ} (ha : LinearShift A r)
    (c h : ℤ) (l : Vec m) (W : ℤ) (f : ℤ → ℝ) (x : ℤ) :
    block (dup A (r-c) h l) W f x =
      block (A (move h l)) W f (x-W*(c*h)) * block (A l) W f x := by
  have he (i : Fin a) : x+W*(A l i + (r-c)*h) = x-W*(c*h) + W*A (move h l) i := by
    rw [ha]; ring
  unfold block
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [dup, ite_true, Bool.false_eq_true, ite_false, he]

def cutPair (J : Finset ℤ) (d : ℤ) := J.filter fun x => x-d ∈ J

def tag (a b : ℕ) : Finset (Bool × Bool ⊕ Bool × Fin a ⊕ Bool × Fin b) :=
  univ.image Sum.inl

theorem tag_ne (a b : ℕ) : (tag a b).Nonempty :=
  ⟨Sum.inl (false,false), mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩

structure Scheme (m a b : ℕ) where
  q : ℕ
  W : ℤ
  r : ℤ
  s : ℤ
  A : Vec m → Fin a → ℤ
  B : Vec m → Fin b → ℤ
  ν : ℤ → ℝ
  f : ℤ → ℝ
  E : Finset ℤ
  J : Finset ℤ
  U : Finset ℤ
  Y : Finset ℤ
  Z : ℝ
  L : ℝ
  C : ℝ
  mq : m ≤ 4
  na : a ≤ 2
  nb : b ≤ 4
  hq : 0 < q
  hr : |r| ≤ 2
  hs : |s| ≤ 2
  hA : LinearShift A r
  hB : LinearShift B s
  aShort : ∀ l ∈ box m q, ∀ i, |A l i| ≤ 10*(q:ℤ)
  bShort : ∀ l ∈ box m q, ∀ i, |B l i| ≤ 10*(q:ℤ)
  hf : ∀ x, 0 ≤ f x
  hν : ∀ x, f x ≤ ν x
  hZ : 0 < Z
  hC : 0 ≤ C
  hE : E.Nonempty
  hY : (Y.card : ℝ) ≤ 10*Z
  hsub : ∀ n ∈ E, ∀ x ∈ J, n-x ∈ Y
  hR : Cover q W r J U
  hS : Cover q W s J U
  mass : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ 16 →
    ∀ (F : ι → ℤ), (∀ i, |F i| ≤ 20*(q:ℤ)) →
      (∑ x ∈ U, ∏ i, (ν (x + W*F i) + 1)) ≤
        C * L^(Fintype.card ι - (univ.image F).card) * Z

namespace Scheme
variable (p : Scheme m a b)

def pair (h : ℤ) : Vec m → Bool × Fin b → ℤ := dup p.B (p.s-p.r) h

theorem pair_shift (h : ℤ) (l : Vec m) (k : ℤ) (i : Bool × Fin b) :
    p.pair h (move k l) i = p.pair h l i + p.s*k := by
  unfold pair dup
  rw [p.hB]
  split <;> ring

def dR (h : ℤ) := p.W*(p.r*h)
def dS (k : ℤ) := p.W*(p.s*k)

def overlap (h k : ℤ) := cutPair (cutPair p.J (p.dR h)) (p.dS k)

def kernel (l : Vec m) (h k x : ℤ) : ℝ :=
  ∏ i, if i ∈ tag a b then p.ν (x + p.W*formsS2 p.A p.B p.r p.s l h k i)-1
        else p.ν (x + p.W*formsS2 p.A p.B p.r p.s l h k i)

def Variance (δ : ℝ) : Prop :=
  ∀ l ∈ box m p.q, ∀ h k : ℤ, |h| ≤ (p.q:ℤ) → |k| ≤ (p.q:ℤ) →
    Function.Injective (formsS2 p.A p.B p.r p.s l h k) →
    (∑ y ∈ p.Y, (𝔼 n ∈ p.E, if n-y ∈ p.overlap h k then p.kernel l h k (n-y) else 0)^2)
      ≤ δ^2 * p.Z

def Admissible (D : Vec m → ℤ → ℝ) : Prop :=
  (∀ l y, |D l y| ≤ 3) ∧ (∀ l ∈ box m p.q, ∀ y, D l y ≠ 0 → nice p.A p.B l)

variable (D : Vec m → ℤ → ℝ)

def test (l : Vec m) (y : ℤ) := if l ∈ box m p.q then D l y else 0

def center (n : ℤ) (l : Vec m) (x : ℤ) : ℝ :=
  if x ∈ p.J then (p.ν x - 1) * p.test D l (n-x) else 0

def start (n : ℤ) (l : Vec m) (x : ℤ) : ℝ :=
  p.center D n l x * block (p.B l) p.W p.f x

def first (n h : ℤ) (l : Vec m) (x : ℤ) : ℝ :=
  weight p.A p.W p.ν l x *
    (p.start D n l x * p.start D n (move h l) (x-p.dR h))

def middle (n h : ℤ) (l : Vec m) (x : ℤ) : ℝ :=
  block (p.A l) p.W p.ν x *
    (p.center D n l x * p.center D n (move h l) (x-p.dR h))

def kept (n h : ℤ) (l : Vec m) (x : ℤ) : ℝ :=
  if h = 0 then 0 else weight (p.pair h) p.W p.f l x * p.middle D n h l x

def last (n h k : ℤ) (l : Vec m) (x : ℤ) : ℝ :=
  if h = 0 then 0 else weight (p.pair h) p.W p.ν l x *
    (p.middle D n h l x * p.middle D n h (move k l) (x-p.dS k))

def testPair (h : ℤ) (l : Vec m) (y : ℤ) : ℝ :=
  p.test D l y * p.test D (move h l) (y+p.dR h)

def testQuad (h k : ℤ) (l : Vec m) (y : ℤ) : ℝ :=
  p.testPair D h l y * p.testPair D h (move k l) (y+p.dS k)

variable {D} {l : Vec m} {n h k x : ℤ}

theorem center_mem (hc : p.center D n l x ≠ 0) :
    l ∈ box m p.q ∧ x ∈ p.J ∧ D l (n-x) ≠ 0 := by
  by_cases hx : x ∈ p.J
  · by_cases hl : l ∈ box m p.q
    · rw [center, ite_eq_left hx, test, ite_eq_left hl] at hc
      exact ⟨hl,hx,right_ne_zero_of_mul hc⟩
    · simp [center, test, hl] at hc
  · simp [center,hx] at hc

theorem center_A (hd : p.Admissible D) (hc : p.center D n l x ≠ 0) :
    Function.Injective (p.A l) := by
  obtain ⟨hl,_,hd'⟩ := p.center_mem hc
  have hi := hd.2 l hl _ hd'
  intro i j he
  exact Sum.inl.inj (Sum.inr.inj (hi (a₁ := Sum.inr (Sum.inl i))
    (a₂ := Sum.inr (Sum.inl j)) he))

theorem start_eq (hd : p.Admissible D) (n : ℤ) (hl : l ∈ box m p.q) (hx : x ∈ p.J) :
    weight p.A p.W p.f l x * p.start D n l x =
      target p.A p.B p.W p.ν p.f l x * D l (n-x) := by
  by_cases he : p.center D n l x = 0
  · rw [start,he,zero_mul,mul_zero]
    rw [center,ite_eq_left hx,test,ite_eq_left hl] at he
    unfold target
    rcases mul_eq_zero.mp he with he | he <;> simp [he]
  · rw [weight, ite_eq_left (p.center_A hd he), start, center, ite_eq_left hx, test, ite_eq_left hl]
    unfold block target
    ring

theorem first_eq (hd : p.Admissible D) (n h : ℤ) (l : Vec m) (x : ℤ) :
    p.first D n h l x = block (p.pair h l) p.W p.f x * p.middle D n h l x := by
  unfold first start middle
  by_cases he : p.center D n l x = 0
  · simp [he]
  rw [weight, ite_eq_left (p.center_A hd he),pair, block_dup p.B p.hB]
  unfold block dR
  ring


def deltaPair (h x : ℤ) : ℝ := (p.ν x-1)*(p.ν (x-p.dR h)-1)

theorem middle_eq (D : Vec m → ℤ → ℝ) (n h : ℤ) (l : Vec m) (x : ℤ) :
    p.middle D n h l x = if x ∈ cutPair p.J (p.dR h) then
      block (p.A l) p.W p.ν x * (p.deltaPair h x * p.testPair D h l (n-x)) else 0 := by
  by_cases hx : x ∈ p.J <;> by_cases hy : x-p.dR h ∈ p.J <;>
    simp only [cutPair, mem_filter, hx, hy, middle, center, deltaPair, testPair, ite_true,
      and_self, ite_false, and_false, false_and, mul_zero, zero_mul,
      show n - (x - p.dR h) = n-x+p.dR h by ring]
  ring

theorem kernel_eq (l : Vec m) (h k x : ℤ) :
    p.kernel l h k x = p.deltaPair h x * p.deltaPair h (x-p.dS k) *
      block (dup p.A (p.r-p.s) k l) p.W p.ν x * block (p.pair h l) p.W p.ν x := by
  have h₁ (i : Bool × Bool) : Sum.inl i ∈ tag a b := by simp [tag]
  have h₂ (i : Bool × Fin a ⊕ Bool × Fin b) : Sum.inr i ∉ tag a b := by simp [tag]
  unfold kernel
  rw [Fintype.prod_sum_type]
  simp only [h₁,h₂,ite_false,ite_true,formsS2, Sum.elim_inl, Sum.elim_inr, Fintype.prod_sum_type]
  change (∏ i : Bool × Bool, (p.ν (x + p.W*((if i.1 then -p.r*h else 0) +
    (if i.2 then -p.s*k else 0))) - 1)) * (block (dup p.A (p.r-p.s) k l) p.W p.ν x *
      block (p.pair h l) p.W p.ν x) = _
  rw [← mul_assoc]
  congr 2
  rw [Fintype.prod_prod_type, Fintype.prod_bool, Fintype.prod_bool, Fintype.prod_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false, add_zero, zero_add, mul_zero, deltaPair, dR, dS]
  ring_nf

theorem last_eq (D : Vec m → ℤ → ℝ) (n h k : ℤ) (l : Vec m) (x : ℤ) :
    p.last D n h k l x = if h ≠ 0 ∧ Function.Injective (p.pair h l) then
      (if x ∈ p.overlap h k then p.kernel l h k x else 0) *
        p.testQuad D h k l (n-x) else 0 := by
  by_cases hh : h = 0
  · simp [last,hh]
  by_cases hi : Function.Injective (p.pair h l)
  · have hm : x ∈ p.overlap h k ↔ x ∈ cutPair p.J (p.dR h) ∧
        x-p.dS k ∈ cutPair p.J (p.dR h) := mem_filter
    rw [last, ite_eq_right hh,weight,ite_eq_left hi, ite_eq_left (And.intro hh hi),
      middle_eq,middle_eq,kernel_eq,
      block_dup p.A p.hA, testQuad]
    rw [show n-(x-p.dS k) = n-x+p.dS k by ring]
    simp only [hm]
    unfold block dS
    by_cases hx : x ∈ cutPair p.J (p.dR h) <;>
      by_cases hy : x-p.W*(p.s*k) ∈ cutPair p.J (p.dR h) <;>
      simp only [hx, hy, ite_true, and_self, ite_false, and_false, false_and, mul_zero, zero_mul]
    ring
  · simp [last, weight, hi]

end Scheme
end ShortAP.Directional
