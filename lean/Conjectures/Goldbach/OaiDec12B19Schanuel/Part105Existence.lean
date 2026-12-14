import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.ModularLattice
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part052Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part055StepArrow
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part057Measurement
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part058DiskProducts
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part063MatrixAction
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part098Horizontal

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Fitting
section

/-!
# Fitting decomposition in a modular lattice

A `RankAdjunction` relates the rank defects of an image and a preimage. On an invariant
interval, equality of the images of an endomorphism and its square gives complementary image
and kernel. Invariant elements split along this pair.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

/-! ## Mixed joins -/

variable {X Y Z : Type*} [Lattice X] [Lattice Y] [Lattice Z]

/-- Two axes `i, j` spanning an interval from base `p` to top `b`. -/
structure Axes (p b i j : X) : Prop where
  inf : i ⊓ j = p
  sup : i ⊔ j = b

namespace Axes

variable {p b i j x y : X}

lemma symm (a : Axes p b i j) : Axes p b j i :=
  ⟨(inf_comm ..).trans a.inf, (sup_comm ..).trans a.sup⟩

lemma low (a : Axes p b i j) : p ≤ i := a.inf ▸ inf_le_left

lemma high (a : Axes p b i j) : i ≤ b := a.sup ▸ le_sup_left

lemma cross (a : Axes p b i j) (hx : p ≤ x) (hxi : x ≤ i)
    (hy : p ≤ y) (hyj : y ≤ j) : x ⊓ y = p :=
  (show x ⊓ y ≤ p from (inf_le_inf hxi hyj).trans_eq a.inf).antisymm (le_inf hx hy)

variable [IsModularLattice X] [IsModularLattice Y]

lemma weave (a : Axes p b i j) (hxi : x ≤ i)
    (hy : p ≤ y) (hyj : y ≤ j) :
    (x ⊔ j) ⊓ (i ⊔ y) = x ⊔ y := by
  rw [sup_inf_assoc_of_le _ (hxi.trans le_sup_left),
      inf_comm, sup_comm i, sup_inf_assoc_of_le _ hyj,
      a.inf, sup_eq_left.mpr hy]

lemma map_sup_axis (a : Axes p b i j) {f : X → Y} (mono : Monotone f)
    (hf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (a' : Axes (f p) (f b) (f i) (f j))
    (hx : p ≤ x) (hxi : x ≤ i) :
    f (x ⊔ j) = f x ⊔ f j := by
  calc
    _ = (f j ⊔ f i) ⊓ f (x ⊔ j) := by
      rw [a'.symm.sup, inf_eq_right.mpr
        (mono (sup_le (hxi.trans a.high) a.symm.high))]
    _ = _ := by
      rw [sup_inf_assoc_of_le _ (mono le_sup_right), inf_comm,
          ← hf, sup_inf_assoc_of_le _ hxi, a.symm.inf, sup_eq_left.mpr hx, sup_comm]

lemma map_sup (a : Axes p b i j) {f : X → Y} (mono : Monotone f)
    (hf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (a' : Axes (f p) (f b) (f i) (f j))
    (hx : p ≤ x) (hxi : x ≤ i) (hy : p ≤ y) (hyj : y ≤ j) :
    f (x ⊔ y) = f x ⊔ f y := by
  rw [← a.weave hxi hy hyj, hf, a.map_sup_axis mono hf a' hx hxi,
      sup_comm i, a.symm.map_sup_axis mono hf a'.symm hy hyj, sup_comm (f y)]
  exact a'.weave (mono hxi) (mono hy) (mono hyj)

lemma map_inf (a : Axes p b i j) {f : X → Y} (mono : Monotone f)
    (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (a' : Axes (f p) (f b) (f i) (f j))
    (hix : i ≤ x) (hx : x ≤ b) (hjy : j ≤ y) (hy : y ≤ b) :
    f (x ⊓ y) = f x ⊓ f y :=
  map_sup (X := Xᵒᵈ) (Y := Yᵒᵈ) (p := b) (b := p) (i := i) (j := j)
    ⟨a.sup,a.inf⟩ mono.dual hf ⟨a'.sup,a'.inf⟩ hx hix hy hjy

end Axes

/-! ## Length and defect -/

/-- Length score for an ordered lattice. Strict increase and valuation.
We don't build modularity into it. -/
structure Score (X H : Type*) [Lattice X] [AddCommGroup H] [PartialOrder H] where
  length : X → H
  strict : StrictMono length
  valn (x y : X) :
    length (x ⊔ y) + length (x ⊓ y) = length x + length y

variable {H : Type*} [AddCommGroup H] [PartialOrder H]

namespace Score

variable (s : Score X H) {x y : X}

def D (x y : X) : H := s.length (x ⊔ y) - s.length y

lemma join (x y : X) : s.D x y = s.length (x ⊔ y) - s.length y := rfl

lemma meet (x y : X) : s.D x y = s.length x - s.length (x ⊓ y) :=
  sub_eq_sub_iff_add_eq_add.mpr (s.valn _ _)

lemma mono : Monotone s.length := s.strict.monotone

lemma eq_of_le (h : x ≤ y) (h' : s.length y ≤ s.length x) : x = y :=
  by_contra fun hn => (s.strict (h.lt_of_ne hn)).not_ge h'

lemma zero : s.D x y = 0 ↔ x ≤ y := by
  rw [s.join, sub_eq_zero]
  exact ⟨fun h => sup_eq_right.mp (s.eq_of_le le_sup_right h.le).symm,
    fun h => congrArg _ (sup_eq_right.mpr h)⟩

lemma gap (h : y ≤ x) : s.D x y = s.length x - s.length y := by
  rw [s.join, sup_eq_left.mpr h]

lemma D_join (x y : X) : s.D (y ⊔ x) y = s.D x y := by
  rw [s.gap le_sup_left, sup_comm]; rfl

lemma D_meet (x y : X) : s.D x (x ⊓ y) = s.D x y := by
  rw [s.gap inf_le_left, s.meet]

variable [IsOrderedAddMonoid H]

lemma D_mono (h : x ≤ y) (z : X) : s.D x z ≤ s.D y z :=
  sub_le_sub_right (s.mono (sup_le_sup h le_rfl)) _

lemma D_anti (h : x ≤ y) (z : X) : s.D z y ≤ s.D z x := by
  rw [s.meet, s.meet]
  exact sub_le_sub_left (s.mono (inf_le_inf le_rfl h)) _

lemma eq_of_gap (h : x ≤ y) {p : X} (hp : p ≤ x)
    (h' : s.D y p ≤ s.D x p) : x = y := by
  rw [s.gap (hp.trans h), s.gap hp] at h'
  exact s.eq_of_le h ((sub_le_sub_iff_right _).mp h')

end Score

/-- Pair of adjoint arrows satisfying the rank identity. -/
structure RankAdjunction (s : Score X H) (t : Score Y H) where
  push : X → Y
  pull : Y → X
  rank (x : X) (y : Y) : t.D (push x) y = s.D x (pull y)

variable {s : Score X H} {t : Score Y H} {u : Score Z H}

namespace RankAdjunction

def one (s : Score X H) : RankAdjunction s s :=
  ⟨id,id, fun _ _ => rfl⟩

def comp (f : RankAdjunction t u) (g : RankAdjunction s t) : RankAdjunction s u :=
  ⟨fun x => f.push (g.push x), fun y => g.pull (f.pull y),
   fun _ _ => (f.rank ..).trans (g.rank ..)⟩

lemma one_push (x : X) : (one s).push x = x := rfl
lemma one_pull (x : X) : (one s).pull x = x := rfl
lemma comp_push (f : RankAdjunction t u) (g : RankAdjunction s t) (x : X) :
    (f.comp g).push x = f.push (g.push x) := rfl
lemma comp_pull (f : RankAdjunction t u) (g : RankAdjunction s t) (z : Z) :
    (f.comp g).pull z = g.pull (f.pull z) := rfl

variable (f : RankAdjunction s t)

lemma adj {x : X} {y : Y} : f.push x ≤ y ↔ x ≤ f.pull y := by
  rw [← t.zero, f.rank, s.zero]

lemma gc : GaloisConnection f.push f.pull := fun _ _ => f.adj

lemma unit (x : X) : x ≤ f.pull (f.push x) := f.adj.mp le_rfl

lemma counit (y : Y) : f.push (f.pull y) ≤ y := f.adj.mpr le_rfl

lemma ext {f g : RankAdjunction s t} (h : ∀ x, f.push x = g.push x) : f = g := by
  have k : f.pull = g.pull := funext (fun _ => f.gc.u_unique g.gc h)
  have := funext h
  cases f; cases g; cases this; cases k; rfl

lemma push_mono : Monotone f.push := f.gc.monotone_l

lemma pull_mono : Monotone f.pull := f.gc.monotone_u

lemma push_sup (x y : X) : f.push (x ⊔ y) = f.push x ⊔ f.push y :=
  f.gc.l_sup

lemma pull_inf (x y : Y) : f.pull (x ⊓ y) = f.pull x ⊓ f.pull y :=
  f.gc.u_inf

variable [IsOrderedAddMonoid H]

lemma push_le (x y : X) : t.D (f.push x) (f.push y) ≤ s.D x y :=
  (f.rank ..).trans_le (s.D_anti (f.unit y) x)

lemma pull_le (x y : Y) : s.D (f.pull x) (f.pull y) ≤ t.D x y :=
  (f.rank ..).symm.trans_le (t.D_mono (f.counit x) y)

lemma push_proj (x : X) (y : Y) :
    f.push (x ⊓ f.pull y) = f.push x ⊓ y := by
  refine t.eq_of_le (le_inf (f.push_mono inf_le_left) (f.adj.mpr inf_le_right)) ?_
  have h := f.push_le x (x ⊓ f.pull y)
  rw [s.D_meet, ← f.rank, t.gap (f.push_mono inf_le_left), t.meet] at h
  exact (sub_le_sub_iff_left _).mp h

lemma pull_proj (x : X) (y : Y) :
    f.pull (f.push x ⊔ y) = x ⊔ f.pull y := by
  refine Eq.symm (s.eq_of_gap (sup_le (f.adj.mp le_sup_left)
    (f.pull_mono le_sup_right)) le_sup_right ?_)
  rw [sup_comm, sup_comm x, s.D_join]
  exact (f.pull_le (y ⊔ f.push x) y).trans_eq ((t.D_join ..).trans (f.rank ..))

end RankAdjunction

/-- Sweep all the way across an interval, modulo its lower endpoint. -/
structure RankAdjunction.Reaches (f : RankAdjunction s s) (p i : X) : Prop where
  low : f.push p ≤ p
  sweeps : p ⊔ f.push i = i

namespace RankAdjunction.Reaches

variable {p i x : X} {f : RankAdjunction s s}

lemma le (h : f.Reaches p i) : p ≤ i := le_sup_left.trans_eq h.sweeps

lemma high (h : f.Reaches p i) : f.push i ≤ i := le_sup_right.trans_eq h.sweeps

lemma no_kernel (h : f.Reaches p i) : i ⊓ f.pull p = p := by
  have hp : p ≤ i ⊓ f.pull p := le_inf h.le (f.adj.mp h.low)
  have r := (s.D_join (f.push i) p).trans (f.rank i p)
  rw [h.sweeps, s.gap h.le, s.meet] at r
  exact (s.eq_of_le hp (sub_right_inj.mp r).ge).symm

lemma gap (h : f.Reaches p i) (hx : p ≤ x) (hxi : x ≤ i) :
    s.D (p ⊔ f.push x) p = s.D x p := by
  have hx' : x ⊓ f.pull p = p :=
    ((inf_le_inf hxi le_rfl).trans_eq h.no_kernel).antisymm (le_inf hx (f.adj.mp h.low))
  rw [s.D_join, f.rank, s.meet, hx', s.gap hx]

variable [IsOrderedAddMonoid H]

lemma recover (h : f.Reaches p i) (hx : p ≤ x) (hxi : x ≤ i)
    (hs : f.push x ≤ x) : p ⊔ f.push x = x :=
  s.eq_of_gap (sup_le hx hs) le_sup_left (h.gap hx hxi).ge

lemma strip (h : f.Reaches p i) (hx : p ≤ x) (hxi : x ≤ i)
    (hs : f.push x ≤ x) {y : X} (hyi : y ≤ i)
    (hy : f.push y ≤ x) : y ≤ x := by
  have h1 : x ≤ i ⊓ f.pull x := le_inf hxi (f.adj.mp hs)
  refine (le_inf hyi (f.adj.mp hy)).trans_eq (Eq.symm (s.eq_of_gap h1 hx ?_))
  rw [← h.gap (hx.trans h1) inf_le_left]
  exact s.D_mono (sup_le hx (f.adj.mpr inf_le_right)) p

end RankAdjunction.Reaches

/-- Stable image hypotheses. `j` is the kernel and `i` the image, stable
after squaring; all relative to interval `[p,b]`. -/
structure RankAdjunction.Fitting (f : RankAdjunction s s) (p b i j : X) : Prop where
  le : p ≤ b
  low : f.push p ≤ p
  high : f.push b ≤ b
  image_eq : p ⊔ f.push b = i
  kernel_eq : b ⊓ f.pull p = j
  square : p ⊔ f.push (f.push b) = i

namespace RankAdjunction.Fitting

variable {p b i j x : X} {f : RankAdjunction s s}

lemma reach (h : f.Fitting p b i j) : f.Reaches p i := by
  refine ⟨h.low, ?_⟩
  calc
    _ = p ⊔ f.push (p ⊔ f.push b) := by rw [h.image_eq]
    _ = i := by rw [f.push_sup, ← sup_assoc, sup_eq_left.mpr h.low, h.square]

lemma kills (h : f.Fitting p b i j) : f.push j ≤ p :=
  f.adj.mpr (h.kernel_eq ▸ inf_le_right)

lemma i_le (h : f.Fitting p b i j) : i ≤ b := h.image_eq ▸ sup_le h.le h.high

lemma inf (h : f.Fitting p b i j) : i ⊓ j = p := by
  rw [← h.kernel_eq, ← inf_assoc, inf_eq_left.mpr h.i_le]
  exact h.reach.no_kernel

variable [IsOrderedAddMonoid H]

lemma active (h : f.Fitting p b i j) (hp : p ≤ x) (hb : x ≤ b) (hs : f.push x ≤ x) :
    p ⊔ f.push x = x ⊓ i := by
  refine le_antisymm (le_inf (sup_le hp hs) ?_) ?_
  · exact (sup_le_sup le_rfl (f.push_mono hb)).trans_eq h.image_eq
  · calc
      _ = p ⊔ f.push (x ⊓ i) :=
        (h.reach.recover (le_inf hp h.reach.le) inf_le_right
          (le_inf ((f.push_mono inf_le_left).trans hs)
            ((f.push_mono inf_le_right).trans h.reach.high))).symm
      _ ≤ _ := sup_le_sup le_rfl (f.push_mono inf_le_left)

/-- Fitting splitting of every stable subobject. -/
lemma axes_of_self (h : f.Fitting p b i j) (hp : p ≤ x) (hb : x ≤ b) (hs : f.push x ≤ x) :
    Axes p x (x ⊓ i) (x ⊓ j) := by
  have hd : (x ⊓ i) ⊓ (x ⊓ j) = p := by
    rw [← inf_assoc, inf_eq_left.mpr inf_le_left, inf_assoc, h.inf, inf_eq_right.mpr hp]
  refine ⟨hd,s.eq_of_le (sup_le inf_le_left inf_le_left) ?_⟩
  have hr : s.D (x ⊓ i) p = s.D x j := by
    rw [← h.active hp hb hs, s.D_join, f.rank, s.meet, s.meet,
      ← h.kernel_eq, ← inf_assoc, inf_eq_left.mpr hb]
  have hr' : s.D (x ⊓ i) (x ⊓ j) = s.D x j := by
    rw [← hr, s.meet, hd, s.gap (le_inf hp h.reach.le)]
  rw [s.join, s.meet] at hr'
  exact (sub_left_inj.mp hr').ge

lemma axes (h : f.Fitting p b i j) : Axes p b i j := by
  have hj : j ≤ b := h.kernel_eq ▸ inf_le_left
  simpa only [inf_eq_right.mpr h.i_le, inf_eq_right.mpr hj] using
    h.axes_of_self h.le le_rfl h.high

end RankAdjunction.Fitting

namespace RankAdjunction.Reaches

variable {p i x : X} {f : RankAdjunction s s}

lemma one (hle : p ≤ i) : (RankAdjunction.one s).Reaches p i :=
  ⟨le_rfl,sup_eq_right.mpr hle⟩

lemma of_comp_right (g : RankAdjunction s s)
    (hr : (f.comp g).Reaches p i)
    (h₀ : f.push p ≤ p) (h₁ : f.push i ≤ i) (h₂ : g.push i ≤ i) :
    f.Reaches p i :=
  ⟨h₀,(sup_le hr.le h₁).antisymm
    (hr.sweeps.ge.trans (sup_le_sup le_rfl (f.push_mono h₂)))⟩

/-- The actual push, even before re-adjoining the lower endpoint,
preserves the gap in this situation. -/
lemma gap_push [IsOrderedAddMonoid H] (h : f.Reaches p i) (hx : p ≤ x) (hxi : x ≤ i) :
    s.D (f.push x) (f.push p) = s.D x p := by
  refine (f.push_le ..).antisymm ?_
  rw [← h.gap hx hxi, s.D_join]
  exact s.D_anti h.low _

end RankAdjunction.Reaches

variable [IsOrderedAddMonoid H]

namespace RankAdjunction

/-- Exact gap after pull implies a push recovery formula. -/
lemma regrow (f : RankAdjunction s t) {p x : Y} (hle : p ≤ x)
    (h : s.D (f.pull x) (f.pull p) = t.D x p) :
    p ⊔ f.push (f.pull x) = x := by
  refine t.eq_of_gap (sup_le hle (f.counit _)) le_sup_left ?_
  rw [t.D_join, f.rank, h]

variable {X' : Type*} [Lattice X'] {s' : Score X' H}

/-- Transfer push equality through a commuting square when the
source pull preserves a gap. -/
lemma base_change
    (f : RankAdjunction s t) (f' : RankAdjunction s' u)
    (q : RankAdjunction s' s) (r : RankAdjunction u t)
    (hs : f.comp q = r.comp f') {p x : X} {b : Y}
    (hpx : p ≤ x) (hfb : f.push p = b)
    (hr : s'.D (q.pull x) (q.pull p) = s.D x p) :
    r.pull b ⊔ f'.push (q.pull x) = r.pull (f.push x) := by
  subst b
  symm
  conv => lhs; rw [← q.regrow hpx hr]
  rw [f.push_sup, ← comp_push, hs, comp_push, sup_comm, r.pull_proj, sup_comm]

end RankAdjunction

/-! ## Resolution: internal gap preservation from endpoint preservation -/

namespace Score

/-- Preservation from endpoints to inner subintervals in a length-
nonexpansive map. -/
lemma interior (g : X → Y) (hg : Monotone g) (hne : ∀ x y, t.D (g x) (g y) ≤ s.D x y)
    {b p : X} (hend : t.D (g b) (g p) = s.D b p)
    {i j : X} (hp : p ≤ j) (hle : j ≤ i) (hb : i ≤ b) :
    t.D (g i) (g j) = s.D i j := by
  have mono {x y : X} (h : x ≤ y) :
      s.length x - t.length (g x) ≤ s.length y - t.length (g y) := by
    have := hne y x
    rw [t.gap (hg h), s.gap h] at this
    rw [sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le] at this ⊢
    rwa [add_comm _ (t.length (g y))]
  have conv' {x y : X} (h : x ≤ y) :
      t.D (g y) (g x) = s.D y x ↔ s.length y - t.length (g y) = s.length x - t.length (g x) := by
    rw [t.gap (hg h), s.gap h, eq_comm, sub_eq_sub_iff_add_eq_add,
      sub_eq_sub_iff_add_eq_add, add_comm (s.length x)]
  exact (conv' hle).mpr (le_antisymm
    ((mono hb).trans (((conv' (hp.trans (hle.trans hb))).mp hend).le.trans (mono hp)))
    (mono hle))

end Score

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.BoundedObject
section

/-!
# The lattice of bounded states

States bounded between levels zero and one form a modular lattice with a length valuation.
Matrix images and preimages define a rank adjunction. `MatrixLaws` records how these maps
interact with composition, conjugation and scalar multiplication.
-/

section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Matrix Growth
open scoped Alphabet

variable [StateSpace.Facts] {ι : Type} {M : DigitScale ι}

structure BoundedObject (M : DigitScale ι) (I : Type) [Fintype I] [DecidableEq I] where
  val : FullRegister M I
  band : val.Band 0 1

variable {I J L : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

namespace BoundedObject

lemma ext {x y : BoundedObject M I} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

instance : LE (BoundedObject M I) := ⟨fun x y => x.val ≤ y.val⟩
instance : LT (BoundedObject M I) := ⟨fun x y => x.val < y.val⟩
instance : Max (BoundedObject M I) := ⟨fun x y => ⟨_, x.band.sup y.band⟩⟩
instance : Min (BoundedObject M I) := ⟨fun x y => ⟨_, x.band.inf y.band⟩⟩

instance : Lattice (BoundedObject M I) :=
  Function.Injective.lattice val (@ext _ _ _ _ _ _) Iff.rfl
    Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : IsModularLattice (BoundedObject M I) where
  sup_inf_le_assoc_of_le {_} b {_} h := IsModularLattice.sup_inf_le_assoc_of_le b.val h

lemma sup_val (x y : BoundedObject M I) : (x ⊔ y).val = x.val ⊔ y.val := rfl

lemma inf_val (x y : BoundedObject M I) : (x ⊓ y).val = x.val ⊓ y.val := rfl

def score : Score (BoundedObject M I) (RealGerm M.U) where
  length x := x.val.length
  strict := fun _ _ h => LimitState.length_strictMono h
  valn x y := (add_comm ..).trans (LimitState.valuation x.val y.val)

lemma length_val (x : BoundedObject M I) : x.val.length = score.length x := rfl

lemma D_val (x y : BoundedObject M I) : x.val.D y.val = score.D x y :=
  LimitState.D_via_sup x.val y.val

class MatrixBounds (M : DigitScale ι) : Prop where
  q_quasi {I J : Type} [Finite I] [Finite J] (g : Matrix J I (UltraGerm M.U ℂ)) :
    M.toScale.QuasiAdditive (Register.q M.width g)
  lineup_band {I : Type} [Fintype I] [DecidableEq I] (x : I → BoundedObject M Unit) :
    (Register.lineup (fun i => (x i).val)).Band 0 1

section Basic
variable [MatrixBounds M]

def lineup (x : I → BoundedObject M Unit) : BoundedObject M I :=
  ⟨_, MatrixBounds.lineup_band x⟩

def repeatAt (x : BoundedObject M Unit) (I : Type) [Fintype I] [DecidableEq I] : BoundedObject M I :=
  lineup (fun _ => x)

omit [MatrixBounds M] in
def bar (x : BoundedObject M I) : BoundedObject M I :=
  ⟨_, Register.band_conj x.band⟩

private lemma rank {B : ScaledFamily ι} {X Y : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
    {f : ∀ i, Y i → X i} (hf : B.QuasiAdditive f) {x : LimitState B X} {y : LimitState B Y}
    (hx : x.Band 0 1) (hy : y.Band 0 1) :
    (LimitState.back f 0 x).D y = x.D (LimitState.forward f 1 y) :=
  le_antisymm
    ((LimitState.D_anti_right ((LimitState.map_forward hf 1 y).back_le hy.lower) _).trans (LimitState.D_back hf ..))
    ((LimitState.D_mono_left ((LimitState.map_back hf 0 x).le_forward hx.upper) _).trans (LimitState.D_forward hf ..))

def wire (M : DigitScale ι) [MatrixBounds M] (g : Matrix J I (UltraGerm M.U ℂ)) :
    RankAdjunction (score (M := M) (I := I)) (score (I := J) (M := M)) where
  push x := ⟨Register.push g x.val, x.band.back (MatrixBounds.q_quasi g)⟩
  pull y := ⟨Register.pull g y.val, y.band.forward (MatrixBounds.q_quasi g)⟩
  rank x y := by
    rw [← D_val, ← D_val]
    exact rank (MatrixBounds.q_quasi g) x.band y.band

def shaft (M : DigitScale ι) [MatrixBounds M] (I : Type) [Fintype I] [DecidableEq I] (z : UltraGerm M.U ℂ) :
    RankAdjunction (score (M := M) (I := I)) (score (I := I) (M := M)) :=
  wire M (z • 1)

def Maxwell (x : BoundedObject M I) : Prop :=
  ∀ z : UltraGerm M.U ℂ, M.K.log.Sub z → (shaft M I z).push x ≤ x

lemma wire_le {g : Matrix J I (UltraGerm M.U ℂ)} {x : BoundedObject M I} {y : BoundedObject M J} :
    (wire M g).push x ≤ y ↔ Register.Arrow g x.val y.val :=
  (LimitState.back_le (MatrixBounds.q_quasi g)).trans (and_iff_right y.band.lower)

lemma maxwell_iff {x : BoundedObject M I} : x.Maxwell ↔ Register.Maxwell M x.val :=
  by rw [Register.maxwell_iff]; exact forall₂_congr (fun _ _ => wire_le)

lemma wire_push_val (g : Matrix J I (UltraGerm M.U ℂ)) (x : BoundedObject M I) :
    ((wire M g).push x).val = Register.push g x.val := rfl

lemma wire_pull_val (g : Matrix J I (UltraGerm M.U ℂ)) (y : BoundedObject M J) :
    ((wire M g).pull y).val = Register.pull g y.val := rfl

omit [MatrixBounds M] in
lemma bar_val (x : BoundedObject M I) : x.bar.val = Register.conj x.val := rfl

lemma lineup_val (x : I → BoundedObject M Unit) :
    (lineup x).val = Register.lineup fun i => (x i).val := rfl

end Basic

lemma bar_bar (x : BoundedObject M I) : x.bar.bar = x :=
  ext (Register.conj_conj _)

lemma bar_length (x : BoundedObject M I) : score.length x.bar = score.length x :=
  Register.length_conj x.val

lemma bar_mono {x y : BoundedObject M I} (h : x ≤ y) : x.bar ≤ y.bar :=
  Register.conj_mono (show x.val ≤ y.val from h)

lemma bar_sup (x y : BoundedObject M I) : (x ⊔ y).bar = x.bar ⊔ y.bar :=
  ext (Register.conj_sup x.val y.val)

lemma bar_inf (x y : BoundedObject M I) : (x ⊓ y).bar = x.bar ⊓ y.bar :=
  ext (Register.conj_inf x.val y.val)

lemma bar_le {x y : BoundedObject M I} : x.bar ≤ y ↔ x ≤ y.bar :=
  Register.conj_le_iff

/-- Real entries. -/
def RealEntries {I J : Type} {u : Ultrafilter ι} (g : Matrix J I (UltraGerm u ℂ)) : Prop :=
  ∀ j i, ∃ f : ι → ℝ, g j i = seqGerm u (fun k => (f k : ℂ))

class MatrixLaws (M : DigitScale ι) : Prop extends MatrixBounds M where
  wire_one {I : Type} [Fintype I] [DecidableEq I] : wire M (1 : Matrix I I _) = RankAdjunction.one _
  wire_mul {I J L : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    {g : Matrix L J (UltraGerm M.U ℂ)} {h : Matrix J I (UltraGerm M.U ℂ)}
    (hg : M.Small g) (hh : M.Small h) :
    wire M (g*h) = (wire M g).comp (wire M h)
  wire_lineup {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {g : Matrix J I (UltraGerm M.U ℂ)} {x : I → BoundedObject M Unit} {y : J → BoundedObject M Unit}
    (h : ∀ i j, (shaft M Unit (g j i)).push (x i) ≤ y j) :
    (wire M g).push (lineup x) ≤ lineup y
  shaft_lineup {I : Type} [Fintype I] [DecidableEq I]
    (z : UltraGerm M.U ℂ) (x : I → BoundedObject M Unit) :
    (shaft M I z).push (lineup x) = lineup (fun i => (shaft M Unit z).push (x i))
  lineup_mono {I : Type} [Fintype I] [DecidableEq I] : Monotone (lineup (M := M) (I := I))
  lineup_length {I : Type} [Fintype I] [DecidableEq I] (x : I → BoundedObject M Unit) :
    score.length (lineup x) = ∑ i, score.length (x i)
  lineup_sup {I : Type} [Fintype I] [DecidableEq I] (x y : I → BoundedObject M Unit) :
    lineup x ⊔ lineup y = lineup fun i => x i ⊔ y i
  lineup_inf {I : Type} [Fintype I] [DecidableEq I] (x y : I → BoundedObject M Unit) :
    lineup x ⊓ lineup y = lineup fun i => x i ⊓ y i
  marker_lineup {I : Type} [Fintype I] [DecidableEq I] (x : BoundedObject M Unit)
    (hx : x.val = FullRegister.marker M Unit) :
    (repeatAt x I).val = FullRegister.marker M I
  bar_lineup {I : Type} [Fintype I] [DecidableEq I] (x : I → BoundedObject M Unit) :
    (lineup x).bar = lineup (fun i => (x i).bar)
  maxwell_bar {I : Type} [Fintype I] [DecidableEq I] {x : BoundedObject M I} : x.Maxwell → x.bar.Maxwell
  bar_push {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {g : Matrix J I (UltraGerm M.U ℂ)} (hg : RealEntries g) (x : BoundedObject M I) :
    (wire M g).push x.bar = ((wire M g).push x).bar
  tight_kill {x y : BoundedObject M Unit} (hx : FullRegister.Tight x.val) (hy : FullRegister.Tight y.val)
    {z : UltraGerm M.U ℂ} (hz : M.K.Tiny z) : (shaft M Unit z).push x ≤ y

omit [StateSpace.Facts] in
lemma shaft_small (I : Type) [DecidableEq I] {z : UltraGerm M.U ℂ} (hz : M.K.log.Sub z) :
    M.Small (z • (1 : Matrix I I (UltraGerm M.U ℂ))) := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  exact hz.mul (LogScale.All.sub_one i j)

open MatrixLaws

variable [MatrixLaws M]
variable {g : Matrix J I (UltraGerm M.U ℂ)}

lemma shaft_one : shaft M I 1 = RankAdjunction.one _ := by
  rw [shaft, one_smul, wire_one]

lemma shaft_mul {z t : UltraGerm M.U ℂ} (hz : M.K.log.Sub z) (ht : M.K.log.Sub t) :
    shaft M I (z*t) = (shaft M I z).comp (shaft M I t) := by
  unfold shaft
  rw [← wire_mul (shaft_small _ hz) (shaft_small _ ht), Matrix.smul_mul, Matrix.one_mul,
    smul_smul]

lemma shaft_wire {z : UltraGerm M.U ℂ} (hz : M.K.log.Sub z) (hg : M.Small g) :
    (shaft M J z).comp (wire M g) = (wire M g).comp (shaft M I z) := by
  unfold shaft
  rw [← wire_mul (shaft_small _ hz) hg, ← wire_mul hg (shaft_small _ hz),
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

lemma pull_bar (hg : RealEntries g) (y : BoundedObject M J) :
    (wire M g).pull y.bar = ((wire M g).pull y).bar :=
  le_antisymm
    (bar_le.mp ((wire M g).adj.mp (by
      rw [bar_push hg, bar_le]
      exact (wire M g).counit _)))
    ((wire M g).adj.mp (by
      rw [bar_push hg]
      exact bar_mono ((wire M g).counit _)))

lemma repeat_mono {x y : BoundedObject M Unit} (h : x ≤ y) :
    x.repeatAt I ≤ y.repeatAt I :=
  lineup_mono (fun _ => h)

lemma repeat_bar (x : BoundedObject M Unit) :
    (x.repeatAt I).bar = x.bar.repeatAt I :=
  bar_lineup _

lemma axes_repeat {p b i j : BoundedObject M Unit} (a : Axes p b i j) :
    Axes (p.repeatAt I) (b.repeatAt I) (i.repeatAt I) (j.repeatAt I) :=
  ⟨by unfold repeatAt; rw [lineup_inf, ← a.inf],
   by unfold repeatAt; rw [lineup_sup, ← a.sup]⟩

lemma reaches_repeat {p i : BoundedObject M Unit} {z : UltraGerm M.U ℂ}
    (h : (shaft M Unit z).Reaches p i) :
    (shaft M I z).Reaches (p.repeatAt I) (i.repeatAt I) where
  low := by
    unfold repeatAt
    rw [shaft_lineup]
    exact lineup_mono (fun _ => h.low)
  sweeps := by
    unfold repeatAt
    rw [shaft_lineup, lineup_sup]
    simp_rw [h.sweeps]

namespace Maxwell

variable {x x' : BoundedObject M I} {y : BoundedObject M J}

lemma sup (hx : x.Maxwell) (hx' : x'.Maxwell) : (x ⊔ x').Maxwell := by
  intro z hz
  rw [RankAdjunction.push_sup]
  exact sup_le_sup (hx z hz) (hx' z hz)

lemma inf (hx : x.Maxwell) (hx' : x'.Maxwell) : (x ⊓ x').Maxwell := by
  intro z hz
  exact le_inf (((shaft M I z).push_mono inf_le_left).trans (hx z hz))
    (((shaft M I z).push_mono inf_le_right).trans (hx' z hz))

lemma push (hx : x.Maxwell) (hg : M.Small g) : ((wire M g).push x).Maxwell := by
  intro z hz
  rw [← RankAdjunction.comp_push, shaft_wire hz hg, RankAdjunction.comp_push]
  exact (wire M g).push_mono (hx z hz)

lemma pull (hy : y.Maxwell) (hg : M.Small g) : ((wire M g).pull y).Maxwell := by
  intro z hz
  rw [RankAdjunction.adj, ← RankAdjunction.comp_pull, ← shaft_wire hz hg, RankAdjunction.comp_pull]
  exact (wire M g).pull_mono ((shaft M J z).adj.mp (hy z hz))

lemma lineup {x : I → BoundedObject M Unit} (hx : ∀ i, (x i).Maxwell) : (lineup x).Maxwell := by
  intro z hz
  rw [shaft_lineup]
  exact lineup_mono (fun i => hx i z hz)

lemma monotone_factor (hx : x.Maxwell) {z t : UltraGerm M.U ℂ}
    (hz : M.K.log.Sub z) (ht : M.K.log.Sub t) :
    (shaft M I (t*z)).push x ≤ (shaft M I z).push x := by
  rw [mul_comm, shaft_mul hz ht, RankAdjunction.comp_push]
  exact (shaft M I z).push_mono (hx t ht)

lemma anti_factor (hx : x.Maxwell) {z t : UltraGerm M.U ℂ}
    (hz : M.K.log.Sub z) (ht : M.K.log.Sub t) :
    (shaft M I z).pull x ≤ (shaft M I (t*z)).pull x := by
  rw [shaft_mul ht hz, RankAdjunction.comp_pull]
  exact (shaft M I z).pull_mono ((shaft M I t).adj.mp (hx t ht))

variable {x : BoundedObject M Unit}

lemma repeat_push_le (hx : x.Maxwell) (hg : M.Small g) :
    (wire M g).push (x.repeatAt I) ≤ x.repeatAt J :=
  wire_lineup (fun i j => hx _ (hg j i))

end Maxwell

/-- Wire matrix with a small section. -/
structure Onto (g : Matrix J I (UltraGerm M.U ℂ)) : Prop where
  small : M.Small g
  split : ∃ f : Matrix I J (UltraGerm M.U ℂ), M.Small f ∧ g * f = 1

/-- Wire matrix with a small retraction. -/
structure Into (g : Matrix J I (UltraGerm M.U ℂ)) : Prop where
  small : M.Small g
  split : ∃ f : Matrix I J (UltraGerm M.U ℂ), M.Small f ∧ f * g = 1

lemma Onto.repeat_push (h : Onto g) {x : BoundedObject M Unit} (hx : x.Maxwell) :
    (wire M g).push (x.repeatAt I) = x.repeatAt J := by
  refine (hx.repeat_push_le h.small).antisymm ?_
  obtain ⟨f,hf,e⟩ := h.split
  have z := (wire M g).push_mono (hx.repeat_push_le hf)
  rwa [← RankAdjunction.comp_push, ← wire_mul h.small hf, e, wire_one, RankAdjunction.one_push] at z

lemma Into.repeat_pull (h : Into g) {x : BoundedObject M Unit} (hx : x.Maxwell) :
    (wire M g).pull (x.repeatAt J) = x.repeatAt I := by
  refine le_antisymm ?_ ((wire M g).adj.mp (hx.repeat_push_le h.small))
  obtain ⟨f,hf,e⟩ := h.split
  have z := (wire M g).pull_mono ((wire M f).adj.mp (hx.repeat_push_le hf))
  rwa [← RankAdjunction.comp_pull, ← wire_mul hf h.small, e, wire_one, RankAdjunction.one_pull] at z

omit [MatrixLaws M] in
lemma realized_D {x y : BoundedObject M I} {c : ℝ} (h : score.D x y ≤ algebraMap ℝ _ c) :
    algebraMap ℝ _ (score.D x y).toReal = score.D x y := by
  have hn : algebraMap ℝ _ 0 ≤ score.D x y := by
    rw [map_zero, ← D_val]
    exact LimitState.D_nonneg ..
  rw [← D_val] at *
  unfold LimitState.D at *
  rw [← LimitState.defect_rep] at *
  exact (trim_bounded hn h).symm

end BoundedObject

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Filtration
section

/-!
# Active filtrations and measurement existence

An `ActiveFiltration` has unit length increments, a uniform lower bound on the active
contribution and an interpolation property for horizontal discs. For each degree bound,
`MeasurementExistence` excludes a countable set of exponents. At any remaining positive
exponent below the reserve exponent, every sufficiently large radius admits a measurement.
-/

section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Growth
open scoped Alphabet

/-- Ladder. Costs here are per single complex-slot layer before meeting the
conjugate, so step length 1. Reserve activation minimum η uses test
exp(−K^β). -/
structure ActiveFiltration [StateSpace.Facts] {ι : Type} (M : DigitScale ι) (β η : ℝ) where
  p : ℕ → FullRegister M Unit
  zero : p 0 = FullRegister.marker M Unit
  anti : Antitone p
  band : ∀ j, (p j).Band 0 1
  cost : ∀ j, (p j).length - (p (j+1)).length = 1
  maxwell : ∀ j, Register.Maxwell M (p j)
  tight : ∀ j, FullRegister.Tight (p j)
  transverse : ∀ j, p j ⊔ Register.conj (p j) = p 0
  resolved : ∀ j, Signs.Resolved (p j ⊓ Register.conj (p j)) (p 0)
  active : ∀ (lo : 0 < β) (j : ℕ), algebraMap ℝ _ η ≤
    Signs.active (p (j+1)) (p j) ((M.K.pow β lo).shade 1)
  disc {I : Type} [Fintype I] [DecidableEq I] (b : HorizontalDisc M.U I) :
    Disc (fun z => Register.push (b.see z).val (Register.lineup fun i => p (b.degree i)))

/-- Assembly: the ignition theorem, from any suitable ladder to
measurements. The order of choices allows simultaneously using finitely
many ladders. -/
class MeasurementExistence : Prop where
  measure [StateSpace.Facts] {ι : Type} {M : DigitScale ι} {β' η : ℝ}
    (l : ActiveFiltration M β' η) (h' : β' < 1) (N : ℕ) :
    ∃ bad : Set ℝ, bad.Countable ∧
      ∀ β, ∀ lo : 0 < β, β < β' → β ∉ bad →
        ∀ᶠ R in atTop,
          Nonempty (Measurement M.toScaledFamily M.K (M.K.pow β lo) N R η)

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Splitting
section

/-!
# Splitting a filtration at a generic exponent

At a generic exponent, positive powers of the decaying scalar induce the same image and kernel
on the chosen interval. The Fitting decomposition separates the active and dormant parts.
Their lengths determine the contribution of each filtration step.
-/

section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Matrix Growth
open BoundedObject BoundedObject.MatrixLaws Mode
open scoped Alphabet

variable [StateSpace.Facts] {ι : Type} {M : DigitScale ι}
variable [MatrixLaws M] {S : LogScale M.U} {N : ℕ}

/-- For a suitable pair of panels, outside countably many exponents,
one has the Fitting hypotheses for fixed image and kernel and all
positive powers of the activating scalar. -/
lemma generic_fitting {p b : BoundedObject M Unit} (hp : p.Maxwell) (hb : b.Maxwell)
    (hle : p ≤ b) {c : ℝ} (hc : score.D b p ≤ algebraMap ℝ _ c) :
    ∃ E : Set ℝ, E.Countable ∧
      ∀ β, ∀ lo : 0 < β, β < 1 → β ∉ E →
        ∃ i j, ∀ a, 0 < a →
          (shaft M Unit ((M.K.pow β lo).shade a)).Fitting p b i j := by
  let read (z : UltraGerm M.U ℂ) := score.D ((shaft M Unit z).push b) p
  have realized {z : UltraGerm M.U ℂ} (h : M.K.log.Sub z) :
      algebraMap ℝ _ (read z).toReal = read z :=
    realized_D ((score.D_mono (hb _ h) p).trans hc)
  obtain ⟨E,hE,const⟩ := LogScale.generic_shade (K := M.K)
    (fun z => (read z).toReal)
    (fun x y hx hy => by
      rw [← algebraMap_le_algebraMap (β := RealGerm M.U), realized (hy.mul hx), realized hx]
      exact score.D_mono (hb.monotone_factor hx hy) _)
  refine ⟨E,hE,?_⟩
  intro β lo hi hβ
  let R := M.K.pow β lo
  have hs : IntermediateScale M.K R := IntermediateScale.pow M.K lo hi
  have sub {a} (ha : 0 < a) := LogScale.shade_sub hs ha
  let f (a : ℝ) := shaft M Unit (R.shade a)
  let i (a : ℝ) := p ⊔ (f a).push b
  let j (a : ℝ) := b ⊓ (f a).pull p
  have constant {a} (ha : 0 < a) : read (R.shade a) = read (R.shade 1) := by
    rw [← realized (sub ha), ← realized (sub one_pos)]
    exact congrArg _ (const β hβ lo hi _ ha)
  have cmp {a d} (ha : 0 < a) (ad : a ≤ d) : i d = i a ∧ j d = j a := by
    have eq := (constant ha).trans (constant (ha.trans_le ad)).symm
    obtain ⟨t,ht,ht'⟩ := LogScale.shade_factor hs ad
    constructor
    · have le : i d ≤ i a := by
        unfold i f
        rw [ht']
        exact sup_le_sup le_rfl (hb.monotone_factor (sub ha) ht)
      refine score.eq_of_gap le (p := p) le_sup_left ?_
      unfold i
      rw [score.D_join, score.D_join]
      exact eq.le
    · have le : j a ≤ j d := by
        unfold j f
        rw [ht']
        exact inf_le_inf le_rfl (hp.anti_factor (sub ha) ht)
      unfold read at eq
      rw [RankAdjunction.rank, RankAdjunction.rank, score.meet, score.meet, sub_right_inj] at eq
      exact (score.eq_of_le le eq.ge).symm
  have cmp' {a} (ha : 0 < a) : i a = i 1 ∧ j a = j 1 := by
    rcases le_total 1 a with h|h
    · exact cmp one_pos h
    · exact ⟨(cmp ha h).1.symm,(cmp ha h).2.symm⟩
  refine ⟨i 1, j 1, fun a ha =>
    ⟨hle, hp _ (sub ha), hb _ (sub ha), (cmp' ha).1, (cmp' ha).2, ?_⟩⟩
  rw [← RankAdjunction.comp_push, ← shaft_mul (sub ha) (sub ha), ← LogScale.shade_add]
  exact (cmp' (add_pos ha ha)).1

/-- Ladder with fitting hypotheses at a suitable scale and depth already
chosen. -/
structure SplitFiltration (M : DigitScale ι) [MatrixLaws M] (S : LogScale M.U) (N : ℕ) where
  mid : IntermediateScale M.K S
  p : ℕ → BoundedObject M Unit
  axis : Mode → BoundedObject M Unit
  anti : Antitone p
  degree (n : ℕ) : score.length (p 0) - score.length (p n) = n
  maxwell (n : ℕ) : (p n).Maxwell
  tight (n : ℕ) : FullRegister.Tight (p n).val
  transv (n : ℕ) : p n ⊔ (p n).bar = p 0
  fitting {a} (ha : 0 < a) :
    (shaft M Unit (S.shade a)).Fitting (p N) (p 0) (axis active) (axis dormant)

namespace SplitFiltration

variable (s : SplitFiltration M S N)

lemma axes : Axes (s.p N) (s.p 0) (s.axis active) (s.axis dormant) :=
  (s.fitting one_pos).axes

lemma bar_zero : (s.p 0).bar = s.p 0 := by
  have h := le_sup_right.trans_eq (s.transv 0)
  exact h.antisymm (bar_le.mp h)

lemma bar_axes (n : ℕ) : Axes (s.p n ⊓ (s.p n).bar) (s.p 0) (s.p n) (s.p n).bar :=
  ⟨rfl,s.transv n⟩

variable (m : Mode)

lemma le_axis : s.p N ≤ s.axis m := by
  cases m
  · exact s.axes.low
  · exact s.axes.symm.low

lemma axis_le : s.axis m ≤ s.p 0 := by
  cases m
  · exact s.axes.high
  · exact s.axes.symm.high

lemma axis_maxwell : (s.axis m).Maxwell := by
  have h := shaft_small Unit (LogScale.shade_sub s.mid one_pos)
  cases m
  · rw [← (s.fitting one_pos).image_eq]
    exact (s.maxwell _).sup ((s.maxwell _).push h)
  · rw [← (s.fitting one_pos).kernel_eq]
    exact (s.maxwell _).inf ((s.maxwell _).pull h)

lemma reaches {a} (ha : 0 < a) :
    (shaft M Unit (m.shade S a)).Reaches (s.p N) (s.axis m) := by
  cases m
  · exact (s.fitting ha).reach
  · rw [shade, shaft_one]
    exact .one (s.le_axis _)

lemma kill {z : UltraGerm M.U ℂ} (hz : m.Noise M.K S z) :
    (shaft M Unit z).push (s.axis m) ≤ s.p N := by
  cases m
  · exact ((shaft M Unit z).push_mono (s.axis_le active)).trans
      (tight_kill (s.tight _) (s.tight _) hz)
  · obtain ⟨a,ha,y,hy,rfl⟩ := LogScale.Good.factor_shade hz
    have h := (hy.stepDn s.mid.lower).toLow.toSub
    rw [shaft_mul h (LogScale.shade_sub s.mid ha), RankAdjunction.comp_push]
    exact ((shaft M Unit y).push_mono (s.fitting ha).kills).trans (s.maxwell _ _ h)

/-- Degree on one of the axes. -/
def row (n : ℕ) : BoundedObject M Unit :=
  s.p n ⊓ s.axis m

lemma row_anti : Antitone (s.row m) := fun _ _ h => inf_le_inf (s.anti h) le_rfl

lemma row_high (n : ℕ) : s.row m n ≤ s.axis m := inf_le_right

lemma row_low {n : ℕ} (hn : n ≤ N) : s.p N ≤ s.row m n :=
  le_inf (s.anti hn) (s.le_axis _)

lemma row_zero : s.row m 0 = s.axis m :=
  inf_eq_right.mpr (s.axis_le _)

lemma row_maxwell (n : ℕ) : (s.row m n).Maxwell :=
  (s.maxwell _).inf (s.axis_maxwell _)

lemma rows {n : ℕ} (hn : n ≤ N) :
    Axes (s.p N) (s.p n) (s.row active n) (s.row dormant n) :=
  (s.fitting one_pos).axes_of_self (s.anti hn) (s.anti (Nat.zero_le _))
    (s.maxwell _ _ (LogScale.shade_sub s.mid one_pos))

/-! ## Measurement the rows -/

def toll (n : ℕ) : RealGerm M.U :=
  score.length (s.axis m) - score.length (s.row m n)

lemma toll_zero : s.toll m 0 = 0 := by
  rw [toll, s.row_zero, sub_self]

lemma toll_nonneg (n : ℕ) : 0 ≤ s.toll m n :=
  sub_nonneg.mpr (score.mono (s.row_high ..))

lemma toll_mono : Monotone (s.toll m) :=
  fun _ _ h => sub_le_sub_left (score.mono (s.row_anti m h)) _

lemma tolls {n : ℕ} (hn : n ≤ N) :
    s.toll active n + s.toll dormant n = n := by
  rw [toll, toll, ← add_sub_add_comm,
    ← score.valn, ← score.valn (s.row _ n), s.axes.inf, s.axes.sup,
    (s.rows hn).inf, (s.rows hn).sup, add_sub_add_right_eq_sub, s.degree]

/-- Active cost schedule. -/
def cost (n : ℕ) : ℝ := (s.toll active n).toReal

lemma active_cost {n : ℕ} (hn : n ≤ N) :
    s.toll active n = algebraMap ℝ _ (s.cost n) := by
  have h : s.toll active n ≤ algebraMap ℝ _ (n : ℝ) := by
    rw [map_natCast, ← s.tolls hn]
    exact le_add_of_nonneg_right (s.toll_nonneg ..)
  unfold cost
  rw [toll, ← score.gap (s.row_high ..)] at h ⊢
  exact (realized_D h).symm

lemma dormant_cost {n : ℕ} (hn : n ≤ N) :
    s.toll dormant n = algebraMap ℝ _ ((n : ℝ) - s.cost n) := by
  rw [map_sub, map_natCast, ← s.active_cost hn, ← s.tolls hn, add_sub_cancel_left]

lemma cost_zero : s.cost 0 = 0 :=
  (algebraMap ℝ (RealGerm M.U)).injective
    (by rw [← s.active_cost (Nat.zero_le _), s.toll_zero, map_zero])

lemma inc_le {n : ℕ} (hn : n < N) :
    s.cost (n+1) - s.cost n ≤ 1 := by
  have h := s.toll_mono dormant (Nat.le_succ n)
  rw [s.dormant_cost hn.le, s.dormant_cost hn, algebraMap_le_algebraMap,
    Nat.cast_succ] at h
  linarith

lemma inc_lower {n : ℕ} (hn : n < N)
    {t : UltraGerm M.U ℂ} (ht : M.K.log.Sub t) :
    score.D ((shaft M Unit (t * S.shade 1)).push (s.p n)) (s.p (n+1))
      ≤ algebraMap ℝ _ (s.cost (n+1) - s.cost n) := by
  have hs := LogScale.shade_sub s.mid one_pos
  have ha := (s.fitting one_pos).active (s.anti hn.le) (s.anti (Nat.zero_le n))
    (s.maxwell _ _ hs)
  have h : (shaft M Unit (t * S.shade 1)).push (s.p n) ≤ s.row active n :=
    ((s.maxwell _).monotone_factor hs ht).trans (le_sup_right.trans_eq ha)
  have h' : s.row active (n+1) ≤ s.p (n+1) := inf_le_left
  refine (score.D_mono h _).trans ((score.D_anti h' _).trans_eq ?_)
  rw [score.gap (s.row_anti active (Nat.le_succ n)), map_sub,
    ← s.active_cost hn, ← s.active_cost hn.le, toll, toll, sub_sub_sub_cancel_left]

/-! ## Endpoints and rows on many slots -/

def foot := s.p N ⊓ (s.p N).bar

lemma foot_maxwell : s.foot.Maxwell :=
  (s.maxwell _).inf (maxwell_bar (s.maxwell _))

variable (I : Type) [Fintype I] [DecidableEq I]

abbrev A := s.foot.repeatAt I
abbrev B := (s.p 0).repeatAt I
abbrev P := (s.p N).repeatAt I
abbrev W := (s.axis m).repeatAt I

lemma axesW : Axes (s.P I) (s.B I) (s.W active I) (s.W dormant I) :=
  axes_repeat s.axes

lemma axesP : Axes (s.A I) (s.B I) (s.P I) (s.P I).bar := by
  rw [repeat_bar]
  exact axes_repeat (s.bar_axes N)

lemma barB : (s.B I).bar = s.B I := by
  rw [repeat_bar, s.bar_zero]

lemma maxP : (s.P I).Maxwell :=
  Maxwell.lineup (fun _ => s.maxwell _)

lemma leW : s.P I ≤ s.W m I :=
  repeat_mono (s.le_axis _)

lemma highW : s.W m I ≤ s.B I :=
  repeat_mono (s.axis_le _)

lemma sweep {a} (ha : 0 < a) : (shaft M I (m.shade S a)).Reaches (s.P I) (s.W m I) :=
  reaches_repeat (s.reaches _ ha)

variable {I} {J : Type} [Fintype J] [DecidableEq J]
variable {g : Matrix J I (UltraGerm M.U ℂ)}

lemma pushP (hg : M.Small g) : (wire M g).push (s.P I) ≤ s.P J :=
  (s.maxwell _).repeat_push_le hg

lemma pushW (hg : M.Small g) : (wire M g).push (s.W m I) ≤ s.W m J :=
  (s.axis_maxwell _).repeat_push_le hg

def rowsAt (e : I → ℕ) : BoundedObject M I :=
  lineup (fun i => s.row m (e i))

lemma maxRows (e : I → ℕ) : (s.rowsAt m e).Maxwell :=
  Maxwell.lineup (fun i => s.row_maxwell m (e i))

lemma lowRows {e : I → ℕ} (he : ∀ i, e i ≤ N) : s.P I ≤ s.rowsAt m e :=
  lineup_mono (fun i => s.row_low _ (he i))

lemma highRows (e : I → ℕ) : s.rowsAt m e ≤ s.W m I :=
  lineup_mono (fun i => s.row_high m (e i))

lemma rowsAt_eq (e : I → ℕ) : s.rowsAt m e = lineup (fun i => s.p (e i)) ⊓ s.W m I :=
  (lineup_inf ..).symm

lemma zeroRows : s.rowsAt m (fun _ : I => 0) = s.W m I := by
  unfold rowsAt
  beta_reduce
  rw [s.row_zero]
  rfl

lemma lengthRows (e : I → ℕ) :
    score.length (s.W m I) - score.length (s.rowsAt m e) = ∑ i, s.toll m (e i) := by
  rw [W, repeatAt, rowsAt, lineup_length, lineup_length, ← Finset.sum_sub_distrib]
  rfl

/-- Entrywise criterion on an axis. -/
lemma pushRows {e : I → ℕ} {f : J → ℕ} (hf : ∀ j, f j ≤ N) (hg : M.Small g)
    (h : ∀ j i, e i < f j → m.Noise M.K S (g j i)) :
    (wire M g).push (s.rowsAt m e) ≤ s.rowsAt m f := by
  refine wire_lineup (fun i j => ?_)
  rcases lt_or_ge (e i) (f j) with hlt|hle
  · exact ((shaft M Unit (g j i)).push_mono (s.row_high ..)).trans
      ((s.kill _ (h j i hlt)).trans (s.row_low _ (hf j)))
  · exact (s.row_maxwell m (e i) _ (hg j i)).trans (s.row_anti m hle)

end SplitFiltration

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.FrameImage
section

/-!
# Images of frames in a split filtration

For each frame, select the filtration steps prescribed by the column degrees and apply a
scalar multiple of the basis matrix. Once the scalar compensates for the growth of the matrix,
the image is independent of the choice of scalar. Combining the two images gives the length
and mapping laws for a profile.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Matrix Growth Specialization
open BoundedObject BoundedObject.MatrixLaws Mode
open scoped Alphabet

variable [StateSpace.Facts] {ι : Type} {M : DigitScale ι}
variable [MatrixLaws M] {S : LogScale M.U} {N : ℕ}
variable {I J L : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

namespace SplitFiltration

variable (s : SplitFiltration M S N) (m : Mode)

/-- FrameImage of a frame on one axis, with shade a. We will use this
at any a which is `Ready`, i.e., for which the matrix in the push
(and the analogous one using the inverse) has small entries. -/
def imageAt (F : Frame I (UltraGerm M.U ℂ)) (a : ℝ) : BoundedObject M I :=
  s.P I ⊔ (wire M (m.shade S a • F.mat)).push (s.rowsAt m F.degree)

/-- This panel is an imprint from some suitable shade. -/
structure FrameImage (F : Frame I (UltraGerm M.U ℂ)) (x : BoundedObject M I) : Prop where
  degree : ∀ i, F.degree i ≤ N
  atShade : ∃ a, m.Ready M.K S a F.basis ∧ x = s.imageAt m F a

variable {F : Frame I (UltraGerm M.U ℂ)} {G : Frame J (UltraGerm M.U ℂ)}
variable {a b : ℝ}

lemma reaches_mat {g : GL I (UltraGerm M.U ℂ)}
    (h : m.Ready M.K S a g) :
    (wire M (m.shade S a • g.val)).Reaches (s.P I) (s.W m I) := by
  apply RankAdjunction.Reaches.of_comp_right (wire M (m.shade S a • g⁻¹.val))
  · rw [← wire_mul h.2.1 h.2.2, Matrix.smul_mul, Matrix.mul_smul, Units.mul_inv, smul_smul,
      ← m.shade_add]
    exact s.sweep m I (add_pos h.1 h.1)
  · exact s.pushP h.2.1
  · exact s.pushW m h.2.1
  · exact s.pushW m h.2.2

variable {m}
variable {g : Matrix J I (UltraGerm M.U ℂ)}

/-- Conjugated arrow on rows, suitably shaded to make all intervening
matrices small. -/
lemma push_sandwich
    (h : m.Arrow M.K S F G g)
    (hd : ∀ j, G.degree j ≤ N)
    (ha : m.Ready M.K S a F.basis)
    (hb : m.Ready M.K S b G.basis) :
    (wire M (m.shade S b • G.coor)).push
      ((wire M g).push
        ((wire M (m.shade S a • F.mat)).push (s.rowsAt m F.degree))) ≤ s.rowsAt m G.degree := by
  rw [← RankAdjunction.comp_push, ← wire_mul hb.2.2 h.bound, ← RankAdjunction.comp_push,
    ← wire_mul (hb.2.2.mul h.bound) ha.2.1]
  refine s.pushRows m hd ((hb.2.2.mul h.bound).mul ha.2.1) ?_
  intro j i hij
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, ← m.shade_add,
    Matrix.smul_apply, smul_eq_mul]
  exact (h.noise j i hij).mul s.mid (m.shade_sub s.mid (add_pos ha.1 hb.1)).toMild

variable {s}
variable {x : BoundedObject M I} {y : BoundedObject M J}

namespace FrameImage

lemma bottom (hx : s.FrameImage m F x) : s.P I ≤ x := by
  obtain ⟨a,_,rfl⟩ := hx.atShade
  exact le_sup_left

lemma top (hx : s.FrameImage m F x) : x ≤ s.W m I := by
  obtain ⟨a,ha,rfl⟩ := hx.atShade
  unfold imageAt
  exact sup_le (s.leW ..) (((wire M _).push_mono (s.highRows ..)).trans (s.pushW m ha.2.1))

lemma image_invariant (hx : s.FrameImage m F x) : x.Maxwell := by
  obtain ⟨a,ha,rfl⟩ := hx.atShade
  exact (s.maxP I).sup ((s.maxRows m F.degree).push ha.2.1)

lemma same_size (hx : s.FrameImage m F x) :
    score.length x = score.length (s.rowsAt m F.degree) := by
  have gap : score.D x (s.P I) = score.D (s.rowsAt m F.degree) (s.P I) := by
    obtain ⟨a,ha,rfl⟩ := hx.atShade
    exact (s.reaches_mat m ha).gap (s.lowRows m hx.degree) (s.highRows ..)
  rw [score.gap hx.bottom, score.gap (s.lowRows m hx.degree), sub_left_inj] at gap
  exact gap

lemma recover (hx : s.FrameImage m F x) (ha : 0 < a) :
    s.P I ⊔ (shaft M I (m.shade S a)).push x = x :=
  (s.sweep m I ha).recover hx.bottom hx.top
    (hx.image_invariant _ (m.shade_sub s.mid ha))

lemma strip (hx : s.FrameImage m F x) (ha : 0 < a) {z : BoundedObject M I}
    (hz : z ≤ s.W m I)
    (h : (shaft M I (m.shade S a)).push z ≤ x) :
    z ≤ x :=
  (s.sweep m I ha).strip hx.bottom hx.top
    (hx.image_invariant _ (m.shade_sub s.mid ha)) hz h

lemma decode (hx : s.FrameImage m F x) (ha : m.Ready M.K S a F.basis)
    (he : x = s.imageAt m F a) {z : BoundedObject M I} (hz : z ≤ s.W m I)
    (h : (wire M (m.shade S a • F.coor)).push z ≤ s.rowsAt m F.degree) :
    z ≤ x := by
  have h' := (wire M (m.shade S a • F.mat)).push_mono h
  rw [← RankAdjunction.comp_push, ← wire_mul ha.2.1 ha.2.2, Matrix.smul_mul, Matrix.mul_smul,
    Frame.mat_mul_coor, smul_smul, ← m.shade_add] at h'
  apply hx.strip (add_pos ha.1 ha.1) hz
  rw [he]
  exact h'.trans le_sup_right

/-- Main arrow lemma for imprints. -/
lemma push_le (hx : s.FrameImage m F x) (hy : s.FrameImage m G y)
    (h : m.Arrow M.K S F G g) :
    (wire M g).push x ≤ y := by
  obtain ⟨a,ha,ea⟩ := hx.atShade
  obtain ⟨b,hb,eb⟩ := hy.atShade
  have high := ((wire M g).push_mono hx.top).trans (s.pushW m h.bound)
  rw [ea, imageAt, RankAdjunction.push_sup] at high ⊢
  exact sup_le
    ((s.pushP h.bound).trans hy.bottom)
    (hy.decode hb eb (le_sup_right.trans high) (s.push_sandwich h hy.degree ha hb))

lemma le (hx : s.FrameImage m F x) {G : Frame I (UltraGerm M.U ℂ)} {y : BoundedObject M I}
    (hy : s.FrameImage m G y)
    (h : m.Arrow M.K S F G 1) : x ≤ y := by
  have h' := hx.push_le hy h
  rwa [wire_one, RankAdjunction.one_push] at h'

lemma eq (hx : s.FrameImage m F x) {y : BoundedObject M I}
    (hy : s.FrameImage m F y) : x = y :=
  (hx.le hy .one).antisymm (hy.le hx .one)

lemma eq_of_le (hx : s.FrameImage m F x) {G : Frame I (UltraGerm M.U ℂ)} {y : BoundedObject M I}
    (hy : s.FrameImage m G y) (h : x ≤ y) (hd : F.degree = G.degree) :
    x = y :=
  score.eq_of_le h (by rw [hx.same_size, hy.same_size, hd])

lemma push_eq (hx : s.FrameImage m F x) (hy : s.FrameImage m G y)
    (h : m.Arrow M.K S F G g) (hg : Onto g)
    (hs : ∃ a > (0 : ℝ), ∃ f : Matrix I J (UltraGerm M.U ℂ),
      g * f = m.shade S a • (1 : Matrix J J (UltraGerm M.U ℂ)) ∧ m.Arrow M.K S G F f) :
    (wire M g).push x = y := by
  refine (hx.push_le hy h).antisymm ?_
  obtain ⟨a,ha,f,e,hf⟩ := hs
  have hi := (wire M g).push_mono (hy.push_le hx hf)
  rw [← RankAdjunction.comp_push, ← wire_mul h.bound hf.bound, e] at hi
  have hp := (wire M g).push_mono hx.bottom
  rw [hg.repeat_push (s.maxwell _)] at hp
  exact (hy.recover ha).ge.trans (sup_le hp hi)

lemma pull_eq (hx : s.FrameImage m F x) (hy : s.FrameImage m G y)
    (h : m.Arrow M.K S F G g) (hg : Into g)
    (hs : ∃ a > (0 : ℝ), ∃ f : Matrix I J (UltraGerm M.U ℂ),
      f * g = m.shade S a • (1 : Matrix I I (UltraGerm M.U ℂ)) ∧ m.Arrow M.K S G F f) :
    (wire M g).pull y = x := by
  refine le_antisymm ?_ ((wire M g).adj.mp (hx.push_le hy h))
  obtain ⟨a,ha,f,e,hf⟩ := hs
  have hw := (wire M g).pull_mono hy.top
  rw [hg.repeat_pull (s.axis_maxwell _)] at hw
  have hi := ((wire M f).push_mono ((wire M g).counit y)).trans (hy.push_le hx hf)
  rw [← RankAdjunction.comp_push, ← wire_mul hf.bound h.bound, e] at hi
  exact hx.strip ha hw hi

end FrameImage

/-! ## Combined panel for a profile -/

variable (s) (d : WeightScale M.K) (m : Mode)

def individually (X : Profile M.U I) : BoundedObject M I := by
  classical
  exact if h : ∃ x, s.FrameImage m (m.scaled d X) x then h.choose else s.P I

def combine (X : Profile M.U I) : BoundedObject M I :=
  s.individually d active X ⊔ s.individually d dormant X

def total (X : Profile M.U I) : BoundedObject M I :=
  s.combine d X ⊓ (s.combine d X).bar

variable {d} {X : Profile M.U I} {Y : Profile M.U J}

lemma each (h : X.ScaledTame d S N) :
    s.FrameImage m (m.scaled d X) (s.individually d m X) := by
  obtain ⟨a,ha⟩ := (m.ready_scaled s.mid h).exists
  have he : ∃ x, s.FrameImage m (m.scaled d X) x :=
    ⟨_,m.degree_le h,a,ha,rfl⟩
  rw [individually, dite_eq_left he]
  exact he.choose_spec

lemma low_combine (h : X.ScaledTame d S N) : s.P I ≤ s.combine d X :=
  (s.each active h).bottom.trans le_sup_left

lemma high_combine (h : X.ScaledTame d S N) : s.combine d X ≤ s.B I :=
  sup_le ((s.each active h).top.trans (s.highW ..))
    ((s.each dormant h).top.trans (s.highW ..))

lemma high_bar (h : X.ScaledTame d S N) : (s.combine d X).bar ≤ s.B I :=
  (bar_mono (s.high_combine h)).trans_eq (s.barB I)

lemma low_total (h : X.ScaledTame d S N) : s.A I ≤ s.total d X :=
  (s.axesP I).inf.ge.trans (inf_le_inf (s.low_combine h) (bar_mono (s.low_combine h)))

lemma high_total (h : X.ScaledTame d S N) : s.total d X ≤ s.B I :=
  inf_le_left.trans (s.high_combine h)

lemma max_combine (h : X.ScaledTame d S N) : (s.combine d X).Maxwell :=
  (s.each active h).image_invariant.sup (s.each dormant h).image_invariant

lemma max_total (h : X.ScaledTame d S N) : (s.total d X).Maxwell :=
  (s.max_combine h).inf (maxwell_bar (s.max_combine h))

/-- Total degree cost on one side (before meeting the conjugate). -/
def loss (X : Profile M.U I) : ℝ :=
  (∑ i, (X.wt i : ℝ)) - X.degreeSum s.cost

lemma length_combine (h : X.ScaledTame d S N) :
    score.length (s.B I) - score.length (s.combine d X) =
      algebraMap ℝ _ (s.loss X) := by
  have inf := (s.axesW I).cross (s.each active h).bottom (s.each active h).top
    (s.each dormant h).bottom (s.each dormant h).top
  rw [← add_sub_add_right_eq_sub (score.length (s.B I)) (score.length (s.combine d X))
    (score.length (s.P I)), combine]
  rw [show score.length (s.B I) + score.length (s.P I) =
      score.length (s.W active I) + score.length (s.W dormant I) by
        rw [← score.valn (s.W active I), (s.axesW I).inf, (s.axesW I).sup]]
  rw [← inf, score.valn, (s.each active h).same_size, (s.each dormant h).same_size, add_sub_add_comm, lengthRows, lengthRows, ← Finset.sum_add_distrib]

  rw [loss, Profile.degreeSum, ← Finset.sum_sub_distrib, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change s.toll active (X.act.degree i) + s.toll dormant (X.dorm.degree i) = _
  rw [s.active_cost (h.act_le i), s.dormant_cost (h.dorm_le i), ← map_add]
  congr 1
  abel

lemma length_total (h : X.ScaledTame d S N) :
    score.length (s.B I) - score.length (s.total d X) =
      algebraMap ℝ _ (2 * s.loss X) := by
  have sup : s.combine d X ⊔ (s.combine d X).bar = s.B I :=
    (sup_le (s.high_combine h) (s.high_bar h)).antisymm
      ((s.axesP I).sup.ge.trans (sup_le_sup (s.low_combine h) (bar_mono (s.low_combine h))))
  rw [two_mul, map_add, ← s.length_combine h, total,
    ← add_sub_add_right_eq_sub _ _ (score.length (s.B I)), ← sup, add_comm (score.length (_ ⊓ _)), score.valn, bar_length, add_sub_add_comm]

lemma total_zero (h : X.ScaledTame d S N) (h0 : s.loss X = 0) :
    s.total d X = s.B I := by
  apply score.eq_of_le (s.high_total h)
  rw [← sub_nonpos, s.length_total h, h0, mul_zero, map_zero]

/-! ## Morphisms -/

section Hom

variable {z : Matrix J I (UltraGerm M.U ℤ)}

lemma push_total_le
    (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    (h : X.ScaledArrow d S Y z) (hr : RealEntries (d.turn X.wt Y.wt (z.map (glow M.U)))) :
    (wire M (d.turn X.wt Y.wt (z.map (glow M.U)))).push (s.total d X) ≤ s.total d Y := by
  have hc : (wire M (d.turn X.wt Y.wt (z.map (glow M.U)))).push (s.combine d X) ≤ s.combine d Y := by
    rw [combine, combine, RankAdjunction.push_sup]
    exact sup_le_sup
      ((s.each active hX).push_le (s.each active hY) (active.arrow_scaled s.mid h))
      ((s.each dormant hX).push_le (s.each dormant hY) (dormant.arrow_scaled s.mid h))
  unfold total
  refine le_inf (((wire M (d.turn X.wt Y.wt (z.map (glow M.U)))).push_mono inf_le_left).trans hc)
    (((wire M (d.turn X.wt Y.wt (z.map (glow M.U)))).push_mono inf_le_right).trans ?_)
  rw [bar_push hr]
  exact bar_mono hc

lemma push_total
    (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    (h : X.Surj M.K S Y z) (hr : RealEntries (d.turn X.wt Y.wt (z.map (glow M.U)))) :
    (wire M (d.turn X.wt Y.wt (z.map (glow M.U)))).push (s.total d X) = s.total d Y := by
  have ha := h.toArrow.dial d
  have ho : Onto (d.turn X.wt Y.wt (z.map (glow M.U))) := by
    obtain ⟨a,_,f,e,hf⟩ := dormant.section_scaled s.mid d h
    rw [shade, one_smul] at e
    exact ⟨ha.bound,f,hf.bound,e⟩
  have hc : (wire M (d.turn X.wt Y.wt (z.map (glow M.U)))).push (s.combine d X) = s.combine d Y := by
    have he (m : Mode) := (s.each m hX).push_eq (s.each m hY)
      (m.arrow_scaled s.mid ha) ho (m.section_scaled s.mid d h)
    rw [combine, RankAdjunction.push_sup, he, he]
    rfl
  have hm := (s.axesP I).map_inf (wire M (d.turn X.wt Y.wt (z.map (glow M.U)))).push_mono (wire M (d.turn X.wt Y.wt (z.map (glow M.U)))).push_sup
    (by
      rw [ho.repeat_push s.foot_maxwell, ho.repeat_push (s.maxwell 0),
        bar_push hr, ho.repeat_push (s.maxwell N)]
      exact s.axesP J)
    (s.low_combine hX) (s.high_combine hX) (bar_mono (s.low_combine hX)) (s.high_bar hX)
  rw [total, total, hm, bar_push hr, hc]

lemma pull_total
    (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    (h : X.Inj M.K S Y z) (hr : RealEntries (d.turn X.wt Y.wt (z.map (glow M.U)))) :
    (wire M (d.turn X.wt Y.wt (z.map (glow M.U)))).pull (s.total d Y) = s.total d X := by
  have ha := h.toArrow.dial d
  have hi : Into (d.turn X.wt Y.wt (z.map (glow M.U))) := by
    obtain ⟨a,_,f,e,hf⟩ := dormant.retract_scaled s.mid d h
    rw [shade, one_smul] at e
    exact ⟨ha.bound,f,hf.bound,e⟩
  have hc : (wire M (d.turn X.wt Y.wt (z.map (glow M.U)))).pull (s.combine d Y) = s.combine d X := by
    have he (m : Mode) := (s.each m hX).pull_eq (s.each m hY)
      (m.arrow_scaled s.mid ha) hi (m.retract_scaled s.mid d h)
    have hm := (s.axesW J).map_sup (wire M (d.turn X.wt Y.wt (z.map (glow M.U)))).pull_mono (wire M (d.turn X.wt Y.wt (z.map (glow M.U)))).pull_inf
      (by
        rw [hi.repeat_pull (s.maxwell N), hi.repeat_pull (s.maxwell 0),
          hi.repeat_pull (s.axis_maxwell active), hi.repeat_pull (s.axis_maxwell dormant)]
        exact s.axesW I)
      (s.each active hY).bottom (s.each active hY).top
      (s.each dormant hY).bottom (s.each dormant hY).top
    rw [combine, combine, hm, he, he]
  rw [total, total, RankAdjunction.pull_inf, pull_bar hr, hc]

end Hom

end SplitFiltration

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Interpolation
section

/-!
# Interpolation of frame images

Intersect an interpolating family with one component of a split filtration, apply a constant
matrix and take the join with a fixed object. These operations preserve one-sided
interpolation inequalities. Constancy of length then gives interpolation for the resulting
family.
-/

section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Matrix Growth Specialization
open BoundedObject BoundedObject.MatrixLaws Mode
open scoped Alphabet

variable [StateSpace.Facts] {ι : Type} {M : DigitScale ι}
variable [MatrixLaws M] {S : LogScale M.U} {N : ℕ}
variable {I J L : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

namespace SplitFiltration

variable (s : SplitFiltration M S N)

/-- HorizontalDisc interpolation input. -/
def DiscMotion : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (b : HorizontalDisc M.U I),
    Disc (fun z =>
      ((wire M (b.see z).val).push (lineup fun i => s.p (b.degree i))).val)

variable (m : Mode)

lemma moving {e : I → ℕ} (he : ∀ i, e i ≤ N)
    {g : GL I (UltraGerm M.U ℂ)} (hg : M.K.log.Guard .sub g) :
    (wire M g.val).push (s.rowsAt m e) =
      (wire M g.val).push (lineup fun i => s.p (e i)) ⊓ s.W m I ∧
    score.length ((wire M g.val).push (s.rowsAt m e)) = score.length (s.rowsAt m e) := by
  have hi : Into g.val := ⟨hg.val, _, hg.rev, Units.inv_mul _⟩
  have ho : Onto g.val := ⟨hg.val, _, hg.rev, Units.mul_inv _⟩
  constructor
  · rw [rowsAt_eq, ← RankAdjunction.push_proj, hi.repeat_pull (s.axis_maxwell _)]
  · have low := (wire M g.val).push_mono (s.lowRows m he)
    rw [ho.repeat_push (s.maxwell _)] at low
    have h := (wire M g.val).rank (s.rowsAt m e) (s.P I)
    rwa [hi.repeat_pull (s.maxwell _), score.gap low, score.gap (s.lowRows m he),
      sub_left_inj] at h

lemma moving_disc (hr : s.DiscMotion) (b : HorizontalDisc M.U I) (he : ∀ i, b.degree i ≤ N) :
    Disc (fun z => ((wire M (b.see z).val).push (s.rowsAt m b.degree)).val) := by
  have h (z) := s.moving m he (b.guard M.K.log z)
  have hs := (hr b).superDisc.inf (Disc.const (s.W m I).band).superDisc
  refine (hs.congr (fun z => ?_)).disc (a := score.length (s.rowsAt m b.degree)) (fun z => ?_)
  · exact congrArg BoundedObject.val (h z).1.symm
  · exact (h z).2

variable {d : WeightScale M.K}

/-- Freedom of adapted basis for the imprint formula. -/
lemma individually_eq
    {X : Profile M.U I} (hX : X.ScaledTame d S N)
    (e : I → ℕ) (he : (m.frame X).degree = e)
    (C g : GL I (UltraGerm M.U ℂ))
    (halign : PreservesFlag e e ((m.frame X).coor * (C * g).val))
    (C' : GL I (UltraGerm M.U ℂ)) (hC' : (d.D X.wt)⁻¹ * C = C')
    {a : ℝ} (ha : m.Ready M.K S a C')
    (hg : M.K.log.Guard .sub g) :
    s.individually d m X = s.P I ⊔
      (wire M (m.shade S a • C'.val)).push
        ((wire M g.val).push (s.rowsAt m e)) := by
  let F : Frame I (UltraGerm M.U ℂ) := ⟨e,C' * g⟩
  have hd : (m.scaled d X).degree = F.degree := he
  have hF : s.FrameImage m F (s.imageAt m F a) :=
    ⟨hd ▸ m.degree_le hX,a,ha.perturb hg,rfl⟩
  have harr : F.Arrow (m.scaled d X) 1 := by
    rw [Frame.Arrow, hd, Frame.Twist, Matrix.mul_one]
    change PreservesFlag e e (((d.dress X.wt (m.frame X).basis)⁻¹).val * (C' * g).val)
    rw [← hC', ← WeightScale.dress_inv, WeightScale.dress,
      ← Units.val_mul, mul_assoc, mul_assoc, mul_assoc, mul_inv_cancel_left,
      Units.val_mul, Units.val_mul]
    exact (d.keeps X.wt e).inv.mul halign
  have hx := s.each m hX
  rw [← hF.eq_of_le hx (hF.le hx (.strict LogScale.All.sub_one harr)) hd.symm,
    imageAt, ← RankAdjunction.comp_push, ← wire_mul ha.2.1 hg.val, Matrix.smul_mul]
  rfl

variable {X : DiscPoints ι → Profile M.U I}

lemma individually_sub (hr : s.DiscMotion) (h : Interpolable d S N X) :
    SubDisc (fun z => (s.individually d m (X z)).val) := by
  let z₀ : DiscPoints ι := still ι
  obtain ⟨b,C,hb,a,ha⟩ : ∃ (b : HorizontalDisc M.U I) (C : GL I (UltraGerm M.U ℂ)),
      b.Align C (fun z => m.frame (X z)) ∧
      ∃ a, m.Ready M.K S a ((d.D (X z₀).wt)⁻¹ * C) := by
    cases m
    · obtain ⟨b,C,hC,hb⟩ := h.act
      exact ⟨b,C,hb,(ready_active s.mid
        (((d.mild_D _).inv.stepUp s.mid.lower).toMild.mul hC)).exists⟩
    · obtain ⟨b,C,hC,hb⟩ := h.dorm
      exact ⟨b,C,hb,1, ready_dormant (hC _) one_pos⟩
  have hd : ∀ i, b.degree i ≤ N := by
    rw [← hb.degree z₀]
    exact m.degree_le (h.tame _)
  let C' := (d.D (X z₀).wt)⁻¹ * C
  have hmove := s.moving_disc m hr b hd
  have hpush := hmove.subDisc.back (MatrixBounds.q_quasi (M := M) (m.shade S a • C'.val))
  refine ((Disc.const (s.P I).band).subDisc.sup hpush).congr (fun z => ?_)
  exact congrArg BoundedObject.val (s.individually_eq m (h.tame z)
    _ (hb.degree z) C _ (hb.coor z)
    C' (by rw [h.wt z z₀]) ha (b.guard _ z)).symm

lemma loss_const (h : Interpolable d S N X) (z z' : DiscPoints ι) :
    s.loss (X z) = s.loss (X z') := by
  obtain ⟨_,_,_,ha⟩ := h.act
  obtain ⟨_,_,_,hd⟩ := h.dorm
  unfold loss Profile.degreeSum
  rw [h.wt z z', ha.degree z, ha.degree z', hd.degree z, hd.degree z']

lemma combine_disc (hr : s.DiscMotion) (h : Interpolable d S N X) :
    Disc (fun z => (s.combine d (X z)).val) := by
  have hs : SubDisc (fun z => (s.combine d (X z)).val) :=
    (s.individually_sub active hr h).sup (s.individually_sub dormant hr h)
  refine hs.disc (a := score.length (s.combine d (X (still ι)))) (fun z => ?_)
  apply (sub_right_inj (a := score.length (s.B I))).mp
  rw [length_val, s.length_combine (h.tame _), s.length_combine (h.tame _),
    s.loss_const h z (still ι)]

lemma total_disc (hr : s.DiscMotion) (h : Interpolable d S N X) :
    Disc (fun z => (s.total d (X z)).val) := by
  have hc := s.combine_disc hr h
  have hs : SuperDisc (fun z => (s.total d (X z)).val) :=
    hc.superDisc.inf (hc.relabel (.addEquiv (fun _ => ComplexDigits.bar ..))).superDisc
  refine hs.disc (a := score.length (s.total d (X (still ι)))) (fun z => ?_)
  apply (sub_right_inj (a := score.length (s.B I))).mp
  rw [length_val, s.length_total (h.tame _), s.length_total (h.tame _),
    s.loss_const h z (still ι)]

end SplitFiltration

/-! ## From a signal to split scenes -/

/-- All scene properties needed for the cut and construction of
`Measurement`. -/
structure SplitFiltration.RegularSplit (s : SplitFiltration M S N) (η : ℝ) : Prop where
  zero : (s.p 0).val = FullRegister.marker M Unit
  resolved : Signs.Resolved s.foot.val (s.p 0).val
  ripple : s.DiscMotion
  inc : ∀ j < N, s.cost (j+1) - s.cost j ∈ Set.Icc η 1

variable {β' η : ℝ}

lemma ActiveFiltration.exists_regularSplit (l : ActiveFiltration M β' η) (h' : β' < 1) (N : ℕ) :
    ∃ bad : Set ℝ, bad.Countable ∧
      ∀ β, ∀ lo : 0 < β, β < β' → β ∉ bad →
        ∃ s : SplitFiltration M (M.K.pow β lo) N, s.RegularSplit η := by
  let p (j : ℕ) : BoundedObject M Unit := ⟨l.p j,l.band j⟩
  have anti : Antitone p := fun _ _ h => l.anti h
  have maxwell (j) : (p j).Maxwell := maxwell_iff.mpr (l.maxwell _)
  have degree (n : ℕ) : score.length (p 0) - score.length (p n) = n := by
    induction n with
    | zero => rw [sub_self, Nat.cast_zero]
    | succ n ih =>
      rw [Nat.cast_succ, ← ih, ← sub_add_sub_cancel (score.length (p 0)) (score.length (p n))]
      exact congrArg _ (l.cost n)
  have le := anti (Nat.zero_le N)
  obtain ⟨bad,hbad,hgen⟩ := generic_fitting (maxwell N) (maxwell 0) le
    (c := N) (by rw [score.gap le, degree, map_natCast])
  refine ⟨bad,hbad,?_⟩
  intro β lo lt hβ
  obtain ⟨i,j,hfit⟩ := hgen _ lo (lt.trans h') hβ
  let s : SplitFiltration M (M.K.pow β lo) N := {
    mid := IntermediateScale.pow _ lo (lt.trans h')
    p := p
    axis := fun
      | .active => i
      | .dormant => j
    anti := anti
    degree := degree
    maxwell := maxwell
    tight := l.tight
    transv n := BoundedObject.ext (l.transverse n)
    fitting ha := hfit _ ha
  }
  refine ⟨s,l.zero,l.resolved N,fun b => l.disc b,fun n hn => ⟨?_,s.inc_le hn⟩⟩
  obtain ⟨t,ht,ht'⟩ := LogScale.pow_shade_factor (K := M.K) lo h' lt 1 one_pos
  rw [← algebraMap_le_algebraMap (β := RealGerm M.U)]
  refine le_trans ?_ (s.inc_lower hn ht)
  rw [← ht', ← D_val]
  exact l.active (lo.trans lt) n

/-! ## Helpers toward the cut -/

open WeightCut

omit [StateSpace.Facts] in
lemma realEntries_dyadic {u : Ultrafilter ι} (K : LogScale u) (w : I → ℕ) (v : J → ℕ)
    (z : ι → Matrix J I ℤ) :
    RealEntries ((dial K).turn w v ((matrixGerm u z).map (glow u))) := by
  intro j i
  rw [turn_entry 0 K 0]
  let r (e : ℕ) (k : ι) := start 0 e (K.height k) 0
  refine ⟨fun k => (z k j i : ℝ) * (2 ^ r (w i) k / 2 ^ r (v j) k), ?_⟩
  push_cast
  rfl

namespace SplitFiltration

variable (s : SplitFiltration M S N) (d : WeightScale M.K)

lemma lamp :
    s.total d (paired (fun _ : I => 0) 1) = s.B I := by
  refine s.total_zero (paired_tame s.mid (fun _ => Nat.zero_le _) ?_) ?_
  · rw [WeightScale.dress, mul_one, inv_mul_cancel]
    exact LogScale.Guard.one
  · rw [loss, paired_degreeSum]
    simp [paired]

lemma size_after (R : ℕ) {X : Profile M.U I} (h : X.ScaledTame d S N)
    (y : RealGerm M.U)
    (hgap :
      algebraMap ℝ _ (2 * ∑ i, ((R : ℝ) + (X.wt i : ℝ))) - y =
        score.length (s.B I) - score.length (s.total d X)) :
    y = algebraMap ℝ _ (2 * ((R : ℝ) * Fintype.card I + X.degreeSum s.cost)) := by
  rw [s.length_total h] at hgap
  rw [← sub_eq_of_eq_add (sub_eq_iff_eq_add'.mp hgap), ← map_sub, ← mul_sub, loss,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_comm (R : ℝ), sub_sub_eq_add_sub, add_sub_right_comm, add_sub_cancel_right]

end SplitFiltration

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Existence
section

/-!
# Existence of measurements on finite intervals

At a generic specialization exponent, truncating a split filtration to a sufficiently wide
interval of weights preserves relative lengths. Truncation of the frame images also preserves
disc interpolation and the image and preimage laws for integral maps. This proves
`MeasurementExistence` from the digit and weight estimates.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Matrix Growth Specialization
open BoundedObject BoundedObject.MatrixLaws Mode
open scoped Alphabet

section

variable [StateSpace.Facts] {ι : Type} {M : DigitScale ι}
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-! ## Weight cuts and measurements -/

namespace SplitFiltration

open WeightCut

variable [MatrixLaws M] {S : LogScale M.U} {N : ℕ} (s : SplitFiltration M S N)

/-- FrameImage and cut. -/
def light (R : ℕ) (X : Profile M.U I) : Register M.toScaledFamily (outer M R) I :=
  wcut M R X.wt (s.total (dial M.K) X).val

variable {R : ℕ} {X : Profile M.U I} {Y : Profile M.U J}
variable {η : ℝ} {d : WeightScale M.K}

lemma band_light [DigitScale.Facts] : (s.light R X).Band 0 1 :=
  (s.total ..).band.forward (M.quasi_slice ..)

omit [MatrixLaws M] [DecidableEq I] in
lemma discContraction_wcut [DigitScale.Facts] (w : I → ℕ) : DiscContraction (wcut M R w) :=
  LimitState.discContraction_forward (M.quasi_slice ..)

namespace RegularSplit

variable {s}

lemma marker (h : s.RegularSplit η) : (s.B I).val = FullRegister.marker M I :=
  marker_lineup _ h.zero

lemma mem (h : s.RegularSplit η) (hx : X.ScaledTame d S N) :
    (s.total d X).val ∈ Set.Icc (s.A I).val (FullRegister.marker M I) :=
  ⟨s.low_total hx, by rw [← h.marker]; exact s.high_total hx⟩

lemma disc_light [DigitScale.Facts] (h : s.RegularSplit η) (he : Exact M R s.foot.val) (hr : N ≤ R)
    {X : DiscPoints ι → Profile M.U I} (hx : Interpolable (dial M.K) S N X) :
    Disc (fun z => s.light R (X z)) := by
  have hw (i) := ((hx.tame (still ι)).wt_le i).trans hr
  have g := s.total_disc h.ripple hx
  refine ((discContraction_wcut _).disc (he _ _ hw) g (fun z => h.mem (hx.tame z))).congr (fun z => ?_)
  rw [light, hx.wt z (still ι)]

variable [WeightCut.Contract]

lemma exact_eventually (h : s.RegularSplit η) : ∀ᶠ R in atTop, Exact M R s.foot.val :=
  WeightCut.exact_eventually s.foot.band
    (by rw [← h.zero]; exact (show s.foot ≤ s.p 0 from
      inf_le_left.trans (s.anti (Nat.zero_le N))))
    (h.zero ▸ h.resolved)

lemma lamp_light (R : ℕ) (h : s.RegularSplit η) :
    s.light R (paired (fun _ : I => 0) 1) =
      Register.step _ _ _ (WeightCut.mid M R) := by
  rw [light, lamp, h.marker]
  exact wcut_marker M R I

variable [DigitScale.Facts]

lemma length_light (h : s.RegularSplit η) (he : Exact M R s.foot.val) (hr : N ≤ R)
    (hx : X.ScaledTame (dial M.K) S N) :
    (s.light R X).length = algebraMap ℝ _ (2 * ((R : ℝ) * Fintype.card I + X.degreeSum s.cost)) := by
  have hw i := (hx.wt_le i).trans hr
  have hm := h.mem hx
  apply s.size_after _ R hx
  rw [← length_val, h.marker, map_mul, map_ofNat, map_sum]
  simp_rw [map_add, map_natCast]
  rw [← length_wcut_marker M R hw]
  exact (discContraction_wcut _).length_sub (he _ _ hw) ⟨hm.1.trans hm.2,le_rfl⟩ hm

variable {z : ι → Matrix J I ℤ}

omit [StateSpace.Facts] [DigitScale.Facts] [WeightCut.Contract] [MatrixLaws M]
    [DecidableEq I] [DecidableEq J] in
lemma near_iAct (n : ι → ℕ) (z : ι → Matrix J I ℤ) :
    M.Near (Register.q n ((matrixGerm M.U z).map (glow M.U))) (fun i => ComplexDigits.iAct _ (z i)ᵀ) :=
  .of_eventually ((Register.q_glow ..).mono fun _ e => congrFun e)

omit [DigitScale.Facts] in
lemma arrow_light (h : s.RegularSplit η) (hr : N ≤ R)
    (hx : X.ScaledTame (dial M.K) S N) (hy : Y.ScaledTame (dial M.K) S N)
    (ha : X.ScaledArrow (dial M.K) S Y (matrixGerm M.U z)) :
    LimitState.Map (fun i => ComplexDigits.iAct _ (z i)ᵀ) (s.light R Y) (s.light R X) := by
  have harr := wire_le.mp (s.push_total_le hx hy ha (realEntries_dyadic _ _ _ _))
  exact (arrow_wcut (fun i => (hx.wt_le i).trans hr) (fun j => (hy.wt_le j).trans hr)
    (s.total ..).band (s.total ..).band (h.mem hx).2 (h.mem hy).2 ha.bound harr).map.of_near
      (near_iAct ..)

lemma back_light (h : s.RegularSplit η) (he : Exact M R s.foot.val) (hr : N ≤ R)
    (hx : X.ScaledTame (dial M.K) S N) (hy : Y.ScaledTame (dial M.K) S N)
    (ha : X.Surj M.K S Y (matrixGerm M.U z)) :
    LimitState.back (fun i => ComplexDigits.iAct _ (z i)ᵀ) 0 (s.light R X) = s.light R Y := by
  rw [← LimitState.back_near (M.quasi_q ..) (near_iAct ..)]
  exact (push_wcut (fun i => (hx.wt_le i).trans hr) (fun j => (hy.wt_le j).trans hr)
    ha.bound ha.wt ha.integral_split s.foot.band (maxwell_iff.mp s.foot_maxwell)
    he (h.mem hx)).trans (congrArg _ (congrArg BoundedObject.val
      (s.push_total hx hy ha (realEntries_dyadic _ _ _ _))))

lemma forward_light (s : SplitFiltration M S N) (hr : N ≤ R)
    (hx : X.ScaledTame (dial M.K) S N) (hy : Y.ScaledTame (dial M.K) S N)
    (ha : X.Inj M.K S Y (matrixGerm M.U z)) :
    LimitState.forward (fun i => ComplexDigits.iAct _ (z i)ᵀ) 1 (s.light R Y) = s.light R X := by
  rw [← LimitState.forward_near (M.quasi_q ..) (near_iAct ..)]
  exact (pull_wcut (fun i => (hx.wt_le i).trans hr) (fun j => (hy.wt_le j).trans hr)
    ha.bound (s.total ..).band).trans (congrArg _ (congrArg BoundedObject.val
      (s.pull_total hx hy ha (realEntries_dyadic _ _ _ _))))

lemma measuring (h : s.RegularSplit η) :
    ∀ᶠ R in atTop, Nonempty (Measurement M.toScaledFamily M.K S N R η) := by
  filter_upwards [h.exact_eventually, eventually_ge_atTop N] with R he hr
  exact ⟨{
    midscale := s.mid
    a := s.cost
    a_zero := s.cost_zero
    inc := h.inc
    x := s.light R
    bandDial _ := s.band_light
    lengthDial hx := h.length_light he hr (hx.swing _)
    lamp _ := h.lamp_light R
    arrowDial hx hy _ ha := h.arrow_light hr (hx.swing _) (hy.swing _) (ha.swing _)
    backDial hx hy _ ha := h.back_light he hr (hx.swing _) (hy.swing _) ha
    forwardDial hx hy _ ha := forward_light s hr (hx.swing _) (hy.swing _) ha
    disc hx := h.disc_light he hr (hx.swing _)
  }⟩

end RegularSplit

end SplitFiltration

/-! ## Supplying the digital protocol -/

namespace BoundedObject

omit [StateSpace.Facts] in
lemma RealEntries.map_germConj {I J : Type} {u : Ultrafilter ι}
    {g : Matrix J I (UltraGerm u ℂ)} (hg : RealEntries g) :
    g.map (germConj u) = g := by
  ext j i
  obtain ⟨f,h⟩ := hg j i
  rw [Matrix.map_apply, h, germConj_mk]
  simp

variable [DigitScale.Facts]

local instance : MatrixBounds M where
  q_quasi := M.quasi_q _
  lineup_band x := Register.band_lineup.mpr ⟨zero_le_one,fun i => (x i).band⟩

lemma protocol : MatrixLaws M where
  wire_one := RankAdjunction.ext fun x => BoundedObject.ext (Register.push_one x.band.lower)
  wire_mul hg hh := RankAdjunction.ext fun x => BoundedObject.ext (Register.push_mul hg hh x.val)
  wire_lineup h := wire_le.mpr (Register.arrow_lineup_lineup.mpr fun j i => wire_le.mp (h i j))
  shaft_lineup z x := BoundedObject.ext (Register.push_lineup_scalar z _)
  lineup_mono := fun h => Register.lineup_mono h
  lineup_length x := Register.length_lineup _
  lineup_sup x y := BoundedObject.ext (Register.lineup_sup ..).symm
  lineup_inf x y := BoundedObject.ext (Register.lineup_inf ..).symm
  marker_lineup x hx := by rw [repeatAt, lineup_val]; simp_rw [hx]; exact FullRegister.lineup_marker
  bar_lineup x := BoundedObject.ext (Register.conj_lineup _)
  maxwell_bar hx := maxwell_iff.mpr (maxwell_iff.mp hx).conj
  bar_push hg x := BoundedObject.ext <| by
    rw [wire_push_val, bar_val, bar_val, wire_push_val, Register.conj_push, hg.map_germConj]
  tight_kill hx hy _ hz := by
    apply wire_le.mpr
    apply FullRegister.arrow_tiny hx hy
    rintro ⟨⟩ ⟨⟩
    simpa

end BoundedObject

end

theorem MeasurementExistence.of_estimates [DigitScale.Facts] [WeightCut.Contract] :
    MeasurementExistence where
  measure := by
    intro _ ι M _ _ l h' N
    have : MatrixLaws M := BoundedObject.protocol
    obtain ⟨bad,hbad,h⟩ := l.exists_regularSplit h' N
    refine ⟨bad,hbad,fun β lo lt ok => ?_⟩
    obtain ⟨_,hs⟩ := h β lo lt ok
    exact hs.measuring

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

end
end
