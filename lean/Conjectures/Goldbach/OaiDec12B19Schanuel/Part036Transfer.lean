import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part019Siegel
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part026Plane
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part033TailLimit

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Basic
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

open MeasureTheory Set Filter Topology

class Ledger (X : Type*) (H : outParam (Type*)) [Lattice X]
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H] where
  vol : X → H
  vol_strictMono : StrictMono vol
  vol_sup_add_vol_inf (x y : X) : vol (x ⊔ y) + vol (x ⊓ y) = vol x + vol y
  shift : X → ℝ → X
  shift_zero (x : X) : shift x 0 = x
  shift_shift (x : X) (s t : ℝ) : shift (shift x s) t = shift x (s + t)
  shift_mono_left (s : ℝ) : Monotone (fun x => shift x s)
  shift_mono_right (x : X) : Monotone (shift x)
  vol_shift_sub (x y : X) (s : ℝ) : vol (shift x s) - vol (shift y s) = vol x - vol y

export Ledger (vol vol_strictMono vol_sup_add_vol_inf shift shift_zero shift_shift
  shift_mono_left shift_mono_right vol_shift_sub)
@[simp] alias projsch1927p0 := shift_zero

class Book (X : Type*) [Lattice X] extends Ledger X ℝ where
  vol_shift (x : X) (s : ℝ) : vol (shift x s) = vol x + s

export Book (vol_shift)

variable {X : Type*} [Lattice X]

section defs

variable {H : Type*} [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H] [Ledger X H]

/-- Directed gap `Δ(x,y)`; the gain from adjoining x to y. -/
def gap (x y : X) : H := vol (x ⊔ y) - vol y

/-- ShiftedLattice of the movement x to y at strike s. -/
def call (x y : X) (s : ℝ) : H := gap y (shift x s)

/-- Interleaving at cost R. We use this mostly for R ≥ 0. -/
def Strip (x y : X) (R : ℝ) : Prop := x ≤ shift y R ∧ y ≤ shift x R

/-- Clip x to an R-strip about y. -/
def clip (x y : X) (R : ℝ) : X := (x ⊓ shift y R) ⊔ shift y (-R)

end defs

/-- ShiftedLattice-integrability. -/
class Light (X : Type*) [Lattice X] [Book X] : Prop where
  integrable_call (x y : X) : IntegrableOn (call x y) (Ioi 0)

export Light (integrable_call)

class Priced (X : Type*) [Lattice X] [Book X] [MetricSpace X] : Prop extends Light X where
  dist_sq (x y : X) :
    dist x y ^ 2 = 2 * ∫ s in Ioi 0, call x y s + call y x s

/-- Directed upper-tail distance. -/
def tail [Book X] (x y : X) (s : ℝ) : ℝ := √(2 * ∫ t in Ioi s, call x y t)

section ledger

variable {H : Type*} [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
    [Ledger X H]
variable {x y z w : X} {r s t : ℝ}

theorem vol_mono : Monotone (vol : X → H) := vol_strictMono.monotone

theorem eq_of_le_of_vol (h : x ≤ y) (h' : vol y ≤ vol x) : x = y := by
  rcases h.eq_or_lt with h|h
  · exact h
  · exact (not_lt_of_ge h' (vol_strictMono h)).elim

theorem gap_nonneg (x y : X) : 0 ≤ gap x y :=
  sub_nonneg.mpr (vol_mono le_sup_right)

@[simp] theorem gap_eq_zero : gap x y = 0 ↔ x ≤ y := by
  rw [gap, sub_eq_zero]
  constructor
  · intro h
    exact sup_eq_right.mp (eq_of_le_of_vol le_sup_right h.le).symm
  · intro h
    rw [sup_eq_right.mpr h]

@[simp] theorem gap_le_zero : gap x y ≤ 0 ↔ x ≤ y := by
  rw [← gap_eq_zero (x := x)]
  exact ⟨fun h => h.antisymm (gap_nonneg ..), Eq.le⟩

@[simp] theorem gap_self (x : X) : gap x x = 0 := gap_eq_zero.mpr le_rfl

theorem gap_add_vol (x y : X) : gap x y + vol y = vol (x ⊔ y) := sub_add_cancel ..

theorem gap_eq_sub (h : y ≤ x) : gap x y = vol x - vol y := by
  rw [gap, sup_eq_left.mpr h]

theorem vol_sub_le_gap (x y : X) : vol x - vol y ≤ gap x y :=
  sub_le_sub_right (vol_mono le_sup_left) _

theorem gap_sub_gap (x y : X) : gap x y - gap y x = vol x - vol y := by
  rw [gap, gap, sup_comm]
  abel

theorem gap_eq_inf (x y : X) : gap x y = vol x - vol (x ⊓ y) := by
  rw [gap, sub_eq_sub_iff_add_eq_add]
  exact vol_sup_add_vol_inf ..

@[simp] theorem gap_sup (x y : X) : gap (x ⊔ y) y = gap x y := by
  rw [gap_eq_sub le_sup_right]
  rfl

@[simp] theorem gap_inf (x y : X) : gap x (x ⊓ y) = gap x y := by
  rw [gap_eq_sub inf_le_left, gap_eq_inf]

theorem gap_mono_left (h : x ≤ y) (z : X) : gap x z ≤ gap y z :=
  sub_le_sub_right (vol_mono (sup_le_sup_right h _)) _

theorem gap_anti_right (x : X) (h : y ≤ z) : gap x z ≤ gap x y := by
  rw [gap_eq_inf, gap_eq_inf]
  exact sub_le_sub_left (vol_mono (inf_le_inf_left _ h)) _

theorem gap_triangle (x y z : X) : gap x z ≤ gap x y + gap y z := by
  calc
    _ ≤ gap (x ⊔ (y ⊔ z)) z := gap_mono_left le_sup_left _
    _ = gap x (y ⊔ z) + gap y z := by
      rw [gap_eq_sub (le_sup_right.trans le_sup_right), gap, gap, sub_add_sub_cancel]
    _ ≤ _ := by gcongr; exact gap_anti_right _ le_sup_left

theorem gap_sup_add_gap_inf (x y z w : X) :
    gap (x ⊔ y) (z ⊔ w) + gap (x ⊓ y) (z ⊓ w) ≤ gap x z + gap y w := by
  unfold gap
  rw [sub_add_sub_comm, vol_sup_add_vol_inf z w,
      sub_add_sub_comm (vol (x ⊔ z)), ← vol_sup_add_vol_inf (x ⊔ z) (y ⊔ w),
      sup_sup_sup_comm x y z w]
  gcongr
  apply vol_mono
  exact sup_le (inf_le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right)

theorem gap_sup_le (x y z w : X) :
    gap (x ⊔ y) (z ⊔ w) ≤ gap x z + gap y w :=
  (le_add_of_nonneg_right (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..)

theorem gap_inf_le (x y z w : X) :
    gap (x ⊓ y) (z ⊓ w) ≤ gap x z + gap y w :=
  (le_add_of_nonneg_left (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..)

@[simp] theorem shift_neg_cancel (x : X) (s : ℝ) : shift (shift x s) (-s) = x := by
  rw [shift_shift, add_neg_cancel, shift_zero]

@[simp] theorem neg_shift_cancel (x : X) (s : ℝ) : shift (shift x (-s)) s = x := by
  rw [shift_shift, neg_add_cancel, shift_zero]

@[simp] theorem shift_le_shift_iff : shift x s ≤ shift y s ↔ x ≤ y := by
  refine ⟨fun h => ?_, fun h => shift_mono_left s h⟩
  simpa only [shift_neg_cancel] using shift_mono_left (-s) h

theorem le_shift (x : X) (hs : 0 ≤ s) : x ≤ shift x s := by
  simpa only [shift_zero] using shift_mono_right x hs

theorem shift_le (x : X) (hs : s ≤ 0) : shift x s ≤ x := by
  simpa only [shift_zero] using shift_mono_right x hs

theorem shift_neg_le_iff : shift x (-s) ≤ y ↔ x ≤ shift y s := by
  rw [← shift_le_shift_iff (s := s), neg_shift_cancel]

theorem le_shift_neg_iff : x ≤ shift y (-s) ↔ shift x s ≤ y := by
  rw [← shift_le_shift_iff (s := s), neg_shift_cancel]

def shiftIso (s : ℝ) : X ≃o X where
  toFun x := shift x s
  invFun x := shift x (-s)
  left_inv _ := shift_neg_cancel ..
  right_inv _ := neg_shift_cancel ..
  map_rel_iff' := shift_le_shift_iff

theorem shift_sup (x y : X) (s : ℝ) :
    shift (x ⊔ y) s = shift x s ⊔ shift y s :=
  (shiftIso s).map_sup x y

theorem shift_inf (x y : X) (s : ℝ) :
    shift (x ⊓ y) s = shift x s ⊓ shift y s :=
  (shiftIso s).map_inf x y

@[simp] theorem gap_shift (x y : X) (s : ℝ) :
    gap (shift x s) (shift y s) = gap x y := by
  rw [gap, ← shift_sup, vol_shift_sub]
  rfl

theorem call_eq_gap (x y : X) (s : ℝ) : call x y s = gap (shift y (-s)) x := by
  rw [call, ← gap_shift y _ (-s), shift_neg_cancel]

theorem call_nonneg (x y : X) (s : ℝ) : 0 ≤ call x y s := gap_nonneg ..

@[simp] theorem call_zero (x y : X) : call x y 0 = gap y x := by
  rw [call, shift_zero]

@[simp] theorem call_eq_zero : call x y s = 0 ↔ y ≤ shift x s :=
  gap_eq_zero

theorem call_anti_left (h : x ≤ y) (z : X) (s : ℝ) :
    call y z s ≤ call x z s := gap_anti_right _ (shift_mono_left s h)

theorem call_mono_right (x : X) (h : y ≤ z) (s : ℝ) :
    call x y s ≤ call x z s := gap_mono_left h _

theorem call_anti (x y : X) : Antitone (call x y) :=
  fun _ _ h => gap_anti_right _ (shift_mono_right x h)

theorem call_shift_left (x y : X) (s t : ℝ) :
    call (shift x s) y t = call x y (t + s) := by
  rw [call, shift_shift, add_comm]; rfl

theorem call_shift_right (x y : X) (s t : ℝ) :
    call x (shift y s) t = call x y (t - s) := by
  rw [call_eq_gap, shift_shift, call_eq_gap, neg_sub, sub_eq_add_neg]

@[simp] theorem call_shift (x y : X) (s t : ℝ) :
    call (shift x s) (shift y s) t = call x y t := by
  rw [call_shift_left, call_shift_right, add_sub_cancel_right]

theorem call_triangle (x y z : X) (s t : ℝ) :
    call x z (s + t) ≤ call x y s + call y z t := by
  unfold call
  rw [← shift_shift, ← gap_shift y _ t, add_comm]
  exact gap_triangle ..

theorem call_sup_add_call_inf (x y z w : X) (s : ℝ) :
    call (x ⊔ y) (z ⊔ w) s + call (x ⊓ y) (z ⊓ w) s ≤ call x z s + call y w s := by
  rw [call, call, shift_sup, shift_inf]
  exact gap_sup_add_gap_inf ..

theorem call_sup_le (x y z w : X) (s : ℝ) :
    call (x ⊔ y) (z ⊔ w) s ≤ call x z s + call y w s := by
  rw [call, shift_sup]
  exact gap_sup_le ..

theorem call_inf_le (x y z w : X) (s : ℝ) :
    call (x ⊓ y) (z ⊓ w) s ≤ call x z s + call y w s := by
  rw [call, shift_inf]
  exact gap_inf_le ..

theorem call_of_le (h : y ≤ x) (hs : 0 ≤ s) : call x y s = 0 :=
  call_eq_zero.mpr (h.trans (le_shift x hs))

theorem call_self_of_nonneg (x : X) (hs : 0 ≤ s) : call x x s = 0 :=
  call_of_le le_rfl hs

theorem call_reflect (x y : X) (s : ℝ) :
    call x y s - call y x (-s) = vol y - vol (shift x s) := by
  rw [call_eq_gap y x, neg_neg, call, gap_sub_gap]

theorem call_sup (x y : X) (hs : 0 ≤ s) :
    call x (x ⊔ y) s = call x y s := by
  unfold call gap
  rw [sup_comm x, sup_assoc, sup_eq_right.mpr (le_shift x hs)]

theorem call_inf (x y : X) (hs : 0 ≤ s) :
    call (x ⊓ y) y s = call x y s := by
  rw [call, gap_eq_inf, shift_inf, inf_comm (shift x s), ← inf_assoc,
      inf_eq_left.mpr (le_shift y hs), call, gap_eq_inf]

/-- The cost of the sorted pair. -/
theorem call_inf_sup (x y : X) (hs : 0 ≤ s) :
    call (x ⊓ y) (x ⊔ y) s = call x y s + call y x s := by
  rw [← call_inf x y hs, ← call_inf y x hs, inf_comm y]
  unfold call gap
  set q := shift (x ⊓ y) s
  have h : (x ⊔ q) ⊓ (y ⊔ q) = q := by
    refine le_antisymm ?_ (le_inf le_sup_right le_sup_right)
    rw [show q = shift x s ⊓ shift y s from shift_inf ..]
    exact inf_le_inf (sup_le (le_shift _ hs) inf_le_left)
      (sup_le (le_shift _ hs) inf_le_right)
  rw [sub_add_sub_comm, add_comm (vol (y ⊔ q)), ← vol_sup_add_vol_inf,
      sup_sup_sup_comm x q, sup_idem, h]
  abel

theorem Strip.refl (x : X) (hs : 0 ≤ s) : Strip x x s :=
  ⟨le_shift x hs, le_shift x hs⟩

theorem Strip.symm (h : Strip x y s) : Strip y x s := ⟨h.2, h.1⟩

theorem Strip.lower (h : Strip x y s) : shift y (-s) ≤ x :=
  shift_neg_le_iff.mpr h.2

theorem Strip.mono (h : Strip x y s) (hst : s ≤ t) : Strip x y t :=
  ⟨h.1.trans (shift_mono_right _ hst), h.2.trans (shift_mono_right _ hst)⟩

theorem Strip.trans (h : Strip x y s) (h' : Strip y z t) : Strip x z (s + t) := by
  constructor
  · rw [add_comm, ← shift_shift]
    exact h.1.trans (shift_mono_left _ h'.1)
  · rw [← shift_shift]
    exact h'.2.trans (shift_mono_left _ h.2)

theorem strip_iff : Strip x y s ↔ call y x s = 0 ∧ call x y s = 0 := by
  simp [Strip]

@[simp] theorem strip_zero : Strip x y 0 ↔ x = y := by
  simp only [Strip, shift_zero, le_antisymm_iff.symm]

theorem Strip.clip_eq (h : Strip x y s) : clip x y s = x := by
  rw [clip, inf_eq_left.mpr h.1, sup_eq_left.mpr h.lower]

theorem clip_strip (x y : X) (hs : 0 ≤ s) : Strip (clip x y s) y s :=
  ⟨sup_le inf_le_right (shift_mono_right _ (by linarith)),
    shift_neg_le_iff.mp le_sup_right⟩

theorem call_clip_right (x y : X) (s : ℝ) (ht : 0 ≤ t) :
    call x (clip x y s) t = call x y (t + s) := by
  rw [← call_sup _ _ ht, clip, ← sup_assoc,
      sup_eq_left.mpr (inf_le_left (a := x) (b := shift y s)), call_sup _ _ ht,
      call_shift_right, sub_neg_eq_add]

theorem call_clip_left (x y : X) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    call (clip x y s) x t = call y x (t + s) := by
  have h : clip x y s ⊓ x = shift y s ⊓ x :=
    (inf_le_inf_right _ (clip_strip x y hs).1).antisymm
      (le_inf (inf_comm _ x ▸ le_sup_left (a := x ⊓ shift y s)) inf_le_right)
  rw [← call_inf _ _ ht, h, call_inf _ _ ht, call_shift_left]

end ledger

section book

variable [Book X] {x y z : X} {s t : ℝ}

theorem call_sub_le (x y : X) (h : s ≤ t) :
    call x y s - call x y t ≤ t - s := by
  have h' := call_anti y x (neg_le_neg h)
  have hs := call_reflect x y s
  have ht := call_reflect x y t
  rw [vol_shift] at hs ht
  linarith

theorem lipschitz_call (x y : X) : LipschitzWith 1 (call x y) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  wlog h : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s]
    exact this t s (le_of_not_ge h)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (call_anti x y h)),
    NNReal.coe_one, one_mul, dist_comm, Real.dist_eq]
  exact (call_sub_le x y h).trans (le_abs_self _)

theorem continuous_call (x y : X) : Continuous (call x y) :=
  (lipschitz_call x y).continuous

theorem call_self (x : X) (s : ℝ) :
    call x x s = max (-s) 0 := by
  rcases le_total 0 s with h|h
  · rw [call_self_of_nonneg x h, max_eq_right (neg_nonpos.mpr h)]
  · have href := call_reflect x x s
    rw [call_self_of_nonneg x (neg_nonneg.mpr h), vol_shift] at href
    rw [max_eq_left (neg_nonneg.mpr h)]
    linarith

theorem Strip.nonneg (h : Strip x y s) : 0 ≤ s := by
  have hx := vol_mono h.1
  have hy := vol_mono h.2
  rw [vol_shift] at hx hy
  linarith

end book

end OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.CAT.Midpoints
section

/-!
# Completeness and midpoint CN imply CAT comparison
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Filter
open scoped unitInterval Topology NNReal

variable {X : Type*} [MetricSpace X]

private def good (a b : X) (t : ℝ) (c : X) : Prop :=
  t ∈ I ∧ ∀ z : X,
    dist z c ^ 2 ≤ (1-t)*dist z a^2 + t*dist z b^2 - (1-t)*t*dist a b^2

variable {a b c : X} {t : ℝ}

private theorem good.flip (hc : good a b t c) : good b a (1-t) c := by
  refine ⟨⟨sub_nonneg.mpr hc.1.2, sub_le_self 1 hc.1.1⟩, fun z => ?_⟩
  rw [dist_comm b a]
  linear_combination hc.2 z

private theorem good.dist_le (hc : good a b t c) : dist a c ≤ t*dist a b := by
  refine le_of_sq_le_sq ((hc.2 a).trans ?_) (mul_nonneg hc.1.1 dist_nonneg)
  rw [dist_self]
  exact le_of_eq (by ring)

private theorem good.dist_eq (hc : good a b t c) : dist a c = t*dist a b := by
  have h := hc.flip.dist_le
  rw [dist_comm b c, dist_comm b a] at h
  linarith [hc.dist_le, dist_triangle a c b]

private theorem good.dist_dist_le (hc : good a b t c) {s : ℝ} {d : X} (hd : good a b s d) :
    dist c d ≤ dist t s * dist a b := by
  refine le_of_sq_le_sq ((hd.2 c).trans ?_) (by positivity)
  rw [dist_comm c a, dist_comm c b, hc.dist_eq, hc.flip.dist_eq, dist_comm b a]
  rw [Real.dist_eq,mul_pow |t-s|,sq_abs]
  exact le_of_eq (by ring)

variable (mid : ∀ a b : X, ∃ m : X, ∀ z : X, dist z m ^ 2 ≤
  (dist z a ^ 2 + dist z b ^ 2)/2 - dist a b ^2 / 4)
include mid

private theorem approx (n : ℕ) (a b : X) (t : ℝ) (ht : t ∈ I) :
    ∃ s c, good a b s c ∧ |s - t| ≤ (1/2:ℝ)^n := by
  induction n generalizing a b t with
  | zero =>
    refine ⟨0,a,⟨unitInterval.zero_mem, by simp⟩, ?_⟩
    simpa [abs_of_nonneg ht.1] using ht.2
  | succ n ih =>
    wlog ht' : t ≤ 1/2 generalizing a b t
    · obtain ⟨s,c,hc,h⟩ := this b a (1-t)
        ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩ (by linarith)
      refine ⟨_, _, hc.flip, ?_⟩
      rwa [show 1-s-t = -(s - (1-t)) by ring, abs_neg]
    obtain ⟨s,c,hc,h⟩ := ih a b (2*t) ⟨by linarith [ht.1], by linarith⟩
    obtain ⟨m, hm⟩ := mid a c
    refine ⟨s/2,m,⟨⟨by linarith [hc.1.1], by linarith [hc.1.2]⟩, fun z => ?_⟩, ?_⟩
    · specialize hm z
      rw [hc.dist_eq] at hm
      linear_combination hm + hc.2 z / 2
    · rw [pow_succ]
      rw [abs_le] at h ⊢
      constructor <;> linarith [h.1,h.2]

theorem of_midpoints [CompleteSpace X] : Space X where
  segment a b t := by
    choose s x hx hs using fun n => approx mid n a b t t.2
    have h : Tendsto s atTop (𝓝 (t:ℝ)) := by
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hs ?_)
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hxc : CauchySeq x := by
      rw [cauchySeq_iff_tendsto_dist_atTop_0]
      refine squeeze_zero (fun _ => dist_nonneg) (fun p => (hx _).dist_dist_le (hx _)) ?_
      simpa using (cauchySeq_iff_tendsto_dist_atTop_0.mp h.cauchySeq).mul_const (dist a b)
    obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hxc
    refine ⟨p, fun z => ?_⟩
    have h' := (tendsto_const_nhds (x := (1:ℝ))).sub h
    exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hp).pow 2)
      (((h'.mul_const _).add (h.mul_const _)).sub ((h'.mul h).mul_const _))
      (fun n => (hx n).2 z)

end OAI.NumberTheory.Transcendence.Schanuel.CAT
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Metric
section

/-!
# ShiftedLattice geometry: metric

Integrating the calls produces the quadratic distance of §B3.
We handle unbounded presentations from the start and bypass
quantiles/convex order: a rescaled integral of the call triangle
inequality suffices.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

open MeasureTheory Set Filter Topology

variable {X : Type*} [Lattice X] [Book X]
variable {x y z w : X} {s t a b : ℝ}

theorem tail_nonneg (x y : X) (s : ℝ) : 0 ≤ tail x y s := Real.sqrt_nonneg _

theorem tail_sq (x y : X) (s : ℝ) :
    tail x y s ^ 2 = 2 * ∫ t in Ioi s, call x y t := by
  unfold tail
  exact Real.sq_sqrt (mul_nonneg (by norm_num) (integral_nonneg (call_nonneg x y)))

theorem tail_shift_left (x y : X) (s t : ℝ) :
    tail (shift x s) y t = tail x y (t + s) := by
  have h := (measurePreserving_add_right volume s).setIntegral_preimage_emb
    (measurableEmbedding_addRight s) (call x y) (Ioi (t+s))
  rw [show (· + s) ⁻¹' Ioi (t + s) = Ioi t by ext; simp] at h
  simp only [tail, call_shift_left, h]

theorem tail_shift_right (x y : X) (s t : ℝ) :
    tail x (shift y s) t = tail x y (t - s) := by
  rw [sub_eq_add_neg, ← tail_shift_left]
  simp only [tail, call_shift_right, call_shift_left, sub_eq_add_neg]

theorem tail_zero_of_le (h : y ≤ x) : tail x y 0 = 0 := by
  unfold tail
  rw [setIntegral_congr_fun measurableSet_Ioi
    (show EqOn (call x y) (fun _ => 0) (Ioi 0) from fun _ hs => call_of_le h (le_of_lt hs)),
    integral_zero, mul_zero, Real.sqrt_zero]

theorem tail_sup (x y : X) : tail x (x ⊔ y) 0 = tail x y 0 := by
  unfold tail
  rw [setIntegral_congr_fun measurableSet_Ioi
    (show EqOn (call x (x ⊔ y)) (call x y) (Ioi 0) from fun _ hs => call_sup _ _ (le_of_lt hs))]

theorem tail_inf (x y : X) : tail (x ⊓ y) y 0 = tail x y 0 := by
  unfold tail
  rw [setIntegral_congr_fun measurableSet_Ioi
    (show EqOn (call (x ⊓ y) y) (call x y) (Ioi 0) from fun _ hs => call_inf _ _ (le_of_lt hs))]

section light
variable [Light X]

theorem integrable_call_Ioi (x y : X) (s : ℝ) : IntegrableOn (call x y) (Ioi s) := by
  rcases le_total 0 s with hs|hs
  · exact (integrable_call x y).mono_set (Ioi_subset_Ioi hs)
  rw [← Ioc_union_Ioi_eq_Ioi hs]
  exact integrableOn_union.mpr
    ⟨((continuous_call x y).intervalIntegrable ..).1, integrable_call x y⟩

theorem tail_sq_sub (x y : X) (s t : ℝ) :
    tail x y s ^ 2 - tail x y t ^ 2 = 2 * ∫ u in s..t, call x y u := by
  rw [tail_sq, tail_sq, ← intervalIntegral.integral_interval_add_Ioi
    (integrable_call_Ioi x y s) (integrable_call_Ioi x y t)]
  ring

theorem tendsto_tail (x y : X) : Tendsto (tail x y) atTop (𝓝 0) := by
  have h := (intervalIntegral_tendsto_integral_Ioi 0 (integrable_call x y)
    tendsto_id).const_mul 2
  rw [← tail_sq] at h
  have g := h.const_sub (tail x y 0 ^ 2)
  simpa only [id_eq, ← tail_sq_sub, sub_sub_cancel, sub_self, Real.sqrt_sq (tail_nonneg ..),
    Real.sqrt_zero] using g.sqrt

theorem tail_sq_hasDerivAt (x y : X) (s : ℝ) :
    HasDerivAt (fun t => tail x y t ^ 2) (-(2 * call x y s)) s := by
  have hc := continuous_call x y
  have h := ((intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 s) (hc.stronglyMeasurableAtFilter ..)
    hc.continuousAt).const_mul 2).const_sub (tail x y 0 ^ 2)
  simpa only [← tail_sq_sub, sub_sub_cancel] using h

omit [Light X] in
theorem tail_sq_scaling (x y : X) (s : ℝ) (ha : 0 < a) :
    tail x y (a*s) ^ 2 / a = 2 * ∫ t in Ioi s, call x y (a*t) := by
  rw [tail_sq, integral_comp_mul_left_Ioi (call x y) s ha, smul_eq_mul]
  ring

theorem tail_sq_triangle_zero (x y z : X) (ha : 0 < a) (hb : 0 < b) :
    tail x z 0 ^ 2 / (a+b) ≤ tail x y 0 ^ 2 / a + tail y z 0 ^ 2 / b := by
  have hi (u v : X) {c : ℝ} (hc : 0 < c) :=
    (integrableOn_Ioi_comp_mul_left_iff (call u v) 0 hc).mpr (integrable_call_Ioi ..)
  have hs (u v : X) {c : ℝ} (hc : 0 < c) := tail_sq_scaling u v 0 hc
  simp only [mul_zero] at hs
  rw [hs x y ha, hs y z hb, hs x z (add_pos ha hb), ← mul_add,
    ← integral_add (hi x y ha) (hi y z hb)]
  refine mul_le_mul_of_nonneg_left
    (integral_mono (hi x z (add_pos ha hb)) ((hi x y ha).add (hi y z hb)) ?_)
    (by norm_num)
  intro t
  simp only [add_mul]
  exact call_triangle ..

theorem tail_sq_triangle (x y z : X) (s t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    tail x z (s+t) ^ 2 / (a+b) ≤ tail x y s ^ 2 / a + tail y z t ^ 2 / b := by
  have h := tail_sq_triangle_zero (shift x s) y (shift z (-t)) ha hb
  rw [tail_shift_left, tail_shift_right, tail_shift_left, tail_shift_right] at h
  simpa only [zero_add, sub_neg_eq_add] using h

private theorem root_triangle {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ a b : ℝ, 0 < a → 0 < b → w ^ 2 / (a+b) ≤ u ^ 2 / a + v ^ 2 / b) :
    w ≤ u + v := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hi {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / (x + ε/2) ≤ x + ε/2 := by
    rw [div_le_iff₀ (by positivity), ← sq]
    gcongr
    linarith
  have hw := (h _ _ (show 0 < u + ε/2 by positivity)
    (show 0 < v + ε/2 by positivity)).trans (add_le_add (hi hu) (hi hv))
  rw [div_le_iff₀ (by positivity)] at hw
  nlinarith only [hw, show 0 ≤ u + v + ε by positivity]

theorem tail_triangle (x y z : X) (s t : ℝ) :
    tail x z (s+t) ≤ tail x y s + tail y z t :=
  root_triangle (tail_nonneg ..) (tail_nonneg ..) fun _ _ ha hb =>
    tail_sq_triangle _ _ _ _ _ ha hb

end light

def callDist (x y : X) : ℝ := √(tail x y 0 ^ 2 + tail y x 0 ^ 2)

theorem callDist_nonneg (x y : X) : 0 ≤ callDist x y := Real.sqrt_nonneg _

theorem callDist_sq (x y : X) :
    callDist x y ^ 2 = tail x y 0 ^ 2 + tail y x 0 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem callDist_comm (x y : X) : callDist x y = callDist y x :=
  congrArg Real.sqrt (add_comm ..)

theorem tail_le_callDist (x y : X) : tail x y 0 ≤ callDist x y :=
  Real.le_sqrt_of_sq_le (by simp [sq_nonneg])

section light

variable [Light X]

theorem callDist_triangle (x y z : X) :
    callDist x z ≤ callDist x y + callDist y z := by
  refine root_triangle (callDist_nonneg ..) (callDist_nonneg ..) fun a b ha hb => ?_
  have h := tail_sq_triangle_zero z y x hb ha
  rw [add_comm b] at h
  simp only [callDist_sq, add_div]
  linarith only [h, tail_sq_triangle_zero x y z ha hb]

theorem callDist_shift (x y : X) (s : ℝ) :
    callDist (shift x s) y ^ 2 = callDist x y ^ 2 + 2*s*(vol x - vol y) + s^2 := by
  rw [callDist_sq, tail_shift_left, tail_shift_right, zero_add, zero_sub, callDist_sq]
  have h : (∫ u in (0:ℝ)..s, call x y u - call y x (-u)) =
      ∫ u in (0:ℝ)..s, (vol y - vol x) - u := by
    simp only [call_reflect, vol_shift, sub_add_eq_sub_sub]
  rw [intervalIntegral.integral_sub
        ((continuous_call ..).intervalIntegrable ..)
        ((show Continuous (fun u => call y x (-u)) from
          (continuous_call ..).comp continuous_neg).intervalIntegrable ..),
      intervalIntegral.integral_comp_neg, neg_zero,
      intervalIntegral.integral_sub (intervalIntegrable_const)
        (continuous_id'.intervalIntegrable ..),
      integral_id, intervalIntegral.integral_const, smul_eq_mul] at h
  linarith only [h, tail_sq_sub x y 0 s, tail_sq_sub y x (-s) 0]

private theorem vol_sq_le (x y : X) :
    (vol x - vol y)^2 ≤ callDist x y ^ 2 := by
  linarith only [callDist_shift x y (vol y - vol x),
    sq_nonneg (callDist (shift x (vol y - vol x)) y)]

theorem gap_le_tail (x y : X) : gap x y ≤ tail y x 0 := by
  refine le_of_sq_le_sq ?_ (tail_nonneg ..)
  unfold gap
  rw [sup_comm]
  apply (vol_sq_le ..).trans
  rw [callDist_sq, tail_zero_of_le le_sup_left, tail_sup, zero_pow (by decide), zero_add]

theorem call_le_tail (x y : X) (s : ℝ) : call x y s ≤ tail x y s := by
  simpa only [call, tail_shift_left, zero_add] using gap_le_tail y (shift x s)

abbrev metric (X : Type*) [Lattice X] [Book X] [Light X] : MetricSpace X where
  dist := callDist
  dist_self x := by
    rw [callDist, tail_zero_of_le le_rfl]
    norm_num
  dist_comm := callDist_comm
  dist_triangle := callDist_triangle
  eq_of_dist_eq_zero {x y} h := by
    change callDist x y = 0 at h
    exact le_antisymm
      (gap_le_zero.mp (((gap_le_tail x y).trans (tail_le_callDist y x)).trans
        ((callDist_comm ..).trans h).le))
      (gap_le_zero.mp (((gap_le_tail y x).trans (tail_le_callDist x y)).trans h.le))

theorem priced_metric : letI := metric X; Priced X := by
  let := metric X
  constructor
  intro x y
  rw [integral_add (integrable_call ..) (integrable_call ..), mul_add, ← tail_sq, ← tail_sq]
  exact callDist_sq ..

end light

section priced

variable [MetricSpace X] [Priced X]

theorem dist_sq_tail (x y : X) :
    dist x y ^ 2 = tail x y 0 ^ 2 + tail y x 0 ^ 2 := by
  rw [Priced.dist_sq, integral_add (integrable_call ..) (integrable_call ..), mul_add,
      tail_sq, tail_sq]

theorem callDist_eq (x y : X) : callDist x y = dist x y := by
  rw [callDist, ← dist_sq_tail, Real.sqrt_sq dist_nonneg]

theorem tail_le_dist (x y : X) : tail x y 0 ≤ dist x y := by
  rw [← callDist_eq]
  exact tail_le_callDist ..

theorem gap_le_dist (x y : X) : gap x y ≤ dist x y := by
  rw [dist_comm]
  exact (gap_le_tail x y).trans (tail_le_dist y x)

theorem lipschitz_vol : LipschitzWith 1 (vol : X → ℝ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  exact abs_sub_le_iff.mpr ⟨(vol_sub_le_gap ..).trans (gap_le_dist ..),
    (vol_sub_le_gap ..).trans ((gap_le_dist ..).trans (dist_comm y x).le)⟩

theorem abs_vol_sub_vol (x y : X) : |vol x - vol y| ≤ dist x y := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using lipschitz_vol.dist_le_mul x y

theorem continuous_vol : Continuous (vol : X → ℝ) :=
  lipschitz_vol.continuous

theorem dist_shift_sq (x y : X) (s : ℝ) :
    dist (shift x s) y ^ 2 = dist x y ^ 2 + 2*s*(vol x - vol y) + s^2 := by
  simpa only [callDist_eq] using callDist_shift x y s

theorem dist_shift_self (x : X) (s : ℝ) : dist (shift x s) x = |s| := by
  have h : dist (shift x s) x ^ 2 = s^2 := by simp [dist_shift_sq]
  rw [← Real.sqrt_sq_eq_abs, ← h, Real.sqrt_sq dist_nonneg]

@[simp] theorem dist_shift (x y : X) (s : ℝ) :
    dist (shift x s) (shift y s) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Priced.dist_sq, Priced.dist_sq]
  simp only [call_shift]

theorem dist_shift_left (x : X) (s t : ℝ) :
    dist (shift x s) (shift x t) = dist s t := by
  rw [← dist_shift _ _ (-t), shift_neg_cancel, shift_shift, dist_shift_self, Real.dist_eq,
    sub_eq_add_neg]

theorem dist_shift_le (x y : X) (s t : ℝ) :
    dist (shift x s) (shift y t) ≤ dist x y + dist s t :=
  (dist_triangle _ (shift y s) _).trans (by rw [dist_shift, dist_shift_left])

theorem dist_of_le (h : x ≤ y) : dist x y = tail x y 0 := by
  rw [← sq_eq_sq₀ dist_nonneg (tail_nonneg ..), dist_sq_tail, tail_zero_of_le h]
  ring

theorem tail_zero_eq_dist_sup (x y : X) : tail x y 0 = dist x (x ⊔ y) := by
  rw [dist_of_le le_sup_left, tail_sup]

theorem tail_zero_eq_dist_inf (x y : X) : tail x y 0 = dist (x ⊓ y) y := by
  rw [dist_of_le inf_le_right, tail_inf]

/-- Simultaneous sorting is nonexpanding. -/
theorem dist_sup_inf_le (x y z w : X) :
    dist (x ⊔ y) (z ⊔ w) ^ 2 + dist (x ⊓ y) (z ⊓ w) ^ 2 ≤
    dist x z ^ 2 + dist y w ^ 2 := by
  simp only [Priced.dist_sq]
  have hi (x y : X) : Integrable (fun s => call x y s + call y x s)
      (volume.restrict (Ioi 0)) :=
    (integrable_call ..).add (integrable_call ..)
  rw [← mul_add, ← mul_add,
    ← integral_add (hi ..) (hi ..), ← integral_add (hi ..) (hi ..)]
  refine mul_le_mul_of_nonneg_left
    (integral_mono ((hi ..).add (hi ..)) ((hi ..).add (hi ..)) ?_) (by norm_num)
  intro s
  linarith only [call_sup_add_call_inf x y z w s, call_sup_add_call_inf z w x y s]

theorem dist_inf_sup (x y : X) :
    dist (x ⊓ y) (x ⊔ y) = dist x y := by
  rw [dist_of_le (inf_le_left.trans le_sup_left),
      ← sq_eq_sq₀ (tail_nonneg ..) dist_nonneg, tail_sq, Priced.dist_sq]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hs => call_inf_sup x y (le_of_lt hs)

theorem dist_sup_le (x y z w : X) :
    dist (x ⊔ y) (z ⊔ w) ≤ dist x z + dist y w := by
  refine le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans
    ((dist_sup_inf_le x y z w).trans ?_)) (by positivity)
  rw [add_sq]
  gcongr; exact le_add_of_nonneg_right (by positivity)

theorem dist_inf_le (x y z w : X) :
    dist (x ⊓ y) (z ⊓ w) ≤ dist x z + dist y w := by
  refine le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans
    ((dist_sup_inf_le x y z w).trans ?_)) (by positivity)
  rw [add_sq]
  gcongr; exact le_add_of_nonneg_right (by positivity)

theorem dist_clip_le (x y z w : X) (s t : ℝ) :
    dist (clip x y s) (clip z w t) ≤ dist x z + 2 * (dist y w + dist s t) := by
  rw [two_mul, ← add_assoc]
  exact (dist_sup_le ..).trans (add_le_add
    ((dist_inf_le ..).trans (add_le_add le_rfl (dist_shift_le ..)))
    ((dist_shift_le ..).trans (by rw [dist_neg_neg])))

theorem dist_clip_sq (x y : X) (hs : 0 ≤ s) :
    dist x (clip x y s) ^ 2 = tail x y s ^ 2 + tail y x s ^ 2 := by
  have h (x y : X) : tail x y s ^ 2 = 2 * ∫ t in Ioi 0, call x y (t+s) := by
    simpa only [tail_shift_left, zero_add, call_shift_left] using tail_sq (shift x s) y 0
  rw [dist_sq_tail, tail_sq, tail_sq, h, h]
  congr 2
  · exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => call_clip_right x y s (le_of_lt ht)
  · exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => call_clip_left x y hs (le_of_lt ht)

theorem tendsto_clip (x y : X) : Tendsto (clip x y) atTop (𝓝 x) := by
  have h := (((tendsto_tail x y).pow 2).add ((tendsto_tail y x).pow 2)).sqrt
  norm_num at h
  rw [tendsto_iff_dist_tendsto_zero]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [← dist_clip_sq x y hs, Real.sqrt_sq dist_nonneg, dist_comm]

/-- Increasing differences. -/
theorem sq_sub_mono (hxy : x ≤ y) :
    Monotone (fun z => dist x z ^ 2 - dist y z ^ 2) := by
  intro z w hzw
  have h := dist_sup_inf_le x y w z
  rw [sup_eq_right.mpr hxy, sup_eq_left.mpr hzw, inf_eq_left.mpr hxy,
      inf_eq_right.mpr hzw] at h
  linarith only [h]

theorem sq_sub_le (hxy : x ≤ y) (hzw : z ≤ shift w s) :
    dist x z ^ 2 - dist y z ^ 2 ≤
    dist x w ^ 2 - dist y w ^ 2 + 2*s*(vol y - vol x) := by
  have h : _ ≤ dist x (shift w s) ^ 2 - dist y (shift w s) ^ 2 := sq_sub_mono hxy hzw
  apply h.trans
  rw [dist_comm x, dist_comm y, dist_shift_sq, dist_shift_sq, dist_comm w x, dist_comm w y]
  exact le_of_eq (by ring)

theorem Strip.sq_sub (h : Strip z w s) (x y : X) :
    dist x z ^ 2 - dist y z ^ 2 ≤
    dist x w ^ 2 - dist y w ^ 2 + 2*s*(gap x y + gap y x) := by
  have hxy : x ≤ x ⊔ y := le_sup_left
  have hyx : y ≤ x ⊔ y := le_sup_right
  rw [gap, gap, sup_comm y]
  linarith only [sq_sub_le hxy h.1, sq_sub_le hyx h.2]

theorem Strip.dist_sq_le (h : Strip x y s) :
    dist x y ^ 2 ≤ s * (gap x y + gap y x) := by
  have h := h.symm.sq_sub x y
  rw [dist_self, dist_self, dist_comm y] at h
  linarith only [h]

theorem gap_add_gap_le_dist (x y : X) : gap x y + gap y x ≤ dist x y := by
  rw [gap, gap_eq_inf, inf_comm, sub_add_sub_cancel, ← dist_inf_sup,
      dist_comm]
  exact (le_abs_self _).trans (abs_vol_sub_vol ..)

theorem Strip.dist_le (h : Strip x y s) : dist x y ≤ s := by
  have h' := h.dist_sq_le.trans
    (mul_le_mul_of_nonneg_left (gap_add_gap_le_dist ..) h.nonneg)
  nlinarith only [h', h.nonneg]

theorem dist_gap_le (x y z w : X) :
    dist (gap x y) (gap z w) ≤ dist x z + dist y w := by
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · linarith only [gap_triangle x z y, gap_triangle z w y, gap_le_dist x z,
      gap_le_dist w y, dist_comm y w]
  · linarith only [gap_triangle z x w, gap_triangle x y w, gap_le_dist z x,
      gap_le_dist y w, dist_comm x z]

theorem dist_call_le (x y z w : X) (s t : ℝ) :
    dist (call x y s) (call z w t) ≤ dist x z + dist y w + dist s t := by
  apply (dist_gap_le ..).trans
  linarith only [dist_shift_le x z s t]

theorem dist_tail_zero_le (x y z w : X) :
    dist (tail x y 0) (tail z w 0) ≤ dist x z + dist y w := by
  have h (x y z : X) : tail x z 0 ≤ tail x y 0 + tail y z 0 := by
    simpa only [add_zero] using tail_triangle x y z 0 0
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · linarith only [h x z y, h z w y, tail_le_dist x z,
      tail_le_dist w y, dist_comm y w]
  · linarith only [h z x w, h x y w, tail_le_dist z x,
      tail_le_dist y w, dist_comm x z]

theorem dist_tail_le (x y z w : X) (s t : ℝ) :
    dist (tail x y s) (tail z w t) ≤ dist x z + dist y w + dist s t := by
  have h := dist_tail_zero_le (shift x s) y (shift z t) w
  simp only [tail_shift_left, zero_add] at h
  linarith only [h, dist_shift_le x z s t]

private theorem lip₂ {A B C : Type*} [MetricSpace A] [MetricSpace B] [MetricSpace C]
    (f : A → B → C)
    (h : ∀ a b a' b', dist (f a b) (f a' b') ≤ dist a a' + dist b b') :
    LipschitzWith 2 (fun p : A × B => f p.1 p.2) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Prod.dist_eq, NNReal.coe_ofNat, two_mul]
  exact (h ..).trans (add_le_add (le_max_left ..) (le_max_right ..))

theorem lipschitz_sup : LipschitzWith 2 (fun p : X × X => p.1 ⊔ p.2) :=
  lip₂ _ dist_sup_le

theorem lipschitz_inf : LipschitzWith 2 (fun p : X × X => p.1 ⊓ p.2) :=
  lip₂ _ dist_inf_le

theorem lipschitz_gap : LipschitzWith 2 (fun p : X × X => gap p.1 p.2) :=
  lip₂ _ dist_gap_le

theorem lipschitz_shift : LipschitzWith 2 (fun p : X × ℝ => shift p.1 p.2) :=
  lip₂ _ fun _ _ _ _ => dist_shift_le ..

theorem topologicalLattice : TopologicalLattice X where
  continuous_sup := lipschitz_sup.continuous
  continuous_inf := lipschitz_inf.continuous

variable {A : Type*} [TopologicalSpace A] {f g : A → X} {r : A → ℝ}

theorem continuous_shift_comp (hf : Continuous f) (hr : Continuous r) :
    Continuous fun a => shift (f a) (r a) :=
  lipschitz_shift.continuous.comp (hf.prodMk hr)

theorem continuous_gap_comp (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => gap (f a) (g a) :=
  lipschitz_gap.continuous.comp (hf.prodMk hg)

theorem continuous_call_comp (hf : Continuous f) (hg : Continuous g)
    (hr : Continuous r) : Continuous fun a => call (f a) (g a) (r a) :=
  continuous_gap_comp hg (continuous_shift_comp hf hr)

theorem continuous_clip_comp (hf : Continuous f) (hg : Continuous g)
    (hr : Continuous r) : Continuous fun a => clip (f a) (g a) (r a) := by
  let : TopologicalLattice X := topologicalLattice
  exact (hf.inf (continuous_shift_comp hg hr)).sup (continuous_shift_comp hg hr.neg)

theorem continuous_tail_comp (hf : Continuous f) (hg : Continuous g)
    (hr : Continuous r) : Continuous fun a => tail (f a) (g a) (r a) := by
  let : TopologicalLattice X := topologicalLattice
  have h (x y : X) (s : ℝ) : tail x y s = dist (shift x s) (shift x s ⊔ y) := by
    rw [← tail_zero_eq_dist_sup, tail_shift_left, zero_add]
  simp only [h]
  exact (continuous_shift_comp hf hr).dist ((continuous_shift_comp hf hr).sup hg)

end priced

/-- Identify a proposed tail from finite interval formulas. -/
theorem identify_tail_sq (x y : X) (T : ℝ → ℝ)
    (hdiff : ∀ s t, T s ^ 2 - T t ^ 2 = 2 * ∫ u in s..t, call x y u)
    (hlim : Tendsto T atTop (𝓝 0)) (s : ℝ) :
    IntegrableOn (call x y) (Ioi s) ∧ tail x y s ^ 2 = T s ^ 2 := by
  have hi : IntegrableOn (call x y) (Ioi s) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (T s ^ 2 / 2) s
      (fun t => ((continuous_call ..).intervalIntegrable s t).1) tendsto_id ?_
    simp only [Real.norm_eq_abs, abs_of_nonneg (call_nonneg ..)]
    exact Eventually.of_forall fun t => by linarith only [hdiff s t, sq_nonneg (T t)]
  refine ⟨hi, ?_⟩
  have h := (intervalIntegral_tendsto_integral_Ioi s hi tendsto_id).const_mul 2
  simp only [id_eq, ← tail_sq, ← hdiff] at h
  have h' := (hlim.pow 2).const_sub (T s ^ 2)
  rw [zero_pow (by decide), sub_zero] at h'
  exact tendsto_nhds_unique h h'

theorem Priced.mk' [MetricSpace X] (T : X → X → ℝ → ℝ)
    (hdiff : ∀ x y s t, T x y s ^ 2 - T x y t ^ 2 = 2 * ∫ u in s..t, call x y u)
    (hlim : ∀ x y, Tendsto (T x y) atTop (𝓝 0))
    (hdist : ∀ x y, dist x y ^ 2 = T x y 0 ^ 2 + T y x 0 ^ 2) :
    Priced X := by
  have h (x y : X) := identify_tail_sq x y _ (hdiff x y) (hlim x y) 0
  have : Light X := ⟨fun x y => (h x y).1⟩
  constructor
  intro x y
  rw [hdist, ← (h x y).2, ← (h y x).2, tail_sq, tail_sq, integral_add (h x y).1 (h y x).1, mul_add]

end OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.CAT.Busemann
section

/-!
# W center and Busemann
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Filter
open scoped unitInterval Topology NNReal

open MeasureTheory

variable {X : Type*} [MetricSpace X] [WSpace X]

theorem Ray.bus_wCenter (r : Ray X) (u : C(Circle, X)) :
    r.bus (wCenter u) ≤ ∫ z, r.bus (u z) ∂circleMeasure := by
  let f (t : ℝ≥0) (z : Circle) := r.speed * (dist (u z) (r t) - t*r.speed)
  have h : Tendsto (fun t => ∫ z, f t z ∂circleMeasure) atTop
      (𝓝 (∫ z, r.bus (u z) ∂circleMeasure)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => r.speed * dist (u z) (r 0))
    · exact Eventually.of_forall fun t => (show Continuous (f t) by unfold f; fun_prop).aestronglyMeasurable
    · refine Eventually.of_forall fun t => Eventually.of_forall fun z => ?_
      unfold f
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg r.speed_nonneg, ← r.dist_zero t]
      exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ _) r.speed_nonneg
    · exact loop_integrable (by fun_prop)
    · exact Eventually.of_forall fun _ => r.tendsto_bus _
  refine le_of_tendsto_of_tendsto' (r.tendsto_bus _) h fun t => ?_
  unfold f
  rw [integral_const_mul, integral_sub, integral_const]
  · simpa using mul_le_mul_of_nonneg_left
      (sub_le_sub (wCenter_dist_le u (r t)) (le_refl (t*r.speed))) r.speed_nonneg
  · exact loop_integrable (by fun_prop)
  · exact integrable_const _

namespace Line
variable (l : Line X)

private theorem parallel_data {u : C(Circle, X)} (hu : ∀ z, u z ∈ l.parallel) :
    wCenter u ∈ l.parallel ∧
    l.pos.bus (wCenter u) = ∫ z, l.pos.bus (u z) ∂circleMeasure := by
  have h₁ := l.pos.bus_wCenter u
  have h₂ := l.neg.bus_wCenter u
  have h₃ := l.bus_add_nonneg (wCenter u)
  have h₄ : (∫ z, l.pos.bus (u z) ∂circleMeasure) + (∫ z, l.neg.bus (u z) ∂circleMeasure) = 0 := by
    rw [← integral_add]
    · have h : ∀ z, l.pos.bus (u z) + l.neg.bus (u z) = 0 := hu
      simp_rw [h]
      simp
    · exact loop_integrable (l.pos.continuous_bus.comp u.continuous)
    · exact loop_integrable (l.neg.continuous_bus.comp u.continuous)
  simp only [parallel, Set.mem_ofPred_eq]
  constructor <;> linarith

theorem wClosed_parallel : WClosed l.parallel :=
  fun _ hu => (l.parallel_data hu).1

theorem bus_wCenter {u : C(Circle, X)} (hu : ∀ z, u z ∈ l.parallel) :
    l.pos.bus (wCenter u) = ∫ z, l.pos.bus (u z) ∂circleMeasure :=
  (l.parallel_data hu).2

variable [Space X] [CompleteSpace X]

private theorem shiftCenter_nonneg {u v : C(Circle, X)} (hu : ∀ z, u z ∈ l.parallel)
    {t : Circle → ℝ} (ht : Continuous t) (ht0 : ∀ z, 0 ≤ t z) (hv : ∀ z, v z = l.shift (t z) (u z)) :
    wCenter v = l.shift (∫ z, t z ∂circleMeasure) (wCenter u) := by
  let s : ℝ≥0 := ⟨∫ z, t z ∂circleMeasure, integral_nonneg ht0⟩
  change wCenter v = l.shift s (wCenter u)
  rw [shift_pos]
  apply Ray.eq_flow
  · refine (dist_wCenter_le _ _).trans ?_
    simp only [hv, dist_shift, abs_of_nonneg (ht0 _), integral_mul_const]
    exact le_rfl
  · rw [bus_wCenter l hu]
    refine (l.pos.bus_wCenter v).trans ?_
    simp only [hv, l.bus_shift (hu _)]
    rw [integral_sub, integral_mul_const]
    · exact le_rfl
    · exact loop_integrable (l.pos.continuous_bus.comp u.continuous)
    · exact loop_integrable (by fun_prop)

/-- Parallel-translation formula with varying shift. -/
theorem shift_wCenter {u v : C(Circle, X)} (hu : ∀ z, u z ∈ l.parallel)
    {t : Circle → ℝ} (ht : Continuous t) (hv : ∀ z, v z = l.shift (t z) (u z)) :
    wCenter v = l.shift (∫ z, t z ∂circleMeasure) (wCenter u) := by
  obtain ⟨b,hb⟩ := (isCompact_range ht).bddBelow
  let d := max 0 (-b)
  have d0 : 0 ≤ d := le_max_left _ _
  have pos (z) : 0 ≤ t z + d := by
    have hz : b ≤ t z := hb (Set.mem_range_self z)
    linarith [show -b ≤ d from le_max_right _ _]
  have hv' (z) : v z ∈ l.parallel := by rw [hv]; exact l.shift_mem (hu z) _
  let w : C(Circle, X) := ⟨fun z => l.shift d (v z), l.continuous_shift.comp ((continuous_const (y := d)).prodMk v.continuous)⟩
  have hw (z) : w z = l.shift (t z+d) (u z) := by
    rw [l.shift_add (hu z), ← hv]
    rfl
  have h₁ : wCenter w = l.shift d (wCenter v) := by
    simpa using l.shiftCenter_nonneg (v:=w) hv' continuous_const (fun _ => d0) (fun _ => rfl)
  have h₂ := l.shiftCenter_nonneg (t := fun z => t z + d) hu (ht.add continuous_const) pos hw
  rw [integral_add (loop_integrable ht) (integrable_const _)] at h₂
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h₂
  have h := congrArg (l.shift (-d)) (h₁.symm.trans h₂)
  rwa [← l.shift_add (l.wClosed_parallel v hv'), ← l.shift_add (l.wClosed_parallel u hu), add_neg_cancel, shift_zero, add_assoc, add_neg_cancel, add_zero] at h

theorem wMap_shift (h : ∀ x, x ∈ l.parallel) (s : ℝ) : WMap (l.shift s) where
  continuous := (l.lipschitz_shift s).continuous
  map u v h' := by
    simpa using (l.shift_wCenter (u := u) (v := v) (fun _ => h _)
      (t := fun _ => s) continuous_const (fun z => (h' z).symm)).symm

end Line

end OAI.NumberTheory.Transcendence.Schanuel.CAT
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Geodesic
section

/-!
# ShiftedLattice geometry: geodesics

Every complete priced Book is CAT(0) (`ShiftedLattice.isCAT`).

For the midpoint CN inequality, our argument is to collapse the endpoint
pair while monotonically decreasing the whole RHS (as a function of the test
point). Sorting the pair decreases it; opposite translation keeps it
unchanged. Thus we can squeeze a pair at bounded strip distance by mixing
the two operations. As both are nonexpanding on pairs, the construction
works for finite L² distance.

We also deduce monotonicity of chords, convexity of gaps, call scaling,
and a mesh formula expressing chords as limits of finite lattice and shift
expressions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

open MeasureTheory Set Filter Topology

open CAT
open scoped unitInterval

variable {X : Type*} [Lattice X] [Book X] [MetricSpace X] [Priced X]
variable {x y z w : X} {r s : ℝ}

section cat

theorem dist_shift_shift_sq (x y : X) (r s : ℝ) :
    dist (shift x r) (shift y s) ^ 2 =
    dist x y ^ 2 + 2 * (r-s) * (vol x - vol y) + (r-s)^2 := by
  rw [← dist_shift _ _ (-s), shift_neg_cancel, shift_shift, dist_shift_sq, sub_eq_add_neg r]

omit [MetricSpace X] [Priced X] in
theorem Strip.sort (h : Strip x y r) : x ⊔ y ≤ shift (x ⊓ y) r := by
  rw [shift_inf]
  exact le_inf (sup_le (le_shift _ h.nonneg) h.2) (sup_le h.1 (le_shift _ h.nonneg))

private def Φ {X : Type*} [MetricSpace X] (x y z : X) :=
  dist x z ^ 2 + dist y z ^ 2 - dist x y ^ 2 / 2

private theorem Φ_sort (x y : X) : Φ (x ⊓ y) (x ⊔ y) ≤ Φ x y := by
  intro z
  unfold Φ
  rw [dist_inf_sup, add_comm]
  exact sub_le_sub_right (by simpa only [sup_idem, inf_idem] using dist_sup_inf_le x y z z) _

private theorem Φ_shift (x y : X) (r : ℝ) : Φ (shift x r) (shift y (-r)) = Φ x y := by
  funext z
  unfold Φ
  rw [dist_shift_shift_sq, dist_shift_sq, dist_shift_sq]
  ring

omit [MetricSpace X] [Priced X] in
private theorem half_strip (h : Strip x y r) :
    Strip (shift (x ⊓ y) (r/4)) (shift (x ⊔ y) (-(r/4))) (r/2) := by
  constructor
  · rw [shift_shift, show -(r/4)+r/2 = r/4 by ring, shift_le_shift_iff]
    exact inf_le_left.trans le_sup_left
  · rw [shift_neg_le_iff, shift_shift, shift_shift, show r/4+(r/2+r/4) = r by ring]
    exact h.sort

private theorem fold_pairs (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : Strip z w r) (he : dist x z ^ 2 + dist y w ^ 2 ≤ δ ^ 2) :
    ∃ a b, Φ a b ≤ Φ x y ∧ dist a b ≤ 2 * δ + (1/2)^n * r := by
  induction n generalizing x y z w r with
  | zero =>
    have hx := le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans he) hδ
    have hy := le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans he) hδ
    refine ⟨x, y, le_rfl, ?_⟩
    linarith only [dist_triangle x z y, dist_triangle_right z y w, h.dist_le, hx, hy]
  | succ n ih =>
    obtain ⟨a, b, hΦ, hab⟩ := ih (x := shift (x ⊓ y) (r/4))
      (y := shift (x ⊔ y) (-(r/4))) (half_strip h) (by
        rw [dist_shift, dist_shift, add_comm]
        exact (dist_sup_inf_le ..).trans he)
    rw [Φ_shift] at hΦ
    refine ⟨a, b, hΦ.trans (Φ_sort x y), ?_⟩
    rw [pow_succ, mul_assoc, one_div_mul_eq_div]
    exact hab

omit [Lattice X] [Book X] [Priced X] in
private theorem fold_diff {a b a' b' : X}
    (h : Φ a b ≤ Φ x y) (h' : Φ a' b' ≤ Φ x y) :
    dist a' a ^ 2 ≤ dist a b ^ 2 + dist a' b' ^ 2 := by
  have h1 : Φ x y a + Φ x y b ≤ dist a b ^ 2 := by
    have hx := h x
    have hy := h y
    unfold Φ at hx hy ⊢
    rw [dist_comm a x, dist_comm b x, dist_self, dist_comm y x] at hx
    rw [dist_comm a y, dist_comm b y, dist_self] at hy
    linear_combination hx + hy
  replace h1 := (add_le_add (h' a) (h' b)).trans h1
  unfold Φ at h1
  linear_combination h1 + sq_nonneg (dist b' a) + sq_nonneg (dist a' b) +
    sq_nonneg (dist b' b)

/-- Every complete priced Book is a CAT(0) metric space. -/
theorem isCAT [CompleteSpace X] : CAT.Space X := by
  apply of_midpoints
  intro x y
  choose a b hΦ he using fun n : ℕ =>
    fold_pairs (x := x) (y := y) (δ := dist x (clip x y n)) n dist_nonneg
      (clip_strip x y (Nat.cast_nonneg n)) (by simp)
  have hab : Tendsto (fun n => dist (a n) (b n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) he ?_
    simpa [Function.comp_def, mul_comm] using
      ((tendsto_const_nhds (x := x)).dist ((tendsto_clip x y).comp
        tendsto_natCast_atTop_atTop) |>.const_mul 2).add
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := 1/2) (by norm_num))
  have hc : CauchySeq a := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    refine squeeze_zero (fun _ => dist_nonneg)
      (fun p => Real.le_sqrt_of_sq_le (fold_diff (hΦ p.2) (hΦ p.1))) ?_
    simpa [Function.comp_def] using (((hab.pow 2).comp tendsto_snd).add
      ((hab.pow 2).comp tendsto_fst)).sqrt
  obtain ⟨m, ha⟩ := cauchySeq_tendsto_of_complete hc
  have hb := ha.congr_dist hab
  refine ⟨m, fun z => ?_⟩
  have h : Φ m m z ≤ Φ x y z := le_of_tendsto'
    ((((ha.dist tendsto_const_nhds).pow 2).add ((hb.dist tendsto_const_nhds).pow 2)).sub
      (((ha.dist hb).pow 2).div_const 2)) (fun n => hΦ n z)
  unfold Φ at h
  rw [dist_self, dist_comm m z, dist_comm x z, dist_comm y z] at h
  linear_combination h / 2

end cat

variable [CAT.Space X]

theorem vol_chord (x y : X) (t : I) :
    vol (chord x y t) = (1 - (t : ℝ)) * vol x + t * vol y := by
  have h (r : ℝ) := cn x y t (shift (chord x y t) r)
  simp only [dist_shift_sq, dist_self, dist_chord_left, dist_chord_right] at h
  linarith only [h 1, h (-1)]

theorem chord_shift (x y : X) (r s : ℝ) (t : I) :
    chord (shift x r) (shift y s) t = shift (chord x y t) ((1 - (t : ℝ)) * r + t * s) := by
  symm
  apply dist_le_zero.mp
  refine le_of_sq_le_sq ((cn ..).trans ?_) le_rfl
  rw [dist_shift_shift_sq, dist_shift_shift_sq, dist_shift_shift_sq,
      dist_chord_left, dist_chord_right, vol_chord]
  exact le_of_eq (by ring)

theorem chord_mono (h : x ≤ z) (h' : y ≤ w) (t : I) :
    chord x y t ≤ chord z w t := by
  apply inf_eq_left.mp
  apply dist_le_zero.mp
  refine le_of_sq_le_sq ((cn ..).trans ?_) le_rfl
  let u := chord x y t
  let v := chord z w t
  have hc := (sq_nonneg _).trans (cn z w t (u ⊔ v))
  have h1 := dist_sup_inf_le u v x z
  have h2 := dist_sup_inf_le u v y w
  unfold u v at h1 h2 hc
  rw [sup_eq_right.mpr h, inf_eq_left.mpr h, dist_chord_left, dist_chord_left] at h1
  rw [sup_eq_right.mpr h', inf_eq_left.mpr h', dist_chord_right, dist_chord_right] at h2
  have h0 := unitInterval.nonneg t
  have h3 := unitInterval.one_minus_nonneg t
  linear_combination hc + (1 - (t : ℝ)) * h1 + (t : ℝ) * h2

theorem Strip.chord (h : Strip x z r) (h' : Strip y w s) (t : I) :
    Strip (chord x y t) (chord z w t) ((1 - (t : ℝ)) * r + t * s) := by
  constructor
  · rw [← chord_shift]
    exact chord_mono h.1 h'.1 t
  · rw [← chord_shift]
    exact chord_mono h.2 h'.2 t

theorem chord_sup_le (x y z w : X) (t : I) :
    chord x y t ⊔ chord z w t ≤ chord (x ⊔ z) (y ⊔ w) t :=
  sup_le (chord_mono le_sup_left le_sup_left _) (chord_mono le_sup_right le_sup_right _)

theorem gap_chord_le (x y z w : X) (t : I) :
    gap (chord x y t) (chord z w t) ≤ (1 - (t : ℝ)) * gap x z + t * gap y w := by
  have h := vol_mono (chord_sup_le x y z w t)
  rw [vol_chord] at h
  rw [gap, gap, gap, vol_chord]
  linear_combination h

theorem call_chord_le (x y z w : X) (r s : ℝ) (t : I) :
    call (chord x y t) (chord z w t) ((1 - (t : ℝ)) * r + t * s) ≤
    (1 - (t : ℝ)) * call x z r + t * call y w s := by
  rw [call, ← chord_shift]
  exact gap_chord_le ..

section
omit [CAT.Space X] [MetricSpace X] [Priced X]
variable [Light X]

theorem tail_anti_left (h : x ≤ y) (z : X) (s : ℝ) :
    tail y z s ≤ tail x z s := by
  simpa only [zero_add, tail_zero_of_le h] using tail_triangle y x z 0 s

theorem tail_mono_right (x : X) (h : y ≤ z) (s : ℝ) :
    tail x y s ≤ tail x z s := by
  simpa only [add_zero, tail_zero_of_le h] using tail_triangle x z y s 0

theorem tail_anti (x y : X) : Antitone (tail x y) := by
  intro r s hrs
  simpa only [tail_shift_left, zero_add] using tail_anti_left (shift_mono_right x hrs) y 0

end

theorem tail_zero_chord_le (x y z w : X) (t : I) :
    tail (chord x y t) (chord z w t) 0 ≤
    (1 - (t : ℝ)) * tail x z 0 + t * tail y w 0 := by
  rw [tail_zero_eq_dist_sup x, tail_zero_eq_dist_sup y]
  exact (tail_mono_right _ (chord_mono le_sup_right le_sup_right t) _).trans
    ((tail_le_dist ..).trans (dist_chord_le ..))

theorem tail_chord_le (x y z w : X) (r s : ℝ) (t : I) :
    tail (chord x y t) (chord z w t) ((1 - (t : ℝ)) * r + t * s) ≤
    (1 - (t : ℝ)) * tail x z r + t * tail y w s := by
  simpa only [chord_shift, tail_shift_left, zero_add] using
    tail_zero_chord_le (shift x r) (shift y s) z w t

omit [Lattice X] [Book X] [Priced X] in
private theorem scale (F : X → X → ℝ → ℝ) (hz : ∀ x, F x x 0 = 0)
    (htri : ∀ x y z r s, F x z (r+s) ≤ F x y r + F y z s)
    (hc : ∀ x y z w r s (t : I),
      F (chord x y t) (chord z w t) ((1 - (t : ℝ)) * r + t * s) ≤
      (1 - (t : ℝ)) * F x z r + t * F y w s)
    (x y : X) (r : ℝ) (t : I) :
    F x (chord x y t) (t * r) = t * F x y r ∧
    F (chord x y t) x (t * r) = t * F y x r := by
  constructor
  · have h := hc x x x y 0 r t
    have h' := hc x y y y r 0 t
    simp only [chord_same, hz, mul_zero, zero_add, add_zero] at h h'
    have ht := htri x (chord x y t) y (t * r) ((1 - (t:ℝ)) * r)
    rw [← add_mul, add_sub_cancel, one_mul] at ht
    linarith only [h, h', ht]
  · have h := hc x y x x 0 r t
    have h' := hc y y x y r 0 t
    simp only [chord_same, hz, mul_zero, zero_add, add_zero] at h h'
    have ht := htri y (chord x y t) x ((1 - (t:ℝ)) * r) (t * r)
    rw [← add_mul, sub_add_cancel, one_mul] at ht
    linarith only [h, h', ht]

theorem call_to_chord (x y : X) (r : ℝ) (t : I) :
    call x (chord x y t) (t * r) = t * call x y r :=
  (scale call (by simp) call_triangle call_chord_le x y r t).1

theorem call_from_chord (x y : X) (r : ℝ) (t : I) :
    call (chord x y t) x (t * r) = t * call y x r :=
  (scale call (by simp) call_triangle call_chord_le x y r t).2

theorem tail_to_chord (x y : X) (r : ℝ) (t : I) :
    tail x (chord x y t) (t * r) = t * tail x y r :=
  (scale tail (fun _ => tail_zero_of_le le_rfl) tail_triangle tail_chord_le x y r t).1

theorem tail_from_chord (x y : X) (r : ℝ) (t : I) :
    tail (chord x y t) x (t * r) = t * tail y x r :=
  (scale tail (fun _ => tail_zero_of_le le_rfl) tail_triangle tail_chord_le x y r t).2

theorem gap_to_chord (x y : X) (t : I) :
    gap x (chord x y t) = t * gap x y := by
  simpa only [mul_zero, call_zero] using call_from_chord x y 0 t

theorem gap_from_chord (x y : X) (t : I) :
    gap (chord x y t) x = t * gap y x := by
  simpa only [mul_zero, call_zero] using call_to_chord x y 0 t

section mesh

theorem isModularLattice {Y H : Type*} [Lattice Y] [AddCommGroup H] [LinearOrder H]
    [IsOrderedAddMonoid H] [Ledger Y H] : IsModularLattice Y := by
  constructor
  intro x y z h
  set u := (x ⊔ y) ⊓ z
  set v := x ⊔ (y ⊓ z)
  have hvu : v ≤ u := le_inf (sup_le le_sup_left (inf_le_left.trans le_sup_right))
    (sup_le h inf_le_right)
  have hg : gap y v ≤ gap y u :=
    (gap_anti_right y le_sup_right).trans (by rw [gap_inf]; exact gap_anti_right y inf_le_right)
  have he : y ⊔ v = y ⊔ u := le_antisymm (sup_le_sup_left hvu _)
    (sup_le le_sup_left (inf_le_left.trans (sup_le (le_sup_left.trans le_sup_right) le_sup_left)))
  rw [gap, gap, he, sub_le_sub_iff_left] at hg
  exact (eq_of_le_of_vol hvu hg).ge

private theorem staircase {Y : Type*} [Lattice Y] [IsModularLattice Y] (n : ℕ)
    (a b : ℕ → Y) {L U : Y} (ha : Monotone a) (hb : Antitone b)
    (hU : ∀ i ≤ n, a i ⊓ b i ≤ U)
    (hL : ∀ i < n, L ≤ a i ⊔ b (i+1)) (hL0 : L ≤ b 0) (hn : b n ≤ a n) :
    L ≤ U := by
  have h (i : ℕ) (hi : i ≤ n) : L ≤ (U ⊓ a i) ⊔ b i := by
    induction i with
    | zero => exact hL0.trans le_sup_right
    | succ i ih =>
      refine (le_inf (ih (by omega)) (hL i hi)).trans ?_
      rw [sup_inf_assoc_of_le _ (inf_le_right.trans le_sup_left),
          ← inf_sup_assoc_of_le _ (hb (Nat.le_succ i)), inf_comm (b i) (a i), ← sup_assoc]
      have h := ha (Nat.le_succ i)
      exact sup_le_sup (sup_le (inf_le_inf le_rfl h)
        (le_inf (hU _ (by omega)) (inf_le_left.trans h))) le_rfl
  exact (h n le_rfl).trans (sup_le inf_le_left ((le_inf hn le_rfl).trans (hU n le_rfl)))

/-- Lattice approximation to geodesic, `2p+1` points. Also defined on Ledgers. -/
def mesh {Y H : Type*} [Lattice Y] [AddCommGroup H] [LinearOrder H]
    [IsOrderedAddMonoid H] [Ledger Y H] (p : ℕ) (δ : ℝ) (x y : Y) (t : I) : Y :=
  (Finset.range (2*p+1)).sup' (by simp) fun i =>
    shift x (t * (((i:ℝ) - p) * δ)) ⊓ shift y (((t:ℝ)-1) * (((i:ℝ) - p) * δ))

theorem chord_opposite_shift (x y : X) (r : ℝ) (t : I) :
    chord (shift x (t * r)) (shift y (((t : ℝ)-1) * r)) t = chord x y t := by
  rw [chord_shift, show (1-(t:ℝ))*(t*r) + t*(((t:ℝ)-1)*r) = 0 by ring, shift_zero]

theorem inf_le_chord (x y : X) (t : I) : x ⊓ y ≤ chord x y t :=
  (chord_same _ t).ge.trans (chord_mono inf_le_left inf_le_right _)

theorem chord_le_sup (x y : X) (t : I) : chord x y t ≤ x ⊔ y :=
  (chord_mono le_sup_left le_sup_right _).trans (chord_same _ t).le

theorem mesh_le_chord (p : ℕ) (δ : ℝ) (x y : X) (t : I) :
    mesh p δ x y t ≤ chord x y t :=
  Finset.sup'_le _ _ fun _ _ =>
    (inf_le_chord _ _ t).trans (chord_opposite_shift ..).le

theorem strip_mesh {p : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (h : Strip x y (p * δ)) (t : I) :
    Strip (mesh p δ x y t) (chord x y t) δ := by
  refine ⟨(mesh_le_chord ..).trans (le_shift _ hδ), shift_neg_le_iff.mp ?_⟩
  let : IsModularLattice X := isModularLattice
  have ht := unitInterval.nonneg t
  have ht' : (t : ℝ) - 1 ≤ 0 := sub_nonpos.mpr t.2.2
  let f (i : ℕ) := ((i:ℝ) - p) * δ
  let a (i : ℕ) := shift x (t * f i)
  let b (i : ℕ) := shift y (((t:ℝ)-1) * f i)
  have hf : Monotone f := by intro i j hij; unfold f; gcongr
  have ha : Monotone a := fun _ _ hij =>
    shift_mono_right _ (mul_le_mul_of_nonneg_left (hf hij) ht)
  have hb : Antitone b := fun _ _ hij =>
    shift_mono_right _ (mul_le_mul_of_nonpos_left (hf hij) ht')
  have hj (i : ℕ) : chord x y t ≤ a i ⊔ b i := by
    rw [← chord_opposite_shift x y (f i) t]
    exact chord_le_sup ..
  apply staircase (2*p) a b ha hb
  · intro i hi
    exact Finset.le_sup' (fun i => a i ⊓ b i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · intro i _
    rw [shift_neg_le_iff, shift_sup]
    refine (hj i).trans (sup_le_sup (le_shift _ hδ) ?_)
    unfold b f
    rw [shift_shift]
    apply shift_mono_right
    push_cast
    linear_combination mul_nonneg ht hδ
  · refine (shift_le _ (neg_nonpos.mpr hδ)).trans ((hj 0).trans (sup_le ?_ le_rfl))
    refine (shift_mono_left (t * f 0) h.1).trans ?_
    unfold b f
    dsimp only
    rw [shift_shift, Nat.cast_zero]
    exact shift_mono_right _ (by linear_combination)
  · refine (shift_mono_left _ h.2).trans ?_
    unfold a f
    dsimp only
    rw [shift_shift, Nat.cast_mul, Nat.cast_ofNat]
    exact shift_mono_right _ (by linear_combination)

end mesh

end OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.TailDecay
section

/-!
# Decay of the truncation error

Quantitative vanishing in `ShiftedLattice.tendsto_clip` when both calls decay
at an exponential scale of the distance.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

open Real MeasureTheory Set

variable {X : Type*} [Lattice X] [Book X]

/-- An exponential call bound implies a similar quadratic tail bound. -/
lemma decay_tail_sq [Light X] {x y : X} {d s : ℝ} (hd : 0 < d)
    (hxy : ∀ t, 0 ≤ t → call x y t ≤ 2 * d * exp (-t / d))
    (hs : 0 ≤ s) :
    tail x y s ^ 2 ≤ 4 * d^2 * exp (-s / d) := by
  have hi := (integrableOn_Ioi_comp_mul_left_iff (call x y) (s/d) hd).mpr
    (integrable_call_Ioi ..)
  rw [← div_le_div_iff_of_pos_right hd]
  nth_rw 1 [← mul_div_cancel₀ s hd.ne', tail_sq_scaling _ _ _ hd]
  calc
    _ ≤ 2 * ∫ t in Ioi (s/d), 2 * d * exp (-t) := by
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hi
        ((integrableOn_exp_neg_Ioi _).const_mul _) measurableSet_Ioi ?_) (by norm_num)
      intro t ht
      have ht' : 0 ≤ t := (div_nonneg hs hd.le).trans (le_of_lt ht)
      simpa [neg_div, hd.ne'] using hxy (d*t) (mul_nonneg hd.le ht')
    _ = _ := by
      rw [integral_const_mul, integral_exp_neg_Ioi, neg_div]
      field_simp
      ring

variable [MetricSpace X] [Priced X]

lemma decay_clip_exp {x y : X}
    (hxy : ∀ {t}, 0 ≤ t → call x y t ≤ 2 * dist x y * exp (-t / dist x y))
    (hyx : ∀ {t}, 0 ≤ t → call y x t ≤ 2 * dist y x * exp (-t / dist y x))
    {s : ℝ} (hs : 0 ≤ s) :
    dist x (clip x y s) ≤ 3 * dist x y * exp ((-s / dist x y) / 2) := by
  rcases eq_or_ne x y with rfl | h
  · simp [(Strip.refl _ hs).clip_eq]
  rw [dist_comm y x] at hyx
  have hd := dist_pos.mpr h
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [dist_clip_sq x y hs]
  refine (add_le_add (decay_tail_sq hd (fun _ => hxy) hs) (decay_tail_sq hd (fun _ => hyx) hs)).trans ?_
  rw [mul_pow, mul_pow, sq (exp _), ← exp_add, add_halves, ← add_mul, ← add_mul]
  gcongr
  norm_num

lemma decay_clip {x y : X}
    (hxy : ∀ {t}, 0 ≤ t → call x y t ≤ 2 * dist x y * exp (-t / dist x y))
    (hyx : ∀ {t}, 0 ≤ t → call y x t ≤ 2 * dist y x * exp (-t / dist y x))
    (s : ℝ) :
    s * dist x (clip x y s) ≤ 100 * dist x y ^ 2 := by
  rcases le_total s 0 with hs | hs
  · exact (mul_nonpos_of_nonpos_of_nonneg hs dist_nonneg).trans (by positivity)
  rcases eq_or_ne x y with rfl | h
  · simp [(Strip.refl _ hs).clip_eq]
  have hd := dist_pos.mpr h
  calc
    _ ≤ s * (3 * dist x y * exp ((-s / dist x y) / 2)) :=
      mul_le_mul_of_nonneg_left (decay_clip_exp hxy hyx hs) hs
    _ = 6 * dist x y ^ 2 * ((s / dist x y / 2) / exp (s / dist x y / 2)) := by
      rw [neg_div, neg_div, exp_neg]
      field_simp
      ring
    _ ≤ _ := by
      apply mul_le_of_le_one_right (by positivity)
        ((div_le_one (exp_pos _)).mpr ((lt_add_one _).le.trans (add_one_le_exp _))) |>.trans
      gcongr
      norm_num

end OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Interpolation
section

/-!
# Calls and W centers

A minimal compatibility condition `WOrder` gives mean convexity of calls
and tails under circle interpolation. Volumes interpolate by the arithmetic
mean even without the order condition, since they are opposite Busemann
potentials.
-/

noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

open MeasureTheory Set Filter Topology
open CAT
open scoped NNReal

/-- Monotonicity of circle centers. -/
class WOrder (X : Type*) [MetricSpace X] [WSpace X] [Preorder X] : Prop where
  wCenter_mono {u v : C(Circle, X)} : (∀ z, u z ≤ v z) → wCenter u ≤ wCenter v

export WOrder (wCenter_mono)

variable {X : Type*} [Lattice X] [Book X] [MetricSpace X] [Priced X]

def shiftLine (x : X) : Line X where
  path := shift x
  speed := 1
  dist_eq s t := by rw [dist_shift_left, mul_one]

theorem shiftLine_speed (x : X) : (shiftLine x).speed = 1 := rfl

theorem shiftLine_apply (x : X) (s : ℝ) : shiftLine x s = shift x s := rfl

omit [Lattice X] [Book X] [Priced X] in
private theorem bus_eq (r : Ray X) (y : X) (a b : ℝ)
    (h : ∀ t : ℝ≥0, dist y (r t) ^ 2 = a + 2*t*b + (t*r.speed)^2) : r.bus y = b := by
  have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.map_coe_atTop.le
  have hl := ((tendsto_const_nhds (x := a/2)).div_atTop ht).add_const b
  rw [zero_add] at hl
  refine tendsto_nhds_unique (r.tendsto_sq y) (hl.congr' ?_)
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with t (ht : 0 < (t : ℝ))
  rw [h]
  field_simp
  ring

theorem shiftLine_pos (x y : X) : (shiftLine x).pos.bus y = vol x - vol y := by
  apply bus_eq _ _ (dist x y ^ 2)
  intro t
  rw [dist_comm, Line.pos_apply, shiftLine_apply, Line.pos_speed, shiftLine_speed, dist_shift_sq,
      mul_one]

theorem shiftLine_neg (x y : X) : (shiftLine x).neg.bus y = vol y - vol x := by
  apply bus_eq _ _ (dist x y ^ 2)
  intro t
  rw [dist_comm, Line.neg_apply, shiftLine_apply, Line.neg_speed, shiftLine_speed, dist_shift_sq]
  ring

theorem shiftLine_parallel (x y : X) : y ∈ (shiftLine x).parallel := by
  simp [Line.parallel, shiftLine_pos, shiftLine_neg]

theorem shiftLine_shift [Space X] [CompleteSpace X] (x y : X) (t : ℝ) :
    (shiftLine x).shift t y = shift y t := by
  apply dist_le_zero.mp
  refine le_of_sq_le_sq ?_ le_rfl
  rw [Line.dist_shift_sq _ (shiftLine_parallel ..) (shiftLine_parallel ..), dist_comm,
      dist_shift_self, shiftLine_pos, shiftLine_pos, vol_shift, shiftLine_speed, sq_abs]
  exact le_of_eq (by ring)

variable [WSpace X]

theorem vol_wCenter (u : C(Circle, X)) :
    vol (wCenter u) = ∫ z, vol (u z) ∂circleMeasure := by
  have h := (shiftLine (u 1)).bus_wCenter (u := u) (fun z => shiftLine_parallel ..)
  simp only [shiftLine_pos] at h
  rw [integral_sub (integrable_const _) (loop_integrable (show Continuous (fun z => vol (u z)) from continuous_vol.comp u.continuous)), integral_const,
      probReal_univ, one_smul] at h
  linarith

theorem wCenter_shift [CompleteSpace X] (u v : C(Circle, X)) {t : Circle → ℝ}
    (ht : Continuous t) (h : ∀ z, v z = shift (u z) (t z)) :
    wCenter v = shift (wCenter u) (∫ z, t z ∂circleMeasure) := by
  let : Space X := isCAT
  rw [← shiftLine_shift (u 1)]
  exact Line.shift_wCenter _ (fun z => shiftLine_parallel ..) ht
    (fun z => by rw [shiftLine_shift]; exact h z)

theorem wMap_shift [CompleteSpace X] (s : ℝ) : WMap (fun x : X => shift x s) where
  continuous := continuous_shift_comp continuous_id continuous_const
  map u v h := by
    simpa using (wCenter_shift u v (t := fun _ => s) continuous_const (fun z => (h z).symm)).symm

variable [WOrder X]

theorem gap_wCenter_le (u v : C(Circle, X)) :
    gap (wCenter u) (wCenter v) ≤ ∫ z, gap (u z) (v z) ∂circleMeasure := by
  let : TopologicalLattice X := topologicalLattice
  let w : C(Circle, X) := ⟨_, u.continuous.sup v.continuous⟩
  have h : wCenter u ⊔ wCenter v ≤ wCenter w :=
    sup_le (wCenter_mono fun _ => le_sup_left) (wCenter_mono fun _ => le_sup_right)
  unfold gap
  refine (sub_le_sub_right (vol_mono h) _).trans ?_
  rw [vol_wCenter, vol_wCenter, ← integral_sub]
  · exact le_rfl
  · exact loop_integrable (continuous_vol.comp w.continuous)
  · exact loop_integrable (continuous_vol.comp v.continuous)

theorem tail_zero_wCenter_le (u v : C(Circle, X)) :
    tail (wCenter u) (wCenter v) 0 ≤ ∫ z, tail (u z) (v z) 0 ∂circleMeasure := by
  let : TopologicalLattice X := topologicalLattice
  let w : C(Circle, X) := ⟨_, u.continuous.sup v.continuous⟩
  have h : wCenter v ≤ wCenter w := wCenter_mono fun _ => le_sup_right
  refine (tail_mono_right _ h _).trans ((tail_le_dist ..).trans ?_)
  simp_rw [tail_zero_eq_dist_sup]
  exact dist_wCenter_le u w

variable [CompleteSpace X]

theorem call_wCenter_le_integral (u v : C(Circle, X)) {t : Circle → ℝ} (ht : Continuous t) :
    call (wCenter u) (wCenter v) (∫ z, t z ∂circleMeasure) ≤
    ∫ z, call (u z) (v z) (t z) ∂circleMeasure := by
  let w : C(Circle, X) := ⟨_, continuous_shift_comp u.continuous ht⟩
  rw [call, ← wCenter_shift u w ht (fun _ => rfl)]
  exact gap_wCenter_le v w

theorem tail_wCenter_le_integral (u v : C(Circle, X)) {t : Circle → ℝ} (ht : Continuous t) :
    tail (wCenter u) (wCenter v) (∫ z, t z ∂circleMeasure) ≤
    ∫ z, tail (u z) (v z) (t z) ∂circleMeasure := by
  let w : C(Circle, X) := ⟨_, continuous_shift_comp u.continuous ht⟩
  have hw (z) : w z = shift (u z) (t z) := rfl
  simpa only [wCenter_shift u w ht hw, hw, tail_shift_left, zero_add] using tail_zero_wCenter_le w v

theorem call_wCenter_le (u v : C(Circle, X)) (s : ℝ) :
    call (wCenter u) (wCenter v) s ≤ ∫ z, call (u z) (v z) s ∂circleMeasure := by
  simpa using call_wCenter_le_integral u v (t := fun _ => s) continuous_const

theorem tail_wCenter_le (u v : C(Circle, X)) (s : ℝ) :
    tail (wCenter u) (wCenter v) s ≤ ∫ z, tail (u z) (v z) s ∂circleMeasure := by
  simpa using tail_wCenter_le_integral u v (t := fun _ => s) continuous_const

theorem strip_wCenter {u v : C(Circle, X)} {s : ℝ} (h : ∀ z, Strip (u z) (v z) s) :
    Strip (wCenter u) (wCenter v) s := by
  have aux (u v : C(Circle, X)) (h : ∀ z, u z ≤ shift (v z) s) :
      wCenter u ≤ shift (wCenter v) s := by
    let w : C(Circle, X) := ⟨_, continuous_shift_comp v.continuous (continuous_const (y := s))⟩
    rw [(wMap_shift s).map v w (fun _ => rfl)]
    exact wCenter_mono h
  exact ⟨aux _ _ (fun z => (h z).1), aux _ _ (fun z => (h z).2)⟩

omit [WSpace X] [WOrder X] [CompleteSpace X]

variable {Y : Type*} [TopologicalSpace Y]

def cut (u : C(Y, X)) (x : X) (s : ℝ) : C(Y, X) :=
  ⟨fun z => clip (u z) x s, continuous_clip_comp u.continuous continuous_const continuous_const⟩

theorem strip_cut (u : C(Y, X)) (x : X) {s : ℝ} (hs : 0 ≤ s) (z : Y) :
    Strip (cut u x s z) x s := clip_strip _ _ hs

theorem tendsto_cut (u : C(Y, X)) (x : X) : Tendsto (cut u x) atTop (𝓝 u) := by
  refine ContinuousMap.tendsto_of_tendstoLocallyUniformly
    (tendstoLocallyUniformly_iff_forall_tendsto.mpr (fun z => ?_))
  have h : Tendsto (fun p : ℝ × Y => u p.2) (atTop ×ˢ 𝓝 z) (𝓝 (u z)) :=
    (u.continuous.tendsto _).comp tendsto_snd
  refine (h.prodMk_nhds ?_).mono_right (nhds_le_uniformity _)
  refine ((tendsto_clip (u z) x).comp tendsto_fst).congr_dist ?_
  rw [tendsto_iff_dist_tendsto_zero] at h
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h
  rw [dist_comm]
  exact (dist_clip_le ..).trans (by simp)

theorem dense_strip_loops (x : X) :
    Dense {u : C(Y, X) | ∃ r, 0 ≤ r ∧ ∀ z, Strip (u z) x r} := by
  intro u
  refine mem_closure_of_tendsto (tendsto_cut u x) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  exact ⟨s, hs, strip_cut u x hs⟩

end OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Disk
section

/-! W disk operations, shift and length. -/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace

open CAT MeasureTheory

variable (A : StateSpace) {X : Type}

theorem length_wCenter (u : C(Circle, A X)) :
    A.length (wCenter u) = ∫ z, A.length (u z) ∂circleMeasure := by
  let := A.alphabet (wCenter u)
  simp only [A.length_def, integral_neg]
  rw [Line.bus_wCenter _ (fun _ => A.parallel _)]

theorem shift_wCenter {u v : C(Circle, A X)}
    {t : Circle → ℝ} (ht : Continuous t) (hv : ∀ z, v z = A.shift (u z) (t z)) :
    wCenter v = A.shift (wCenter u) (∫ z, t z ∂circleMeasure) :=
  letI := A.alphabet (wCenter u)
  (A.anchorLine X).shift_wCenter (fun _ => A.parallel _) ht hv

theorem wMap_shift (t : ℝ) : WMap (fun x : A X => A.shift x t) where
  continuous := (A.isometry_shift t).continuous
  map u v h :=
    letI := A.alphabet (wCenter u)
    ((A.anchorLine X).wMap_shift A.parallel t).map u v h

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Pairing.Transfer
section

/-!
# Relaying disks

A span of W-isometric embeddings gives a comparison of disks in two spaces X and Y.
Approximate the boundary in X through the middle space. Lift/retract, then
send to Y, optionally cutting to a strip in the call space Y. All errors
are controlled by triangle inequalities and W-contractivity.
Used to pass afterglow disks back to the stable cloud in packet comparison.
-/

section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Metric CAT ShiftedLattice

variable {E X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Explicit witness for proximity in metric amalgamation. -/
def Near (a : E → X) (b : E → Y) (δ : ℝ) (x : X) (y : Y) : Prop :=
  ∃ e, dist x (a e) + dist (b e) y ≤ δ

variable {a : E → X} {b : E → Y} {x x' : X} {y y' : Y} {δ δ' : ℝ}

namespace Near

lemma zero (a : E → X) (b : E → Y) (e : E) : Near a b 0 (a e) (b e) :=
  ⟨e, by simp⟩

lemma weaken (h : Near a b δ x y) (h' : δ ≤ δ') : Near a b δ' x y :=
  h.imp fun _ k => k.trans h'

lemma left (h : Near a b δ x y) (h' : dist x' x ≤ δ') : Near a b (δ' + δ) x' y :=
  h.imp fun _ k => (add_le_add_left (dist_triangle _ _ _) _).trans
    ((add_assoc ..).trans_le (add_le_add h' k))

lemma right (h : Near a b δ x y) (h' : dist y y' ≤ δ') : Near a b (δ + δ') x y' :=
  h.imp fun _ k => (add_le_add_right (dist_triangle _ _ _) _).trans
    ((add_assoc ..).symm.trans_le (add_le_add k h'))

end Near

variable [MetricSpace E]

lemma Near.compare (h : Near a b δ x y) (h' : Near a b δ' x' y')
    (ha : Isometry a) (hb : Isometry b) :
    dist (dist x x') (dist y y') ≤ δ + δ' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  calc
    _ ≤ dist x (a e) + dist x' (a f) + (dist (b e) y + dist (b f) y') := by
      apply (dist_triangle _ (dist e f) _).trans
      exact add_le_add (by rw [← ha.dist_eq]; exact dist_dist_dist_le ..)
        (by rw [← hb.dist_eq]; exact dist_dist_dist_le ..)
    _ ≤ _ := (add_add_add_comm ..).trans_le (add_le_add he hf)

lemma Near.chord [Space E] [Space X] [Space Y]
    (h : Near a b δ x y) (h' : Near a b δ x' y')
    (ha : Isometry a) (hb : Isometry b) (t : unitInterval) :
    Near a b δ (chord x x' t) (chord y y' t) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  refine ⟨CAT.chord e f t, ?_⟩
  rw [ha.map_chord, hb.map_chord]
  apply (add_le_add (dist_chord_le ..) (dist_chord_le ..)).trans
  rw [add_add_add_comm, ←mul_add, ←mul_add]
  exact (add_le_add (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr t.property.2))
    (mul_le_mul_of_nonneg_left hf t.property.1)).trans_eq (by ring)

section

private lemma retract [Space E] [CompleteSpace E] [Nonempty E] [Space X] (ha : Isometry a) :
    ∃ p : C(X, E), ∀ x e, dist x (a (p x)) ≤ dist x (a e) ∧ dist (p x) e ≤ dist x (a e) := by
  have h := (Geoconvex.range_iso ha).projects
    ((completeSpace_iff_isComplete_range ha.isUniformInducing).mp inferInstance)
    (Set.range_nonempty a)
  choose p hp using fun x => (h x).mem
  have lp : LipschitzWith 1 p := .of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, ←ha.dist_eq, hp, hp]
    exact (h x).contract (h y)
  refine ⟨⟨p, lp.continuous⟩, fun x e => ?_⟩
  change dist x (a (p x)) ≤ _ ∧ dist (p x) e ≤ _
  rw [←ha.dist_eq, hp]
  exact ⟨(h x).dist_le (Set.mem_range_self _),
    le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans
      ((h x).sq_le (Set.mem_range_self e))) dist_nonneg⟩

variable [WSpace E] [WSpace X] [WSpace Y]
variable [Lattice Y] [Book Y] [Priced Y] [WOrder Y] [CompleteSpace Y]
variable {o : Y} {M : ℝ}

lemma strip_fill {u : C(Circle, Y)} (h : ∀ z, Strip (u z) o M) (z) : Strip (fill u z) o M := by
  unfold fill
  split_ifs
  · rw [←wCenter_const o]
    exact strip_wCenter (fun _ => h _)
  · exact h _
  · exact h _

variable [Space X] [Space E] [CompleteSpace E] [Nonempty E]

private lemma relayFills (ha : Isometry a) (aw : WMap a) (hb : Isometry b) (bw : WMap b)
    (hd : 0 ≤ δ) (hm : 0 ≤ M) {D : C(Circle, X)}
    (h : ∀ z, ∃ y, Strip y o M ∧ Near a b δ (D z) y) :
    ∃ G : C(Circle, Y), (∀ z, Strip (fill G z) o M) ∧
      ∀ z ∈ closedBall (0:ℂ) 1, Near a b (3 * δ) (fill D z) (fill G z) := by
  obtain ⟨p, hp⟩ := retract ha
  let e := p.comp D
  let x := (ContinuousMap.mk a ha.continuous).comp e
  let y := (ContinuousMap.mk b hb.continuous).comp e
  let G := cut y o M
  have ex : dist D x ≤ δ := (ContinuousMap.dist_le hd).mpr fun z => by
    obtain ⟨_, _, w, hw⟩ := h z
    exact (hp (D z) w).1.trans ((le_add_of_nonneg_right dist_nonneg).trans hw)
  have ey : dist y G ≤ δ + δ := (ContinuousMap.dist_le (add_nonneg hd hd)).mpr fun z => by
    obtain ⟨u, us, w, hw⟩ := h z
    have hu : dist (y z) u ≤ δ := calc
      _ ≤ dist (b (p (D z))) (b w) + dist (b w) u := dist_triangle _ _ _
      _ ≤ _ := by rw [hb.dist_eq]; exact (add_le_add (hp (D z) w).2 le_rfl).trans hw
    apply (dist_triangle _ u _).trans (add_le_add hu ?_)
    rw [dist_comm, ←us.clip_eq]
    exact (dist_clip_le ..).trans (by simpa using hu)
  refine ⟨G, strip_fill (strip_cut y o hm), fun z hz => ⟨fill e z, ?_⟩⟩
  rw [aw.fill_map e x (fun _ => rfl) hz, bw.fill_map e y (fun _ => rfl) hz]
  exact (add_le_add ((dist_fill_le hz D x).trans ex) ((dist_fill_le hz y G).trans ey)).trans_eq
    (by ring)

/-- If an X-disk is approximated along the boundary by points of Y in a strip,
then the whole disk can be approximated by a single strip-valued disk.
The comparison is through the common space E. -/
theorem relay [DiskSpace Y] (ha : Isometry a) (aw : WMap a)
    (hb : Isometry b) (bw : WMap b) (hd : 0 ≤ δ) (hm : 0 ≤ M)
    {D : ℂ → X} (Dhol : WHolo D (closedBall 0 1))
    (h : ∀ z : Circle, ∃ y, Strip y o M ∧ Near a b δ (D z) y) :
    ∃ G : ℂ → Y, WHolo G (closedBall 0 1) ∧ (∀ z, Strip (G z) o M) ∧
      ∀ z ∈ closedBall (0:ℂ) 1, Near a b (3 * δ) (D z) (G z) := by
  let d : C(Circle, X) :=
    ⟨fun z => D z, Dhol.continuousOn.comp_continuous (show Continuous (fun z : Circle =>
      (z:ℂ)) from continuous_subtype_val) fun z => sphere_subset_closedBall z.property⟩
  obtain ⟨G, s, n⟩ := relayFills ha aw hb bw hd hm (D:=d) h
  exact ⟨fill G, wholo_fill G, s, fun z hz => by
    rw [Dhol.eq_fill d (fun _ => rfl) hz]; exact n z hz⟩

end

lemma Near.left_le (h : Near a b δ x y) (h' : Near a b δ' x' y')
    (ha : Isometry a) (hb : Isometry b) :
    dist x x' ≤ δ + δ' + dist y y' :=
  sub_le_iff_le_add.mp ((le_abs_self _).trans (h.compare h' ha hb))

lemma Near.right_le (h : Near a b δ x y) (h' : Near a b δ' x' y')
    (ha : Isometry a) (hb : Isometry b) :
    dist y y' ≤ δ + δ' + dist x x' :=
  sub_le_iff_le_add.mp ((le_abs_self _).trans ((dist_comm ..).trans_le (h.compare h' ha hb)))

end OAI.NumberTheory.Transcendence.Schanuel.Pairing

end
end
end
