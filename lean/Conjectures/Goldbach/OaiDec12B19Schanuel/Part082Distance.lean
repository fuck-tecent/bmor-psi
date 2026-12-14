import Conjectures.Goldbach.OaiDec12B19Schanuel.Part052Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part053NormalRegister
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part054Completeness
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part055StepArrow
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part058DiskProducts
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part075Cost

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.Envelope
section

/-!
# Proof tools: dry-out between narrow stops

The relative clip cuts any object down to a thin neighborhood of another.
Compared to the original object it only sees D at shifted temperatures.

We also work with an envelope, the real supremum of shifted D, when
bounded.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

open scoped Alphabet
variable {ι : Type*} {B : ScaledFamily ι} {X : ι → Type}
variable [StateSpace.Facts] [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable {l u s : ℝ} {x y : LimitState B X}

/-- Clip x between narrow stops around y. -/
def dry (x y : LimitState B X) (s : ℝ) : LimitState B X :=
  (x ⊔ y.shift (-s)) ⊓ y.shift s

theorem le_dry (hs : 0 ≤ s) : y.shift (-s) ≤ dry x y s :=
  le_inf le_sup_right (shift_mono_right y (by linarith))

theorem dry_le : dry x y s ≤ y.shift s := inf_le_right

theorem Band.dry (hx : Band l u x) (hy : Band l u y) (hs : 0 ≤ s) : Band l u (LimitState.dry x y s) :=
  ⟨hx.ordered,
   le_inf (hx.lower.trans le_sup_left) (hy.lower.trans (le_shift _ hs)),
   inf_le_left.trans (sup_le hx.upper ((shift_le _ (neg_nonpos.mpr hs)).trans hy.upper))⟩

theorem D_dry (hs : 0 ≤ s) : D (dry x y s) x = D (y.shift (-s)) x := by
  refine le_antisymm ?_ (D_mono_left (le_dry hs) _)
  refine (D_mono_left inf_le_left x).trans ?_
  rw [sup_comm, D_sup_left_of_le le_rfl]

theorem D_to_dry : D x (dry x y s) = D (x.shift (-s)) y := by
  rw [dry, inf_comm, D_inf_right_of_le le_sup_left,
    ← D_shift _ _ (-s), shift_neg_cancel]

theorem D_dry_le (hs : 0 ≤ s) : D (dry x y s) y ≤ D x y := by
  refine (D_mono_left inf_le_left y).trans ?_
  rw [D_sup_left_of_le (shift_le y (neg_nonpos.mpr hs))]

theorem D_to_dry_le (hs : 0 ≤ s) : D y (dry x y s) ≤ D y x := by
  rw [dry, D_inf_right_of_le (le_shift y hs)]
  exact D_anti_right le_sup_left _

theorem shifted_triangle (x y z : LimitState B X) (s t : ℝ) :
    D (x.shift (-(s+t))) z ≤ D (x.shift (-s)) y + D (y.shift (-t)) z := by
  rw [neg_add, ← shift_shift]
  simpa using D_triangle ((x.shift (-s)).shift (-t)) (y.shift (-t)) z

structure Envelope (x y : LimitState B X) (L : ℝ) : Prop where
  bound (s : ℝ) (hs : 0 < s) : D (x.shift (-s)) y ≤ (algebraMap ℝ (RealGerm B.U)) L
  approx (ε : ℝ) (hε : 0 < ε) : ∃ s > (0:ℝ), (algebraMap ℝ (RealGerm B.U)) L ≤ D (x.shift (-s)) y + (algebraMap ℝ (RealGerm B.U)) ε

theorem exists_envelope (h : ∃ c, ∀ s > (0:ℝ), D (x.shift (-s)) y ≤ (algebraMap ℝ (RealGerm B.U)) c) :
    ∃ L, Envelope x y L := by
  let S := {c | ∀ s > (0:ℝ), D (x.shift (-s)) y ≤ (algebraMap ℝ (RealGerm B.U)) c}
  have hs : S.Nonempty := h
  have hb : BddBelow S :=
    ⟨0, fun _ hc => (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp
        ((map_zero _).trans_le ((D_nonneg ..).trans (hc 1 one_pos)))⟩
  refine ⟨sInf S, ?_, ?_⟩
  · intro s hs'
    rw [← (x.shift _).represents.D_eq y.represents, ← trim_const]
    apply trim_gap
    intro ε hε
    obtain ⟨c,hc,hc'⟩ := exists_lt_of_csInf_lt hs (lt_add_of_pos_right _ hε)
    rw [trim_const, ← map_add]
    exact le_trans (((x.shift _).represents.D_eq y.represents).trans_le (hc s hs'))
      ((algebraMap_strictMono _).monotone hc'.le)
  · intro ε hε
    by_contra! hn
    apply (sub_lt_self (sInf S) hε).not_ge
    apply csInf_le hb
    intro s hs'
    rw [map_sub, le_sub_iff_add_le]
    exact (hn s hs').le

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.Quasilinearization
section

/-!
# Quasilinearization of limit states

The bracket pairs two increments using squared distances. Comparable
increases have nonnegative pairing.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

namespace LimitState

variable {ι : Type*} {B : ScaledFamily ι} {X : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)]
variable [∀ i, Alphabet (X i)]

/-- Polarization on two increments a→b and c→d. -/
def bracket (a b c d : LimitState B X) : RealGerm B.U :=
  (sq a d + sq b c - sq a c - sq b d) / 2

theorem bracket_rep (a b c d : LimitState B X) :
    bracket a b c d =
      B.eval (fun i => CAT.cross (a.rep i) (b.rep i) (c.rep i) (d.rep i)) := by
  simp only [CAT.cross, Scale.eval_div_const, Scale.eval_sub, Scale.eval_add,
    map_ofNat, bracket, sq, StateFamily.sq]

theorem bracket_comm (a b c d : LimitState B X) :
    bracket a b c d = bracket c d a b := by
  rw [bracket_rep, bracket_rep]
  exact B.eval_congr (Eventually.of_forall fun _ => CAT.cross_symm ..)

@[simp] theorem bracket_self (a b : LimitState B X) : bracket a b a b = sq a b := by
  rw [bracket_rep]
  simp only [CAT.cross_self, sq, StateFamily.sq]

@[simp] theorem bracket_base (a b c : LimitState B X) : bracket a b c c = 0 := by
  rw [bracket]
  ring

@[simp] theorem bracket_base' (a b c : LimitState B X) : bracket a a b c = 0 := by
  rw [bracket_comm, bracket_base]

theorem bracket_add (a b c d e : LimitState B X) :
    bracket a b c e + bracket a b e d = bracket a b c d := by
  simp only [bracket_rep, ← Scale.eval_add]
  exact B.eval_congr (Eventually.of_forall fun _ => (CAT.cross_add ..).symm)

theorem bracket_add' (a b c d e : LimitState B X) :
    bracket a e c d + bracket e b c d = bracket a b c d := by
  rw [bracket_comm a e, bracket_comm e b, bracket_add, bracket_comm]

theorem bracket_neg (a b c d : LimitState B X) :
    -bracket a b c d = bracket a b d c := by
  rw [neg_eq_iff_add_eq_zero, bracket_add, bracket_base]

theorem bracket_neg' (a b c d : LimitState B X) :
    -bracket a b c d = bracket b a c d := by
  rw [bracket_comm, bracket_neg, bracket_comm]

theorem bracket_square (a b c : LimitState B X) :
    sq a c = sq a b + sq b c + 2 * bracket a b b c := by
  rw [bracket, sq_self]
  ring

theorem bracket_shift (a b c : LimitState B X) (s : ℝ) :
    bracket a b c (shift c s) =
      algebraMap ℝ _ s * (length b - length a) := by
  rw [bracket_comm, bracket, sq_shift, sq_shift]
  ring

theorem bracket_unshift (a b c : LimitState B X) (s : ℝ) :
    bracket a b (shift c (-s)) c =
      algebraMap ℝ _ s * (length b - length a) := by
  rw [← bracket_neg, bracket_shift, map_neg, neg_mul, neg_neg]

/-- IntervalContraction CN. -/
theorem sq_intervalContraction (a b c d : LimitState B X) (t : I) :
    sq (geo a c t) (geo b d t) ≤
      (1 - algebraMap ℝ _ t) ^ 2 * sq a b +
      algebraMap ℝ _ t ^ 2 * sq c d +
      2 * (1 - algebraMap ℝ _ t) * algebraMap ℝ _ t * bracket a b c d := by
  rw [← (a.represents.geo c.represents t).sq_eq (b.represents.geo d.represents t), bracket_rep]
  simpa only [sq, StateFamily.sq, StateFamily.geo, Scale.eval_add, Scale.eval_const_mul, map_pow, map_sub,
    map_mul, map_one, map_ofNat] using B.eval_mono (Eventually.of_forall fun i =>
    CAT.cn_joint (a.rep i) (b.rep i) (c.rep i) (d.rep i) t)

theorem bracket_young (a b c d : LimitState B X) (r : ℝ) :
    2 * algebraMap ℝ _ r * bracket a b c d ≤ algebraMap ℝ _ r ^ 2 * sq a b + sq c d := by
  rw [bracket_rep, ← map_ofNat (algebraMap ℝ (RealGerm B.U)) 2, ← map_mul, ← map_pow]
  simp only [sq, StateFamily.sq, ← Scale.eval_const_mul, ← Scale.eval_add]
  apply B.eval_mono
  filter_upwards with i
  generalize a.rep i = x, b.rep i = y, c.rep i = z, d.rep i = w
  have h : r * CAT.cross x y z w ≤ |r| * (dist x y * dist z w) :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact CAT.abs_cross_le ..)
  linear_combination 2*h + sq_nonneg (|r| * dist x y - dist z w) +
    (dist x y)^2 * sq_abs r

theorem bracket_le (a b c d : LimitState B X) :
    2 * bracket a b c d ≤ sq a b + sq c d := by
  simpa using bracket_young a b c d 1

theorem sq_quad (a b c d : LimitState B X) :
    sq a d + sq b c ≤ sq a c + sq b d + sq a b + sq c d := by
  have h := bracket_le a b c d
  rw [bracket] at h
  linear_combination h

variable {a b c d : LimitState B X} {s : ℝ}

/-- Monge inequality. -/
theorem sq_monge (h : a ≤ b) (k : c ≤ d) :
    sq a c + sq b d ≤ sq a d + sq b c := by
  simpa only [inf_eq_left.mpr h, sup_eq_right.mpr h, inf_eq_right.mpr k,
    sup_eq_left.mpr k] using sq_compare a d b c

theorem bracket_nonneg (h : a ≤ b) (k : c ≤ d) : 0 ≤ bracket a b c d := by
  rw [bracket, sub_sub]
  exact div_nonneg (sub_nonneg.mpr (sq_monge h k)) zero_le_two

theorem bracket_mono (h : a ≤ b) (k : c ≤ d) (e : LimitState B X) :
    bracket a b e c ≤ bracket a b e d := by
  rw [← bracket_add a b e d c]
  exact le_add_of_nonneg_right (bracket_nonneg h k)

theorem bracket_anti (h : a ≤ b) (k : c ≤ d) (e : LimitState B X) :
    bracket a b d e ≤ bracket a b c e := by
  rw [← bracket_add a b c e d]
  exact le_add_of_nonneg_left (bracket_nonneg h k)

theorem sq_via (h : a ≤ b) (k : b ≤ c) : sq a b + sq b c ≤ sq a c := by
  rw [bracket_square a b c]
  exact le_add_of_nonneg_right (mul_nonneg zero_le_two (bracket_nonneg h k))

theorem sq_mono (h : a ≤ b) (k : b ≤ c) : sq a b ≤ sq a c :=
  (le_add_of_nonneg_right (sq_ge_zero ..)).trans (sq_via h k)

theorem sq_anti (h : a ≤ b) (k : b ≤ c) : sq b c ≤ sq a c :=
  (le_add_of_nonneg_left (sq_ge_zero ..)).trans (sq_via h k)

theorem bracket_le_of_shift (h : a ≤ b) (k : d ≤ shift c s) :
    bracket a b c d ≤ algebraMap ℝ _ s * D b a :=
  (bracket_mono h k c).trans_eq (by rw [bracket_shift, D_of_le h])

theorem sq_le_of_shift (h : a ≤ b) (k : b ≤ shift a s) :
    sq a b ≤ algebraMap ℝ _ s * D b a := by
  rw [← bracket_self]
  exact bracket_le_of_shift h k

theorem bracket_le_D (a b : LimitState B X) (h : c ≤ d) (k : d ≤ shift c s) :
    bracket a b c d ≤ algebraMap ℝ _ s * D b a := by
  rw [bracket_comm]
  refine (bracket_mono h (show b ≤ b ⊔ a from le_sup_left) a).trans ?_
  rw [bracket_comm, ← D_sup_left_of_le (le_refl a) b]
  exact bracket_le_of_shift le_sup_right k

/-! Diamonds -/

/-- Opposite sides have equal length squared. -/
theorem sq_opposite (a b : LimitState B X) :
    sq b (a ⊔ b) = sq (a ⊓ b) a := by
  apply le_antisymm
  · simpa using sq_sup_left (a ⊓ b) a b
  · rw [sup_comm, inf_comm]
    simpa using sq_inf_left b (b ⊔ a) a

theorem sq_via_inf (a b : LimitState B X) :
    sq a b = sq (a ⊓ b) a + sq (a ⊓ b) b := by
  apply le_antisymm
  · have h := sq_monge (inf_le_left (a := a) (b := b)) (inf_le_right (a := a) (b := b))
    rw [sq_self, zero_add, add_comm, sq_comm a (a ⊓ b)] at h
    exact h
  · have h := sq_compare a b b b
    rw [inf_idem, sup_idem, sq_comm (a ⊔ b), sq_opposite, sq_self, add_zero, add_comm] at h
    exact h

theorem sq_via_sup (a b : LimitState B X) :
    sq a b = sq a (a ⊔ b) + sq b (a ⊔ b) := by
  rw [sq_opposite, sup_comm, sq_opposite, inf_comm b, add_comm, ← sq_via_inf]

theorem sq_diagonal (a b : LimitState B X) : sq (a ⊓ b) (a ⊔ b) = sq a b := by
  apply le_antisymm
  · have h := sq_quad (a ⊓ b) a b (a ⊔ b)
    linear_combination h - sq_via_inf a b - sq_via_sup a b
  · rw [sq_via_inf a b, ← sq_opposite, add_comm]
    exact sq_via inf_le_right le_sup_right

theorem bracket_inf (a b : LimitState B X) : bracket (a ⊓ b) a (a ⊓ b) b = 0 := by
  rw [bracket, sq_self, sq_via_inf a b, sq_comm a]
  ring

theorem bracket_sup (a b : LimitState B X) : bracket a (a ⊔ b) b (a ⊔ b) = 0 := by
  rw [bracket, sq_self, sq_via_sup a b, sq_comm (a ⊔ b)]
  ring

end LimitState
end OAI.NumberTheory.Transcendence.Schanuel.Growth
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.MetricSlope
section

/-!
# Metric slope inequality for limit states
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

namespace LimitState

variable {ι : Type*} {B : ScaledFamily ι} {X : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)]
variable [∀ i, Alphabet (X i)]

theorem bracket_cut (a b : LimitState B X) (s : ℝ) :
    let c := b ⊓ shift a s
    bracket a c c b = algebraMap ℝ _ s * D b c := by
  dsimp only
  rw [bracket_comm, D_of_le inf_le_left, ← bracket_shift _ _ a s,
    ← bracket_add _ _ a (shift a s) (b ⊓ shift a s), bracket_inf, add_zero]

theorem bracket_cut' (a b : LimitState B X) (s : ℝ) :
    let c := a ⊔ shift b (-s)
    bracket a c c b = algebraMap ℝ _ s * D c a := by
  dsimp only
  rw [D_of_le le_sup_left, ← bracket_unshift _ _ b s,
    ← bracket_add _ _ (shift b (-s)) b (a ⊔ shift b (-s)), bracket_sup, zero_add]

theorem sq_cut (a b : LimitState B X) (s : ℝ) :
    let c := b ⊓ shift a s
    sq a b = sq a c + sq c b + 2 * algebraMap ℝ _ s * D b c := by
  dsimp only
  rw [mul_assoc, ← bracket_cut]
  exact bracket_square ..

theorem sq_cut' (a b : LimitState B X) (s : ℝ) :
    let c := a ⊔ shift b (-s)
    sq a b = sq a c + sq c b + 2 * algebraMap ℝ _ s * D c a := by
  dsimp only
  rw [mul_assoc, ← bracket_cut']
  exact bracket_square ..

variable {a b : LimitState B X} {s : ℝ}

/-- Upper and lower slope bounds, cutting from below. -/
theorem slope (h : a ≤ b) (hs : 0 ≤ s) :
    let c := b ⊓ shift a s
    2 * algebraMap ℝ _ s * D b c ≤ sq b a - sq b c ∧
    sq b a - sq b c ≤ 2 * algebraMap ℝ _ s * D b a := by
  let c := b ⊓ shift a s
  have h₁ : a ≤ c := le_inf h (le_shift _ hs)
  have h₂ : c ≤ b := inf_le_left
  rw [sq_comm b a, sq_cut a b s, sq_comm c b]
  constructor
  · linear_combination sq_ge_zero a c
  · have bound := sq_le_of_shift h₁ (show c ≤ shift a s from inf_le_right)
    have key := sq_ge_zero a c
    rw [D_of_le h₁] at bound
    rw [D_of_le h₂, D_of_le h]
    linear_combination 2 * bound + key

/-- Upper and lower slope bounds, cutting from above. -/
theorem slope' (h : a ≤ b) (hs : 0 ≤ s) :
    let c := a ⊔ shift b (-s)
    2 * algebraMap ℝ _ s * D c a ≤ sq a b - sq a c ∧
    sq a b - sq a c ≤ 2 * algebraMap ℝ _ s * D b a := by
  let c := a ⊔ shift b (-s)
  have h₁ : a ≤ c := le_sup_left
  have h₂ : c ≤ b := sup_le h (shift_le _ (neg_nonpos.mpr hs))
  rw [sq_cut' a b s]
  constructor
  · linear_combination sq_ge_zero c b
  · have bound := sq_le_of_shift h₂ (show b ≤ shift c s from le_shift_iff.mpr le_sup_right)
    have key := sq_ge_zero c b
    rw [D_of_le h₂] at bound
    rw [D_of_le h₁, D_of_le h]
    linear_combination 2 * bound + key

theorem D_shift_bound (a b : LimitState B X) (s : ℝ) :
    2 * algebraMap ℝ _ s * D (shift a (-s)) b ≤ sq a b := by
  rw [sq_comm, sq_cut' b a s, sup_comm, D_sup_left_of_le (le_refl b)]
  exact le_add_of_nonneg_left (add_nonneg (sq_ge_zero ..) (sq_ge_zero ..))

theorem D_shift_le (a b : LimitState B X) (_hs : 0 ≤ s) :
    2 * algebraMap ℝ _ s * D (shift a (-s)) b ≤ sq a b :=
  D_shift_bound a b s

theorem shift_le_of_sq_eq_zero (h : sq a b = 0) (hs : 0 < s) :
    shift a (-s) ≤ b := by
  have p : (0 : RealGerm B.U) < algebraMap ℝ _ s := by
    simpa using (algebraMap_strictMono (RealGerm B.U)) hs
  rw [le_def]
  by_contra k
  exact (D_shift_bound a b s).not_gt (by
    rw [h]; exact mul_pos (by positivity) (lt_of_le_of_ne (D_nonneg ..) (Ne.symm k)))

theorem D_gain (h : ¬ a ≤ b) :
    ∃ r > (0 : ℝ), algebraMap ℝ _ r ≤ D a b := by
  have k : 0 < D a b := lt_of_le_of_ne (D_nonneg ..) (fun e => h (le_def.mpr e.symm))
  obtain ⟨r, p, hr⟩ := trim_pos_iff.mp k
  refine ⟨r, p, ?_⟩
  rw [← trim_const]
  exact trim_mono hr

theorem D_young (a b : LimitState B X) (r : ℝ) :
    2 * algebraMap ℝ _ r * D a b ≤ algebraMap ℝ _ r ^ 2 * sq a b + B.mass X := by
  have h := bracket_young (a ⊓ b) a a (shift a 1) r
  rw [bracket_shift, map_one, one_mul, ← D_via_inf, sq_comm a, sq_shift] at h
  simp only [sq_self, map_one, sub_self, mul_zero, one_pow, one_mul, zero_add] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) le_rfl)
  rw [sq_via_inf a b]
  exact le_add_of_nonneg_right (sq_ge_zero ..)

private theorem le_of_mass {c : ℝ} (h : B.mass X ≤ algebraMap ℝ _ c)
    (k : sq a b = 0) : a ≤ b := by
  by_contra l
  obtain ⟨r, p, hr⟩ := D_gain l
  let t := (|c|+1) / r
  have ord := algebraMap_strictMono (α := ℝ) (RealGerm B.U)
  have pt : 0 < algebraMap ℝ (RealGerm B.U) t := by
    simpa using ord (by unfold t; positivity : 0 < t)
  have hx := D_young a b t
  rw [k, mul_zero, zero_add] at hx
  have low : c < 2 * t * r := by
    rw [mul_assoc, show t * r = |c|+1 from div_mul_cancel₀ _ p.ne']
    linarith [le_abs_self c, abs_nonneg c]
  apply (ord low).not_ge
  rw [map_mul, map_mul, map_ofNat]
  exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans (hx.trans h)

/-- At finite mass, squared distance separates. -/
theorem sq_eq_zero_iff_of_mass_le {c : ℝ} (h : B.mass X ≤ algebraMap ℝ _ c) :
    sq a b = 0 ↔ a = b :=
  ⟨fun k => le_antisymm (le_of_mass h k) (le_of_mass h ((sq_comm b a).trans k)),
    by rintro rfl; exact sq_self _⟩

end LimitState
end OAI.NumberTheory.Transcendence.Schanuel.Growth
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.Clipping
section

/-!
# Normalization by clipping and diagonal extraction

At soft pairs D is lower semicontinuous along square limits. On normal classes
square distance separates, and bounded-D regions are complete.

The central lemma is normalization: given trigger pair y,w local and a
possibly radically different reference r with squared distance zero from w,
extract z normal to r with squared distance zero from y.
This works by drying-out at r, with edge mass control by comparison to w.
-/

section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

open Filter Topology
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι}
variable [StateSpace.Facts]
variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable {x y z w u v : LimitState B X}

variable {s t : ℝ} {a b : ℕ → LimitState B X}

private theorem shift_small {ε : ℝ} (hs : 0 < s) (h : sq x y ≤ (algebraMap ℝ (RealGerm B.U)) (2 * s * ε)) :
    D (x.shift (-s)) y ≤ (algebraMap ℝ (RealGerm B.U)) ε := by
  rw [map_mul, map_mul, map_ofNat] at h
  exact le_of_mul_le_mul_left ((D_shift_le x y hs.le).trans h) (by positivity)

theorem thin_sq (hs : 0 ≤ s) (ha : x ≤ y.shift s) (hb : y ≤ x.shift s) :
    sq x y ≤ (algebraMap ℝ (RealGerm B.U)) s * (D x y + D y x) := by
  rw [← sq_diagonal x y]
  have e : D (x ⊔ y) (x ⊓ y) = D x y + D y x := by
    rw [D_of_le (inf_le_left.trans le_sup_left), length_sup, inf_comm, length_inf]; ring
  rw [← e]
  apply sq_le_of_shift (inf_le_left.trans le_sup_left)
  rw [shift_inf]
  exact le_inf (sup_le (le_shift x hs) hb) (sup_le ha (le_shift y hs))

theorem SqLE.shift_le (h : SqLE x y) (hs : 0 < s) : x.shift (-s) ≤ y :=
  (shift_le_of_sq_eq_zero h hs).trans inf_le_right

theorem Soft.lsc (h : Soft x y) (ha : SqLim a x) (hb : SqLim b y)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, D x y ≤ D (a n) (b n) + (algebraMap ℝ (RealGerm B.U)) ε := by
  let d := ε / 3
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨t, ht, hf⟩ := h _ hd
  have pos : 0 < 2 * (t/2) * d := by positivity
  filter_upwards [ha _ pos, hb _ pos] with n hn kn
  have hx := shift_small (half_pos ht) ((sq_comm ..).trans_le hn)
  have hy := shift_small (half_pos ht) kn
  have mid : D ((a n).shift (-(t/2))) y ≤ D (a n) (b n) + (algebraMap ℝ (RealGerm B.U)) d := by
    refine (D_triangle _ ((b n).shift (-(t/2))) _).trans ?_
    rw [D_shift]
    exact add_le_add le_rfl hy
  have both := (shifted_triangle x (a n) y _ _).trans (add_le_add hx mid)
  rw [add_halves] at both
  have hs : (algebraMap ℝ (RealGerm B.U)) d + (algebraMap ℝ (RealGerm B.U)) d + (algebraMap ℝ (RealGerm B.U)) d = (algebraMap ℝ (RealGerm B.U)) ε := by
    rw [← map_add, ← map_add]; congr 1; dsimp [d]; ring
  rw [fee] at hf
  linarith

/-- Defect bound persists if right-hand side is trimmed. -/
theorem Soft.lsc_trim (h : Soft x y) (ha : SqLim a x) (hb : SqLim b y)
    {g : ι → ℝ} (hc : ∀ n, D (a n) (b n) ≤ trim B.U g) :
    D x y ≤ trim B.U g := by
  rw [← x.represents.D_eq y.represents]
  apply trim_gap
  intro ε hε
  obtain ⟨n, hn⟩ := (h.lsc ha hb hε).exists
  exact ((x.represents.D_eq y.represents).trans_le hn).trans (add_le_add (hc n) le_rfl)

theorem Soft.lsc_real (h : Soft x y) (ha : SqLim a x) (hb : SqLim b y)
    {c : ℝ} (hc : ∀ n, D (a n) (b n) ≤ (algebraMap ℝ (RealGerm B.U)) c) :
    D x y ≤ (algebraMap ℝ (RealGerm B.U)) c := by
  rw [← trim_const]
  exact h.lsc_trim ha hb (by simpa)

theorem Soft.lsc_D (h : Soft x y) (ha : SqLim a x) (hb : SqLim b y)
    (hc : ∀ n, D (a n) (b n) ≤ D u v) :
    D x y ≤ D u v := by
  rw [← u.represents.D_eq v.represents] at hc ⊢
  exact h.lsc_trim ha hb hc

theorem Soft.dual_bound (h : Soft x y) (hx : sq u x = 0) (hy : sq v y = 0) :
    D x y ≤ D u v :=
  h.lsc_D (.of_sq_zero hx) (.of_sq_zero hy) fun _ => le_rfl

theorem SqLE.le (h : SqLE x y) (hs : Soft x y) : x ≤ y :=
  le_def.mpr (le_antisymm ((hs.dual_bound (sq_backwards h) (sq_self _)).trans
    (le_def.mp inf_le_right).le) (D_nonneg ..))

theorem Normal.le_iff (h : Normal x y) : x ≤ y ↔ SqLE x y :=
  ⟨SqLE.of_le, fun hs => hs.le h.soft⟩

theorem Normal.eq (h : Normal x y) (hs : sq x y = 0) : x = y :=
  le_antisymm (h.le_iff.mpr (.of_eq hs)) (h.symm.le_iff.mpr (.of_eq (sq_backwards hs)))

/-- Sandwich with possibly foreign stop. -/
theorem Normal.stop_le (h : Normal x y) (hz : z ≤ x) (hs : SqLE z y) : z ≤ y :=
  hs.le ((Soft.of_le hz).trans h.soft)

theorem Normal.le_stop (h : Normal x y) (hz : x ≤ z) (hs : SqLE y z) : y ≤ z :=
  hs.le (h.soft'.trans (.of_le hz))

/-! ## Drying -/

private theorem shift_bound (hx : sq x u = 0) (hy : sq y v = 0)
    (hs : 0 < s) (t : ℝ) :
    D (x.shift (-(s+t))) y ≤ D (u.shift (-t)) v := by
  let m := s / 2
  calc
    _ = D (((x.shift (-m)).shift (-t)).shift (-m)) y := by
      rw [shift_shift, shift_shift]
      congr 2
      dsimp [m]
      ring
    _ ≤ D (((x.shift (-m)).shift (-t)).shift (-m)) (v.shift (-m)) :=
      D_anti_right (shift_le_of_sq_eq_zero (sq_backwards hy) (half_pos hs)) _
    _ ≤ _ := by
      rw [D_shift]
      exact D_mono_left (shift_mono_left (shift_le_of_sq_eq_zero hx (half_pos hs)) _) _

private theorem env (hx : sq x u = 0) (hy : sq y v = 0) (h : Local u v) :
    ∃ L, Envelope x y L := by
  obtain ⟨c, hc⟩ := h.finite
  refine exists_envelope ⟨c, fun s hs => le_trans ?_ hc⟩
  simpa using shift_bound hx hy hs 0

private theorem clean {L : ℝ} (hx : sq x u = 0) (hy : sq y v = 0)
    (h : Envelope x y L) (hd : D u v ≤ (algebraMap ℝ (RealGerm B.U)) L) : Soft u v := by
  intro ε hε
  obtain ⟨s, hs, hs'⟩ := h.approx ε hε
  have h' := shift_bound hx hy (half_pos hs) (s/2)
  rw [add_halves] at h'
  exact ⟨_, half_pos hs, sub_le_iff_le_add'.mpr ((hd.trans hs').trans (add_le_add h' le_rfl))⟩

variable {r : LimitState B X}

private theorem dry_close (h : Local x w) (hr : sq r w = 0) (ε : ℝ) (he : 0 < ε) :
    ∃ s > (0:ℝ), sq (dry r x s) x ≤ (algebraMap ℝ (RealGerm B.U)) ε := by
  obtain ⟨a, ha⟩ := h.finite'
  obtain ⟨b, hb⟩ := h.finite
  let c := max (a+b) 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right ..)
  let s := ε / 2 / c
  have hs : 0 < s := by positivity
  refine ⟨s, hs, ?_⟩
  have dry_zero : sq (dry r x s) (dry w x s) ≤ 0 :=
    (sq_inf_left ..).trans ((sq_sup_left ..).trans hr.le)
  have dry_shift : x ≤ (dry w x s).shift s := by
    simpa using shift_mono_left (show _ ≤ dry w x s from le_dry hs.le) s
  have dl : D (dry w x s) x + D x (dry w x s) ≤ (algebraMap ℝ (RealGerm B.U)) c :=
    (add_le_add ((D_dry_le hs.le).trans ha) ((D_to_dry_le hs.le).trans hb)).trans
      (by rw [← map_add]; exact (algebraMap_strictMono _).monotone (le_max_left ..))
  have sm := (thin_sq hs.le dry_le dry_shift).trans
    (mul_le_mul_of_nonneg_left dl (by positivity))
  rw [← map_mul, show s * c = ε/2 from div_mul_cancel₀ _ hc.ne', map_div₀, map_ofNat] at sm
  exact (sq_triangle _ (dry w x s) _).trans (by linarith)

theorem recorded_sq_left (x : LimitState B X) : Recorded (fun y => sq y x) :=
  ⟨fun i z => dist z (x.rep i) ^ 2, fun h => h.sq_eq x.represents⟩

theorem Normal.unique (h : Normal r x) (k : Normal r y) (hx : sq z x = 0) (hy : sq z y = 0) :
    x = y :=
  (h.symm.trans k).eq (sq_trans (sq_backwards hx) hy)

theorem Normal.normalize (h : Normal r y) (hx : sq x y = 0) :
    LimitState.normalize r x = y := by
  obtain ⟨k, hk⟩ := normalize_of_exists ⟨_,h,hx⟩
  exact k.unique h hk hx

variable [CAT.UL.Free B.U] {l t : ℝ}

theorem sq_closure {l t : ℝ} {P : LimitState B X → Prop} (hp : Test P)
    (h : ∀ ε > (0:ℝ), ∃ y, Band l t y ∧ P y ∧ sq y x ≤ (algebraMap ℝ (RealGerm B.U)) ε) :
    ∃ y, Band l t y ∧ P y ∧ sq y x = 0 := by
  obtain ⟨y, hy, hy'⟩ := diagonal (l := l) (u := t)
    (fun (n : ℕ) y => P y ∧ sq y x ≤ (algebraMap ℝ (RealGerm B.U)) (1/(n+1:ℝ)))
    (fun _ => hp.and ((recorded_sq_left _).test _))
    (fun n => by
      obtain ⟨z,hz,hp,hs⟩ := h (1/(n+1:ℝ)) (by positivity)
      exact ⟨_, hz, fun j hj => ⟨hp, hs.trans ((algebraMap_strictMono _).monotone
        (one_div_le_one_div_of_le (by positivity) (by gcongr)))⟩⟩)
  refine ⟨_, hy, (hy' 0).1, sq_small fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact (hy' n).2.trans ((algebraMap_strictMono _).monotone hn.le)

/-- Normalization across possibly non-local zero-square change of base. -/
theorem normalize_band (h : Local x w) (hr : sq r w = 0)
    (hb : Band l t r) (hx : Band l t x) :
    Band l t (normalize r x) ∧ Normal r (normalize r x) ∧ sq x (normalize r x) = 0 := by
  obtain ⟨L,hL⟩ := env hr (sq_self x) h.symm
  obtain ⟨R,hR⟩ := env (sq_self x) hr h
  obtain ⟨z,hz,⟨hl,hr'⟩,hs⟩ := sq_closure (l := l) (t := t) (x := x)
    (((recorded_D_right r).test L).and ((recorded_D_left r).test R)) (by
      intro ε he
      obtain ⟨s, hs, hs'⟩ := dry_close h hr ε he
      exact ⟨_, hb.dry hx hs.le,
        ⟨(D_to_dry).trans_le (hL.bound s hs),
         (D_dry hs.le).trans_le (hR.bound s hs)⟩, hs'⟩)
  have hs' := sq_backwards hs
  have n : Normal r z :=
    ⟨⟨⟨_,hl⟩, ⟨_,hr'⟩⟩, clean (sq_self _) hs' hL hl, clean hs' (sq_self _) hR hr'⟩
  rw [n.normalize hs']
  exact ⟨hz,n,hs'⟩

theorem normalization (h : Local x w) (hr : sq r w = 0) :
    Normal r (normalize r x) ∧ sq x (normalize r x) = 0 := by
  obtain ⟨_,_,hb,hx⟩ := exists_band_pair r x
  exact (normalize_band h hr hb hx).2

theorem complete_sq {P : LimitState B X → Prop} (hp : Test P)
    (ha : ∀ n, Band l t (a n)) (h : ∀ n, P (a n))
    (hc : ∀ ε > (0:ℝ), ∃ N, ∀ m ≥ N, ∀ n ≥ N, sq (a m) (a n) ≤ (algebraMap ℝ (RealGerm B.U)) ε) :
    ∃ x, Band l t x ∧ P x ∧ SqLim a x := by
  choose N hN using fun n : ℕ => hc (1/(n+1:ℝ)) (by positivity)
  obtain ⟨y, hy, hy'⟩ := diagonal_seq
    (fun n y => P y ∧ sq y (a (N n)) ≤ (algebraMap ℝ (RealGerm B.U)) (1/(n+1:ℝ)))
    (fun n => hp.and ((recorded_sq_left _).test _))
    a ha
    (fun n => (eventually_ge_atTop (N n)).mono fun m hm => ⟨h _, hN n _ hm _ le_rfl⟩)
  refine ⟨_,hy,(hy' 0).1, fun ε he => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε/4 by positivity)
  have hv := (algebraMap_strictMono (RealGerm B.U)).monotone hn.le
  filter_upwards [eventually_ge_atTop (N n)] with m hm
  refine (sq_triangle _ (a (N n)) _).trans ?_
  rw [sq_comm _ y]
  rw [map_div₀ _ ε, map_ofNat] at hv
  linarith [hN n _ hm _ le_rfl, (hy' n).2]

theorem complete_here_sq {p q : ℝ} (hr : Band 0 1 r) (ha : ∀ n, Band 0 1 (a n))
    (h : ∀ n, D r (a n) ≤ (algebraMap ℝ (RealGerm B.U)) p ∧ D (a n) r ≤ (algebraMap ℝ (RealGerm B.U)) q)
    (hc : ∀ ε > (0:ℝ), ∃ N, ∀ m ≥ N, ∀ n ≥ N, sq (a m) (a n) ≤ (algebraMap ℝ (RealGerm B.U)) ε) :
    ∃ x, Here r x ∧ SqLim a x := by
  obtain ⟨y,hy,⟨hp,hq⟩,hl⟩ := complete_sq
    (((recorded_D_right r).test p).and ((recorded_D_left r).test q))
    ha h hc
  have h' : Local y r := ⟨⟨_,hq⟩,⟨_,hp⟩⟩
  obtain ⟨hb,hn,hs⟩ := normalize_band h' (sq_self _) hr hy
  exact ⟨_,⟨hb,hn⟩, hl.trans hs⟩

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.BackwardExtension.Admissibility
section

/-!
# Admissible states and pairs

We impose a tail estimate and normality relative to the maximal state. An admissible
pair also satisfies the return condition. These properties descend to the high bits.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

namespace BackwardExtension

open Register Return Growth.LimitState

variable {ι α β : Type} [StateSpace.Facts] [Finite α] [Finite β]
variable {M : DigitScale ι} [∀ i, (M.arena i).Buffered]
variable {n m : ι → ℕ} {s : RotationTree ι GaussianGL → Prop}
variable {x y x' y' : Register M.toScaledFamily n α}

structure AdmissibleState (x : Register M.toScaledFamily n α) : Prop where
  here : Here (anchor _ _ 1) x
  finance : UniformTail (anchor _ _ 1) x

structure AdmissiblePair (s : RotationTree ι GaussianGL → Prop) (x y : Register M.toScaledFamily n α) : Prop where
  left : AdmissibleState x
  right : AdmissibleState y
  fast : MetricFixed s (pair x y)

lemma admissibleState_iff : AdmissibleState x ↔ Here (anchor _ _ 1) x ∧ UniformTail (anchor _ _ 1) x :=
  ⟨fun h => ⟨h.here,h.finance⟩, fun h => ⟨h.1,h.2⟩⟩

lemma admissibleState_pair {y : Register M.toScaledFamily n β} : AdmissibleState (pair x y) ↔ AdmissibleState x ∧ AdmissibleState y := by
  rw [admissibleState_iff, admissibleState_iff, admissibleState_iff, ← pair_anchor, here_pair,
    Register.pair, Register.pair, finance_relabel_iff (.addEquiv _), finance_pack_iff, and_and_and_comm]

namespace AdmissibleState

lemma band (hx : AdmissibleState x) : x.Band 0 1 := hx.here.band

lemma hot : AdmissibleState (anchor _ _ 1 : Register M.toScaledFamily n α) :=
  ⟨⟨⟨zero_le_one,anchor_mono zero_le_one,le_rfl⟩, .refl _⟩, .refl _⟩

lemma above (hx : AdmissibleState x) (le : x ≤ y) (ht : y ≤ anchor _ _ 1) : AdmissibleState y :=
  ⟨⟨⟨zero_le_one,hx.band.lower.trans le,ht⟩,
    hx.here.normal.trans (hx.here.normal.symm.middle le ht)⟩,
    hx.finance.trans (hx.finance.symm.between_left le ht)⟩

lemma inf (hx : AdmissibleState x) (hy : AdmissibleState y) : AdmissibleState (x ⊓ y) :=
  ⟨⟨hx.band.inf hy.band, hx.here.normal.inf hy.here.normal⟩, by
      simpa only [inf_idem] using hx.finance.inf hy.finance⟩

lemma pair (hx : AdmissibleState x) {y : Register M.toScaledFamily n β} (hy : AdmissibleState y) : AdmissibleState (Register.pair x y) :=
  admissibleState_pair.mpr ⟨hx,hy⟩

lemma highBits (hx : AdmissibleState x) (h : m ≤ n) : AdmissibleState (Register.highBits m x) := by
  rw [admissibleState_iff, ← highBits_anchor h]
  refine ⟨⟨hx.band.highBits h, hx.here.normal.highBits h⟩, ?_⟩
  rw [highBits_grade h, highBits_grade h]
  exact hx.finance.gradeKernel (tile_bitsChart _)

end AdmissibleState

namespace AdmissiblePair

lemma admissibleState (h : AdmissiblePair s x y) : AdmissibleState (pair x y) := h.left.pair h.right

lemma hot : AdmissiblePair s (anchor _ _ 1 : Register M.toScaledFamily n α) (anchor _ _ 1) :=
  ⟨.hot, .hot, by rw [pair_anchor]; exact fast_anchor _ _⟩

variable [Return.Facts]

lemma firm (h : AdmissiblePair s x y) : Firm s (pair x y) :=
  (projectionLaws M).firm_hot h.admissibleState.here h.fast

lemma inf (h : AdmissiblePair s x y) (h' : AdmissiblePair s x' y') : AdmissiblePair s (x ⊓ x') (y ⊓ y') :=
  ⟨h.left.inf h'.left,h.right.inf h'.right, by rw [pair_inf]; exact (h.firm.inf h'.firm).fast⟩

lemma highBits (h : AdmissiblePair s x y) (le : m ≤ n) :
    AdmissiblePair s (Register.highBits m x) (Register.highBits m y) :=
  ⟨h.left.highBits le,h.right.highBits le, by
    rw [← highBits_pair le]
    exact (h.firm.highBits le).fast⟩

lemma above {a b : Register M.toScaledFamily m α}
    (h : AdmissiblePair s a b) (le : m ≤ n)
    (hf : MetricFixed s (pair x y)) (hx : x.Band 0 1) (hy : y.Band 0 1)
    (ha : a ≤ Register.highBits m x) (hb : b ≤ Register.highBits m y) :
    AdmissiblePair s (Register.highBits m x) (Register.highBits m y) := by
  refine ⟨h.left.above ha (hx.highBits le).upper, h.right.above hb (hy.highBits le).upper, ?_⟩
  rw [← highBits_pair le]
  refine ((projectionLaws M).firm_highBits le hf h.fast h.admissibleState.here ?_ ?_).fast
  · exact band_pair.mpr ⟨hx,hy⟩
  · rw [highBits_pair le, pair_le_pair]
    exact ⟨ha,hb⟩

lemma pair (h : AdmissiblePair s x y) {a b : Register M.toScaledFamily n β} (k : AdmissiblePair s a b) :
    AdmissiblePair s (Register.pair x a) (Register.pair y b) :=
  ⟨h.left.pair k.left,h.right.pair k.right,(projectionLaws M).fast_pair h.fast k.fast⟩

end AdmissiblePair
end BackwardExtension
end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.Projection
section

/-!
# The joint return projector

Starting at reference r fixed in square by return steps T, we
correct each T-step back into the normal class. Correction
preserves D contraction by softness. The CAT space of objects here
allows common fixed point projection as a joint limit of the terms in
corrected T and chords. Though possibly not complete, the orbits are
D bounded so have complete closures.

Consequences used in grid-building: preservation of stable relations,
order preservation/D contraction, and lattice stability of fixed points.
-/

section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

open Filter Topology
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι}
variable [StateSpace.Facts]
variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable {x y z w u v : LimitState B X}

variable {A : Type*} {T : A → LimitState B X → LimitState B X} {r : LimitState B X}
open Recurrence

theorem Here.normal₂ (h : Here r x) (k : Here r y) : Normal x y :=
  h.normal.symm.trans k.normal

theorem Here.inf (h : Here r x) (k : Here r y) : Here r (x ⊓ y) :=
  ⟨h.band.inf k.band, h.normal.inf k.normal⟩

theorem Here.sup (h : Here r x) (k : Here r y) : Here r (x ⊔ y) :=
  ⟨h.band.sup k.band, h.normal.sup k.normal⟩

theorem Nice.seed_fixed (h : Nice T r) : Fixed T r r :=
  ⟨⟨h.band,.refl r⟩, h.seed⟩

theorem Nice.loc (h : Nice T r) (a) (hx : Here r x) (hy : Here r y) :
    Local (T a x) (T a y) :=
  ⟨(hx.normal₂ hy).finite.imp fun _ => (h.D_le a hx.band hy.band).trans,
    (hx.normal₂ hy).finite'.imp fun _ => (h.D_le a hy.band hx.band).trans⟩

theorem eval_leaf : evalTree T r x .leaf = x := by simp [evalTree, Tree.run]

theorem eval_node (a) (t : Recurrence.Tree A) :
    evalTree T r x (.node a t) = turn T r a (evalTree T r x t) := by
  simp [evalTree, Tree.run]

theorem eval_chord (t u : Recurrence.Tree A) (s : I) :
    evalTree T r x (.chord t u s) = geo (evalTree T r x t) (evalTree T r x u) s := by
  simp [evalTree, Tree.run]

theorem Fixed.eval (hx : Fixed T r x) (t : Recurrence.Tree A) : evalTree T r x t = x := by
  induction t with
  | leaf => rw [eval_leaf]
  | node a t ih => rw [eval_node, ih, turn, hx.normal.normalize (hx.sq_turn a)]
  | chord _ _ _ ih ik => simp [eval_chord, ih, ik]

section
variable [CAT.UL.Free B.U]

private theorem nice (h : Nice T r) (a) (hx : Here r x) :
    Here r (turn T r a x) ∧ sq (T a x) (turn T r a x) = 0 := by
  obtain ⟨hb,hn,hs⟩ := normalize_band (h.loc a hx h.seed_fixed.toHere)
    (sq_backwards (h.seed a)) h.band (h.stays a hx.band)
  exact ⟨⟨hb,hn⟩,hs⟩

theorem Nice.turn_here (h : Nice T r) (a) (hx : Here r x) :
    Here r (turn T r a x) := (nice h a hx).1

theorem Nice.turn_zero (h : Nice T r) (a) (hx : Here r x) :
    sq (T a x) (turn T r a x) = 0 := (nice h a hx).2

theorem Nice.D_turn (h : Nice T r) (a) (hx : Here r x) (hy : Here r y) :
    D (turn T r a x) (turn T r a y) ≤ D x y :=
  (((h.turn_here a hx).normal₂ (h.turn_here a hy)).soft.dual_bound
    (h.turn_zero a hx) (h.turn_zero a hy)).trans (h.D_le a hx.band hy.band)

theorem Nice.eval_here (h : Nice T r) (hx : Here r x) (t : Recurrence.Tree A) :
    Here r (evalTree T r x t) := by
  induction t with
  | leaf => rwa [eval_leaf]
  | node a t ih => rw [eval_node]; exact h.turn_here a ih
  | chord _ _ _ ih ik => rw [eval_chord]; exact ih.geo ik _

theorem Nice.D_eval (h : Nice T r) (hx : Here r x) (hy : Here r y) (t : Recurrence.Tree A) :
    D (evalTree T r x t) (evalTree T r y t) ≤ D x y := by
  induction t with
  | leaf => rw [eval_leaf, eval_leaf]
  | node a t ih =>
    rw [eval_node, eval_node]
    exact (h.D_turn a (h.eval_here hx t) (h.eval_here hy t)).trans ih
  | chord _ _ s ih ik =>
    rw [eval_chord, eval_chord]
    refine (D_geo ..).trans ((add_le_add (mul_le_mul_of_nonneg_left ih ?_)
      (mul_le_mul_of_nonneg_left ik ?_)).trans (le_of_eq (by ring)))
    · simpa using (algebraMap_strictMono (RealGerm B.U)).monotone (unitInterval.one_minus_nonneg s)
    · simpa using (algebraMap_strictMono (RealGerm B.U)).monotone (unitInterval.nonneg s)

end

theorem Local.sq_finite (h : Local x y) : ∃ c : ℝ, sq x y ≤ (algebraMap ℝ (RealGerm B.U)) c := by
  obtain ⟨l,t,hx,hy⟩ := exists_band_pair x y
  obtain ⟨a,ha⟩ := h.finite
  obtain ⟨b,hb⟩ := h.finite'
  exact ⟨(t-l)*(a+b), (hx.sq_le hy).trans (by
    rw [map_mul, map_add]
    have h' : 0 ≤ t-l := sub_nonneg.mpr hx.ordered
    exact mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity))⟩

private def span (x y : LimitState B X) := √(sq x y).toReal

private theorem Local.square (h : Local x y) : sq x y = (algebraMap ℝ (RealGerm B.U)) (span x y ^ 2) := by
  obtain ⟨a,ha⟩ := h.sq_finite
  have e : sq x y = (algebraMap ℝ (RealGerm B.U)) (sq x y).toReal :=
    trim_bounded ((map_zero _).trans_le (sq_ge_zero x y)) ha
  have he := (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp
    (((map_zero _).trans_le (sq_ge_zero x y)).trans_eq e)
  rwa [span, Real.sq_sqrt he]

private theorem span_nn : 0 ≤ span x y := Real.sqrt_nonneg _

private theorem Local.root (h : Local x y) :
    StateFamily.distRoot x.rep y.rep = (algebraMap ℝ (RealGerm B.U)) (span x y) :=
  (StateFamily.distRoot_eq_iff _ _ span_nn).mpr h.square

private theorem span_tri (h : Local x y) (k : Local y z) :
    span x z ≤ span x y + span y z := by
  apply (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp
  rw [map_add, ← (h.trans k).root, ← h.root, ← k.root]
  exact StateFamily.distRoot_triangle ..

theorem Local.replace_sq (h : Local x y) (hx : sq x u = 0) (hy : sq y v = 0) :
    sq x y = sq u v := by
  have same (x u : LimitState B X) (hx : sq x u = 0) (y : LimitState B X) :
      StateFamily.distRoot x.rep y.rep = StateFamily.distRoot u.rep y.rep := by
    have e : StateFamily.distRoot x.rep u.rep = 0 := (StateFamily.distRoot_eq_zero_iff ..).mpr hx
    refine le_antisymm ?_ ?_
    · simpa [e] using StateFamily.distRoot_triangle x.rep u.rep y.rep
    · rw [StateFamily.distRoot_comm] at e
      simpa [e] using StateFamily.distRoot_triangle u.rep x.rep y.rep
  have e := h.root
  rw [same x u hx, StateFamily.distRoot_comm, same y v hy, StateFamily.distRoot_comm] at e
  exact h.square.trans ((StateFamily.distRoot_eq_iff _ _ span_nn).mp e).symm

theorem Nice.sq_turn [CAT.UL.Free B.U] (h : Nice T r) (a) (hx : Here r x) (hy : Here r y) :
    sq (turn T r a x) (turn T r a y) ≤ sq x y := by
  rw [← (h.loc a hx hy).replace_sq (h.turn_zero a hx) (h.turn_zero a hy)]
  exact h.sq_le a hx.band hy.band (hx.normal₂ hy).toLocal

private structure Room (r : LimitState B X) where
  val : LimitState B X
  here : Here r val

private theorem Room.ext {d e : Room r} (h : d.val = e.val) : d = e := by
  cases d
  cases e
  congr

private local instance : MetricSpace (Room r) where
  dist d e := span d.val e.val
  dist_self d := by
    rw [span, sq_self, ← map_zero (algebraMap ℝ (RealGerm B.U)), RealGerm.toReal_ofReal, Real.sqrt_zero]
  dist_comm d e := by rw [span, sq_comm]; rfl
  dist_triangle d e f := span_tri (d.here.normal₂ e.here).toLocal (e.here.normal₂ f.here).toLocal
  eq_of_dist_eq_zero {d e} h := by
    change span d.val e.val = 0 at h
    have n := d.here.normal₂ e.here
    exact Room.ext (n.eq (by simp [n.toLocal.square, h]))

private theorem metr (d e : Room r) :
    (algebraMap ℝ (RealGerm B.U)) (dist d e ^ 2) = sq d.val e.val :=
  (d.here.normal₂ e.here).toLocal.square.symm

private theorem metr_le (d e f g : Room r) :
    dist d e ≤ dist f g ↔ sq d.val e.val ≤ sq f.val g.val := by
  rw [← metr, ← metr, (algebraMap_strictMono _).le_iff_le,
    sq_le_sq₀ dist_nonneg dist_nonneg]

private def arc (d e : Room r) (t : I) : Room r :=
  ⟨_, d.here.geo e.here t⟩

private local instance : CAT.Space (Room r) where
  segment d e t := by
    refine ⟨arc d e t, fun f => (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp ?_⟩
    simp only [map_add, map_sub, map_mul, map_one, metr]
    exact sq_geo ..

private theorem chord_val (d e : Room r) (t : I) :
    (CAT.chord d e t).val = geo d.val e.val t := by
  have ht := unitInterval.nonneg t
  have ht' := unitInterval.one_minus_nonneg t
  suffices h : arc d e t = CAT.chord d e t from congrArg Room.val h.symm
  apply CAT.eq_chord <;>
    refine le_of_sq_le_sq ((algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp ?_) (by positivity) <;>
    rw [mul_pow, map_mul, metr, metr, map_pow]
  · exact (sq_geo_left ..).le
  · rw [map_sub, map_one]
    exact (sq_geo_right ..).le

private theorem sqsmall {d e : Room r} {ε : ℝ} (hε : 0 ≤ ε) :
    sq d.val e.val ≤ (algebraMap ℝ (RealGerm B.U)) ε ↔ dist d e ≤ √ε := by
  rw [← metr, (algebraMap_strictMono _).le_iff_le, Real.le_sqrt dist_nonneg hε]

private theorem conv {f : ℕ → Room r} {d : Room r} :
    Tendsto f atTop (𝓝 d) ↔ SqLim (fun n => (f n).val) d.val := by
  rw [Metric.tendsto_nhds]
  refine ⟨fun h ε he => (h _ (Real.sqrt_pos.mpr he)).mono fun _ hn =>
    (sqsmall he.le).mpr hn.le, fun h ε he => ?_⟩
  filter_upwards [h ((ε/2)^2) (by positivity)] with n hn
  refine ((sqsmall (by positivity)).mp hn).trans_lt ?_
  rw [Real.sqrt_sq (by positivity)]
  exact half_lt_self he

variable [CAT.UL.Free B.U]

private theorem complete (hr : Band 0 1 r) {s : Set (Room r)} {p q : ℝ}
    (h : ∀ d ∈ s, D r d.val ≤ (algebraMap ℝ (RealGerm B.U)) p ∧ D d.val r ≤ (algebraMap ℝ (RealGerm B.U)) q) :
    IsComplete (closure s) := by
  apply completeSpace_coe_iff_isComplete.mp
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  have hd (n) : D r (f n).val.val ≤ (algebraMap ℝ (RealGerm B.U)) p ∧ D (f n).val.val r ≤ (algebraMap ℝ (RealGerm B.U)) q := by
    obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp (f n).property
    have soft := (f n).val.here.normal
    exact ⟨soft.soft.lsc_real (.const _) (conv.mp hl) (fun i => (h _ (hu i)).1),
      soft.soft'.lsc_real (conv.mp hl) (.const _) (fun i => (h _ (hu i)).2)⟩
  obtain ⟨z, hz, hl⟩ := complete_here_sq hr (fun n => (f n).val.here.band) hd (by
    intro ε he
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf _ (Real.sqrt_pos.mpr he)
    exact ⟨N,fun _ hm _ hn => (sqsmall he.le).mpr (hN _ hm _ hn).le⟩)
  have hl' : Tendsto (fun n => (f n).val) atTop (𝓝 ⟨z,hz⟩) := conv.mpr hl
  exact ⟨⟨_,isClosed_closure.mem_of_tendsto hl'
    (Eventually.of_forall fun n => (f n).property)⟩, tendsto_subtype_rng.mpr hl'⟩

private def Nice.action (h : Nice T r) (a : A) (d : Room r) : Room r :=
  ⟨_, h.turn_here a d.here⟩

private theorem Nice.fixed (h : Nice T r) (d : Room r) :
    d ∈ Recurrence.fixed h.action ↔ Fixed T r d.val := by
  constructor
  · intro hd
    refine ⟨d.here,fun a => ?_⟩
    simpa only [show turn T r a d.val = d.val from congrArg Room.val (hd a)]
      using h.turn_zero a d.here
  · exact fun hd a => Room.ext (hd.normal.normalize (hd.sq_turn a))

private theorem Nice.run (h : Nice T r) (d : Room r) (t : Recurrence.Tree A) :
    (t.run h.action CAT.chord d).val = evalTree T r d.val t := by
  induction t with
  | leaf => rw [Tree.run, eval_leaf]
  | node a _ ih => rw [Tree.run, eval_node, ← ih]; rfl
  | chord _ _ _ ih ik => rw [Tree.run, eval_chord, chord_val, ih, ik]

private theorem Nice.stable (h : Nice T r) (d : Room r) :
    Stable h.action d where
  contract a e f := (metr_le ..).mpr (h.sq_turn a e.here f.here)
  nonempty := ⟨⟨_,h.seed_fixed.toHere⟩, (h.fixed _).mpr h.seed_fixed⟩
  complete := by
    obtain ⟨p,hp⟩ := d.here.normal.finite
    obtain ⟨q,hq⟩ := d.here.normal.finite'
    apply complete h.band (p := p) (q := q)
    rintro _ ⟨t, rfl⟩
    have h₁ := h.D_eval h.seed_fixed.toHere d.here t
    have h₂ := h.D_eval d.here h.seed_fixed.toHere t
    rw [h.seed_fixed.eval] at h₁ h₂
    rw [h.run]
    exact ⟨h₁.trans hp, h₂.trans hq⟩

private theorem Nice.projects_val (h : Nice T r) (d : Room r) :
    Projects T r d.val (CAT.project (Recurrence.fixed h.action) d).val := by
  have hd := (h.stable d).projects
  exact ⟨(h.fixed _).mp hd.mem, fun {z} hz => (metr_le _ _ _ ⟨_,hz.toHere⟩).mp
    (hd.dist_le ((h.fixed _).mpr hz))⟩

theorem Nice.projects (h : Nice T r) (hx : Here r x) :
    Projects T r x (project T r x) :=
  projects_of_exists ⟨_, h.projects_val ⟨x,hx⟩⟩

theorem Nice.project_fixed (h : Nice T r) (hx : Here r x) :
    Fixed T r (project T r x) := (h.projects hx).fixed

private theorem Nice.pval (h : Nice T r) (d : Room r) :
    (CAT.project (Recurrence.fixed h.action) d).val = project T r d.val := by
  have hp := h.projects d.here
  have hall := (h.stable d).projects
  exact congrArg Room.val
    (hall.unique ((h.fixed ⟨_,hp.fixed.toHere⟩).mpr hp.fixed)
      ((metr_le ..).mpr (hp.least ((h.fixed _).mp hall.mem)))).symm

theorem Nice.sq_project (h : Nice T r) (hx : Here r x) (hy : Here r y) :
    sq (project T r x) (project T r y) ≤ sq x y := by
  let d : Room r := ⟨x,hx⟩
  let e : Room r := ⟨y,hy⟩
  have hc := (h.stable d).projects.contract (h.stable e).projects
  rw [metr_le, h.pval, h.pval] at hc
  exact hc

theorem Nice.variance (h : Nice T r) (hx : Here r x) (hy : Fixed T r y) :
    sq x (project T r x) + sq (project T r x) y ≤ sq x y := by
  let d : Room r := ⟨x,hx⟩
  let e : Room r := ⟨y,hy.toHere⟩
  have hc := (algebraMap_strictMono (RealGerm B.U)).monotone
    ((h.stable d).projects.sq_le ((h.fixed e).mpr hy))
  rw [map_add, metr, metr, metr, h.pval] at hc
  exact hc

theorem Nice.project_eq (h : Nice T r) (hx : Fixed T r x) : project T r x = x :=
  ((h.project_fixed hx.toHere).toHere.normal₂ hx.toHere).eq (sq_backwards
    (le_antisymm (((h.projects hx.toHere).least hx).trans (sq_self x).le) (sq_ge_zero ..)))

section joint
variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
variable {s p : LimitState B Y} {S : A → LimitState B Y → LimitState B Y}

theorem Nice.approx (h : Nice T r) (g : Nice S s) (hx : Here r x) (hp : Here s p) :
    ∃ t : ℕ → Recurrence.Tree A,
      SqLim (fun n => evalTree T r x (t n)) (project T r x) ∧
      SqLim (fun n => evalTree S s p (t n)) (project S s p) := by
  obtain ⟨t,ht,hp⟩ := (h.stable ⟨_,hx⟩).approx (g.stable ⟨_,hp⟩)
  refine ⟨t, ?_, ?_⟩
  · simpa only [h.run, h.pval] using conv.mp ht
  · simpa only [g.run, g.pval] using conv.mp hp

theorem Nice.project_rel_here (h : Nice T r) (g : Nice S s)
    (R : LimitState B X → LimitState B Y → Prop)
    (hx : Here r x) (hp : Here s p)
    (hl : ∀ {u v a b}, (∀ k : ℕ, Here r (u k)) → (∀ k : ℕ, Here s (v k)) → Here r a → Here s b →
      (∀ k, R (u k) (v k)) → SqLim u a → SqLim v b → R a b)
    (hg : ∀ {a b c d}, Here r a → Here s b → Here r c → Here s d →
      R a b → R c d → ∀ t, R (geo a c t) (geo b d t))
    (ht : ∀ j {a b}, Here r a → Here s b → R a b → R (turn T r j a) (turn S s j b))
    (hxp : R x p) :
    R (project T r x) (project S s p) := by
  obtain ⟨t,tx,tp⟩ := h.approx g hx hp
  have ev (u : Recurrence.Tree A) : R (evalTree T r x u) (evalTree S s p u) := by
    induction u with
    | leaf => rwa [eval_leaf, eval_leaf]
    | node _ _ ih =>
      rw [eval_node, eval_node]
      exact ht _ (h.eval_here hx _) (g.eval_here hp _) ih
    | chord _ _ _ ih ik =>
      rw [eval_chord, eval_chord]
      exact hg (h.eval_here hx _) (g.eval_here hp _) (h.eval_here hx _) (g.eval_here hp _) ih ik _
  exact hl (fun n => h.eval_here hx (t n)) (fun n => g.eval_here hp (t n))
    (h.project_fixed hx).toHere (g.project_fixed hp).toHere (fun n => ev _) tx tp

theorem Nice.project_rel (h : Nice T r) (g : Nice S s)
    (R : LimitState B X → LimitState B Y → Prop)
    (hx : Here r x) (hp : Here s p)
    (hl : ∀ {u v a b}, (∀ k : ℕ, R (u k) (v k)) → SqLim u a → SqLim v b → R a b)
    (hg : ∀ {a b c d}, R a b → R c d → ∀ t, R (geo a c t) (geo b d t))
    (ht : ∀ j {a b}, R a b → R (T j a) (S j b)) :
    R x p → R (project T r x) (project S s p) :=
  h.project_rel_here g R hx hp (fun _ _ _ _ => hl) (fun _ _ _ _ => hg)
    fun j _ _ ha hb hab => hl (fun _ => ht j hab) (.of_sq_zero (h.turn_zero _ ha))
      (.of_sq_zero (g.turn_zero _ hb))

end joint

theorem Nice.D_project (h : Nice T r) (hx : Here r x) (hy : Here r y) :
    D (project T r x) (project T r y) ≤ D x y := by
  obtain ⟨t,tx,ty⟩ := h.approx h hx hy
  exact ((h.project_fixed hx).toHere.normal₂ (h.project_fixed hy).toHere).soft.lsc_D tx ty
    fun _ => h.D_eval hx hy _

theorem Nice.project_mono (h : Nice T r) (hx : Here r x) (hy : Here r y) (hxy : x ≤ y) :
    project T r x ≤ project T r y :=
  le_def.mpr (le_antisymm ((h.D_project hx hy).trans (le_def.mp hxy).le) (D_nonneg ..))

theorem Nice.fixed_inf (h : Nice T r) (hx : Fixed T r x) (hy : Fixed T r y) :
    Fixed T r (x ⊓ y) := by
  have hz := hx.toHere.inf hy.toHere
  have hl := h.project_mono hz hx.toHere inf_le_left
  have hr := h.project_mono hz hy.toHere inf_le_right
  rw [h.project_eq hx] at hl
  rw [h.project_eq hy] at hr
  have hd := h.D_project hx.toHere hz
  rw [h.project_eq hx, D_of_le hl, D_of_le inf_le_left] at hd
  rw [← eq_of_length_le (le_inf hl hr) (by linarith)]
  exact h.project_fixed hz

theorem Nice.fixed_sup (h : Nice T r) (hx : Fixed T r x) (hy : Fixed T r y) :
    Fixed T r (x ⊔ y) := by
  have hz := hx.toHere.sup hy.toHere
  have hl := h.project_mono hx.toHere hz le_sup_left
  have hr := h.project_mono hy.toHere hz le_sup_right
  rw [h.project_eq hx] at hl
  rw [h.project_eq hy] at hr
  have hd := h.D_project hz hx.toHere
  rw [h.project_eq hx, D_of_le hl, D_of_le le_sup_left] at hd
  rw [eq_of_length_le (sup_le hl hr) (by linarith)]
  exact h.project_fixed hz

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.BackwardExtension.Distance
section

/-!
# Directed distance under return

Recover the directed distance from the squared distance by the slope inequality and
simultaneous truncated shifts. Equality of these distances transfers resolution of
intervals.
-/

noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

namespace Growth.LimitState

variable {ι : Type*} {B : ScaledFamily ι} [StateSpace.Facts]
variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable {x y a : LimitState B X}

/-- One-sided derivative comparison. The soft point gives the lower slope bound. -/
lemma Soft.comparison (h : Soft a x) (hx : x ≤ a) (hy : y ≤ a)
    (diff : ∀ t : ℝ, 0 < t →
      sq a x - sq a (a ⊓ shift x t) ≤ sq a y - sq a (a ⊓ shift y t)) :
    D a x ≤ D a y := by
  rw [← a.represents.D_eq x.represents, ← a.represents.D_eq y.represents]
  apply trim_gap
  intro ε hε
  change a.rep.D x.rep ≤ a.rep.D y.rep + _
  rw [a.represents.D_eq x.represents, a.represents.D_eq y.represents]
  obtain ⟨t,ht,p⟩ := h ε hε
  rw [fee_via_inf ht.le, inf_eq_right.mpr hx] at p
  exact (D_triangle ..).trans (add_le_add
    (le_of_mul_le_mul_left (((slope hx ht.le).1.trans (diff t ht)).trans
      (slope hy ht.le).2) (by positivity)) p)

end Growth.LimitState

namespace BackwardExtension

open Growth.LimitState Register Return

variable {ι α : Type} [StateSpace.Facts] [Finite α]
variable {M : DigitScale ι} [∀ i, (M.arena i).Buffered]
variable {n : ι → ℕ} {s : RotationTree ι GaussianGL → Prop}
variable {x y x' y' : Register M.toScaledFamily n α}

def Balance (M : DigitScale ι) [∀ i, (M.arena i).Buffered] (s : RotationTree ι GaussianGL → Prop) : Prop :=
  ∀ {n : ι → ℕ} {α : Type} [Finite α] {x y : Register M.toScaledFamily n α}, AdmissiblePair s x y →
    sq (anchor _ _ 1) x = sq (anchor _ _ 1) y

lemma AdmissibleState.shift {t : ℝ} (hx : AdmissibleState x) (ht : 0 ≤ t) :
    AdmissibleState ((anchor _ _ 1) ⊓ LimitState.shift x t) :=
  hx.above (le_inf hx.band.upper (le_shift _ ht)) inf_le_left

variable [Return.Facts]

lemma AdmissiblePair.shift {t : ℝ} (h : AdmissiblePair s x y) (ht : 0 ≤ t) :
    AdmissiblePair s ((anchor _ _ 1) ⊓ LimitState.shift x t) ((anchor _ _ 1) ⊓ LimitState.shift y t) :=
  ⟨h.left.shift ht, h.right.shift ht, by
    rw [pair_inf,pair_anchor,← shift_pair]
    exact ((firm_anchor _ _).inf (h.firm.shift _)).fast⟩

variable (e : Balance M s)
include e

lemma Balance.hot (h : AdmissiblePair s x y) : D (anchor _ _ 1) x = D (anchor _ _ 1) y := by
  refine le_antisymm
    (h.left.here.normal.soft.comparison h.left.band.upper h.right.band.upper ?_)
    (h.right.here.normal.soft.comparison h.right.band.upper h.left.band.upper ?_) <;>
    exact fun _ ht => by rw [e h, e (h.shift ht.le)]

lemma Balance.length (h : AdmissiblePair s x y) : x.length = y.length := by
  have g := e.hot h
  rw [D_of_le h.left.band.upper,D_of_le h.right.band.upper] at g
  exact sub_right_injective g

lemma Balance.match_D (h : AdmissiblePair s x y) (h' : AdmissiblePair s x' y') : D x x' = D y y' := by
  rw [D_via_inf,D_via_inf,e.length h,e.length (h.inf h')]

lemma Balance.le (h : AdmissiblePair s x y) (h' : AdmissiblePair s x' y') :
    x ≤ x' ↔ y ≤ y' := by
  rw [LimitState.le_def, LimitState.le_def, e.match_D h h']

lemma Balance.eq (h : AdmissiblePair s x y) (h' : AdmissiblePair s x' y') :
    x = x' ↔ y = y' := by
  rw [le_antisymm_iff, le_antisymm_iff, e.le h h', e.le h' h]

open Signs

lemma Balance.resolved {a b a' b' : FullRegister M α}
    (n0 : M.N ≤ n) (n1 : n ≤ M.width)
    (h : AdmissiblePair s (highBits n a) (highBits n b))
    (h' : AdmissiblePair s (highBits n a') (highBits n b'))
    (ha : a ≤ a') (hb : b ≤ b') :
    Resolved a a' ↔ Resolved b b' := by
  rw [resolved_iff_high ha,resolved_iff_high hb]
  apply Filter.eventually_congr
  apply Filter.Eventually.of_forall
  intro c
  have w : M.width - cut M c ≤ n :=
    le_trans (fun i => Nat.sub_le_iff_le_add.mpr
      (Nat.add_le_add_left (N_le_cut M c i) (M.N i))) n0
  simpa only [highBits_highBits n1 w] using e.eq (h.highBits w) (h'.highBits w)

end BackwardExtension
end OAI.NumberTheory.Transcendence.Schanuel

end
end
