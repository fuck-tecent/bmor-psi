import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part033TailLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part043FiniteProduct

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.StateSpace.ChordTranslation
section

/-!
# Translation of chords in the state space
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace

open CAT
open scoped unitInterval

variable (A : StateSpace) {X : Type}

private theorem shifts (x y : A X) (u v : ℝ) :
    dist (A.shift x u) (A.shift y v) ^ 2 =
      dist x y ^ 2 + 2 * (u-v) * (A.length x - A.length y) + (u-v)^2 * width X := by
  rw [← A.dist_shift_shift _ _ (-v)]
  simpa [sub_eq_add_neg] using A.dist_shift_sq x y (u-v)

theorem chord_shift (x y : A X) (u v : ℝ) (t : I) :
    chord (A.shift x u) (A.shift y v) t =
      A.shift (chord x y t) ((1 - t : ℝ) * u + t * v) := by
  symm
  apply eq_chord
  · apply le_of_sq_le_sq _ (mul_nonneg t.2.1 dist_nonneg)
    rw [mul_pow, shifts, shifts, length_chord, dist_chord_left]
    exact le_of_eq (by ring)
  · apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr t.2.2) dist_nonneg)
    rw [mul_pow, shifts, shifts, length_chord, dist_chord_right]
    exact le_of_eq (by ring)

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.State
section

/-!
# Order and length of limit states

A `ScaledFamily` specifies the finite state spaces and their normalization.
A `StateFamily` is admissible when it is bounded and the identity and negation
have zero normalized defect. A `LimitState` is an admissible family modulo
mutual domination. Its order tests whether the directed defect vanishes.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter
open scoped Alphabet unitInterval

section

/-- A family of finite state spaces indexed by a weighted ultrafilter. -/
structure ScaledFamily (ι : Type*) extends Scale ι where
  arena : ι → StateSpace

variable {ι : Type*}

/-- A section of the family of state spaces. -/
abbrev StateFamily (B : ScaledFamily ι) (X : ι → Type) := ∀ i, B.arena i (X i)

namespace ScaledFamily

variable (B : ScaledFamily ι)

/-- Scaled logarithmic size of a family of label sets. -/
def mass (X : ι → Type) : RealGerm B.U := B.eval fun i => width (X i)

theorem mass_nonneg (X : ι → Type) : 0 ≤ B.mass X :=
  B.eval_nonneg (Eventually.of_forall fun _ => width_nonneg _)

@[simp] theorem mass_prod (X Y : ι → Type) [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] :
    B.mass (fun i => X i × Y i) = B.mass X + B.mass Y := by
  simp [mass, Scale.eval_add]

end ScaledFamily

namespace StateFamily

variable {B : ScaledFamily ι} {X Y : ι → Type}

theorem alphabet (x : StateFamily B X) : ∀ i, Alphabet (X i) :=
  fun i => (B.arena i).alphabet (x i)

def anchor (B : ScaledFamily ι) (X : ι → Type) [∀ i, Alphabet (X i)] (t : ℝ) :
    StateFamily B X :=
  fun i => (B.arena i).anchor (X i) t

def length (x : StateFamily B X) : RealGerm B.U :=
  B.eval fun i => (B.arena i).length (x i)

def sq (x y : StateFamily B X) : RealGerm B.U := B.eval fun i => dist (x i) (y i) ^ 2

def defect [∀ i, AddCommGroup (Y i)] (f : ∀ i, X i → Y i)
    (x : StateFamily B X) (y : StateFamily B Y) : RealGerm B.U :=
  B.eval fun i => StateSpace.defect (f i) (x i) (y i)

variable [∀ i, AddCommGroup (X i)]

def D (target source : StateFamily B X) := defect (fun _ => id) source target

/-- Actual temperature caps in each finite arena, ultrafilter-eventually. -/
def Caps (l u : ℝ) (x : StateFamily B X) : Prop :=
  ∀ᶠ i in B.U, StateSpace.Caps l u (x i)

def Bounded (x : StateFamily B X) : Prop := ∃ l u, Caps l u x

/-- Uniform bounds and vanishing self defects. -/
structure Admissible (x : StateFamily B X) : Prop where
  bounded : Bounded x
  self_id : defect (fun _ => id) x x = 0
  self_neg : defect (fun _ a => -a) x x = 0

/-- Mutual domination by vanishing directed defect. -/
structure Equivalent (x y : StateFamily B X) : Prop where
  le : D x y = 0
  ge : D y x = 0

end StateFamily

end

namespace StateFamily

variable {ι : Type*} {B : ScaledFamily ι} {X Y : ι → Type}

theorem length_anchor [∀ i, Alphabet (X i)] (B : ScaledFamily ι) (t : ℝ) :
    length (anchor B X t) = algebraMap ℝ _ t * B.mass X := by
  simp only [length, anchor, StateSpace.length_anchor, Scale.eval_const_mul, ScaledFamily.mass]

variable [StateSpace.Facts]

section
variable [∀ i, AddCommGroup (Y i)]

theorem defect_nonneg (f : ∀ i, X i → Y i) (x : StateFamily B X) (y : StateFamily B Y) :
    0 ≤ defect f x y :=
  B.eval_nonneg (Eventually.of_forall fun _ => StateSpace.defect_nonneg ..)

theorem defect_eq_zero_of_caps (f : ∀ i, X i → Y i) {x : StateFamily B X} {y : StateFamily B Y}
    {t : ℝ} (hx : ∀ᶠ i in B.U, StateSpace.Lower t (x i)) (hy : ∀ᶠ i in B.U, StateSpace.Upper t (y i)) :
    defect f x y = 0 := by
  rw [defect, ← Scale.eval_zero]
  exact B.eval_congr ((hx.and hy).mono fun _ h => StateSpace.defect_eq_zero_of_caps _ h.1 h.2)

end

variable [∀ i, AddCommGroup (X i)]

variable {x y z : StateFamily B X} {l u : ℝ}

omit [StateSpace.Facts] in
theorem Caps.ordered (h : Caps l u x) : l ≤ u :=
  h.exists.choose_spec.ordered

omit [StateSpace.Facts] in
theorem Caps.lower (h : Caps l u x) : ∀ᶠ i in B.U, StateSpace.Lower l (x i) :=
  h.mono fun _ h => h.lower

omit [StateSpace.Facts] in
theorem Caps.upper (h : Caps l u x) : ∀ᶠ i in B.U, StateSpace.Upper u (x i) :=
  h.mono fun _ h => h.upper

theorem Caps.enlarge (h : Caps l u x) {l' u' : ℝ} (hl : l' ≤ l) (hu : u ≤ u') :
    Caps l' u' x :=
  h.mono fun _ h => h.mono hl hu

theorem Bounded.pair [∀ i, AddCommGroup (Y i)] {y : StateFamily B Y}
    (hx : Bounded x) (hy : Bounded y) : ∃ l u, Caps l u x ∧ Caps l u y := by
  obtain ⟨_, _, hx⟩ := hx
  obtain ⟨_, _, hy⟩ := hy
  exact ⟨_, _, hx.enlarge (min_le_left ..) (le_max_left ..),
    hy.enlarge (min_le_right ..) (le_max_right ..)⟩

section
variable (B X) [∀ i, Alphabet (X i)]

theorem caps_anchor {t : ℝ} (hl : l ≤ t) (hu : t ≤ u) :
    Caps l u (anchor B X t) :=
  Eventually.of_forall fun _ => StateSpace.caps_anchor _ hl hu

theorem live_anchor (t : ℝ) : Admissible (anchor B X t) :=
  let h := caps_anchor B X (le_refl t) (le_refl t)
  ⟨⟨_, _, h⟩, defect_eq_zero_of_caps _ h.lower h.upper, defect_eq_zero_of_caps _ h.lower h.upper⟩

end

theorem D_nonneg (x y : StateFamily B X) : 0 ≤ D x y := defect_nonneg ..

theorem D_sub (x y : StateFamily B X) :
    D x y - D y x = length x - length y := by
  simp only [D, defect, length, ← Scale.eval_sub]
  exact B.eval_congr (Eventually.of_forall fun _ => StateSpace.D_sub ..)

theorem D_triangle (x y z : StateFamily B X) : D x z ≤ D x y + D y z := by
  rw [add_comm]
  simp only [D, defect, ← Scale.eval_add]
  exact B.eval_mono (Eventually.of_forall fun i =>
    StateSpace.defect_comp id (AddMonoidHom.id _) (z i) (y i) (x i))

theorem D_trans (h : D x y = 0) (k : D y z = 0) : D x z = 0 :=
  le_antisymm (by simpa only [h, k, add_zero] using D_triangle x y z) (D_nonneg ..)

omit [StateSpace.Facts] in
theorem Admissible.D_self (hx : Admissible x) : D x x = 0 := hx.self_id

omit [StateSpace.Facts] in
theorem Admissible.equivalent (hx : Admissible x) : Equivalent x x := ⟨hx.D_self, hx.D_self⟩

omit [StateSpace.Facts] in
theorem Equivalent.symm (h : Equivalent x y) : Equivalent y x := ⟨h.ge, h.le⟩

theorem Equivalent.trans (h : Equivalent x y) (k : Equivalent y z) : Equivalent x z :=
  ⟨D_trans h.le k.le, D_trans k.ge h.ge⟩

theorem Equivalent.length_eq (h : Equivalent x y) : length x = length y := by
  rw [← sub_eq_zero, ← D_sub, h.le, h.ge, sub_self]

theorem Equivalent.D_left (h : Equivalent x y) (z : StateFamily B X) : D x z = D y z := by
  apply le_antisymm
  · simpa [h.le] using D_triangle x y z
  · simpa [h.ge] using D_triangle y x z

theorem Equivalent.D_right (h : Equivalent x y) (z : StateFamily B X) : D z x = D z y := by
  apply le_antisymm
  · simpa [h.ge] using D_triangle z y x
  · simpa [h.le] using D_triangle z x y

private def setoid (B : ScaledFamily ι) (X : ι → Type) [∀ i, AddCommGroup (X i)] :
    Setoid {x : StateFamily B X // x.Admissible} where
  r x y := Equivalent x.val y.val
  iseqv := ⟨fun x => x.2.equivalent, Equivalent.symm, Equivalent.trans⟩

end StateFamily

/-- The quotient of admissible families by mutual domination. -/
def LimitState {ι : Type*} (B : ScaledFamily ι) (X : ι → Type) [∀ i, AddCommGroup (X i)]
    [∀ i, Alphabet (X i)] [StateSpace.Facts] :=
  Quotient (StateFamily.setoid B X)

variable {ι : Type*} {B : ScaledFamily ι} {X Y : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]

open Classical in
/-- Class of an admissible family, with the zero anchor as default. -/
def StateFamily.obj (x : StateFamily B X) : LimitState B X :=
  Quotient.mk _ (if h : x.Admissible then ⟨x, h⟩ else ⟨_, StateFamily.live_anchor B X 0⟩)

/-- Representative. -/
structure StateFamily.Represents (x : StateFamily B X) (a : LimitState B X) : Prop where
  live : x.Admissible
  eq : x.obj = a

/-- A chosen admissible representative. -/
def LimitState.rep (a : LimitState B X) : StateFamily B X := (Quotient.out a).1

theorem StateFamily.Admissible.represents {x : StateFamily B X} (hx : x.Admissible) : x.Represents x.obj := ⟨hx, rfl⟩

namespace StateFamily

variable {x y : StateFamily B X} {a b : LimitState B X}

private theorem Admissible.obj_eq_mk (hx : x.Admissible) :
    x.obj = (Quotient.mk (setoid B X) ⟨x, hx⟩ : LimitState B X) := by
  rw [obj, dite_eq_left hx]

theorem Represents.eq_iff (hx : x.Represents a) (hy : y.Represents b) :
    a = b ↔ x.Equivalent y := by
  rw [← hx.eq, ← hy.eq, hx.live.obj_eq_mk, hy.live.obj_eq_mk]
  exact ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem Represents.equivalent (hx : x.Represents a) (hy : y.Represents a) : x.Equivalent y :=
  (hx.eq_iff hy).mp rfl

theorem Represents.congr (hx : x.Represents a) (hy : y.Admissible) (h : y.Equivalent x) : y.Represents a :=
  ⟨hy, (hy.represents.eq_iff hx).mpr h⟩

end StateFamily

namespace LimitState

theorem live_rep (a : LimitState B X) : a.rep.Admissible :=
  (Quotient.out a).2

@[simp] theorem obj_rep (a : LimitState B X) : a.rep.obj = a := by
  rw [a.live_rep.obj_eq_mk]
  exact Quotient.out_eq a

theorem represents (a : LimitState B X) : a.rep.Represents a :=
  ⟨a.live_rep, a.obj_rep⟩

section

def anchor (B : ScaledFamily ι) (X : ι → Type) [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    (t : ℝ) : LimitState B X :=
  (StateFamily.anchor B X t).obj

instance : Nonempty (LimitState B X) := ⟨anchor B X 0⟩

def length (a : LimitState B X) := a.rep.length

/-- Macroscopic shear defect. Use with quasi-additive f to ensure well-definedness. -/
def defect (f : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) :=
  StateFamily.defect f a.rep b.rep

theorem defect_rep (f : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) :
    StateFamily.defect f a.rep b.rep = defect f a b := rfl

def D (target source : LimitState B X) := defect (fun _ => id) source target

/-- Squared distance. -/
def sq (a b : LimitState B X) := StateFamily.sq a.rep b.rep

theorem sq_rep (a b : LimitState B X) : StateFamily.sq a.rep b.rep = sq a b := rfl

theorem D_def (a b : LimitState B X) : D a b = defect (fun _ => id) b a := rfl

@[simp] theorem D_self (a : LimitState B X) : D a a = 0 := a.live_rep.D_self

instance : PartialOrder (LimitState B X) where
  le a b := D a b = 0
  le_refl := D_self
  le_trans _ _ _ := StateFamily.D_trans
  le_antisymm a b h k := (a.represents.eq_iff b.represents).mpr ⟨h, k⟩

theorem le_def {a b : LimitState B X} : a ≤ b ↔ D a b = 0 := Iff.rfl

/-- Temperature bounds in the object order. -/
structure Band (l u : ℝ) (a : LimitState B X) : Prop where
  ordered : l ≤ u
  lower : anchor B X l ≤ a
  upper : a ≤ anchor B X u

end
end LimitState

namespace StateFamily

variable {x y : StateFamily B X} {a b : LimitState B X} {l u : ℝ}

variable (B X) in
theorem represents_anchor (t : ℝ) :
    (anchor B X t).Represents (LimitState.anchor B X t) :=
  (live_anchor B X t).represents

variable (B X) in
@[simp] theorem obj_anchor (t : ℝ) :
    (anchor B X t).obj = LimitState.anchor B X t := rfl

theorem Represents.length_eq (hx : x.Represents a) :
    x.length = a.length :=
  (hx.equivalent a.represents).length_eq

theorem Represents.D_eq (hx : x.Represents a) (hy : y.Represents b) :
    D x y = LimitState.D a b :=
  ((hx.equivalent a.represents).D_left _).trans ((hy.equivalent b.represents).D_right _)

theorem Represents.le_iff (hx : x.Represents a) (hy : y.Represents b) :
    a ≤ b ↔ D x y = 0 := by rw [LimitState.le_def, hx.D_eq hy]

theorem Represents.band (hx : x.Represents a) (h : Caps l u x) : LimitState.Band l u a where
  ordered := h.ordered
  lower := ((represents_anchor B X l).le_iff hx).mpr
    (defect_eq_zero_of_caps _ h.lower (caps_anchor B X le_rfl le_rfl).upper)
  upper := (hx.le_iff (represents_anchor B X u)).mpr
    (defect_eq_zero_of_caps _ (caps_anchor B X le_rfl le_rfl).lower h.upper)

end StateFamily

namespace LimitState

variable {a b : LimitState B X}

theorem defect_nonneg (f : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) :
    0 ≤ defect f a b :=
  StateFamily.defect_nonneg ..

theorem D_nonneg (a b : LimitState B X) : 0 ≤ D a b := defect_nonneg ..

theorem D_triangle (a b c : LimitState B X) : D a c ≤ D a b + D b c :=
  StateFamily.D_triangle ..

theorem D_sub (a b : LimitState B X) : D a b - D b a = a.length - b.length :=
  StateFamily.D_sub ..

theorem D_of_le (h : a ≤ b) : D b a = b.length - a.length := by
  simpa only [le_def.mp h, sub_zero] using D_sub b a

theorem length_mono (h : a ≤ b) : a.length ≤ b.length :=
  sub_nonneg.mp (by rw [← D_of_le h]; exact D_nonneg ..)

theorem eq_of_length_le (h : a ≤ b) (l : b.length ≤ a.length) : a = b :=
  le_antisymm h (le_def.mpr (by rw [D_of_le h, le_antisymm l (length_mono h), sub_self]))

theorem length_strictMono : StrictMono (length (B := B) (X := X)) :=
  fun _ _ h => lt_of_not_ge (fun l => h.ne (eq_of_length_le h.le l))

theorem D_mono_left (h : a ≤ b) (c : LimitState B X) : D a c ≤ D b c := by
  simpa only [le_def.mp h, zero_add] using D_triangle a b c

theorem D_anti_right (h : a ≤ b) (c : LimitState B X) : D c b ≤ D c a := by
  simpa only [le_def.mp h, add_zero] using D_triangle c a b

variable (B X) in
@[simp] theorem length_anchor (t : ℝ) :
    length (anchor B X t) = algebraMap ℝ _ t * B.mass X := by
  rw [← (StateFamily.represents_anchor B X t).length_eq, StateFamily.length_anchor]

theorem anchor_mono {s t : ℝ} (h : s ≤ t) : anchor B X s ≤ anchor B X t :=
  ((StateFamily.represents_anchor B X t).band (StateFamily.caps_anchor B X h le_rfl)).lower

theorem Band.enlarge {l u l' u' : ℝ} (h : Band l u a) (hl : l' ≤ l) (hu : u ≤ u') :
    Band l' u' a :=
  ⟨hl.trans (h.ordered.trans hu), (anchor_mono hl).trans h.lower,
    h.upper.trans (anchor_mono hu)⟩

variable (B X) in
theorem band_anchor {l u t : ℝ} (hl : l ≤ t) (hu : t ≤ u) :
    Band l u (anchor B X t) :=
  ⟨hl.trans hu, anchor_mono hl, anchor_mono hu⟩

theorem exists_band (a : LimitState B X) : ∃ l u, Band l u a := by
  obtain ⟨_, _, h⟩ := a.live_rep.bounded
  exact ⟨_, _, a.represents.band h⟩

theorem exists_band_pair (a : LimitState B X) (b : LimitState B Y) :
    ∃ l u, Band l u a ∧ Band l u b := by
  obtain ⟨_, _, hx, hy⟩ := a.live_rep.bounded.pair b.live_rep.bounded
  exact ⟨_, _, a.represents.band hx, b.represents.band hy⟩

end LimitState

namespace StateFamily

theorem Represents.unique {x y : StateFamily B X} {a b : LimitState B X} (hx : x.Represents a) (hy : y.Represents b)
    (h : x = y) : a = b := by rw [← hx.eq, ← hy.eq, h]

/-! StateFamily data can often be changed eventually. -/

variable {x y : StateFamily B X}

omit [StateSpace.Facts] [∀ i, Alphabet (X i)] in
theorem Admissible.congr (hx : x.Admissible) (h : ∀ᶠ i in B.U, x i = y i) : y.Admissible := by
  obtain ⟨l, u, hc⟩ := hx.bounded
  have key (f : ∀ i, X i → X i) : defect f y y = defect f x x :=
    B.eval_congr (h.mono fun _ e => by rw [e])
  exact ⟨⟨l, u, (h.and hc).mono fun _ ⟨e, c⟩ => e ▸ c⟩,
    (key _).trans hx.self_id, (key _).trans hx.self_neg⟩

theorem Represents.congr_eventually {a : LimitState B X} (hx : x.Represents a)
    (h : ∀ᶠ i in B.U, x i = y i) : y.Represents a := by
  refine hx.congr (hx.live.congr h) ⟨?_, ?_⟩ <;>
    rw [← hx.live.D_self] <;>
    exact B.eval_congr (h.mono fun _ e => by rw [e])

end StateFamily

end OAI.NumberTheory.Transcendence.Schanuel.Growth
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.LengthTransfer.Tangent
section

/-!
# Tangent displacement at one scale

Near-invariance along a chord and approximate symmetries of the factors bound the
difference between their distances to the basepoint.
-/

section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT
open scoped unitInterval

namespace StateSpace

variable {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]

lemma displacement_add (f g : X → Y) (x : A X) (y : A Y) :
    displacement (fun a => f a + g a) x y ≤
      displacement f x y + displacement g x y := by
  have h : shear (fun a => f a + g a) =
      ((GateSystem.seq (shear f) (shear g)) : (GateSystem.Gate (X × Y) (X × Y))) := Equiv.ext fun p => by
    change (p.1, p.2 - (f p.1 + g p.1)) = (p.1, p.2 - f p.1 - g p.1)
    rw [sub_add_eq_sub_sub]
  unfold displacement
  rw [h, run_seq]
  exact (dist_triangle _ (run (shear g) ((Wiring.pack x y))) _).trans_eq (by rw [dist_run])

lemma displacement_run_target (f : X → Y) (g : Y ≃+ Z) (x : A X) (y : A Y) :
    displacement (fun a => g (f a)) x (run g.toEquiv y) = displacement f x y := by
  have h : ((GateSystem.seq (GateSystem.par idG g.toEquiv) (shear (fun a => g (f a)))) : (GateSystem.Gate (X × Y) (X × Z))) =
      (GateSystem.seq (shear f) (GateSystem.par idG g.toEquiv)) := Equiv.ext fun p => by
    change (p.1, g p.2 - g (f p.1)) = (p.1, g (p.2 - f p.1))
    rw [map_sub]
  have p : (Wiring.pack x (run g.toEquiv y)) = run ((GateSystem.par idG g.toEquiv)) ((Wiring.pack x y)) := by
    rw [run_par, run_id]
  unfold displacement
  rw [p, ← run_seq, h, run_seq, dist_run]

lemma displacement_run_source {W : Type} (f : X → Y) (e : W ≃ X)
    (x : A W) (y : A Y) :
    displacement f (run e x) y = displacement (fun a => f (e a)) x y := by
  have h : ((GateSystem.seq (GateSystem.par e idG) (shear f)) : (GateSystem.Gate (W × Y) (X × Y))) =
      (GateSystem.seq (shear (fun a => f (e a))) (GateSystem.par e idG)) := Equiv.ext fun _ => rfl
  have p : (Wiring.pack (run e x) y) = run ((GateSystem.par e idG)) ((Wiring.pack x y)) := by
    rw [run_par, run_id]
  unfold displacement
  rw [p, ← run_seq, h, run_seq, dist_run]

lemma displacement_run {W : Type} (f : X → Y) (g : W → Z)
    (e : X ≃ W) (d : Y ≃+ Z) (h : ∀ z, d (f z) = g (e z)) (x : A X) (y : A Y) :
    displacement g (run e x) (run d.toEquiv y) = displacement f x y := by
  rw [displacement_run_source, ← funext h, displacement_run_target]

lemma displacement_weaken_target₁ (f : X → Y) (x : A X) (y : A Y) (z : A Z) :
    displacement (fun a => (f a, 0)) x ((Wiring.pack y z)) = displacement f x y := by
  have h : ((GateSystem.seq assocG (shear (Y := Y × Z) (fun a => (show Y × Z from (f a, 0))))) : (GateSystem.Gate ((X × Y) × Z) (X × Y × Z))) =
      (GateSystem.seq (GateSystem.par (shear f) idG) assocG) := Equiv.ext fun p => by
    change (p.1.1, p.1.2 - f p.1.1, p.2 - 0) = (p.1.1, p.1.2 - f p.1.1, p.2)
    rw [sub_zero]
  unfold displacement
  rw [← run_assoc x y z, ← run_seq, h, run_seq, dist_run, run_par, run_id, dist_pack_right]

lemma displacement_weaken_target₂ (f : X → Z) (x : A X) (y : A Y) (z : A Z) :
    displacement (fun a => (0, f a)) x ((Wiring.pack y z)) = displacement f x z := by
  rw [← displacement_run_target _ AddEquiv.prodComm]
  change displacement (fun a => (f a, 0)) x (run swapG ((Wiring.pack y z))) = _
  rw [run_swap, displacement_weaken_target₁]

lemma displacement_le_lipschitz_target (f : X → Y) (x : A X) (y y' : A Y) :
    displacement f x y ≤ displacement f x y' + 2 * dist y' y := by
  unfold displacement
  refine (dist_triangle4 _ (run (shear f) ((Wiring.pack x y'))) ((Wiring.pack x y')) _).trans_eq ?_
  rw [dist_run, dist_pack_left, dist_pack_left, dist_comm y y', two_mul, add_left_comm, add_assoc]

lemma displacement_contract [Alphabet X] [Alphabet Y] (f : X → Y)
    (x : A X) (y : A Y) (s : ℝ) (t : I) :
    displacement f (chord (A.anchor X s) x t) (chord (A.anchor Y s) y t) ≤
      t * displacement f x y := by
  unfold displacement
  rw [← chord_pack, ← anchor_prod, run_chord]
  erw [A.run_anchor (shear f) s]
  exact dist_chord_tip ..

end StateSpace

namespace LengthTransfer

open StateSpace

variable {A : StateSpace} {X Y : Type}

/-- Bound the displacement of some positive fraction of the chord by that fraction times any
number greater than `r`. No tangent space or fixed point hypothesis is needed. -/
def TangentBound (o p : A X) (M : (GateSystem.Gate X X)) (r : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ t : I, 0 < (t:ℝ) ∧
    dist (run M (chord o p t)) (chord o p t) ≤ t * (r + ε)

lemma TangentBound.run {o p : A X} {M : (GateSystem.Gate X X)} {N : (GateSystem.Gate Y Y)} {r : ℝ}
    (h : TangentBound o p M r) (e : (GateSystem.Gate X Y)) (he : (GateSystem.seq e N) = (GateSystem.seq M e)) :
    TangentBound (run e o) (run e p) N r := by
  intro ε hε
  obtain ⟨t, ht, hi⟩ := h ε hε
  refine ⟨t, ht, ?_⟩
  rwa [← run_chord, ← run_seq, he, run_seq, dist_run]

variable [AddCommGroup X]

/-- Decompose the cross shear into a self shear and a conjugate of another self shear. The
estimate uses one source and two target factors. -/
private lemma displacement_cross {M : X × X ≃+ X × X}
    {a b c : X → X × X} (h : ∀ z, M (a z) + b z = c z)
    (x : A X) (p : A (X × X)) :
    displacement c x p ≤
      displacement a x p + 2 * dist (run M.toEquiv p) p + displacement b x p := by
  rw [← funext h]
  refine (displacement_add _ _ x p).trans (add_le_add ?_ le_rfl)
  exact (displacement_le_lipschitz_target (fun z => M (a z)) x p (run M.toEquiv p)).trans_eq
    (by rw [displacement_run_target])

variable {M : X × X ≃+ X × X} {a₁ b₁ a₂ b₂ : X → X}

lemma dist_le_shear [Facts] (x y : A X)
    (h₁ : ∀ z, M (a₁ z, 0) + (b₁ z, 0) = (0, z))
    (h₂ : ∀ z, M (0, a₂ z) + (0, b₂ z) = (z, 0)) :
    dist x y ≤ 6 * dist (run M.toEquiv ((Wiring.pack x y))) ((Wiring.pack x y)) +
      2 * (displacement a₁ x x + displacement b₁ x x) +
      (displacement a₂ y y + displacement b₂ y y) := by
  have hh₁ := displacement_cross (a := fun z => (a₁ z, 0)) (b := fun z => (b₁ z, 0))
    (c := fun z => (0, id z)) h₁ x ((Wiring.pack x y))
  have hh₂ := displacement_cross (a := fun z => (0, a₂ z)) (b := fun z => (0, b₂ z))
    (c := fun z => (id z, 0)) h₂ y ((Wiring.pack x y))
  simp only [displacement_weaken_target₁, displacement_weaken_target₂] at hh₁ hh₂
  linear_combination dist_le_displacement x y + 2 * hh₁ + hh₂

/-- A tangent bound and bounds on the displacements of four self shears control the
difference between radial lengths. -/
lemma TangentBound.le [Facts] [Alphabet X] {x y : A X} {s r : ℝ}
    (h : TangentBound (A.anchor (X × X) s) ((Wiring.pack x y)) M.toEquiv r)
    (h₁ : ∀ z, M (a₁ z, 0) + (b₁ z, 0) = (0, z))
    (h₂ : ∀ z, M (0, a₂ z) + (0, b₂ z) = (z, 0)) :
    |dist (A.anchor X s) x - dist (A.anchor X s) y| ≤
      6 * r + 2 * (displacement a₁ x x + displacement b₁ x x) +
        (displacement a₂ y y + displacement b₂ y y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t, ht, hd⟩ := h (ε / 6) (by positivity)
  rw [anchor_prod, chord_pack _ x _ y] at hd
  apply le_of_mul_le_mul_left _ ht
  conv_lhs => arg 1; rw [← abs_of_pos ht]
  rw [← abs_mul, mul_sub, ← dist_chord_left, ← dist_chord_left]
  refine (abs_dist_sub_le ..).trans ((dist_le_shear _ _ h₁ h₂).trans ?_)
  linear_combination 6 * hd +
    2 * displacement_contract a₁ x x s t + 2 * displacement_contract b₁ x x s t +
    displacement_contract a₂ y y s t + displacement_contract b₂ y y s t

end LengthTransfer

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.Geodesics
section

/-!
# Products, translations and geodesics of limit states
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit CAT
open scoped Alphabet unitInterval

namespace StateFamily

variable {ι : Type*} {B : ScaledFamily ι} {X Y Z W : ι → Type}

def pack (x : StateFamily B X) (y : StateFamily B Y) : StateFamily B (fun i => X i × Y i) :=
  fun i => (Wiring.pack (x i) (y i))

def shift (x : StateFamily B X) (s : ℝ) : StateFamily B X :=
  fun i => (B.arena i).shift (x i) s

def geo (x y : StateFamily B X) (t : I) : StateFamily B X :=
  fun i => chord (x i) (y i) t

theorem length_pack (x : StateFamily B X) (y : StateFamily B Y) :
    length (pack x y) = length x + length y := by
  unfold length pack
  rw [← Scale.eval_add]
  exact congrArg B.eval (funext fun i => (B.arena i).length_pack (x i) (y i))


theorem length_shift (x : StateFamily B X) (s : ℝ) :
    length (shift x s) = length x + algebraMap ℝ _ s * B.mass X := by
  simp only [length, shift, StateSpace.length_shift, Scale.eval_add, ScaledFamily.mass, Scale.eval_const_mul]

theorem length_geo (x y : StateFamily B X) (t : I) :
    length (geo x y t) = (1 - algebraMap ℝ _ t) * length x + algebraMap ℝ _ t * length y := by
  simp only [length, geo, StateSpace.length_chord, Scale.eval_add, Scale.eval_const_mul,
    map_sub, map_one]

variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (W i)]

theorem defect_pack (f : ∀ i, X i → Z i) (g : ∀ i, Y i → W i)
    (x : StateFamily B X) (y : StateFamily B Y) (z : StateFamily B Z) (w : StateFamily B W) :
    defect (fun i => Prod.map (f i) (g i)) (pack x y) (pack z w) =
      defect f x z + defect g y w := by
  simp only [defect, pack, StateSpace.defect_pack, Scale.eval_add]

theorem defect_shift (f : ∀ i, X i → Z i) (x : StateFamily B X) (z : StateFamily B Z) (s : ℝ) :
    defect f (shift x s) (shift z s) = defect f x z := by
  simp only [defect, shift, StateSpace.defect_shift]

theorem defect_geo (f : ∀ i, X i → Z i) (x x' : StateFamily B X) (z z' : StateFamily B Z) (t : I) :
    defect f (geo x x' t) (geo z z' t) ≤
      (1 - algebraMap ℝ _ t) * defect f x z + algebraMap ℝ _ t * defect f x' z' := by
  unfold defect
  rw [← map_one (algebraMap ℝ (RealGerm B.U)), ← map_sub, ← Scale.eval_const_mul,
    ← Scale.eval_const_mul, ← Scale.eval_add]
  exact B.eval_mono (Eventually.of_forall fun _ => StateSpace.defect_chord ..)

theorem defect_geo_zero {f : ∀ i, X i → Z i} {x x' : StateFamily B X} {z z' : StateFamily B Z}
    (h : defect f x z = 0) (h' : defect f x' z' = 0) (t : I) :
    defect f (geo x x' t) (geo z z' t) = 0 :=
  le_antisymm (by simpa [h, h'] using defect_geo f x x' z z' t) (defect_nonneg ..)

variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]

theorem D_pack (x x' : StateFamily B X) (y y' : StateFamily B Y) :
    D (pack x y) (pack x' y') = D x x' + D y y' :=
  defect_pack (fun _ => id) (fun _ => id) _ _ _ _

theorem D_shift (x x' : StateFamily B X) (s : ℝ) :
    D (shift x s) (shift x' s) = D x x' :=
  defect_shift ..

theorem D_geo (x x' z z' : StateFamily B X) (t : I) :
    D (geo x x' t) (geo z z' t) ≤
      (1 - algebraMap ℝ _ t) * D x z + algebraMap ℝ _ t * D x' z' :=
  defect_geo ..

variable {x x' : StateFamily B X} {y y' : StateFamily B Y} {l u : ℝ}

theorem Caps.pack (hx : Caps l u x) (hy : Caps l u y) : Caps l u (pack x y) :=
  (hx.and hy).mono fun _ h => h.1.pack h.2

theorem Bounded.pack (hx : x.Bounded) (hy : y.Bounded) : (pack x y).Bounded := by
  obtain ⟨_, _, hx, hy⟩ := hx.pair hy
  exact ⟨_, _, hx.pack hy⟩

theorem Equivalent.pack (hx : x.Equivalent x') (hy : y.Equivalent y') : (pack x y).Equivalent (pack x' y') where
  le := by rw [D_pack, hx.le, hy.le, add_zero]
  ge := by rw [D_pack, hx.ge, hy.ge, add_zero]

theorem Admissible.pack (hx : x.Admissible) (hy : y.Admissible) : (pack x y).Admissible where
  bounded := hx.bounded.pack hy.bounded
  self_id := (hx.equivalent.pack hy.equivalent).le
  self_neg := (defect_pack (fun _ a => -a) (fun _ b => -b) x y x y).trans
    (by rw [hx.self_neg, hy.self_neg, add_zero])

theorem Caps.shift (hx : Caps l u x) (s : ℝ) : Caps (l+s) (u+s) (shift x s) :=
  hx.mono fun _ h => h.shift s

theorem Bounded.shift (hx : x.Bounded) (s : ℝ) : (shift x s).Bounded := by
  obtain ⟨_, _, hx⟩ := hx
  exact ⟨_, _, hx.shift s⟩

theorem Equivalent.shift (hx : x.Equivalent x') (s : ℝ) : (shift x s).Equivalent (shift x' s) where
  le := by rw [D_shift, hx.le]
  ge := by rw [D_shift, hx.ge]

theorem Admissible.shift (hx : x.Admissible) (s : ℝ) : (shift x s).Admissible where
  bounded := hx.bounded.shift s
  self_id := (hx.equivalent.shift s).le
  self_neg := (defect_shift ..).trans hx.self_neg

theorem Caps.geo (hx : Caps l u x) (hx' : Caps l u x') (t : I) :
    Caps l u (geo x x' t) :=
  (hx.and hx').mono fun _ h => h.1.chord h.2 t

theorem Bounded.geo (hx : x.Bounded) (hx' : x'.Bounded) (t : I) :
    (geo x x' t).Bounded := by
  obtain ⟨_, _, hx, hx'⟩ := hx.pair hx'
  exact ⟨_, _, hx.geo hx' t⟩

theorem Equivalent.geo {z z' : StateFamily B X} (hx : x.Equivalent x') (hz : z.Equivalent z') (t : I) :
    (geo x z t).Equivalent (geo x' z' t) :=
  ⟨defect_geo_zero hx.le hz.le t, defect_geo_zero hx.ge hz.ge t⟩

theorem Admissible.geo (hx : x.Admissible) (hx' : x'.Admissible) (t : I) : (geo x x' t).Admissible where
  bounded := hx.bounded.geo hx'.bounded t
  self_id := (hx.equivalent.geo hx'.equivalent t).le
  self_neg := defect_geo_zero hx.self_neg hx'.self_neg t

end StateFamily

variable {ι : Type*} {B : ScaledFamily ι} {X Y : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]

namespace LimitState

/-- Product of states (parallel registers). -/
def pack (a : LimitState B X) (b : LimitState B Y) : LimitState B (fun i => X i × Y i) :=
  (a.rep.pack b.rep).obj

/-- Central shift in temperature. -/
def shift (a : LimitState B X) (s : ℝ) :=
  (a.rep.shift s).obj

/-- Geodesic fraction t. -/
def geo (a b : LimitState B X) (t : I) :=
  (a.rep.geo b.rep t).obj

end LimitState

namespace StateFamily

variable {x x' : StateFamily B X} {y : StateFamily B Y} {a a' : LimitState B X} {b : LimitState B Y}

theorem Represents.pack (hx : x.Represents a) (hy : y.Represents b) :
    (pack x y).Represents (a.pack b) :=
  (a.live_rep.pack b.live_rep).represents.congr (hx.live.pack hy.live)
    ((hx.equivalent a.represents).pack (hy.equivalent b.represents))

theorem Represents.shift (hx : x.Represents a) (s : ℝ) :
    (shift x s).Represents (a.shift s) :=
  (a.live_rep.shift s).represents.congr (hx.live.shift s) ((hx.equivalent a.represents).shift s)

theorem Represents.geo (hx : x.Represents a) (hx' : x'.Represents a') (t : I) :
    (geo x x' t).Represents (a.geo a' t) :=
  (a.live_rep.geo a'.live_rep t).represents.congr (hx.live.geo hx'.live t)
    ((hx.equivalent a.represents).geo (hx'.equivalent a'.represents) t)

end StateFamily

namespace LimitState

theorem length_pack (a : LimitState B X) (b : LimitState B Y) :
    length (pack a b) = length a + length b := by
  rw [← (a.represents.pack b.represents).length_eq, StateFamily.length_pack, a.represents.length_eq, b.represents.length_eq]

theorem length_shift (a : LimitState B X) (s : ℝ) :
    length (shift a s) = length a + algebraMap ℝ _ s * B.mass X := by
  rw [← (a.represents.shift s).length_eq, StateFamily.length_shift, a.represents.length_eq]

theorem length_geo (a b : LimitState B X) (t : I) :
    length (geo a b t) = (1 - algebraMap ℝ _ t) * length a + algebraMap ℝ _ t * length b := by
  rw [← (a.represents.geo b.represents t).length_eq, StateFamily.length_geo, a.represents.length_eq, b.represents.length_eq]

theorem D_pack (a a' : LimitState B X) (b b' : LimitState B Y) :
    D (pack a b) (pack a' b') = D a a' + D b b' := by
  rw [← (a.represents.pack b.represents).D_eq (a'.represents.pack b'.represents), StateFamily.D_pack,
    a.represents.D_eq a'.represents, b.represents.D_eq b'.represents]

@[simp] theorem D_shift (a b : LimitState B X) (s : ℝ) :
    D (shift a s) (shift b s) = D a b := by
  rw [← (a.represents.shift s).D_eq (b.represents.shift s), StateFamily.D_shift, a.represents.D_eq b.represents]

theorem D_geo (a a' b b' : LimitState B X) (t : I) :
    D (geo a a' t) (geo b b' t) ≤
      (1 - algebraMap ℝ _ t) * D a b + algebraMap ℝ _ t * D a' b' := by
  rw [← (a.represents.geo a'.represents t).D_eq (b.represents.geo b'.represents t),
    ← a.represents.D_eq b.represents, ← a'.represents.D_eq b'.represents]
  exact StateFamily.D_geo ..

section Pack

variable (B X Y) in
theorem pack_anchor (t : ℝ) :
    pack (anchor B X t) (anchor B Y t) = anchor B (fun i => X i × Y i) t :=
  ((StateFamily.represents_anchor B X t).pack (StateFamily.represents_anchor B Y t)).unique
    (StateFamily.represents_anchor B _ t) (funext fun i => ((B.arena i).anchor_prod ..).symm)

variable {a a' : LimitState B X} {b b' : LimitState B Y}

theorem pack_le_iff : pack a b ≤ pack a' b' ↔ a ≤ a' ∧ b ≤ b' := by
  rw [le_def, D_pack, add_eq_zero_iff_of_nonneg (D_nonneg ..) (D_nonneg ..), ← le_def, ← le_def]

theorem pack_mono (ha : a ≤ a') (hb : b ≤ b') : pack a b ≤ pack a' b' :=
  pack_le_iff.mpr ⟨ha, hb⟩

theorem pack_inj : pack a b = pack a' b' ↔ a = a' ∧ b = b' := by
  simp only [le_antisymm_iff, pack_le_iff]
  tauto

theorem band_pack {l u : ℝ} :
    Band l u (pack a b) ↔ Band l u a ∧ Band l u b := by
  constructor
  · rintro ⟨h, hl, hu⟩
    rw [← pack_anchor, pack_le_iff] at hl hu
    exact ⟨⟨h, hl.1, hu.1⟩, ⟨h, hl.2, hu.2⟩⟩
  · rintro ⟨ha, hb⟩
    refine ⟨ha.ordered, ?_, ?_⟩
    · rw [← pack_anchor]
      exact pack_mono ha.lower hb.lower
    · rw [← pack_anchor]
      exact pack_mono ha.upper hb.upper

theorem Band.pack {l u : ℝ} (ha : Band l u a) (hb : Band l u b) : Band l u (pack a b) :=
  band_pack.mpr ⟨ha, hb⟩

end Pack

@[simp] theorem shift_zero (a : LimitState B X) : shift a 0 = a :=
  (a.represents.shift 0).unique a.represents (funext fun i => (B.arena i).shift_zero ..)

theorem shift_shift (a : LimitState B X) (s t : ℝ) :
    shift (shift a s) t = shift a (s + t) :=
  ((a.represents.shift s).shift t).unique (a.represents.shift (s+t))
    (funext fun i => (B.arena i).shift_shift ..)

variable (B X) in
@[simp] theorem shift_anchor (s t : ℝ) :
    shift (anchor B X s) t = anchor B X (s+t) :=
  ((StateFamily.represents_anchor B X s).shift t).unique (StateFamily.represents_anchor B X (s+t))
    (funext fun i => (B.arena i).shift_anchor ..)

theorem shift_pack (a : LimitState B X) (b : LimitState B Y) (s : ℝ) :
    shift (pack a b) s = pack (shift a s) (shift b s) :=
  ((a.represents.pack b.represents).shift s).unique ((a.represents.shift s).pack (b.represents.shift s))
    (funext fun i => (B.arena i).shift_pack ..)

@[simp] theorem shift_neg_cancel (a : LimitState B X) (s : ℝ) : shift (shift a s) (-s) = a := by
  rw [shift_shift, add_neg_cancel, shift_zero]

@[simp] theorem shift_neg_cancel' (a : LimitState B X) (s : ℝ) : shift (shift a (-s)) s = a := by
  rw [shift_shift, neg_add_cancel, shift_zero]

variable {a a' b b' : LimitState B X} {s t : ℝ}

@[simp] theorem shift_le_shift_iff : shift a s ≤ shift b s ↔ a ≤ b := by
  rw [le_def, D_shift, ← le_def]

theorem shift_le_iff : shift a s ≤ b ↔ a ≤ shift b (-s) := by
  rw [← shift_le_shift_iff (a := a) (s := s), shift_neg_cancel']

theorem le_shift_iff : a ≤ shift b s ↔ shift a (-s) ≤ b := by
  rw [shift_le_iff, neg_neg]

theorem shift_mono_left (h : a ≤ b) (s : ℝ) : shift a s ≤ shift b s :=
  shift_le_shift_iff.mpr h

theorem Band.shift {l u : ℝ} (h : Band l u a) (s : ℝ) : Band (l+s) (u+s) (shift a s) :=
  ⟨add_le_add_left h.ordered s,
    by rw [← shift_anchor, shift_le_shift_iff]; exact h.lower,
    by rw [← shift_anchor, shift_le_shift_iff]; exact h.upper⟩

@[simp] theorem geo_self (a : LimitState B X) (t : I) : geo a a t = a :=
  (a.represents.geo a.represents t).unique a.represents (funext fun _ => chord_same ..)

@[simp] theorem geo_zero (a b : LimitState B X) : geo a b 0 = a :=
  (a.represents.geo b.represents 0).unique a.represents (funext fun _ => chord_zero ..)

@[simp] theorem geo_one (a b : LimitState B X) : geo a b 1 = b :=
  (a.represents.geo b.represents 1).unique b.represents (funext fun _ => chord_one ..)

theorem geo_symm (a b : LimitState B X) (t : I) :
    geo b a (unitInterval.symm t) = geo a b t :=
  (b.represents.geo a.represents _).unique (a.represents.geo b.represents t) (funext fun _ => chord_symm ..)

theorem geo_shift (a b : LimitState B X) (u v : ℝ) (t : I) :
    geo (shift a u) (shift b v) t = shift (geo a b t) ((1 - t : ℝ) * u + t * v) :=
  ((a.represents.shift u).geo (b.represents.shift v) t).unique ((a.represents.geo b.represents t).shift _)
    (funext fun i => (B.arena i).chord_shift ..)

variable (B X) in
theorem geo_anchor (u v : ℝ) (t : I) :
    geo (anchor B X u) (anchor B X v) t = anchor B X ((1 - t : ℝ) * u + t * v) := by
  simpa using geo_shift (anchor B X 0) (anchor B X 0) u v t

theorem geo_pack (a a' : LimitState B X) (b b' : LimitState B Y) (t : I) :
    geo (pack a b) (pack a' b') t = pack (geo a a' t) (geo b b' t) :=
  ((a.represents.pack b.represents).geo (a'.represents.pack b'.represents) t).unique
    ((a.represents.geo a'.represents t).pack (b.represents.geo b'.represents t))
    (funext fun i => chord_pack (a.rep i) (a'.rep i) (b.rep i) (b'.rep i) t)

theorem geo_mono (h : a ≤ b) (h' : a' ≤ b') (t : I) :
    geo a a' t ≤ geo b b' t := by
  rw [le_def] at *
  exact le_antisymm (by simpa [h, h'] using D_geo a a' b b' t) (D_nonneg ..)

theorem le_geo (h : a ≤ b) (h' : a ≤ b') (t : I) : a ≤ geo b b' t := by
  simpa using geo_mono h h' t

theorem geo_le (h : a ≤ b) (h' : a' ≤ b) (t : I) : geo a a' t ≤ b := by
  simpa using geo_mono h h' t

theorem Band.geo {l u : ℝ} (ha : Band l u a) (hb : Band l u b) (t : I) :
    Band l u (geo a b t) :=
  ⟨ha.ordered, le_geo ha.lower hb.lower _, geo_le ha.upper hb.upper _⟩

/-- Positive shifts dominate, by factoring big shifts through an anchor and
then using interpolation. -/
theorem le_shift (a : LimitState B X) (h : 0 ≤ s) : a ≤ shift a s := by
  obtain ⟨l, u, ha⟩ := a.exists_band
  let v := max (u - l + 1) s
  have hv : 0 < v := lt_of_lt_of_le (by linarith [ha.ordered]) (le_max_left ..)
  have hbig : a ≤ shift a v :=
    ha.upper.trans
      ((anchor_mono (by dsimp [v]; linarith [le_max_left (u-l+1) s])).trans (ha.shift v).lower)
  let t : I := ⟨s / v, div_nonneg h hv.le, (div_le_one hv).mpr (le_max_right ..)⟩
  have ht : (t:ℝ) * v = s := div_mul_cancel₀ _ hv.ne'

  have h0 : a ≤ shift a 0 := by simp
  have := le_geo h0 hbig t
  rwa [geo_shift, geo_self, mul_zero, zero_add, ht] at this

theorem shift_mono_right (a : LimitState B X) (h : s ≤ t) : shift a s ≤ shift a t := by
  rw [shift_le_iff, shift_shift]
  exact le_shift _ (sub_nonneg.mpr h)

theorem shift_mono (h : a ≤ b) (hs : s ≤ t) : shift a s ≤ shift b t :=
  (shift_mono_left h s).trans (shift_mono_right _ hs)

theorem shift_le (a : LimitState B X) (h : s ≤ 0) : shift a s ≤ a := by
  simpa using shift_mono_right a h

end LimitState

end OAI.NumberTheory.Transcendence.Schanuel.Growth
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.Morphisms
section

/-!
# Morphisms of limit states

A map of label sets induces a relation between limit states when its normalized
defect vanishes. The quasi-additivity of the map gives the composition law.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.Analysis.Scale

open OAI.NumberTheory.Transcendence.Schanuel
open Filter
open scoped Alphabet unitInterval

variable {ι : Type*} {s : Scale ι}

theorem Thin.eval_shannon {X Y : ι → Type} [∀ i, Alphabet (X i)] {f : ∀ i, X i → Y i}
    (h : s.Thin f) : s.eval (fun i => shannon (f i)) = 0 := by
  apply le_antisymm
  · rw [← h.eval]
    exact s.eval_mono (Eventually.of_forall fun _ => shannon_le_range ..)
  · exact s.eval_nonneg (Eventually.of_forall fun _ => shannon_nonneg ..)

namespace QuasiAdditive

variable {X : ι → Type*} {Y : ι → Type*} {Z : ι → Type*} {W : ι → Type*}
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (W i)]

theorem addEquiv (e : ∀ i, X i ≃+ Y i) : s.QuasiAdditive (fun i x => e i x) :=
  .of_additive fun i => (e i).map_add

theorem addHom (f : ∀ i, X i →+ Y i) : s.QuasiAdditive (fun i x => f i x) :=
  .of_additive fun i => (f i).map_add

theorem fst : s.QuasiAdditive (fun i (p : X i × Y i) => p.1) := .of_additive fun _ _ _ => rfl

theorem snd : s.QuasiAdditive (fun i (p : X i × Y i) => p.2) := .of_additive fun _ _ _ => rfl

theorem inl : s.QuasiAdditive (fun i (x : X i) => (x, (0:Y i))) := id.pair .zero

theorem inr : s.QuasiAdditive (fun i (y : Y i) => ((0:X i), y)) := zero.pair .id

theorem row {f : ∀ i, X i → Z i} {g : ∀ i, Y i → Z i}
    (hf : s.QuasiAdditive f) (hg : s.QuasiAdditive g) :
    s.QuasiAdditive (fun i (p : X i × Y i) => f i p.1 + g i p.2) :=
  (hf.comp .fst).add (hg.comp .snd)

theorem prod {f : ∀ i, X i → Z i} {g : ∀ i, Y i → W i}
    (hf : s.QuasiAdditive f) (hg : s.QuasiAdditive g) :
    s.QuasiAdditive (fun i => Prod.map (f i) (g i)) :=
  (hf.comp .fst).pair (hg.comp .snd)

end QuasiAdditive
end OAI.Analysis.Scale

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter
open scoped Alphabet unitInterval

namespace StateFamily

variable {ι : Type*} {B : ScaledFamily ι} {X Y Z : ι → Type}

variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (Z i)]

theorem defect_zero (x : StateFamily B X) (z : StateFamily B Z) :
    defect (fun _ _ => 0) x z = 0 := by
  simp [defect, StateSpace.defect_zero]

theorem defect_row (f : ∀ i, X i → Z i) (g : ∀ i, Y i → Z i)
    (x : StateFamily B X) (y : StateFamily B Y) (z : StateFamily B Z) :
    defect (fun i (p : X i × Y i) => f i p.1 + g i p.2) (pack x y) z ≤
      defect f x z + defect g y z := by
  simp only [defect, ← Scale.eval_add]
  exact B.eval_mono (Eventually.of_forall fun _ => StateSpace.defect_row ..)

theorem defect_pack_snd (g : ∀ i, Y i → Z i)
    (x : StateFamily B X) (y : StateFamily B Y) (z : StateFamily B Z) :
    defect (fun i (p : X i × Y i) => g i p.2) (pack x y) z = defect g y z := by
  simp only [defect, pack]
  refine B.eval_congr (Eventually.of_forall fun i => ?_)
  rw [← Circuit.run_swap, StateSpace.defect_run]
  exact StateSpace.defect_pack_src (g i) (y i) (x i) (z i)

theorem defect_add (f g : ∀ i, X i → Z i) (x : StateFamily B X) {z : StateFamily B Z}
    (hz : D z z = 0) :
    defect (fun i p => f i p + g i p) x z ≤ defect f x z + defect g x z := by
  nth_rw 1 [← add_zero (defect f x z + defect g x z), ← hz]
  simp only [D, defect, ← Scale.eval_add]
  exact B.eval_mono (Eventually.of_forall fun _ => StateSpace.defect_add ..)

variable [∀ i, AddCommGroup (Y i)]

theorem defect_col (f : ∀ i, X i → Y i) (g : ∀ i, X i → Z i)
    (x : StateFamily B X) (y : StateFamily B Y) (z : StateFamily B Z) :
    defect (fun i p => (f i p, g i p)) x (pack y z) ≤ defect f x y + defect g x z := by
  simp only [defect, ← Scale.eval_add]
  exact B.eval_mono (Eventually.of_forall fun _ => StateSpace.defect_col ..)

variable [∀ i, AddCommGroup (X i)]

variable {x : StateFamily B X} {y : StateFamily B Y} {z : StateFamily B Z}

private theorem defect_le_near {f g : ∀ i, X i → Y i} (h : B.Near f g)
    (hx : x.Bounded) (hy : y.Bounded) :
    defect f x y ≤ defect g x y := by
  let := x.alphabet
  obtain ⟨l, u, hx, hy⟩ := hx.pair hy
  have r : defect f x y ≤ defect g x y +
      B.eval (fun i => (8 * (u-l)) * shannon (fun p => f i p - g i p)) := by
    simp only [defect, ← Scale.eval_add]
    exact B.eval_mono ((hx.and hy).mono fun _ hc =>
      StateSpace.defect_le_perturb _ _ hc.1.lower hc.2.upper hc.1.ordered)
  rwa [Scale.eval_const_mul, h.thin_sub.eval_shannon, mul_zero, add_zero] at r

theorem defect_near {f g : ∀ i, X i → Y i} (h : B.Near f g)
    (hx : x.Bounded) (hy : y.Bounded) :
    defect f x y = defect g x y :=
  le_antisymm (defect_le_near h hx hy) (defect_le_near h.symm hx hy)

/-- StateFamily defect composition. QuasiAdditive-additivity required only on second map. -/
theorem defect_comp (f : ∀ i, X i → Y i) {g : ∀ i, Y i → Z i} (hg : B.QuasiAdditive g)
    (hx : x.Bounded) (hy : y.Bounded) (hz : z.Bounded) :
    defect (fun i p => g i (f i p)) x z ≤ defect f x y + defect g y z := by
  let err (i : _) (p : X i × Y i) := g i (f i p.1) + g i (p.2 - f i p.1)
  have hn : B.Near err (fun i p => g i p.2) :=
    (hg.map_add (fun i (p : X i × Y i) => f i p.1)
      (fun i p => p.2 - f i p.1)).symm.congr_right (by simp)
  rw [← defect_pack_snd g x y z, ← defect_near hn (hx.pack hy) hz]
  simp only [defect, ← Scale.eval_add]
  exact B.eval_mono (Eventually.of_forall fun i =>
    StateSpace.defect_triangle (f i) (g i) (fun p => g i (f i p)) (x i) (y i) (z i))

variable {x' : StateFamily B X} {y' : StateFamily B Y} {f : ∀ i, X i → Y i}

private theorem defect_le_equivalent (hf : B.QuasiAdditive f)
    (hx : x.Equivalent x') (hy : y.Equivalent y')
    (bx : x.Bounded) (bx' : x'.Bounded) (by1 : y.Bounded) (by2 : y'.Bounded) :
    defect f x y ≤ defect f x' y' := by
  have h₁ := defect_comp (fun _ => id) hf bx bx' by1
  have h₂ := defect_comp f (g := fun _ => id) .id bx' by2 by1
  rw [← D, hx.ge, zero_add] at h₁
  rw [← D, hy.le, add_zero] at h₂
  exact h₁.trans h₂

theorem defect_equivalent (hf : B.QuasiAdditive f)
    (hx : x.Equivalent x') (hy : y.Equivalent y')
    (bx : x.Bounded) (bx' : x'.Bounded) (by1 : y.Bounded) (by2 : y'.Bounded) :
    defect f x y = defect f x' y' :=
  le_antisymm (defect_le_equivalent hf hx hy bx bx' by1 by2)
    (defect_le_equivalent hf hx.symm hy.symm bx' bx by2 by1)

theorem Admissible.of_equivalent (hx : x.Admissible) (bx' : x'.Bounded) (h : x'.Equivalent x) : x'.Admissible :=
  ⟨bx', (h.trans h.symm).le,
    (defect_equivalent Scale.QuasiAdditive.id.neg h h bx' hx.bounded bx' hx.bounded).trans hx.self_neg⟩

variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]

theorem Represents.defect_eq {a : LimitState B X} {b : LimitState B Y} (hx : x.Represents a) (hy : y.Represents b)
    (hf : B.QuasiAdditive f) :
    defect f x y = LimitState.defect f a b :=
  (defect_equivalent hf (hx.equivalent a.represents) (hy.equivalent b.represents) hx.live.bounded a.live_rep.bounded
    hy.live.bounded b.live_rep.bounded).trans (LimitState.defect_rep ..)

theorem Represents.of_equivalent {a : LimitState B X} (hx : x.Represents a) (bx' : x'.Bounded) (h : x'.Equivalent x) :
    x'.Represents a :=
  hx.congr (hx.live.of_equivalent bx' h) h

end StateFamily

namespace LimitState

variable {ι : Type*} {B : ScaledFamily ι} {X Y Z W : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (W i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [∀ i, Alphabet (Z i)] [∀ i, Alphabet (W i)]

variable {f : ∀ i, X i → Y i}

structure Map (f : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) : Prop where
  quasi : B.QuasiAdditive f
  vanishes : defect f a b = 0

theorem defect_near {g : ∀ i, X i → Y i} (h : B.Near f g) (a : LimitState B X) (b : LimitState B Y) :
    defect f a b = defect g a b := by
  rw [← defect_rep, ← defect_rep]
  exact StateFamily.defect_near h a.live_rep.bounded b.live_rep.bounded

theorem defect_zero (a : LimitState B X) (b : LimitState B Y) : defect (fun _ _ => 0) a b = 0 := by
  rw [← defect_rep, StateFamily.defect_zero]

theorem defect_comp (f : ∀ i, X i → Y i) {g : ∀ i, Y i → Z i} (hg : B.QuasiAdditive g)
    (a : LimitState B X) (b : LimitState B Y) (c : LimitState B Z) :
    defect (fun i p => g i (f i p)) a c ≤ defect f a b + defect g b c := by
  simp only [← defect_rep]
  exact StateFamily.defect_comp _ hg a.live_rep.bounded b.live_rep.bounded c.live_rep.bounded

theorem defect_add (f g : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) :
    defect (fun i p => f i p + g i p) a b ≤ defect f a b + defect g a b := by
  simp only [← defect_rep]
  exact StateFamily.defect_add f g a.rep b.live_rep.D_self

theorem defect_row {f : ∀ i, X i → Z i} {g : ∀ i, Y i → Z i}
    (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g) (a : LimitState B X) (b : LimitState B Y) (c : LimitState B Z) :
    defect (fun i (p : X i × Y i) => f i p.1 + g i p.2) (pack a b) c ≤
      defect f a c + defect g b c := by
  rw [← (a.represents.pack b.represents).defect_eq c.represents (hf.row hg), ← defect_rep, ← defect_rep]
  exact StateFamily.defect_row ..

theorem defect_col {g : ∀ i, X i → Z i}
    (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g) (a : LimitState B X) (b : LimitState B Y) (c : LimitState B Z) :
    defect (fun i p => (f i p, g i p)) a (pack b c) ≤ defect f a b + defect g a c := by
  rw [← a.represents.defect_eq (b.represents.pack c.represents) (hf.pair hg), ← defect_rep, ← defect_rep]
  exact StateFamily.defect_col ..

theorem defect_pack {f : ∀ i, X i → Z i} {g : ∀ i, Y i → W i}
    (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g) (a : LimitState B X) (b : LimitState B Y)
    (c : LimitState B Z) (d : LimitState B W) :
    defect (fun i => Prod.map (f i) (g i)) (pack a b) (pack c d) =
      defect f a c + defect g b d := by
  rw [← (a.represents.pack b.represents).defect_eq (c.represents.pack d.represents) (hf.prod hg),
    ← defect_rep, ← defect_rep]
  exact StateFamily.defect_pack ..

theorem defect_shift (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) (s : ℝ) :
    defect f (shift a s) (shift b s) = defect f a b := by
  rw [← (a.represents.shift s).defect_eq (b.represents.shift s) hf, ← defect_rep]
  exact StateFamily.defect_shift ..

theorem defect_geo (hf : B.QuasiAdditive f) (a a' : LimitState B X) (b b' : LimitState B Y) (t : I) :
    defect f (geo a a' t) (geo b b' t) ≤
      (1 - algebraMap ℝ _ t) * defect f a b + algebraMap ℝ _ t * defect f a' b' := by
  rw [← (a.represents.geo a'.represents t).defect_eq (b.represents.geo b'.represents t) hf, ← defect_rep,
    ← defect_rep]
  exact StateFamily.defect_geo ..

variable {a a' : LimitState B X} {b b' : LimitState B Y} {c : LimitState B Z}

theorem map_iff (hf : B.QuasiAdditive f) : Map f a b ↔ defect f a b = 0 :=
  ⟨Map.vanishes, fun h => ⟨hf, h⟩⟩

theorem map_of_nonpos (hf : B.QuasiAdditive f) (h : defect f a b ≤ 0) : Map f a b :=
  ⟨hf, le_antisymm h (defect_nonneg ..)⟩

@[simp] theorem map_id_iff : Map (fun _ => id) a a' ↔ a' ≤ a := by
  exact map_iff .id

@[simp] theorem map_id_iff' : Map (fun _ p => p) a a' ↔ a' ≤ a := map_id_iff

theorem map_of_le (h : a' ≤ a) : Map (fun _ => id) a a' := map_id_iff.mpr h

theorem map_self (a : LimitState B X) : Map (fun _ => id) a a := map_of_le le_rfl

theorem le_of_map_id (h : Map (fun _ => id) a a') : a' ≤ a := map_id_iff.mp h

theorem Map.of_near {g : ∀ i, X i → Y i} (hf : Map f a b) (h : B.Near f g) : Map g a b :=
  ⟨h.quasi hf.quasi, (defect_near h a b).symm.trans hf.vanishes⟩

theorem map_near {g : ∀ i, X i → Y i} (h : B.Near f g) : Map f a b ↔ Map g a b :=
  ⟨fun hf => hf.of_near h, fun hg => hg.of_near h.symm⟩

theorem Map.congr_eventually {g : ∀ i, X i → Y i}
    (hf : Map f a b) (h : ∀ᶠ i in B.U, ∀ p, f i p = g i p) : Map g a b :=
  hf.of_near (.of_eventually h)

theorem Map.congr {g : ∀ i, X i → Y i} (hf : Map f a b)
    (h : ∀ i p, f i p = g i p) : Map g a b :=
  hf.of_near (.of_forall h)

theorem Map.defect_comp_le {g : ∀ i, Y i → Z i} (hf : Map f a b) (hg : B.QuasiAdditive g)
    (c : LimitState B Z) :
    defect (fun i p => g i (f i p)) a c ≤ defect g b c := by
  simpa only [hf.vanishes, zero_add] using defect_comp f hg a b c

theorem Map.defect_precomp_le {g : ∀ i, Y i → Z i} (hg : Map g b c)
    (f : ∀ i, X i → Y i) (a : LimitState B X) :
    defect (fun i p => g i (f i p)) a c ≤ defect f a b := by
  simpa only [hg.vanishes, add_zero] using defect_comp f hg.quasi a b c

theorem Map.comp {g : ∀ i, Y i → Z i} (hg : Map g b c) (hf : Map f a b) :
    Map (fun i p => g i (f i p)) a c :=
  map_of_nonpos (hg.quasi.comp hf.quasi) ((hg.defect_precomp_le f a).trans_eq hf.vanishes)

theorem Map.mono_left (hf : Map f a b) (ha : a ≤ a') : Map f a' b :=
  hf.comp (map_of_le ha)

theorem Map.anti_right (hf : Map f a b) (hb : b' ≤ b) : Map f a b' :=
  (map_of_le hb).comp hf

theorem Map.weaken (hf : Map f a b) (ha : a ≤ a') (hb : b' ≤ b) : Map f a' b' :=
  (hf.mono_left ha).anti_right hb

@[simp] theorem Map.zero (a : LimitState B X) (b : LimitState B Y) : Map (fun _ _ => 0) a b :=
  ⟨.zero, defect_zero ..⟩

theorem map_thin (hf : B.Thin f) (a : LimitState B X) (b : LimitState B Y) : Map f a b :=
  (Map.zero a b).of_near (Scale.Thin.zero.near hf)

theorem map_neg_self (a : LimitState B X) : Map (fun _ p => -p) a a :=
  ⟨Scale.QuasiAdditive.id.neg, by rw [← defect_rep]; exact a.live_rep.self_neg⟩

private theorem defect_neg_le (f : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) :
    defect (fun i p => -f i p) a b ≤ defect f a b :=
  (map_neg_self b).defect_precomp_le f a

@[simp] theorem defect_neg (f : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) :
    defect (fun i p => -f i p) a b = defect f a b :=
  le_antisymm (defect_neg_le ..) (by simpa using defect_neg_le (fun i p => -f i p) a b)

theorem Map.neg (hf : Map f a b) : Map (fun i p => -f i p) a b :=
  (map_neg_self b).comp hf

@[simp] theorem map_neg_iff : Map (fun i p => -f i p) a b ↔ Map f a b :=
  ⟨fun h => h.neg.congr fun _ _ => neg_neg _, Map.neg⟩

theorem Map.add {g : ∀ i, X i → Y i} (hf : Map f a b) (hg : Map g a b) :
    Map (fun i p => f i p + g i p) a b :=
  map_of_nonpos (hf.quasi.add hg.quasi)
    (by simpa [hf.vanishes, hg.vanishes] using defect_add f g a b)

theorem Map.sub {g : ∀ i, X i → Y i} (hf : Map f a b) (hg : Map g a b) :
    Map (fun i p => f i p - g i p) a b := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Map.row {f : ∀ i, X i → Z i} {g : ∀ i, Y i → Z i}
    (hf : Map f a c) (hg : Map g b c) :
    Map (fun i (p : X i × Y i) => f i p.1 + g i p.2) (pack a b) c :=
  map_of_nonpos (hf.quasi.row hg.quasi)
    (by simpa [hf.vanishes, hg.vanishes] using defect_row hf.quasi hg.quasi a b c)

theorem Map.pair {g : ∀ i, X i → Z i}
    (hf : Map f a b) (hg : Map g a c) :
    Map (fun i p => (f i p, g i p)) a (pack b c) :=
  map_of_nonpos (hf.quasi.pair hg.quasi)
    (by simpa [hf.vanishes, hg.vanishes] using defect_col hf.quasi hg.quasi a b c)

theorem map_inl (a : LimitState B X) (b : LimitState B Y) :
    Map (fun _ x => (x, 0)) a (pack a b) :=
  (map_self a).pair (Map.zero ..)

theorem map_inr (a : LimitState B X) (b : LimitState B Y) :
    Map (fun _ y => (0, y)) b (pack a b) :=
  (Map.zero ..).pair (map_self b)

theorem map_fst (a : LimitState B X) (b : LimitState B Y) :
    Map (fun _ => Prod.fst) (pack a b) a :=
  ((map_self a).row (Map.zero b a)).congr fun _ _ => add_zero _

theorem map_snd (a : LimitState B X) (b : LimitState B Y) :
    Map (fun _ => Prod.snd) (pack a b) b :=
  ((Map.zero a b).row (map_self b)).congr fun _ _ => zero_add _

theorem map_row_iff {f : ∀ i, X i → Z i} {g : ∀ i, Y i → Z i} :
    Map (fun i (p : X i × Y i) => f i p.1 + g i p.2) (pack a b) c ↔
      Map f a c ∧ Map g b c :=
  ⟨fun h =>
    ⟨((h.comp (map_inl a b)).sub (map_thin (.const fun i => g i 0) a c)).congr
        fun _ _ => add_sub_cancel_right ..,
      ((h.comp (map_inr a b)).sub (map_thin (.const fun i => f i 0) b c)).congr
        fun _ _ => add_sub_cancel_left ..⟩,
    fun ⟨hf, hg⟩ => hf.row hg⟩

theorem map_from_pack {h : ∀ i, X i × Y i → Z i} (hh : B.QuasiAdditive h) :
    Map h (pack a b) c ↔ Map (fun i x => h i (x, 0)) a c ∧ Map (fun i y => h i (0, y)) b c := by
  rw [← map_row_iff]
  have := hh.map_add (fun i (p : X i × Y i) => (p.1, 0)) (fun _ p => (0, p.2))
  simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta] at this
  exact map_near this

theorem map_to_pack {h : ∀ i, X i → Y i × Z i} :
    Map h a (pack b c) ↔ Map (fun i x => (h i x).1) a b ∧ Map (fun i x => (h i x).2) a c :=
  ⟨fun hh => ⟨(map_fst b c).comp hh, (map_snd b c).comp hh⟩, fun hh => hh.1.pair hh.2⟩

theorem Map.prod {g : ∀ i, Z i → W i} {d : LimitState B W}
    (hf : Map f a b) (hg : Map g c d) :
    Map (fun i => Prod.map (f i) (g i)) (pack a c) (pack b d) :=
  (hf.comp (map_fst a c)).pair (hg.comp (map_snd a c))

theorem map_prod_iff {g : ∀ i, Z i → W i} {d : LimitState B W} :
    Map (fun i => Prod.map (f i) (g i)) (pack a c) (pack b d) ↔
      Map f a b ∧ Map g c d :=
  ⟨fun h => ⟨(map_to_pack.mp h).1.comp (map_inl a c),
              (map_to_pack.mp h).2.comp (map_inr a c)⟩,
    fun h => h.1.prod h.2⟩

theorem Map.shift (hf : Map f a b) (s : ℝ) : Map f (shift a s) (shift b s) :=
  ⟨hf.quasi, (defect_shift hf.quasi a b s).trans hf.vanishes⟩

@[simp] theorem map_shift_iff {s : ℝ} : Map f (shift a s) (shift b s) ↔ Map f a b :=
  ⟨fun h => by simpa using h.shift (-s), fun h => h.shift s⟩

theorem Map.geo (hf : Map f a b) (hf' : Map f a' b') (t : I) :
    Map f (geo a a' t) (geo b b' t) :=
  map_of_nonpos hf.quasi
    (by simpa [hf.vanishes, hf'.vanishes] using defect_geo hf.quasi a a' b b' t)

theorem map_anchor (hf : B.QuasiAdditive f) (t : ℝ) :
    Map f (anchor B X t) (anchor B Y t) := by
  refine ⟨hf, ?_⟩
  rw [← (StateFamily.represents_anchor B X t).defect_eq (StateFamily.represents_anchor B Y t) hf]
  exact StateFamily.defect_eq_zero_of_caps f (StateFamily.caps_anchor B X le_rfl le_rfl).lower
    (StateFamily.caps_anchor B Y le_rfl le_rfl).upper

theorem map_of_bounds (hf : B.QuasiAdditive f) {t : ℝ} (ha : anchor B X t ≤ a)
    (hb : b ≤ anchor B Y t) :
    Map f a b :=
  (map_anchor hf t).weaken ha hb

end LimitState

end OAI.NumberTheory.Transcendence.Schanuel.Growth
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.LengthTransfer.Radial
section

/-!
# Radial displacement in the limit

The errors from approximate self-maps vanish in the limit, giving a bound on the
difference of radial distances.
-/

section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Circuit
open scoped Topology

variable [StateSpace.Facts] {ι : Type*} {B : ScaledFamily ι} {X Y : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]

namespace Growth

lemma StateFamily.eval_displacement_sq {x : StateFamily B X} {y : StateFamily B Y}
    {f : ∀ i, X i → Y i} (h : defect f x y = 0)
    (hx : x.Bounded) (hy : y.Bounded) :
    B.eval (fun i => StateSpace.displacement (f i) (x i) (y i) ^ 2) = 0 := by
  obtain ⟨l, u, xlu, ylu⟩ := hx.pair hy
  apply le_antisymm _ (B.eval_nonneg (Eventually.of_forall fun _ => sq_nonneg _))
  calc
    _ ≤ B.eval (fun i => 2 * (u-l) * StateSpace.defect (f i) (x i) (y i)) :=
      B.eval_mono ((xlu.and ylu).mono fun _ ⟨hx, hy⟩ =>
        StateSpace.displacement_sq_le _ hx.lower hy.upper hx.ordered)
    _ = 0 := by rw [Scale.eval_const_mul, ← StateFamily.defect, h, mul_zero]

lemma LimitState.Map.tendsto_displacement [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
    {x : StateFamily B X} {y : StateFamily B Y} {f : ∀ i, X i → Y i}
    {a : LimitState B X} {b : LimitState B Y}
    (h : Map f a b) (hx : x.Represents a) (hy : y.Represents b) :
    Tendsto (fun i => √(B.weight i) * StateSpace.displacement (f i) (x i) (y i)) B.U (𝓝 0) := by
  have hd := StateFamily.eval_displacement_sq ((hx.defect_eq hy h.quasi).trans h.vanishes)
    hx.live.bounded hy.live.bounded
  have ts := (B.eval_eq_zero_iff.mp hd).sqrt
  simp only [StateSpace.displacement, Real.sqrt_mul (B.nonneg _),
    Real.sqrt_sq dist_nonneg, Real.sqrt_zero] at ts
  exact ts

end Growth

namespace LengthTransfer

variable [∀ i, Alphabet (X i)] {x y : StateFamily B X} {a b : LimitState B X}
  {M : ∀ i, (X i × X i) ≃+ (X i × X i)} {a₁ a₂ b₁ b₂ : ∀ i, X i → X i}
  {r : ι → ℝ} {u v d s : ℝ}

lemma radial_bound
    (hx : x.Represents a)
    (hy : y.Represents b)
    (h : ∀ᶠ i in B.U,
      TangentBound ((B.arena i).anchor (X i × X i) s) ((Wiring.pack (x i) (y i))) (M i).toEquiv (r i))
    (h₁ : ∀ i z, M i (a₁ i z, 0) + (b₁ i z, 0) = (0, z))
    (h₂ : ∀ i z, M i (0, a₂ i z) + (0, b₂ i z) = (z, 0))
    (ha₁ : LimitState.Map a₁ a a)
    (hb₁ : LimitState.Map b₁ a a)
    (ha₂ : LimitState.Map a₂ b b)
    (hb₂ : LimitState.Map b₂ b b)
    (hu : Tendsto (fun i => √(B.weight i) * dist ((B.arena i).anchor _ s) (x i)) B.U (𝓝 u))
    (hv : Tendsto (fun i => √(B.weight i) * dist ((B.arena i).anchor _ s) (y i)) B.U (𝓝 v))
    (hd : Tendsto (fun i => √(B.weight i) * r i) B.U (𝓝 d)) :
    |u - v| ≤ 6 * d := by
  have lhs := (hu.sub hv).abs
  have err₁ := (ha₁.tendsto_displacement hx hx).add (hb₁.tendsto_displacement hx hx)
  have err₂ := (ha₂.tendsto_displacement hy hy).add (hb₂.tendsto_displacement hy hy)
  have rhs := ((hd.const_mul 6).add (err₁.const_mul 2)).add err₂
  simp only [add_zero, mul_zero] at rhs
  apply le_of_tendsto_of_tendsto lhs rhs
  filter_upwards [h] with i hi
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  linear_combination √(B.weight i) * hi.le (h₁ i) (h₂ i)

end LengthTransfer

end OAI.NumberTheory.Transcendence.Schanuel

end
end
