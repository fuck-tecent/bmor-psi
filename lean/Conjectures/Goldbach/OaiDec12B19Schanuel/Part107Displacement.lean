import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Module
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part019Siegel
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part086UniformLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part087Support
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part092AxialTests
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part099SwitchBound

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.Comparison
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Apartment

open CAT
open scoped unitInterval

variable {X : Type*} [MetricSpace X] [Space X]

variable {A B : Type*} [AddCommGroup A] [Module ℝ A]
  [AddCommGroup B] [Module ℝ B]

def blend (a b : A) (t : I) : A :=
  (1 - (t:ℝ)) • a + (t:ℝ) • b

@[simp] lemma blend_fst (x y : A × B) (t : I) :
    (blend x y t).1 = blend x.1 y.1 t := rfl

@[simp] lemma blend_snd (x y : A × B) (t : I) :
    (blend x y t).2 = blend x.2 y.2 t := rfl

@[simp] lemma blend_pair (x₁ x₂ : A) (y₁ y₂ : B) (t : I) :
    blend (x₁, y₁) (x₂, y₂) t = (blend x₁ x₂ t, blend y₁ y₂ t) := rfl

@[simp] lemma blend_same (a : A) (t : I) :
    blend a a t = a := by
  unfold blend; module

lemma blend_rev (a b : A) (t : I) :
    blend b a (σ t) = blend a b t := by
  rw [blend, blend, unitInterval.coe_symm_eq]
  module

def mirror (a b : A) : A := b + (b-a)

lemma blend_mirror (a b : A) :
    blend a (mirror a b) halfTime = b := by
  rw [blend, mirror, coe_halfTime]
  module

/-- A squared distance model satisfying Euclidean comparison equality.
We don't need positivity here. -/
structure Form (A : Type*) [AddCommGroup A] [Module ℝ A] where
  d : A → A → ℝ
  symm (x y : A) : d x y = d y x
  self (x : A) : d x x = 0
  chord (a b : A) (t : I) (x : A) : d x (blend a b t) =
    (1-t) * d x a + t * d x b - (1-t) * (t:ℝ) * d a b

def Form.line (s : ℝ) : Form ℝ where
  d x y := s * (x-y)^2
  symm _ _ := by ring
  self _ := by ring
  chord _ _ _ _ := by simp only [blend, smul_eq_mul]; ring

def Form.add (q : Form A) (r : Form B) : Form (A × B) where
  d x y := q.d x.1 y.1 + r.d x.2 y.2
  symm _ _ := by rw [q.symm, r.symm]
  self _ := by rw [q.self, r.self, add_zero]
  chord _ _ _ _ := by
    rw [blend_fst, blend_snd, q.chord, r.chord]
    ring

lemma Form.left (q : Form A) (a b : A) (t : I) :
    q.d a (blend a b t) = (t:ℝ)^2 * q.d a b := by
  rw [q.chord, q.self]; ring

lemma Form.right (q : Form A) (a b : A) (t : I) :
    q.d b (blend a b t) = (1-t)^2 * q.d a b := by
  rw [q.chord, q.self, q.symm b a]; ring

variable {S : Set A} {q : Form A} {f : A → X} {a b : A}

/-- The map contracts relative to the cost. -/
def Cheap (S : Set A) (q : Form A) (f : A → X) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → dist (f x) (f y) ^ 2 ≤ q.d x y

def Exact (q : Form A) (f : A → X) (x y : A) : Prop :=
  dist (f x) (f y) ^ 2 = q.d x y

omit [Space X] in
lemma Exact.symm (h : Exact q f a b) : Exact q f b a := by
  rw [Exact, dist_comm, q.symm]; exact h

lemma Cheap.chord (h : Cheap S q f) (ha : a ∈ S) (hb : b ∈ S)
    (e : Exact q f a b) (t : I) (ht : blend a b t ∈ S) :
    f (blend a b t) = chord (f a) (f b) t := by
  apply eq_chord
  · apply le_of_sq_le_sq _ (mul_nonneg t.2.1 dist_nonneg)
    rw [mul_pow, e, ← q.left, dist_comm]
    exact h ha ht
  · apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr t.2.2) dist_nonneg)
    rw [mul_pow, e, ← q.right, dist_comm]
    exact h hb ht

/-- One end; reverse the segment to get the other as well. -/
lemma Cheap.back (h : Cheap S q f) (ha : a ∈ S) (hb : b ∈ S)
    (e : Exact q f a b) {z : A} (hz : z ∈ S)
    (t : I) (h1 : (t:ℝ) < 1)
    (ht : blend a b t ∈ S)
    (hm : Exact q f z (blend a b t)) :
    Exact q f z a := by
  have g := cn (f a) (f b) t (f z)
  rw [← h.chord ha hb e t ht, e, hm, q.chord] at g
  refine le_antisymm (h hz ha) ?_
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h1)
  linarith only [g, mul_le_mul_of_nonneg_left (h hz hb) t.2.1]

lemma axes {r : Form B} {f : A × B → X}
    (h : Cheap Set.univ (q.add r) f)
    (hA : ∀ a b c, dist (f (a,c)) (f (b,c)) ^ 2 = q.d a b)
    (hB : ∀ a c d, dist (f (a,c)) (f (a,d)) ^ 2 = r.d c d)
    (x y : A × B) :
    Exact (q.add r) f x y := by
  rcases x with ⟨a,c⟩
  rcases y with ⟨b,d⟩
  refine h.back trivial (b := (mirror b a, d)) trivial ?_
    trivial halfTime (by rw [coe_halfTime]; norm_num) trivial ?_
  · simp [Exact, Form.add, hA, r.self]
  · simp [Exact, Form.add, blend_mirror, hB, q.self]

/-! ## Wall argument -/

section Wall

variable {side : A → ℝ}

structure Chambers (S : Set A) (q : Form A) (f : A → X) (side : A → ℝ) : Prop where
  west ⦃x y : A⦄ : x ∈ S → y ∈ S → side x ≤ 0 → side y ≤ 0 → Exact q f x y
  east ⦃x y : A⦄ : x ∈ S → y ∈ S → 0 ≤ side x → 0 ≤ side y → Exact q f x y
  cut ⦃x y : A⦄ : x ∈ S → y ∈ S → side x < 0 → 0 < side y →
    ∃ t : I, 0 < (t:ℝ) ∧ (t:ℝ) < 1 ∧ blend x y t ∈ S ∧ side (blend x y t) = 0

omit [Space X] in
lemma Chambers.complete (c : Chambers S q f side)
    (h : ∀ a b, a ∈ S → b ∈ S → side a < 0 → 0 < side b → Exact q f a b)
    (ha : a ∈ S) (hb : b ∈ S) :
    Exact q f a b := by
  by_cases w : side a ≤ 0 ∧ side b ≤ 0
  · exact c.west ha hb w.1 w.2
  by_cases e : 0 ≤ side a ∧ 0 ≤ side b
  · exact c.east ha hb e.1 e.2
  rcases not_and_or.mp w with lt|lt
  · have la := lt_of_not_ge lt
    exact (h _ _ hb ha (lt_of_not_ge fun hb => e ⟨la.le, hb⟩) la).symm
  · have lb := lt_of_not_ge lt
    exact h _ _ ha hb (lt_of_not_ge fun ha => e ⟨ha, lb.le⟩) lb

/-- Cold case: straightness extends chamber metrics across the wall. -/
lemma Chambers.straight (c : Chambers S q f side)
    (h : ∀ a b, a ∈ S → b ∈ S → side a < 0 → 0 < side b →
      ∀ t : I, f (blend a b t) = chord (f a) (f b) t)
    (ha : a ∈ S) (hb : b ∈ S) :
    Exact q f a b := by
  refine c.complete ?_ ha hb
  intro x y hx hy lx ly
  obtain ⟨t, h0, -, ht, w⟩ := c.cut hx hy lx ly
  have e := c.west hx ht lx.le w.le
  rw [Exact, h x y hx hy lx ly t, dist_comm, dist_chord_left,
      mul_pow, q.left] at e
  exact mul_left_cancel₀ (pow_ne_zero 2 h0.ne') e

/-- Warm case: contraction, chamber metrics and one transverse test. -/
lemma Chambers.propagate (c : Chambers S q f side)
    (h : Cheap S q f) {w e : A} (hw : w ∈ S) (he : e ∈ S)
    (lw : side w < 0) (le : 0 < side e) (test : Exact q f w e)
    (ha : a ∈ S) (hb : b ∈ S) :
    Exact q f a b := by
  refine c.complete ?_ ha hb
  intro x y hx hy lx ly
  have hwy : Exact q f y w := by
    obtain ⟨t, -, h1, ht, eq⟩ := c.cut hw he lw le
    exact h.back hw he test hy t h1 ht (c.east hy ht ly.le eq.ge)
  obtain ⟨t, h0, -, ht, eq⟩ := c.cut hw hy lw ly
  rw [← blend_rev w y] at ht eq
  exact h.back hy hw hwy hx (σ t) (by rw [unitInterval.coe_symm_eq]; linarith)
    ht (c.west hx ht lx.le eq.le)

lemma secant {x y : ℝ} (hx : x < 0) (hy : 0 < y) :
    ∃ t : I, 0 < (t:ℝ) ∧ (t:ℝ) < 1 ∧ blend x y t = 0 := by
  have ha : 0 < y-x := by linarith
  have h0 : 0 < -x/(y-x) := div_pos (neg_pos.mpr hx) ha
  have h1 : -x/(y-x) < 1 := (div_lt_one ha).mpr (by linarith)
  refine ⟨⟨_, h0.le, h1.le⟩, h0, h1, ?_⟩
  change (1- -x/(y-x)) * x + -x/(y-x) * y = 0
  linear_combination div_mul_cancel₀ (-x) ha.ne'

end Wall

/-! ## Straightness -/

def Straight (f : A → X) : Prop :=
  ∀ (a b : A) (t : I), f (blend a b t) = chord (f a) (f b) t

lemma straight_of_exact (h : ∀ a b, Exact q f a b) :
    Straight f :=
  fun a b t => (show Cheap Set.univ q f from fun _ _ _ _ => le_of_eq (h ..)).chord
    trivial trivial (h a b) t trivial

private lemma Straight.step_le (h : Straight f) (x y a b : A)
    (e : y - x = b - a) : dist (f x) (f y) ≤ dist (f a) (f b) := by
  let c := mirror a b
  let d := mirror a x
  have hac : blend a c halfTime = b := blend_mirror ..
  have hda : blend d a halfTime = x := by
    simpa only [symm_halfTime] using (blend_rev a d halfTime).trans (blend_mirror ..)
  have hdc : blend d c halfTime = y := by
    calc
      _ = x + (b-a) := by dsimp [blend, d, c, mirror]; module
      _ = y := by rw [← e]; abel
  rw [← hda, ← hdc, h, h]
  apply (dist_chord_tip ..).trans
  apply le_of_eq
  calc
    _ = dist (chord (f a) (f c) halfTime) (f a) := (dist_chord_left ..).symm
    _ = dist (f a) (f b) := by rw [← h, hac, dist_comm]

lemma Straight.step (h : Straight f) (x y a b : A)
    (e : y - x = b - a) : dist (f x) (f y) = dist (f a) (f b) :=
  le_antisymm (h.step_le _ _ _ _ e) (h.step_le _ _ _ _ e.symm)

variable {Y : Type*} [MetricSpace Y] [Space Y]

lemma Straight.congr (h : Straight f) {g : A → Y}
    (d : ∀ a b, dist (g a) (g b) = dist (f a) (f b)) :
    Straight g := by
  intro a b t
  apply eq_chord
  · rw [d, h, d, dist_chord_left]
  · rw [d, h, d, dist_chord_right]

private lemma product_le (h : Straight f) {p : A × A → Y}
    (L : ∀ a b c, dist (p (a,c)) (p (b,c)) = dist (f a) (f b))
    (R : ∀ a b c, dist (p (a,b)) (p (a,c)) = dist (f b) (f c))
    (x y : A × A) (t : I) :
    dist (p (blend x y t)) (p x) ≤ t * dist (p x) (p y) := by
  have l a b c := h.congr (g := fun x => p (x,c)) (fun _ _ => L ..) a b t
  have r a b c := h.congr (g := fun x => p (a,x)) (fun _ _ => R ..) b c t
  dsimp only at l r
  rcases x with ⟨a,c⟩
  rcases y with ⟨b,d⟩
  rw [blend_pair, l, dist_comm]
  refine le_of_sq_le_sq ((cn ..).trans ?_) (mul_nonneg t.2.1 dist_nonneg)
  rw [R, L, dist_comm (f c), h, dist_chord_left, r]
  have g := cn (p (b,c)) (p (b,d)) t (p (a,c))
  rw [L, R] at g
  have ht : 0 ≤ (t:ℝ) := t.2.1
  linear_combination (t:ℝ) * g

lemma Straight.product (h : Straight f) {p : A × A → Y}
    (L : ∀ a b c, dist (p (a,c)) (p (b,c)) = dist (f a) (f b))
    (R : ∀ a b c, dist (p (a,b)) (p (a,c)) = dist (f b) (f c)) :
    Straight p := by
  intro x y t
  refine eq_chord (product_le h L R x y t) ?_
  rw [dist_comm (p x)]
  simpa only [blend_rev, unitInterval.coe_symm_eq] using product_le h L R y x (σ t)

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Apartment

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.Wall
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Apartment

open CAT
open scoped unitInterval

abbrev Duo := ℝ × ℝ
abbrev Four := Duo × Duo

def domain : Set Four := {x | x.1.1 ≤ x.2.1}

lemma blend_mem {x y : Four} (hx : x ∈ domain) (hy : y ∈ domain) (t : I) :
    blend x y t ∈ domain := add_le_add

    (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr t.2.2))
    (mul_le_mul_of_nonneg_left hy t.2.1)

def turn (x : Four) : Four :=
  ((x.1.1, x.2.2), (x.2.1, x.1.2))

def side (x : Four) : ℝ := x.1.2 - x.2.2

lemma side_blend (x y : Four) (t : I) :
    side (blend x y t) = blend (side x) (side y) t := by
  simp only [side, blend_fst, blend_snd]
  simp only [blend, smul_eq_mul]
  ring

structure Tent (X Y : Type*) where
  rate : ℝ
  single : Duo → X
  pair : Four → Y
  roof : Four → Y

namespace Tent

variable {X Y : Type*}

def area (T : Tent X Y) : Form Duo :=
  (Form.line (T.rate/2)).add (Form.line (T.rate/2))

def volume (T : Tent X Y) : Form Four :=
  T.area.add T.area

lemma area_d (T : Tent X Y) (x y : Duo) :
    T.area.d x y = T.rate/2 * (x.1-y.1)^2 + T.rate/2 * (x.2-y.2)^2 :=
  rfl

lemma volume_d (T : Tent X Y) (x y : Four) :
    T.volume.d x y = T.area.d x.1 y.1 + T.area.d x.2 y.2 :=
  rfl

lemma volume_turn (T : Tent X Y) (x y : Four) :
    T.volume.d (turn x) (turn y) = T.volume.d x y := by
  simp only [volume_d, area_d, turn]
  ring

variable [MetricSpace X] [MetricSpace Y]

structure Base (T : Tent X Y) : Prop where
  reversal (a b c d : ℝ) :
    dist (T.single (b,a)) (T.single (d,c)) =
      dist (T.single (a,b)) (T.single (c,d))
  left (a b c : Duo) :
    dist (T.pair (a,c)) (T.pair (b,c)) = dist (T.single a) (T.single b)
  right (a b c : Duo) :
    dist (T.pair (a,b)) (T.pair (a,c)) = dist (T.single b) (T.single c)
  west ⦃x : Four⦄ :
    x ∈ domain → x.1.2 ≤ x.2.2 → T.roof x = T.pair x
  east ⦃x y : Four⦄ :
    x ∈ domain → y ∈ domain → x.2.2 ≤ x.1.2 → y.2.2 ≤ y.1.2 →
    dist (T.roof x) (T.roof y) = dist (T.pair (turn x)) (T.pair (turn y))

structure Full (T : Tent X Y) : Prop where
  single : ∀ x y, Exact T.area T.single x y
  pair : ∀ x y, Exact T.volume T.pair x y
  roof ⦃x y : Four⦄ :
    x ∈ domain → y ∈ domain → Exact T.volume T.roof x y

def Ortho (T : Tent X Y) : Prop :=
  ∀ x y, dist (T.pair x) (T.pair y) ^ 2 =
    dist (T.single x.1) (T.single y.1) ^ 2 +
    dist (T.single x.2) (T.single y.2) ^ 2

variable {T : Tent X Y}

def probe : Four := ((0,0),(0,1))

structure Warm (T : Tent X Y) : Prop where
  single : Cheap Set.univ T.area T.single
  pair : Cheap Set.univ T.volume T.pair
  roof : Cheap domain T.volume T.roof
  top (a b c : ℝ) :
    dist (T.single (a,b)) (T.single (a,c)) ^ 2 = T.rate/2 * (b-c)^2
  test :
    dist (T.roof probe) (T.roof (turn probe)) =
    dist (T.pair probe) (T.pair (turn probe))

lemma Base.chambers (b : T.Base) (h : ∀ x y, Exact T.volume T.pair x y) :
    Chambers domain T.volume T.roof side where
  west _ _ hx hy sx sy := by
    rw [Exact, b.west hx (sub_nonpos.mp sx), b.west hy (sub_nonpos.mp sy)]
    exact h _ _
  east _ _ hx hy sx sy := by
    rw [Exact, b.east hx hy (sub_nonneg.mp sx) (sub_nonneg.mp sy), h, volume_turn]
  cut _ _ hx hy sx sy := by
    obtain ⟨t, h0, h1, ht⟩ := secant sx sy
    exact ⟨t, h0, h1, blend_mem hx hy t, by rwa [side_blend]⟩

variable [Space X] [Space Y]

structure Cold (T : Tent X Y) : Prop where
  single : Straight T.single
  roof ⦃x y : Four⦄ :
    x ∈ domain → y ∈ domain → x.1.2 ≤ x.2.2 → y.2.2 ≤ y.1.2 →
    ∀ t : I, T.roof (blend x y t) = chord (T.roof x) (T.roof y) t
  wire (a b : ℝ) :
    dist (T.single (a,a)) (T.single (b,b)) ^ 2 = T.rate * (a-b)^2

lemma Full.cold (h : T.Full) : T.Cold where
  single := straight_of_exact h.single
  roof _ _ hx hy _ _ t :=
    Cheap.chord (fun _ _ hx hy => le_of_eq (h.roof hx hy))
      hx hy (h.roof hx hy) t (blend_mem hx hy t)
  wire a b := by rw [h.single, area_d]; ring

lemma Warm.full (w : T.Warm) (b : T.Base) : T.Full := by
  have one : ∀ x y, Exact T.area T.single x y := by
    refine axes w.single (fun a c d => ?_) w.top
    rw [b.reversal]
    exact w.top ..
  have two : ∀ x y, Exact T.volume T.pair x y := by
    refine axes w.pair ?_ ?_
    · intros; rw [b.left]; exact one _ _
    · intros; rw [b.right]; exact one _ _
  refine ⟨one, two, ?_⟩
  have pw : probe ∈ domain := le_refl (0:ℝ)
  have pe : turn probe ∈ domain := le_refl (0:ℝ)
  intro x y hx hy
  refine (b.chambers two).propagate w.roof pw pe
    (by norm_num [side, probe]) (by norm_num [side, turn, probe]) ?_ hx hy
  rw [Exact, w.test]
  exact two _ _

/-! ## Cold computation

Measure a plane displacement by striding to the wall and measuring
instead the next stride on the other side.
-/

lemma Cold.pair (c : T.Cold) (b : T.Base) : Straight T.pair :=
  c.single.product b.left b.right

private def price (T : Tent X Y) (a u : ℝ) : ℝ :=
  dist (T.single (0,0)) (T.single (a,u)) ^ 2

private lemma neg_price (c : T.Cold) (a u : ℝ) :
    price T (-a) (-u) = price T a u := by
  unfold price
  rw [dist_comm]; congr 1
  exact c.single.step _ _ _ _ (by ext <;> simp)

private lemma divide_pos (c : T.Cold) (b : T.Base) (o : T.Ortho) (a u : ℝ)
    (hu : 0 ≤ u) :
    price T a u = price T a 0 + price T u 0 := by
  let d := |a|
  let x : Four := ((-a,-u),(d,0))
  let m : Four := ((0,0),(d,0))
  let y : Four := ((a,u),(d,0))
  have hx : x ∈ domain := neg_le_abs a
  have hy : y ∈ domain := le_abs_self a
  have hm : m ∈ domain := abs_nonneg a
  have lx : x.1.2 ≤ x.2.2 := neg_nonpos.mpr hu
  have ly : y.2.2 ≤ y.1.2 := hu
  have hmid := c.roof hx hy lx ly halfTime
  have h : blend x y halfTime = m := by
    simp only [x, m, y, blend_pair, blend_same]
    simp [blend]; constructor <;> ring
  rw [h] at hmid
  have e : dist (T.roof x) (T.roof m) = dist (T.roof m) (T.roof y) := by
    rw [hmid, dist_comm, dist_chord_left, dist_chord_right, coe_halfTime]
    ring
  rw [b.east hm hy le_rfl ly, b.west hx lx, b.west hm le_rfl, b.left] at e
  rw [← neg_price c a u]
  rw [price, dist_comm, e, o]
  apply congrArg ((dist (T.single (0,0)) (T.single (a,0)) ^ 2) + ·)
  rw [price, b.reversal 0 0 0 u] -- RHS reversal
  exact congrArg (· ^ 2) (c.single.step _ _ _ _ (by ext <;> simp [turn, m, y]))

private lemma divide (c : T.Cold) (b : T.Base) (o : T.Ortho) (a u : ℝ) :
    price T a u = price T a 0 + price T u 0 := by
  cases le_total 0 u with
  | inl h => exact divide_pos c b o a u h
  | inr h =>
    rw [← neg_price c a u, ← neg_price c a 0, ← neg_price c u 0, neg_zero]
    exact divide_pos c b o (-a) (-u) (neg_nonneg.mpr h)

lemma Cold.full (c : T.Cold) (b : T.Base) (o : T.Ortho) : T.Full := by
  have p (a : ℝ) : price T a 0 = T.rate/2 * a^2 := by
    have h := divide c b o a a
    rw [price, c.wire] at h
    linarith only [h]
  have one : ∀ x y, Exact T.area T.single x y := by
    intro x y
    rw [Exact, area_d, ← p, ← p, ← divide c b o, price, dist_comm (T.single x)]
    rw [c.single.step y x (0,0) (x.1-y.1,x.2-y.2) (by ext <;> simp)]
  have two : ∀ x y, Exact T.volume T.pair x y := by
    intro x y
    rw [Exact, volume_d, o, one, one]
  refine ⟨one, two, fun _ _ hx hy => (b.chambers two).straight ?_ hx hy⟩
  exact fun _ _ hx hy lx ly => c.roof hx hy (sub_nonpos.mp lx.le) (sub_nonneg.mp ly.le)

/-! ## MidpointBound synthesis

Interpolate between opposite-chamber products of wires.
Reverse the second factor, average with swap. This produces a
doubled signed interval. Repeating symmetries allows both signs.
-/

lemma Cold.duplicate (c : T.Cold) (b : T.Base)
    (P : Y → Prop)
    (mid : ∀ x y, P x → P y → P (chord x y halfTime))
    (swap : ∀ x y, P (T.pair (x,y)) → P (T.pair (y,x)))
    (flip : ∀ x a d, P (T.pair (x,(a,d))) → P (T.pair (x,(d,a))))
    (w : ∀ a d, P (T.pair ((a,a),(d,d))))
    (e : ∀ a d, a ≤ d → P (T.roof ((a,d),(d,a))))
    (p q : ℝ) :
    P (T.pair ((p,q),(p,q))) := by
  have main (p q : ℝ) (lp : p ≤ q) : P (T.pair ((p,q),(p,q))) := by
    let a := (3*p-q)/2
    let d := (3*q-p)/2
    let u := (p+q)/2
    have h : a ≤ d := by dsimp [a,d]; linarith
    let x : Four := ((a,a),(d,d))
    let y : Four := ((a,d),(d,a))
    let m : Four := ((a,u),(d,u))
    have hx : x ∈ domain := h
    have hy : y ∈ domain := h
    have hm : m ∈ domain := h
    have eq : blend x y halfTime = m := by
      ext <;> simp only [x,y,m, blend_fst, blend_snd] <;>
        simp [blend, u, a, d] <;> ring
    have v := c.roof hx hy h h halfTime
    rw [eq, b.west hm le_rfl, b.west hx h] at v
    have gm : P (T.pair m) := v.symm ▸ mid _ _ (w a d) (e a d h)
    have gf := flip (a,u) d u gm
    have gt := mid _ _ gf (swap _ _ gf)
    rw [← c.pair b] at gt
    have diag : blend (((a,u),(u,d)) : Four) ((u,d),(a,u)) halfTime =
        ((p,q),(p,q)) := by
      ext <;> simp only [blend_fst, blend_snd] <;>
        simp [blend, u, a, d] <;> ring
    rwa [diag] at gt
  rcases le_total p q with l | l
  · exact main p q l
  · exact flip _ _ _ (swap _ _ (flip _ _ _ (main q p l)))

end Tent

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Apartment

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.Contraction
section

/-!
# GHZ geometry helpers: core, ties and contraction
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ

open Figure Circuit Presentation
open scoped unitInterval

variable {ι : Type} {s : Season ι} {X Y : ThermalReg s.thermalScale} [Sound]

section core
variable [HasCellAction] {m : Model s}

namespace Apartment

/-- A centered-cell witness. -/
def Passing {W : Env ι} (X : ThermalReg W.thermalScale) (x : Space W X) : Prop :=
  ∃ y : Cell W X, x = y.point ∧ Balanced (cellO _ _) y

lemma Passing.chord {W : Env ι} {X : ThermalReg W.thermalScale} {x y : Space W X}
    (hx : Passing X x) (hy : Passing X y) (t : I) :
    Passing X (CAT.chord x y t) := by
  obtain ⟨a, rfl, ba⟩ := hx
  obtain ⟨b, rfl, bb⟩ := hy
  refine ⟨_, (Cell.point_chord ..).symm, ?_⟩
  simpa using ba.chord bb t

lemma balanced_run {W : Env ι} {X Y : ThermalReg W.thermalScale} {x : Cell W X}
    (bx : Balanced (cellO _ _) x) (g : (GateSystem.Gate X Y)) :
    Balanced (cellO _ _) (run g x) :=
  (Anchor.run_balanced g).trans (bx.run _)

end Apartment

namespace Core

lemma congr {p p' : Figure s X} (h : Core m p) (eq : p.pt m = p'.pt m) :
    Core m p' := by
  rwa [Core, ← eq]

lemma of_origin {p : Figure s X} (eq : p.pt m = spaceO _ _) : Core m p :=
  ⟨cellO .., eq, .refl _⟩

variable [Frames] [Basic m]

lemma prod {p : Figure s X} {q : Figure s Y} (hp : Core m p) (hq : Core m q) :
    Core m (p.prod q) := by
  obtain ⟨x, hx, bx⟩ := hp
  obtain ⟨y, hy, by'⟩ := hq
  refine ⟨(Wiring.pack x y), Basic.pt_cell_prod hx hy, ?_⟩
  change Balanced (basePt ((GateSystem.pair (m.post X) (m.post Y)))) ((Wiring.pack x y))
  rw [Anchor.base_pair]
  exact bx.pack by'

lemma relabel {p : Figure s X} (hp : Core m p) (e : ∀ i, X i ≃ Y i) :
    Core m (p.relabel e) := by
  obtain ⟨x, hx, bx⟩ := hp
  exact ⟨_, Basic.pt_cell_relabel hx e, Apartment.balanced_run bx _⟩

lemma prod_wing {p : Figure s X} {q : Figure s Y}
    (h : Core m (p.prod q)) (c : ∀ i, Config (Y i)) :
    Core m (p.prod (q.wing c)) := by
  obtain ⟨x, hx, bx⟩ := h
  exact ⟨_, Basic.pt_cell_prod_wing hx c, Apartment.balanced_run bx _⟩

lemma dist_prod_sq {p p' : Figure s X} {q q' : Figure s Y}
    (hp : Core m p) (hp' : Core m p') (hq : Core m q) (hq' : Core m q') :
    dist ((p.prod q).pt m) ((p'.prod q').pt m) ^ 2 =
      dist (p.pt m) (p'.pt m) ^ 2 + dist (q.pt m) (q'.pt m) ^ 2 := by
  obtain ⟨x, hx, bx⟩ := hp
  obtain ⟨x', hx', bx'⟩ := hp'
  obtain ⟨y, hy, -⟩ := hq
  obtain ⟨y', hy', -⟩ := hq'
  rw [Basic.pt_cell_prod hx hy, Basic.pt_cell_prod hx' hy', hx, hx', hy, hy']
  exact (bx.symm.trans bx').sq_pack_left y y'

end Core

end core

variable [Frames] {m n : Model s}

lemma Tie.chart_east (k : Tie m)
    (hX : X.Warm) (c : ∀ i, Config (X i)) {a b u v : ℝ} (ab : a ≤ b) (uv : v ≤ u) :
    (chart hX c a b u v).pt m = (east hX c a b u v).pt m := by
  rw [chart]
  rcases uv.eq_or_lt with h | h
  · subst v
    rw [ite_eq_left le_rfl]
    exact k.tie hX c ab u
  · rw [ite_eq_right h.not_ge]

omit [Frames] in
lemma DistanceContracts.push_eq (h : DistanceContracts m n)
    {p q : Figure s X} (eq : p.pt m = q.pt m) : p.pt n = q.pt n :=
  dist_eq_zero.mp <| le_antisymm ((h p q).trans (by rw [eq, dist_self])) dist_nonneg

lemma DistanceContracts.push_tie (h : DistanceContracts m n) (k : Tie m) :
    Tie n :=
  ⟨fun hX c _ _ ab u => h.push_eq (k.tie hX c ab u)⟩

end OAI.NumberTheory.Transcendence.Schanuel.GHZ

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.Apartments
section

/-!
# Surveying template apartments

We prove the assembly node MetricLaw (metric and centered consequences
of cold straightness, and preservation by warming with the axial
and control hypotheses).

See Tent for the geometry.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Apartment

open Figure Circuit Presentation
open scoped unitInterval

variable {ι : Type} {s : Season ι} [Sound] [Frames]

def wallMap (m : Model s) {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i)) :
    Tent (Space m.W (m.post X)) (Space m.W (m.post ((GateSystem.pair X X)))) where
  rate := X.rate
  single p := (signed hX c p.1 p.2).pt m
  pair p := (west hX c p.1.1 p.2.1 p.1.2 p.2.2).pt m
  roof p := (chart hX c p.1.1 p.2.1 p.1.2 p.2.2).pt m

structure ColdMetric (m : Model s) : Prop extends Tie m where
  cold {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i)) :
    (wallMap m hX c).Cold

structure FullMetric (m : Model s) : Prop extends Tie m where
  full {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i)) :
    (wallMap m hX c).Full

variable {X : ThermalReg s.thermalScale} {m : Model s}

lemma FullMetric.coldMetric (s : FullMetric m) : ColdMetric m :=
  ⟨s.toTie, fun h c => (s.full h c).cold⟩

def Edges (m : Model s) : Prop :=
  ∀ ⦃X : ThermalReg s.thermalScale⦄ (hX : X.Warm) (c : ∀ i, Config (X i)) (a b : ℝ),
    dist ((signed hX c a a).pt m) ((signed hX c b b).pt m) ^ 2 = X.rate * (a-b)^2

lemma coldMetric (l : GHZ.Straight m) (e : Edges m) : ColdMetric m where
  toTie := l.toTie
  cold hX c := {
    single := fun x y p => (l.chord_signed hX c x.1 x.2 y.1 y.2 p).symm
    roof := fun x y hx hy _ _ p =>
      (l.chord_chart hX c hx hy x.1.2 x.2.2 y.1.2 y.2.2 p).symm
    wire := e hX c }

lemma ColdMetric.edges (f : ColdMetric m) : Edges m :=
  fun _ hX c => (f.cold hX c).wire

lemma edges_surface (g : Surface m) : Edges m := by
  intro X hX c a b
  rw [g.dist_signed_sq]
  ring

variable [HasCellAction] [Basic m]

lemma edges_wire (w : WireMetric m) : Edges m := by
  intro X hX c a b
  rw [Basic.pt_signed_diag, Basic.pt_signed_diag]
  exact w ..

lemma wallMap_base (k : Tie m) (hX : X.Warm) (c : ∀ i, Config (X i)) :
    (wallMap m hX c).Base where
  reversal a b p q := by
    have h := Basic.dist_wing (m := m) (signed hX c a b) (signed hX c p q) c
    rwa [Basic.pt_wing_signed, Basic.pt_wing_signed] at h
  left _ _ _ := Basic.dist_prod_right ..
  right _ _ _ := Basic.dist_prod_left ..
  west x _ sx := by
    simp only [wallMap]
    rw [chart, ite_eq_left sx]
  east x y hx hy sx sy := by
    simp only [wallMap]
    rw [k.chart_east hX c hx sx, k.chart_east hX c hy sy]
    exact Basic.dist_relabel _ _ _

/-! ## Core membership -/

lemma Edges.core_wire (e : Edges m) (hX : X.Warm) (c : ∀ i, Config (X i))
    (a : ℝ) : Core m (signed hX c a a) := by
  let p (b : ℝ) := signed hX c b b
  let o := cellO m.W (m.post X)
  let x : Cell m.W (m.post X) := ⟨_, Basic.small_wire hX a⟩
  have ho : (p 0).pt m = o.point :=
    (Basic.pt_signed_diag hX c _).trans (Basic.pt_wire_zero hX)
  have hx : (p a).pt m = x.point := Basic.pt_signed_diag hX c _
  refine ⟨x, hx, ?_⟩
  change dist ((Wiring.pack o o)).point ((Wiring.pack x x)).point ^ 2 = 2 * dist o.point x.point ^ 2
  rw [← Basic.pt_cell_prod ho ho, ← Basic.pt_cell_prod hx hx, ← ho, ← hx]
  dsimp only [p]
  rw [e, Basic.pt_prod_signed, Basic.pt_prod_signed, e, (hX.hasRate.pair hX.hasRate).rate]
  ring

lemma ColdMetric.core_double (f : ColdMetric m) (hX : X.Warm) (c : ∀ i, Config (X i))
    (u v : ℝ) : Core m (west hX c u u v v) := by
  refine (f.cold hX c).duplicate (wallMap_base f.toTie hX c) (Passing (m.post ((GateSystem.pair X X))))
    (fun _ _ hx hy => hx.chord hy _) ?_ ?_ ?_ ?_ u v
  · intro x y h
    let p := signed hX c x.1 x.2
    let q := signed hX c y.1 y.2
    change Core m (p.prod q) at h
    exact (h.relabel _).congr (Basic.pt_swap p q)
  · intro x a d h
    let p := signed hX c x.1 x.2
    let q := signed hX c a d
    change Core m (p.prod q) at h
    exact (h.prod_wing c).congr (Basic.prod_congr rfl (Basic.pt_wing_signed hX c ..))
  · intro a d
    exact (f.edges.core_wire hX c a).prod (f.edges.core_wire hX c d)
  · intro a d h
    simp only [wallMap]
    rw [f.toTie.chart_east hX c h h]
    exact ((f.edges.core_wire hX c a).prod (f.edges.core_wire hX c d)).relabel _

lemma ColdMetric.core (f : ColdMetric m) (hX : X.Warm) (c : ∀ i, Config (X i))
    (a b : ℝ) : Core m (signed hX c a b) := by
  obtain ⟨Y, Z, d, e, hY, hZ, hz, hn⟩ := Width.halves hX c
  have dup := (f.core_double hY d a b).congr (Basic.pt_prod_signed hY hY d d a b)
  have rest : Core m (signed hZ e a b) :=
    .of_origin (Basic.pt_signed_zero hZ hz e a b)
  let dd := fun i => (d i).prod (d i)
  have both := (dup.prod rest).congr (Basic.pt_prod_signed (hY.pair hY) hZ dd e a b)
  obtain ⟨l, hl⟩ := Basic.exists_signed_relabel (m := m)
    ((hY.pair hY).pair hZ) hX (fun i => (dd i).prod (e i)) c (fun i => (hn i).symm)
  exact (both.relabel l).congr (hl a b)

lemma ColdMetric.shine (f : ColdMetric m) : FullMetric m where
  toTie := f.toTie
  full hX c := by
    apply (f.cold hX c).full (wallMap_base f.toTie hX c)
    intro x y
    exact Core.dist_prod_sq (f.core hX c ..) (f.core hX c ..)
      (f.core hX c ..) (f.core hX c ..)

lemma FullMetric.ridge (g : FullMetric m) : Ridge m where
  toTie := g.toTie
  signed_core := g.coldMetric.core
  dist_signed_sq hX c a b a' b' := by
    have h := (g.full hX c).single (a,b) (a',b')
    rwa [mul_add]
  dist_chart_sq {X} hX c a b a' b' hx hy u v u' v' := by
    let x : Four := ((a,u),(b,v))
    let y : Four := ((a',u'),(b',v'))
    refine ((g.full hX c).roof (x := x) (y := y) hx hy).trans ?_
    simp only [Tent.volume_d, Tent.area_d, x, y, wallMap]
    ring
  chord_signed hX c a b a' b' p :=
    ((g.coldMetric.cold hX c).single (a,b) (a',b') p).symm
  chord_chart {X} hX c a b a' b' hx hy u v u' v' p := by
    let x : Four := ((a,u),(b,v))
    let y : Four := ((a',u'),(b',v'))
    have h : Cheap domain (wallMap m hX c).volume (wallMap m hX c).roof :=
      fun _ _ hx hy => le_of_eq ((g.full hX c).roof hx hy)
    exact (h.chord (a := x) (b := y) hx hy ((g.full hX c).roof hx hy)
      p (blend_mem hx hy p)).symm

/-! ## Warm transverse test

Apply the opposite control: preserves W and sends E (= shear of W)
to the swap of W.
-/

def counter {A : Type} (c : Config A) : A × A ≃ A × A :=
  (Equiv.prodComm ..).trans (c.shear.trans (Equiv.prodComm ..))

omit [Sound] [Frames] [HasCellAction] in
lemma counter_shear {A : Type} (c : Config A) :
    c.shear.trans (counter c) = (counter c).trans (Equiv.prodComm ..) := by
  apply Equiv.ext
  rintro ⟨x,y⟩
  change (c.xor (c.xor x y) x, c.xor x y) = (y, c.xor y x)
  rw [c.xor_comm (c.xor x y) x, c.xor_xor, c.xor_comm x y]

lemma transverse (u : Control m) (hX : X.Warm) (c : ∀ i, Config (X i)) :
    dist ((wallMap m hX c).roof Tent.probe) ((wallMap m hX c).roof (turn Tent.probe)) =
      dist ((wallMap m hX c).pair Tent.probe) ((wallMap m hX c).pair (turn Tent.probe)) := by
  simp only [wallMap, turn, Tent.probe]
  rw [chart, ite_eq_left zero_le_one, chart, ite_eq_right zero_lt_one.not_ge]
  let w := west hX c 0 0 0 1
  let g : ∀ i, ((GateSystem.pair X X)) i ≃ ((GateSystem.pair X X)) i := fun i => counter (c i)
  let l : ∀ i, ((GateSystem.pair X X)) i ≃ ((GateSystem.pair X X)) i := fun i => (c i).shear
  let t : ∀ i, ((GateSystem.pair X X)) i ≃ ((GateSystem.pair X X)) i := fun _ => Equiv.prodComm ..
  have hfix : (w.relabel (Y := (GateSystem.pair X X)) g).pt m = w.pt m :=
    u hX c g (fun _ _ => rfl)
  have hg : (fun i => (l i).trans (g i)) = (fun i => (g i).trans (t i)) :=
    funext fun i => counter_shear (c i)
  change dist (w.pt m) ((w.relabel (Y := (GateSystem.pair X X)) l).pt m) = _
  rw [← Basic.dist_relabel (Y := (GateSystem.pair X X)) w _ g, hfix,
    Basic.pt_relabel_trans, hg,
    ← Basic.pt_relabel_trans (Y := (GateSystem.pair X X)), Basic.relabel_congr hfix]
  exact congrArg (dist (w.pt m)) (Basic.pt_swap ..)

omit [Basic m] in
lemma FullMetric.warm {n : Model s} [Basic n]
    (g : FullMetric m) (h : DistanceContracts m n) (a : Axial n) (u : Control n) :
    FullMetric n where
  toTie := h.push_tie g.toTie
  full hX c := by
    apply Tent.Warm.full _ (wallMap_base (h.push_tie g.toTie) hX c)
    refine ⟨?_, ?_, ?_, a hX c, transverse u hX c⟩
    · intro x y _ _
      refine le_trans ?_ (le_of_eq ((g.full hX c).single x y))
      exact pow_le_pow_left₀ dist_nonneg (h ..) _
    · intro x y _ _
      refine le_trans ?_ (le_of_eq ((g.full hX c).pair x y))
      exact pow_le_pow_left₀ dist_nonneg (h ..) _
    · intro x y hx hy
      refine le_trans ?_ (le_of_eq ((g.full hX c).roof hx hy))
      exact pow_le_pow_left₀ dist_nonneg (h ..) _

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Apartment

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ
open Apartment

theorem MetricLaw.of_estimates : MetricLaw where
  cold l w := (coldMetric l (edges_wire w)).shine.ridge
  warm r h a u :=
    ((coldMetric r.toStraight (edges_surface r.toSurface)).shine.warm h a u).ridge

end OAI.NumberTheory.Transcendence.Schanuel.GHZ

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.Deficit
section

/-!
# Mean deficit of a switch
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat

open Presentation Circuit Filter Topology Tensor Tensor.Flat Places ShiftedLattice Figure

variable {ι : Type} {s : Season ι} {v : Profile}

abbrev Costs (s : Season ι) (v : Profile) := ∀ i, Sample v (s.eps i) → ℝ

section mean
variable {μ : ι → Law} {b : ∀ i, JointMean (μ i) v (s.eps i)}
variable {u u' : Costs s v} {f f' : Batch s v → ℝ} {x y : ℝ}

/-- A limiting mean, via actual costs. Cf. Presentation.Batch.Mean (which uses
uniform finite averages rather than arithmetic means). -/
structure Returns (b : ∀ i, JointMean (μ i) v (s.eps i))
    (u : Costs s v) (f : Batch s v → ℝ) (x : ℝ) : Prop where
  point (a : Batch s v) : Tendsto (fun i => u i (a i)) s.U (𝓝 (f a))
  average : Tendsto (fun i => (b i).arch (u i)) s.U (𝓝 x)
  bounded : ∃ C, ∀ᶠ i in (s.U : Filter ι), ∀ a, |u i a| ≤ C

namespace Returns

lemma const (b : ∀ i, JointMean (μ i) v (s.eps i)) (c : ℝ) :
    Returns b (fun _ _ => c) (fun _ => c) c :=
  ⟨fun _ => tendsto_const_nhds, by simp, |c|, .of_forall fun _ _ => le_rfl⟩

lemma add (h : Returns b u f x) (k : Returns b u' f' y) :
    Returns b (fun i a => u i a + u' i a) (fun a => f a + f' a) (x+y) := by
  refine ⟨fun a => (h.point a).add (k.point a),
    by simpa only [mean_add] using h.average.add k.average, ?_⟩
  obtain ⟨c,hc⟩ := h.bounded
  obtain ⟨d,hd⟩ := k.bounded
  exact ⟨c+d, (hc.and hd).mono (fun _ hh a => (abs_add_le ..).trans
    (add_le_add (hh.1 a) (hh.2 a)))⟩

lemma light (h : Returns b u f x) :
    ∀ᶠ i in (s.U : Filter ι), SampleLogBounded (u i) :=
  let ⟨_, hc⟩ := h.bounded
  hc.mono fun _ => SampleLogBounded.bdd _

private lemma uniform (b : ∀ i, JointMean (μ i) v (s.eps i))
    {p : ∀ i, Sample v (s.eps i) → Prop}
    (h : ∀ a : Batch s v, ∀ᶠ i in (s.U : Filter ι), p i (a i)) :
    ∀ᶠ i in (s.U : Filter ι), ∀ a, p i a := by
  have := fun i => (b i).nonempty
  filter_upwards [h (fun i => Classical.epsilon fun a => ¬ p i a)] with i hi a
  by_contra ha
  exact Classical.epsilon_spec (p := fun a => ¬ p i a) ⟨a,ha⟩ hi

lemma le (h : Returns b u f x) (k : Returns b u' f' y) (hf : ∀ a, f a ≤ f' a) : x ≤ y := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  have hu : ∀ᶠ i in (s.U : Filter ι), ∀ a, u i a ≤ u' i a + ε :=
    uniform b fun a => ((h.point a).eventually_lt ((k.point a).add_const ε)
      ((hf a).trans_lt (lt_add_of_pos_right _ he))).mono fun _ => le_of_lt
  have k' := k.add (const b ε)
  apply le_of_tendsto_of_tendsto h.average k'.average
  filter_upwards [hu, h.light, k'.light] with i hi hh hk
  exact (b i).mono hh hk hi

lemma eq (h : Returns b u f x) (k : Returns b u' f' y) (hf : ∀ a, f a = f' a) : x = y :=
  le_antisymm (h.le k (fun a => (hf a).le)) (k.le h (fun a => (hf a).ge))

lemma receipt (b : ∀ i, JointMean (μ i) v (s.eps i))
    (point : ∀ a : Batch s v, Tendsto (fun i => u i (a i)) s.U (𝓝 (f a)))
    (c : ℝ) (bound : ∀ a, |f a| ≤ c) :
    ∃ x, Returns b u f x := by
  let r := c+1
  have hu : ∀ᶠ i in (s.U : Filter ι), ∀ a, |u i a| ≤ r :=
    uniform b fun a => (point a).abs.eventually
      (ge_mem_nhds ((bound a).trans_lt (lt_add_one c)))
  let g i := (b i).arch (u i)
  have hg : ∀ᶠ i in (s.U : Filter ι), g i ∈ Set.Icc (-r) r := by
    filter_upwards [hu] with i hi
    have hl := SampleLogBounded.bdd r hi
    constructor
    · rw [← (b i).const (-r)]
      exact (b i).mono (SampleLogBounded.const _) hl (fun a => (abs_le.mp (hi a)).1)
    · rw [← (b i).const r]
      exact (b i).mono hl (SampleLogBounded.const _) (fun a => (abs_le.mp (hi a)).2)
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -r) (b := r)).ultrafilter_le_nhds' (s.U.map g) hg
  exact ⟨x, point, hx, r, hu⟩

end Returns
end mean

variable {X Y : ThermalReg s.thermalScale} [Sound] [Frames] [HasCellAction]

/-- All the data to compare switches in one season. -/
structure Game (s : Season ι) (v : Profile) extends Twin v s where
  tight : v.Tight
  conic : PeriodRelations.Score.Conic v
  law : ι → Law
  bath : ∀ i, JointMean (law i) v (s.eps i)

namespace Game

variable (t : Game s v)

/-- Observable model deficit. -/
def deficit (p q : Figure s X) (r : ℝ) (a : Batch s v) : ℝ :=
  call (p.pt t.cold) (q.pt t.cold) r - call (p.pt (s.warm a)) (q.pt (s.warm a)) r

lemma deficit_nonneg (p q : Figure s X) (r : ℝ) (a : Batch s v) :
    0 ≤ t.deficit p q r a :=
  sub_nonneg.mpr (t.contract_call a p q r)

/-- Panel cost difference. -/
def scan (v : Profile) (p q : Figure s X) (b : Panel p q) (r : ℝ) : Costs s v :=
  fun i a => b.ice v r i - b.heat r i a

lemma earns (p q : Figure s X) (b : Panel p q) (r : ℝ) :
    ∃ x, Returns t.bath (scan v p q b r) (t.deficit p q r) x :=
  Returns.receipt _ (fun a => (t.cold_calls p q b r).sub (t.warm_calls a p q b r))
    (call (p.pt t.cold) (q.pt t.cold) r) (fun a => by
      rw [abs_of_nonneg (t.deficit_nonneg ..)]
      exact sub_le_self _ (call_nonneg ..))

/-- The central quantity: mean deficit. -/
def loss (p q : Figure s X) (r : ℝ) : ℝ :=
  (t.earns p q (.box ..) r).choose

lemma returns (p q : Figure s X) (r : ℝ) :
    Returns t.bath (scan v p q (.box ..) r) (t.deficit p q r) (t.loss p q r) :=
  (t.earns ..).choose_spec

lemma panel (p q : Figure s X) (b : Panel p q) (r : ℝ) :
    Returns t.bath (scan v p q b r) (t.deficit p q r) (t.loss p q r) := by
  obtain ⟨x,h⟩ := t.earns p q b r
  rwa [← h.eq (t.returns p q r) (fun _ => rfl)]

lemma loss_nonneg (p q : Figure s X) (r : ℝ) : 0 ≤ t.loss p q r :=
  (Returns.const _ 0).le (t.returns p q r) (t.deficit_nonneg p q r)

/-- Zero mean deficit suffices for agreement. -/
lemma agreement {p q : Figure s X} {r : ℝ} (h : t.loss p q r = 0) :
    Tendsto (fun i => (t.bath i).arch fun u => min 1 |scan v p q (.box ..) r i u|)
      s.U (𝓝 0) := by
  have k := t.returns p q r
  rw [h] at k
  obtain ⟨x,u⟩ := Returns.receipt t.bath
    (f := fun a => min 1 |t.deficit p q r a|)
    (u := fun i u => min 1 |scan v p q (.box ..) r i u|)
    (fun a => (tendsto_const_nhds (x := (1:ℝ))).min (k.point a).abs) 1 (fun _ => by
      rw [abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
      exact min_le_left ..)
  have eq : x = 0 :=
    le_antisymm
      (u.le k (fun a => (min_le_right ..).trans_eq (abs_of_nonneg (t.deficit_nonneg ..))))
      ((Returns.const _ 0).le u (fun _ => le_min zero_le_one (abs_nonneg _)))
  exact eq ▸ u.average

lemma loss_reflect (p q : Figure s X) (r : ℝ) : t.loss p q r = t.loss q p (-r) := by
  refine (t.returns ..).eq (t.returns ..) (fun a => ?_)
  unfold deficit
  rw [sub_eq_sub_iff_sub_eq_sub, call_reflect, call_reflect]
  have := t.basic_cold
  have := t.basic_warm a
  rw [vol_shift, vol_shift, Basic.vol_pt, Basic.vol_pt, Basic.vol_pt, Basic.vol_pt]

lemma loss_prod_left (p : Figure s X) (q q' : Figure s Y) (r : ℝ) :
    t.loss (p.prod q) (p.prod q') r = t.loss q q' r := by
  refine (t.returns ..).eq (t.returns ..) (fun a => ?_)
  have := t.basic_cold
  have := t.basic_warm a
  unfold deficit
  rw [Basic.call_prod_left, Basic.call_prod_left]

lemma loss_prod_right (p p' : Figure s X) (q : Figure s Y) (r : ℝ) :
    t.loss (p.prod q) (p'.prod q) r = t.loss p p' r := by
  refine (t.returns ..).eq (t.returns ..) (fun a => ?_)
  have := t.basic_cold
  have := t.basic_warm a
  unfold deficit
  rw [Basic.call_prod_right, Basic.call_prod_right]

lemma loss_relabel (p q : Figure s X) (e : ∀ i, X i ≃ Y i) (r : ℝ) :
    t.loss (p.relabel e) (q.relabel e) r = t.loss p q r := by
  refine (t.returns ..).eq (t.returns ..) (fun a => ?_)
  have := t.basic_cold
  have := t.basic_warm a
  unfold deficit
  rw [Basic.call_relabel, Basic.call_relabel]

lemma loss_congr {p q p' q' : Figure s X}
    (hp : p.pt t.cold = p'.pt t.cold) (hq : q.pt t.cold = q'.pt t.cold) (r : ℝ) :
    t.loss p q r = t.loss p' q' r := by
  refine (t.returns ..).eq (t.returns ..) (fun a => ?_)
  unfold deficit
  rw [hp, hq, DistanceContracts.push_eq (t.contracts a) hp, DistanceContracts.push_eq (t.contracts a) hq]

lemma loss_bound (p q p' q' : Figure s X) (r : ℝ) :
    t.loss p q r ≤ t.loss p' q' r +
      2 * (dist (p.pt t.cold) (p'.pt t.cold) + dist (q.pt t.cold) (q'.pt t.cold)) := by
  refine (t.returns ..).le ((t.returns ..).add (Returns.const ..)) (fun a => ?_)
  have h (m : Model s) :
      |call (p.pt m) (q.pt m) r - call (p'.pt m) (q'.pt m) r| ≤
      dist (p.pt m) (p'.pt m) + dist (q.pt m) (q'.pt m) := by
    simpa only [Real.dist_eq, sub_self, abs_zero, add_zero] using
      dist_call_le (p.pt m) (q.pt m) (p'.pt m) (q'.pt m) r r
  unfold deficit
  linear_combination (abs_le.mp (h t.cold)).2 + (abs_le.mp (h (s.warm a))).1 +
    t.contracts a p p' + t.contracts a q q'

open scoped unitInterval in
/-- Deficits accumulate along a cold chord. -/
lemma loss_chain {p q k : Figure s X} {u : I}
    (hk : k.pt t.cold = CAT.chord (p.pt t.cold) (q.pt t.cold) u) (r : ℝ) :
    t.loss p k (u*r) + t.loss k q ((1-(u:ℝ))*r) ≤ t.loss p q r := by
  refine ((t.returns ..).add (t.returns ..)).le (t.returns ..) (fun a => ?_)
  have H := call_from_chord (q.pt t.cold) (p.pt t.cold) r (σ u)
  rw [CAT.chord_symm, unitInterval.coe_symm_eq] at H
  unfold deficit
  rw [hk, call_to_chord, H]
  have tri := call_triangle (p.pt (s.warm a)) (k.pt (s.warm a)) (q.pt (s.warm a))
    (u*r) ((1-(u:ℝ))*r)
  rw [← add_mul, add_sub_cancel, one_mul] at tri
  linear_combination tri

lemma loss_slide (hX : X.Warm) (c : ∀ i, Config (X i)) (x y z g r : ℝ) :
    t.loss (signed hX c (x+g) (y+g)) (signed hX c (x+g) (z+g)) r =
      t.loss (signed hX c x y) (signed hX c x z) r := by
  let p a := signed hX c x a
  let q a := signed hX c (x+g) (a+g)
  let k i := g * s.eps i
  have mk : s.Mild (fun i => |k i + 0| / s.eps i) := by
    refine (s.mild_const |g|).of_le (fun i => ?_)
    rw [add_zero, div_le_iff₀ (s.eps_pos i)]
    rw [show k i = g * s.eps i from rfl]
    rw [abs_mul, abs_of_pos (s.eps_pos i)]
  let b : Panel (q y) (q z) := Board.std _ _ _ mk
  have eq (a i) : (q a).tile i = ((p a).tile i).slide (k i) := by
    change Tile.signed (c i) _ _ = (Tile.signed (c i) _ _).slide _
    rw [Tile.slide_signed, show k i = g * s.eps i from rfl]
    rw [add_mul, add_mul, add_comm (x * _), add_comm (a * _)]
  apply tendsto_nhds_unique (t.panel _ _ b r).average
  refine (t.returns (p y) (p z) r).average.congr' ?_
  filter_upwards [(t.returns (p y) (p z) r).light] with i hi
  refine ((t.bath i).stationary (wall (k i)) hi).symm.trans ?_
  congr 1
  ext a
  symm
  change ((q y).tile i).ice ((q z).tile i) (k i + 0) r v (s.side i) -
    ((q y).tile i).heat ((q z).tile i) (k i + 0) r ⟨_, a.P, s.side i⟩ = _
  rw [eq, eq, Tile.ice_slide _ _ _ _ _ t.tight t.conic, Tile.heat_slide _ _ _ _ _ (t.bath i)]
  rfl

end Game

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.EndpointTests
section

/-!
# Height bounds for balanced endpoints
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat

open Presentation Circuit Filter Topology Tensor Tensor.Flat Places ShiftedLattice Figure

variable {ι : Type} {s : Season ι} {v : Profile}

open ModeTests

/-! ## Stamp condition -/

section stamp

variable {X Y : Type}

/-- A single full labeling of ports. -/
def Labelled (p : Tile X) : Prop :=
  ∃ e : X ≃ p.gen.portLayout.port, p.gen.mat = probe e

namespace Labelled
variable {p : Tile X} {q : Tile Y}

lemma wire [Fintype X] [Nonempty X] (x : ℝ) : Labelled (Tile.wire X x) := by
  classical
  refine ⟨.refl _, ?_⟩
  ext i j
  simp [Tile.wire, Gen.wire_mat, probe_apply, Matrix.one_apply]

lemma rows (h : Labelled p) (e : Y ≃ X) : Labelled (p.rows e) := by
  obtain ⟨l,hl⟩ := h
  refine ⟨e.trans l, ?_⟩
  ext i j
  change p.gen.mat (e i) j = _
  rw [hl]
  rfl

lemma prod (hp : Labelled p) (hq : Labelled q) : Labelled (p.prod q) := by
  classical
  obtain ⟨l,hl⟩ := hp
  obtain ⟨m,hm⟩ := hq
  refine ⟨l.prodCongr m, ?_⟩
  ext ⟨i,j⟩ ⟨r,s⟩
  change p.gen.mat i r * q.gen.mat j s = probe (l.prodCongr m) _ _
  rw [hl, hm]
  simp [probe_apply, ite_and]
  split_ifs <;> rfl

lemma fixed (h : Labelled p) (σ : Arch) (i j) : σ (p.gen.mat i j) = p.gen.mat i j := by
  classical
  obtain ⟨l,hl⟩ := h
  rw [hl, probe_apply]
  split <;> simp

private lemma heightBound_probe [Fintype X] [Fintype Y] (μ : Law)
    {f : X → Y} (hf : Function.Injective f) :
    HeightBound μ 0 (probe f) := by
  classical
  exact HeightBound.one.submatrix hf Function.injective_id

lemma heightBound [Fintype X] (h : Labelled p) (μ : Law) : HeightBound μ 0 p.gen.mat := by
  obtain ⟨l,hl⟩ := h
  rw [hl]
  exact heightBound_probe μ l.injective

end Labelled
end stamp

section

variable {X Y : ThermalReg s.thermalScale} [Sound]

/-- Both tiles labelled, sharing portLayout. -/
structure Stamped (p q : Figure s X) : Prop where
  same (i) : (p.tile i).gen.portLayout = (q.tile i).gen.portLayout
  lp (i) : Labelled (p.tile i)
  lq (i) : Labelled (q.tile i)

namespace Stamped

variable [Frames] {p p' : Figure s X}

lemma wire (hX : X.Warm) (x : ℝ) : Stamped (Figure.wire hX x) (Figure.wire hX x) :=
  ⟨fun _ => rfl, fun _ => Labelled.wire _, fun _ => Labelled.wire _⟩

lemma relabel_right (h : Stamped p p') (e : ∀ i, X i ≃ X i) :
    Stamped p (p'.relabel e) :=
  ⟨h.same, h.lp, fun i => (h.lq i).rows _⟩

lemma prod {q q' : Figure s Y} (h : Stamped p p') (k : Stamped q q') :
    Stamped (p.prod q) (p'.prod q') :=
  ⟨fun i => congrArg₂ PortLayout.prod (h.same i) (k.same i),
    fun i => (h.lp i).prod (k.lp i), fun i => (h.lq i).prod (k.lq i)⟩

end Stamped
end

/-! ## VolumeComparison applied to switch rows -/

section judge

variable {X : Type} {p q : Tile X} (b : Bin p.gen.portLayout q.gen.portLayout)

abbrev test (t r : ℝ) : RowTest X :=
  ⟨b.gen p q, fun j => b.score p q r j / t⟩

lemma eval_test (hp : Labelled p) (hq : Labelled q) (t r : ℝ) (σ : Arch) :
    (test b t r).eval σ = b.thaw p q r t := by
  apply Gen.mk.injEq .. |>.mpr
  refine ⟨rfl, heq_of_eq ?_⟩
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, mul_comm]
  apply congrArg
  change σ (b.fill p.gen.mat q.gen.mat i j) = b.fill p.gen.mat q.gen.mat i j
  by_cases hj : j ∈ Set.range b.ports
  · obtain ⟨(j|j),rfl⟩ := hj
    · rw [show b.ports (.inl j) = b.inL j from rfl, Bin.fill_inL]
      exact hp.fixed ..
    · rw [show b.ports (.inr j) = b.inR j from rfl, Bin.fill_inR]
      exact hq.fixed ..
  rw [b.fill_void _ _ i hj, map_zero]

lemma score_test (t r : ℝ) : PeriodRelations.Score.IsScore b.dst.net (test b t r).score :=
  (PeriodRelations.Score.IsScore.atom b.y (fun a => (bif a then q.pay + -r else p.pay) / t)).pull
    b.tagAt.local_atom

variable [Fintype X]

lemma heightBound_test (hp : Labelled p) (hq : Labelled q) (μ : Law) (t r : ℝ) :
    HeightBound μ 1 (test b t r).g.mat := by
  have m := ((hp.heightBound μ).mul (Labelled.heightBound_probe _ b.injL)).add
    ((hq.heightBound μ).mul (Labelled.heightBound_probe _ b.injR))
  simp only [add_zero] at m
  exact m

lemma bound_test [VolumeComparison.DeviationBound] (hv : v.Tight) (hc : PeriodRelations.Score.Conic v)
    [Nonempty X] (hp : Labelled p) (hq : Labelled q)
    (size : (Fintype.card b.dst.port : ℝ) = 2 * Fintype.card X)
    {t : ℝ} {μ : Law} (β : JointMean μ v t) (side : Side) (r : ℝ) {g : ℝ} (hg : 0 < g)
    (C : ℝ)
    (hcst : ∀ u : Sample v t,
      |b.ice p q r v side - b.heat p q r ⟨_,u.P,side⟩| ≤ C) :
    β.arch (fun u => b.ice p q r v side - b.heat p q r ⟨_,u.P,side⟩) ≤
      2000000 * (t + g + t^2 * Real.log (2 * Fintype.card X)/g + t + b.dst.rad) := by
  let n : ℝ := Fintype.card X
  have hn : 0 < n := by unfold n; positivity
  have he := VolumeComparison.DeviationBound.compare hv hc β side (test b t r)
    (d := Fintype.card b.dst.port) (by exact_mod_cast Fintype.card_pos)
    hg (score_test ..) (RowTest.hasRoom_port _) (heightBound_test b hp hq μ t r)
    (fun _ => RowTest.ofPort _) (n*C)
  let f (u : Sample v t) := b.ice p q r v side - b.heat p q r ⟨_,u.P,side⟩
  have hl : SampleLogBounded f := SampleLogBounded.bdd C hcst
  refine (β.mono hl hl.abs (fun _ => le_abs_self _)).trans ?_
  apply le_of_mul_le_mul_left _ hn
  rw [← mean_const_mul]
  refine le_trans ?_ (he.trans ?_)
  · apply le_of_eq; apply congrArg
    funext u
    have hs : (fun j => t * (test b t r).score j) = b.score p q r :=
      funext fun j => mul_div_cancel₀ _ β.tpos.ne'
    rw [eval_test b hp hq, hs, Gen.total, Gen.coldTotal, abs_sub_comm (_*_), ← mul_sub]
    change n * |f u| = min _ |n * f u|
    rw [abs_mul, abs_of_pos hn, min_eq_right (mul_le_mul_of_nonneg_left (hcst u) hn.le)]
  · rw [VolumeComparison.error, size, show (test b t r).g.portLayout = b.dst from rfl]
    unfold n
    exact le_of_eq (by ring)

end judge

private lemma compact_bin {l r : PortLayout} (h : l = r) :
    ∃ b : Bin l r, b.dst.rad ≤ l.rad ∧ Fintype.card b.dst.port = 2 * Fintype.card l.port := by
  subst r
  refine ⟨Bin.trim l 0, ?_, ?_⟩
  · simpa [l.rad_nonneg] using Bin.rad_trim l 0
  · change Fintype.card (l.port × Bool) = _
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm]

variable {X : ThermalReg s.thermalScale} [Sound] {p q : Figure s X}

private lemma stamped_board (h : Stamped p q) :
    ∃ b : Board p.toSeries q.toSeries,
      ∀ i, (Fintype.card (b.bin i).dst.port : ℝ) = 2 * Fintype.card (X i) := by
  choose bin rad size using fun i => compact_bin (h.same i)
  refine ⟨⟨bin,p.rad.of_le fun i =>
    div_le_div_of_nonneg_right (rad i) (s.eps_pos i).le⟩, ?_⟩
  intro i
  obtain ⟨e,-⟩ := h.lp i
  rw [Fintype.card_congr e]
  exact_mod_cast size i

variable [VolumeComparison.DeviationBound] [Frames] [HasCellAction]

/-- Endpoint deficit at any strike bounded independently of strike,
on the scale of the square root of the register rate. -/
lemma Game.bridge (t : Game s v) (hX : X.Warm) (h : Stamped p q)
    (r : ℝ) {g : ℝ} (hg : 0 < g) :
    t.loss p q r ≤ 2000000 * (g + X.rate / g) := by
  obtain ⟨b,hb⟩ := stamped_board h
  have hrate : Tendsto (fun i => s.eps i ^ 2 * Real.log (2 * Fintype.card (X i)))
      s.U (𝓝 X.rate) := by
    have h' : Tendsto (fun i => s.eps i ^ 2 * Real.log (Fintype.card (X i)))
        s.U (𝓝 X.rate) := hX.hasRate
    have k := ((s.eps_zero.pow 2).mul_const (Real.log 2)).add h'
    rw [sq, zero_mul, zero_mul, zero_add] at k
    refine k.congr fun i => ?_
    rw [Real.log_mul (by norm_num) (by positivity), mul_add]
  have hrad : Tendsto (fun i => (b.bin i).dst.rad) s.U (𝓝 0) := by
    refine (b.rad.tendsto (fun i => div_nonneg (PortLayout.rad_nonneg _) (s.eps_pos i).le)).congr
      fun i => mul_div_cancel₀ _ (s.eps_pos i).ne'
  have he := ((((s.eps_zero.add_const g).add (hrate.div_const g)).add s.eps_zero).add
    hrad).const_mul 2000000
  rw [zero_add, add_zero, add_zero] at he
  have k := t.panel p q b r
  refine le_of_tendsto_of_tendsto k.average he ?_
  obtain ⟨C,hC⟩ := k.bounded
  filter_upwards [hC] with i hi
  exact bound_test (b.bin i) t.tight t.conic (h.lp i) (h.lq i) (hb i)
    (t.bath i) (s.side i) r hg C hi

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.Displacement
section

/-!
# Repeated displacement with shear handoffs
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat

open Presentation Circuit Filter Topology Tensor Tensor.Flat Places ShiftedLattice Figure

variable {ι : Type} {s : Season ι} {v : Profile}

open scoped unitInterval

/-! ## Extending aligned triples -/

def part (n : ℕ) : I := ⟨((n:ℝ)+1)⁻¹, inv_nonneg.mpr (by positivity),
  inv_le_one_of_one_le₀ (by simp)⟩

section
open CAT

variable {Z : Type*} [MetricSpace Z] [CAT.Space Z]

/-- A chain of equal straight steps can be prolonged backwards:
it suffices that the first two steps are straight together. -/
lemma link {p k d q : Z} (n : ℕ)
    (h : k = chord p d halfTime)
    (hd : d = chord k q (part n)) :
    k = chord p q (part (n+1)) := by
  -- both sides fixed points of the same strict contraction
  let w := chord p q (part (n+1))
  have hw : w = chord p (chord w q (part n)) halfTime := by
    have e := (chord_convexComb p q (part (n+1)) 1 (part n)).symm
    rw [chord_one] at e
    unfold w
    rw [e, chord_chord_tip]
    congr 1
    ext
    simp [Set.Icc.coe_convexComb, part]
    field_simp
    ring
  have he := dist_chord_tip p d (chord w q (part n)) halfTime
  rw [coe_halfTime, ← hw, ← h, hd] at he
  have he' := dist_chord_le k q w q (part n)
  rw [dist_self, mul_zero] at he'
  change k = w
  apply dist_le_zero.mp
  linarith only [he, he', mul_nonneg (part n).property.1 (dist_nonneg (x := k) (y := w))]

end

variable {X Y : ThermalReg s.thermalScale} [Sound] [Frames] [HasCellAction]

section

def Divides (m : Model s) (u : I) (p k q : Figure s X) : Prop :=
  k.pt m = CAT.chord (p.pt m) (q.pt m) u

namespace Divides
variable {m : Model s} {u : I} {p k q : Figure s X}

omit [Frames] [HasCellAction] in
lemma move (h : Divides m u p k q) (f : Figure s X → Figure s Y)
    (hf : ∀ x y, dist ((f x).pt m) ((f y).pt m) = dist (x.pt m) (y.pt m)) :
    Divides m u (f p) (f k) (f q) := by
  apply CAT.eq_chord
  · rw [hf, hf, h, CAT.dist_chord_left]
  · rw [hf, hf, h, CAT.dist_chord_right]

variable [Basic m]

lemma pad (h : Divides m u p k q) (z : Figure s Y) :
    Divides m u (p.prod z) (k.prod z) (q.prod z) :=
  h.move (·.prod z) (fun _ _ => Basic.dist_prod_right ..)

lemma prepend (h : Divides m u p k q) (z : Figure s Y) :
    Divides m u (z.prod p) (z.prod k) (z.prod q) :=
  h.move z.prod (fun _ _ => Basic.dist_prod_left ..)

lemma relabel (h : Divides m u p k q) (e : ∀ i, X i ≃ Y i) :
    Divides m u (p.relabel e) (k.relabel e) (q.relabel e) :=
  h.move (·.relabel e) (fun _ _ => Basic.dist_relabel ..)

end Divides
end

/-! ## Handoff at a tie -/

section

def regroup (X Y : ThermalReg s.thermalScale) (i : ι) :
    ((GateSystem.pair (((GateSystem.pair X X))) Y)) i ≃ ((GateSystem.pair X (((GateSystem.pair X Y))))) i := Equiv.prodAssoc ..

def rewire (c : ∀ i, Config (X i)) (Y : ThermalReg s.thermalScale) (i : ι) :
    ((GateSystem.pair X (((GateSystem.pair X Y))))) i ≃ ((GateSystem.pair X (((GateSystem.pair X Y))))) i :=
  (regroup X Y i).symm.trans <|
    ((c i).shear.prodCongr (Equiv.refl (Y i))).trans (regroup X Y i)

variable (m : Model s) [Basic m]

lemma shear_assoc (c : ∀ i, Config (X i)) (a d : Figure s X) (z : Figure s Y) :
    ((a.prod (d.prod z)).relabel (rewire c Y)).pt m =
      ((((a.prod d).relabel (fun i => (c i).shear)).prod z).relabel (regroup X Y)).pt m := by
  have ha : (((a.prod d).prod z).relabel (regroup X Y)).pt m = (a.prod (d.prod z)).pt m :=
    Basic.pt_assoc ..
  refine (Basic.relabel_congr ha.symm (rewire c Y)).trans ?_
  let e (i : ι) : ((GateSystem.pair (((GateSystem.pair X X))) Y)) i ≃ ((GateSystem.pair (((GateSystem.pair X X))) Y)) i :=
    (c i).shear.prodCongr (Equiv.refl (Y i))
  have he : (fun i => (regroup X Y i).trans (rewire c Y i)) =
      (fun i => (e i).trans (regroup X Y i)) := by
    funext i
    apply Equiv.ext
    intro u; simp [rewire, e]
  rw [Basic.pt_relabel_trans, he, ← Basic.pt_relabel_trans]
  apply Basic.relabel_congr
  refine (Basic.pt_relabel_prod ..).trans ?_
  exact Basic.prod_congr rfl (Basic.pt_relabel_refl _)

lemma handoff (h : Ridge m) (hX : X.Warm) (c : ∀ i, Config (X i))
    (x y : ℝ) {g : ℝ} (hg : 0 ≤ g) (z : Figure s Y) :
    let a := signed hX c x y
    let d := signed hX c x (y+g)
    let p := (signed hX c (x+g) (y+g)).prod z
    let k := (signed hX c (x+g) (y+g+g)).prod z
    ((d.prod p).relabel (rewire c Y)).pt m = (d.prod p).pt m ∧
    Divides m CAT.halfTime (a.prod p) (d.prod p) ((d.prod k).relabel (rewire c Y)) := by
  have hx : x ≤ x + g := by linarith
  dsimp only
  constructor
  · rw [shear_assoc]
    have ht := h.tie hX c hx (y+g)
    refine (Basic.relabel_congr (Basic.prod_congr ht.symm (Eq.refl (z.pt m))) _).trans ?_
    exact Basic.pt_assoc ..
  · have hc : Divides m CAT.halfTime
        (west hX c x (x+g) y (y+g))
        (west hX c x (x+g) (y+g) (y+g))
        (east hX c x (x+g) (y+g+g) (y+g)) := by
      have e := h.chord_chart hX c hx hx y (y+g) (y+g+g) (y+g) CAT.halfTime
      have rs w : ray w w CAT.halfTime = w := by unfold ray; ring
      have ry : ray y (y+g+g) CAT.halfTime = y+g := by
        rw [ray, CAT.coe_halfTime]; ring
      rw [h.toStraight.toTie.chart_east hX c hx (show y+g ≤ y+g+g by linarith),
        rs, rs, rs, ry, chart, ite_eq_left (show y ≤ y+g by linarith), chart, ite_eq_left le_rfl] at e
      exact e.symm
    have h' := (hc.pad z).relabel (regroup X Y)
    unfold Divides east west regroup at h'
    rw [Basic.pt_assoc, Basic.pt_assoc] at h'
    rw [Divides, shear_assoc]
    exact h'

end

/-! ## Keeping endpoint distance under control -/

section

/-- Keep two figures centered and keep track of their squared distance. -/
structure Near (m : Model s) (a b : Figure s X) (d : ℝ) : Prop where
  left : Core m a
  right : Core m b
  cost : dist (a.pt m) (b.pt m) ^ 2 = d

namespace Near

variable {m : Model s} [Basic m] {a b : Figure s X} {d : ℝ}

lemma relabel (h : Near m a b d) (e : ∀ i, X i ≃ Y i) :
    Near m (a.relabel e) (b.relabel e) d :=
  ⟨h.left.relabel _, h.right.relabel _, by rw [Basic.dist_relabel, h.cost]⟩

lemma prod {a' b' : Figure s Y} {d' : ℝ} (h : Near m a b d) (k : Near m a' b' d') :
    Near m (a.prod a') (b.prod b') (d+d') :=
  ⟨h.left.prod k.left, h.right.prod k.right, by
    rw [h.left.dist_prod_sq h.right k.left k.right, h.cost, k.cost]⟩

lemma step (h : Ridge m) (hX : X.Warm) (c : ∀ i, Config (X i)) (x y : ℝ) :
    Near m (signed hX c x y) (Figure.wire hX x) (X.rate/2 * (y-x)^2) := by
  refine ⟨h.signed_core .., (h.signed_core ..).congr (Basic.pt_signed_diag hX c _), ?_⟩
  rw [← Basic.pt_signed_diag hX c, h.dist_signed_sq, sub_self]
  ring

end Near
end

/-! ## Induction -/

namespace Game

/-- Repeating the step n+1 times. The train will run:
* from a product of the step's source with a fixed tail z;
* through the product of its target with z (on the cold chord);
* to a point q.

Total deficit thus accumulates. Moreover we carry along a
matched pair of stamps p', q', close to start and finish. -/
lemma train (t : Game s v) (hX : X.Warm) (c : ∀ i, Config (X i)) (x y : ℝ)
    {g : ℝ} (hg : 0 ≤ g) (r : ℝ) (n : ℕ) :
    let a := signed hX c x y
    let d := signed hX c x (y+g)
    ∃ (Y : ThermalReg s.thermalScale) (z : Figure s Y) (q p' q' : Figure s ((GateSystem.pair X Y))),
      ((GateSystem.pair X Y)).Warm ∧ ((GateSystem.pair X Y)).rate = (n+1:ℝ)*X.rate ∧
      Divides t.cold (part n) (a.prod z) (d.prod z) q ∧
      (n+1:ℝ)*t.loss a d r ≤ t.loss (a.prod z) q ((n+1:ℝ)*r) ∧
      Stamped p' q' ∧
      Near t.cold (a.prod z) p' ((n+1:ℝ)*(X.rate/2 * (y-x)^2)) ∧
      Near t.cold q q' ((n+1:ℝ)*(X.rate/2 * (y+g-x)^2)) := by
  have := t.basic_cold
  induction n generalizing x y with
  | zero =>
    intro a d
    let z : Figure s unitR := Figure.wire ThermalReg.warm_unit 0
    have hz : Core t.cold z := Core.of_origin (Basic.pt_wire_zero _)
    have zz : Near t.cold z z 0 := ⟨hz,hz,by simp⟩
    refine ⟨_, z, d.prod z, _, _, hX.pair ThermalReg.warm_unit, ?_, ?_, ?_,
      (Stamped.wire hX x).prod (Stamped.wire ThermalReg.warm_unit 0), ?_, ?_⟩
    · rw [(hX.hasRate.pair ThermalReg.hasRate_unit).rate]; simp
    · rw [Divides, show part 0 = 1 by ext; norm_num [part], CAT.chord_one]
    · rw [loss_prod_right]; simp
    · simpa using (Near.step t.ridge hX c x y).prod zz
    · simpa using (Near.step t.ridge hX c x (y+g)).prod zz
  | succ n ih =>
    obtain ⟨Y,z,u,p',q',hw,hr,hd,hl,hs,hp,hq⟩ := ih (x+g) (y+g)
    intro a d
    let w := Figure.wire hX x
    let p := (signed hX c (x+g) (y+g)).prod z
    let e := rewire c Y
    let N := (n.succ+1:ℝ)
    let q := (d.prod u).relabel e
    obtain ⟨ht,hmid⟩ := handoff t.cold t.ridge hX c x y hg z

    -- straightness
    have hlink : Divides t.cold (part (n+1)) (a.prod p) (d.prod p) q := by
      refine link n hmid ?_
      have hk := (hd.prepend d).relabel e
      unfold Divides at hk
      rwa [ht] at hk

    refine ⟨_, p, q, w.prod p', (w.prod q').relabel e, hX.pair hw, ?_, hlink, ?_,
      ((Stamped.wire hX x).prod hs).relabel_right e, ?_, ?_⟩
    · rw [(hX.hasRate.pair hw.hasRate).rate, hr]
      push_cast
      ring
    · -- loss bound
      have hsc : (part (n+1):ℝ)*(N*r) = r :=
        inv_mul_cancel_left₀ (show N ≠ 0 from by unfold N; positivity) _
      have hrem : (1-(part (n+1):ℝ))*(N*r) = (n+1:ℝ)*r := by
        rw [sub_mul, hsc]
        unfold N
        push_cast
        ring
      have hrewire (s') : t.loss (d.prod p) q s' = t.loss p u s' :=
        calc
          _ = t.loss ((d.prod p).relabel e) ((d.prod u).relabel e) s' :=
            t.loss_congr ht.symm rfl s'
          _ = _ := by rw [loss_relabel, loss_prod_left]
      refine le_trans ?_ (t.loss_chain hlink (N*r))
      rw [hsc, hrem, hrewire, loss_prod_right]
      rw [loss_slide] at hl
      refine le_trans ?_ (add_le_add le_rfl hl)
      push_cast
      exact le_of_eq (by ring)
    · convert (Near.step t.ridge hX c x y).prod hp using 1
      push_cast
      ring
    · convert ((Near.step t.ridge hX c x (y+g)).prod hq).relabel e using 1
      push_cast
      ring

/-- Deficit vanishes in a single ascending step. -/
lemma no_loss [VolumeComparison.DeviationBound] (t : Game s v) (hX : X.Warm) (c : ∀ i, Config (X i)) (x y : ℝ)
    {g : ℝ} (hg : 0 ≤ g) (r : ℝ) :
    t.loss (signed hX c x y) (signed hX c x (y+g)) r = 0 := by
  refine le_antisymm ?_ (t.loss_nonneg ..)
  by_contra! h
  -- Choose a train long enough to swamp the square-root slack.
  have ht : Tendsto (fun n : ℕ => Real.sqrt (n+1:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨n,hn⟩ := ((ht.atTop_mul_const h).eventually (eventually_gt_atTop (
    2000000 * (1 + X.rate) +
    2 * (Real.sqrt (X.rate/2 * (y-x)^2) + Real.sqrt (X.rate/2 * (y+g-x)^2))))).exists
  obtain ⟨Y,z,q,p',q',hw,hr,-,hl,hs,hp,hq⟩ := t.train hX c x y hg r n
  have pos : 0 < Real.sqrt (n+1:ℝ) := by positivity
  have H := hl.trans ((t.loss_bound ..).trans (add_le_add (t.bridge hw hs _ pos) le_rfl))
  have nn : 0 ≤ (n+1:ℝ) := by positivity
  have cost {a b : Figure s ((GateSystem.pair X Y))} {d : ℝ} (k : Near t.cold a b ((n+1:ℝ)*d)) :
      dist (a.pt t.cold) (b.pt t.cold) = Real.sqrt (n+1:ℝ) * Real.sqrt d := by
    rw [← Real.sqrt_mul nn, ← k.cost, Real.sqrt_sq dist_nonneg]
  have adj : ((GateSystem.pair X Y)).rate / Real.sqrt (n+1:ℝ) = Real.sqrt (n+1:ℝ) * X.rate := by
    rw [hr, div_eq_iff pos.ne', mul_right_comm (Real.sqrt _), ← sq, Real.sq_sqrt nn]
  rw [cost hp, cost hq, adj] at H
  have hc := mul_lt_mul_of_pos_left hn pos
  rw [← mul_assoc _ _ (t.loss ..), ← sq, Real.sq_sqrt nn] at hc
  exact (hc.trans_le H).ne (by ring)

/-- Either orientation. -/
lemma no_loss' [VolumeComparison.DeviationBound] (t : Game s v) (hX : X.Warm) (c : ∀ i, Config (X i))
    (x y y' r : ℝ) :
    t.loss (signed hX c x y) (signed hX c x y') r = 0 := by
  rcases le_total y y' with a | a
  · simpa using t.no_loss hX c x y (sub_nonneg.mpr a) r
  · rw [loss_reflect]
    simpa using t.no_loss hX c x y' (sub_nonneg.mpr a) (-r)

end Game

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat

theorem of_estimates [VolumeComparison.DeviationBound] : Agreement where
  agrees hv hc t _ b _ hX c x y y' r := by
    let game : Game _ _ := ⟨t, hv, hc, _, b⟩
    have k := game.agreement (game.no_loss' hX c x y y' r)
    exact k

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat

end
end
end
