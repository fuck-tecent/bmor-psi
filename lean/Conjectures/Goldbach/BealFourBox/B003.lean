import Mathlib
import Conjectures.Goldbach.BealFourBox.B000
import Conjectures.Goldbach.BealFourBox.B002
import Conjectures.Goldbach.BealFourBox.G000
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceJoint
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceView
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorFlat
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorLayout

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Cone.Price
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter
open scoped Classical
variable {L : PriceModel} {X Y : Type}
def Sector.rearSide (sign s : ℝ) : Finset Plane :=
  let x := (1 + max s 0)⁻¹
  { !₂[sign * x, x - 1], !₂[sign * x, -s * x] }
def Sector.rear (I : Sector) : Finset Plane :=
  insert (up (-1)) (Sector.rearSide 1 I.hi ∪ Sector.rearSide (-1) (-I.lo))
def Rows.backs (R : Rows X) (r : ℝ) : View Plane X :=
  (View.join (fun i => View.copies (R.tag i).rear (fun x => R.equiv x i))).map (r • ·)
theorem Rows.backs_has (R : Rows X) (r : ℝ) : (R.backs r).Has (up (-r)) id := by
  have h : r • up (-1) = up (-r) := by rw [← up_mul]; simp
  intro x y k
  exact R.equiv.injective (funext fun i => k _ h i (Finset.mem_insert_self ..))
theorem Rows.backs_separates (R : Rows X) (r : ℝ) : (R.backs r).Separates :=
  fun _ _ h => R.backs_has r (h _)
def Rows.base (R : Rows X) : ℝ :=
  ∑ i, Flat.width (insert 0 (R.tag i).rear) * Real.log (Nat.card (R.α i))
def Rows.drift (R : Rows X) (a : Plane) : ℝ :=
  ∑ i, (R.tag i).dot a * Real.log (Nat.card (R.α i))
def Env.drift (A : Env X) (a : Plane) : ℝ := A.rows.drift a
namespace Body
def ord (b : Body L X) : ℝ := L.price.real b.out.lay b.out.total
def backed [Finite X] (b : Body L X) (R : Rows X) (r : ℝ) : Body L X :=
  b + view L (R.backs r)
theorem sep_backed [Finite X] (b : Body L X) (R : Rows X) (r : ℝ) : (b.backed R r).Sep :=
  (sep_view (R.backs_separates r)).add_left b
def cost [Finite X] (b : Body L X) (A : Env X) : ℝ :=
  limUnder atTop (fun r => (b.backed A.rows r).ord - r * A.rows.base)
def FrameLE (b c : Body L X) (d : ℝ) : Prop :=
  ∀ ⦃Y : Type⦄ [Finite Y] [Nonempty Y] (f : Y → X) (s : Body L Y), s.Sep →
    (s + b.comap f).ord ≤ (s + c.comap f).ord + d
theorem FrameLE.trans {b c e : Body L X} {d d' : ℝ} (h : b.FrameLE c d) (k : c.FrameLE e d') :
    b.FrameLE e (d+d') := by
  intro Y _ _ f s hs
  rw [add_comm d, ← add_assoc]
  exact (h f s hs).trans (add_le_add (k f s hs) le_rfl)
theorem FrameLE.mono {b c : Body L X} {d d' : ℝ} (h : b.FrameLE c d) (hle : d ≤ d') :
    b.FrameLE c d' :=
  by
    intro Y _ _ f s hs
    exact (h f s hs).trans (add_le_add le_rfl hle)
theorem FrameLE.add_left {b c : Body L X} {d : ℝ} (h : b.FrameLE c d) (a : Body L X) :
    (a+b).FrameLE (a+c) d := by
  intro Y _ _ f s hs
  simp only [comap_add, ← add_assoc]
  exact h _ _ (hs.add_right _)
theorem FrameLE.add_right {b c : Body L X} {d : ℝ} (h : b.FrameLE c d) (a : Body L X) :
    (b+a).FrameLE (c+a) d := by
  rw [add_comm b,add_comm c]
  exact h.add_left a
theorem FrameLE.add {b c b' c' : Body L X} {d d' : ℝ} (h : b.FrameLE c d)
    (k : b'.FrameLE c' d') :
    (b+b').FrameLE (c+c') (d+d') :=
  (h.add_right _).trans (k.add_left _)
theorem FrameLE.comap {b c : Body L X} {d : ℝ} (h : b.FrameLE c d) (f : Y → X) :
    (b.comap f).FrameLE (c.comap f) d := by
  intro Z _ _ g s hs
  simpa only [comap_comap] using h (f ∘ g) s hs
inductive Slide {L : PriceModel} (t : ℝ) : {X : Type} → Body L X → Body L X → Body L X → Prop where
  | refl {X : Type} (b : Body L X) : Slide t b b b
  | add {X : Type} {b c e b' c' e' : Body L X} (h : Slide t b c e) (k : Slide t b' c' e') :
      Slide t (b+b') (c+c') (e+e')
  | comap {X Y : Type} {b c e : Body L X} (h : Slide t b c e) (f : Y → X) :
      Slide t (b.comap f) (c.comap f) (e.comap f)
  | shift {X : Type} {b c e : Body L X} (h : Slide t b c e) (a p : Plane) :
      Slide t (b.shift a) (c.shift p) (e.shift ((1-t) • a + t • p))
  | leg {X I : Type} [Finite I] {M₀ M₁ Mm : Leg L X} (f : I → X → L.K)
      (c₀ c₁ cm : I → L.K) (a p : Plane)
      (n₀ : ∀ i, c₀ i ≠ 0) (n₁ : ∀ i, c₁ i ≠ 0) (nm : ∀ i, cm i ≠ 0)
      (g₀ : M₀.Gen (fun i x => c₀ i * f i x))
      (g₁ : M₁.Gen (fun i x => c₁ i * f i x))
      (gm : Mm.Gen (fun i x => cm i * f i x))
      (h : ∀ i, Real.log (L.av (cm i)) =
        (1-t) * Real.log (L.av (c₀ i)) + t * Real.log (L.av (c₁ i))) :
      Slide t (M₀.atSite a) (M₁.atSite p) (Mm.atSite ((1-t) • a + t • p))
theorem slide_tap [Finite X] (t : ℝ) (f : X → Y) (a p : Plane) :
    Slide t (tap L a f) (tap L p f) (tap L ((1-t) • a + t • p) f) := by
  simpa using (Slide.refl (t := t) (tap L 0 f)).shift a p
theorem slide_sum {I : Type*} {t : ℝ} (s : Finset I) {b c e : I → Body L X}
    (h : ∀ i ∈ s, Slide t (b i) (c i) (e i)) :
    Slide t (∑ i ∈ s, b i) (∑ i ∈ s, c i) (∑ i ∈ s, e i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .refl _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))
def batch (b : Body L X) {n : ℕ} (s : Finset (Fin n → X)) : Body L s :=
  ∑ i : Fin n, b.comap (fun x => x.val i)
theorem Sep.batch [Finite X] {b : Body L X} (hb : b.Sep) {n : ℕ}
    (s : Finset (Fin n → X)) : (b.batch s).Sep := by
  simpa only [comap_sum,comap_comap,Body.batch,Function.comp_def] using
    (sep_pi (fun _ : Fin n => hb)).comap (Subtype.val_injective (p := (· ∈ s)))
end Body
end OAI.NumberTheory.Beal.Cone
end
end
end

-- OAI.NumberTheory.Beal.Cone.Costs
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open Body Filter
open scoped Classical Topology
class Costs : Prop where
  ord_eq {L : PriceModel} {X : Type} [Finite X] {b : Body L X} {t : Fam L.K X}
    (h : b.Gen t) : b.ord = L.price.real t.lay t.total
  total_ne_zero {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {b : Body L X}
    {t : Fam L.K X} (h : b.Gen t) (hb : b.Sep) : t.total ≠ 0
  ord_shift {L : PriceModel} {X : Type} [Finite X] (b : Body L X) (a : Plane) :
    (b.shift a).ord = b.ord
  ord_prod {L : PriceModel} {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    {b : Body L X} {c : Body L Y} (hb : b.Sep) (hc : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).ord = b.ord + c.ord
  ord_pi {L : PriceModel} {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {b : ∀ i, Body L (X i)}
    (hb : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, X i => x i)).ord = ∑ i, (b i).ord
  ord_equiv {L : PriceModel} {X Y : Type} [Finite X] [Finite Y]
    (b : Body L Y) (e : X ≃ Y) : (b.comap e).ord = b.ord
  ord_mono {L : PriceModel} {X : Type} [Finite X] [Nonempty X]
    {b c : Body L X} (hb : b.Sep) (h : b ≤ c) : b.ord ≤ c.ord
  tendsto_cost {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {b : Body L X}
    (R : Rows X) (hb : b.Sep) :
    Tendsto (fun r => (b.backed R r).ord - r * R.base) atTop (𝓝 (b.cost R.env))
  cost_le_stage {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {b : Body L X}
    (R : Rows X) (hb : b.Sep) {r : ℝ} (hr : 0 ≤ r) :
    b.cost R.env ≤ (b.backed R r).ord - r * R.base
  cost_shift {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {b : Body L X}
    (A : Env X) (hb : b.Sep) (a : Plane) :
    (b.shift a).cost A = b.cost A + A.drift a
  drift (L : PriceModel) {X : Type} [Finite X] [Nonempty X] (R : Rows X) (a : Plane) :
    R.env.drift a = R.drift a
  drift_mix {X : Type} [Finite X] [Nonempty X] (A : Env X) (s t : ℝ) (a p : Plane) :
    A.drift (s • a + t • p) = s * A.drift a + t * A.drift p
  cost_tap_zero (L : PriceModel) {X : Type} [Finite X] [Nonempty X] (A : Env X) :
    (tap L 0 id).cost A = 0
  cost_iso {L : PriceModel} {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    {A : Env X} {B : Env Y} {e : X ≃ Y} {b : Body L Y} (he : A.IsIso B e) (hb : b.Sep) :
    (b.comap e).cost A = b.cost B
  cost_prod {L : PriceModel} {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    {b : Body L X} {c : Body L Y} (A : Env X) (B : Env Y) (hb : b.Sep) (hc : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).cost (A.prod B) = b.cost A + c.cost B
  cost_pi {L : PriceModel} {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {b : ∀ i, Body L (X i)}
    (A : ∀ i, Env (X i)) (hb : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, X i => x i)).cost (.pi A)
      = ∑ i, (b i).cost (A i)
  cost_atom (L : PriceModel) (X : Type) [Finite X] [Nonempty X] (I : Sector)
    {S : Finset Plane} (hs : S.Nonempty) :
    (taps L S id).cost (.atom I X) = I.w S * Real.log (Nat.card X)
  cost_taps_le {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X] {b : Body L X}
    {A : Env X} {I : Sector} {S : Finset Plane} {f : X → Y} (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L S f ≤ b) (T : Finset Plane)
    (c : Y → ℝ)
    (hc : ∀ y : Finset Y, (y : Set Y) ⊆ Set.range f → ∑ z ∈ y, Real.exp (-c z) ≤ 1) :
    (b + taps L T f).cost A ≤ b.cost A +
      (I.w (S ∪ T) - I.w S) * ((∑' x, c (f x)) / Nat.card X)
  cost_taps_eq {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X] {b : Body L X}
    {A : Env X} {I : Sector} {S : Finset Plane} {f : X → Y} (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L S f ≤ b) (T : Finset Plane)
    (ht : ∀ s ∈ I, ∀ a ∈ T, temp s a ≤ topTemp S s) :
    (b + taps L T f).cost A = b.cost A
  free_low {L : PriceModel} {X : Type} [Finite X] {b : Body L X} (hb : b.Sep) (I : Sector) :
    ∃ h : ℝ, ∀ {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y} {f : Y → X},
      A.Typed I f → ∀ c : Body L Y, (c + b.comap f).Sep → ∀ T : Finset Plane,
      (∀ a ∈ T, ∀ s ∈ I, temp s a ≤ h) →
      (c + b.comap f + taps L T f).cost A = (c + b.comap f).cost A
  cost_slide {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {t : ℝ} {b₀ b₁ bm : Body L X}
    (A : Env X) (h : Slide t b₀ b₁ bm) (ht : t ∈ Set.Icc 0 1)
    (h₀ : b₀.Sep) (h₁ : b₁.Sep) (hm : bm.Sep) :
    bm.cost A ≤ (1-t) * b₀.cost A + t * b₁.cost A
  ord_slide {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {t : ℝ} {b₀ b₁ bm : Body L X}
    (h : Slide t b₀ b₁ bm) (ht : t ∈ Set.Icc 0 1)
    (h₀ : b₀.Sep) (h₁ : b₁.Sep) (hm : bm.Sep) :
    bm.ord ≤ (1-t) * b₀.ord + t * b₁.ord
  wire {L : PriceModel} {X Y I : Type} [Finite X] [Fintype I]
    {M : Leg L X} {f : I → X → L.K} (hg : M.Gen f) (v : X → Y)
    (hv : ∀ x x', v x = v x' → ∀ i, f i x = f i x')
    (s : I → ℝ) (hs : ∀ i x, L.av (f i x) ≤ Real.exp (-s i))
    {a p : Plane} (hne : a ≠ p) :
    (tap L a v + M.atSite p).FrameLE (tap L a v)
      (dist a p * Real.log (∑ i, Real.exp (-s i / dist a p)))
  leg_discount {L : PriceModel} {X : Type} {M N : Leg L X}
    (a : Plane) (u : L.K) (hu : u ≠ 0)
    (h : ∀ f ∈ M.space, u • f ∈ N.space) :
    (M.atSite a).FrameLE (N.atSite a) (-Real.log (L.av u))
  ord_diag_le {L : PriceModel} {X I : Type} [Fintype X] [Nonempty X]
    [Fintype I] [Nonempty I] [DecidableEq I]
    (M : Leg L X) (f g : I → X → L.K) (d : I → L.K)
    (hf : ∀ i, f i ∈ M.space)
    (hg : ∀ i x, g i x ∈ L.int)
    (hd : ∀ i, d i ≠ 0)
    (h : ∀ i j, ∑ x, g i x * f j x = if i = j then d i else 0)
    {a p : Plane} (hne : a ≠ p) :
    dist a p * Real.log (∑ i, Real.exp (Real.log (L.av (d i)) / dist a p)) ≤
      (tap L a id + M.atSite p).ord
  cost_ge_ord {L : PriceModel} {X : Type} [Finite X] [AddCommGroup X]
    (b : Body L X) (I : Sector) (p : Plane) (ε : ℝ)
    (hzero : b + tap L 0 id ≤ b)
    (hle : b ≤ tap L 0 id + tap L p id)
    (hshear : (b.comap Prod.fst + b.comap (fun x : X × X => x.1 + x.2)).FrameLE
      (b.comap Prod.fst + b.comap Prod.snd) ε) :
    b.ord ≤ b.cost (.atom I X)
      + (dist 0 p - I.w {0, p}) * Real.log (Nat.card X) + ε
  ord_batch_le {L : PriceModel} {X : Type} [Finite X] [Nonempty X] (b : Body L X)
    (R : Rows X) (r : ℝ) {n : ℕ} {s : Finset (Fin n → X)} (hs : s.Nonempty) :
    ((b.backed R r).batch s).ord ≤ n * (b.backed R r).ord
  concentration {L : PriceModel} {X : Type} [Fintype X] [Nonempty X]
    {b : Body L X} (R : Rows X) (hb : b.Sep) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∃ (n : ℕ) (s : Finset (Fin n → X)),
      0 < n ∧ s.Nonempty ∧
      n * ((b.backed R r).ord - ε) ≤ ((b.backed R r).batch s).ord ∧
      ∀ w ∈ s, ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
        ∑ i, f (w i) ≤ n * (1+ε) * ((∑ x, f x) / Nat.card X)
variable [Costs]
variable {L : PriceModel} {X Y : Type} {b c : Body L X}
theorem Body.frameLE_of_le (h : b ≤ c) : b.FrameLE c 0 := by
  intro Y _ _ f s hs
  rw [add_zero]
  exact Costs.ord_mono (hs.add_right _) (add_le_add le_rfl (comap_mono h f))
theorem Body.FrameLE.shift {d : ℝ} (h : b.FrameLE c d) (a : Plane) :
    (b.shift a).FrameLE (c.shift a) d := by
  intro Y _ _ f s hs
  have k := h f _ (hs.shift (-a))
  rw [← Costs.ord_shift (_ + b.comap f) a, ← Costs.ord_shift (_ + c.comap f) a] at k
  simpa using k
variable [Finite X] [Nonempty X]
omit [Costs] in
theorem Body.FrameLE.stage {d : ℝ} (h : b.FrameLE c d) (R : Rows X) (r : ℝ) :
    (b.backed R r).ord ≤ (c.backed R r).ord + d := by
  simpa only [comap_id, backed, add_comm (view L _)] using
    h id _ (sep_view (R.backs_separates r))
theorem Body.FrameLE.cost {d : ℝ} (h : b.FrameLE c d) (A : Env X)
    (hb : b.Sep) (hc : c.Sep) : b.cost A ≤ c.cost A + d := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  refine le_of_tendsto_of_tendsto' (Costs.tendsto_cost R hb)
    ((Costs.tendsto_cost R hc).add_const d) ?_
  intro r
  rw [sub_add_eq_add_sub]
  exact sub_le_sub_right (h.stage R r) _
theorem Costs.cost_mono (A : Env X) (hb : b.Sep) (hc : c.Sep) (h : b ≤ c) :
    b.cost A ≤ c.cost A := by
  simpa using (frameLE_of_le h).cost A hb hc
theorem Costs.drift_tap (L : PriceModel) (A : Env X) (a : Plane) :
    (tap L a id).cost A = A.drift a := by
  simpa [cost_tap_zero] using cost_shift A (sep_tap (L := L) 0) a
end OAI.NumberTheory.Beal.Cone
end
end
end

-- OAI.NumberTheory.Beal.Cone.Geometry
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open MeasureTheory ProbabilityTheory
open Filter Topology
open OAI.NumberTheory.Transcendence.Tensor.Flat
open scoped RealInnerProductSpace Classical
variable {S T : Finset Plane} {a : Plane}
theorem continuous_temp (a : Plane) : Continuous (fun s => temp s a) := by
  unfold temp; fun_prop
theorem continuous_topTemp (S : Finset Plane) : Continuous (topTemp S) := by
  by_cases h : S.Nonempty
  · unfold topTemp; simp only [dite_eq_left h]
    exact Continuous.finset_sup'_apply (f := fun a s => temp s a) h fun _ _ => continuous_temp _
  · unfold topTemp; simp only [dite_eq_right h]; exact continuous_const
@[simp] theorem topTemp_empty (s) : topTemp ∅ s = 0 := by simp [topTemp]
@[simp] theorem topTemp_singleton (a s) : topTemp {a} s = temp s a := by simp [topTemp]
theorem topTemp_insert (h : S.Nonempty) (a s) :
    topTemp (insert a S) s = max (temp s a) (topTemp S s) := by
  rw [topTemp, topTemp, dite_eq_left (Finset.insert_nonempty ..), dite_eq_left h, Finset.sup'_insert h]
@[simp] theorem topTemp_pair (a b s) : topTemp {a,b} s = max (temp s a) (temp s b) :=
  by rw [topTemp_insert (Finset.singleton_nonempty _), topTemp_singleton]
theorem le_topTemp (ha : a ∈ S) (s) : temp s a ≤ topTemp S s := by
  rw [topTemp, dite_eq_left ⟨_, ha⟩]
  exact Finset.le_sup' _ ha
theorem topTemp_le (h : S.Nonempty) {s c} (hc : ∀ a ∈ S, temp s a ≤ c) :
    topTemp S s ≤ c := by
  rw [topTemp, dite_eq_left h]
  exact Finset.sup'_le _ _ hc
theorem topTemp_mono (h : S.Nonempty) (ht : S ⊆ T) (s) : topTemp S s ≤ topTemp T s :=
  topTemp_le h fun _ ha => le_topTemp (ht ha) s
private def half (S : Finset Plane) : Plane → ℝ :=
  ({g : Plane | 0 < g 1} : Set Plane).indicator (Cap.support S)
private lemma wt_top (S : Finset Plane) (g : Plane) :
    (ENNReal.ofReal (√(2 * Real.pi) * g 1)).toReal * topTemp S (g 0 / g 1) =
      √(2 * Real.pi) * half S g := by
  simp only [half, Set.indicator, Set.mem_ofPred_eq]
  split
  · rename_i hg
    rw [ENNReal.toReal_ofReal (by positivity), mul_assoc, Cap.support, topTemp]
    congr 1
    split
    · rw [Finset.mul₀_sup' hg.le]
      congr 1
      ext a
      rw [temp, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply]
      field_simp
    · simp
  · rename_i hg
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hg))]
    simp
private lemma half_integrable (S) : Integrable (half S) Cap.μ :=
  (Cap.integrable S).indicator (measurableSet_lt measurable_const (by fun_prop))
theorem integrable_topTemp (S : Finset Plane) : Integrable (topTemp S) slopeVol := by
  rw [slopeVol, integrable_map_measure (continuous_topTemp S).aestronglyMeasurable (by fun_prop),
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [Function.comp_apply, smul_eq_mul, wt_top]
  exact (half_integrable S).const_mul _
private lemma integral_half (S) :
    (∫ s, topTemp S s ∂slopeVol) = √(2 * Real.pi) * ∫ g, half S g ∂Cap.μ := by
  rw [slopeVol, integral_map (by fun_prop) (continuous_topTemp S).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [smul_eq_mul, wt_top, integral_const_mul]
private lemma half_add (S) : ∀ᵐ g ∂Cap.μ,
    half S g + half (S.image (-·)) (-g) = Cap.support S g := by
  have hu : up 1 ≠ 0 := by
    intro h
    have := congrArg (fun x : Plane => x 1) h
    simp [up] at this
  filter_upwards [Cap.projection_ae hu] with g hg
  have h : Cap.support (S.image (-·)) (-g) = Cap.support S g := by
    simp [Cap.support, Finset.sup'_image]
  simp [up, PiLp.inner_apply] at hg
  rcases lt_or_gt_of_ne hg with hg|hg
  · simp [half, Set.indicator, hg, hg.not_gt, h]
  · simp [half, Set.indicator, hg, hg.not_gt]
theorem width_eq_integral_add (S) :
    OAI.NumberTheory.Transcendence.Tensor.Flat.width S =
      (∫ s, topTemp S s ∂slopeVol) + ∫ s, topTemp (S.image (-·)) s ∂slopeVol := by
  rw [Cap.width_eq, integral_half, integral_half, ← mul_add]
  have m : MeasurePreserving (fun g => -g) Cap.μ Cap.μ :=
    ⟨by fun_prop, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  let T := S.image (-·)
  have e : (∫ g, half T (-g) ∂Cap.μ) = ∫ g, half T g ∂Cap.μ := by
    rw [← integral_map (f := half T) m.measurable.aemeasurable
      (by rw [m.map_eq]; exact (half_integrable T).aestronglyMeasurable), m.map_eq]
  have i : Integrable (fun g => half T (-g)) Cap.μ :=
    (m.integrable_comp (half_integrable T).aestronglyMeasurable).mpr (half_integrable T)
  rw [← e, ← integral_add (half_integrable S) i]
  exact congrArg _ (integral_congr_ae (half_add S)).symm
lemma integrable_temp (a : Plane) : Integrable (fun s => temp s a) slopeVol :=
  (integrable_topTemp {a}).congr (.of_forall (topTemp_singleton a))
lemma integral_abs_temp (a : Plane) : ∫ s, |temp s a| ∂slopeVol = ‖a‖ := by
  rw [← dist_zero_right, ← Cap.width_pair, width_eq_integral_add,
    ← integral_add (integrable_topTemp _) (integrable_topTemp _)]
  refine integral_congr_ae (.of_forall (fun s => ?_))
  simp
instance : IsProbabilityMeasure slopeVol := by
  have h := integral_abs_temp (up 1)
  simp only [temp_up] at h
  simp [up, Measure.real] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩
lemma integrable_slope_sub (u : ℝ) : Integrable (fun s => u-s) slopeVol := by
  simpa [temp, sub_eq_add_neg, add_comm] using integrable_temp !₂[-1,u]
lemma integral_abs_sub (u : ℝ) :
    ∫ s, |u-s| ∂slopeVol = √(1+u^2) := by
  have e := integral_abs_temp !₂[-1,u]
  rw [EuclideanSpace.norm_eq] at e
  simpa [temp, sub_eq_add_neg, add_comm, Fin.sum_univ_two] using e
private lemma normDeriv (u : ℝ) : HasDerivAt (fun x => √(1+x^2)) (u / √(1+u^2)) u := by
    convert (((hasDerivAt_id' u).fun_pow 2).const_add 1).sqrt (by positivity) using 1
    norm_num
    field_simp
private lemma cdf_aux (u : ℝ) {B : Set ℝ} (m : MeasurableSet B) (lo : Set.Iio u ⊆ B)
    (hi : B ⊆ Set.Iic u) :
    slopeVol.real B = (1 + u / √(1+u^2)) / 2 := by
  let k := 2 * slopeVol.real B - 1
  have bound (x : ℝ) :
      √(1+u^2) + k*(x-u) ≤ √(1+x^2) := by
    let f := B.indicator (fun _ => 2*(x-u))
    have i : Integrable f slopeVol := (integrable_const _).indicator m
    have e : k*(x-u) = ∫ s, f s - (x-u) ∂slopeVol := by
      rw [integral_sub i (integrable_const _), integral_indicator m]
      simp [k]; ring
    have j : Integrable (fun s => f s - (x-u)) slopeVol := i.sub (integrable_const _)
    rw [e, ← integral_abs_sub, ← integral_abs_sub,
      ← integral_add (integrable_slope_sub u).abs j]
    refine integral_mono ((integrable_slope_sub u).abs.add j) (integrable_slope_sub x).abs ?_
    intro s
    change |u-s| + (f s - (x-u)) ≤ |x-s|
    unfold f
    by_cases hs : s ∈ B
    · rw [abs_of_nonneg (sub_nonneg.mpr (hi hs)), Set.indicator_of_mem hs]
      linarith [le_abs_self (x-s)]
    · have us : u ≤ s := le_of_not_gt (fun h => hs (lo h))
      rw [abs_of_nonpos (sub_nonpos.mpr us), Set.indicator_of_notMem hs]
      linarith [neg_le_abs (x-s)]
  have h : IsLocalMin (fun x => √(1+x^2) - k*x) u := by
    exact .of_forall (fun x => by dsimp; linarith [bound x])
  have := h.hasDerivAt_eq_zero ((normDeriv u).sub ((hasDerivAt_id' u).const_mul k))
  unfold k at this
  linarith
theorem slopeVol_Iic (u : ℝ) :
    slopeVol.real (Set.Iic u) = (1 + u / √(1+u^2)) / 2 :=
  cdf_aux u measurableSet_Iic Set.Iio_subset_Iic_self (le_refl _)
theorem slopeVol_Iio (u : ℝ) :
    slopeVol.real (Set.Iio u) = (1 + u / √(1+u^2)) / 2 :=
  cdf_aux u measurableSet_Iio (le_refl _) Set.Iio_subset_Iic_self
theorem slopeVol_Icc {l h : ℝ} (le : l ≤ h) :
    slopeVol.real (Set.Icc l h) = (h / √(1+h^2) - l / √(1+l^2)) / 2 := by
  rw [← Set.Iic_sdiff_Iio, measureReal_sdiff, slopeVol_Iic, slopeVol_Iio]
  · ring
  · exact Set.Iio_subset_Iic_iff.mpr le
  · exact measurableSet_Iio
instance : NullSingletonClass slopeVol where
  measure_singleton x := by
    simpa [measureReal_eq_zero_iff] using slopeVol_Icc (le_refl x)
namespace Sector
theorem mass_eq (I : Sector) : I.mass =
    (I.hi / √(1+I.hi^2) - I.lo / √(1+I.lo^2)) / 2 :=
  slopeVol_Icc I.lt.le
theorem mass_mvt (I : Sector) :
    ∃ s ∈ I, I.mass = (I.hi-I.lo)/(2*√(1+s^2)^3) := by
  have d (x : ℝ) : HasDerivAt (fun y => y / √(1+y^2)) (1 / √(1+x^2)^3) x := by
    have sq : √(1+x^2)^2 = 1+x^2 := Real.sq_sqrt (by positivity)
    convert! (hasDerivAt_id' x).fun_div (normDeriv x) (by positivity) using 1
    field_simp
    linarith
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope _ _ I.lt
    (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => d x)
  refine ⟨s, ⟨hs.1.le, hs.2.le⟩, ?_⟩
  rw [mass_eq, ← (eq_div_iff (sub_ne_zero.mpr I.lt.ne')).mp he]
  ring
lemma mass_pos (I : Sector) : 0 < I.mass := by
  obtain ⟨s, _, he⟩ := I.mass_mvt
  rw [he]
  have := sub_pos.mpr I.lt
  positivity
lemma mass_le_sub (I : Sector) : I.mass ≤ I.hi-I.lo := by
  obtain ⟨s, _, he⟩ := I.mass_mvt
  rw [he]
  exact div_le_self (sub_nonneg.mpr I.lt.le) (one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ (Real.one_le_sqrt.mpr (by nlinarith))))
lemma mass_le_one (I : Sector) : I.mass ≤ 1 := measureReal_le_one
end Sector
instance : Measure.IsOpenPosMeasure slopeVol := by
  constructor
  rintro s hs ⟨x,hx⟩
  obtain ⟨b,hb,h⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hx))
  have pos := (Sector.mk x b hb).mass_pos
  exact (lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp pos).1 (measure_mono h)).ne'
namespace Sector
variable {I J : Sector}
lemma isCompact (I : Sector) : IsCompact (I : Set ℝ) := isCompact_Icc
lemma isClosed (I : Sector) : IsClosed (I : Set ℝ) := isClosed_Icc
lemma measurableSet (I : Sector) : MeasurableSet (I : Set ℝ) := measurableSet_Icc
lemma mass_mono (h : I ≤ J) : I.mass ≤ J.mass := measureReal_mono h
lemma mass_add (h : I.hi = J.lo) : (I ⊔ J).mass = I.mass + J.mass := by
  rw [mass_eq, mass_eq, mass_eq, lo_sup, hi_sup, min_eq_left (h ▸ I.lt.le),
    max_eq_right (h ▸ J.lt.le), h]
  ring
variable {f g : ℝ → ℝ}
lemma width_congr (h : ∀ s ∈ I, f s = g s) : I.width f = I.width g :=
  setIntegral_congr_fun I.measurableSet h
lemma width_nonneg (h : ∀ s ∈ I, 0 ≤ f s) : 0 ≤ I.width f :=
  setIntegral_nonneg I.measurableSet h
lemma width_mono (h : ∀ s ∈ I, f s ≤ g s) (hf : Continuous f := by first | exact continuous_temp _ | exact continuous_topTemp _ | fun_prop)
    (hg : Continuous g := by first | exact continuous_temp _ | exact continuous_topTemp _ | fun_prop) : I.width f ≤ I.width g :=
  setIntegral_mono_on (hf.continuousOn.integrableOn_compact I.isCompact)
    (hg.continuousOn.integrableOn_compact I.isCompact) I.measurableSet h
lemma width_mono_set (h : I ≤ J) (p : ∀ s ∈ J, 0 ≤ f s) (hf : Continuous f := by first | exact continuous_temp _ | exact continuous_topTemp _ | fun_prop) :
    I.width f ≤ J.width f :=
  setIntegral_mono_set (hf.continuousOn.integrableOn_compact J.isCompact)
    ((ae_restrict_mem J.measurableSet).mono p) (.of_forall h)
variable (I)
@[simp] lemma width_const (c : ℝ) : I.width (fun _ => c) = I.mass * c := by
  simp [width, mass]
lemma width_add (hf : Continuous f := by first | exact continuous_temp _ | exact continuous_topTemp _ | fun_prop) (hg : Continuous g := by first | exact continuous_temp _ | exact continuous_topTemp _ | fun_prop) :
    I.width (fun s => f s + g s) = I.width f + I.width g :=
  integral_add (hf.continuousOn.integrableOn_compact I.isCompact)
    (hg.continuousOn.integrableOn_compact I.isCompact)
lemma width_sub (hf : Continuous f := by first | exact continuous_temp _ | exact continuous_topTemp _ | fun_prop) (hg : Continuous g := by first | exact continuous_temp _ | exact continuous_topTemp _ | fun_prop) :
    I.width (fun s => f s - g s) = I.width f - I.width g :=
  integral_sub (hf.continuousOn.integrableOn_compact I.isCompact)
    (hg.continuousOn.integrableOn_compact I.isCompact)
lemma width_neg : I.width (fun s => -f s) = -I.width f := integral_neg _
lemma width_const_mul (c : ℝ) : I.width (fun s => c * f s) = c * I.width f :=
  integral_const_mul ..
lemma width_eq_interval :
    I.width f = ∫ s in I.lo..I.hi, f s ∂slopeVol := by
  rw [intervalIntegral.integral_of_le I.lt.le]
  exact integral_Icc_eq_integral_Ioc
lemma width_split (h : I.hi = J.lo) (hf : Continuous f := by first | exact continuous_temp _ | exact continuous_topTemp _ | fun_prop) :
    (I ⊔ J).width f = I.width f + J.width f := by
  rw [width_eq_interval, width_eq_interval, width_eq_interval, lo_sup, hi_sup,
    min_eq_left (h ▸ I.lt.le), max_eq_right (h ▸ J.lt.le), h,
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
lemma width_max_add_min (hf : Continuous f := by first | exact continuous_temp _ | exact continuous_topTemp _ | fun_prop) (hg : Continuous g := by first | exact continuous_temp _ | exact continuous_topTemp _ | fun_prop) :
    I.width (fun s => max (f s) (g s)) + I.width (fun s => min (f s) (g s)) =
      I.width f + I.width g := by
  rw [← width_add, ← width_add]
  simp [max_add_min]
lemma dot_add (a b : Plane) : I.dot (a + b) = I.dot a + I.dot b := by
  simp only [dot, temp_add]
  exact width_add I
@[simp] lemma dot_zero : I.dot 0 = 0 := by simp [dot]
lemma dot_neg (a : Plane) : I.dot (-a) = -I.dot a := by simp [dot, width_neg]
lemma dot_sub (a b : Plane) : I.dot (a - b) = I.dot a - I.dot b := by
  simp [sub_eq_add_neg, dot_add, dot_neg]
lemma dot_smul (c : ℝ) (a : Plane) : I.dot (c • a) = c * I.dot a := by
  simp [dot, width_const_mul]
@[simp] lemma dot_up (c : ℝ) : I.dot (up c) = I.mass * c := by simp [dot]
@[simp] lemma w_empty : I.w ∅ = 0 := by
  unfold w
  rw [funext topTemp_empty, width_const, mul_zero]
@[simp] lemma w_singleton (a : Plane) : I.w {a} = I.dot a :=
  I.width_congr fun s _ => topTemp_singleton a s
lemma w_insert (h : S.Nonempty) (a) :
    I.w (insert a S) = I.width (fun s => max (temp s a) (topTemp S s)) :=
  I.width_congr fun s _ => topTemp_insert h a s
lemma w_pair (a b : Plane) :
    I.w {a,b} = I.width (fun s => max (temp s a) (temp s b)) :=
  I.width_congr fun s _ => topTemp_pair a b s
lemma w_le_of_forall (h : ∀ s ∈ I, topTemp S s ≤ topTemp T s) : I.w S ≤ I.w T :=
  width_mono h
lemma w_mono (h : S.Nonempty) (ht : S ⊆ T) : I.w S ≤ I.w T :=
  w_le_of_forall I fun s _ => topTemp_mono h ht s
lemma dot_le_w (h : a ∈ S) : I.dot a ≤ I.w S :=
  width_mono fun s _ => le_topTemp h s
lemma w_nonneg (h : 0 ∈ S) : 0 ≤ I.w S := by simpa using I.dot_le_w h
lemma w_pair_sub (a b : Plane) :
    I.w {a,b} - I.dot b = I.w {a-b, 0} := by
  rw [w_pair, dot, ← width_sub I ((continuous_temp a).max (continuous_temp b)) (continuous_temp b), w_pair]
  simp [← max_sub_sub_right]
lemma w_pair_sub_le_dist (a b : Plane) :
    I.w {a,b} - I.dot b ≤ dist a b := by
  rw [dist_eq_norm, ← integral_abs_temp, w_pair_sub, w_pair]
  simp only [temp_zero]
  exact le_trans
    (width_mono (g := fun s => |temp s (a-b)|) (fun _ _ => max_le (le_abs_self _) (abs_nonneg _))
      ((continuous_temp (a-b)).max continuous_const) (continuous_temp (a-b)).abs)
    (setIntegral_le_integral (integrable_temp _).abs (.of_forall fun _ => abs_nonneg _))
lemma w_split (h : I.hi = J.lo) : (I ⊔ J).w S = I.w S + J.w S := width_split I h
lemma dot_split (h : I.hi = J.lo) : (I ⊔ J).dot a = I.dot a + J.dot a := width_split I h
end Sector
end OAI.NumberTheory.Beal.Cone
end
end
end

-- OAI.NumberTheory.Beal.Cone.Rear
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
open MeasureTheory Filter Topology
variable {I J : Sector} {S T : Finset Plane} {r : ℝ}
def tail (I : Sector) (r : ℝ) := I.rear.image (r • ·)
theorem mem_tail (I : Sector) (r : ℝ) : up (-r) ∈ tail I r :=
  Finset.mem_image.mpr ⟨_,Finset.mem_insert_self ..,by rw [← up_mul]; simp⟩
private theorem rear_ne (I : Sector) : I.rear.Nonempty :=
  Finset.insert_nonempty ..
theorem tail_ne (I : Sector) (r : ℝ) : (tail I r).Nonempty := ⟨_,mem_tail I r⟩
private theorem top_union (hs : S.Nonempty) (ht : T.Nonempty) (s) :
    topTemp (S ∪ T) s = max (topTemp S s) (topTemp T s) := by
  simp only [topTemp,dite_eq_left hs,dite_eq_left ht,dite_eq_left (hs.mono (Finset.subset_union_left
    (s₂ := T))),Finset.sup'_union hs ht]
private theorem top_smul (hr : 0 ≤ r) (hs : S.Nonempty) (s) :
    topTemp (S.image (r • ·)) s = r * topTemp S s := by
  rw [topTemp,topTemp,dite_eq_left hs,dite_eq_left (hs.image _),Finset.sup'_image,
    Finset.mul₀_sup' hr]
  simp
private theorem neg_tail (I : Sector) (r : ℝ) :
    (tail I r).image (-·) = (I.rear.image (-·)).image (r • ·) := by
  simp only [tail, Finset.image_image, Function.comp_def, smul_neg]
theorem width_smul (hr : 0 ≤ r) (hs : S.Nonempty) :
    Flat.width (S.image (r • ·)) = r * Flat.width S := by
  have e : (S.image (r • ·)).image (-·) = (S.image (-·)).image (r • ·) := by
    simp only [Finset.image_image, Function.comp_def, smul_neg]
  rw [width_eq_integral_add,width_eq_integral_add,e,
    funext (top_smul hr hs),funext (top_smul hr (hs.image (-·))),
    integral_const_mul,integral_const_mul,mul_add]
theorem width_zero_tail (hr : 0 ≤ r) :
    Flat.width (insert 0 (tail I r)) = r * Flat.width (insert 0 I.rear) := by
  simpa [tail] using width_smul hr (Finset.insert_nonempty 0 I.rear)
theorem width_mono (hs : S.Nonempty) (h : S ⊆ T) : Flat.width S ≤ Flat.width T := by
  rw [width_eq_integral_add,width_eq_integral_add]
  exact add_le_add
    (integral_mono (integrable_topTemp _) (integrable_topTemp _) (topTemp_mono hs h))
    (integral_mono (integrable_topTemp _) (integrable_topTemp _)
      (topTemp_mono (hs.image _) (Finset.image_subset_image h)))
private def x (u : ℝ) := (1 + max u 0)⁻¹
private theorem xpos (u : ℝ) : 0 < x u := by unfold x; positivity
private theorem xanti : Antitone x :=
  fun _ _ h => inv_anti₀ (by positivity) (add_le_add le_rfl (max_le_max h le_rfl))
private def high (s u : ℝ) := (s-u) * x u
private def low (s u : ℝ) := -(s+1) * x u + 1
private theorem hi_eq (s u : ℝ) :
    high s u = (s+1 + max 0 (-u)) * x u + (-1) := by
  have he : max 0 (-u) = max u 0 - u := by rw [← max_sub_sub_right]; simp
  rw [he]
  have k : (1 + max u 0) * x u = 1 := mul_inv_cancel₀ (by positivity)
  unfold high; linear_combination -k
private theorem x_bound (u : ℝ) : x u - 1 ≤ -u * x u := by
  have k := hi_eq 0 u
  unfold high at k
  linear_combination -k + mul_nonneg (le_max_left 0 (-u)) (xpos u).le
private theorem clipped {f : ℝ → ℝ} (hf : Antitone f) {u v : ℝ} (h : u ≤ v) (c : ℝ) :
    f v * x v + c ≤ max c (f u * x u + c) := by
  rcases le_total (f v) 0 with hn|hp
  · exact le_max_of_le_left (add_le_of_nonpos_left
      (mul_nonpos_of_nonpos_of_nonneg hn (xpos v).le))
  · exact le_max_of_le_right (add_le_add
      (mul_le_mul (hf h) (xanti h) (xpos v).le (hp.trans (hf h))) le_rfl)
private theorem high_le {u v : ℝ} (h : u ≤ v) (s : ℝ) :
    high s v ≤ max (-1) (high s u) := by
  rw [hi_eq,hi_eq]
  exact clipped (f := fun u => s+1 + max 0 (-u))
    (fun _ _ e => add_le_add le_rfl (max_le_max le_rfl (neg_le_neg e))) h _
private theorem low_le {u v : ℝ} (h : u ≤ v) (s : ℝ) :
    low s v ≤ max 1 (low s u) :=
  clipped (f := fun _ => -(s+1)) (fun _ _ _ => le_rfl) h _
private theorem top_up (I : Sector) (s : ℝ) :
    topTemp I.rear s = max (-1) (max (high s I.hi) (high (-s) (-I.lo))) := by
  have e (d u : ℝ) : topTemp (Sector.rearSide d u) s = high (d*s) u := by
    rw [Sector.rearSide,topTemp_pair]
    simp [temp, show (1 + max u 0)⁻¹ = x u from rfl]
    rw [max_eq_right (by linarith [x_bound u])]
    unfold high; ring
  have hn (d u : ℝ) : (Sector.rearSide d u).Nonempty := Finset.insert_nonempty ..
  rw [Sector.rear,topTemp_insert ((hn ..).mono Finset.subset_union_left),
    top_union (hn ..) (hn ..),e,e,temp_up,one_mul,neg_one_mul]
private theorem top_down (I : Sector) (s : ℝ) :
    topTemp (I.rear.image (-·)) s = max 1 (max (low s I.hi) (low (-s) (-I.lo))) := by
  have e (d u : ℝ) : topTemp ((Sector.rearSide d u).image (-·)) s = low (d*s) u := by
    rw [Sector.rearSide,Finset.image_insert,Finset.image_singleton,topTemp_pair,temp_neg,temp_neg]
    simp [temp, show (1 + max u 0)⁻¹ = x u from rfl]
    rw [max_eq_left (by linarith [x_bound u])]
    unfold low; ring
  have hn (d u : ℝ) : ((Sector.rearSide d u).image (-·)).Nonempty :=
    Finset.Nonempty.image (Finset.insert_nonempty ..) _
  rw [Sector.rear, Finset.image_insert, Finset.image_union,
    topTemp_insert ((hn ..).mono Finset.subset_union_left),
    top_union (hn ..) (hn ..),e,e,temp_neg,temp_up,neg_neg,one_mul,neg_one_mul]
private theorem packed {c u u' v v' : ℝ} (h : u ≤ max c u') (k : v ≤ max c v') :
    max c (max u v) ≤ max c (max u' v') :=
  max_le (le_max_left ..) (max_le
    (h.trans (max_le_max le_rfl (le_max_left ..)))
    (k.trans (max_le_max le_rfl (le_max_right ..))))
theorem width_tail_union (hr : 0 ≤ r) (h : I ≤ J) :
    Flat.width (tail I r ∪ tail J r) = Flat.width (tail I r) := by
  obtain ⟨l,u⟩ := Sector.le_iff.mp h
  have v := neg_le_neg l
  have e : topTemp (tail I r ∪ tail J r) = topTemp (tail I r) := by
    funext s
    rw [top_union (tail_ne ..) (tail_ne ..)]
    apply max_eq_left
    rw [tail,tail,top_smul hr (rear_ne J),top_smul hr (rear_ne I),top_up,top_up]
    exact mul_le_mul_of_nonneg_left (packed (high_le u _) (high_le v _)) hr
  have e' : topTemp ((tail I r ∪ tail J r).image (-·)) =
      topTemp ((tail I r).image (-·)) := by
    funext s
    rw [Finset.image_union, top_union ((tail_ne ..).image _) ((tail_ne ..).image _)]
    apply max_eq_left
    rw [neg_tail,neg_tail,top_smul hr ((rear_ne J).image _),top_smul hr ((rear_ne I).image _),
      top_down,top_down]
    exact mul_le_mul_of_nonneg_left (packed (low_le u _) (low_le v _)) hr
  rw [width_eq_integral_add,width_eq_integral_add,e,e']
private theorem sign_up (I : Sector) : ∀ᵐ s ∂slopeVol,
    (s ∈ I → topTemp I.rear s < 0) ∧ (s ∉ I → 0 < topTemp I.rear s) := by
  have k (u : ℝ) : ∀ᵐ s ∂slopeVol, s ≠ u := by simp [ae_iff]
  filter_upwards [k I.lo,k I.hi] with s l u
  rw [top_up]
  unfold high
  constructor
  · rintro ⟨hl,hu⟩
    exact max_lt (by norm_num) (max_lt
      (mul_neg_of_neg_of_pos (sub_neg.mpr (hu.lt_of_ne u)) (xpos _))
      (mul_neg_of_neg_of_pos (sub_neg.mpr (neg_lt_neg (hl.lt_of_ne l.symm))) (xpos _)))
  · intro h
    refine lt_max_of_lt_right ?_
    by_cases hl : I.lo ≤ s
    · exact lt_max_of_lt_left (mul_pos (sub_pos.mpr (lt_of_not_ge (fun e => h ⟨hl,e⟩))) (xpos _))
    · exact lt_max_of_lt_right (mul_pos (sub_pos.mpr (neg_lt_neg (lt_of_not_ge hl))) (xpos _))
private theorem top_limit {B : Finset Plane} (hs : S.Nonempty) (ht : T.Nonempty)
    (hb : B.Nonempty) {W : Set ℝ} (hw : MeasurableSet W)
    (h : ∀ᵐ s ∂slopeVol, (s ∈ W → topTemp B s < 0) ∧ (s ∉ W → 0 < topTemp B s)) :
    Tendsto (fun r : ℝ =>
        (∫ s, topTemp (S ∪ B.image (r • ·)) s ∂slopeVol) -
        (∫ s, topTemp (T ∪ B.image (r • ·)) s ∂slopeVol))
      atTop (𝓝 ((∫ s in W, topTemp S s ∂slopeVol) - ∫ s in W, topTemp T s ∂slopeVol)) := by
  rw [← integral_sub (integrable_topTemp S).restrict (integrable_topTemp T).restrict,
    ← integral_indicator hw]
  simp_rw [← integral_sub (integrable_topTemp _) (integrable_topTemp _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun s => |topTemp S s - topTemp T s|)
    (.of_forall fun r => ((integrable_topTemp _).sub (integrable_topTemp _)).aestronglyMeasurable)
    ?_ ((integrable_topTemp S).sub (integrable_topTemp T)).abs ?_
  · refine .of_forall fun r => .of_forall fun s => ?_
    rw [Real.norm_eq_abs,top_union hs (hb.image _), top_union ht (hb.image _)]
    exact abs_max_sub_max_le_abs ..
  · filter_upwards [h] with s k
    simp only [top_union hs (hb.image _), top_union ht (hb.image _)]
    refine tendsto_const_nhds.congr' ?_
    have hr : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
    by_cases hmem : s ∈ W
    · rw [Set.indicator_of_mem hmem]
      have hr := hr.atTop_mul_const_of_neg (k.1 hmem)
      filter_upwards [eventually_ge_atTop 0, hr.eventually_le_atBot (topTemp S s),
        hr.eventually_le_atBot (topTemp T s)] with r hr h₁ h₂
      rw [top_smul hr hb,max_eq_left h₁,max_eq_left h₂]
    · rw [Set.indicator_of_notMem hmem]
      have hr := hr.atTop_mul_const (k.2 hmem)
      filter_upwards [eventually_ge_atTop 0, hr.eventually_ge_atTop (topTemp S s),
        hr.eventually_ge_atTop (topTemp T s)] with r hr h₁ h₂
      rw [top_smul hr hb,max_eq_right h₁,max_eq_right h₂,sub_self]
theorem width_tail_sub (I : Sector) (hs : S.Nonempty) (ht : T.Nonempty) :
    Tendsto (fun r => Flat.width (S ∪ tail I r) - Flat.width (T ∪ tail I r))
      atTop (𝓝 (I.w S - I.w T)) := by
  have k : ∀ᵐ s ∂slopeVol, (s ∈ (∅ : Set ℝ) → topTemp (I.rear.image (-·)) s < 0) ∧
      (s ∉ (∅ : Set ℝ) → 0 < topTemp (I.rear.image (-·)) s) := by
    refine .of_forall fun s => ⟨fun h => h.elim,fun _ => ?_⟩
    rw [top_down]
    exact lt_max_of_lt_left one_pos
  have h := (top_limit hs ht (rear_ne I) I.measurableSet (sign_up I)).add
    (top_limit (hs.image (-·)) (ht.image (-·)) ((rear_ne I).image _) MeasurableSet.empty k)
  rw [setIntegral_empty,setIntegral_empty,sub_zero,add_zero] at h
  refine h.congr (fun r => ?_)
  rw [width_eq_integral_add,width_eq_integral_add,Finset.image_union,Finset.image_union,
    neg_tail,add_sub_add_comm]
  rfl
end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

-- OAI.NumberTheory.Beal.Cone.Batch
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {K X I : Type}
theorem Fam.Sim.tpi [Fintype I] [CommRing K] {R : Subring K} {t u : I → Fam K X}
    (h : ∀ i, (t i).Sim R (u i)) : (Fam.tpi t).Sim R (Fam.tpi u) := by
  let (i : I) := Fintype.ofFinite (t i).idx
  simp only [sim_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a (i : I) (p : (Fam.tpi t).idx × (Fam.tpi u).idx) := (p.1 i, p.2 i)
  have ha (i : I) : ((Fam.tpi t).lay.prod (Fam.tpi u).lay).Local
      ((t i).lay.prod (u i).lay) (a i) := fun _ _ _ h => ⟨h.1 i, h.2 i⟩
  refine ⟨fun p => ∏ i, f i (a i p), Layout.pure_prod (fun i _ => (hf i).1.pull (ha i)), ?_⟩
  intro x y
  simp only [Fam.tpi, fun i => (hf i).2, Fintype.prod_sum, Finset.prod_mul_distrib, a,
    SubmonoidClass.coe_finsetProd]
theorem Body.gen_sum {L : PriceModel} [Fintype I] {b : I → Body L X} {t : I → Fam L.K X}
    (h : ∀ i, (b i).Gen (t i)) : (∑ i, b i).Gen (Fam.tpi t) := by
  induction he : Fintype.card I using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    cases isEmpty_or_nonempty I with
    | inl hempty =>
      rw [Fintype.sum_empty]
      let e : Unit ≃ (Fam.tpi t).idx :=
        ⟨fun _ i => isEmptyElim i, fun _ => (), fun _ => rfl,
          fun _ => funext fun i => isEmptyElim i⟩
      apply zero_gen.reindex e
      · exact fun _ _ _ => ⟨fun _ i => isEmptyElim i, fun _ => trivial⟩
      · exact fun _ _ => (Fintype.prod_empty ..).symm
    | inr hn =>
      let i := Classical.choice hn
      have h' := ih _ (he ▸ Fintype.card_subtype_lt (x := i) (not_not.mpr rfl))
        (I := {j // j ≠ i}) (b := fun j => b j) (t := fun j => t j) (fun j => h j) rfl
      rw [Fintype.sum_eq_add_sum_subtype_ne b i]
      let t' := (t i).tmul (Fam.tpi (fun j : {j // j ≠ i} => t j))
      have hs : (Fam.tpi t).Sim L.int t' ∧ t'.Sim L.int (Fam.tpi t) := by
        refine Fam.sim_equiv (Equiv.piSplitAt i _) ?_ ?_
        · intro a p q
          refine ⟨fun h => ⟨h i, fun j => h j⟩, fun h j => ?_⟩
          by_cases e : j = i
          · subst j; exact h.1
          exact h.2 ⟨j,e⟩
        · exact fun x p => Fintype.prod_eq_mul_prod_subtype_ne _ i
      exact ((h i).add h').change hs.2 hs.1
abbrev Fam.batch [CommMonoid K] (t : Fam K X) {n : ℕ} (s : Finset (Fin n → X)) :
    Fam K s :=
  Fam.tpi (fun i => t.comap (fun x => x.val i))
theorem Body.Gen.batch {L : PriceModel} {b : Body L X} {t : Fam L.K X} (h : b.Gen t)
    {n : ℕ} (s : Finset (Fin n → X)) : (b.batch s).Gen (t.batch s) :=
  Body.gen_sum (fun _ => h.comap _)
namespace Fam
variable [CommSemiring K] [Finite X] {V : View Plane X}
theorem total_view_tmul_encode (t : Fam K X) (h : V.Separates) (x : X) (j : t.idx) :
    ((view K V).tmul t).total (V.encode x, j) = t.coeff x j := by
  let := Fintype.ofFinite X
  simp [total_apply, view, tmul, basis, h.injective.eq_iff]
theorem total_view_tmul_ne (t : Fam K X) (j : V.Space × t.idx)
    (hj : ((view K V).tmul t).total j ≠ 0) : ∃ x, V.encode x = j.1 := by
  let := Fintype.ofFinite X
  contrapose! hj
  rw [total_apply]
  exact Finset.sum_eq_zero fun x _ => by simp [view,basis,hj x]
variable {n : ℕ}
theorem total_batch_encode (t : Fam K X) (h : V.Separates) {s : Finset (Fin n → X)}
    (w : Fin n → X) (hw : w ∈ s) (j : Fin n → t.idx) :
    (((view K V).tmul t).batch s).total (fun i => (V.encode (w i), j i)) =
      ∏ i, t.coeff (w i) (j i) := by
  rw [total_apply, Finset.sum_eq_single (⟨w,hw⟩ : s)]
  · simp
  · intro v _ hv
    have hne : ∃ i, V.encode (v.val i) ≠ V.encode (w i) := by
      by_contra! k
      exact hv (Subtype.ext (funext fun i => h.injective (k i)))
    obtain ⟨i, hi⟩ := hne
    dsimp only [batch,tpi,comap,tmul,view,basis]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi, zero_mul])
  · simp
theorem total_batch_ne (t : Fam K X) {s : Finset (Fin n → X)}
    (j : Fin n → V.Space × t.idx)
    (hj : (((view K V).tmul t).batch s).total j ≠ 0) :
    ∃ w ∈ s, ∀ i, V.encode (w i) = (j i).1 := by
  contrapose! hj
  rw [total_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  obtain ⟨i, hi⟩ := hj v.val v.2
  dsimp only [batch,tpi,comap,tmul,view,basis]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi, zero_mul])
variable {K' : Type} [CommSemiring K']
theorem total_mapCoeff (t : Fam K X) (φ : K →+* K') (i : t.idx) :
    (t.mapCoeff φ).total i = φ (t.total i) := by
  let := Fintype.ofFinite X
  simp [total_apply,mapCoeff]
theorem total_view_tmul_map (t : Fam K X) (φ : K →+* K') (j : V.Space × t.idx) :
    ((view K' V).tmul (t.mapCoeff φ)).total j =
      φ (((view K V).tmul t).total j) := by
  let := Fintype.ofFinite X
  simp [total_apply, view, tmul, basis, mapCoeff, apply_ite φ]
theorem total_batch_map (t : Fam K X) (φ : K →+* K') (s : Finset (Fin n → X))
    (j : Fin n → V.Space × t.idx) :
    (((view K' V).tmul (t.mapCoeff φ)).batch s).total j =
      φ ((((view K V).tmul t).batch s).total j) := by
  simp [total_apply, batch, tpi, comap, view, tmul, basis, mapCoeff, apply_ite φ]
end Fam
end OAI.NumberTheory.Beal.Cone
end
end
end

-- OAI.NumberTheory.Beal.Cone.Ordinary
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {L : PriceModel} {X Y : Type} [Finite X]
variable {t u : Fam L.K X} {b c : Body L X}
theorem val_le_of_sim (h : t.Sim L.int u) :
    L.price.val u.lay u.total ≤ L.price.val t.lay t.total := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite t.idx
  obtain ⟨k,hk,e⟩ := Fam.sim_iff.mp h
  apply L.price.mono_kernel (hk.hom L.int.subtype) (fun i => (k i).property)
  intro j
  simp only [Fam.total_apply,e,Finset.sum_mul]
  exact Finset.sum_comm
theorem ord_eq (h : b.Gen t) : b.ord = L.price.real t.lay t.total :=
  congrArg (WithBot.unbotD 0) <| le_antisymm
    (val_le_of_sim (h.sim b.out_gen.mem))
    (val_le_of_sim (b.out_gen.sim h.mem))
theorem sep_sim_view (h : b.Gen t) (hb : b.Sep) :
    ∃ V : View Plane X, V.Separates ∧ t.Sim L.int (Fam.view L.K V) := by
  obtain ⟨V,hb,hV⟩ := hb
  exact ⟨V,fun _ _ => hV _ _,
    ((view_gen ..).le_iff h).mp ((le_add_of_nonneg_left b.nonneg).trans hb)⟩
theorem total_ne_zero [Nonempty X] (h : b.Gen t) (hb : b.Sep) : t.total ≠ 0 := by
  let := Fintype.ofFinite X
  obtain ⟨V,hV,hs⟩ := sep_sim_view h hb
  intro he
  have hle := val_le_of_sim hs
  rw [L.price.val_eq_bot.mpr he, le_bot_iff, L.price.val_eq_bot] at hle
  have := congrFun hle (V.encode (Classical.arbitrary X))
  simp [Fam.total_apply, Fam.view, Fam.basis, hV.injective.eq_iff] at this
theorem val_ord [Nonempty X] (h : b.Gen t) (hb : b.Sep) :
    L.price.val t.lay t.total = ↑b.ord := by
  rw [ord_eq h]
  exact L.price.val_eq_real _ (total_ne_zero h hb)
theorem ord_mono [Nonempty X] (hb : b.Sep) (h : b ≤ c) : b.ord ≤ c.ord := by
  rw [← WithBot.coe_le_coe, ← val_ord b.out_gen hb]
  exact (val_le_of_sim ((b.out_gen.le_iff c.out_gen).mp h)).trans (L.price.val_le_real ..)
theorem ord_equiv [Finite Y] (b : Body L Y) (e : X ≃ Y) :
    (b.comap e).ord = b.ord := by
  have et : (b.out.comap e).total = b.out.total :=
    funext fun i => finsum_comp_equiv e (f := fun x => b.out.coeff x i)
  rw [ord_eq (b.out_gen.comap e), et]
  rfl
theorem ord_shift (b : Body L X) (a : Plane) : (b.shift a).ord = b.ord :=
  (ord_eq (b.out_gen.map (· + a))).trans (L.price.translation ..)
theorem ord_prod [Finite Y] [Nonempty X] [Nonempty Y] {c : Body L Y}
    (hb : b.Sep) (hc : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).ord = b.ord + c.ord := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have et : ((b.out.comap Prod.fst).tmul (c.out.comap Prod.snd)).total =
      tmul b.out.total c.out.total := by
    funext i
    rw [Fam.total_apply, Fintype.sum_prod_type, tmul_apply, Fam.total_apply, Fam.total_apply,
      Finset.sum_mul_sum]
  rw [ord_eq ((b.out_gen.comap Prod.fst).add (c.out_gen.comap Prod.snd)), et]
  exact L.price.real_tmul _ _ (total_ne_zero b.out_gen hb) (total_ne_zero c.out_gen hc)
theorem ord_pi {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {b : ∀ i, Body L (X i)}
    (hb : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, X i => x i)).ord = ∑ i, (b i).ord := by
  let (i : ι) := Fintype.ofFinite (X i)
  have et : (Fam.tpi fun i => (b i).out.comap (fun x : ∀ i, X i => x i)).total =
      tpi fun i => (b i).out.total := by
    funext p
    simp only [tpi,Fam.total_apply,Fintype.prod_sum]
  rw [ord_eq (gen_sum (fun i => (b i).out_gen.comap (fun x : ∀ i, X i => x i))), et]
  exact L.price.real_tpi _ (fun i => total_ne_zero (b i).out_gen (hb i))
theorem ord_taps (L : PriceModel) (X : Type) [Finite X] [Nonempty X]
    {S : Finset Plane} (hs : S.Nonempty) :
    (taps L S (id : X → X)).ord = Flat.width S * Real.log (Nat.card X) := by
  let := Fintype.ofFinite X
  let V : View Plane X := .copies S id
  have hg : (taps L S (id : X → X)).Gen (Fam.view L.K V) := view_gen ..
  have et : (Fam.view L.K V).total =
      ∑ x : X, fun i => if i = V.encode x then (1 : L.K) else 0 := by
    funext i
    rw [Fam.total_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => if_congr eq_comm rfl rfl
  rw [← WithBot.coe_eq_coe, ← val_ord hg (sep_taps hs), et]
  refine (L.price.val_label_soft (L := V.layout) hs ?_ ?_).trans ?_
  · rw [V.supp_layout]; exact View.supp_copies ..
  · exact fun a ha _ _ h => (V.rel_layout_encode ..).mp h ha
  · rw [soft_const,zero_add,Nat.card_eq_fintype_card]
end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

-- OAI.NumberTheory.Beal.Cone.Frame
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {L : PriceModel} {X : Type} {b c : Body L X}
variable {t u : Fam L.K X}
theorem frame_contract [Fintype u.idx]
    (ht : b.Gen t) (hu : c.out.Sim L.int u) (A : u.idx × t.idx → L.K)
    (e : ∀ x j, t.coeff x j = ∑ i, u.coeff x i * A (i,j))
    {d : ℝ} (hd : L.price.val (u.lay.prod t.lay) A ≤ ↑d) :
    b.FrameLE c d := by
  intro Y _ _ f s hs
  rw [← WithBot.coe_le_coe, WithBot.coe_add,
    ← val_ord (s.out_gen.add (ht.comap f)) (hs.add_right _),
    ← val_ord (s.out_gen.add (c.out_gen.comap f)) (hs.add_right _)]
  refine le_trans ?_ (add_le_add (val_le_of_sim ((Fam.sim_refl s.out).tmul (hu.comap f))) hd)
  rw [← L.price.val_tmul]
  refine L.price.val_le_of_pull_contract u.lay
    (fun p => ((p.1.1,p.2),(p.2,p.1.2))) (fun _ => 1) ?_ (Layout.pure_const ..)
    (fun _ => (map_one _).le) ?_
  · exact fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,h.2,h.1.2⟩
  · intro p
    let := Fintype.ofFinite Y
    simp only [mul_one,tmul_apply,Fam.total_apply, Fam.tmul,Fam.comap, e,
      Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
theorem exists_frame [Finite X] (hc : c.Sep) (b : Body L X) :
    ∃ d, b.FrameLE c d := by
  obtain ⟨V,hV,hs⟩ := sep_sim_view c.out_gen hc
  let := Fintype.ofFinite V.Space
  refine ⟨_,frame_contract b.out_gen hs ((Fam.view L.K V).tmul b.out).total ?_
    (L.price.val_le_real ..)⟩
  intro x j
  rw [← Fam.total_view_tmul_encode b.out hV x j]
  simp [Fam.view,Fam.basis]
theorem frame_shift {d : ℝ} (h : b.FrameLE c d) (a : Plane) :
    (b.shift a).FrameLE (c.shift a) d := by
  intro Y _ _ f s hs
  have k := h f _ (hs.shift (-a))
  rw [← ord_shift (_ + b.comap f) a, ← ord_shift (_ + c.comap f) a] at k
  simpa using k
theorem frame_sum {I : Type*} (s : Finset I) {b c : I → Body L X} {d : I → ℝ}
    (h : ∀ i ∈ s, (b i).FrameLE (c i) (d i)) :
    (∑ i ∈ s, b i).FrameLE (∑ i ∈ s, c i) (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simp [FrameLE]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))
end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

-- OAI.NumberTheory.Beal.Cone.Wire
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {L : PriceModel} {X Y I : Type}
variable {M N : Leg L X} {f g : I → X → L.K} {a p : Plane}
private theorem sim_atSite [Finite I] (a : Plane) (hg : ∀ i, g i ∈ M.space) :
    (M.atSite a).out.Sim L.int (Fam.atom a g) := by
  obtain ⟨_,_,h⟩ := M.exists_gen
  exact ((M.atSite a).out_gen.sim (h.atSite a).mem).trans (h.sim a hg)
private theorem diag [Fintype I] [DecidableEq I] (a p : Plane) (d : I → L.K) :
    L.price.val (Layout.wire a p I) (fun v => if v.1 = v.2 then d v.1 else 0) =
      soft (dist a p) (fun i => logBot (L.av (d i))) := by
  have e : (fun v : I × I => if v.1 = v.2 then d v.1 else 0) =
      ∑ i, d i • (fun v => if v = (i,i) then (1 : L.K) else 0) := by
    funext ⟨x,y⟩
    simp [ite_and, eq_comm]
  rw [e, L.price.direct (s := {a,p}) (by simp)]
  · simp [L.price.val_smul,L.price.val_delta,Flat.Cap.width_pair]
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_atom _ _).trans (by simp)))
  · intro c hc i j v w h hv hw
    have ev : v = (i,i) := Classical.byContradiction fun h => hv (by simp [h])
    have ew : w = (j,j) := Classical.byContradiction fun h => hw (by simp [h])
    subst v w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    exact hc.elim h.1 h.2
private theorem soft_real [Fintype I] [Nonempty I] {D : ℝ} (h : D ≠ 0) (s : I → ℝ) :
    soft D (fun i => ↑(s i)) = ↑(D * Real.log (∑ i, Real.exp (s i / D))) := by
  simp only [soft, ite_eq_right h, scaleBot_coe,expBot_coe,div_eq_inv_mul]
  rw [logBot_of_ne_zero (by positivity),scaleBot_coe]
private theorem send [Fintype I] (hf : M.Gen f) (d : I → L.K)
    (hg : ∀ i, g i ∈ N.space) (e : ∀ i x, f i x = g i x * d i)
    {r : ℝ} (hr : soft (dist a p) (fun i => logBot (L.av (d i))) ≤ ↑r) :
    (M.atSite p).FrameLE (N.atSite a) r := by
  refine frame_contract (hf.atSite p) (sim_atSite a hg) _ ?_
    ((diag a p d).trans_le hr)
  simp [Fam.atom,e]
theorem leg_discount (a : Plane) (u : L.K) (hu : u ≠ 0)
    (h : ∀ f ∈ M.space, u • f ∈ N.space) :
    (M.atSite a).FrameLE (N.atSite a) (-Real.log (L.av u)) := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  refine send hf (fun _ => u⁻¹) (fun i => h _ (hf.mem i)) ?_ ?_
  · intro i x; rw [Pi.smul_apply, smul_eq_mul,mul_right_comm,mul_inv_cancel₀ hu,one_mul]
  · rw [dist_self,soft_zero,map_inv₀,
      logBot_of_ne_zero (inv_ne_zero (L.av.ne_zero hu)), Real.log_inv]
    exact Finset.sup_le fun _ _ => le_rfl
theorem wire [Finite X] [Fintype I] (hg : M.Gen f) (v : X → Y)
    (hv : ∀ x x', v x = v x' → ∀ i, f i x = f i x')
    (s : I → ℝ) (hs : ∀ i x, L.av (f i x) ≤ Real.exp (-s i))
    (hne : a ≠ p) :
    (tap L a v + M.atSite p).FrameLE (tap L a v)
      (dist a p * Real.log (∑ i, Real.exp (-s i / dist a p))) := by
  suffices h : (M.atSite p).FrameLE ((Leg.tap L v).atSite a)
      (dist a p * Real.log (∑ i, Real.exp (-s i / dist a p))) by
    simpa using h.add_left (tap L a v)
  choose d hd using fun i => L.onto _ (Real.exp_pos (-s i))
  refine send hg d (g := fun i x => f i x / d i) ?_ ?_ ?_
  · refine fun i => ⟨fun x => L.mem_int.mpr ?_, fun x y h => by simp only [hv x y h]⟩
    rw [map_div₀, hd]
    exact (div_le_one (Real.exp_pos _)).mpr (hs i x)
  · intro i x; rw [div_mul_cancel₀]
    exact L.av.ne_zero_iff.mp (by rw [hd]; positivity)
  · simp only [hd,logBot_exp]
    cases isEmpty_or_nonempty I
    · rw [soft_empty]; exact bot_le
    · exact (soft_real (dist_ne_zero.mpr hne) (fun i => -s i)).le
theorem frame_tap [Finite X] [Finite Y] [Nonempty Y]
    (v : X → Y) (a p : Plane) :
    (tap L p v).FrameLE (tap L a v) (dist a p * Real.log (Nat.card Y)) := by
  let := Fintype.ofFinite Y
  rw [← Leg.tap_atSite, ← Leg.tap_atSite]
  refine send Leg.gen_tap (fun _ => 1) Leg.gen_tap.mem (by simp) ?_
  simp [soft_const,Nat.card_eq_fintype_card]
theorem ord_diag_le [Fintype X] [Nonempty X] [Fintype I] [Nonempty I] [DecidableEq I]
    (M : Leg L X) (f g : I → X → L.K) (d : I → L.K)
    (hf : ∀ i, f i ∈ M.space)
    (hg : ∀ i x, g i x ∈ L.int)
    (hd : ∀ i, d i ≠ 0)
    (h : ∀ i j, ∑ x, g i x * f j x = if i = j then d i else 0)
    (hne : a ≠ p) :
    dist a p * Real.log (∑ i, Real.exp (Real.log (L.av (d i)) / dist a p)) ≤
      (tap L a id + M.atSite p).ord := by
  have hs : (tap L a id).out.Sim L.int (Fam.atom a g) := by
    rw [← Leg.tap_atSite]
    exact sim_atSite a (fun i => ⟨hg i, fun _ _ e => congrArg _ e⟩)
  rw [← WithBot.coe_le_coe, ← val_ord ((tap L a id).out_gen.add (M.atSite p).out_gen)
    ((sep_tap _).add_right _)]
  refine le_trans ?_ (val_le_of_sim (hs.tmul (sim_atSite p hf)))
  have et : ((Fam.atom a g).tmul (Fam.atom p f)).total =
      fun v => if v.1 = v.2 then d v.1 else 0 :=
    funext fun v => (Fam.total_apply _ v).trans (h v.1 v.2)
  rw [et]
  refine le_trans ?_ (diag a p d).ge
  simp only [fun i => logBot_of_ne_zero (L.av.ne_zero (hd i))]
  exact (soft_real (dist_ne_zero.mpr hne) _).ge
end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

-- OAI.NumberTheory.Beal.Cone.Hold
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {L : PriceModel} {X Y Z : Type} {b c d : Body L X}
def Holds (b c : Body L X) : Prop := b+c ≤ b
theorem Holds.eq (h : Holds b c) : b+c = b := le_antisymm h (b.le_add c)
theorem Holds.mono (h : Holds b c) (hd : d ≤ c) : Holds b d :=
  (add_le_add le_rfl hd).trans h
theorem Holds.add (h : Holds b c) (k : Holds b d) : Holds b (c+d) := by
  rw [Holds,← add_assoc,h.eq]; exact k
theorem Holds.left (h : Holds b c) (d : Body L X) : Holds (d+b) c := by
  rw [Holds,add_assoc,h.eq]
theorem Holds.right (h : Holds b c) (d : Body L X) : Holds (b+d) c := by
  rw [add_comm]; exact h.left _
theorem Holds.comap (h : Holds b c) (f : Y → X) : Holds (b.comap f) (c.comap f) := by
  rw [Holds,← comap_add,h.eq]
theorem Holds.shift (h : Holds b c) (p : Plane) : Holds (b.shift p) (c.shift p) := by
  rw [Holds,← add_shift,h.eq]
theorem Holds.in_sum {I : Type*} {s : Finset I} {v : I → Body L X}
    {i : I} (h : Holds (v i) c) (hi : i ∈ s) :
    Holds (∑ i ∈ s, v i) c := by
  rw [← Finset.add_sum_erase _ _ hi]; exact h.right _
variable [Finite X] {p : Plane} {S : Finset Plane} {f : X → Y}
theorem holds_view {V : View Plane X} : Holds (view L V) (view L V) :=
  (view_add_self ..).le
theorem holds_tap : Holds (tap L p f) (tap L p f) := holds_view
theorem holds_taps : Holds (taps L S f) (taps L S f) := holds_view
theorem Holds.sep (h : Holds b c) (hc : c.Sep) : b.Sep := by
  rw [← h.eq]; exact hc.add_left _
theorem Holds.at_mem (h : Holds b (taps L S f)) (hp : p ∈ S) :
    Holds b (tap L p f) := h.mono (tap_le_taps _ _ hp)
theorem Holds.union {T : Finset Plane} (h : Holds b (taps L S f)) (k : Holds b (taps L T f)) :
    Holds b (taps L (S ∪ T) f) := by
  rw [taps_union]; exact h.add k
theorem Holds.swap {g g' : X → Z} (h : Holds b (taps L S f))
    (he : ∀ x y, f x = f y → (g x = g y ↔ g' x = g' y)) :
    b + taps L S g = b + taps L S g' := by
  rw [← h.eq, add_assoc, add_assoc]
  simp only [taps, ← view_sup]
  apply congrArg (fun V => b + view L V)
  apply View.ext
  intro p x y
  simp only [View.rel_sup, View.rel_copies, ← imp_and]
  exact imp_congr_right fun _ => and_congr_right (he x y)
theorem Holds.swap_tap {g g' : X → Z} (h : Holds b (tap L p f))
    (he : ∀ x y, f x = f y → (g x = g y ↔ g' x = g' y)) :
    b + tap L p g = b + tap L p g' := by
  rw [← taps_singleton] at h
  simpa using h.swap he
theorem taps_congr {g : X → Z} (he : ∀ x y, f x = f y ↔ g x = g y) :
    taps L S f = taps L S g :=
  le_antisymm (taps_mono _ Finset.Subset.rfl (fun x y => (he x y).mpr))
    (taps_mono _ Finset.Subset.rfl (fun x y => (he x y).mp))
theorem taps_split {I : Type} [Fintype I] {Z : I → Type} (g : ∀ i, X → Z i)
    (h : ∀ x y, f x = f y ↔ ∀ i, g i x = g i y) :
    taps L S f = ∑ i, taps L S (g i) := by
  simp only [taps, ← view_join]
  apply congrArg
  apply View.ext
  intro p x y
  simp only [View.rel_copies,h,View.rel_join]
  exact forall_comm
theorem taps_insert (p : Plane) (S : Finset Plane) (f : X → Y) :
    taps L (insert p S) f = tap L p f + taps L S f := by
  rw [← Finset.singleton_union,taps_union,taps_singleton]
end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

-- OAI.NumberTheory.Beal.Cone.Slide
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {L : PriceModel} {X : Type} {t : ℝ} {b₀ b₁ bm : Body L X}
private abbrev mix (t : ℝ) (a : Plane × Plane) := (1-t) • a.1 + t • a.2
private theorem slide_witness (hs : Slide t b₀ b₁ bm) :
    ∃ (I : Type) (_ : Finite I) (D : Layout (Plane × Plane) I)
      (u₀ u₁ um : X → I → L.K) (d₀ d₁ : I → L.K),
      b₀.Gen ⟨I, D.map Prod.fst, u₀⟩ ∧ b₁.Gen ⟨I, D.map Prod.snd, u₁⟩ ∧
      bm.Gen ⟨I, D.map (mix t), um⟩ ∧
      (∀ x i, u₀ x i = um x i * d₀ i) ∧ (∀ x i, u₁ x i = um x i * d₁ i) ∧
      D.Pure d₀ ∧ D.Pure d₁ ∧ (∀ i, d₀ i ≠ 0) ∧ (∀ i, d₁ i ≠ 0) ∧
      ∀ i, (1-t) * Real.log (L.av (d₀ i)) + t * Real.log (L.av (d₁ i)) = 0 := by
  induction hs with
  | refl b =>
    let α := b.out.coeff
    let diag (a : Plane) := (a,a)
    refine ⟨_,inferInstance,b.out.lay.map diag,α,α,α,fun _ => 1,fun _ => 1,?_,?_,?_,
      by simp,by simp,Layout.pure_const ..,Layout.pure_const ..,by simp,by simp,by simp⟩
    · rw [← Layout.map_comp, show Prod.fst ∘ diag = id from rfl, Layout.map_id]
      exact b.out_gen
    · rw [← Layout.map_comp, show Prod.snd ∘ diag = id from rfl, Layout.map_id]
      exact b.out_gen
    · have he : mix t ∘ diag = id := by funext a; simp [mix,diag, ← add_smul]
      rw [← Layout.map_comp, he, Layout.map_id]
      exact b.out_gen
  | add _ _ ih₁ ih₂ =>
    obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h₀,h₁,n₀,n₁,h⟩ := ih₁
    obtain ⟨J,_,D',u₀',u₁',um',d₀',d₁',g₀',g₁',gm',e₀',e₁',h₀',h₁',n₀',n₁',h'⟩ := ih₂
    refine ⟨I × J,inferInstance,D.prod D',fun x => tmul (u₀ x) (u₀' x),
      fun x => tmul (u₁ x) (u₁' x), fun x => tmul (um x) (um' x),
      _,_,?_,?_,?_,?_,?_,h₀.tmul h₀',h₁.tmul h₁',
      fun i => mul_ne_zero (n₀ _) (n₀' _),fun i => mul_ne_zero (n₁ _) (n₁' _),?_⟩
    · rw [Layout.map_prod]; exact g₀.add g₀'
    · rw [Layout.map_prod]; exact g₁.add g₁'
    · rw [Layout.map_prod]; exact gm.add gm'
    · intro x i; simp only [tmul_apply,e₀,e₀']; exact mul_mul_mul_comm ..
    · intro x i; simp only [tmul_apply,e₁,e₁']; exact mul_mul_mul_comm ..
    · intro i
      simp only [tmul_apply,map_mul]
      rw [Real.log_mul (L.av.ne_zero (n₀ _)) (L.av.ne_zero (n₀' _)),
          Real.log_mul (L.av.ne_zero (n₁ _)) (L.av.ne_zero (n₁' _))]
      linear_combination h i.1 + h' i.2
  | comap _ f ih =>
    obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h⟩ := ih
    exact ⟨I,inferInstance,D,u₀ ∘ f,u₁ ∘ f,um ∘ f,d₀,d₁,g₀.comap f,g₁.comap f,gm.comap f,
      fun x => e₀ (f x), fun x => e₁ (f x), h⟩
  | shift _ a p ih =>
    obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h₀,h₁,h⟩ := ih
    let f (x : Plane × Plane) := (x.1+a,x.2+p)
    refine ⟨I,inferInstance,D.map f,u₀,u₁,um,d₀,d₁,?_,?_,?_,e₀,e₁,h₀.map f,h₁.map f,h⟩
    · rw [← Layout.map_comp, show Prod.fst ∘ f = (· + a) ∘ Prod.fst from rfl, Layout.map_comp]
      exact g₀.map _
    · rw [← Layout.map_comp, show Prod.snd ∘ f = (· + p) ∘ Prod.snd from rfl, Layout.map_comp]
      exact g₁.map _
    · have he : mix t ∘ f = (· + mix t (a,p)) ∘ mix t := by
        funext x; simp only [Function.comp_apply,mix,f,smul_add]; exact add_add_add_comm ..
      rw [← Layout.map_comp,he,Layout.map_comp]
      exact gm.map _
  | @leg X I _ _ _ _ f c₀ c₁ cm a p n₀ n₁ nm g₀ g₁ gm h =>
    let u (c : I → L.K) (x : X) (i : I) := c i * f i x
    have e (c : I → L.K) (x : X) (i : I) : u c x i = u cm x i * (c i / cm i) := by
      dsimp only [u]
      rw [mul_right_comm,mul_div_cancel₀ _ (nm i)]
    refine ⟨I,inferInstance,.atom (a,p) _,u c₀,u c₁,u cm,_,_,?_,?_,?_,e c₀,e c₁,
      (Layout.at_atom _ _).pure,(Layout.at_atom _ _).pure,
      fun i => div_ne_zero (n₀ _) (nm _),fun i => div_ne_zero (n₁ _) (nm _),?_⟩
    · rw [Layout.map_atom]; exact g₀.atSite a
    · rw [Layout.map_atom]; exact g₁.atSite p
    · rw [Layout.map_atom]; exact gm.atSite _
    · intro i
      simp only [map_div₀]
      rw [Real.log_div (L.av.ne_zero (n₀ i)) (L.av.ne_zero (nm i)),
          Real.log_div (L.av.ne_zero (n₁ i)) (L.av.ne_zero (nm i))]
      linear_combination -h i
theorem slide_ord [Finite X] (hs : Slide t b₀ b₁ bm) (ht : t ∈ Set.Icc 0 1) :
    bm.ord ≤ (1-t) * b₀.ord + t * b₁.ord := by
  obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h₀,h₁,n₀,n₁,h⟩ := slide_witness hs
  let := Fintype.ofFinite X
  rw [ord_eq gm,ord_eq g₀,ord_eq g₁]
  let T (u : X → I → L.K) (i : I) := ∑ᶠ x, u x i
  have et {u : X → I → L.K} {d : I → L.K}
      (e : ∀ x i, u x i = um x i * d i) : T u = T um * d := by
    funext i; simp only [T,e,Pi.mul_apply,finsum_eq_sum_of_fintype,Finset.sum_mul]
  change L.price.real _ (T um) ≤
    (1-t) * L.price.real _ (T u₀) + t * L.price.real _ (T u₁)
  rw [et e₀, et e₁]
  exact L.core.diag D _ _ _ ht h₀ h₁ n₀ n₁ h
end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

-- OAI.NumberTheory.Beal.Cone.Mix
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
open Filter Topology
variable {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X] {b : Body L X}
variable {a : Plane}
section
variable [Finite Y] [AddCommGroup Y] {c : Body L Y}
private abbrev mixed (b : Body L X) (c : Body L Y) (f : X → Y) (p : Plane) :
    Body L (X × Y) :=
  b.comap Prod.fst + c.comap Prod.snd + tap L p (fun x => x.2 - f x.1)
private theorem anchor (hb : b.Sep) (hc : Holds c (tap L a id)) (f : X → Y)
    {p z : Plane} (e : a + z = p) :
    (mixed b (c.shift z) f p).ord = (b + tap L p f).ord + c.ord := by
  have h := hc.shift z
  rw [shift_tap,e] at h
  have k := (h.comap Prod.snd).left (b.comap Prod.fst)
  rw [comap_tap,Function.id_comp] at k
  rw [mixed,k.swap_tap (g' := f ∘ Prod.fst), add_right_comm, ← comap_tap, ← comap_add,
    ord_prod (hb.add_right _) (h.sep (sep_tap _)), ord_shift]
  intro x y he; simp [he]
private theorem two_anchors (hb : b.Sep) (hc : Holds c (tap L a id)) (f : X → Y)
    {p : Plane} {r : ℝ} (hr : 1 < r) (hc' : Holds c (tap L (p - r • (p-a)) id)) :
    (b + tap L p f).ord + c.ord ≤ (mixed b c f p).ord := by
  let t := r⁻¹
  let z := r • (p-a)
  have hr0 : 0 < r := one_pos.trans hr
  have ht : t < 1 := inv_lt_one_of_one_lt₀ hr
  have hs : Slide t (mixed b c f p) (mixed b (c.shift z) f p)
      (mixed b (c.shift (p-a)) f p) := by
    have k := (Slide.refl c (t := t)).shift 0 z
    rw [shift_zero,smul_zero,zero_add, inv_smul_smul₀ hr0.ne'] at k
    exact ((Slide.refl _).add (k.comap Prod.snd)).add (.refl _)
  have h := slide_ord hs ⟨(inv_pos.mpr hr0).le,ht.le⟩
  rw [anchor hb hc f (by abel), anchor hb hc' f (sub_add_cancel p z)] at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  linear_combination h
private theorem one_anchor (hb : b.Sep) (hc : Holds c (tap L a id)) (f : X → Y)
    (p : Plane) :
    (b + tap L p f).ord + c.ord ≤ (mixed b c f p).ord := by
  have kc := hc.sep (sep_tap _)
  let q (r : ℝ) := p - r • (p-a)
  have ht : Tendsto q (𝓝[>] 1) (𝓝 a) := by
    have h : Continuous q := by unfold q; fun_prop
    simpa [q] using h.continuousWithinAt (x := 1) (s := Set.Ioi 1) |>.tendsto
  have ht' := ((tendsto_const_nhds (x := a)).dist ht).mul_const (Real.log (Nat.card Y))
    |>.const_add (mixed b c f p).ord
  rw [dist_self,zero_mul,add_zero] at ht'
  refine ge_of_tendsto ht' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  let d := tap L (q r) (id : Y → Y)
  refine (add_le_add le_rfl (ord_mono kc (c.le_add d))).trans ?_
  refine (two_anchors hb (hc.right d) f hr (holds_tap.left _)).trans ?_
  have hs : (mixed b c f p).Sep := (hb.prod kc).add_right _
  have e (v : Body L Y) :
      mixed b c f p + v.comap Prod.snd = mixed b (c+v) f p := by
    unfold mixed
    rw [comap_add, add_right_comm (_ + _), add_assoc (b.comap Prod.fst)]
  have k := frame_tap id a (q r) Prod.snd _ hs
  rwa [e,e,hc.eq] at k
theorem mixing (hb : b.Sep) (hc : Holds c (tap L a id)) (f : X → Y) (p : Plane) :
    (b + tap L p f).ord + c.ord ≤
      (b.comap Prod.fst + c.comap (fun x : X × Y => f x.1 + x.2) + tap L p Prod.snd).ord := by
  let e : X × Y ≃ X × Y :=
    { toFun := fun x => (x.1, f x.1 + x.2)
      invFun := fun x => (x.1, x.2 - f x.1)
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  have h := one_anchor hb hc f p
  rw [← ord_equiv (mixed ..) e] at h
  simpa [mixed,e,Function.comp_def] using h
private theorem ord_tap_group {f : X → Y} {S : Finset Plane} (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b (taps L S f)) (p : Plane) :
    (b + tap L p f).ord ≤
      b.ord + (Flat.width (insert p S) - Flat.width S) * Real.log (Nat.card Y) := by
  obtain ⟨a,ha⟩ := hs
  have h' := mixing hb (holds_taps.at_mem ha) f p
  have k := h.comap (Prod.fst : X × Y → X)
  rw [comap_taps] at k
  have hi := Finset.insert_nonempty p S
  have e : taps L S (@Prod.snd X Y) + tap L p Prod.snd =
      (taps L (insert p S) id).comap Prod.snd := by
    rw [comap_taps,Function.id_comp,taps_insert,add_comm]
  rw [ord_taps L Y ⟨a,ha⟩, comap_taps, Function.id_comp,
    k.swap (g' := Prod.snd) ?_,add_assoc,e,
    ord_prod hb (sep_taps hi),ord_taps L Y hi] at h'
  · linear_combination h'
  · intro x y he
    simp [show f x.1 = f y.1 from he]
end
variable {f : X → Y} {S : Finset Plane}
theorem ord_taps_le [Finite Y] (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b (taps L S f)) (T : Finset Plane) :
    (b + taps L T f).ord ≤
      b.ord + (Flat.width (S ∪ T) - Flat.width S) * Real.log (Nat.card Y) := by
  have : Nonempty Y := ⟨f (Classical.arbitrary X)⟩
  let := Fintype.ofFinite Y
  have : NeZero (Fintype.card Y) := ⟨Fintype.card_pos.ne'⟩
  let := (Fintype.equivFin Y).addCommGroup
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T _ ih =>
    rw [taps_insert,add_comm (tap ..),← add_assoc,Finset.union_insert]
    have k := ord_tap_group (hb.add_right (taps L T f)) (hs.mono (Finset.subset_union_left
      (s₂ := T))) ((h.right _).union (holds_taps.left _)) p
    linear_combination k + ih
theorem ord_taps_image (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b (taps L S f)) (T : Finset Plane) :
    (b + taps L T f).ord ≤
      b.ord + (Flat.width (S ∪ T) - Flat.width S) * Real.log (Nat.card (Set.range f)) := by
  have e (T) : taps L T f = taps L T (Set.rangeFactorization f) :=
    taps_congr (fun _ _ => by rw [Subtype.ext_iff]; rfl)
  rw [e] at h ⊢
  exact ord_taps_le hb hs h T
end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

-- OAI.NumberTheory.Beal.Cone.Back
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {L : PriceModel} {X Y Z : Type}
theorem Holds.trans {b c d : Body L X} (h : Holds b c) (k : Holds c d) : Holds b d :=
  h.mono ((le_add_of_nonneg_left c.nonneg).trans k)
theorem price_add_sum {M : Type*} [AddCommMonoid M] (price : M → ℝ)
    (b : M) {ι : Type*} [Fintype ι] {v : ι → M} {d : ι → ℝ}
    (h : ∀ i c, price (b+c + v i) ≤ price (b+c) + d i) :
    price (b + ∑ i, v i) ≤ price b + ∑ i, d i := by
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm (v i),← add_assoc, add_comm (d i),← add_assoc]
    exact (h i _).trans (add_le_add ih le_rfl)
theorem price_free_sum {M : Type*} [AddCommMonoid M] (price : M → ℝ)
    (b : M) {ι : Type*} [Fintype ι] {v : ι → M}
    (h : ∀ i c, price (b+c + v i) ≤ price (b+c)) :
    price (b + ∑ i, v i) ≤ price b := by
  simpa using price_add_sum price b (v := v) (d := fun _ => 0)
    (fun i c => by simpa using h i c)
theorem taps_le_sum [Finite X] {ι : Type} [Fintype ι] {Z : ι → Type} {f : X → Y}
    (g : ∀ i, X → Z i) (h : ∀ x y, (∀ i, g i x = g i y) → f x = f y) (S : Finset Plane) :
    taps L S f ≤ ∑ i, taps L S (g i) := by
  simp only [taps, ← view_join]
  exact view_mono L (fun _ _ _ k ha => h _ _ (fun i => k i ha))
abbrev coord (R : Rows X) (i : R.ι) (x : X) := R.equiv x i
variable [Finite X]
theorem back_sum (L : PriceModel) (R : Rows X) (r : ℝ) :
    view L (R.backs r) = ∑ i, taps L (tail (R.tag i) r) (coord R i) := by
  rw [Rows.backs,← map_view,view_join,sum_map]
  exact Finset.sum_congr rfl (fun _ _ => map_taps ..)
theorem holds_back (L : PriceModel) (R : Rows X) (r : ℝ) (i : R.ι) :
    Holds (view L (R.backs r)) (taps L (tail (R.tag i) r) (coord R i)) := by
  rw [back_sum]
  exact Holds.in_sum (v := fun i => taps L (tail (R.tag i) r) (coord R i)) (i := i)
    holds_taps (Finset.mem_univ i)
variable [Nonempty X]
theorem ord_backed_taps (L : PriceModel) (R : Rows X) (S : Finset Plane) (r : ℝ) :
    ((taps L S id).backed R r).ord =
      ∑ i, Flat.width (S ∪ tail (R.tag i) r) * Real.log (Nat.card (R.α i)) := by
  let T i := S ∪ tail (R.tag i) r
  let c i := taps L (T i) (id : R.α i → _)
  have ht i : (T i).Nonempty := (tail_ne ..).mono Finset.subset_union_right
  have he : (taps L S id).backed R r =
      (∑ i, (c i).comap (fun x : ∀ i, R.α i => x i)).comap R.equiv := by
    rw [backed,taps_split (coord R) (f := id) (fun x y =>
      R.equiv.injective.eq_iff.symm.trans funext_iff),
      back_sum, ← Finset.sum_add_distrib, comap_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← taps_union,comap_comap]
    simp only [c,comap_taps]; rfl
  rw [he,ord_equiv,ord_pi (b := c) (fun i => sep_taps (ht i))]
  exact Finset.sum_congr rfl (fun i _ => ord_taps _ _ (ht i))
theorem ord_std (L : PriceModel) (R : Rows X) {r : ℝ} (hr : 0 ≤ r) :
    ((tap L 0 id).backed R r).ord = r * R.base := by
  rw [← taps_singleton,ord_backed_taps,Rows.base,Finset.mul_sum]
  simp only [Finset.singleton_union,width_zero_tail hr,mul_assoc]
section
variable {b : Body L X} [Finite Y] {R : Rows Y} {r : ℝ}
theorem free_rear {f : X → Y} (hr : 0 ≤ r) (hb : b.Sep)
    (h : Holds b ((view L (R.backs r)).comap f))
    {I : Sector} {g : Y → Z} (hg : R.env.Typed I g) :
    (b + taps L (tail I r) (g ∘ f)).ord ≤ b.ord := by
  let v (i : {i // R.tag i ≤ I}) := coord R i ∘ f
  refine (ord_mono (hb.add_right _) (add_le_add le_rfl
    (taps_le_sum v (fun _ _ k => hg (fun i hi => k ⟨i,hi⟩)) _))).trans ?_
  refine price_free_sum ord b (fun i c => ?_)
  have k := (h.trans ((holds_back L R r i).comap f)).right c
  rw [comap_taps] at k
  simpa [width_tail_union hr i.2,v] using
    ord_taps_image (hb.add_right c) (tail_ne ..) k (tail I r)
end
variable [Finite Y] [Nonempty Y] {R : Rows X} {R' : Rows Y}
variable {e : X ≃ Y} {r : ℝ}
omit [Nonempty Y] in
private theorem le_iso (he : R.env.IsIso R'.env e) (b : Body L Y) (hr : 0 ≤ r) :
    (b.backed R' r).ord ≤ ((b.comap e).backed R r).ord := by
  let c := (b.comap e).backed R r
  let d := (view L (R'.backs r)).comap e
  have hle : (b.backed R' r).comap e ≤ c + d := by
    rw [backed,comap_add]; exact add_le_add (le_add ..) le_rfl
  rw [← ord_equiv (b.backed R' r) e]
  refine (ord_mono ((sep_backed ..).comap e.injective) hle).trans ?_
  simp only [d,back_sum,comap_sum,comap_taps]
  refine price_free_sum ord c (fun i s => ?_)
  have hc : c.Sep := sep_backed ..
  have h : Holds (c+s) ((view L (R.backs r)).comap id) := by
    rw [comap_id]
    exact (holds_view.left _).right s
  have hg : R.env.Typed (R'.tag i) (coord R' i ∘ e) :=
    fun _ _ k => he.local k i le_rfl
  simpa only [Function.comp_id] using free_rear hr (hc.add_right s) h hg
theorem ord_iso (he : R.env.IsIso R'.env e) (b : Body L Y) (hr : 0 ≤ r) :
    ((b.comap e).backed R r).ord = (b.backed R' r).ord := by
  refine le_antisymm ?_ (le_iso he b hr)
  simpa using le_iso he.symm (b.comap e) hr
def stage (b : Body L X) (R : Rows X) (r : ℝ) :=
  (b.backed R r).ord - r * R.base
theorem stage_iso (he : R.env.IsIso R'.env e) (b : Body L Y) (hr : 0 ≤ r) :
    stage (b.comap e) R r = stage b R' r := by
  have ee : (tap L 0 id).comap e = tap L 0 id := by
    rw [comap_tap,Function.id_comp,← taps_singleton,← taps_singleton]
    exact taps_congr (fun _ _ => e.injective.eq_iff)
  rw [stage,stage, ord_iso he b hr, ← ord_std L R hr, ← ee,
    ord_iso he _ hr, ord_std _ _ hr]
end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

-- OAI.NumberTheory.Beal.Cone.Convexity
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open Body OAI.NumberTheory.ExtendedRiemannHypothesis Filter
open scoped Classical Topology
theorem antitone_of_convex_bdd {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hb : atTop.IsBoundedUnder (· ≤ ·) f) : Antitone f := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | h
  · exact le_rfl
  obtain ⟨M,hM⟩ := hb
  change ∀ᶠ z in atTop, f z ≤ M at hM
  have hinf : Tendsto (fun z : ℝ => z-y) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hq : (f y - f x)/(y-x) ≤ 0 := by
    apply ge_of_tendsto ((tendsto_const_nhds (x := M - f y)).div_atTop hinf)
    filter_upwards [hM, eventually_gt_atTop y] with z hz hyz
    exact (hf.slope_mono_adjacent trivial trivial h hyz).trans <|
      div_le_div_of_nonneg_right (sub_le_sub_right hz _) (sub_nonneg.mpr hyz.le)
  rwa [div_le_iff₀ (sub_pos.mpr h), zero_mul, sub_nonpos] at hq
variable {X Y : Type} [Finite X]
theorem Body.taps_eq_sum (L : PriceModel) (s : Finset Plane) (f : X → Y) :
    taps L s f = ∑ a ∈ s, tap L a f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [Finset.sum_insert h, ← Finset.singleton_union, taps_union, taps_singleton, ih]
theorem Rows.view_backs (L : PriceModel) (R : Rows X) (r : ℝ) :
    view L (R.backs r) =
      ∑ i, ∑ a ∈ (R.tag i).rear, tap L (r • a) (fun x => R.equiv x i) := by
  unfold backs
  rw [← map_view, view_join, sum_map]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Body.taps, Body.taps_eq_sum, sum_map]
  simp only [map_tap]
variable {L : PriceModel}
theorem Body.slide_backed (b : Body L X) (R : Rows X) (t x y : ℝ) :
    Slide t (b.backed R x) (b.backed R y) (b.backed R ((1-t)*x + t*y)) := by
  simp only [backed, Rows.view_backs]
  refine .add (.refl _) (slide_sum _ (fun i _ => slide_sum _ (fun a _ => ?_)))
  rw [add_smul, mul_smul, mul_smul]
  exact slide_tap ..
theorem Body.stage_convex_of_slide (b : Body L X) (R : Rows X)
    (h : ∀ {t} {b₀ b₁ bm : Body L X}, Slide t b₀ b₁ bm → t ∈ Set.Icc 0 1 →
      b₀.Sep → b₁.Sep → bm.Sep → bm.ord ≤ (1-t) * b₀.ord + t * b₁.ord) :
    ConvexOn ℝ Set.univ (fun r => (b.backed R r).ord - r * R.base) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ s t hs ht he
  have hst : s = 1-t := by linarith only [he]
  subst s
  dsimp only [smul_eq_mul]
  refine (sub_le_sub_right (h (b.slide_backed R t x y) ⟨ht,by linarith only [hs]⟩
    (sep_backed ..) (sep_backed ..) (sep_backed ..)) _).trans ?_
  exact le_of_eq (by ring)
theorem Costs.stage_antitone [Costs] [Nonempty X] {b : Body L X} (R : Rows X) (hb : b.Sep) :
    Antitone (fun r => (b.backed R r).ord - r * R.base) :=
  antitone_of_convex_bdd (b.stage_convex_of_slide R Costs.ord_slide)
    (Costs.tendsto_cost R hb).isBoundedUnder_le
end OAI.NumberTheory.Beal.Cone
end
end
end
