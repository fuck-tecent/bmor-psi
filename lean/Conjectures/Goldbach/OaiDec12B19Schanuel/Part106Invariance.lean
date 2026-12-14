import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part033TailLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part049Disc
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part053NormalRegister
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part055StepArrow
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part058DiskProducts
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part061Interpolation
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part063MatrixAction
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part075Cost
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part082Distance
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part098Horizontal
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Operations
section

noncomputable section

open OAI.Analysis

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth CAT Filter
open scoped unitInterval

variable [StateSpace.Facts] [Microstates.RepDistance] {ι α β : Type} [Finite α] [Finite β] {M : DigitScale ι}

namespace FullRegister
namespace Pairs

variable {x x' : FullRegister M α} {y : FullRegister M β} {u u' : M.Micro α} {v : M.Micro β}

theorem geo (hx : Pairs x u) (hx' : Pairs x' u') (t : I) :
    Pairs (x.geo x' t) (fun i => chord (u i) (u' i) t) := by
  rw [pairs_iff (x.represents.geo x'.represents t)]
  refine ((hx.negligible.const_mul (1 - (t : ℝ))).add (hx'.negligible.const_mul t)).bound_dist
    (.of_forall fun i => ?_)
  rw [Microstates.Pad.val_chord, StateFamily.geo, (M.isometry_inset i).map_chord]
  exact dist_chord_le ..

theorem reindex (hx : Pairs x u) (e : α ≃ β) :
    Pairs (Register.reindex e x) (fun i => (M.microstates i).reindex e (u i)) := by
  have hs : StateFamily.Represents (fun i => StateSpace.busReindex e (x.rep i)) (Register.reindex e x) :=
    x.represents.run fun _ => ComplexDigits.reindex _ e
  rw [pairs_iff hs]
  apply Scale.Negligible.symm
  exact hx.negligible.symm.congr (.of_forall fun i =>
    ((M.microstates i).dist_embed_reindex e (x.rep i) (u i)).symm)

omit [Microstates.RepDistance] in
private theorem pair_represents (x : FullRegister M α) (y : FullRegister M β) :
    StateFamily.Represents (fun i => StateSpace.busTensor (x.rep i) (y.rep i)) (Register.pair x y) :=
  (x.represents.pack y.represents).run fun _ => (ComplexDigits.binary ..).symm

theorem pair (hx : Pairs x u) (hy : Pairs y v) :
    Pairs (Register.pair x y) (fun i => (M.microstates i).tensor (u i) (v i)) := by
  rw [pairs_iff (pair_represents ..)]
  apply Scale.Negligible.symm
  exact Scale.negligible_sq_add hx.negligible.symm hy.negligible.symm
    (.of_forall fun _ => (Microstates.sq_embed_tensor ..).le)

theorem lineup {x : α → FullRegister M Unit} {u : α → M.Micro Unit}
    (hx : ∀ a, Pairs (x a) (u a)) :
    Pairs (Register.lineup x) (fun i => (M.microstates i).tensorScalars fun a => u a i) := by
  let := Fintype.ofFinite α
  have hs : StateFamily.Represents (fun i => StateSpace.digitTensorScalars fun a => (x a).rep i) (Register.lineup x) :=
    (StateFamily.Represents.packPi (fun a => (x a).represents)).run fun _ => (ComplexDigits.singles ..).symm
  rw [pairs_iff hs]
  exact (Scale.negligible_of_sum_sq _ (fun a => (hx a).negligible.symm)
    (.of_forall fun _ => (Microstates.sq_embed_tensorScalars ..).le)).symm

theorem deck {J : α → Type} [∀ a, Finite (J a)]
    {x : ∀ a, FullRegister M (J a)} {u : ∀ a, M.Micro (J a)}
    (hx : ∀ a, Pairs (x a) (u a)) :
    Pairs (Register.deck x) (fun i => (M.microstates i).tensorFamily fun a => u a i) := by
  let := Fintype.ofFinite α
  have hs : StateFamily.Represents (fun i => StateSpace.digitTensorFamily fun a => (x a).rep i) (Register.deck x) :=
    (StateFamily.Represents.packPi (fun a => (x a).represents)).run fun _ => (ComplexDigits.sigma ..).symm
  rw [pairs_iff hs]
  exact (Scale.negligible_of_sum_sq _ (fun a => (hx a).negligible.symm)
    (.of_forall fun _ => (Microstates.sq_embed_tensorFamily ..).le)).symm

theorem splitGrade_pair {p : M.Micro (α ⊕ β)} (h : Pairs (Register.pair x y) p) :
    Pairs x (fun i => ((M.microstates i).splitGrade (p i)).1) ∧
    Pairs y (fun i => ((M.microstates i).splitGrade (p i)).2) := by
  have ht := (h.tracks (pair_represents ..)).symm
  constructor
  · unfold Pairs
    apply Scale.Negligible.symm
    refine ht.bound_dist (.of_forall fun i => ?_)
    have le := (M.microstates i).dist_embed_leftGrade (StateSpace.busTensor (x.rep i) (y.rep i)) (p i)
    erw [StateSpace.busQ_tensor] at le
    exact le
  · unfold Pairs
    apply Scale.Negligible.symm
    refine ht.bound_dist (.of_forall fun i => ?_)
    have le := (M.microstates i).dist_embed_rightGrade (StateSpace.busTensor (x.rep i) (y.rep i)) (p i)
    erw [StateSpace.busK_tensor] at le
    exact le

end Pairs

/-! ## Tracking disks and other continuous data -/

open Metric

theorem exists_pairs_clouded [Microstates.Ready] {K : Type*} [TopologicalSpace K]
    {x : (ι → K) → FullRegister M α} (h : HasContinuousRep x) :
    ∃ u : ∀ i, C(K, (M.microstates i).Pad α), ∀ z, Pairs (x z) (fun i => u i (z i)) := by
  obtain ⟨p, hp, hc, hs⟩ := h
  exact ⟨fun i => ⟨_, (M.continuous_land i).comp (hp i)⟩,
    fun z => pairs_land (hs z) (.of_forall fun i => hc i _)⟩

theorem pairs_disc {x : (ι → ClosedUnitDisc) → FullRegister M α} (h : Disc x)
    {u : ∀ i : ι, ℂ → (M.microstates i).Pad α} (hu : ∀ i, WHolo (u i) (closedBall 0 1))
    (hr : ∀ ζ : ι → Circle, Pairs (x (rim ζ)) (fun i => u i (ζ i))) (z : ι → ClosedUnitDisc) :
    Pairs (x z) (fun i => u i (z i)) := by
  obtain ⟨p, hp, -, hs⟩ := h
  let v (i : ι) (w : ℂ) := √(M.weight i) * dist (u i w).val (M.inset i (p i w))
  let err (w : ι → ClosedUnitDisc) := trim M.U fun i => v i (w i)
  have he (w) : Pairs (x w) (fun i => u i (w i)) ↔ err w = 0 := by
    rw [pairs_iff (hs w), Scale.negligible_iff]
    exact trim_eq_zero_iff.symm
  have hsh : SubharmonicProfile err := by
    refine ⟨v, fun i => ?_, fun _ => rfl⟩
    exact (((hu i).map Microstates.Pad.wMap_val).psh_dist ((hp i).map (M.wMap_inset i))).nonneg_mul
      (Real.sqrt_nonneg _)
  refine (he z).mpr (le_antisymm
    (hsh.le_of_rim (fun ζ => ((he _).mp (hr ζ)).le) z) ?_)
  exact trim_nonneg (.of_forall fun _ => mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)

theorem pairs_fill {x : (ι → ClosedUnitDisc) → FullRegister M α} (h : Disc x)
    (u : ∀ i : ι, C(Circle, (M.microstates i).Pad α))
    (hr : ∀ ζ : ι → Circle, Pairs (x (rim ζ)) (fun i => u i (ζ i))) (z : ι → ClosedUnitDisc) :
    Pairs (x z) (fun i => fill (u i) (z i)) := by
  apply pairs_disc h (fun i => wholo_fill _)
  intro ζ
  simpa only [fill_circle] using hr ζ

theorem pairs_wCenter {x : (ι → ClosedUnitDisc) → FullRegister M α} (h : Disc x)
    (u : ∀ i : ι, C(Circle, (M.microstates i).Pad α))
    (hr : ∀ ζ : ι → Circle, Pairs (x (rim ζ)) (fun i => u i (ζ i))) :
    Pairs (x 0) (fun i => wCenter (u i)) := by
  simp_rw [← fill_zero]
  exact pairs_fill h u hr 0

theorem exists_pairs_disc [Microstates.Ready] {x : (ι → ClosedUnitDisc) → FullRegister M α} (h : Disc x) :
    ∃ u : ∀ i : ι, ℂ → (M.microstates i).Pad α, (∀ i, WHolo (u i) (closedBall 0 1)) ∧
      ∀ z : ι → ClosedUnitDisc, Pairs (x z) (fun i => u i (z i)) := by
  obtain ⟨u, hu⟩ := exists_pairs_clouded h.hasContinuousRep.on_rim
  exact ⟨_, fun _ => wholo_fill _, pairs_fill h u hu⟩

end FullRegister

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Return.Stability
section

/-!
# RotationTree stability

Here we decompose the script action on objects using
variable-parameter chords (`vgeo`), relabel and Disc centers.
Preservation principle `paint_rel`.
-/

section
noncomputable section

open OAI.Analysis

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open CAT Filter
open scoped Alphabet unitInterval

namespace Growth

variable {ι : Type*} {B : ScaledFamily ι} [StateSpace.Facts] {X Y : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]

namespace StateFamily

def vgeo (x y : StateFamily B X) (t : ι → I) : StateFamily B X :=
  fun i => chord (x i) (y i) (t i)

omit [∀ i, Alphabet (X i)] in
theorem Caps.vgeo {l u : ℝ} {x y : StateFamily B X}
    (hx : Caps l u x) (hy : Caps l u y) (t : ι → I) :
    Caps l u (vgeo x y t) :=
  (hx.and hy).mono fun _ h => h.1.chord h.2 _

section
omit [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
variable {x x' y y' : StateFamily B X} {z z' : StateFamily B Y}

omit [∀ i, AddCommGroup (X i)] in
theorem defect_vgeo_zero {f : ∀ i, X i → Y i} (h : defect f x z = 0)
    (h' : defect f x' z' = 0) (t : ι → I) :
    defect f (vgeo x x' t) (vgeo z z' t) = 0 := by
  apply le_antisymm _ (defect_nonneg ..)
  apply le_trans (b := defect f x z + defect f x' z')
  · unfold defect
    rw [← Scale.eval_add]
    apply B.eval_mono
    refine .of_forall fun i => (StateSpace.defect_chord ..).trans ?_
    exact add_le_add
      (mul_le_of_le_one_left (StateSpace.defect_nonneg ..) (sub_le_self _ (t i).2.1))
      (mul_le_of_le_one_left (StateSpace.defect_nonneg ..) (t i).2.2)
  · rw [h, h', add_zero]

theorem Equivalent.vgeo (hx : x.Equivalent x') (hy : y.Equivalent y') (t : ι → I) :
    (vgeo x y t).Equivalent (vgeo x' y' t) :=
  ⟨defect_vgeo_zero hx.le hy.le _, defect_vgeo_zero hx.ge hy.ge _⟩

theorem Admissible.vgeo (hx : x.Admissible) (hy : y.Admissible) (t : ι → I) :
    (vgeo x y t).Admissible where
  bounded := by
    obtain ⟨_,_,hc,hd⟩ := hx.bounded.pair hy.bounded
    exact ⟨_,_,hc.vgeo hd t⟩
  self_id := (hx.equivalent.vgeo hy.equivalent t).le
  self_neg := defect_vgeo_zero hx.self_neg hy.self_neg _

end
end StateFamily

variable {x x' : StateFamily B X} {a a' : LimitState B X}

def LimitState.vgeo (a a' : LimitState B X) (t : ι → I) : LimitState B X :=
  (a.rep.vgeo a'.rep t).obj

theorem StateFamily.Represents.vgeo (hx : x.Represents a) (hx' : x'.Represents a') (t : ι → I) :
    (x.vgeo x' t).Represents (a.vgeo a' t) :=
  (a.live_rep.vgeo a'.live_rep t).represents.congr (hx.live.vgeo hx'.live t)
    ((hx.equivalent a.represents).vgeo (hx'.equivalent a'.represents) t)

namespace LimitState

theorem Map.vgeo {f : ∀ i, X i → Y i} {b b' : LimitState B Y}
    (h : Map f a b) (h' : Map f a' b') (t : ι → I) :
    Map f (vgeo a a' t) (vgeo b b' t) := by
  refine ⟨h.quasi, ?_⟩
  rw [← (a.represents.vgeo a'.represents t).defect_eq (b.represents.vgeo b'.represents t) h.quasi]
  exact StateFamily.defect_vgeo_zero h.vanishes h'.vanishes _

theorem vgeo_mono {b b' : LimitState B X} (h : a ≤ b) (h' : a' ≤ b') (t : ι → I) :
    vgeo a a' t ≤ vgeo b b' t :=
  map_id_iff.mp ((map_id_iff.mpr h).vgeo (map_id_iff.mpr h') t)

@[simp] theorem vgeo_self (a : LimitState B X) (t : ι → I) : vgeo a a t = a :=
  (a.represents.vgeo a.represents t).unique a.represents (funext fun _ => chord_same ..)

@[simp] theorem vgeo_const (a b : LimitState B X) (t : I) : vgeo a b (fun _ => t) = geo a b t :=
  (a.represents.vgeo b.represents _).unique (a.represents.geo b.represents t) rfl

theorem vgeo_le {b : LimitState B X} (h : a ≤ b) (h' : a' ≤ b) (t : ι → I) :
    vgeo a a' t ≤ b := by simpa using vgeo_mono h h' t

theorem le_vgeo {b : LimitState B X} (h : b ≤ a) (h' : b ≤ a') (t : ι → I) :
    b ≤ vgeo a a' t := by simpa using vgeo_mono h h' t

theorem Band.vgeo {l u} (ha : Band l u a) (ha' : Band l u a') (t : ι → I) :
    Band l u (vgeo a a' t) :=
  ⟨ha.ordered, le_vgeo ha.lower ha'.lower _, vgeo_le ha.upper ha'.upper _⟩

end LimitState
end Growth

open Growth

/-! ## Decomposition of paint -/

namespace Return

variable {ι α β : Type} {B : ScaledFamily ι} {n : ι → ℕ}
variable [StateSpace.Facts] [Finite α] [Finite β]

def rotor (g : ι → GaussianGL) (x : (Register B n (α ⊕ α))) : (Register B n (α ⊕ α)) :=
  LimitState.relabel (fun i => rotorAct _ _ (g i)) x

theorem rotor_band {l u} (g : ι → GaussianGL) {x : (Register B n (α ⊕ α))} (h : LimitState.Band l u x) :
    LimitState.Band l u (rotor g x) :=
  h.relabel (.addEquiv (fun i => rotorAdd _ _ (g i)))

theorem rotor_represents (g : ι → GaussianGL)
    {a : StateFamily B (fun i => ComplexDigits (n i) (α ⊕ α))} {x : (Register B n (α ⊕ α))} (h : a.Represents x) :
    StateFamily.Represents (fun i => Circuit.run (rotorAct _ _ (g i)) (a i)) (rotor g x) :=
  h.run (fun i => rotorAdd _ _ (g i))

theorem paint_comp (p q : RotationTree ι GaussianGL) (x : (Register B n (α ⊕ α))) :
    paint (p.comp q) x = paint p (paint q x) :=
  (paint_represents _ x.represents).unique (paint_represents _ (paint_represents _ x.represents)) (by
    funext i; rw [paintRaw_apply, paintRaw_apply, paintRaw_apply, RotationTree.comp_run])

theorem paint_mix (p q : RotationTree ι GaussianGL) (t : ι → I) (x : (Register B n (α ⊕ α))) :
    paint (p.mix q t) x = LimitState.vgeo (paint p x) (paint q x) t :=
  (paint_represents _ x.represents).unique ((paint_represents _ x.represents).vgeo (paint_represents _ x.represents) t) (by
    funext i; rw [paintRaw_apply, StateFamily.vgeo, paintRaw_apply, paintRaw_apply, RotationTree.mix_run])

/-- Boundary profile for a brush. -/
def stroke (b : ι → BoundaryRotation GaussianGL) (x : (Register B n (α ⊕ α))) (z : ι → Circle) : (Register B n (α ⊕ α)) :=
  LimitState.vgeo x (rotor (fun i => (b i).g (z i)) x) (fun i => (b i).a (z i))

theorem stroke_extendBoundary (b : ι → BoundaryRotation GaussianGL) {x : (Register B n (α ⊕ α))} (hx : LimitState.Band 0 1 x) :
    HasContinuousRep (stroke b x) ∧ extendBoundary (stroke b x) 0 = paint (.brush b) x := by
  obtain ⟨a, ha, hc⟩ := hx.exists_everywhere
  let u := fun i => (b i).boundary (fun g => Circuit.run (rotorAct _ _ g)) (a i)
  have cap (i z) : StateSpace.Caps 0 1 (u i z) := by
    let g := rotorAdd (n i) α ((b i).g z)
    exact (hc i).chord ((hc i).run g) _
  have represents (ζ) : StateFamily.Represents (fun i => u i (ζ i)) (stroke b x ζ) :=
    ha.vgeo (rotor_represents _ ha) _
  refine ⟨⟨fun i => u i, fun i => (u i).continuous, cap, represents⟩, ?_⟩
  apply (StateFamily.represents_extendBoundary_zero u cap represents).unique (paint_represents (.brush b) ha)
  funext i
  rw [paintRaw_apply, RotationTree.brush_run]
  rfl

theorem brush_disc (b : ι → BoundaryRotation GaussianGL) {x : (Register B n (α ⊕ α))} (hx : LimitState.Band 0 1 x) :
    ∃ u : (ι → ClosedUnitDisc) → (Register B n (α ⊕ α)), Disc u ∧
      (∀ z, u (rim z) = stroke b x z) ∧ u 0 = paint (.brush b) x :=
  let ⟨hc, e⟩ := stroke_extendBoundary b hx
  ⟨_, hc.disc_extendBoundary, hc.extendBoundary_rim, e⟩

variable {ok : (ι → GaussianGL) → Prop}

/-- Joint action of a script preserves a Disc-geodesically closed invariant,
given initial caps [0,1] and stability under the chosen allowable class of rotations. -/
theorem paint_rel (R : (Register B n (α ⊕ α)) → (Register B n (β ⊕ β)) → Prop)
    (hr : ∀ {g x y}, ok g → R x y → R (rotor g x) (rotor g y))
    (hc : ∀ {x y x' y'}, R x y → R x' y' → ∀ t, R (LimitState.vgeo x x' t) (LimitState.vgeo y y' t))
    (hw : ∀ {u v}, Disc u → Disc v → (∀ z, R (u (rim z)) (v (rim z))) → R (u 0) (v 0))
    {p : RotationTree ι GaussianGL} (hp : p.Limited ok) {x y} (hx : LimitState.Band 0 1 x)
    (hy : LimitState.Band 0 1 y) (h : R x y) :
    R (paint p x) (paint p y) := by
  induction p generalizing x y with
  | brush b =>
    obtain ⟨u, du, eu, xu⟩ := brush_disc b hx
    obtain ⟨v, dv, ev, yv⟩ := brush_disc b hy
    rw [← xu, ← yv]
    refine hw du dv fun ζ => ?_
    rw [eu,ev]
    exact hc h (hr (RotationTree.limited_brush.mp hp ζ) h) _
  | comp p q ih jh =>
    rw [paint_comp, paint_comp]
    rw [RotationTree.limited_comp] at hp
    exact ih hp.1 (paint_band q hx) (paint_band q hy) (jh hp.2 hx hy h)
  | mix p q t ih jh =>
    rw [paint_mix, paint_mix]
    rw [RotationTree.limited_mix] at hp
    exact hc (ih hp.1 hx hy h) (jh hp.2 hx hy h) _

theorem paint_prop (P : (Register B n (α ⊕ α)) → Prop)
    (hr : ∀ {g x}, ok g → P x → P (rotor g x))
    (hc : ∀ {x y}, P x → P y → ∀ t, P (LimitState.vgeo x y t))
    (hw : ∀ {u}, Disc u → (∀ z, P (u (rim z))) → P (u 0))
    {p : RotationTree ι GaussianGL} (hp : p.Limited ok) {x} (hx : LimitState.Band 0 1 x)
    (h : P x) :
    P (paint p x) :=
  paint_rel (fun x _ => P x) (fun ho => hr ho) (fun ha => hc ha) (fun du _ => hw du)
    hp hx hx h

end Return
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Return.Bounds
section

/-!
# Bounds for full registers

We control the order relative to the marker and require that the action lift
to the microscopic scale. We formulate the closure properties needed to
preserve these bounds under repeated projection.
-/

section

namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open Growth LimitState Register FullRegister
open scoped Alphabet

variable [StateSpace.Facts] [Microstates.Ready]
variable {ι α : Type} {M : DigitScale ι} [Finite α]

structure RegisterBounds (x : FullRegister M α) : Prop where
  here : Here (marker M α) x
  tight : Tight x
  maxwell : Register.Maxwell M x
  liftable : Liftable x

theorem RegisterBounds.band {x : FullRegister M α} (h : RegisterBounds x) : Band 0 1 x :=
  h.here.band

/-- Controlled custody on a metric-closed set (within the normal class of the marker). -/
structure ClosedDomain (t : Set (FullRegister M α)) : Prop where
  regBounds {x} : x ∈ t → RegisterBounds x
  closed {x y} : (∀ n, x n ∈ t) → Here (marker M α) y → SqLim x y → y ∈ t

/-- Assembly node: propagation of custody. -/
class BoundsStable : Prop where
  regBounds_inf [StateSpace.Facts] [Microstates.Ready] {ι α : Type} {M : DigitScale ι} [Finite α] {x y : FullRegister M α} :
    RegisterBounds x → RegisterBounds y → RegisterBounds (x ⊓ y)
  /-- Stable custody domains for both sides of the projector. Used for making
  sure localization on a side does not degenerate along an iteration. -/
  regBounds_kept [StateSpace.Facts] [Microstates.Ready] {ι α : Type} {M : DigitScale ι} [Finite α]
      {s : RotationTree ι GaussianGL → Prop} {a b q m : FullRegister M α}
      (hs : Charged s) (hw : Modest M s) (hf : MetricFixed s (pair a b))
      (ha : RegisterBounds a) (hb : RegisterBounds b) (hq : RegisterBounds q) (hm : RegisterBounds m) :
      ∃ t u : Set (FullRegister M α), ClosedDomain t ∧ ClosedDomain u ∧ a ∈ t ∧ b ∈ u ∧ q ∈ t ∧ m ∈ u ∧
        ∀ x ∈ t, ∀ y ∈ u,
          (fit s (pair a b) x y).1 ∈ t ∧ (fit s (pair a b) x y).2 ∈ u

export BoundsStable (regBounds_kept)

variable [BoundsStable]
variable {s : RotationTree ι GaussianGL → Prop} {a b q m : FullRegister M α}

theorem RegisterBounds.inf {x y : FullRegister M α} (hx : RegisterBounds x) (hy : RegisterBounds y) :
    RegisterBounds (x ⊓ y) :=
  BoundsStable.regBounds_inf hx hy

theorem regBounds_stop (hs : Charged s) (hw : Modest M s) (hf : MetricFixed s (pair a b))
    (ha : RegisterBounds a) (hb : RegisterBounds b) (hq : RegisterBounds q) (hm : RegisterBounds m) :
    ∃ t : Set (FullRegister M α), q ∈ t ∧ (∀ x ∈ t, RegisterBounds x) ∧
      (∀ x ∈ t, (fit s (pair a b) x m).1 ∈ t) ∧
      ∀ x y, (∀ n, x n ∈ t) → Here (marker M α) y → SqLim x y → y ∈ t :=
  let ⟨t,_,et,_,_,_,hq,hm,k⟩ := regBounds_kept hs hw hf ha hb hq hm
  ⟨t, hq, fun _ => et.regBounds, fun x hx => (k x hx _ hm).1, fun _ _ => et.closed⟩

theorem regBounds_fit (hs : Charged s) (hw : Modest M s) (hf : MetricFixed s (pair a b))
    (ha : RegisterBounds a) (hb : RegisterBounds b) (hq : RegisterBounds q) (hm : RegisterBounds m) :
    RegisterBounds (fit s (pair a b) q m).1 ∧ RegisterBounds (fit s (pair a b) q m).2 :=
  let ⟨_,_,et,eu,_,_,hq,hm,k⟩ := regBounds_kept hs hw hf ha hb hq hm
  ⟨et.regBounds (k q hq m hm).1, eu.regBounds (k q hq m hm).2⟩

end OAI.NumberTheory.Transcendence.Schanuel.Return

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Return.Coordinates
section

/-!
# Steering in wire coordinates

Rotors act on labels. We also express them as turns, using the
**inverse transpose** rotation of the twin. This wire matrix
is again obtained from a 2×2 matrix and hence commutes with
horizontal matrices (from the other factor). In this file we derive the
wire matrix description by arrows. See also `Return.Twin` for conventions.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open Matrix MovingFlags Growth LimitState Register
open scoped Alphabet

variable {ι α β : Type}

namespace Twin

/-! ## Horizontal matrices -/

def across {R : Type*} [Zero R] (A : Matrix β α R) :
    Matrix (β ⊕ β) (α ⊕ α) R :=
  fromBlocks A 0 0 A

variable {u : Ultrafilter ι}

lemma across_all {r : LogScale u} {q} {A : Matrix β α (UltraGerm u ℂ)}
    (h : r.All q A) : r.All q (across A) := by
  rintro (i|i) (j|j)
  exacts [h i j, r.good_zero, r.good_zero, h i j]

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma across_gl {r : LogScale u} {q} {A : Matrix β α (UltraGerm u ℂ)} {B : Matrix α β (UltraGerm u ℂ)}
    (h : r.TwoWay q A B) :
    r.TwoWay q (across A) (across B) :=
  ⟨h.toInversePair.fromBlocks h.toInversePair, across_all h.fwd, across_all h.bwd⟩

omit [Fintype α] in
@[simp] lemma across_scalar (z : UltraGerm u ℂ) :
    across (z • (1 : Matrix α α (UltraGerm u ℂ))) = z • (1 : Matrix (α ⊕ α) (α ⊕ α) (UltraGerm u ℂ)) := by
  ext i j
  cases i <;> cases j <;> simp [across, Matrix.one_apply]

/-! ## Wire matrix -/

variable (u)
variable (α)

def signal : (ι → GaussianGL) →* Matrix (Fin 2) (Fin 2) (UltraGerm u ℂ) where
  toFun g := matrixGerm u (fun i => (g i).1.map GaussianInt.toComplex)
  map_one' := by simp [matrixGerm_one]
  map_mul' g h := by simp [Matrix.map_mul, matrixGerm_mul]

lemma flicker_mat (A : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    matrixGerm u (fun i => mat α (A i)) = mat α (matrixGerm u A) := by
  ext i j
  cases i <;> cases j <;> simp [mat_apply, matrixGerm_apply, scalar_apply, diagonal_apply] <;>
    split <;> rfl

lemma mat_all {r : LogScale u} {q} {A : Matrix (Fin 2) (Fin 2) (UltraGerm u ℂ)}
    (h : r.All q A) : r.All q (mat α A) := by
  rintro (i|i) (j|j) <;> simp [mat_apply, scalar_apply, diagonal_apply] <;>
    split <;> first | apply h | exact r.good_zero

/-- Inverse transpose. This acts in **wire** coordinates. -/
def wire : (ι → GaussianGL) →* Matrix (α ⊕ α) (α ⊕ α) (UltraGerm u ℂ) where
  toFun g := mat α (signal u g⁻¹)ᵀ
  map_one' := by simp
  map_mul' _ _ := by simp

lemma wire_flicker (g : ι → GaussianGL) :
    wire α u g = matrixGerm u (fun i => ((mat α (g i)⁻¹.val).map GaussianInt.toComplex)ᵀ) := by
  change mat α (matrixGerm u (fun i => (g i)⁻¹.val.map GaussianInt.toComplex))ᵀ = _
  rw [← transpose_mat, ← flicker_mat]
  simp_rw [map_mat]
  rfl

variable {α u}

lemma interchange (g : ι → GaussianGL) (A : Matrix β α (UltraGerm u ℂ)) :
    wire β u g * across A = across A * wire α u g :=
  mat_interchange _ (signal u g⁻¹)ᵀ A

lemma wire_wide {M : DigitScale ι} {g : ι → GaussianGL} (h : BoundedGaussianGL M g) :
    M.WideGL (wire α M.U g) (wire α M.U g⁻¹) := by
  constructor
  · exact ⟨by rw [← map_mul, mul_inv_cancel, map_one],
      by rw [← map_mul, inv_mul_cancel, map_one]⟩
  · exact mat_all α _ (A := (signal M.U g⁻¹)ᵀ) fun i j => h.2 j i
  · change M.Wide (mat α (signal M.U g⁻¹⁻¹)ᵀ)
    rw [inv_inv]
    exact mat_all α _ fun i j => h.1 j i

end Twin

open Twin

variable {B : ScaledFamily ι} {n : ι → ℕ} [StateSpace.Facts] [Fintype α] [DecidableEq α]

theorem wire_arrow (g : ι → GaussianGL) (x y : (Register B n (α ⊕ α))) :
    Arrow (wire α B.U g) x y ↔ rotor g x ≤ y := by
  rw [wire_flicker, arrow_flicker, rotor]
  simp_rw [← rotorAdd_toEquiv]
  rw [relabel_le (.addEquiv _)]
  congr! 3
  funext a
  rw [transpose_transpose, ComplexDigits.round_Gaussian, ← spin_apply, ← rotorAct_eq, map_inv]
  rfl

theorem wire_arrow_inv (g : ι → GaussianGL) (x y : (Register B n (α ⊕ α))) :
    Arrow (wire α B.U g⁻¹) x y ↔ x ≤ rotor g y := by
  rw [wire_flicker, arrow_flicker, rotor]
  simp_rw [← rotorAdd_toEquiv]
  rw [le_relabel (.addEquiv _)]
  congr! 3
  funext a
  rw [transpose_transpose, ComplexDigits.round_Gaussian, ← spin_apply, ← rotorAct_eq,
      Pi.inv_apply, inv_inv]
  rfl

end OAI.NumberTheory.Transcendence.Schanuel.Return

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth LimitState Register Filter Topology
open scoped Alphabet

variable {ι α : Type}

namespace FullRegister

variable (M : DigitScale ι) [Finite α]

private def markRaw (s : ι → ℕ) :
    StateFamily M.toScaledFamily (fun i => ComplexDigits (M.width i) α) :=
  StateFamily.forward (fun i => ComplexDigits.place 0 (M.width i)) 1
    (StateFamily.anchor M.toScaledFamily (fun i => ComplexDigits (s i) α) 0)

variable [StateSpace.Facts] [DigitScale.Facts]

private def losses (x : FullRegister M α) (d : ι → ℕ) (i : ι) : ℝ :=
  M.weight i *
    (StateSpace.D (markRaw M (M.N + d) i) (x.rep i) + StateSpace.D (x.rep i) (markRaw M (M.N - d) i))

private lemma boxed_losses (x : FullRegister M α) (d : ι → ℕ) :
    Boxed d x ↔ Tendsto (losses M x d) M.U (𝓝 0) := by
  have s (d) : StateFamily.Represents (markRaw M d) (step M.toScaledFamily M.width α d) :=
    (StateFamily.represents_anchor ..).forward (M.quasi_place ..) 1
  rw [Boxed, LimitState.le_def, LimitState.le_def, ← add_eq_zero_iff_of_nonneg (D_nonneg ..) (D_nonneg ..),
    ← (s _).D_eq x.represents, ← x.represents.D_eq (s _)]
  unfold StateFamily.D StateFamily.defect
  rw [← Scale.eval_add]
  exact M.eval_eq_zero_iff

variable {M}

theorem padded_iff_tests (x : FullRegister M α) :
    Padded x ↔ ∀ n : ℕ, Boxed (fun i => M.N i / (n+1)) x := by
  constructor
  · rintro ⟨d,hd,h⟩ n
    apply h.enlarge
    filter_upwards [hd (n+1)] with i hi
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), mul_comm]
    exact_mod_cast hi
  intro h
  have : CAT.UL.Free M.U := ⟨M.N, M.N_tendsto⟩
  obtain ⟨n, hn, hl⟩ := CAT.UL.diagonal (P := fun n i =>
    |losses M x (fun i => M.N i / (n+1)) i| < 1/((n:ℝ)+1)) (fun n =>
      ((boxed_losses M x _).mp (h n)).abs.eventually (gt_mem_nhds (by rw [abs_zero]; positivity)))
  refine ⟨fun i => M.N i / (n i + 1), ?_, (boxed_losses ..).mpr ?_⟩
  · intro c
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hn).eventually (eventually_ge_atTop c)]
      with i hi
    have hci : c ≤ (n i : ℝ)+1 := hi.trans (le_add_of_nonneg_right zero_le_one)
    apply le_trans (mul_le_mul_of_nonneg_right hci (Nat.cast_nonneg _))
    exact_mod_cast Nat.mul_div_le (M.N i) (n i + 1)
  · refine squeeze_zero_norm' ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp hn)
    exact hl.mono fun i hi => hi.le

theorem Padded.vgeo {x y : FullRegister M α} (hx : Padded x) (hy : Padded y) (t) :
    Padded (LimitState.vgeo x y t) := by
  rw [padded_iff_tests] at *
  intro n
  exact ⟨le_vgeo (hx n).1 (hy n).1 _, vgeo_le (hx n).2 (hy n).2 _⟩

end FullRegister

open FullRegister

theorem Growth.Disc.padded_of_rim [StateSpace.Facts] [DigitScale.Facts] [Finite α] {M : DigitScale ι}
    {u : (ι → ClosedUnitDisc) → FullRegister M α} (du : Disc u) (h : ∀ z, Padded (u (rim z))) (w) :
    Padded (u w) := by
  rw [padded_iff_tests]
  intro n
  refine ⟨(Disc.const (band_step ..)).le_of_rim du (fun z =>
    ((padded_iff_tests _).mp (h z) n).1) w, ?_⟩
  exact du.le_of_rim (Disc.const (band_step ..)) (fun z =>
    ((padded_iff_tests _).mp (h z) n).2) w

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Return.Products
section

/-!
# Products for the return projector

The obvious horizontal product rules also have an important vertical converse:
if a twin state is fixed by a vertical **reflection**, it splits, i.e. is
itself a vertical product. This file proves this for the bus at any bit-width
over a mantle. The obstruction before passing to the mesoscopic scale is that
the doubled coordinate projection, rather than the projection itself,
preserves the state.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth LimitState Register Filter
open scoped Alphabet

variable {ι α β : Type} {B : ScaledFamily ι} {n : ι → ℕ}

namespace Return

/-! ## Horizontal products of fixed states -/

variable [StateSpace.Facts] [Finite α] [Finite β]
variable {s : RotationTree ι GaussianGL → Prop}

theorem MetricFixed.reindex {x : (Register B n (α ⊕ α))} (hx : MetricFixed s x) (e : α ≃ β) :
    MetricFixed s (Register.reindex (e.sumCongr e) x) := by
  intro p hp
  rw [paint_reindex, Register.reindex, Register.reindex, sq_relabel (.addEquiv _)]
  exact hx p hp

theorem sq_braid (x x' : (Register B n (α ⊕ α))) (y y' : (Register B n (β ⊕ β))) :
    sq (braid x y) (braid x' y') = sq x x' + sq y y' := by
  rw [braid_rel, braid_rel, sq_relabel (.addEquiv _), sq_pack]

theorem MetricFixed.braid {x : (Register B n (α ⊕ α))} {y : (Register B n (β ⊕ β))} (hx : MetricFixed s x) (hy : MetricFixed s y) :
    MetricFixed s (Return.braid x y) := by
  intro p hp
  rw [paint_braid, sq_braid, hx p hp, hy p hp, add_zero]

theorem braid_pair (x x' : Register B n α) (y y' : Register B n β) :
    braid (pair x x') (pair y y') = pair (pair x y) (pair x' y') :=
  reindex_shuffle_pair ..

theorem MetricFixed.hpair {x x' : Register B n α} {y y' : Register B n β}
    (hx : MetricFixed s (pair x x')) (hy : MetricFixed s (pair y y')) :
    MetricFixed s (pair (pair x y) (pair x' y')) := by
  rw [← braid_pair]
  exact hx.braid hy

end Return

/-! ## Dropping the 2 -/

namespace Bits

/-- Bit rotation to the left: a permutation near doubling. -/
def rol : (n : ℕ) → Equiv.Perm (Bits n)
  | 0 => Equiv.refl _
  | m+1 =>
    ((chart m 1 rfl).trans (Equiv.prodComm ..)).trans (chart 1 m (Nat.add_comm ..)).symm

theorem rol_succ (m : ℕ) (x : Bits (m+1)) :
    rol (m+1) x = (cut m 1 x).val + (x + x) := by
  rw [rol, Equiv.trans_apply, chart_symm_apply]
  change place 0 _ (cut m 1 x) + high _ (low _ x) = _
  rw [place, pow_zero, one_mul]
  congr 1
  obtain ⟨z, rfl⟩ : ∃ z : ℤ, (z : Bits (m+1)) = x :=
    ⟨x.val, by simp⟩
  rw [map_intCast, high_intCast, show m + 1 - m = 1 by omega, pow_one, two_mul]

theorem rol_near (M : DigitScale ι) (n : ι → ℕ) :
    M.Near (fun i => (rol (n i) : Bits (n i) → _)) (fun _ x => x + x) := by
  apply Scale.Thin.of_encard_bound (fun _ => 2) (M.eval_const _).le
  have bd (k) :
      (Set.range (fun x : Bits k => rol k x - (x + x))).encard ≤ ↑(2 : ℕ) := by
    refine le_trans (Set.encard_mono (b := Set.range (fun b : Bits 1 => (b.val : Bits k))) ?_) ?_
    · rintro _ ⟨x, rfl⟩
      cases k with
      | zero => exact ⟨0, Subsingleton.elim (α := ZMod 1) ..⟩
      | succ m => exact ⟨cut m 1 x, by simp [rol_succ]⟩
    · rw [← Set.image_univ]
      refine le_trans (Set.encard_image_le ..) ?_
      simp [Bits]
  exact .of_forall fun _ => bd _

end Bits

namespace ComplexDigits

def rol (n : ℕ) (α : Type) : Equiv.Perm (ComplexDigits n α) :=
  Equiv.piCongrRight fun _ => (Bits.rol n).prodCongr (Bits.rol n)

theorem rol_near (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α] :
    M.Near (fun i => (rol (n i) α : ComplexDigits (n i) α → _)) (fun _ x => x + x) :=
  .pi fun a =>
    ((Bits.rol_near M n).comp_right (fun i (x : ComplexDigits (n i) α) => (x a).1)).pair
    ((Bits.rol_near M n).comp_right (fun i (x : ComplexDigits (n i) α) => (x a).2))

end ComplexDigits

variable [StateSpace.Facts]

theorem Register.map_add_self_iff (M : DigitScale ι) [Finite α]
    {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    {a : LimitState M.toScaledFamily X} {b : Register M.toScaledFamily n α} {f : ∀ i, X i → ComplexDigits (n i) α} :
    Map (fun i x => f i x + f i x) a b ↔ Map f a b := by
  refine ⟨fun h => ?_, fun h => h.add h⟩
  have hn := ComplexDigits.rol_near M n α
  have hr := ((map_self b).add (map_self b)).of_near hn.symm
  have he : M.QuasiAdditiveEquiv (fun i => ComplexDigits.rol (n i) α) := hr.quasi
  have h₁ := h.of_near (hn.symm.comp_right f)
  rw [← relabel_eq_of_length he hr le_rfl, map_to_relabel he] at h₁
  simpa only [Equiv.symm_apply_apply] using h₁

/-! ## Reflection and splitting -/

namespace Growth.LimitState

variable {X Q K : ι → Type}
  [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]
  [∀ i, Alphabet (X i)] [∀ i, Alphabet (Q i)] [∀ i, Alphabet (K i)]

/-- Splitting by a projector. -/
theorem eq_pack_grade {a : LimitState B X} (e : ∀ i, X i ≃+ Q i × K i)
    (h : Map (fun i x => (e i).symm ((e i x).1, 0)) a a) :
    relabel (fun i => (e i).symm.toEquiv)
      (pack (gradeQuotient (fun i => (e i).toEquiv) a) (gradeKernel (fun i => (e i).toEquiv) a)) = a := by
  have ht : Tile (fun i => (e i).toEquiv) := fun _ => GoodChart.of_addEquiv _
  refine relabel_eq_of_length (.addEquiv _) ?_ ?_
  · rw [map_from_pack (Scale.QuasiAdditiveEquiv.addEquiv _).quasi]
    exact ⟨(map_gradeQuotient ht).mpr h, map_incl ht a⟩
  · rw [length_pack, length_grade ht]

end Growth.LimitState

namespace Return

variable [Finite α] (M : DigitScale ι)

/-- A dimer is a vertical product iff it is fixed by the reflection. -/
theorem reflect_iff (x : Register M.toScaledFamily n (α ⊕ α)) :
    paint (.const (phase (-1) 1)) x = x ↔ ∃ a b, pair a b = x := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [paint_const] at h
    have hr : Map (fun i => rotorAct (n i) α (phase (-1) 1)) x x :=
      (le_relabel (.addEquiv (fun i => rotorAdd _ _ _))).mp h.ge
    refine ⟨_, _, eq_pack_grade (fun i => ComplexDigits.binary (n i) α α) ?_⟩
    refine (map_add_self_iff M).mp (((map_self x).sub hr).congr ?_)
    intro i p
    apply (ComplexDigits.binary (n i) α α).injective
    rw [map_sub, id_eq, binary_phase, map_add, AddEquiv.apply_symm_apply]
    apply Prod.ext <;> simp [ComplexDigits.slotPhase_neg_one]
  · rintro ⟨a,b,rfl⟩
    rw [paint_phase, dye_neg_one, dye_one]

theorem Firm.exists_pair {s : RotationTree ι GaussianGL → Prop} (hs : Charged s)
    {x : Register M.toScaledFamily n (α ⊕ α)} (h : Firm s x) :
    ∃ a b, pair a b = x :=
  (reflect_iff M _).mp (h _ hs.reflect_ok)

theorem pair_fit_iff (s : RotationTree ι GaussianGL → Prop) (r : Register M.toScaledFamily n (α ⊕ α))
    (x y : Register M.toScaledFamily n α) :
    pair (fit s r x y).1 (fit s r x y).2 = press s r (pair x y) ↔
      paint (.const (phase (-1) 1)) (press s r (pair x y)) = press s r (pair x y) := by
  rw [reflect_iff M]
  constructor
  · exact fun h => ⟨_,_,h⟩
  rintro ⟨a,b,e⟩
  unfold fit
  split
  · rename_i h
    exact h.choose_spec
  · rename_i h
    exact (h ⟨⟨a,b⟩, e⟩).elim

/-! ## Further squared distance laws -/

theorem sq_paint (p : RotationTree ι GaussianGL) (x y : (Register B n (α ⊕ α))) :
    sq (paint p x) (paint p y) ≤ sq x y := by
  rw [← (paint_represents p x.represents).sq_eq (paint_represents p y.represents),
      ← sq_rep x]
  exact p.sq_applyRaw ..

variable {s : RotationTree ι GaussianGL → Prop}

theorem MetricFixed.congr {x y : (Register B n (α ⊕ α))} (hx : MetricFixed s x) (h : sq x y = 0) : MetricFixed s y :=
  fun p hp => sq_trans
    (le_antisymm ((sq_paint p y x).trans_eq ((sq_comm y x).trans h)) (sq_ge_zero ..))
    (sq_trans (hx p hp) h)

theorem MetricFixed.shift {x : (Register B n (α ⊕ α))} (hx : MetricFixed s x) (t : ℝ) : MetricFixed s (x.shift t) := by
  intro p hp
  rw [paint_shift, sq_shift_shift]
  exact hx p hp

end Return

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Lifts
section

noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open Growth CAT Filter
open scoped unitInterval

variable {ι α β : Type} {M : DigitScale ι} [StateSpace.Facts]

namespace FullRegister

variable [Finite α] [Finite β]

/-- Variable chord, as in `Pairs.geo`. -/
lemma Pairs.vgeo [Microstates.RepDistance] {x y : FullRegister M α} {z w : M.Micro α} (hx : Pairs x z)
    (hy : Pairs y w) (t : ι → I) :
    Pairs (x.vgeo y t) (fun i => chord (z i) (w i) (t i)) := by
  rw [pairs_iff (x.represents.vgeo y.represents t)]
  refine (hx.negligible.add hy.negligible).bound_dist (.of_forall fun i => ?_)
  rw [Microstates.Pad.val_chord, StateFamily.vgeo, (M.isometry_inset i).map_chord]
  refine (dist_chord_le ..).trans (add_le_add ?_ ?_)
  · exact mul_le_of_le_one_left dist_nonneg (sub_le_self _ (t i).2.1)
  · exact mul_le_of_le_one_left dist_nonneg (t i).2.2

variable [Microstates.Ready]

lemma Liftable.congr_sq {x y : FullRegister M α} (hx : Liftable x)
    (h : LimitState.sq x y = 0) : Liftable y :=
  let ⟨_, hz, hw⟩ := hx
  ⟨_, hz.of_sq h, hw⟩

variable [Microstates.GLAction]

/-- Closedness for the scaled squared distance. -/
lemma liftable_of_approx (x : FullRegister M α)
    (h : ∀ ε > (0 : ℝ), ∃ y : FullRegister M α,
      Liftable y ∧ LimitState.sq y x ≤ algebraMap ℝ _ ε) :
    Liftable x := by
  obtain ⟨_, ⟨_, -, hx⟩, -⟩ := h 1 one_pos
  choose p _ pm pn using fun i => (M.microstates i).exists_continuous_project_maxwell ⟨_, hx i⟩
  let v i := M.inset i (x.rep i)
  refine ⟨fun i => p i (v i), ?_, fun i => pm i _⟩
  unfold Pairs Scale.Negligible
  refine le_antisymm ?_ (M.eval_nonneg (.of_forall fun _ => sq_nonneg _))
  have e : trim M.U (fun _ => 0) = 0 := by simp
  rw [← e]
  refine trim_gap ?_
  intro ε hε
  rw [e, zero_add]
  obtain ⟨y, ⟨z, hy, hz⟩, he⟩ := h ε hε
  have hv : M.toScale.Negligible (fun i => dist (v i) (v i)) := by simp [Scale.negligible_zero]
  have hy' : M.eval (fun i => dist (z i).val (v i) ^ 2) ≤ algebraMap ℝ _ ε := by
    apply (hy.negligible.dist_sub_dist hv).sub_le
    simp only [v, DigitScale.dist_inset]
    exact he
  refine le_trans ?_ hy'
  exact M.eval_mono (.of_forall fun i =>
    pow_le_pow_left₀ dist_nonneg (pn i (v i) _ (hz i)) 2)

variable [Microstates.RepDistance]

/-- Lift a hasContinuousRep family pointwise and continuously. -/
lemma lift_clouded {K : Type*} [TopologicalSpace K] [Nonempty K]
    {x : (ι → K) → FullRegister M α} (h : HasContinuousRep x)
    (hx : ∀ z, Liftable (x z)) :
    ∃ u : ∀ i, C(K, (M.microstates i).Pad α), (∀ i z, Microstates.Maxwell (u i z)) ∧
      ∀ z, Pairs (x z) (fun i => u i (z i)) := by
  inhabit K
  obtain ⟨_, -, hm⟩ := hx default
  choose p pc pm pn using fun i => (M.microstates i).exists_continuous_project_maxwell ⟨_, hm i⟩
  obtain ⟨f, hf, -, hs⟩ := h
  refine ⟨fun i => ⟨_, (pc i).comp ((M.isometry_inset i).continuous.comp (hf i))⟩,
    (fun i _ => pm i _), fun z => ?_⟩
  obtain ⟨_, hp, hq⟩ := hx z
  rw [pairs_iff (hs z)]
  exact (hp.tracks (hs z)).bound_dist (.of_forall fun i => pn i _ _ (hq i))

/-- Disk closure. -/
lemma liftable_of_rim {x : (ι → ClosedUnitDisc) → FullRegister M α} (d : Disc x)
    (hx : ∀ z, Liftable (x (rim z))) (z) : Liftable (x z) :=
  let ⟨u, hm, hp⟩ := lift_clouded d.hasContinuousRep.on_rim hx
  ⟨_, pairs_fill d u hp z, fun i => Microstates.Maxwell.fill (hm i) (z i).property⟩

lemma Liftable.geo {x y : FullRegister M α} (hx : Liftable x) (hy : Liftable y) (t : I) :
    Liftable (x.geo y t) :=
  let ⟨_, p, u⟩ := hx
  let ⟨_, q, v⟩ := hy
  ⟨_, p.geo q t, fun i => (u i).chord (v i) _⟩

lemma Liftable.vgeo {x y : FullRegister M α} (hx : Liftable x) (hy : Liftable y) (t : ι → I) :
    Liftable (x.vgeo y t) :=
  let ⟨_, p, u⟩ := hx
  let ⟨_, q, v⟩ := hy
  ⟨_, p.vgeo q t, fun i => (u i).chord (v i) _⟩

lemma Liftable.reindex {x : FullRegister M α} (hx : Liftable x) (e : α ≃ β) :
    Liftable (Register.reindex e x) :=
  let ⟨_, p, u⟩ := hx
  ⟨_, p.reindex e, fun i => (u i).reindex e⟩

lemma Liftable.pair {x : FullRegister M α} {y : FullRegister M β} (hx : Liftable x) (hy : Liftable y) :
    Liftable (Register.pair x y) :=
  let ⟨_, p, u⟩ := hx
  let ⟨_, q, v⟩ := hy
  ⟨_, p.pair q, fun i => (u i).tensor (v i)⟩

lemma liftable_pair_iff {x : FullRegister M α} {y : FullRegister M β} :
    Liftable (Register.pair x y) ↔ Liftable x ∧ Liftable y := by
  refine ⟨?_, fun h => h.1.pair h.2⟩
  rintro ⟨_, p, u⟩
  exact ⟨⟨_, p.splitGrade_pair.1, fun i => (u i).splitGrade.1⟩, ⟨_, p.splitGrade_pair.2, fun i => (u i).splitGrade.2⟩⟩

lemma Liftable.lineup {x : α → FullRegister M Unit} (hx : ∀ i, Liftable (x i)) :
    Liftable (Register.lineup x) := by
  choose z p u using hx
  exact ⟨_, Pairs.lineup p, fun i => (Microstates.maxwell_tensorScalars_iff _).mpr (fun j => u j i)⟩

end FullRegister

/-! ## Grading -/

open MovingFlags

namespace Register

variable {B : ScaledFamily ι} {n : ι → ℕ}

omit [StateSpace.Facts] in
lemma tile_bus : Tile (fun i => (ComplexDigits.binary (n i) α β).toEquiv) :=
  fun _ => GoodChart.of_addEquiv _

variable [Finite α] [Finite β]

/-- Read the first block of a tray by grading. -/
def gradeLeft (x : Register B n (α ⊕ β)) : Register B n α :=
  LimitState.gradeQuotient (fun _ => (ComplexDigits.binary ..).toEquiv) x

/-- The second block by grading. -/
def gradeRight (x : Register B n (α ⊕ β)) : Register B n β :=
  LimitState.gradeKernel (fun _ => (ComplexDigits.binary ..).toEquiv) x

variable [DecidableEq α] [DecidableEq β]

lemma le_gradeLeft {x : Register B n (α ⊕ β)} {y : Register B n α} :
    y ≤ gradeLeft x ↔
      Arrow ((1 : Matrix (α ⊕ β) (α ⊕ β) _).submatrix id Sum.inl) y x := by
  rw [gradeLeft, LimitState.le_gradeQuotient tile_bus]
  refine LimitState.map_near (.of_eventually ?_)
  filter_upwards
    [q_restrict n (1 : Matrix (α ⊕ β) (α ⊕ β) (UltraGerm B.U ℂ)) Sum.inl Function.injective_id,
     q_one (α := α ⊕ β) B.U n] with i h h1 p
  rw [h1] at h
  exact funext (fun a => h p p a (fun _ => rfl) (fun b hb => (hb ⟨_, rfl⟩).elim))

lemma gradeRight_le {x : Register B n (α ⊕ β)} {y : Register B n β} :
    gradeRight x ≤ y ↔
      Arrow ((1 : Matrix (α ⊕ β) (α ⊕ β) _).submatrix Sum.inr id) x y := by
  rw [gradeRight, LimitState.gradeKernel_le tile_bus]
  refine LimitState.map_near (.of_eventually ?_)
  filter_upwards
    [q_restrict n (1 : Matrix (α ⊕ β) (α ⊕ β) (UltraGerm B.U ℂ)) id Sum.inr_injective,
     q_one (α := α ⊕ β) B.U n] with i h h1 p
  rw [h1] at h
  funext a
  apply h _ p a (fun _ => rfl)
  rintro (b | b) hb
  · exact Or.inl rfl
  · exact (hb ⟨b, rfl⟩).elim

end Register

namespace FullRegister

variable [Microstates.RepDistance] [Finite α] [Finite β]
  {x : FullRegister M (α ⊕ β)} {z : M.Micro (α ⊕ β)}

lemma Pairs.leftGrade (hx : Pairs x z) :
    Pairs (Register.gradeLeft x) (fun i => ((M.microstates i).splitGrade (z i)).1) := by
  rw [Register.gradeLeft, pairs_iff (x.represents.gradeQuotient Register.tile_bus)]
  exact (hx.negligible.symm.bound_dist
    (.of_forall fun i => (M.microstates i).dist_embed_leftGrade (x.rep i) (z i))).symm

lemma Pairs.rightGrade (hx : Pairs x z) :
    Pairs (Register.gradeRight x) (fun i => ((M.microstates i).splitGrade (z i)).2) := by
  rw [Register.gradeRight, pairs_iff (x.represents.gradeKernel Register.tile_bus)]
  exact (hx.negligible.symm.bound_dist
    (.of_forall fun i => (M.microstates i).dist_embed_rightGrade (x.rep i) (z i))).symm

variable [Microstates.Ready] [Microstates.GLAction]

lemma Liftable.gradeLeft (hx : Liftable x) : Liftable (Register.gradeLeft x) :=
  let ⟨_, p, u⟩ := hx
  ⟨_, p.leftGrade, fun i => (u i).splitGrade.1⟩

lemma Liftable.gradeRight (hx : Liftable x) : Liftable (Register.gradeRight x) :=
  let ⟨_, p, u⟩ := hx
  ⟨_, p.rightGrade, fun i => (u i).splitGrade.2⟩

end FullRegister

/-! ## Obtaining meet/join as grading of a push -/

open Growth.LimitState

namespace Register

variable [Fintype α] [DecidableEq α]

/-- Shear for reading comparator as push + grading. -/
def comparator (M : DigitScale ι) (α : Type) [DecidableEq α] :
    Matrix (α ⊕ α) (α ⊕ α) (UltraGerm M.U ℂ) := Matrix.fromBlocks 1 0 1 1

omit [StateSpace.Facts] in
lemma smallGL_comparator (M : DigitScale ι) (α : Type) [Fintype α] [DecidableEq α] :
    M.SmallGL (comparator M α)
      (Matrix.fromBlocks 1 0 (-1) 1) := by
  have h₁ : M.Small (1 : Matrix α α (UltraGerm M.U ℂ)) := LogScale.All.sub_one
  have h (g : Matrix α α (UltraGerm M.U ℂ)) (hg : M.Small g) :
      M.Small (Matrix.fromBlocks 1 0 g 1 : Matrix (α ⊕ α) (α ⊕ α) _) := by
    rintro (i | i) (j | j)
    · exact h₁ i j
    · exact M.K.log.good_zero
    · exact hg i j
    · exact h₁ i j
  exact ⟨InversePair.lower _, h _ h₁, h _ h₁.neg⟩

variable [DigitScale.Facts] {n : ι → ℕ}

variable {x y : Register M.toScaledFamily n α}

lemma comparator_inf (hx : Band 0 1 x) (hy : Band 0 1 y) :
    gradeLeft (push (comparator M α) (pair x y)) = x ⊓ y := by
  have e := band_pair.mpr ⟨hx, hy⟩
  apply eq_of_forall_le_iff
  intro z
  rw [le_inf_iff, le_gradeLeft, arrow_to_push (smallGL_comparator M α) e.lower,
    arrow_to_pair_aux (M.quasi_q ..)]
  · let f : Matrix (α ⊕ α) (α ⊕ α) (UltraGerm M.U ℂ) := Matrix.fromBlocks 1 0 (-1) 1
    have H : f * (1 : Matrix (α ⊕ α) (α ⊕ α) _).submatrix id Sum.inl =
        f.submatrix id Sum.inl := Matrix.mul_submatrix_one (Equiv.refl _) _ _
    rw [H]
    change Arrow 1 z x ∧ Arrow (-1) z y ↔ _
    rw [arrow_one, arrow_neg_iff, arrow_one]
  · exact fun i j => LogScale.All.sub_one i (.inl j)

lemma comparator_sup (hx : Band 0 1 x) (hy : Band 0 1 y) :
    gradeRight (push (comparator M α) (pair x y)) = x ⊔ y := by
  have e := band_pair.mpr ⟨hx, hy⟩
  apply eq_of_forall_ge_iff
  intro z
  rw [sup_le_iff, gradeRight_le, arrow_from_push_gl (smallGL_comparator M α) e.lower, arrow_from_pair]
  · let g : Matrix (α ⊕ α) (α ⊕ α) (UltraGerm M.U ℂ) := comparator M α
    have H : (1 : Matrix (α ⊕ α) (α ⊕ α) _).submatrix Sum.inr id * g =
        g.submatrix Sum.inr id := Matrix.one_submatrix_mul _ (Equiv.refl _) _
    rw [H]
    change Arrow 1 x z ∧ Arrow 1 y z ↔ _
    rw [arrow_one, arrow_one]
  · exact fun i j => LogScale.All.sub_one (.inr i) j

end Register

omit [StateSpace.Facts] in
lemma exists_inverse_lifts [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Type*} [Semiring A] {u : Ultrafilter ι}
    {g : Matrix β α (UltraGerm u A)} {h : Matrix α β (UltraGerm u A)}
    (e : InversePair g h) :
    ∃ G : ι → Matrix β α A, ∃ H : ι → Matrix α β A,
      matrixGerm u G = g ∧ matrixGerm u H = h ∧ ∀ i, InversePair (G i) (H i) := by
  classical
  obtain ⟨G, rfl⟩ := matrixGerm_surjective _ g
  obtain ⟨H, rfl⟩ := matrixGerm_surjective _ h
  have hu : ∀ᶠ i in u, InversePair (G i) (H i) := by
    have r := e.right
    have l := e.left
    rw [← matrixGerm_mul, ← matrixGerm_one, matrixGerm_eq] at r l
    filter_upwards [r, l] with _ r l using ⟨r, l⟩
  obtain ⟨j, hj⟩ := hu.exists
  let k (i : ι) := if InversePair (G i) (H i) then i else j
  refine ⟨fun i => G (k i), fun i => H (k i),
    matrixGerm_congr (hu.mono fun i hi => congrArg _ (ite_eq_left hi)),
    matrixGerm_congr (hu.mono fun i hi => congrArg _ (ite_eq_left hi)), fun i => ?_⟩
  dsimp only [k]
  split <;> assumption

/-! ## GL and lattice closures -/

namespace FullRegister

variable [Microstates.Ready] [Microstates.GLAction] [Microstates.Paired]

section

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix α β (UltraGerm M.U ℂ)}
  {x : FullRegister M α}

lemma Liftable.push (hx : Liftable x) (hb : Band 0 1 x) (e : M.SmallGL g h) :
    Liftable (Register.push g x) := by
  obtain ⟨_, p, u⟩ := hx
  obtain ⟨_, _, rfl, -, he⟩ := exists_inverse_lifts e.toInversePair
  exact ⟨_, p.push hb e, fun i => (u i).gl (he i)⟩

lemma Liftable.turn (hx : Liftable x) (hp : Padded x) (e : M.WideGL g h) :
    Liftable (turn g x) := by
  obtain ⟨_, p, u⟩ := hx
  obtain ⟨_, _, rfl, -, he⟩ := exists_inverse_lifts e.toInversePair
  exact ⟨_, p.turn hp e, fun i => (u i).gl (he i)⟩

end

variable [Microstates.RepDistance] [DigitScale.Facts] [Finite α] {x y : FullRegister M α}

lemma Liftable.inf (hx : Liftable x) (hy : Liftable y)
    (bx : Band 0 1 x) (by' : Band 0 1 y) :
    Liftable (x ⊓ y) := by
  classical
  let := Fintype.ofFinite α
  rw [← Register.comparator_inf bx by']
  exact ((hx.pair hy).push (Register.band_pair.mpr ⟨bx, by'⟩) (Register.smallGL_comparator ..)).gradeLeft

lemma Liftable.sup (hx : Liftable x) (hy : Liftable y)
    (bx : Band 0 1 x) (by' : Band 0 1 y) :
    Liftable (x ⊔ y) := by
  classical
  let := Fintype.ofFinite α
  rw [← Register.comparator_sup bx by']
  exact ((hx.pair hy).push (Register.band_pair.mpr ⟨bx, by'⟩) (Register.smallGL_comparator ..)).gradeRight

end FullRegister
end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Return.Construction
section

/-!
# The return projector: proofs

We prove `Return.Facts`.

* `Stage` (full-width): rotations used in painting commute with horizontal matrices;
  fixed points are stable under changes of horizontal frame. For wide rotations this
  calculation is on *padded* nodes so that composition of arrows applies.
* `ProjectionLaws`: uses joint projection in normal classes. In particular we couple a
  projector with a second projector on the high bits. We use an order-graph
  argument, with order up to zero squared distance (oriented one way only).
-/

section
namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open Growth Register
open scoped Alphabet

variable [StateSpace.Facts]
variable {ι α β : Type} {M : DigitScale ι}
variable {s : RotationTree ι GaussianGL → Prop}

/-! ## Stage -/

section

open FullRegister MovingFlags Twin

variable [DigitScale.Facts]
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {x : FullRegister M (α ⊕ α)} {y : FullRegister M (β ⊕ β)}
variable {A : Matrix β α (UltraGerm M.U ℂ)}
variable {g : ι → GaussianGL} {p : RotationTree ι GaussianGL}

theorem rotor_eq (hg : BoundedGaussianGL M g) (hx : Padded x) :
    rotor g x = turn (wire α M.U g) x :=
  le_antisymm
    ((wire_arrow ..).mp (arrow_turn ..))
    ((wire_arrow_inv ..).mp (arrow_turn_inv (wire_wide hg) hx))

theorem padded_rotor (hg : BoundedGaussianGL M g) (hx : Padded x) :
    Padded (rotor g x) := by
  rw [rotor_eq hg hx]
  exact hx.turn (wire_wide hg)

theorem horizontal_rotor (hg : BoundedGaussianGL M g) (hx : Padded x) (hy : Padded y)
    (ha : M.Wide A) (h : Arrow (across A) x y) :
    Arrow (across A) (rotor g x) (rotor g y) := by
  rw [rotor_eq hg hx, arrow_from_turn (wire_wide hg).fwd (across_all ha) hx
    (padded_rotor hg hy), ← interchange]
  exact ((wire_arrow g y (rotor g y)).mpr le_rfl).mul_wide h (wire_wide hg).fwd
    (across_all ha) hx (padded_rotor hg hy)

theorem padded_paint (hp : p.Limited (BoundedGaussianGL M)) (hx : Padded x) :
    Padded (paint p x) :=
  paint_prop Padded (fun hg => padded_rotor hg)
    Padded.vgeo (fun du h => du.padded_of_rim h _) hp hx.band hx

theorem horizontal_paint (hp : p.Limited (BoundedGaussianGL M))
    (hx : Padded x) (hy : Padded y) (ha : M.Wide A)
    (h : Arrow (across A) x y) :
    Arrow (across A) (paint p x) (paint p y) := by
  refine (paint_rel (fun x y => Arrow (across A) x y ∧ Padded x ∧ Padded y) ?_ ?_ ?_
    hp hx.band hy.band ⟨h, hx, hy⟩).1
  · rintro g x y hg ⟨h,hx,hy⟩
    exact ⟨horizontal_rotor hg hx hy ha h, padded_rotor hg hx, padded_rotor hg hy⟩
  · rintro x y x' y' ⟨h,hx,hy⟩ ⟨h',hx',hy'⟩ t
    exact ⟨h.map.vgeo h'.map _, hx.vgeo hx' _, hy.vgeo hy' _⟩
  · intro u v du dv hv
    exact ⟨dv.map_of_rim du (fun z => (hv z).1.map) _,
      du.padded_of_rim (fun z => (hv z).2.1) _,
      dv.padded_of_rim (fun z => (hv z).2.2) _⟩

theorem maxwell_paint (hp : p.Limited (BoundedGaussianGL M)) (hx : Padded x)
    (h : Maxwell M x) :
    Maxwell M (paint p x) := by
  rw [maxwell_iff]
  intro z hz
  rw [← across_scalar]
  apply horizontal_paint hp hx hx (DigitScale.Small.wide hz.smul_one)
  rw [across_scalar]
  exact h z hz

variable {A' : Matrix α β (UltraGerm M.U ℂ)}

theorem paint_across (hp : p.Limited (BoundedGaussianGL M)) (ha : M.WideGL A A')
    (hx : Padded x) :
    paint p (turn (across A) x) = turn (across A) (paint p x) :=
  have e := across_gl ha
  have hy := hx.turn e
  ((turn_eq_iff e (padded_paint hp hx) (padded_paint hp hy)).mpr
    ⟨horizontal_paint hp hx hy ha.fwd (arrow_turn ..),
      horizontal_paint hp hy hx ha.bwd (arrow_turn_inv e hx)⟩).symm

theorem fast_across (hw : Modest M s) (ha : M.WideGL A A')
    (hx : Padded x) (h : MetricFixed s x) :
    MetricFixed s (turn (across A) x) := by
  intro p hp
  rw [paint_across (hw p hp) ha hx, sq_turn (across_gl ha) (padded_paint (hw p hp) hx) hx]
  exact h p hp

theorem fast_turn_pair (hw : Modest M s) (ha : M.WideGL A A')
    {a b : FullRegister M α} (hx : Padded a) (hy : Padded b)
    (h : MetricFixed s (pair a b)) :
    MetricFixed s (pair (turn A a) (turn A b)) := by
  rw [← turn_pair]
  exact fast_across hw ha (padded_pair.mpr ⟨hx, hy⟩) h

private theorem theStage : Stage M s α where
  fast_turn hw ha := fast_turn_pair hw ha
  fast_push hw ha hx hy h := by
    rw [← turn_eq_push ha hx, ← turn_eq_push ha hy]
    exact fast_turn_pair hw ha.wide hx hy h

end

/-! ## ProjectionLaws -/

open LimitState

variable {B : ScaledFamily ι} {n m : ι → ℕ} [Finite α]

section

variable {x y r : Register B n (α ⊕ α)}

theorem firm_if_hot (hx : Here (anchor _ _ 1) x) (fx : MetricFixed s x) :
    Firm s x := by
  intro p hp
  have hle := hx.normal.stop_le (paint_band p hx.band).upper (SqLE.of_eq (fx p hp))
  exact eq_of_length_le hle (length_paint ..).ge

private theorem kernel_rel (h : m ≤ n) {z : Register B m (α ⊕ α)}
    (hx : SqLE (highBits m x) z) (p : RotationTree ι GaussianGL) :
    SqLE (highBits m (paint p x)) (paint p z) :=
  (SqLE.of_le (paint_highBits p h x)).trans
    (hx.map (paint p) (paint_mono p) (sq_paint p))

theorem firm_above (h : m ≤ n) {z : Register B m (α ⊕ α)} (hx : MetricFixed s x)
    (hz : MetricFixed s z) (hn : Here (anchor _ _ 1) z)
    (hb : Band 0 1 x) (hle : z ≤ highBits m x) :
    Firm s (highBits m x) := by
  intro p hp
  have floor : z ≤ paint p (highBits m x) :=
    (firm_if_hot hn hz p hp).ge.trans (paint_mono p hle)
  suffices hi : SqLE (highBits m x) (paint p (highBits m x)) from
    (eq_of_length_le (hi.le <| (Soft.of_le (hb.highBits h).upper).trans
      (hn.normal.soft.trans (Soft.of_le floor))) (length_paint ..).le).symm
  refine SqLE.trans ?_ (kernel_rel (x := x) h (.refl _) p)
  rw [highBits_grade h, highBits_grade h]
  exact (SqLE.of_eq (sq_backwards (hx p hp))).gradeKernel (tile_bitsChart _)

/-- Paints treated as candidate recurrent operations. -/
theorem Seat.nice (hr : Seat s r) :
    Nice (fun p : {p // s p} => paint p.val) r where
  band := hr.band
  stays _ _ hb := paint_band _ hb
  seed p := hr.fast p.1 p.2
  D_le _ _ _ _ _ := D_paint ..
  sq_le _ _ _ _ _ _ := sq_paint ..

private theorem fixed_iff :
    Fixed (fun p : {p // s p} => paint p.val) r x ↔ Here r x ∧ MetricFixed s x :=
  ⟨fun h => ⟨h.toHere, fun p hp => h.sq_turn ⟨p,hp⟩⟩,
    fun h => ⟨h.1, fun p => h.2 p.1 p.2⟩⟩

variable [CAT.UL.Free B.U]

theorem Seat.presses (hr : Seat s r) (hx : Here r x) :
    Here r (press s r x) ∧ MetricFixed s (press s r x) :=
  fixed_iff.mp (hr.nice.project_fixed hx)

theorem Seat.press_prop_here (hr : Seat s r) (P : Register B n (α ⊕ α) → Prop)
    (hx : Here r x)
    (hl : ∀ {u a}, (∀ k : ℕ, Here r (u k)) → Here r a →
      (∀ k, P (u k)) → SqLim u a → P a)
    (hg : ∀ {a b}, Here r a → Here r b → P a → P b → ∀ t, P (geo a b t))
    (ht : ∀ p, s p → ∀ {a b}, Here r a → P a → Here r b → LimitState.sq (paint p a) b = 0 → P b) :
    P x → P (press s r x) :=
  hr.nice.project_rel_here hr.nice (fun x _ => P x) hx hx
    (fun hu _ ha _ h l _ => hl hu ha h l) (fun ha _ hc _ => hg ha hc)
    fun p _ _ ha _ h => ht _ p.2 ha h (hr.nice.turn_here p ha) (hr.nice.turn_zero p ha)

theorem presses_highBits (h : m ≤ n) {r' : Register B m (α ⊕ α)}
    (hr : Seat s r) (hr' : Seat s r') (hn : Normal r' (highBits m r)) (hx : Here r x) :
    highBits m (press s r x) ≤ press s r' (highBits m x) := by
  have hi {a} (ha : Here r a) : Here r' (highBits m a) :=
    ⟨ha.band.highBits h, hn.trans (ha.normal.highBits h)⟩
  -- Both sides are in one normal class, so d-order suffices.
  refine ((hi (hr.presses hx).1).normal₂ (hr'.presses (hi hx)).1).le_iff.mpr ?_
  refine hr.nice.project_rel hr'.nice (fun a b => SqLE (highBits m a) b) hx (hi hx)
    ?_ ?_ ?_ (.refl _)
  · intro u _ a _ hu ha hb
    have ha' : SqLim (fun k => highBits m (u k)) (highBits m a) := by
      simp_rw [highBits_grade h]
      exact ha.gradeKernel (tile_bitsChart _)
    exact SqLE.of_lim ha' hb hu
  · intro a _ c _ ha hc t
    refine SqLE.trans (SqLE.of_le ?_) (ha.geo hc t)
    exact (highBits_le h).mpr ((map_high h a).geo (map_high h c) t)
  · intro p _ _ ha
    exact kernel_rel h ha p.val

end

private theorem fast_reflect {r x : Register M.toScaledFamily n (α ⊕ α)}
    (hs : Charged s) (he : ∃ a b, pair a b = r)
    (hx : Here r x) (fx : MetricFixed s x) :
    paint (.const (phase (-1) 1)) x = x := by
  refine Normal.eq ?_ (fx _ hs.reflect_ok)
  have hr := (reflect_iff M r).mpr he
  refine Normal.trans (Normal.symm ?_) hx.normal
  rw [← hr, paint_const, paint_const]
  exact hx.normal.relabel (.addEquiv (fun i => rotorAdd _ _ _))

-- Keep instance local.
omit [StateSpace.Facts] in
theorem free_mantle (M : DigitScale ι) : CAT.UL.Free M.U :=
  ⟨M.N, M.N_tendsto⟩

local instance fieldsch191069p0 : OAI.schProjectionType (@free_mantle) := @free_mantle

private theorem theStudio : ProjectionLaws M s n α where
  here_press hr hx := (hr.presses hx).1
  fast_press hr hx := (hr.presses hx).2
  press_fast hr hx fx := hr.nice.project_eq (fixed_iff.mpr ⟨hx,fx⟩)
  D_press hr := hr.nice.D_project
  press_rel R hr hx hy hlim hgeo hp :=
    hr.nice.project_rel hr.nice R hx hy hlim hgeo fun p => hp _ p.2
  highBits_press h := presses_highBits h
  firm_hot := firm_if_hot
  firm_highBits h := firm_above h
  pair_fit hs hr he hx :=
    (pair_fit_iff M ..).mpr (fast_reflect hs he (hr.presses hx).1 (hr.presses hx).2)
  fast_reindex := MetricFixed.reindex
  fast_braid := MetricFixed.braid
  fast_pair := MetricFixed.hpair

omit [StateSpace.Facts] in
theorem Facts.of_estimates [DigitScale.Facts] : Facts where
  projectionLaws _ := theStudio
  stage _ := theStage

end OAI.NumberTheory.Transcendence.Schanuel.Return

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Return.Invariance
section

/-!
# Preservation of custody

We prove `BoundsStable`. This applies the recurrence machinery to the full-width
projection. For maintaining localization, we establish a channel between tight
stops: these stops are themselves *metric* fixed points by commutation with
scalar dilations (even exponentially large in k, or exponentially small).
The stops need not themselves be marker-normal: since a marker-normal seat
lies between them in the actual order, *any* marker-normal point lies
between them in the actual order if it does so in the metric order.

Our paints preserve Maxwell and liftability on padded inputs,
but we have to check that the same
holds for painting followed by normalization and taking limits.
-/

section
namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open Growth LimitState Register FullRegister
open scoped Alphabet

variable [StateSpace.Facts]
variable {ι α β : Type} {M : DigitScale ι}
variable [Finite α] [Finite β]

section

variable [DigitScale.Facts]

/-- Closedness of Maxwell under metric limits into the marker normal class. -/
theorem maxwell_closed {a : ℕ → FullRegister M α} {x : FullRegister M α}
    (hl : SqLim a x) (hx : Here (marker M α) x)
    (hb : ∀ n, Band 0 1 (a n)) (ha : ∀ n, Maxwell M (a n)) :
    Maxwell M x := by
  classical
  rw [maxwell_iff]
  intro z hz
  let g : Matrix α α (MovingFlags.UltraGerm M.U ℂ) := z • 1
  have hp : SqLim (fun n => push g (a n)) (push g x) :=
    hl.mono (fun n => sq_push g ..)
  have h : SqLE (push g x) x := SqLE.of_lim hp hl (fun n =>
    SqLE.of_le ((push_le (hb n).lower).mpr (ha n z hz)))
  -- Extract using softness through the marker.
  have hm : push g (marker M α) ≤ marker M α :=
    (push_le (band_marker M α).lower).mpr (maxwell_marker M α z hz)
  rw [← push_le hx.band.lower]
  exact h.le ((hx.normal.back (M.quasi_q _ g) 0).soft'.trans
    ((Soft.of_le hm).trans hx.normal.soft))

end

variable [Microstates.Ready] {s : RotationTree ι GaussianGL → Prop}

/-- Closedness of liftability, sequence form. -/
theorem liftable_closed [Microstates.GLAction] {a : ℕ → FullRegister M α} {x : FullRegister M α}
    (hl : SqLim a x) (ha : ∀ n, Liftable (a n)) :
    Liftable x :=
  liftable_of_approx x fun ε hε =>
    let ⟨n,hn⟩ := (hl ε hε).exists
    ⟨_, ha n, hn⟩

/-- Custody within a channel guarded by fixed stops. -/
structure Canal (lo hi x : FullRegister M α) : Prop where
  regBounds : RegisterBounds x
  lower : lo ≤ x
  upper : x ≤ hi

variable [DigitScale.Facts] [Microstates.GLAction]

section

variable {x y lo hi : FullRegister M α}

omit [Microstates.GLAction] in
theorem Canal.to (hx : Canal lo hi x) (l : Tight lo) (u : Tight hi)
    (hy : Here (marker M α) y) (my : Maxwell M y) (py : Liftable y)
    (hl : SqLE lo y) (hu : SqLE y hi) :
    Canal lo hi y :=
  have n := hx.regBounds.here.normal₂ hy
  have a := n.stop_le hx.lower hl
  have b := n.le_stop hx.upper hu
  ⟨⟨hy, l.between u a b, my, py⟩, a, b⟩

theorem kept_canal (l : Tight lo) (u : Tight hi) :
    ClosedDomain {x | Canal lo hi x} where
  regBounds h := h.regBounds
  closed {v _} h hy lim :=
    have h : ∀ n, Canal lo hi (v n) := h
    (h 0).to l u hy
      (maxwell_closed lim hy (fun n => (h n).regBounds.band) (fun n => (h n).regBounds.maxwell))
      (liftable_closed lim (fun n => (h n).regBounds.liftable))
      (SqLE.of_lim (.const lo) lim (fun n => .of_le (h n).lower))
      (SqLE.of_lim lim (.const hi) (fun n => .of_le (h n).upper))

end

variable [Microstates.RepDistance]

section

variable {x y lo hi : FullRegister M α}

private theorem custInf [Microstates.Paired] (hx : RegisterBounds x) (hy : RegisterBounds y) :
    RegisterBounds (x ⊓ y) :=
  ⟨hx.here.inf hy.here, hx.tight.inf hy.tight, hx.maxwell.inf hy.maxwell,
    hx.liftable.inf hy.liftable hx.band hy.band⟩

theorem RegisterBounds.geo (hx : RegisterBounds x) (hy : RegisterBounds y) (t) :
    RegisterBounds (geo x y t) :=
  ⟨hx.here.geo hy.here _, hx.tight.geo hy.tight _, hx.maxwell.geo hy.maxwell _,
    hx.liftable.geo hy.liftable _⟩

theorem Canal.geo (hx : Canal lo hi x) (hy : Canal lo hi y) (t) :
    Canal lo hi (geo x y t) :=
  ⟨hx.regBounds.geo hy.regBounds _, le_geo hx.lower hy.lower _, geo_le hx.upper hy.upper _⟩

end

section

variable {x lo hi : FullRegister M α} {y lo' hi' : FullRegister M β}

omit [DigitScale.Facts] [Microstates.GLAction] [Microstates.RepDistance] in
private theorem regBounds_iff :
    RegisterBounds x ↔ Here (marker M α) x ∧ Tight x ∧ Maxwell M x ∧ Liftable x :=
  ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩, fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

theorem regBounds_pair : RegisterBounds (pair x y) ↔ RegisterBounds x ∧ RegisterBounds y := by
  rw [regBounds_iff, regBounds_iff, regBounds_iff, ← pair_marker, here_pair,
    tight_pair, maxwell_pair, liftable_pair_iff]
  tauto

omit [DigitScale.Facts] [Microstates.GLAction] [Microstates.RepDistance] in
private theorem canal_iff :
    Canal lo hi x ↔ RegisterBounds x ∧ lo ≤ x ∧ x ≤ hi :=
  ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩, fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

theorem canal_pair :
    Canal (pair lo lo') (pair hi hi') (pair x y) ↔ Canal lo hi x ∧ Canal lo' hi' y := by
  rw [canal_iff, canal_iff, canal_iff, regBounds_pair, pair_le_pair, pair_le_pair]
  tauto

end

variable [Microstates.Paired]

theorem liftable_paint {p : RotationTree ι GaussianGL} {x : FullRegister M (α ⊕ α)}
    (hp : p.Limited (BoundedGaussianGL M)) (hx : Padded x) (hl : Liftable x) :
    Liftable (paint p x) := by
  classical
  let := Fintype.ofFinite α
  refine (paint_prop (fun x => Padded x ∧ Liftable x) ?_ ?_ ?_ hp hx.band ⟨hx, hl⟩).2
  · rintro g x hg ⟨hx, hl⟩
    rw [rotor_eq hg hx]
    exact ⟨hx.turn (Twin.wire_wide hg), hl.turn hx (Twin.wire_wide hg)⟩
  · rintro x y hx hy t
    exact ⟨hx.1.vgeo hy.1 t, hx.2.vgeo hy.2 t⟩
  · intro u d h
    exact ⟨d.padded_of_rim (fun z => (h z).1) _, liftable_of_rim d (fun z => (h z).2) _⟩

section

local instance fieldsch191084p0 : OAI.schProjectionType (@free_mantle) := @free_mantle

variable {x lo hi r : FullRegister M (α ⊕ α)}

/-- Projection preserves custody between tight, metrically fixed stops. -/
theorem Canal.press (hx : Canal lo hi x) (hw : Modest M s)
    (l : Tight lo) (u : Tight hi) (fl : MetricFixed s lo) (fu : MetricFixed s hi)
    (hr : Here (marker M (α ⊕ α)) r) (fr : MetricFixed s r) :
    Canal lo hi (press s r x) := by
  have e : Seat s r := ⟨hr.band, fr⟩
  have here {a} (ha : Here r a) : Here (marker M (α ⊕ α)) a :=
    ⟨ha.band, hr.normal.trans ha.normal⟩
  refine e.press_prop_here (Canal lo hi) ⟨hx.regBounds.band, hr.normal₂ hx.regBounds.here⟩
    (fun _ ha h => (kept_canal l u).closed h (here ha))
    (fun _ _ => Canal.geo) ?_ hx
  intro p hp a b _ h hb zero
  classical
  let := Fintype.ofFinite α
  have pa := h.regBounds.tight.padded
  refine h.to l u (here hb) ?_
    ((liftable_paint (hw p hp) pa h.regBounds.liftable).congr_sq zero) ?_ ?_
  · exact maxwell_closed (.of_sq_zero zero) (here hb) (fun _ => paint_band p pa.band)
      (fun _ => maxwell_paint (hw p hp) pa h.regBounds.maxwell)
  · exact (SqLE.of_eq (sq_backwards (fl p hp))).trans
      ((SqLE.of_le (paint_mono p h.lower)).trans (SqLE.of_eq zero))
  · exact (SqLE.of_eq (sq_backwards zero)).trans
      ((SqLE.of_le (paint_mono p h.upper)).trans (SqLE.of_eq (fu p hp)))

end

private theorem canals [Facts]
    {a b q m : FullRegister M α}
    (hs : Charged s) (hw : Modest M s) (hf : MetricFixed s (pair a b))
    (ha : RegisterBounds a) (hb : RegisterBounds b) (hq : RegisterBounds q) (hm : RegisterBounds m) :
    ∃ t u : Set (FullRegister M α), ClosedDomain t ∧ ClosedDomain u ∧ a ∈ t ∧ b ∈ u ∧ q ∈ t ∧ m ∈ u ∧
      ∀ x ∈ t, ∀ y ∈ u,
        (fit s (pair a b) x y).1 ∈ t ∧ (fit s (pair a b) x y).2 ∈ u := by
  classical
  let := Fintype.ofFinite α
  have hr := regBounds_pair.mpr ⟨ha, hb⟩
  -- Stops are common scalar dilations of the two sides, using O(k) bits.
  obtain ⟨d,hd,bx,by'⟩ := hr.tight.common (regBounds_pair.mpr ⟨hq, hm⟩).tight
  obtain ⟨ba,bb⟩ := boxed_pair.mp bx
  obtain ⟨bq,bm⟩ := boxed_pair.mp by'
  let l (x : FullRegister M α) : FullRegister M α := FullRegister.turn ((M.dy (d+d))⁻¹ • 1) x
  let u (x : FullRegister M α) : FullRegister M α := FullRegister.turn (M.dy (d+d) • 1) x
  have eu := (hd.add hd).dyGL α
  have el := eu.symm
  have l₁ : Tight (l a) := ha.tight.turn el
  have l₂ : Tight (l b) := hb.tight.turn el
  have u₁ : Tight (u a) := ha.tight.turn eu
  have u₂ : Tight (u b) := hb.tight.turn eu
  have canal {x y : FullRegister M α} (bx : Boxed d x) (by' : Boxed d y) (cy : RegisterBounds y) :
      Canal (l x) (u x) y :=
    canal_iff.mpr ⟨cy, boxed_frame hd.fringe bx by'⟩
  refine ⟨_, _, kept_canal l₁ u₁, kept_canal l₂ u₂,
    canal ba ba ha, canal bb bb hb, canal ba bq hq, canal bb bm hm, ?_⟩
  -- Since stops are fixed metrically, the pair projection preserves the channel.
  intro x hx y hy
  have cxy := canal_pair.mpr ⟨hx, hy⟩
  apply canal_pair.mp
  rw [(projectionLaws M).pair_fit hs ⟨hr.band, hf⟩ ⟨a, b, rfl⟩
    ⟨cxy.regBounds.band, hr.here.normal₂ cxy.regBounds.here⟩]
  exact cxy.press hw (tight_pair.mpr ⟨l₁, l₂⟩) (tight_pair.mpr ⟨u₁, u₂⟩)
    (fast_turn_pair hw eu.wide.symm ha.tight.padded hb.tight.padded hf)
    (fast_turn_pair hw eu.wide ha.tight.padded hb.tight.padded hf)
    hr.here hf

omit [StateSpace.Facts] [Microstates.Ready] in
theorem BoundsStable.of_estimates [Facts] : BoundsStable where
  regBounds_inf := custInf
  regBounds_kept := canals

end OAI.NumberTheory.Transcendence.Schanuel.Return

end
end
