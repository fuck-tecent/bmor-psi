import Mathlib
import Conjectures.Goldbach.BealFourBox.A000
import Conjectures.Goldbach.BealFourBox.B000
import Conjectures.Goldbach.BealFourBox.B003
import Conjectures.Goldbach.BealFourBox.B006
import Conjectures.Goldbach.BealFourBox.B009
import Conjectures.Goldbach.BealFourBox.B017
import Conjectures.Goldbach.BealFourBox.B013
import Conjectures.Goldbach.BealFourBox.F000
import Conjectures.Goldbach.BealFourBox.F001
import Conjectures.Goldbach.BealFourBox.H000
import Conjectures.Goldbach.BealFourBox.L005
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithLocal

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.JetBounds.BoundedProbes
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter
structure BProbe {ι : Type} {u : Ultrafilter ι} (L : Series u)
    (I : Sector) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] where
  raw : Probe L I X
  floor : Probe.tap 0 ≤ raw
  bd : ∃ r : ℝ, raw.len ≤ Asymptotic.const u r
namespace BProbe
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {I J K : Sector} {X Y Z : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
variable {P Q R : BProbe L I X} {F G : BProbe L I Y}
variable {W : World L} {x : W.Val X} {y : W.Val Y}
variable {κ : Type*} {s : Finset κ}
theorem ext (h : P.raw = Q.raw) : P = Q := by
  cases P; cases Q; simp_all
theorem raw_injective : Function.Injective (raw : BProbe L I X → _) :=
  fun _ _ => BProbe.ext
instance : PartialOrder (BProbe L I X) := PartialOrder.lift _ raw_injective
theorem raw_le : P.raw ≤ Q.raw ↔ P ≤ Q := .rfl
theorem raw_mono : Monotone (raw : BProbe L I X → _) :=
  fun _ _ => id
theorem le_iff :
    P ≤ Q ↔ ∀ (W : World L) (x : W.Val X), W.Has Q.raw x → W.Has P.raw x := Probe.le_iff
instance : OrderBot (BProbe L I X) where
  bot := ⟨Probe.tap 0, le_rfl, 0, by simp⟩
  bot_le := floor
@[simp] theorem raw_bot : (⊥ : BProbe L I X).raw = Probe.tap 0 := rfl
theorem bd_of_le {q : Probe L I X} (h : q ≤ P.raw) :
    ∃ r : ℝ, q.len ≤ Asymptotic.const u r :=
  let ⟨r, hr⟩ := P.bd
  ⟨r, (Probe.len_mono h).trans hr⟩
instance : Min (BProbe L I X) where
  min P Q :=
    ⟨P.raw ⊓ Q.raw, le_inf P.floor Q.floor, bd_of_le (P := P) inf_le_left⟩
theorem len_nonneg (P : BProbe L I X) : 0 ≤ P.raw.len := by
  simpa only [Probe.len_tap_zero] using Probe.len_mono P.floor
instance : Max (BProbe L I X) where
  max P Q := ⟨P.raw ⊔ Q.raw, P.floor.trans le_sup_left, by
    obtain ⟨a, ha⟩ := P.bd
    obtain ⟨b, hb⟩ := Q.bd
    refine ⟨a+b, ?_⟩
    apply (le_add_of_nonneg_right (len_nonneg (P ⊓ Q))).trans
    change _ + (P.raw ⊓ Q.raw).len ≤ _
    rw [Probe.len_sup_add_len_inf, map_add]
    exact add_le_add ha hb⟩
instance : Lattice (BProbe L I X) :=
  raw_injective.lattice _ raw_le .rfl (fun _ _ => rfl) (fun _ _ => rfl)
@[simp] theorem raw_sup (P Q : BProbe L I X) : (P ⊔ Q).raw = P.raw ⊔ Q.raw := rfl
@[simp] theorem raw_inf (P Q : BProbe L I X) : (P ⊓ Q).raw = P.raw ⊓ Q.raw := rfl
theorem raw_finset_sup (hne : s.Nonempty) (p : κ → BProbe L I X) :
    (s.sup p).raw = s.sup' hne (fun i => (p i).raw) := by
  rw [← Finset.sup'_eq_sup hne]
  exact map_finset_sup' (⟨raw, raw_sup⟩ : SupHom _ _) hne p
theorem through_sup {α β : Type*} [SemilatticeSup α] [OrderBot α]
    [SemilatticeSup β] [OrderBot β]
    (f : α → β) (h : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (hb : f ⊥ = ⊥)
    (s : Finset κ) (p : κ → α) :
    f (s.sup p) = s.sup (fun i => f (p i)) :=
  map_finset_sup (⟨⟨f, h⟩, hb⟩ : SupBotHom α β) s p
def scale (u : Ultrafilter ι) (I : Sector) : ℝ →ₗ[ℝ] Asymptotic u :=
  (Asymptotic.const u).comp (I.mass • LinearMap.id)
theorem scale_apply (r : ℝ) : scale u I r = Asymptotic.const u (I.mass * r) := rfl
theorem scale_strictMono : StrictMono (scale u I) :=
  fun _ _ h => Asymptotic.const_strictMono (mul_lt_mul_of_pos_left h I.mass_pos)
theorem scale_inj (u : Ultrafilter ι) (I : Sector) : Function.Injective (scale u I) :=
  scale_strictMono.injective
theorem scale_le (u : Ultrafilter ι) (I : Sector) {r s : ℝ} :
    scale u I r ≤ scale u I s ↔ r ≤ s :=
  scale_strictMono.le_iff_le
def cap (P : BProbe L I X) : ℝ := Asymptotic.st P.raw.len / I.mass
@[simp] theorem scale_cap (P : BProbe L I X) : scale u I P.cap = P.raw.len := by
  obtain ⟨_, hb⟩ := P.bd
  rw [cap, scale_apply, mul_div_cancel₀ _ I.mass_pos.ne']
  exact Asymptotic.const_st_of_nonneg P.len_nonneg hb
theorem len_raw (P : BProbe L I X) :
    P.raw.len = Asymptotic.const u (I.mass * P.cap) :=
  (scale_cap P).symm
@[simp] theorem cap_bot : (⊥ : BProbe L I X).cap = 0 := by simp [cap]
theorem cap_mono (h : P ≤ Q) : P.cap ≤ Q.cap := by
  rw [← scale_le u I, scale_cap, scale_cap]
  exact Probe.len_mono h
theorem cap_nonneg (P : BProbe L I X) : 0 ≤ P.cap := by
  rw [← cap_bot (L := L) (I := I) (X := X)]
  exact cap_mono bot_le
theorem eq_of_cap_le (h : P ≤ Q) (hc : Q.cap ≤ P.cap) : P = Q := by
  rw [← scale_le u I, scale_cap, scale_cap] at hc
  exact raw_injective (Probe.eq_of_len_le h hc)
@[simp] theorem cap_le_zero : P.cap ≤ 0 ↔ P = ⊥ :=
  ⟨fun h => (eq_of_cap_le bot_le (by simpa)).symm, by rintro rfl; simp⟩
@[simp] theorem cap_eq_zero : P.cap = 0 ↔ P = ⊥ := by
  rw [← cap_le_zero, le_antisymm_iff, and_iff_left P.cap_nonneg]
theorem cap_modular (P Q : BProbe L I X) :
    (P ⊔ Q).cap + (P ⊓ Q).cap = P.cap + Q.cap := by
  apply scale_inj u I
  simp only [map_add, scale_cap, raw_sup, raw_inf, Probe.len_sup_add_len_inf]
theorem cap_sup_le (P Q : BProbe L I X) : (P ⊔ Q).cap ≤ P.cap + Q.cap := by
  rw [← cap_modular]
  exact le_add_of_nonneg_right (cap_nonneg _)
theorem cap_finset_sup_le (s : Finset κ) (p : κ → BProbe L I X) :
    (s.sup p).cap ≤ ∑ i ∈ s, (p i).cap := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert]
    exact (cap_sup_le ..).trans (by gcongr)
def defect (P Q : BProbe L I X) : ℝ := (P ⊔ Q).cap - Q.cap
@[simp] theorem scale_defect (P Q : BProbe L I X) :
    scale u I (P.defect Q) = P.raw.defect Q.raw := by
  rw [defect, map_sub, scale_cap, scale_cap, raw_sup, Probe.defect]
theorem defect_raw (P Q : BProbe L I X) :
    P.raw.defect Q.raw = Asymptotic.const u (I.mass * P.defect Q) :=
  (scale_defect P Q).symm
theorem defect_of_ge (h : Q ≤ P) : P.defect Q = P.cap - Q.cap := by
  rw [defect, sup_eq_left.mpr h]
theorem defect_inf (P Q : BProbe L I X) :
    P.defect Q = P.cap - (P ⊓ Q).cap := by
  rw [defect, sub_eq_sub_iff_add_eq_add, cap_modular]
theorem cap_sub_le_defect (P Q : BProbe L I X) :
    P.cap - Q.cap ≤ P.defect Q :=
  sub_le_sub_right (cap_mono le_sup_left) _
theorem defect_le_cap (P Q : BProbe L I X) : P.defect Q ≤ P.cap := by
  rw [defect_inf]
  exact sub_le_self _ (cap_nonneg _)
@[simp] theorem defect_bot (P : BProbe L I X) : P.defect ⊥ = P.cap := by simp [defect]
theorem defect_triangle (P Q R : BProbe L I X) :
    P.defect R ≤ P.defect Q + Q.defect R := by
  rw [← scale_le u I, map_add, scale_defect, scale_defect, scale_defect]
  exact Probe.defect_triangle P.raw Q.raw R.raw
theorem defect_mono {P' Q' : BProbe L I X} (hp : P ≤ P') (hq : Q' ≤ Q) :
    P.defect Q ≤ P'.defect Q' := by
  rw [← scale_le u I, scale_defect, scale_defect]
  exact Probe.defect_mono hp hq
theorem defect_sup_right (P Q R : BProbe L I X) :
    (P ⊔ R).defect (Q ⊔ R) ≤ P.defect Q := by
  rw [← scale_le u I, scale_defect, scale_defect]
  exact Probe.defect_sup_right P.raw Q.raw R.raw
theorem defect_sup {P Q P' Q' : BProbe L I X} :
    (P ⊔ P').defect (Q ⊔ Q') ≤ P.defect Q + P'.defect Q' := by
  refine (defect_triangle _ (Q ⊔ P') _).trans (add_le_add (defect_sup_right ..) ?_)
  rw [sup_comm, sup_comm Q Q']
  exact defect_sup_right ..
theorem defect_finset_sup (s : Finset κ) (p q : κ → BProbe L I X) :
    (s.sup p).defect (s.sup q) ≤ ∑ i ∈ s, (p i).defect (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert, Finset.sup_insert]
    exact defect_sup.trans (by gcongr)
section Pull
variable (f : ∀ i, X i →+ Y i)
theorem len_pull (F : BProbe L I Y) :
    (F.raw.pull 0 f).len ≤ F.raw.len := by
  simpa only [Probe.cap_zero] using Probe.cap_pull_le f F.raw F.floor
def pull (F : BProbe L I Y) (f : ∀ i, X i →+ Y i) : BProbe L I X :=
  ⟨F.raw.pull 0 f, Probe.tap_le_pull _ _ _,
    let ⟨r, h⟩ := F.bd; ⟨r, (len_pull f F).trans h⟩⟩
theorem raw_pull (F : BProbe L I Y) : (F.pull f).raw = F.raw.pull 0 f := rfl
@[simp] theorem pull_bot : (⊥ : BProbe L I Y).pull f = ⊥ :=
  raw_injective (Probe.pull_tap ..)
theorem pull_sup (F G : BProbe L I Y) :
    (F ⊔ G).pull f = F.pull f ⊔ G.pull f :=
  raw_injective (Probe.pull_sup ..)
theorem pull_mono (h : F ≤ G) : F.pull f ≤ G.pull f :=
  Probe.pull_mono f h
theorem pull_finset_sup (s : Finset κ) (p : κ → BProbe L I Y) :
    (s.sup p).pull f = s.sup (fun i => (p i).pull f) :=
  through_sup (fun F => pull F f) (pull_sup f) (pull_bot f) s p
theorem defect_pull_le (F G : BProbe L I Y) :
    (F.pull f).defect (G.pull f) ≤ F.defect G := by
  rw [← scale_le u I, scale_defect, scale_defect]
  exact Probe.defect_pull_le f F.raw G.raw 0
theorem cap_pull_le (F : BProbe L I Y) : (F.pull f).cap ≤ F.cap := by
  simpa only [pull_bot, defect_bot] using defect_pull_le f F ⊥
theorem cap_pull (F : BProbe L I Y)
    (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    (F.pull f).cap = F.cap := by
  apply scale_inj u I
  rw [scale_cap, scale_cap, raw_pull]
  simpa only [Probe.cap_zero] using Probe.cap_pull_of_surjective f F.raw F.floor hf
theorem pull_le_iff (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    F.pull f ≤ G.pull f ↔ F ≤ G :=
  Probe.pull_le_iff_of_surjective f G.floor hf
theorem pull_inj (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    F.pull f = G.pull f ↔ F = G := by
  rw [le_antisymm_iff, pull_le_iff f hf, pull_le_iff f hf, ← le_antisymm_iff]
theorem pull_loss_mono (h : F ≤ G) :
    F.cap - (F.pull f).cap ≤ G.cap - (G.pull f).cap := by
  rw [sub_le_sub_iff, add_comm, ← sub_le_sub_iff,
    ← defect_of_ge h, ← defect_of_ge (pull_mono f h)]
  exact defect_pull_le ..
theorem cap_pull_sub (h : F ≤ G) (hs : (G.pull f).cap = G.cap) :
    (F.pull f).cap = F.cap :=
  le_antisymm (cap_pull_le ..)
    (sub_nonpos.mp (by simpa only [hs, sub_self] using pull_loss_mono f h))
variable {f}
theorem has_pull :
    W.Has (F.pull f).raw x ↔
      W.Has (Probe.tap 0 : Probe L I X) x ∧
      W.Has F.raw (fun i w => f i (x i w)) := World.has_pull
end Pull
theorem eq_semantic
    (h : ∀ (W : World L) (x : W.Val X), W.Has (Probe.tap 0 : Probe L I X) x →
      (W.Has P.raw x ↔ W.Has Q.raw x)) : P = Q :=
  le_antisymm
    (le_iff.mpr fun W x hx => (h W x (hx.mono Q.floor)).mpr hx)
    (le_iff.mpr fun W x hx => (h W x (hx.mono P.floor)).mp hx)
theorem tap_map {a : Plane}
    (hx : W.Has (Probe.tap a : Probe L I X) x) (f : ∀ i, X i → Y i) :
    W.Has (Probe.tap a : Probe L I Y) (fun i w => f i (x i w)) :=
  World.has_tap.mpr ⟨hx.typed.map f, (World.has_tap.mp hx).2.map f⟩
@[simp] theorem pull_id (P : BProbe L I X) :
    P.pull (fun i => .id (X i)) = P := by
  refine eq_semantic fun W x hx => ?_
  rw [has_pull, and_iff_right hx]
  rfl
theorem pull_pull (F : BProbe L I Z) (f : ∀ i, Y i →+ Z i)
    (g : ∀ i, X i →+ Y i) :
    (F.pull f).pull g = F.pull (fun i => (f i).comp (g i)) := by
  refine eq_semantic fun W x hx => ?_
  rw [has_pull, has_pull, has_pull,
    and_iff_right (tap_map hx (fun i => g i))]
  rfl
theorem pull_congr (F : BProbe L I Y) {f g : ∀ i, X i →+ Y i}
    (h : ∀ᶠ i in u, ∀ x, f i x = g i x) :
    F.pull f = F.pull g := by
  refine eq_semantic fun W x hx => ?_
  rw [has_pull, has_pull, and_iff_right hx, and_iff_right hx]
  exact ⟨fun hf => hf.congr (h.mono fun _ hi => funext fun _ => hi _),
    fun hg => hg.congr (h.mono fun _ hi => funext fun _ => (hi _).symm)⟩
theorem pull_zero (F : BProbe L I Y) :
    F.pull (0 : ∀ i, X i →+ Y i) = ⊥ :=
  le_bot_iff.mp (le_iff.mpr fun _ _ hx => has_pull.mpr ⟨hx, World.has_zero⟩)
theorem pull_add_le (F : BProbe L I Y) (f g : ∀ i, X i →+ Y i) :
    F.pull (f + g) ≤ F.pull f ⊔ F.pull g := by
  refine le_iff.mpr fun W x hx => ?_
  rw [raw_sup, World.has_sup, has_pull, has_pull] at hx
  exact has_pull.mpr ⟨hx.1.1, hx.1.2.add hx.2.2⟩
def Ceil (P : BProbe L I X) (t : ℝ) : Prop := P.raw ≤ Probe.tap (up t)
variable {t t' : ℝ}
theorem Ceil.mono (h : P.Ceil t) (ht : t ≤ t') : P.Ceil t' :=
  h.trans (Probe.tap_mono fun _ _ => by simpa)
theorem Ceil.of_le (h : Q.Ceil t) (hp : P ≤ Q) : P.Ceil t :=
  (raw_mono hp).trans h
theorem ceil_bot (ht : 0 ≤ t) : (⊥ : BProbe L I X).Ceil t :=
  Probe.tap_mono fun _ _ => by simpa
theorem Ceil.sup (h : P.Ceil t) (h' : Q.Ceil t) : (P ⊔ Q).Ceil t :=
  sup_le h h'
theorem ceil_finset_sup {p : κ → BProbe L I X} (ht : 0 ≤ t)
    (h : ∀ i ∈ s, (p i).Ceil t) : (s.sup p).Ceil t := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa only [Finset.sup_empty] using (ceil_bot (L := L) (I := I) (X := X) ht)
  rw [Ceil, raw_finset_sup hne]
  exact (Finset.sup'_le_iff hne _).mpr h
theorem Ceil.pull (h : F.Ceil t) (ht : 0 ≤ t) (f : ∀ i, X i →+ Y i) :
    (F.pull f).Ceil t :=
  Probe.le_iff.mpr fun _ _ hx =>
    has_pull.mpr ⟨hx.mono (Probe.tap_mono fun _ _ => by simpa), (tap_map hx _).mono h⟩
section Tap
variable {A : Type} [Finite A] [AddCommGroup A]
theorem len_up (t : ℝ) :
    (Probe.tap (up t) : Probe L I (fun _ => A)).len =
      scale u I (t * Real.log (Nat.card A)) := by
  rw [Probe.len_tap, Asymptotic.mk_const, Sector.dot_up, mul_assoc, scale_apply]
def tap (t : ℝ) : BProbe L I (fun _ => A) :=
  ⟨Probe.tap (up (max t 0)), Probe.tap_mono fun _ _ => by simp,
    by rw [len_up, scale_apply]; exact ⟨_, le_rfl⟩⟩
theorem tap_mono (h : t ≤ t') : (tap t : BProbe L I (fun _ => A)) ≤ tap t' :=
  Probe.tap_mono fun _ _ => by simpa using (max_le_max h (le_refl 0))
theorem raw_tap (h : 0 ≤ t) :
    (tap t : BProbe L I (fun _ => A)).raw = Probe.tap (up t) :=
  congrArg (Probe.tap ∘ up) (max_eq_left h)
theorem le_tap {P : BProbe L I (fun _ => A)} (h : 0 ≤ t) :
    P ≤ tap t ↔ P.Ceil t := by rw [← raw_le, raw_tap h, Ceil]
theorem ceil_tap (h : 0 ≤ t) : (tap t : BProbe L I (fun _ => A)).Ceil t :=
  (le_tap h).mp le_rfl
@[simp] theorem tap_zero : (tap 0 : BProbe L I (fun _ => A)) = ⊥ :=
  raw_injective (by rw [raw_tap le_rfl, up_zero, raw_bot])
theorem cap_tap (h : 0 ≤ t) :
    (tap t : BProbe L I (fun _ => A)).cap = t * Real.log (Nat.card A) := by
  apply scale_inj u I
  rw [scale_cap, raw_tap h, len_up]
end Tap
theorem raw_cool_le (P : BProbe L I X) (h : 0 ≤ t) :
    P.raw.shift (-up t) ⊔ Probe.tap 0 ≤ P.raw := by
  refine sup_le ?_ P.floor
  nth_rw 2 [← P.raw.shift_zero]
  exact Probe.shift_mono _ fun _ _ => by simpa
def cool (P : BProbe L I X) (t : ℝ) : BProbe L I X :=
  ⟨P.raw.shift (-up (max t 0)) ⊔ Probe.tap 0, le_sup_right,
    bd_of_le (raw_cool_le P (le_max_right _ _))⟩
theorem cool_le (P : BProbe L I X) (t : ℝ) : P.cool t ≤ P :=
  raw_cool_le P (le_max_right _ _)
theorem raw_cool (P : BProbe L I X) (h : 0 ≤ t) :
    (P.cool t).raw = P.raw.shift (-up t) ⊔ Probe.tap 0 := by
  simp only [cool, max_eq_left h]
@[simp] theorem cool_bot (t : ℝ) : (⊥ : BProbe L I X).cool t = ⊥ :=
  le_bot_iff.mp (cool_le _ _)
theorem cool_sup (P Q : BProbe L I X) (t : ℝ) :
    (P ⊔ Q).cool t = P.cool t ⊔ Q.cool t := by
  apply raw_injective
  simp only [cool, raw_sup, Probe.shift_sup]
  rw [sup_sup_sup_comm _ (Probe.tap 0), sup_idem]
theorem cool_finset_sup (s : Finset κ) (p : κ → BProbe L I X) (t : ℝ) :
    (s.sup p).cool t = s.sup (fun i => (p i).cool t) :=
  through_sup (fun P => cool P t) (fun _ _ => cool_sup ..) (cool_bot _) s p
theorem cool_pull (F : BProbe L I Y) (f : ∀ i, X i →+ Y i) (t : ℝ) :
    (F.pull f).cool t = (F.cool t).pull f := by
  apply raw_injective
  simp only [cool, raw_pull, Probe.pull_sup, Probe.shift_pull, zero_add, Probe.pull_tap]
  rw [← Probe.pull_raise, sup_eq_left.mpr (Probe.tap_le_pull _ _ _)]
  intro r _
  simp
theorem shift_cool (P : BProbe L I X) (h : 0 ≤ t) :
    (P.cool t).raw.shift (up t) = P.raw ⊔ Probe.tap (up t) := by
  rw [raw_cool P h, Probe.shift_sup, Probe.shift_shift, neg_add_cancel, Probe.shift_zero,
    Probe.shift_tap, zero_add]
theorem defect_up (P : BProbe L I X) (h : 0 ≤ t) :
    P.raw.defect (Probe.tap (up t)) = scale u I (P.cool t).cap := by
  rw [Probe.defect, ← shift_cool P h, Probe.len_shift, add_sub_cancel_right, scale_cap]
end BProbe
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.Frame
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open Cone ProbeCalculus Profile Filter NumberField
structure Budget (p : Nat.Primes) where
  energy : ℝ
  pos : 0 < energy
  shifts : ℕ
  n : ℕ
  big : 4 ≤ n
  enough : ∃ d ≤ n, (p.val : ℝ) ^ shifts * energy ≤ d * Real.log p.val ∧
    p.val ^ d * d.factorial ∣ n
variable {p : Nat.Primes}
def Period (p : Nat.Primes) (D : Band) : Prop := D.hi = p.val * D.lo
structure Strip (b : Budget p) where
  val : ℝ → ℝ
  win : Window 0 val
  low {r : ℝ} : 0 < r → r * val r ≤ b.energy
  off {r : ℝ} : r ≤ 0 → val r = 0
namespace Strip
variable {b : Budget p}
instance : CoeFun (Strip b) (fun _ => ℝ → ℝ) := ⟨val⟩
def area (g : Strip b) : ℝ := ∫ r, g r ∂logHaar
def Flat (g : Strip b) (D : Band) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ r, 0 < r → g r = D.up 0 t r
def Low (g : Strip b) (E : ℝ) : Prop := ∀ r, 0 < r → r * g r ≤ E
def Gate (a : Angle) (g₁ g₂ g : Strip b) : Prop :=
  ∀ {r₁ r₂ r : ℝ}, 0 < r → r₁+r₂=r →
    r₁ ∈ Set.Icc ((1-a.η)/2*r) ((1+a.η)/2*r) →
    r₂ ∈ Set.Icc ((1-a.η)/2*r) ((1+a.η)/2*r) →
    r * g r ≤ r₁ * g₁ r₁ + r₂ * g₂ r₂
def Chord (t : ℝ) (f g h : Strip b) : Prop :=
  t ∈ Set.Icc 0 1 ∧ ∀ r, 0 < r → h r = (1-t)*f r + t*g r
end Strip
variable {ι : Type}
structure Coeff (u : Ultrafilter ι) (R : Type) (X : ι → Type)
    [CommRing R] [∀ i, CommRing (X i)] where
  rep : R → ∀ i, X i
  one : ∀ᶠ i in u, rep 1 i = 1
  add (a b) : ∀ᶠ i in u, rep (a+b) i = rep a i + rep b i
  mul (a b) : ∀ᶠ i in u, rep (a*b) i = rep a i * rep b i
variable {u : Ultrafilter ι}
def Coeff.act {R : Type} {X : ι → Type} [CommRing R] [∀ i, CommRing (X i)]
    (C : Coeff u R X) (a : R) (i) : X i →+ X i :=
  .mulLeft (C.rep a i)
def Curved {b : Budget p} {L : Series u} {I : Sector} {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (P : Strip b → BProbe L I X) : Prop :=
  ∀ {t f g h}, Strip.Chord t f g h →
    ∀ {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
      (x : ∀ i, Y i → X i),
      Read.Interp t ((P f).raw.read x : Read L (fun i => Env.atom I (Y i)))
        ((P g).raw.read x) ((P h).raw.read x)
variable {K : Type} [Field K] [NumberField K]
structure Frame (L : Series u) (P : Prism p K) (b : Budget p) where
  X : ι → Type
  [ring : ∀ i, CommRing (X i)]
  [finite : ∀ i, Finite (X i)]
  literal (i) : ModO K (p.val ^ b.n) →+* X i
  C : Coeff u P.R X
  compatible (a : 𝓞 K) : ∀ᶠ i in u, C.rep (P.of a) i = literal i (modO _ a)
  F (I : Sector) (g : Strip b) : BProbe L I X
  cap_F I g : (F I g).cap = b.n * (Module.finrank ℚ K * g.area)
  ceil_F I g {t} : (∀ r, 0 < r → g r ≤ t) → (F I g).Ceil t
  sup_F I {f g h} : (∀ r, 0 < r → h r = max (f r) (g r)) → F I h = F I f ⊔ F I g
  cool_F I {f g} {t} : 0 ≤ t →
    (∀ r, 0 < r → g r = max 0 (f r - t)) → (F I f).cool t = F I g
  interp_F I : Curved (F I)
  saturate I (g : Strip b) {D : Band} {t} :
    Period p D → g.Flat D t → g.Low (Real.log p.val) →
    (F I g).pull (fun i => (literal i).toAddMonoidHom) = BProbe.tap t
  stable I g (x : ∀ i, X i) :
    (F I g).pull (fun i => .mulLeft (x i)) ≤ F I g
  teich I {c} (s : Slot p K) {f g} : P.isTeich c → c ≠ 0 →
    (∀ r, 0 < r → g r = max 0 (f r - P.w s c / r)) →
    (F I f).pull (C.act c) = F I g
  gate (a : Angle) {f g h} {W : World L} {x y : W.Val X} :
    Strip.Gate a f g h →
    W.Has (F a.left f).raw x →
    W.Has (F a.right g).raw y →
    W.Has ((F a.mid h).raw.focus a.all 0) (x * y)
  ghost (s : Slot p K) (I : Sector) (g : Strip b) : BProbe L I X
  ghost_le {s : Slot p K} (hs : s.1 ≤ b.shifts) I g :
    ghost s I g ≤ F I g
  ghost_killed {s : Slot p K} (hs : s.1 ≤ b.shifts) I g :
    (ghost s I g).pull (C.act (P.eta s)) = ⊥
  sup_ghost {s : Slot p K} (hs : s.1 ≤ b.shifts) I {f g h} :
    (∀ r, 0 < r → h r = max (f r) (g r)) →
      ghost s I h = ghost s I f ⊔ ghost s I g
  interp_ghost {s : Slot p K} (hs : s.1 ≤ b.shifts) I : Curved (ghost s I)
  cap_ghost_le {s : Slot p K} (hs : s.1 ≤ b.shifts) I g :
    (ghost s I g).cap ≤ g.area
  le_cap_ghost {s : Slot p K} (hs : s.1 ≤ b.shifts) I (g : Strip b) {D : Band} {t} :
    Period p D → g.Flat D t → g.Low (Real.log p.val / p.val ^ s.1) →
    g.area ≤ (ghost s I g).cap
instance {L : Series u} {P : Prism p K} {b : Budget p} (f : Frame L P b) (i : ι) :
    CommRing (f.X i) := f.ring i
instance {L : Series u} {P : Prism p K} {b : Budget p} (f : Frame L P b) (i : ι) :
    Finite (f.X i) := f.finite i
end OAI.NumberTheory.Beal.Jets
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.Lower
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open Cone ProbeCalculus NumberField OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K]
def emb (v : FinPlace K) (τ : Gal(K/ℚ)) : K →+* ℂ_[v.resPrime] :=
  (algebraMap _ _).comp (v.embedding.comp τ.symm.toRingHom)
theorem emb_apply (v : FinPlace K) (τ : Gal(K/ℚ)) (x : K) :
    emb v τ x = v.embedding (τ⁻¹ x) := rfl
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
def Realized (F : Frame L.series P b) : Prop :=
  ∀ {n : ℕ}, n ≤ b.shifts → ∀ (τ : Gal(K/ℚ)) (g : Strip b)
    {W : World L.series} (c : Cut) (x : W.Val (fun _ => 𝓞 K)),
    W.Typed c.I x → W.At 0 x →
    (W.Has ((F.ghost (n, emb v τ) c.J g).raw.focus c.I 0)
       (fun i w => F.literal i (modO _ (x i w))) ↔
      L.RealizesProfile W c (fun r => g (r / (κ * v.resPrime.val ^ n))) (τ⁻¹ • x))
def Available (v : FinPlace K) (P : Prism v.resPrime K) : Prop :=
  ∀ {κ : ℝ} (L : ScaledModel v κ), 0 < κ → ∀ b : Budget v.resPrime,
    ∃ F : Frame L.series P b, Realized F
def Lower (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ v : FinPlace K, ∃ P, Available v P
end OAI.NumberTheory.Beal.Jets
end
end
end

-- OAI.NumberTheory.Beal.Jets.LateGhost
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
def Red (k : ℕ) (R : Type) [CommRing R] := R ⧸ Ideal.span {(k : R)}
deriving CommRing
namespace Red
variable {R : Type} [CommRing R]
variable (k : ℕ)
def mk : R →+* Red k R := Ideal.Quotient.mk _
lemma surj : Function.Surjective (mk k (R := R)) := Ideal.Quotient.mk_surjective
variable {k}
instance [Finite R] : Finite (Red k R) := Finite.of_surjective _ (surj k)
@[simp] lemma mk_eq_zero {x : R} : mk k x = 0 ↔ (k : R) ∣ x :=
  Ideal.Quotient.eq_zero_iff_dvd ..
@[simp] lemma cast_self : (k : Red k R) = 0 := by
  rw [← map_natCast (mk k), mk_eq_zero]
end Red
end OAI.NumberTheory.Beal.Jets
namespace OAI.NumberTheory.ABC.Witt.W
open OAI.NumberTheory.Beal.Jets
variable {R T : Type} [CommRing R] [CommRing T]
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}
lemma map_surj (f : R →+* T) (hf : Function.Surjective f) :
    Function.Surjective (map (p := p) (s := n) f) := by
  intro x
  refine ⟨⟨fun j => Function.surjInv hf (x.slot j)⟩, ext (fun _ => Function.surjInv_eq ..)⟩
lemma slot_p_pow (hp : (p : R) = 0) (i : ℕ) (j : Fin n) :
    ((p : W p n R)^i).slot j = if j.val = i then 1 else 0 := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim ..
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← map_natCast ofFull, ← map_pow, slot_ofFull]
  split
  · subst i; exact WittVector.coeff_p_pow ..
  · rename_i h; exact WittVector.coeff_p_pow_eq_zero _ _ h
lemma p_pow_final (hp : (p : R) = 0) :
    (p : W p (n+1) R)^n = final 1 :=
  ext (slot_p_pow hp _)
lemma cast_p_pow (hp : (p : R) = 0) :
    ((p^n : ℕ) : W p n R) = 0 := by
  refine W.ext fun j => ?_
  rw [Nat.cast_pow, slot_p_pow hp, slot_zero, ite_eq_right j.isLt.ne]
private lemma ker_late (h : n ≤ m+1) :
    RingHom.ker ((map (Red.mk p)).comp (trunc h)) ≤
      RingHom.ker ((Red.mk (p^n)).comp (ghost (p := p) (R := R))) := by
  intro x hx
  rw [RingHom.mem_ker, RingHom.comp_apply] at hx ⊢
  rw [Red.mk_eq_zero, Nat.cast_pow, ghost_def]
  refine Finset.dvd_sum fun i _ => ?_
  by_cases hi : i.val < n
  · have hh := congrArg (fun y => y.slot (⟨_,hi⟩ : Fin n)) hx
    rw [slot_map, slot_trunc, slot_zero, Red.mk_eq_zero] at hh
    have hl : m - i.val < p ^ (m - i.val) :=
      Nat.lt_pow_self (Fact.out (p := p.Prime)).one_lt
    refine (pow_dvd_pow _ (show n ≤ i.val + p ^ (m - i.val) by omega)).trans ?_
    rw [pow_add]
    exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hh _)
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (le_of_not_gt hi)) _
def late (h : n ≤ m+1) : W p n (Red p R) →+* Red (p^n) R :=
  RingHom.liftOfSurjective ((map (Red.mk p)).comp (trunc h))
    ((map_surj _ (Red.surj _)).comp (trunc_surjective h))
    ⟨_, ker_late h⟩
lemma late_trunc (h : n ≤ m+1) (x : W p (m+1) R) :
    late h (map (Red.mk p) (trunc h x)) = Red.mk (p^n) (ghost x) :=
  RingHom.liftOfSurjective_comp_apply ..
lemma late_teich (h : n ≤ m+1) (x : R) :
    late (p := p) h (teich (Red.mk p x)) = Red.mk (p^n) (x ^ (p^m)) := by
  simpa using late_trunc (p := p) h (teich x)
lemma teich_dvd_of_reduction {r : R} (hr : r ^ (p^n) ∣ (p : R))
    (x : W p n R) (hx : map (Red.mk p) x = 0) : teich r ∣ x := by
  have hd (i : Fin n) : r ^ (p^i.val) ∣ x.slot i := by
    refine (pow_dvd_pow _ (Nat.pow_le_pow_right (Fact.out (p := p.Prime)).pos i.isLt.le)).trans
      (hr.trans ?_)
    rw [← Red.mk_eq_zero, ← slot_map, hx, slot_zero]
  choose y hy using hd
  refine ⟨mk y, ?_⟩
  refine W.ext fun j => ?_
  rw [slot_teich_mul]
  exact hy _
end OAI.NumberTheory.ABC.Witt.W
end
end
end

-- OAI.NumberTheory.Beal.Jets.Over
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open NumberField
open scoped TensorProduct
variable (K : Type) [Field K] [NumberField K] (A : Type) [CommRing A]
def Over := A ⊗[ℤ] 𝓞 K
deriving CommRing
namespace Over
variable {K A}
def l : A →+* Over K A := algebraMap A (A ⊗[ℤ] 𝓞 K)
def r : 𝓞 K →+* Over K A := Algebra.TensorProduct.includeRight.toRingHom
abbrev Ix (K : Type) [Field K] [NumberField K] := Fin (Module.finrank ℚ K)
def basis (K : Type) [Field K] [NumberField K] : Module.Basis (Ix K) ℤ (𝓞 K) :=
  (Module.finBasis ℤ (𝓞 K)).reindex (finCongr (RingOfIntegers.rank K))
def equiv : Over K A ≃+ (Ix K → A) :=
  ((basis K).baseChange A).equivFun.toAddEquiv
def proj (i : Ix K) : Over K A →+ A :=
  (Pi.evalAddMonoidHom (fun _ => A) i).comp equiv.toAddMonoidHom
instance [Finite A] : Finite (Over K A) := Finite.of_equiv _ equiv.symm.toEquiv
lemma proj_r (i : Ix K) (z : 𝓞 K) :
    proj i (r z) = ((basis K).equivFun z i : A) := by
  change ((basis K).baseChange A).repr (1 ⊗ₜ[ℤ] z) i = _
  rw [Module.Basis.baseChange_repr_tmul, zsmul_eq_mul, mul_one]
  rfl
lemma proj_l_mul (i : Ix K) (a : A) (x : Over K A) :
    proj i (l a * x) = a * proj i x := by
  unfold Over at x
  change ((basis K).baseChange A).repr (algebraMap A _ a * x) i = _
  rw [← Algebra.smul_def, map_smul]
  rfl
lemma sum (x : Over K A) :
    ∑ i, l (proj i x) * r (basis K i) = x := by
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) (((basis K).baseChange A).sum_repr x)
  rw [Module.Basis.baseChange_apply]
  exact (Algebra.smul_def (proj i x) ((1 : A) ⊗ₜ[ℤ] basis K i)).symm
lemma proj_mul_left (i : Ix K) (x y : Over K A) :
    proj i (x * y) = ∑ j, proj j y * proj i (x * r (basis K j)) := by
  conv_lhs => rw [← sum y, Finset.mul_sum, map_sum]
  simp_rw [mul_left_comm x, proj_l_mul]
section
omit [NumberField K]
variable {B : Type} [CommRing B] (f : A →+* B) (g : 𝓞 K →+* B)
def lift : Over K A →+* B :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom (fun _ _ => Commute.all ..)).toRingHom
private lemma lift_tmul (x : A) (z : 𝓞 K) :
    lift f g (x ⊗ₜ[ℤ] z) = f x * g z :=
  Algebra.TensorProduct.lift_tmul ..
lemma lift_l (x : A) : lift f g (l x) = f x := by
  change lift f g (x ⊗ₜ[ℤ] 1) = _
  rw [lift_tmul, map_one, mul_one]
lemma lift_r (x : 𝓞 K) : lift f g (r x) = g x := by
  change lift f g (1 ⊗ₜ[ℤ] x) = _
  rw [lift_tmul, map_one, one_mul]
end
variable {n : ℕ}
def literal (hn : (n : A) = 0) : ModO K n →+* Over K A :=
  ModO.lift r (by rw [← map_natCast l, hn, map_zero])
omit [NumberField K] in
lemma literal_modO (hn : (n : A) = 0) (x : 𝓞 K) :
    literal hn (modO n x) = r x :=
  ModO.lift_modO ..
lemma literal_proj (hn : (n : A) = 0) (f : ZMod n →+* A) (x : ModO K n) (i : Ix K) :
    proj i (literal hn x) = f (ModO.equiv (basis K) n x i) := by
  obtain ⟨x,rfl⟩ := modO_surjective x
  rw [literal_modO, proj_r, ModO.equiv_modO, map_intCast]
end Over
end OAI.NumberTheory.Beal.Jets
end
end
end

-- OAI.NumberTheory.Beal.Jets.StageRings
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.Transcendence.Arith NumberField
open OAI.NumberTheory.ABC.Witt
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (b : Budget v.resPrime)
abbrev T (n : ℕ) (j : Z.ι) := W (v.resPrime.val) n (Red (v.resPrime.val) (Z.R j))
abbrev X (j : Z.ι) := Over K (T Z b.n j)
abbrev Q (j : Z.ι) := Red ((v.resPrime.val)^b.n) (Z.R j)
lemma t_cast (n : ℕ) (j : Z.ι) : (((v.resPrime.val)^n : ℕ) : T Z n j) = 0 :=
  W.cast_p_pow Red.cast_self
def lit (j : Z.ι) : ModO K ((v.resPrime.val)^b.n) →+* X Z b j :=
  Over.literal (t_cast Z b.n j)
lemma lit_modO (j : Z.ι) (x : 𝓞 K) : lit Z b j (modO _ x) = Over.r x :=
  Over.literal_modO ..
def late (s : ℕ) (j : Z.ι) : T Z b.n j →+* Q Z b j :=
  W.late (show b.n ≤ (2*b.n+s)+1 by omega)
def branch (τ : Gal(K/ℚ)) (j : Z.ι) : 𝓞 K →+* Q Z b j :=
  (Red.mk _).comp ((Z.glob j).comp (MulSemiringAction.toRingHom _ _ τ⁻¹))
lemma branch_def (τ : Gal(K/ℚ)) (j : Z.ι) (x : 𝓞 K) :
    branch Z b τ j x = Red.mk _ (Z.glob j (τ⁻¹ • x)) := by
  rw [branch, RingHom.comp_apply, RingHom.comp_apply]
  simp
def listen (s : ℕ) (τ : Gal(K/ℚ)) (j : Z.ι) : X Z b j →+* Q Z b j :=
  Over.lift (late Z b s j) (branch Z b τ j)
@[simp] lemma listen_l (s : ℕ) (τ : Gal(K/ℚ)) (j : Z.ι) (x : T Z b.n j) :
    listen Z b s τ j (Over.l x) = late Z b s j x :=
  Over.lift_l ..
@[simp] lemma listen_r (s : ℕ) (τ : Gal(K/ℚ)) (j : Z.ι) (x : 𝓞 K) :
    listen Z b s τ j (Over.r x) = branch Z b τ j x :=
  Over.lift_r ..
lemma listen_sum (s : ℕ) (τ : Gal(K/ℚ)) (j : Z.ι) (x : X Z b j) :
    listen Z b s τ j x =
      ∑ i, late Z b s j (Over.proj i x) * branch Z b τ j (Over.basis K i) := by
  conv_lhs => rw [← Over.sum x, map_sum]
  simp
end OAI.NumberTheory.Beal.Jets.Build
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.Strip
-- Copyright (c) 2020 Yury Kudryashov. All rights reserved.
-- Authors: Yury Kudryashov
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open Profile MeasureTheory Filter
variable {p : Nat.Primes}
variable {b : Budget p} {D D' : Band} {t r : ℝ}
theorem prime_gt (p : Nat.Primes) : (1 : ℝ) < p.val := by
  exact_mod_cast p.prop.one_lt
theorem log_prime_pos (p : Nat.Primes) : 0 < Real.log p.val :=
  Real.log_pos (prime_gt _)
theorem Period.len (h : Period p D) : D.len = Real.log p.val := by
  rw [Band.len, h, mul_div_cancel_right₀ _ D.pos.ne']
namespace Strip
variable {f g k : Strip b}
theorem ext (h : f.val = g.val) : f = g := by
  cases f; cases g; simp_all
theorem ext_pos (h : ∀ r, 0 < r → f r = g r) : f = g := by
  refine Strip.ext (funext fun r => ?_)
  rcases lt_or_ge 0 r with hr | hr
  · exact h r hr
  · rw [f.off hr, g.off hr]
theorem nonneg (g : Strip b) (r) : 0 ≤ g r := by
  rcases lt_or_ge 0 r with hr | hr
  · exact g.win.le hr
  · exact (g.off hr).ge
theorem measurable (g : Strip b) : Measurable g :=
  g.win.measurable
def On (g : Strip b) (D : Band) : Prop :=
  ∀ ⦃r⦄, r ∉ D → g r = 0
theorem on_of_pos (h : ∀ r, 0 < r → r ∉ D → g r = 0) : g.On D :=
  fun {r} hr => (lt_or_ge 0 r).elim (fun hp => h r hp hr) g.off
theorem On.mono (h : g.On D) (hle : D ≤ D') : g.On D' :=
  fun _ hr => h (mt (@hle _) hr)
theorem exists_on (g : Strip b) : ∃ D, g.On D := by
  obtain ⟨l, u, hl, hlu, hu⟩ := g.win.band.compactRange
  refine ⟨⟨l, u+1, hl, hlu.trans (lt_add_one _)⟩, on_of_pos fun r hr hd => ?_⟩
  by_contra h
  have hm := hu (a := r) ⟨hr, h⟩
  exact hd ⟨hm.1, hm.2.trans_lt (lt_add_one _)⟩
def Ceil (g : Strip b) (t : ℝ) : Prop := ∀ r, 0 < r → g r ≤ t
theorem Ceil.nonneg (h : g.Ceil t) : 0 ≤ t :=
  (g.nonneg 1).trans (h _ one_pos)
theorem Ceil.mono {u : ℝ} (h : g.Ceil t) (hle : t ≤ u) : g.Ceil u :=
  fun r hr => (h r hr).trans hle
theorem Low.mono {E E' : ℝ} (h : g.Low E) (hle : E ≤ E') : g.Low E' :=
  fun r hr => (h r hr).trans hle
theorem On.low (h : g.On D) (hc : g.Ceil t) : g.Low (D.hi * t) := by
  intro r hr
  by_cases hd : r ∈ D
  · exact mul_le_mul hd.2.le (hc r hr) (g.nonneg _) D.hi_pos.le
  · rw [h hd, mul_zero]
    exact mul_nonneg D.hi_pos.le hc.nonneg
theorem Flat.onBand (h : g.Flat D t) : g.On D :=
  on_of_pos fun r hr hd => (h.2 r hr).trans (D.up_of_notMem _ _ hd)
theorem Flat.of_mem (h : g.Flat D t) (hr : r ∈ D) : g r = t := by
  rw [h.2 r (D.mem_pos hr), D.up_of_mem _ _ hr, max_eq_right h.1]
theorem Flat.ceil (h : g.Flat D t) : g.Ceil t := by
  intro r hr
  by_cases hd : r ∈ D
  · exact (h.of_mem hd).le
  · exact (h.onBand hd).le.trans h.1
instance : PartialOrder (Strip b) :=
  PartialOrder.lift val (fun _ _ => Strip.ext)
theorem le_def : f ≤ g ↔ ∀ r, f r ≤ g r := .rfl
theorem le_of_pos (h : ∀ r, 0 < r → f r ≤ g r) : f ≤ g := by
  refine le_def.mpr fun r => ?_
  rcases lt_or_ge 0 r with hr | hr
  · exact h r hr
  · rw [f.off hr, g.off hr]
theorem Ceil.of_le (h : g.Ceil t) (hle : f ≤ g) : f.Ceil t :=
  fun r hr => (hle r).trans (h r hr)
theorem On.of_le (h : g.On D) (hle : f ≤ g) : f.On D :=
  fun {r} hr => ((hle r).trans_eq (h hr)).antisymm (f.nonneg r)
instance : OrderBot (Strip b) where
  bot := ⟨fun _ => 0, Window.const 0,
          fun _ => by simpa using b.pos.le, fun _ => rfl⟩
  bot_le g := g.nonneg
@[simp] theorem bot_apply (r : ℝ) : (⊥ : Strip b) r = 0 := rfl
instance : Max (Strip b) where
  max f g :=
    ⟨fun r => max (f r) (g r), f.win.sup g.win, by
      intro r hr
      rw [mul_max_of_nonneg _ _ hr.le]
      exact max_le (f.low hr) (g.low hr),
    fun hr => by rw [f.off hr, g.off hr, max_self]⟩
instance : Min (Strip b) where
  min f g :=
    ⟨fun r => min (f r) (g r), f.win.inf g.win,
      fun hr => (mul_le_mul_of_nonneg_left (min_le_left ..) hr.le).trans (f.low hr),
      fun hr => by rw [f.off hr, g.off hr, min_self]⟩
instance : Lattice (Strip b) :=
  Function.Injective.lattice val (fun _ _ => Strip.ext)
    .rfl .rfl (fun _ _ => rfl) (fun _ _ => rfl)
@[simp] theorem sup_apply (f g : Strip b) (r : ℝ) :
    (f ⊔ g) r = max (f r) (g r) := rfl
@[simp] theorem inf_apply (f g : Strip b) (r : ℝ) :
    (f ⊓ g) r = min (f r) (g r) := rfl
theorem On.sup (h : f.On D) (h' : g.On D) : (f ⊔ g).On D :=
  fun _ hr => by rw [sup_apply, h hr, h' hr, max_self]
theorem disjoint_iff : Disjoint f g ↔ ∀ r, f r = 0 ∨ g r = 0 := by
  rw [disjoint_iff_inf_le, le_def]
  exact forall_congr' fun r => by
    rw [inf_apply, bot_apply, min_le_iff, (f.nonneg r).ge_iff_eq',
      (g.nonneg r).ge_iff_eq']
theorem On.disjoint (h : f.On D) (h' : g.On D')
    (hd : Disjoint (D : Set ℝ) (D' : Set ℝ)) : Disjoint f g := by
  refine disjoint_iff.mpr fun r => ?_
  by_cases hr : r ∈ D
  · exact .inr (h' (Set.disjoint_left.mp hd hr))
  · exact .inl (h hr)
def clip (b : Budget p) (φ : ℝ → ℝ) (hφ : Window 0 φ) : Strip b where
  val r := if 0 < r then min (φ r) (b.energy / r) else 0
  win := hφ.of_le
    (Measurable.ite measurableSet_Ioi
      (hφ.measurable.min (measurable_const.div measurable_id')) measurable_const)
    (fun r hr => by
      rw [ite_eq_left hr]
      exact le_min (hφ.le hr) (div_nonneg b.pos.le hr.le))
    (fun r hr => by rw [ite_eq_left hr]; exact min_le_left ..)
  low hr := by rw [ite_eq_left hr, ← le_div_iff₀' hr]; exact min_le_right ..
  off hr := ite_eq_right hr.not_gt
theorem clip_apply {φ : ℝ → ℝ} {hφ : Window 0 φ} (hr : 0 < r) :
    clip b φ hφ r = min (φ r) (b.energy / r) := ite_eq_left hr
theorem clip_of_low {φ : ℝ → ℝ} {hφ : Window 0 φ} (hr : 0 < r)
    (h : r * φ r ≤ b.energy) :
    clip b φ hφ r = φ r := by
  rw [clip_apply hr, min_eq_left ((le_div_iff₀' hr).mpr h)]
def rect (b : Budget p) (D : Band) (t : ℝ) : Strip b :=
  clip b (D.up 0 t) (D.window_up ..)
theorem le_rect (ht : 0 ≤ t) :
    g ≤ rect b D t ↔ g.On D ∧ g.Ceil t := by
  constructor
  · intro h
    have le (r) (hr : 0 < r) : g r ≤ D.up 0 t r :=
      (h r).trans (by rw [rect, clip_apply hr]; exact min_le_left ..)
    constructor
    · refine on_of_pos fun r hr hd =>
        ((le r hr).trans_eq (D.up_of_notMem _ _ hd)).antisymm (g.nonneg r)
    · intro r hr
      refine (le r hr).trans ?_
      by_cases hd : r ∈ D
      · rw [D.up_of_mem _ _ hd, max_eq_right ht]
      · rwa [D.up_of_notMem _ _ hd]
  · rintro ⟨ho, hc⟩
    refine le_of_pos fun r hr => ?_
    rw [rect, clip_apply hr]
    refine le_min ?_ ((le_div_iff₀' hr).mpr (g.low hr))
    by_cases hd : r ∈ D
    · rw [D.up_of_mem _ _ hd, max_eq_right ht]
      exact hc r hr
    · rw [D.up_of_notMem _ _ hd, ho hd]
theorem rect_flat (ht : 0 ≤ t) (he : D.hi * t ≤ b.energy) :
    (rect b D t).Flat D t := by
  refine ⟨ht, fun r hr => clip_of_low hr ?_⟩
  by_cases hd : r ∈ D
  · rw [D.up_of_mem _ _ hd, max_eq_right ht]
    exact (mul_le_mul_of_nonneg_right hd.2.le ht).trans he
  · rw [D.up_of_notMem _ _ hd, mul_zero]
    exact b.pos.le
def lower (g : Strip b) (φ : ℝ → ℝ) (hm : Measurable φ)
    (h : ∀ r, 0 < r → 0 ≤ φ r ∧ φ r ≤ g r)
    (ho : ∀ r, r ≤ 0 → φ r = 0) : Strip b where
  val := φ
  win := g.win.of_le hm (fun r hr => (h r hr).1) (fun r hr => (h r hr).2)
  low {r} hr := (mul_le_mul_of_nonneg_left (h r hr).2 hr.le).trans (g.low hr)
  off := ho _
def cool (g : Strip b) (t : ℝ) : Strip b :=
  g.lower (fun r => max 0 (g r - max t 0))
    (measurable_const.max (g.measurable.sub measurable_const))
    (fun r _ => ⟨le_max_left .., max_le (g.nonneg r) (sub_le_self _ (le_max_right ..))⟩)
    (fun _ hr => by simp [g.off hr])
theorem cool_apply (g : Strip b) (ht : 0 ≤ t) (r : ℝ) :
    g.cool t r = max 0 (g r - t) := by
  simp [cool, lower, max_eq_left ht]
def tilt (g : Strip b) (t : ℝ) : Strip b :=
  g.lower (fun r => max 0 (g r - max (t/r) 0))
    (measurable_const.max (g.measurable.sub
      ((measurable_const.div measurable_id').max measurable_const)))
    (fun r _ => ⟨le_max_left .., max_le (g.nonneg r) (sub_le_self _ (le_max_right ..))⟩)
    (fun _ hr => by simp [g.off hr])
theorem tilt_apply (g : Strip b) (ht : 0 ≤ t) (hr : 0 < r) :
    g.tilt t r = max 0 (g r - t/r) := by
  simp [tilt, lower, max_eq_left (div_nonneg ht hr.le)]
theorem tilt_le (g : Strip b) (t : ℝ) : g.tilt t ≤ g :=
  fun r => max_le (g.nonneg r) (sub_le_self _ (le_max_right ..))
@[simp] theorem tilt_zero (g : Strip b) : g.tilt 0 = g := by
  refine ext_pos fun r hr => ?_
  rw [tilt_apply g le_rfl hr, zero_div, sub_zero, max_eq_right (g.nonneg _)]
theorem tilt_eq_bot (h : g.Low t) : g.tilt t = ⊥ := by
  have ht : 0 ≤ t := (mul_nonneg zero_le_one (g.nonneg 1)).trans (h 1 one_pos)
  refine ext_pos fun r hr => ?_
  rw [tilt_apply g ht hr, bot_apply, max_eq_left_iff, sub_nonpos, le_div_iff₀' hr]
  exact h r hr
def cut (g : Strip b) (D : Band) : Strip b :=
  g.lower ((D : Set ℝ).indicator g) (g.measurable.indicator D.measurableSet)
    (fun r _ => by
      by_cases hd : r ∈ (D : Set ℝ)
      · rw [Set.indicator_of_mem hd]; exact ⟨g.nonneg _, le_rfl⟩
      · rw [Set.indicator_of_notMem hd]; exact ⟨le_rfl, g.nonneg _⟩)
    (fun r hr => Set.indicator_of_notMem (fun hd => hr.not_gt (D.mem_pos hd)) _)
theorem cut_on (g : Strip b) (D : Band) : (g.cut D).On D :=
  fun _ hd => Set.indicator_of_notMem hd _
theorem cut_of_mem (g : Strip b) (hr : r ∈ D) : g.cut D r = g r :=
  Set.indicator_of_mem (show r ∈ (D : Set ℝ) from hr) _
theorem cut_le (g : Strip b) (D : Band) : g.cut D ≤ g := by
  intro r
  by_cases hd : r ∈ D
  · exact (g.cut_of_mem hd).le
  · exact (g.cut_on D hd).trans_le (g.nonneg _)
def Simple (g : Strip b) : Prop := ∃ D, Period p D ∧ g.On D
def period (p : Nat.Primes) (l : ℝ) (hl : 0 < l) : Band :=
  ⟨l, p.val*l, hl, lt_mul_of_one_lt_left hl (prime_gt _)⟩
theorem On.simple (h : g.On D) (hD : D.hi ≤ p.val * D.lo) : g.Simple :=
  ⟨period p _ D.pos, rfl, h.mono (by exact Band.le_iff.mpr ⟨le_rfl, hD⟩)⟩
theorem induction_simple {motive : Strip b → Prop}
    (base : ∀ g : Strip b, g.Simple → motive g)
    (step : ∀ f g, Disjoint f g → motive f → motive g → motive (f ⊔ g))
    (g : Strip b) : motive g := by
  obtain ⟨D, hg⟩ := g.exists_on
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (D.hi / D.lo) (prime_gt p)
  rw [div_lt_iff₀ D.pos] at hn
  induction n generalizing D g with
  | zero =>
    rw [pow_zero, one_mul] at hn
    exact (lt_asymm D.lt hn).elim
  | succ n ih =>
    rcases le_or_gt D.hi (p.val * D.lo) with h | h
    · exact base g (hg.simple h)
    let A := period p _ D.pos
    let B : Band := ⟨A.hi, D.hi, A.hi_pos, h⟩
    have he : g = g.cut A ⊔ g.cut B := by
      refine le_antisymm (fun r => ?_) (sup_le (cut_le _ _) (cut_le _ _))
      by_cases hd : r ∈ D
      · rw [sup_apply]
        rcases lt_or_ge r A.hi with hl | hr
        · exact le_max_of_le_left (g.cut_of_mem (D := A) ⟨hd.1, hl⟩).ge
        · exact le_max_of_le_right (g.cut_of_mem (D := B) ⟨hr, hd.2⟩).ge
      · exact (hg hd).trans_le (nonneg ..)
    rw [he]
    refine step _ _ ?_ (base _ ⟨A, rfl, cut_on _ _⟩) (ih _ _ (cut_on _ _) ?_)
    · exact (g.cut_on A).disjoint (g.cut_on B) <|
        Set.disjoint_left.mpr fun _ ha hb => ha.2.not_ge hb.1
    · rwa [pow_succ, mul_assoc] at hn
theorem integral (g : Strip b) : Integrable g logHaar := by
  simpa only [sub_zero] using g.win.logIntegrable
@[simp] theorem area_bot : area (⊥ : Strip b) = 0 :=
  integral_zero _ _
theorem Chord.area (h : Chord t f g k) :
    k.area = (1-t) * f.area + t * g.area := by
  unfold Strip.area
  rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (f.integral.const_mul _) (g.integral.const_mul _)]
  exact integral_congr_ae (logHaar_ae_pos.mono h.2)
theorem Flat.area (h : g.Flat D t) : g.area = D.len * t := by
  have he := D.integral_up 0 t
  simp only [sub_zero, max_eq_right h.1] at he
  exact (integral_congr_ae (logHaar_ae_pos.mono h.2)).trans he
theorem area_sup (h : Disjoint f g) : (f ⊔ g).area = f.area + g.area := by
  rw [area, area, area, ← integral_add f.integral g.integral]
  refine congrArg (fun l : ℝ → ℝ => ∫ r, l r ∂logHaar) <| funext fun r => ?_
  rw [sup_apply]
  rcases disjoint_iff.mp h r with hr | hr
  · rw [hr, zero_add, max_eq_right (g.nonneg _)]
  · rw [hr, add_zero, max_eq_left (f.nonneg _)]
theorem reflect (h : g.On D) {E : ℝ} (hE : 0 < E) :
    ∃ (f k : Strip b) (t u : ℝ), f.On D ∧ 0 < t ∧ Chord t f g k ∧
      k.Flat D u ∧ k.Low E := by
  let v := min E b.energy / D.hi
  have hv : 0 < v := div_pos (lt_min hE b.pos) D.hi_pos
  have ⟨hvE, hvb⟩ : D.hi * v ≤ E ∧ D.hi * v ≤ b.energy := by
    rw [← le_min_iff, mul_div_cancel₀ _ D.hi_pos.ne']
  let r := rect b D v
  have hr : r.Flat D v := rect_flat hv.le hvb
  obtain ⟨M, hM⟩ := g.win.bdd
  let a := v / max M 1
  have hm : 0 < max M 1 := lt_max_of_lt_right one_pos
  have ha : 0 < a := div_pos hv hm
  have ha1 : 0 < 1 + a := add_pos one_pos ha
  have ag (x : ℝ) (hx : 0 < x) : a * g x ≤ r x := by
    by_cases hd : x ∈ D
    · rw [hr.of_mem hd]
      refine (mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left M 1)) ha.le).trans_eq ?_
      exact div_mul_cancel₀ _ hm.ne'
    · rw [h hd, mul_zero, hr.onBand hd]
  let f := r.lower (fun x => r x - a * g x)
    (r.measurable.sub (measurable_const.mul g.measurable))
    (fun x hx => ⟨sub_nonneg.mpr (ag x hx),
      sub_le_self _ (mul_nonneg ha.le (g.nonneg _))⟩)
    (fun _ hx => by rw [r.off hx, g.off hx, mul_zero, sub_zero])
  have hf : f.On D :=
    hr.onBand.of_le (fun _ => sub_le_self _ (mul_nonneg ha.le (g.nonneg _)))
  let k := r.lower (fun x => r x / (1+a))
    (r.measurable.div_const _)
    (fun x _ => ⟨div_nonneg (r.nonneg _) ha1.le,
      div_le_self (r.nonneg _) (le_add_of_nonneg_right ha.le)⟩)
    (fun _ hx => by rw [r.off hx, zero_div])
  let t := a / (1+a)
  have ht : 0 < t := div_pos ha ha1
  refine ⟨f, k, t, v / (1+a), hf, ht, ⟨⟨ht.le, (div_le_one ha1).mpr
    (le_add_of_nonneg_left zero_le_one)⟩, ?_⟩, ⟨(div_pos hv ha1).le, ?_⟩, ?_⟩
  · intro x _
    change r x / _ = (_ - a / _) * (r x - a * g x) + a / _ * g x
    field_simp
    ring
  · intro x _
    change r x / _ = _
    by_cases hd : x ∈ D
    · rw [D.up_of_mem _ _ hd, hr.of_mem hd, max_eq_right (div_pos hv ha1).le]
    · rw [D.up_of_notMem _ _ hd, hr.onBand hd, zero_div]
  · intro x hx
    refine le_trans ?_ ((hr.onBand.low hr.ceil).mono hvE x hx)
    exact mul_le_mul_of_nonneg_left
      (div_le_self (r.nonneg x) (le_add_of_nonneg_right ha.le)) hx.le
end Strip
end OAI.NumberTheory.Beal.Jets
end
end
end

-- OAI.NumberTheory.Beal.Jets.BuildProfile
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Build
open Cone ProbeCalculus Profile Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {p : Nat.Primes} {b : Budget p}
variable {A X Y : ι → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
structure Tracks (P : Strip b → BProbe L I X) : Prop where
  ceil {t g} : g.Ceil t → (P g).Ceil t
  sup {f g h} : (∀ r, 0 < r → h r = max (f r) (g r)) → P h = P f ⊔ P g
  cool {f g t} : 0 ≤ t → (∀ r, 0 < r → g r = max 0 (f r - t)) → (P f).cool t = P g
  curved : Curved P
lemma read_atom_pull (P : BProbe L I Y) (f : ∀ i, X i →+ Y i) (x : ∀ i, A i → X i) :
    ((P.pull f).raw.read x : Read L (fun i => Env.atom I (A i))) =
      P.raw.read (fun i a => f i (x i a)) := by
  refine Read.ext fun W v hv => ?_
  have ⟨ht,ha⟩ := World.assigns_atom.mp hv
  rw [World.sees_read (Eventually.of_forall fun _ => Env.typed_atom),
      World.sees_read (Eventually.of_forall fun _ => Env.typed_atom),
      BProbe.has_pull, and_iff_right (World.has_tap.mpr ⟨ht.map x,ha.map x⟩)]
variable {P : Strip b → BProbe L I Y}
lemma curved_pull (hp : Curved P) (f : ∀ i, X i →+ Y i) :
    Curved (fun g => (P g).pull f) := by
  intro _ _ _ _ hc _ _ _ x
  simp only [read_atom_pull]
  exact hp hc _
lemma Tracks.pull (hp : Tracks P) (f : ∀ i, X i →+ Y i) :
    Tracks (fun g => (P g).pull f) where
  ceil hc := (hp.ceil hc).pull hc.nonneg f
  sup hs := by rw [hp.sup hs, BProbe.pull_sup]
  cool ht hc := by rw [BProbe.cool_pull, hp.cool ht hc]
  curved := curved_pull hp.curved f
lemma curved_of_pull {f : ∀ i, X i →+ Y i} (hf : ∀ i, Function.Surjective (f i))
    (hp : Curved (fun g => (P g).pull f)) : Curved P := by
  intro _ _ _ _ hc _ _ _ x
  simpa only [read_atom_pull, Function.surjInv_eq]
    using hp hc (fun i a => Function.surjInv (hf i) (x i a))
lemma tracks_of_pull {f : ∀ i, X i →+ Y i} (hf : ∀ i, Function.Surjective (f i))
    (hp : Tracks (fun g => (P g).pull f)) : Tracks P where
  ceil {t g} hc := Probe.le_iff.mpr fun W _ hy => by
    simpa only [Function.surjInv_eq] using (BProbe.has_pull.mp
      ((BProbe.tap_map hy (fun i => Function.surjInv (hf i))).mono (hp.ceil hc))).2
  sup hs := (BProbe.pull_inj f (Eventually.of_forall hf)).mp (by
    rw [BProbe.pull_sup]
    exact hp.sup hs)
  cool ht hc := (BProbe.pull_inj f (Eventually.of_forall hf)).mp (by
    rw [← BProbe.cool_pull]
    exact hp.cool ht hc)
  curved := curved_of_pull hf hp.curved
variable {Q : Strip b → BProbe L I Y}
lemma curved_sup (hp : Curved P) (hq : Curved Q) :
    Curved (fun g => P g ⊔ Q g) := by
  intro _ _ _ _ hc _ _ _ x
  simp only [BProbe.raw_sup, Probe.read_sup (Eventually.of_forall fun _ => Env.typed_atom)]
  exact (hp hc x).sup (hq hc x)
lemma Tracks.join (hp : Tracks P) (hq : Tracks Q) :
    Tracks (fun g => P g ⊔ Q g) where
  ceil hc := (hp.ceil hc).sup (hq.ceil hc)
  sup hs := by rw [hp.sup hs, hq.sup hs, sup_sup_sup_comm]
  cool ht hc := by rw [BProbe.cool_sup, hp.cool ht hc, hq.cool ht hc]
  curved := curved_sup hp.curved hq.curved
lemma tracks_bot : Tracks (fun _ : Strip b => (⊥ : BProbe L I X)) where
  ceil hc := BProbe.ceil_bot hc.nonneg
  sup _ := (sup_idem _).symm
  cool _ _ := BProbe.cool_bot _
  curved := by intro _ _ _ _ _ _ _ _ _; apply Read.interp_refl
lemma tracks_finset_sup {D : Type*} (s : Finset D) {F : D → Strip b → BProbe L I X}
    (h : ∀ d, Tracks (F d)) : Tracks (fun g => s.sup (fun d => F d g)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using tracks_bot
  | @insert d s _ ih => simpa only [Finset.sup_insert] using (h d).join ih
end OAI.NumberTheory.Beal.Jets.Build
end
end
end

-- OAI.NumberTheory.Beal.Jets.Project
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ a : ℝ} {Z : ScaledModel v κ} {b : Budget v.resPrime}
structure Project (Z : ScaledModel v κ) (b : Budget v.resPrime) (a : ℝ) (S : Shape)
    {Y : Z.ι → Type} [∀ j, CommRing (Y j)]
    (q : ∀ j, S.X (Z.R j) →+ Y j) : Prop where
  pos : 0 < a
  surj (j) : Function.Surjective (q j)
  mul : ∃ β : Shape.Bilin S S S, ∀ j x y, q j (β.f x y) = q j x * q j y
  kills (I : Sector) (g : Strip b) (W : World Z.series) (x : W.Val (fun j => S.X (Z.R j))) :
    W.Has (Probe.tap 0 : Probe Z.series I _) x → (∀ j ω, q j (x j ω) = 0) →
    W.Has (Z.win I S 0 (fun r => g (r/a))) x
lemma radial_strip (ha : 0 < a) (g : Strip b) : Radial 0 (fun r => g (r/a)) := by
  simpa only [div_eq_inv_mul] using g.win.toRadial.dilate (inv_pos.mpr ha)
lemma energy_strip (ha : 0 < a) {g : Strip b} {E E' : ℝ}
    (hg : g.Low E) (h : a * E ≤ E') (r : ℝ) (hr : 0 < r) :
    r * (g (r/a) - 0) ≤ E' := by
  rw [sub_zero]
  refine le_trans ?_ h
  simpa only [← mul_assoc, mul_div_cancel₀ _ ha.ne'] using
    mul_le_mul_of_nonneg_left (hg _ (div_pos hr ha)) ha.le
namespace Project
variable [Z.WindowLaws]
variable {I : Sector} {S : Shape}
variable {Y : Z.ι → Type} [∀ j, CommRing (Y j)] [∀ j, Finite (Y j)]
variable {q : ∀ j, S.X (Z.R j) →+ Y j} (P : Project Z b a S q)
private lemma tracks_win (ha : 0 < a)
    {F : Strip b → BProbe Z.series I (fun j => S.X (Z.R j))}
    (h : ∀ g, (F g).raw = Z.win I S 0 (fun r => g (r/a))) : Tracks F where
  ceil {t g} hc := by
    rw [BProbe.Ceil, h]
    exact Z.win_le_tap (radial_strip ha g) (fun _ hr => hc _ (div_pos hr ha))
  sup {f g k} hs := by
    apply BProbe.raw_injective
    rw [BProbe.raw_sup, h, h, h, Z.win_sup (radial_strip ha f) (radial_strip ha g),
      show k = f ⊔ g from Strip.ext_pos hs]
    rfl
  cool {f g t} ht hc := by
    apply BProbe.raw_injective
    have ht' : 0 + -t ≤ 0 := by simpa
    have hf := radial_strip ha f
    rw [BProbe.raw_cool _ ht, h, h, ← up_neg, Z.win_shift hf,
      ← up_zero, Z.win_raise (hf.shift _) ht']
    exact Z.win_congr ((hf.shift _).raise ht') (radial_strip ha g)
      (fun _ hr => (hc _ (div_pos hr ha)).symm)
  curved := by
    intro t f g k hc _ _ _ x
    rw [h, h, h]
    exact Z.interp_win (radial_strip ha f) (radial_strip ha g) (radial_strip ha k)
      hc.1 (fun _ hr => (hc.2 _ (div_pos hr ha)).le)
      (Eventually.of_forall fun _ => Env.typed_atom)
include P in
private lemma pull_push (I : Sector) (g : Strip b) :
    ((Z.win I S 0 (fun r => g (r/a))).push q).pull 0 q =
      Z.win I S 0 (fun r => g (r/a)) := by
  have hf := Z.tap_le_win_zero (S := S) (I := I) (radial_strip P.pos g)
  refine le_antisymm (Probe.pull_push_le P.surj hf) (Probe.le_iff.mpr fun W x hx => ?_)
  obtain ⟨ht,hy⟩ := World.has_pull.mp hx
  obtain ⟨y,hy,he⟩ := (World.has_push P.surj).mp hy
  have hd := P.kills I g W (x-y) (ht.sub (hy.mono hf)) (fun j ω => by
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, sub_eq_zero]
    exact congrFun (congrFun he.symm j) ω)
  simpa only [sub_add_cancel] using hd.add hy
include P in
private lemma len_push (I : Sector) (g : Strip b) :
    ((Z.win I S 0 (fun r => g (r/a))).push q).len =
      BProbe.scale Z.U I (Nat.card S.D * g.area) := by
  have hf := Z.tap_le_win_zero (S := S) (I := I) (radial_strip P.pos g)
  rw [← Probe.cap_zero, ← Probe.cap_pull_of_surjective q _
    (Probe.tap_le_push P.surj hf) (Eventually.of_forall P.surj), P.pull_push]
  simp only [div_eq_inv_mul]
  have h := inv_pos.mpr P.pos
  rw [Z.win_cap_zero (g.win.dilate h), logHaar_integral_mul h,
    mul_comm _ I.mass, mul_assoc, BProbe.scale_apply, Strip.area]
def heights (I : Sector) (g : Strip b) : BProbe Z.series I Y where
  raw := (Z.win I S 0 (fun r => g (r/a))).push q
  floor := Probe.tap_le_push P.surj (Z.tap_le_win_zero (radial_strip P.pos g))
  bd := ⟨_, (P.len_push I g).le⟩
lemma cap (I : Sector) (g : Strip b) :
    (P.heights I g).cap = Nat.card S.D * g.area := by
  apply BProbe.scale_inj Z.U I
  rw [BProbe.scale_cap]
  exact P.len_push I g
lemma pull (I : Sector) (g : Strip b) :
    ((P.heights I g).pull q).raw = Z.win I S 0 (fun r => g (r/a)) :=
  P.pull_push I g
lemma tracks (I : Sector) : Tracks (P.heights I) :=
  tracks_of_pull P.surj (tracks_win P.pos (P.pull I))
variable {W : World Z.series} {g : Strip b}
lemma has {x : W.Val Y} :
    W.Has (P.heights I g).raw x ↔
    ∃ x', W.Has (Z.win I S 0 (fun r => g (r/a))) x' ∧ (fun j ω => q j (x' j ω)) = x :=
  World.has_push P.surj
lemma has_focus (c : Cut) (g : Strip b)
    (x : W.Val (fun j => S.X (Z.R j))) :
    W.Has (Z.view c S 0 (fun r => g (r/a))) x ↔
      W.Has (Probe.tap 0 : Probe Z.series c.I _) x ∧
      W.Has ((P.heights c.J g).raw.focus c.I 0) (fun j ω => q j (x j ω)) := by
  rw [ScaledModel.view, up_zero, ← P.pull, BProbe.raw_pull, ← Probe.pull_focus _ _ _ c.le,
    World.has_pull]
lemma has_mul (z : ∀ j, Y j) {x : W.Val Y} (hx : W.Has (P.heights I g).raw x) :
    W.Has (P.heights I g).raw (fun j ω => z j * x j ω) := by
  obtain ⟨β,hβ⟩ := P.mul
  choose t ht using fun j => P.surj j (z j)
  obtain ⟨x,hx',rfl⟩ := P.has.mp hx
  obtain ⟨_,hy⟩ := World.has_pull.mp (hx'.mono (Z.win_pull_bilin_le (radial_strip P.pos g) β t))
  exact P.has.mpr ⟨_,hy,funext fun j => funext fun _ => by rw [hβ, ht]⟩
lemma gate (d : Angle) {f g h : Strip b} (he : Strip.Gate d f g h)
    {x y : W.Val Y} (hx : W.Has (P.heights d.left f).raw x)
    (hy : W.Has (P.heights d.right g).raw y) :
    W.Has ((P.heights d.mid h).raw.focus d.all 0) (x * y) := by
  have he' : EnergyLe d.left d.right d.mid f g h := by
    intro s hs t ht u hu _ _ _ _ _ hr ha hv
    obtain ⟨h₁,h₂⟩ := d.radii hs ht hu hr.le ha hv
    exact he hr ha h₁ h₂
  obtain ⟨β,hβ⟩ := P.mul
  obtain ⟨x',hx',rfl⟩ := P.has.mp hx
  obtain ⟨y',hy',rfl⟩ := P.has.mp hy
  have hz := Z.has_view_bilin (c := ⟨d.all,d.mid,d.mid_le⟩)
    (radial_strip P.pos f) (radial_strip P.pos g) (radial_strip P.pos h)
    d.left_le d.right_le
    (by simpa only [div_eq_inv_mul] using he'.dilate (inv_pos.mpr P.pos))
    β hx' hy'
  exact ((P.has_focus _ _ _).mp hz).2.congr
    (Eventually.of_forall fun _ => funext fun _ => hβ ..)
end Project
end OAI.NumberTheory.Beal.Jets.Build
end
end
end

-- OAI.NumberTheory.Beal.Jets.WittView
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory
open OAI.NumberTheory.ABC.Witt
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} [WindowLaws Z] {Ω : World Z.series}
variable {c : Cut} {a : ℝ} {f : ℝ → ℝ}
variable {p : ℕ} [Fact p.Prime] {m n : ℕ}
lemma view_cap_of_integrable {S} (hf : Radial a f) (hi : Integrable (fun r => f r - a) logHaar) :
    (Z.view c S a f).cap (up a) =
      Asymptotic.const Z.U (Nat.card S.D * c.J.mass * ∫ r, f r - a ∂logHaar) := by
  rw [Probe.cap, ← view_const]
  exact view_len_sub hf (.const _) hi
lemma view_pull_final (hf : Radial a f) :
    (Z.view c (W.shape p (n+1)) a f).pull (up a) (fun _ => W.final) =
      Z.view c .id a (fun r => f (((p : ℝ)^n)⁻¹ * r)) := by
  have hp : 0 < p := (Fact.out (p := p.Prime)).pos
  simpa only [Nat.cast_one, Nat.cast_pow, one_div] using
    (Z.view_pull_unary (c := c) hf (W.final_op p n) (by positivity) one_pos
      (W.reflects_final p n))
lemma view_pull_trunc_le (hf : Radial a f) (h : m ≤ n) :
    (Z.view c (W.shape p m) a f).pull (up a) (fun _ => (W.trunc h).toAddMonoidHom) ≤
      Z.view c (W.shape p n) a f := by
  simpa only [Nat.cast_one, div_one, one_mul] using
    (Z.view_pull_unary_le (c := c) hf (W.trunc_op p h) one_pos one_pos)
lemma view_push_trunc_succ (hf : Radial a f) (hi : Integrable (fun r => f r - a) logHaar) :
    (Z.view c (W.shape p (n+1)) a f).push (fun _ => (W.trunc n.le_succ).toAddMonoidHom) =
      Z.view c (W.shape p n) a f := by
  apply Probe.push_eq_of_exact (fun _ => W.final)
    (fun _ => W.trunc_surjective _) (fun _ => W.exact_final)
    (tap_le_view hf) (view_pull_trunc_le hf _)
  have hp : 0 < p := (Fact.out (p := p.Prime)).pos
  have ht : 0 < ((p : ℝ)^n)⁻¹ := by positivity
  rw [view_pull_final hf, view_cap_of_integrable hf hi, view_cap_of_integrable hf hi,
    view_cap_of_integrable (hf.dilate ht) ((logHaar_integrable_mul ht _).mpr hi),
    logHaar_integral_mul ht (fun r => f r - a), ← map_add]
  simp [add_mul]
lemma has_trunc_lift (hf : Radial a f) (hi : Integrable (fun r => f r - a) logHaar)
    {x} (hx : Ω.Has (Z.view c (W.shape p m) a f) x) (h : m ≤ n) :
    ∃ y, Ω.Has (Z.view c (W.shape p n) a f) y ∧ (fun j ω => W.trunc h (y j ω)) = x := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨x,hx,rfl⟩
  | succ n h ih =>
    obtain ⟨z,hz,rfl⟩ := ih
    rw [← view_push_trunc_succ hf hi,
      World.has_push (fun _ => W.trunc_surjective _)] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact ⟨y,hy,rfl⟩
lemma has_view_ghost (hf : Radial a f)
    {x} (hx : Ω.Has (Z.view c (W.shape p (n+1)) a (fun r => f (((p^n : ℕ) : ℝ) * r))) x) :
    Ω.Has (Z.view c .id a f) (fun j ω => W.ghost (x j ω)) := by
  have hp : 0 < p := (Fact.out (p := p.Prime)).pos
  have h := Z.view_pull_unary_le (c := c) hf (W.ghost_op p n) one_pos (by positivity)
  simp only [Nat.cast_one, div_one] at h
  exact (World.has_pull.mp (hx.mono h)).2
end OAI.NumberTheory.Beal.ScaledModel
end
end
end

-- OAI.NumberTheory.Beal.Jets.WittScale
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter
open OAI.NumberTheory.ABC.Witt Jets
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (L : ScaledModel v κ)
variable {x : ℂ_[v.resPrime.val]}
private def sample (f : ℕ → ℕ) (x : ℂ_[(v.resPrime.val)]) (j : L.ι) : L.R j :=
  L.red j (L.cp j.1 (f (LocalModel.prec j.2)) x)
private lemma cp_ne (h : x ≠ 0) (i n) : L.cp i n x ≠ 0 := by
  intro h0
  have hp : (0:ℝ) < ‖x‖ ^ L.t i := by positivity
  rwa [← L.av_cp i n, h0, map_zero, lt_self_iff_false] at hp
private lemma sample_dvd (hx : ‖x‖ ≤ 1) (h : x ≠ 0) (f g : ℕ → ℕ) :
    ∀ᶠ j in L.U, sample L f x j ∣ sample L g x j := by
  rw [L.eventually_iff]
  refine Eventually.of_forall fun i => ?_
  let c (n : ℕ) := L.cp i (g n) x / L.cp i (f n) x
  have hc (n : ℕ) : c n ∈ (L.lab i).O := by
    refine (L.lab i).mem_O_of_alg ?_ ?_
    · unfold c
      rw [map_div₀, L.av_cp, L.av_cp]
      exact div_self_le_one _
    · unfold c
      rw [div_eq_mul_inv]
      exact (L.cp_alg ..).mul (L.cp_alg ..).inv
  filter_upwards [(L.lab i).eventually_mem_S_seq c hc,
    (L.lab i).eventually_mem_S_seq (fun n => L.cp i (f n) x) (fun n => L.cp_mem_O i (f n) hx)] with k hc hk
  refine ⟨(L.lab i).red k (c (LocalModel.prec k)), ?_⟩
  unfold sample red; dsimp
  rw [← LocalModel.red_mul _ hk hc]
  simp [c, mul_div_cancel₀ _ (cp_ne L h _ _)]
lemma val_associated_sec (hx : ‖x‖ ≤ 1) (h : x ≠ 0) :
    ∃ y, L.Val y (κ * (-Real.log ‖x‖)) ∧
      (∀ᶠ j in L.U, y j ∣ L.sec x j) ∧ (∀ᶠ j in L.U, L.sec x j ∣ y j) := by
  refine ⟨sample L (fun _ => 0) x, ?_, sample_dvd L hx h _ id, sample_dvd L hx h id _⟩
  refine ⟨fun i => L.cp i 0 x, Eventually.of_forall fun _ => ⟨L.cp_mem_O _ _ hx, cp_ne L h _ _⟩,
    Eventually.of_forall fun _ => rfl, ?_⟩
  apply (L.tendsto_bt.mul_const _).congr
  intro i
  rw [L.av_cp, Real.log_rpow (norm_pos_iff.mpr h), mul_assoc, mul_neg]
variable {L} [WindowLaws L]
variable {c : Cut} {a : ℝ} {f : ℝ → ℝ}
variable {n : ℕ} {Ω : World L.series}
lemma view_pull_witt_dvd (hf : Radial a f) {x y : ∀ j, L.R j}
    (h : ∀ᶠ j in L.U, x j ∣ y j) :
    (L.view c (W.shape (v.resPrime.val) n) a f).pull (up a) (fun j => .mulLeft (W.teich (y j))) ≤
      (L.view c (W.shape (v.resPrime.val) n) a f).pull (up a) (fun j => .mulLeft (W.teich (x j))) := by
  obtain ⟨z,hz⟩ : ∃ z : ∀ j, L.R j, ∀ᶠ j in L.U, y j = x j * z j := by
    choose! z hz using fun j (h : x j ∣ y j) => h
    exact ⟨z,h.mono hz⟩
  rw [Probe.le_iff]
  intro Ω u
  rw [World.has_pull, World.has_pull]
  rintro ⟨ht,hu⟩
  refine ⟨ht, (has_view_bilin_const hf (W.mul_op (v.resPrime.val) n) (fun j => W.teich (z j)) hu).congr ?_⟩
  filter_upwards [hz] with j hj
  funext ω
  change W.teich (z j) * (W.teich (x j) * u j ω) = W.teich (y j) * u j ω
  rw [hj, mul_comm (x j), map_mul, mul_assoc]
lemma view_pull_witt_sec (hf : Radial a f) (hx : ‖x‖ ≤ 1) (h : x ≠ 0) :
    (L.view c (W.shape (v.resPrime.val) n) a f).pull (up a) (fun j => .mulLeft (W.teich (L.sec x j))) =
      L.view c (W.shape (v.resPrime.val) n) a (fun r => max a (f r - (κ * (-Real.log ‖x‖)) / r)) := by
  obtain ⟨_,hv,h₁,h₂⟩ := val_associated_sec L hx h
  rw [le_antisymm (view_pull_witt_dvd hf h₁) (view_pull_witt_dvd hf h₂)]
  exact view_pull_scale hf hv
omit [WindowLaws L] in
private lemma pow_root (L : ScaledModel v κ) (n : ℕ) :
    ∃ y, L.Val y (κ * (Real.log (v.resPrime.val) / ((v.resPrime.val) : ℝ)^n)) ∧
      ∀ᶠ j in L.U, y j ^ ((v.resPrime.val) ^ n) ∣ ((v.resPrime.val) : L.R j) := by
  have hp := pow_pos v.resPrime.prop.pos n
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq ((v.resPrime.val) : ℂ_[(v.resPrime.val)]) hp
  have hx₀ : x ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne'] at hx
    exact (Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero) hx.symm
  have hx₁ : ‖x‖ ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg x) hp.ne', ← norm_pow, hx]
    exact (Local.norm_p_lt_one ..).le
  obtain ⟨y,hv,hd,_⟩ := val_associated_sec L hx₁ hx₀
  refine ⟨y, ?_, ?_⟩
  · have he := congrArg (fun x => Real.log ‖x‖) hx
    rw [norm_pow, Real.log_pow, Nat.cast_pow, Local.norm_p, Real.log_inv] at he
    have hp' : 0 < ((v.resPrime.val) : ℝ)^n := by exact_mod_cast hp
    rwa [show Real.log (v.resPrime.val) / ((v.resPrime.val) : ℝ)^n = -Real.log ‖x‖ from
      (div_eq_iff hp'.ne').mpr (by rw [neg_mul, mul_comm, he, neg_neg])]
  · filter_upwards [hd,L.sec_pow hx₁ ((v.resPrime.val)^n)] with j hd he
    rw [hx, sec_natCast] at he
    rw [he]
    exact pow_dvd_pow_of_dvd hd _
lemma has_view_witt_kernel (hf : Radial a f)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ κ * (Real.log (v.resPrime.val) / ((v.resPrime.val) : ℝ)^n))
    {z} (hz : Ω.Has (Probe.tap (up a) :
      Probe L.series c.I (fun j => W (v.resPrime.val) n (L.R j))) z)
    (hk : ∀ j ω, W.map (Red.mk (v.resPrime.val)) (z j ω) = 0) :
    Ω.Has (L.view c (W.shape (v.resPrime.val) n) a f) z := by
  obtain ⟨_,hv,hd⟩ := pow_root L n
  obtain ⟨ht,ha⟩ := World.has_tap.mp hz
  refine has_view_of_range hf hv he ht ha (hd.mono fun j hd ω => ?_)
  obtain ⟨y,hy⟩ := W.teich_dvd_of_reduction hd _ (hk j ω)
  exact ⟨y,hy.symm⟩
lemma has_view_scalar_kernel (hf : Radial a f)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ κ * (n * Real.log (v.resPrime.val)))
    {z} (hz : Ω.Has (Probe.tap (up a) : Probe L.series c.I L.R) z)
    (hk : ∀ j ω, Red.mk ((v.resPrime.val)^n) (z j ω) = 0) :
    Ω.Has (L.view c .id a f) z := by
  obtain ⟨ht,ha⟩ := World.has_tap.mp hz
  refine has_view_of_dvd hf (L.val_p.pow n) (by rwa [mul_left_comm]) ht ha
    (Eventually.of_forall fun j ω => ?_)
  simpa only [Nat.cast_pow] using Red.mk_eq_zero.mp (hk j ω)
end OAI.NumberTheory.Beal.ScaledModel
end
end
end

-- OAI.NumberTheory.Beal.Jets.Base
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter OAI.NumberTheory.ABC.Witt
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)
variable {k s : ℕ}
private lemma enough (hs : s ≤ b.shifts) :
    ((v.resPrime.val):ℝ)^s * b.energy ≤ b.n * Real.log (v.resPrime.val) := by
  obtain ⟨d,hd,h,_⟩ := b.enough
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (prime_gt _).le hs) b.pos.le).trans (h.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (log_prime_pos _).le))
include hκ
lemma high (hs : s ≤ b.shifts) :
    Project Z b (κ * (v.resPrime.val)^s) .id (Y := Q Z b) (fun _ => (Red.mk ((v.resPrime.val)^b.n)).toAddMonoidHom) := by
  have ha : 0 < κ * (v.resPrime.val)^s := mul_pos hκ (pow_pos (one_pos.trans (prime_gt _)) _)
  refine ⟨ha, fun _ => Red.surj _, ⟨Shape.mul, fun _ _ _ => map_mul (Red.mk _) ..⟩, ?_⟩
  intro I g W x hx hk
  rw [← Z.view_full]
  exact Z.has_view_scalar_kernel (radial_strip ha g)
    (energy_strip ha (fun _ => g.low)
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (enough b hs) hκ.le))
    (by rwa [up_zero]) hk
private lemma low_enough (hk : k ≤ b.n) :
    κ / (v.resPrime.val)^(2*b.n) * b.energy ≤ κ * (Real.log (v.resPrime.val) / (v.resPrime.val)^k) := by
  have he : b.energy ≤ b.n * Real.log (v.resPrime.val) := by simpa using enough b (Nat.zero_le _)
  have hn : (b.n:ℝ) ≤ ((v.resPrime.val):ℝ)^b.n := by
    exact_mod_cast (Nat.lt_pow_self v.resPrime.prop.one_lt).le
  have hp := prime_gt v.resPrime
  have hp' := one_pos.trans hp
  rw [div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hκ.le
  rw [div_le_div_iff₀ (by positivity) (by positivity), two_mul, pow_add]
  calc
    _ ≤ (((v.resPrime.val):ℝ)^b.n * Real.log (v.resPrime.val)) * (v.resPrime.val)^b.n := by
      have hp1 := hp.le
      have := log_prime_pos v.resPrime
      gcongr
      exact he.trans (by gcongr)
    _ = _ := by ring
lemma deep (hk : k ≤ b.n) :
    Project Z b (κ / (v.resPrime.val)^(2*b.n)) (W.shape (v.resPrime.val) k) (Y := T Z k)
      (fun _ => (W.map (Red.mk (v.resPrime.val))).toAddMonoidHom) := by
  have ha : 0 < κ / (v.resPrime.val)^(2*b.n) := div_pos hκ (pow_pos (one_pos.trans (prime_gt _)) _)
  refine ⟨ha, fun _ => W.map_surj _ (Red.surj _),
    ⟨W.mul_op (v.resPrime.val) k, fun _ _ _ => map_mul (W.map _) ..⟩, ?_⟩
  intro I g Ω x hx hz
  rw [← Z.view_full]
  exact Z.has_view_witt_kernel (radial_strip ha g)
    (energy_strip ha (fun _ => g.low) (low_enough hκ b hk))
    (by rwa [up_zero]) hz
abbrev base (I : Sector) (g : Strip b) : BProbe Z.series I (T Z b.n) :=
  (deep Z hκ b le_rfl).heights I g
variable {I : Sector} {Ω : World Z.series}
lemma has_late (hs : s ≤ b.shifts) (g : Strip b)
    {x} (hx : Ω.Has (base Z hκ b I g).raw x) :
    Ω.Has ((high Z hκ b hs).heights I g).raw (fun j ω => late Z b s j (x j ω)) := by
  obtain ⟨y,hy,rfl⟩ := (deep Z hκ b le_rfl).has.mp hx
  have hw : Window 0 (fun r => g (r / (κ / (v.resPrime.val)^(2*b.n)))) := by
    simpa only [div_eq_inv_mul] using
      g.win.dilate (inv_pos.mpr (deep Z hκ b le_rfl).pos)
  rw [← Z.view_full] at hy
  obtain ⟨z,hz,rfl⟩ := Z.has_trunc_lift hw.toRadial hw.logIntegrable hy
    (show b.n ≤ 2*b.n+s+1 by omega)
  refine (high Z hκ b hs).has.mpr
    ⟨fun j ω => W.ghost (z j ω), ?_, funext fun _ => funext fun _ => (W.late_trunc ..).symm⟩
  rw [← Z.view_full]
  apply Z.has_view_ghost (radial_strip (high Z hκ b hs).pos g)
  have hp := one_pos.trans (prime_gt v.resPrime)
  have e (r : ℝ) : ((v.resPrime.val):ℝ)^(2*b.n+s) * r / (κ * (v.resPrime.val)^s) = r / (κ / (v.resPrime.val)^(2*b.n)) := by
    rw [pow_add]
    field_simp
  simpa only [Nat.cast_pow, e]
lemma base_teich (I : Sector) {z : ℂ_[(v.resPrime.val)]} (hz : ‖z‖ ≤ 1) (hne : z ≠ 0)
    {f g : Strip b}
    (hg : ∀ r, 0 < r → g r = max 0 (f r - (v.resPrime.val)^(2*b.n) * (-Real.log ‖z‖) / r)) :
    (base Z hκ b I f).pull (fun j => .mulLeft (W.teich (Red.mk (v.resPrime.val) (Z.sec z j)))) =
      base Z hκ b I g := by
  let M := deep Z hκ b le_rfl
  apply (BProbe.pull_inj _ (Eventually.of_forall M.surj)).mp
  rw [BProbe.pull_pull]
  have e := BProbe.pull_pull (base Z hκ b I f)
    (fun _ => (W.map (Red.mk (v.resPrime.val))).toAddMonoidHom)
    (fun j => .mulLeft (W.teich (Z.sec z j)))
  refine ((BProbe.pull_congr _ ?_).trans e.symm).trans ?_
  · exact Eventually.of_forall fun j x => by simp
  apply BProbe.raw_injective
  rw [BProbe.raw_pull, M.pull, M.pull, ← Z.view_full]
  have hf := radial_strip M.pos f
  rw [← up_zero]
  refine (Z.view_pull_witt_sec hf hz hne).trans ?_
  rw [Z.view_full]
  apply Z.win_congr
    (hf.tilt (mul_nonneg hκ.le (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hz))))
    (radial_strip M.pos g)
  intro r hr
  rw [hg _ (div_pos hr M.pos)]
  congr 2
  have hp := one_pos.trans (prime_gt v.resPrime)
  field_simp
end OAI.NumberTheory.Beal.Jets.Build
end
end
end

-- OAI.NumberTheory.Beal.Jets.Tap
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter OAI.NumberTheory.ABC.Witt
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)
variable {k s : ℕ}
variable {I : Sector} {Ω : World Z.series}
variable {D : Band} {t : ℝ}
omit [Z.WindowLaws] in
private lemma small_int (i : Z.I) (z : ℤ) :
    (Z.lab i).av z < 1 ↔ (z : ZMod (v.resPrime.val)) = 0 := by
  rw [← map_intCast Z.emb, Z.av_emb, ← v.norm_embedding, map_intCast,
    ← map_intCast (algebraMap ℚ_[(v.resPrime.val)] (PadicAlgCl (v.resPrime.val))), norm_algebraMap',
    ← Real.one_rpow (Z.t i), Real.rpow_lt_rpow_iff (norm_nonneg _) zero_le_one (Z.t_pos i),
    Padic.norm_intCast_lt_one_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
private lemma digit (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    {a : ℝ} (ha : 0 < a)
    (x : Ω.Val (fun _ => ZMod (v.resPrime.val)))
    (hx : Ω.Has (Z.win I .id 0 (fun r => g (r/a))) (fun j ω => (x j ω).val)) :
    Ω.At (up t) x := by
  have hi := D.isBand.dilate (inv_pos.mpr ha)
  refine Z.at_of_win hi ⟨1, one_pos, (pow_one _).symm⟩
    ((D.covers (prime_gt _) hD.ge).dilate (inv_pos.mpr ha))
    (fun _ c => c.val) (Eventually.of_forall fun i => ⟨?_,?_,?_⟩) (I := I) ?_
  · exact fun _ => natCast_mem _ _
  · intro c
    simpa [ZMod.pow_card] using small_int Z i ((c.val:ℤ)^(v.resPrime.val) - c.val)
  · intro c d hne
    refine le_antisymm ((Z.lab i).av_le_one
      (sub_mem (natCast_mem _ _) (natCast_mem _ _))) (not_lt.mp ?_)
    simpa [hne, sub_eq_zero] using small_int Z i ((c.val:ℤ) - d.val)
  · rw [← Z.win_congr (radial_strip ha g) (hi.window_rise 0 t).toRadial
      (fun r hr => by rw [hg.2 _ (div_pos hr ha), div_eq_inv_mul]; rfl)]
    simpa only [ScaledModel.red, LocalModel.red_natCast]
private lemma cast_mod {R : Type} [CommRing R] {n : ℕ} (h : (n:R) = 0) (x : ℕ) :
    ((x % n : ℕ) : R) = x := by
  simpa [h] using congrArg (Nat.cast (R := R)) (Nat.mod_add_div x n)
omit [Z.WindowLaws] in
private lemma final_eq (k : ℕ) (j : Z.ι) (x : ℕ) :
    W.map (Red.mk (v.resPrime.val)) (W.final (x : Z.R j)) =
      ((v.resPrime.val) : T Z (k+1) j)^k * (x : T Z (k+1) j) := by
  rw [W.map_final, map_natCast, W.p_pow_final Red.cast_self, mul_comm]
  simpa using map_nsmul (W.final (p := v.resPrime.val) (n := k)) x (1 : Red (v.resPrime.val) (Z.R j))
include hκ
private lemma deep_trunc (hk : k+1 ≤ b.n) (g : Strip b)
    (x : Ω.Val (fun _ => ℕ))
    (hx : Ω.Has ((deep Z hκ b hk).heights I g).raw (fun j ω => (x j ω : T Z (k+1) j))) :
    Ω.Has ((deep Z hκ b (show k ≤ b.n by omega)).heights I g).raw
      (fun j ω => (x j ω : T Z k j)) := by
  obtain ⟨y,hy,he⟩ := Project.has _ |>.mp hx
  rw [← Z.view_full] at hy
  have hz := hy.mono
    (Z.view_pull_trunc_le (p := v.resPrime.val) (c := .full I) (radial_strip (deep Z hκ b hk).pos g) k.le_succ)
  have hz := (World.has_pull.mp hz).2
  rw [Z.view_full] at hz
  refine (Project.has _).mpr ⟨_,hz,funext fun j => funext fun ω => ?_⟩
  exact (congrArg (W.trunc k.le_succ) (congrFun (congrFun he j) ω)).trans (map_natCast ..)
private lemma deep_digit (hk : k+1 ≤ b.n)
    (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    {x : Ω.Val (fun _ => ZMod (v.resPrime.val))} (ht : Ω.Typed I x) (ha : Ω.At 0 x)
    (hx : Ω.Has ((deep Z hκ b hk).heights I g).raw
      (fun j ω => ((v.resPrime.val):T Z (k+1) j)^k * (x j ω).val)) :
    Ω.At (up t) x := by
  let M := deep Z hκ b hk
  let a : ℝ := κ / (v.resPrime.val)^(2*b.n)
  have hp := one_pos.trans (prime_gt v.resPrime)
  have hr := radial_strip M.pos g
  let y : Ω.Val Z.R := fun j ω => (x j ω).val
  have hy : Ω.Has (Probe.tap 0 : Probe Z.series I _) y :=
    World.has_tap.mpr ⟨ht.map (fun j z => (z.val : Z.R j)), ha.map (fun j z => (z.val : Z.R j))⟩
  refine digit Z b hD hg (a := (v.resPrime.val)^k*a) (mul_pos (pow_pos hp _) M.pos) (I := I) x ?_
  have e := Z.view_pull_final (p := v.resPrime.val) (c := .full I) (n := k) hr
  simp only [← div_eq_inv_mul, div_div, Z.view_full, up_zero] at e
  rw [← e, ← M.pull]
  exact World.has_pull.mpr ⟨hy,BProbe.has_pull.mpr
    ⟨BProbe.tap_map hy _, hx.congr
      (Eventually.of_forall fun j => funext fun ω => (final_eq Z k j _).symm)⟩⟩
private lemma deep_at (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    (x : Ω.Val (fun _ => ℕ)) (ht : Ω.Typed I x) (ha : Ω.At 0 x) (hk : k ≤ b.n)
    (hx : Ω.Has ((deep Z hκ b hk).heights I g).raw (fun j ω => (x j ω : T Z k j))) :
    Ω.At (up t) (fun j ω => x j ω % (v.resPrime.val)^k) := by
  induction k with
  | zero => simpa [Nat.mod_one] using Ω.at_const (up t) (fun _ => (0:ℕ))
  | succ k ih =>
    have hy := ih (by omega) (deep_trunc Z hκ b hk g x hx)
    let d (m : ℕ) : ZMod (v.resPrime.val) := ((m / (v.resPrime.val)^k : ℕ) : ZMod (v.resPrime.val))
    have he (m : ℕ) : m % (v.resPrime.val)^(k+1) = m % (v.resPrime.val)^k + (v.resPrime.val)^k * (d m).val := by
      rw [pow_succ, Nat.mod_mul]
      simp [d, ZMod.val_natCast]
    simp_rw [he]
    apply hy.map₂ _ (fun _ m z => m + (v.resPrime.val)^k * (z : ZMod (v.resPrime.val)).val)
    refine deep_digit Z hκ b hk hD hg (ht.map (fun _ => d)) (ha.map (fun _ => d)) ?_
    refine (hx.sub ((World.has_tap.mpr
      ⟨(ht.map (fun _ m => m % (v.resPrime.val)^k)).map _, hy.map (fun j m => (m:T Z (k+1) j))⟩).mono
      (((deep Z hκ b hk).tracks I).ceil hg.ceil))).congr ?_
    refine Eventually.of_forall fun j => funext fun ω => ?_
    have := cast_mod (t_cast Z (k+1) j) (x j ω)
    rw [he, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at this
    exact (sub_eq_iff_eq_add'.mpr this.symm)
lemma base_at (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    (f : ∀ j, ZMod ((v.resPrime.val)^b.n) →+* T Z b.n j) (x : Ω.Val (fun _ => ZMod ((v.resPrime.val)^b.n)))
    (ht : Ω.Typed I x) (ha : Ω.At 0 x)
    (hx : Ω.Has (base Z hκ b I g).raw (fun j ω => f j (x j ω))) :
    Ω.At (up t) x := by
  have hm (j) (z : ZMod ((v.resPrime.val)^b.n)) : f j z = z.val := by
    simpa using map_natCast (f j) z.val
  simp only [hm] at hx
  have h := deep_at Z hκ b hD hg _ (ht.map (fun _ => ZMod.val)) (ha.map _) le_rfl hx
  exact (h.map (fun _ m => (m : ZMod ((v.resPrime.val)^b.n)))).congr (Eventually.of_forall fun _ =>
    funext fun _ => by rw [Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val])
omit hκ in
private lemma cap_le_of_input {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {A B : ι → Type}
    [∀ i, Finite (A i)] [∀ i, AddCommGroup (A i)]
    [∀ i, Finite (B i)] [∀ i, AddCommGroup (B i)]
    {P : BProbe L I A} {F : BProbe L I B} (f : ∀ i, A i → B i)
    (h : ∀ (W : World L) (x : W.Val A), W.Typed I x → W.At 0 x →
      W.Has F.raw (fun i ω => f i (x i ω)) → W.Has P.raw x) :
    P.cap ≤ F.cap := by
  have ht : ∀ᶠ i in u, (Env.atom I (A i)).Typed I (f i) :=
    Eventually.of_forall fun _ => Env.typed_atom
  have hm : (P.raw.read (fun _ => id) : Read L (fun i => Env.atom I (A i))) ≤
      F.raw.read f := by
    refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_read ht, World.sees_read (Eventually.of_forall fun _ => Env.typed_atom)]
    exact fun ⟨hx,hf⟩ => ⟨hx,h W x (World.assigns_atom.mp hx).1 (World.assigns_atom.mp hx).2 hf⟩
  have hc := (Read.cost_mono hm).trans (F.raw.read_ub_bot ht).cost
  rw [Probe.cost_read_id, Probe.defect_of_ge P.floor, Probe.defect_of_ge F.floor,
    Probe.len_tap_zero, sub_zero, Probe.len_tap_zero, sub_zero, Read.cost_bot, zero_add] at hc
  rwa [← BProbe.scale_le u I, BProbe.scale_cap, BProbe.scale_cap]
lemma le_cap_high (hs : s ≤ b.shifts) (I : Sector)
    (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    (f : ∀ j, X Z b j →+* Q Z b j) :
    g.area ≤ (((high Z hκ b hs).heights I g).pull (fun j => (f j).toAddMonoidHom)).cap := by
  have he : (BProbe.tap t : BProbe Z.series I (fun _ => ZMod (v.resPrime.val))).cap = g.area := by
    rw [BProbe.cap_tap hg.1, hg.area, hD.len, Nat.card_eq_fintype_card, ZMod.card, mul_comm]
  rw [← he]
  refine cap_le_of_input (fun j z => (z.val : X Z b j)) (fun W x ht ha hx => ?_)
  let H := high Z hκ b hs
  rw [BProbe.raw_tap hg.1, World.has_tap]
  refine ⟨ht, digit Z b hD hg H.pos (I := I) x ?_⟩
  rw [← H.pull, BProbe.has_pull]
  refine ⟨World.has_tap.mpr ⟨ht.map (fun j z => (z.val : Z.R j)),
    ha.map (fun j z => (z.val : Z.R j))⟩, ?_⟩
  exact (BProbe.has_pull.mp hx).2.congr (Eventually.of_forall fun j => funext fun ω =>
    (map_natCast (f j) _).trans (map_natCast (Red.mk _) _).symm)
end OAI.NumberTheory.Beal.Jets.Build
end
end
end

-- OAI.NumberTheory.Beal.Jets.WittGerm
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.ABC.Witt Filter
variable {ι : Type}
variable (u : Filter ι) (X : ι → Type) [∀ i, CommRing (X i)]
private def germIdeal : Ideal (∀ i, X i) := {
  carrier := {x | ∀ᶠ i in u, x i = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl, add_mem' := by
    intro x y hx hy
    exact (hx.and hy).mono fun i hi => by simp [hi]
  smul_mem' := by
    intro c x hx
    exact hx.mono fun i hi => by simp [hi] }
def GermRing : Type :=
  (∀ i, X i) ⧸ germIdeal u X
deriving CommRing
namespace GermRing
variable {X}
def mk : (∀ i, X i) →+* GermRing u X := Ideal.Quotient.mk _
lemma surj : Function.Surjective (mk u (X := X)) :=
  Ideal.Quotient.mk_surjective
variable {u}
lemma eq_zero {x : ∀ i, X i} :
    mk u x = 0 ↔ ∀ᶠ i in u, x i = 0 :=
  Ideal.Quotient.eq_zero_iff_mem
lemma eq {x y : ∀ i, X i} :
    mk u x = mk u y ↔ ∀ᶠ i in u, x i = y i := by
  rw [← sub_eq_zero, ← map_sub, eq_zero]
  simp [sub_eq_zero]
lemma cast_zero {n : ℕ} (h : ∀ i, (n : X i) = 0) :
    (n : GermRing u X) = 0 := by
  rw [← map_natCast (mk u), eq_zero]
  simpa only [Pi.natCast_apply] using Eventually.of_forall h
variable {Y : ι → Type} [∀ i, CommRing (Y i)]
def map (f : ∀ i, X i →+* Y i) : GermRing u X →+* GermRing u Y :=
  Ideal.Quotient.lift _ ((mk u).comp (RingHom.pi fun i => (f i).comp (Pi.evalRingHom X i)))
    (fun _ hx => eq_zero.mpr (hx.mono fun i hi => (congrArg (f i) hi).trans (map_zero _)))
@[simp] lemma map_mk (f : ∀ i, X i →+* Y i) (x : ∀ i, X i) :
    map f (mk u x) = mk u (fun i => f i (x i)) := by
  rw [map]
  exact Ideal.Quotient.lift_mk ..
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
private def rawW : W p n (∀ i, X i) →+* GermRing u (fun i => W p n (X i)) :=
  (mk u).comp (RingHom.pi fun i => W.map (Pi.evalRingHom X i))
private def descW : W p n (GermRing u X) →+* GermRing u (fun i => W p n (X i)) :=
  RingHom.liftOfSurjective (W.map (p := p) (s := n) (mk (X := X) u))
    (W.map_surj (p := p) (n := n) (mk (X := X) u) (surj u (X := X))) ⟨rawW, by
    intro x hx
    rw [RingHom.mem_ker] at hx ⊢
    have h : ∀ᶠ i in u, ∀ j, x.slot j i = 0 := by
      refine eventually_all.mpr fun j => eq_zero.mp ?_
      rw [← W.slot_map, hx, W.slot_zero]
    exact eq_zero.mpr (h.mono fun i hi => W.ext fun j => (hi j).trans (W.slot_zero _).symm)⟩
private lemma descW_map (x : W p n (∀ i, X i)) :
    descW (W.map (mk u) x) = rawW x :=
  RingHom.liftOfSurjective_comp_apply ..
def witt : WittVector p (GermRing u X) →+* GermRing u (fun i => W p n (X i)) :=
  descW.comp W.ofFull
lemma witt_teich (x : ∀ i, X i) :
    witt (n := n) (WittVector.teichmuller p (mk u x)) =
      mk u (fun i => W.teich (x i)) := by
  change descW (W.teich (mk u x)) = _
  rw [← W.map_teich, descW_map, rawW]
  simp only [RingHom.comp_apply]
  refine congrArg (mk u) (funext fun i => W.map_teich (Pi.evalRingHom X i) x)
end GermRing
end OAI.NumberTheory.Beal.Jets
end
end
end
