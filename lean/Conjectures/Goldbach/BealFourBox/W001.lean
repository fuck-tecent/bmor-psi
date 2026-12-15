import Mathlib
import Conjectures.Goldbach.BealFourBox.A000
import Conjectures.Goldbach.BealFourBox.B000
import Conjectures.Goldbach.BealFourBox.B003
import Conjectures.Goldbach.BealFourBox.B006
import Conjectures.Goldbach.BealFourBox.L003
import Conjectures.Goldbach.BealFourBox.L004
import Conjectures.Goldbach.BealFourBox.R000
import Conjectures.Goldbach.BealFourBox.W000

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.SectorTap.Definitions
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter NumberField
open OAI.SetTheory (not_countableInterFilter_iff_exists_tendsto_atTop)
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {K : Type} [Field K]
structure World.HasTapMod (W : World L) (c : Cut) (d : ℝ) (m : ℕ)
    (x : W.Val (fun _ => 𝓞 K)) : Prop where
  typed : W.Typed c.I x
  floor : W.At 0 x
  send {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (φ : ∀ i, 𝓞 K →+ G i) (h : ∀ i z, φ i (m • z) = 0) :
    W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => φ i (x i w))
namespace SectorTap
def seq (u : Ultrafilter ι) (i : ι) : ℕ := by
  classical
  exact if h : ¬ CountableInterFilter u.toFilter then
    ((not_countableInterFilter_iff_exists_tendsto_atTop u).mp h).choose i + 1
  else 1
instance (i : ι) : NeZero (seq u i) := by
  constructor
  unfold seq
  split <;> simp
theorem seq_tendsto [Fact (¬ CountableInterFilter u.toFilter)] : Tendsto (seq u) u atTop := by
  have h : ¬ CountableInterFilter u.toFilter := Fact.out
  have hf := (not_countableInterFilter_iff_exists_tendsto_atTop u).mp h
  refine tendsto_atTop_mono ?_ hf.choose_spec
  intro i
  simp [seq, h]
end SectorTap
namespace Read
variable [NumberField K]
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
def tapMod (c : Cut) (d : ℝ) (m : ℕ) (x : X → 𝓞 K) : Read L (fun _ => A) :=
  if h : m = 0 then
    (Probe.mask (I := c.I) c.J 0 (up d)).read (fun i y => modO (SectorTap.seq u i) (x y))
  else
    letI : NeZero m := ⟨h⟩
    (Probe.mask (I := c.I) c.J 0 (up d)).read (fun _ y => modO m (x y))
theorem tapMod_ne_zero (c : Cut) (d : ℝ) (m : ℕ) [NeZero m] (x : X → 𝓞 K) :
    (tapMod c d m x : Read L (fun _ => A)) =
      (Probe.mask (I := c.I) c.J 0 (up d)).read (fun _ y => modO m (x y)) := by
  rw [tapMod, dite_eq_right (NeZero.ne m)]
theorem tapMod_exact (c : Cut) (d : ℝ) (x : X → 𝓞 K) :
    (tapMod c d 0 x : Read L (fun _ => A)) =
      (Probe.mask (I := c.I) c.J 0 (up d)).read (fun i y => modO (SectorTap.seq u i) (x y)) := by
  rw [tapMod, dite_eq_left rfl]
end Read
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

-- OAI.NumberTheory.Beal.WindowPrice.Read
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
namespace WindowPrice
variable {X : Type} {A : Env X}
def Win.slope (w : Win K A) (v : FinPlace K) (κ : ℝ) : ℝ :=
  κ * (- Real.log (v.abv w.d))
@[simp] theorem Win.slope_zero (w : Win K A) : w.slope v 0 = 0 := by simp [slope]
@[simp] theorem Win.slope_one {w : Win K A} (h : w.d = 1) : w.slope v κ = 0 := by
  simp [slope, h]
variable [Finite X] [Nonempty X]
def Tap.read (t : Tap K A) (h : ℝ) : Read L.series (fun _ => A) :=
  .tapMod t.cut h t.m t.x
def Win.read (w : Win K A) (D : Band) (h s : ℝ) : Read L.series (fun _ => A) :=
  (L.view w.cut Shape.id 0 (D.lid 0 h s)).read (fun j x => L.glob j (w.x x))
@[simp] def Cmd.read : Cmd K A → ℝ → Read L.series (fun _ => A)
  | .tap t, h => t.read L h
  | .win w D, h => w.read L D h (w.slope v κ)
def Test.read (t : Test K A) : Read L.series (fun _ => A) :=
  (t.map (fun ch => ch.1.read L ch.2)).sup
namespace Test
@[simp] theorem read_zero : read L (0 : Test K A) = ⊥ := by simp [read]
@[simp] theorem read_add (t t' : Test K A) : read L (t+t') = t.read L ⊔ t'.read L := by
  simp [read, Multiset.sup_add]
@[simp] theorem read_run (c : Cmd K A) (h : ℝ) : (run c h).read L = c.read L h := by
  simp [read, run]
theorem read_tap (t : Tap K A) (h : ℝ) : (tap t h).read L = t.read L h := by simp
theorem read_win (w : Win K A) (D : Band) (h : ℝ) :
    (win w D h).read L = w.read L D h (w.slope v κ) := by simp
@[simp] theorem read_sum {ι : Type*} (s : Finset ι) (t : ι → Test K A) :
    read L (∑ i ∈ s, t i) = s.sup (fun i => (t i).read L) := by
  classical
  induction s using Finset.induction_on <;> simp_all
end Test
end WindowPrice
def ScaledModel.testPrice : WindowPrice.TestPrice K where
  cost t := Asymptotic.st (t.read L).cost
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.WindowPrice (price system)
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone OAI.NumberTheory.Transcendence.Arith
abbrev TestPrice.At {K : Type} [Field K] [NumberField K] (b : TestPrice K)
    (v : FinPlace K) (κ : ℝ) : Prop :=
  b.Transfer (fun L : ScaledModel v κ => L.testPrice)
structure GHZSystem (K : Type) [Field K] [NumberField K] where
  C : TestPrice K
  W (v : FinPlace K) (κ : ℝ) : TestPrice K
  v₀ : FinPlace K
  C_transfer' : C.Transfer
    (fun L : {L : ScaledModel v₀ 0 // L.testPrice.SameTaps C} => L.val.testPrice)
  W_transfer (v : FinPlace K) {κ} (h : 0 < κ) : (W v κ).At v κ
  C_scale {X : Type} [Finite X] [Nonempty X] {A : Env X} {g : ℝ}
      (hg : 0 < g) (t : Test K A) :
    C.cost (t.scale g) = g * C.cost t
  dom {X : Type} [Finite X] [Nonempty X] {A : Env X} (v : FinPlace K)
      {κ} (h : 0 < κ) {t : Test K A} (ht : t.Pure) :
    (W v κ).cost t ≤ C.cost t
  pf {X : Type} [Finite X] [Nonempty X] {A : Env X} {κ} (h : 0 < κ)
      {s : Finset (FinPlace K)} {t : Test K A} (ht : t.Covered s) :
    ∑ v ∈ s, v.place.weight * (C.cost t - (W v κ).cost t) ≤
      C.cost (t.discount κ) - C.cost t + κ * t.fee
variable {K : Type} [Field K] [NumberField K] {κ : ℝ}
end OAI.NumberTheory.Beal.WindowPrice
namespace OAI.NumberTheory.Beal
open WindowPrice OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {κ : ℝ}
theorem ScaledModel.testPrice_at {v : FinPlace K} (L : ScaledModel v κ) : L.testPrice.At v κ :=
  TestPrice.transfer_of_eq L rfl
end OAI.NumberTheory.Beal
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {κ : ℝ}
theorem TestPrice.At.nonneg {b : TestPrice K} {v : FinPlace K} (h : b.At v κ) : 0 ≤ κ := by
  obtain ⟨L⟩ := h.nonempty
  exact L.nonneg
namespace GHZSystem
variable (P : GHZSystem K) {X : Type} [Finite X] [Nonempty X] {A : Env X} {t : Test K A}
theorem C_transfer : P.C.At P.v₀ 0 :=
  P.C_transfer'.reindex Subtype.val (fun _ => rfl)
theorem pf_pure (h : 0 < κ) (s : Finset (FinPlace K)) (ht : t.Pure) :
    ∑ v ∈ s, v.place.weight * (P.C.cost t - (P.W v κ).cost t) ≤ κ * t.fee := by
  simpa [ht.discount] using P.pf h (ht.covered s)
theorem pf_single (v : FinPlace K) (h : 0 < κ) (ht : t.Pure) :
    P.C.cost t - (P.W v κ).cost t ≤ κ * (t.fee / v.place.weight) := by
  rw [← mul_div_assoc, le_div_iff₀' v.place.weight_pos]
  simpa using P.pf_pure h {v} ht
theorem taps (v : FinPlace K) (h : 0 < κ) (ht : t.Taps) :
    (P.W v κ).cost t = P.C.cost t := by
  refine le_antisymm (P.dom v h ht.pure) ?_
  simpa [ht.fee] using P.pf_single v h ht.pure
end GHZSystem
end OAI.NumberTheory.Beal.WindowPrice
end
end
end

-- OAI.NumberTheory.Beal.SectorTap.Basic
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.World
open Cone Filter NumberField
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {K : Type} [Field K]
variable {c : Cut} {d e : ℝ} {m n : ℕ}
variable {x y : W.Val (fun _ => 𝓞 K)}
theorem hasTapMod_const (W : World L) (c : Cut) (d : ℝ) (m : ℕ) (x : ι → 𝓞 K) :
    W.HasTapMod c d m (fun i _ => x i) where
  typed := typed_const ..
  floor := at_const ..
  send _ _ := has_const ..
@[simp] theorem hasTapMod_zero : W.HasTapMod c d m (0 : W.Val (fun _ => 𝓞 K)) :=
  hasTapMod_const _ _ _ _ 0
theorem HasTapMod.congr (hx : W.HasTapMod c d m x) (h : ∀ᶠ i in u, x i = y i) :
    W.HasTapMod c d m y where
  typed := hx.typed.congr h
  floor := hx.floor.congr h
  send φ hφ := (hx.send φ hφ).congr <| h.mono fun _ hi => by simp [hi]
theorem HasTapMod.mono (hx : W.HasTapMod c d m x) (h : e ≤ d) :
    W.HasTapMod c e m x where
  typed := hx.typed
  floor := hx.floor
  send φ hφ := (hx.send φ hφ).mono <| Probe.mask_mono c.le (by simp [h])
theorem HasTapMod.dvd (hx : W.HasTapMod c d m x) (h : n ∣ m) :
    W.HasTapMod c d n x where
  typed := hx.typed
  floor := hx.floor
  send φ hφ := hx.send φ <| by
    obtain ⟨k, rfl⟩ := h
    intro i z
    rw [mul_smul, hφ]
theorem HasTapMod.send_exact {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (hx : W.HasTapMod c d 0 x) (φ : ∀ i, 𝓞 K →+ G i) :
    W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => φ i (x i w)) :=
  hx.send φ (by simp)
theorem HasTapMod.add (hx : W.HasTapMod c d m x) (hy : W.HasTapMod c d m y) :
    W.HasTapMod c d m (x + y) where
  typed := hx.typed.add hy.typed
  floor := hx.floor.add hy.floor
  send φ hφ := by
    simp only [Pi.add_apply, map_add]
    exact (hx.send φ hφ).add (hy.send φ hφ)
theorem HasTapMod.map {K' : Type} [Field K']
    (hx : W.HasTapMod c d m x) (f : ι → (𝓞 K →+ 𝓞 K')) :
    W.HasTapMod c d m (fun i w => f i (x i w)) where
  typed := hx.typed.map _
  floor := hx.floor.map _
  send φ hφ := hx.send (fun i => (φ i).comp (f i)) (by
    intro i z
    rw [AddMonoidHom.comp_apply, map_nsmul, hφ])
theorem HasTapMod.neg (hx : W.HasTapMod c d m x) :
    W.HasTapMod c d m (-x) :=
  hx.map fun _ => -AddMonoidHom.id _
theorem HasTapMod.sub (hx : W.HasTapMod c d m x) (hy : W.HasTapMod c d m y) :
    W.HasTapMod c d m (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg
theorem HasTapMod.mul_left (hx : W.HasTapMod c d m x) (a : 𝓞 K) :
    W.HasTapMod c d m (fun i w => a * x i w) :=
  hx.map fun _ => AddMonoidHom.mulLeft a
theorem HasTapMod.mul_right (hx : W.HasTapMod c d m x) (a : 𝓞 K) :
    W.HasTapMod c d m (fun i w => x i w * a) :=
  hx.map fun _ => AddMonoidHom.mulRight a
theorem hasTapMod_sum {κ : Type*} {x : κ → W.Val (fun _ => 𝓞 K)} {s : Finset κ}
    (h : ∀ j ∈ s, W.HasTapMod c d m (x j)) :
    W.HasTapMod c d m (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj hs =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add <| hs (fun k hk => h k (by simp [hk]))
theorem hasTapMod_pointwise_sum {κ : Type*} {x : κ → W.Val (fun _ => 𝓞 K)} {s : Finset κ}
    (h : ∀ j ∈ s, W.HasTapMod c d m (x j)) :
    W.HasTapMod c d m (fun i w => ∑ j ∈ s, x j i w) := by
  simpa only [← Finset.sum_apply] using hasTapMod_sum h
theorem has_mask_of_ker_le
    {X G H : ι → Type} [∀ i, AddGroup (X i)]
    [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    [∀ i, Finite (H i)] [∀ i, AddCommGroup (H i)]
    {I J : Sector} (hle : J ≤ I) {a b : Plane} {x : W.Val X}
    (p : ∀ i, X i →+ G i) (q : ∀ i, X i →+ H i)
    (h : ∀ i z, p i z = 0 → q i z = 0)
    (hp : W.Has (Probe.mask (I := I) J a b) (fun i w => p i (x i w))) :
    W.Has (Probe.mask (I := I) J a b) (fun i w => q i (x i w)) := by
  have hr : W.Has (Probe.mask (I := I) J a b) (fun i w => (p i).rangeRestrict (x i w)) :=
    has_mask_of_injective hle (fun i => (p i).range.subtype)
      (.of_forall fun _ => Subtype.val_injective) hp
  let f (i : ι) : (p i).range →+ H i :=
    (p i).rangeRestrict.liftOfSurjective (p i).rangeRestrict_surjective
      ⟨q i, fun z hz => h i z <| congrArg Subtype.val hz⟩
  refine (hr.mask_map hle f).congr <| .of_forall fun i => funext fun _ => ?_
  exact AddMonoidHom.liftOfRightInverse_comp_apply ..
theorem HasTapMod.of_mul [NumberField K] {a : 𝓞 K}
    (hx : W.HasTapMod c d 0 (fun i w => a * x i w)) (ha : a ≠ 0) :
    W.HasTapMod c d 0 x where
  typed := hx.typed.of_factors <| .of_forall fun _ _ _ => mul_left_cancel₀ ha
  floor := hx.floor.of_factors <| .of_forall fun _ _ _ => mul_left_cancel₀ ha
  send {G} _ _ φ _ := by
    let p (i : ι) := Ideal.span {a * Nat.card (G i)}
    have (i : ι) : Finite (𝓞 K ⧸ p i) :=
      Ideal.finiteQuotientOfFreeOfNeBot _ (by simp [p, ha, Nat.card_pos.ne'])
    let q (i : ι) := (Ideal.Quotient.mk (p i)).toAddMonoidHom
    refine has_mask_of_ker_le c.le
      (fun i => (q i).comp (AddMonoidHom.mulLeft a)) φ ?_ (hx.send_exact q)
    intro i z hz
    have : a * Nat.card (G i) ∣ a * z :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    obtain ⟨t, rfl⟩ := (mul_dvd_mul_iff_left ha).mp this
    rw [← nsmul_eq_mul, map_nsmul, card_nsmul_eq_zero']
section
variable [NumberField K] [NeZero m]
theorem HasTapMod.send_mod (hx : W.HasTapMod c d m x) :
    W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => modO m (x i w)) :=
  hx.send (fun _ => (modO m).toAddMonoidHom) (by simp)
theorem hasTapMod_iff_mod (ht : W.Typed c.I x) (hf : W.At 0 x) :
    W.HasTapMod c d m x ↔
      W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => modO m (x i w)) := by
  refine ⟨HasTapMod.send_mod, fun h => ⟨ht, hf, fun φ hφ =>
    has_mask_of_ker_le c.le (fun _ => (modO m).toAddMonoidHom) φ ?_ h⟩⟩
  intro i z hz
  obtain ⟨t, rfl⟩ := modO_eq_zero.mp hz
  rw [← nsmul_eq_mul, hφ]
end
theorem hasTapMod_of_at (ht : W.Typed c.I x) (hf : W.At 0 x)
    {a : Plane} (ha : W.At a x) (hd : ∀ r ∈ c.J, d ≤ temp r a) :
    W.HasTapMod c d m x where
  typed := ht
  floor := hf
  send φ _ := by
    have htx := ht.map fun i => φ i
    refine (has_sup.mpr ⟨has_tap.mpr ⟨htx, hf.map _⟩,
      has_tap.mpr ⟨htx, ha.map _⟩⟩).mono ?_
    rw [Probe.mask, Probe.focus_le_iff c.le le_sup_left, Probe.res_sup _ _ c.le,
      Probe.res_tap a c.le]
    exact le_sup_of_le_right (Probe.tap_mono (by simpa))
theorem hasTapMod_of_nonpos (ht : W.Typed c.I x) (hf : W.At 0 x) (hd : d ≤ 0) :
    W.HasTapMod c d m x :=
  hasTapMod_of_at ht hf hf (by simp [hd])
theorem at_of_mask
    {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x : W.Val G} {I J : Sector} {a b : Plane}
    (h : J ≤ I) (ht : W.Typed J x)
    (hx : W.Has (Probe.mask (I := I) J a b) x) :
    W.At b x := by
  have hr := (has_res h).mpr ⟨ht, hx⟩
  rw [Probe.res_mask _ _ h] at hr
  exact (has_tap.mp hr).2
theorem HasTapMod.at_mod [NumberField K] [NeZero m]
    (hx : W.HasTapMod c d m x) (ht : W.Typed c.J x) :
    W.At (up d) (fun i w => modO m (x i w)) :=
  at_of_mask c.le (ht.map _) hx.send_mod
theorem Has.change_focus
    {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x : W.Val G} {I J : Sector} {a b : Plane} {P : Probe L J G}
    (hx : W.Has (P.focus I a) x) (h : J ≤ I) (hb : W.At b x) :
    W.Has (P.focus I b) x := by
  refine (has_sup.mpr ⟨hx, has_tap.mpr ⟨hx.typed, hb⟩⟩).mono ?_
  rw [Probe.focus_le_iff h le_sup_right, Probe.res_sup _ _ h, Probe.res_focus _ _ h]
  exact le_sup_left
theorem HasTapMod.shift {t : ℝ}
    (hx : W.HasTapMod c d m x) (hf : W.At (-up t) x) :
    (W.shift (up t)).HasTapMod c (d+t) m x where
  typed := shift_typed.mpr hx.typed
  floor := shift_at.mpr (by simpa)
  send φ hφ := by
    have h := (has_shift (a := up t)).mpr (hx.send φ hφ)
    rw [Probe.shift_mask _ _ _ c.le] at h
    rw [up_add]
    exact h.change_focus c.le (shift_at.mpr (by simpa using hf.map fun i => φ i))
theorem shift_hasTapMod {t : ℝ} (ht : 0 ≤ t) :
    (W.shift (-up t)).HasTapMod c d m x ↔
      W.At (up t) x ∧ W.HasTapMod c (d+t) m x := by
  constructor
  · intro h
    refine ⟨by simpa [shift_at] using h.floor, ?_⟩
    have h2 := h.shift (t := t) (h.floor.cool (by simp [ht]))
    rwa [shift_shift, neg_add_cancel, shift_zero] at h2
  · rintro ⟨hf, h⟩
    have h2 := h.shift (t := -t) (by simpa [up_neg])
    rwa [up_neg, add_neg_cancel_right] at h2
theorem HasTapMod.subtest (hx : W.HasTapMod c d m x) {J : Sector} (hJ : J ≤ c.J) :
    W.HasTapMod ⟨c.I, J, hJ.trans c.le⟩ d m x where
  typed := hx.typed
  floor := hx.floor
  send φ hφ := by
    change W.Has (Probe.mask (I := c.I) J 0 (up d)) _
    have h := hx.send φ hφ
    refine (has_sup.mpr ⟨h, has_tap.mpr ⟨h.typed, hx.floor.map _⟩⟩).mono ?_
    rw [Probe.mask, Probe.focus_le_iff (hJ.trans c.le) le_sup_right,
      Probe.res_sup _ _ (hJ.trans c.le)]
    refine le_sup_of_le_left ?_
    rw [← Probe.res_res _ c.le hJ, Probe.res_mask _ _ c.le, Probe.res_tap _ hJ]
private theorem hasTapMod_widen_iff {I : Sector}
    (h : c.I ≤ I) (ht : W.Typed c.I x) :
    W.HasTapMod ⟨I, c.J, c.le.trans h⟩ d m x ↔ W.HasTapMod c d m x := by
  constructor
  · intro hx
    refine ⟨ht, hx.floor, fun φ hφ => ?_⟩
    rw [Probe.mask, ← Probe.res_focus_mid _ _ h c.le, has_res h]
    exact ⟨ht.map _, hx.send φ hφ⟩
  · intro hx
    refine ⟨ht.mono h, hx.floor, fun φ hφ => ?_⟩
    refine ((has_res h).mp ?_).2
    change W.Has ((Probe.mask (I := I) c.J 0 (up d)).res c.I) _
    rw [Probe.mask, Probe.res_focus_mid _ _ h c.le]
    exact hx.send φ hφ
theorem HasTapMod.change (hx : W.HasTapMod c d m x)
    {c' : Cut} (ht : W.Typed c'.I x) (hJ : c'.J ≤ c.J) :
    W.HasTapMod c' d m x := by
  rw [← hasTapMod_widen_iff (I := c.I ⊔ c'.I) le_sup_right ht]
  exact (hasTapMod_widen_iff le_sup_left (hx.subtest hJ).typed).mpr (hx.subtest hJ)
section
variable [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {z : W.Val (fun _ => X)} {f : X → 𝓞 K}
theorem sees_tapMod_ne_zero [NeZero m] (hf : A.Typed c.I f) :
    W.Sees (Read.tapMod (A := A) c d m f) z ↔
      W.Assigns (fun _ => A) z ∧ W.HasTapMod c d m (fun i w => f (z i w)) := by
  rw [Read.tapMod_ne_zero, sees_read (by exact .of_forall fun _ => hf.post _)]
  refine and_congr_right fun hz => ?_
  rw [hasTapMod_iff_mod (hz.typed (.of_forall fun _ => hf)) (hz.zero.map _)]
theorem sees_tapMod_of (hf : A.Typed c.I f)
    (hz : W.Assigns (fun _ => A) z) (h : W.HasTapMod c d m (fun i w => f (z i w))) :
    W.Sees (Read.tapMod (A := A) c d m f) z := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Read.tapMod_exact, sees_read (by exact .of_forall fun _ => hf.post _)]
    exact ⟨hz, h.send_exact fun i => (modO (SectorTap.seq u i)).toAddMonoidHom⟩
  · have : NeZero m := ⟨hm⟩
    exact (sees_tapMod_ne_zero hf).mpr ⟨hz, h⟩
end
end OAI.NumberTheory.Beal.ProbeCalculus.World
end
end
end

-- OAI.NumberTheory.Beal.SectorTap.Extension
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
open Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {A : Env X} {B : Env Y}
structure Extension (A : Env X) (f : Y → X)
    (e : Read L (fun _ => B)) (δ : ℝ) : Prop where
  loc : B.Local A f
  ub {r s : Read L (fun _ => A)} {d : Asymptotic u} :
    (r.comap (fun _ => f)).UB (s.comap (fun _ => f) ⊔ e) d →
    r.UB s (d + Asymptotic.const u δ)
  bound {r s : Read L (fun _ => A)} {d : Asymptotic u} :
    (r.comap (fun _ => f)).Bound (s.comap (fun _ => f) ⊔ e) d →
    r.Bound s (d + Asymptotic.const u δ)
namespace Extension
variable {f : Y → X} {e : Read L (fun _ => B)} {δ : ℝ}
variable {W : World L} {y : W.Val (fun _ => Y)}
theorem loc_ev (h : Extension A f e δ) : ∀ᶠ _ in (u : Filter ι), B.Local A f :=
  .of_forall fun _ => h.loc
theorem sees (h : Extension A f e δ)
    {r : Read L (fun _ => A)} :
    W.Sees (r.comap (B := fun _ => B) (fun _ => f)) y ↔
      W.Assigns (fun _ => B) y ∧ W.Sees r (fun i w => f (y i w)) :=
  World.sees_comap (.of_forall fun _ => h.loc)
theorem sees_sup (h : Extension A f e δ)
    {r : Read L (fun _ => A)} :
    W.Sees (r.comap (fun _ => f) ⊔ e) y ↔
      W.Sees r (fun i w => f (y i w)) ∧ W.Sees e y := by
  rw [World.sees_sup, h.sees]
  exact ⟨fun ⟨⟨_,a⟩,b⟩ => ⟨a,b⟩, fun ⟨a,b⟩ => ⟨⟨b.assigns,a⟩,b⟩⟩
theorem ub_of_le (h : Extension A f e δ)
    {r s : Read L (fun _ => A)}
    (hle : ∀ (W : World L) (y : W.Val (fun _ => Y)), W.Sees e y →
      W.Sees s (fun i w => f (y i w)) → W.Sees r (fun i w => f (y i w))) :
    r.UB s (Asymptotic.const u δ) := by
  rw [← zero_add (Asymptotic.const _ _)]
  refine h.ub <| Read.ub_zero <| Read.le_iff.mpr fun W y => ?_
  rw [h.sees_sup, h.sees]
  exact fun ⟨hs,he⟩ => ⟨he.assigns, hle W y he hs⟩
theorem comp [Finite Z] [Nonempty Z] {C : Env Z} {g : Z → Y}
    {e' : Read L (fun _ => C)} {δ' : ℝ}
    (h : Extension A f e δ) (k : Extension B g e' δ') :
    Extension A (fun z => f (g z)) (e.comap (fun _ => g) ⊔ e') (δ' + δ) where
  loc := h.loc.comp k.loc
  ub {r s d} hyp := by
    rw [map_add, ← add_assoc]
    refine h.ub <| k.ub ?_
    rwa [Read.comap_sup k.loc_ev, Read.comap_comap h.loc_ev k.loc_ev,
      Read.comap_comap h.loc_ev k.loc_ev, sup_assoc]
  bound {r s d} hyp := by
    rw [map_add, ← add_assoc]
    refine h.bound <| k.bound ?_
    rwa [Read.comap_sup k.loc_ev, Read.comap_comap h.loc_ev k.loc_ev,
      Read.comap_comap h.loc_ev k.loc_ev, sup_assoc]
theorem fresh_tap (L : Series u) (J : Sector) (p : Plane) {I : Sector}
    (g : X × Y → Z) (hg : (A.prod (Env.atom J Y)).Typed I g)
    (hr : ∀ x, Function.Injective (fun y => g (x,y)))
    (hδ : I.width (fun r => max (temp r p) 0) * Real.log (Set.range g).ncard
          - J.width (fun r => max (temp r p) 0) * Real.log (Nat.card Y) ≤ δ) :
    Extension A Prod.fst (Read.tap p (fun _ => g) :
      Read L (fun _ => A.prod (Env.atom J Y))) δ := by
  let E := Read.tap p (fun _ => g) (L := L) (A := fun _ => A.prod (Env.atom J Y))
  let D := Read.tap p (fun _ => id) (L := L) (A := fun _ => A)
  let T := Read.tap p (fun _ => id) (L := L) (A := fun _ => Env.atom J Y)
  let price := I.width (fun r => max (temp r p) 0) * Real.log (Set.range g).ncard
  have he : E.UB ⊥ (Asymptotic.const u price) := by
    simpa [Asymptotic.mk_const] using Read.tap_ub (L := L) p 0 (.of_forall fun _ => hg)
  have hc : Asymptotic.const u price - T.cost ≤ Asymptotic.const u δ := by
    unfold T
    rw [Read.cost_tap_atom, Asymptotic.mk_const, ← map_sub]
    exact Asymptotic.const_le.mpr hδ
  have ht : T.right (fun _ => A) ≤ E ⊔ D.left _ := by
    unfold Read.right Read.left T D
    unfold E
    rw [Read.comap_tap (.of_forall fun _ => Env.local_snd),
      Read.comap_tap (.of_forall fun _ => Env.local_fst)]
    refine Read.le_iff.mpr fun W z => ?_
    simp only [World.sees_sup, World.sees_tap, id_eq]
    rintro ⟨⟨ha, he⟩, -, hd⟩
    refine ⟨ha, (he.pair hd).of_factors <| .of_forall fun i w v h => hr (z i w).1 ?_⟩
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact h₁.trans (by rw [h₂])
  exact ⟨Env.local_fst,
    fun h => (Read.ub_fresh he ht h).weaken (add_le_add le_rfl hc),
    fun h => (Read.bound_fresh he.bound ht h).weaken (add_le_add le_rfl hc)⟩
end Extension
end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
end
end
end

-- OAI.NumberTheory.Beal.SectorTap.Box
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
open Real NumberField
variable {K J S : Type}
private def interval (r : ℝ) : Set ℤ := Set.Icc (-⌊exp r⌋) ⌊exp r⌋
def Box (S : Type) (r : J → ℝ) :=
  ∀ k : J × S, interval (r k.1)
instance (r : J → ℝ) : Nonempty (Box S r) :=
  ⟨fun _ => ⟨0, by constructor <;> simpa using Int.floor_nonneg.mpr (exp_pos _).le⟩⟩
instance [Finite J] [Finite S] (r : J → ℝ) : Finite (Box S r) := by
  unfold Box interval
  infer_instance
variable [Field K] [Finite S] {r : J → ℝ}
def Box.val (b : Module.Basis S ℤ (𝓞 K)) (x : Box S r) (j : J) : 𝓞 K :=
  b.equivFun.symm fun i => x (j, i)
theorem Box.val_injective (b : Module.Basis S ℤ (𝓞 K)) :
    Function.Injective (Box.val (r := r) b) := by
  intro x y h
  funext ⟨j, i⟩
  exact Subtype.ext (congrFun (b.equivFun.symm.injective (congrFun h j)) i)
theorem Box.val_bound (b : Module.Basis S ℤ (𝓞 K)) (x : Box S r) (j : J) (i : S) :
    |(b.equivFun (x.val b j) i : ℝ)| ≤ exp (r j) := by
  rw [val, b.equivFun.apply_symm_apply, ← Int.cast_abs]
  exact Int.le_floor.mp (abs_le.mpr (x (j,i)).property)
theorem Box.exists_flip (b : Module.Basis S ℤ (𝓞 K)) (j : J) :
    ∃ f : Box S r ≃ Box S r, (∀ x, (f x).val b j = -x.val b j)
      ∧ (∀ x k, k ≠ j → (f x).val b k = x.val b k) := by
  classical
  let g (x : Box S r) : Box S r := fun k =>
    if k.1 = j then ⟨-(x k : ℤ), neg_le_neg (x k).property.2,
      neg_le.mp (x k).property.1⟩ else x k
  have hg : Function.Involutive g := by
    intro x
    funext k
    apply Subtype.ext
    by_cases h : k.1 = j <;> simp [g, h]
  refine ⟨⟨g,g,hg,hg⟩, fun x => ?_, fun x k h => ?_⟩
  · change (g x).val b j = _
    simp [val, g, ← map_neg]
    rfl
  · change (g x).val b k = _
    simp [val, g, h]
private theorem card_Icc {a b : ℤ} (h : a ≤ b) :
    (Nat.card (Set.Icc a b) : ℝ) = b - (a : ℝ) + 1 := by
  rw [← Finset.coe_Icc, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    show (b : ℝ) - a + 1 = b + 1 - (a : ℝ) by ring]
  exact_mod_cast Int.card_Icc_of_le a b (by omega)
private theorem card_interval (r : ℝ) :
    (Nat.card (interval r) : ℝ) = 2 * ⌊exp r⌋ + 1 := by
  have h := Int.floor_nonneg.mpr (exp_pos r).le
  rw [interval, card_Icc (by omega), Int.cast_neg]
  ring
omit [Finite S] in
private theorem log_card_Box [Fintype J] [Fintype S] (r : J → ℝ) :
    log (Nat.card (Box S r)) = ∑ k : J × S, log (2 * ⌊exp (r k.1)⌋ + 1 : ℝ) := by
  rw [Box, Nat.card_pi, Nat.cast_prod]
  simp_rw [card_interval]
  rw [Real.log_prod]
  intro k _
  have h := Int.floor_nonneg.mpr (exp_pos (r k.1)).le
  positivity
theorem log_card_Box_le [Finite J] {R : ℝ} (hR : 0 ≤ R) (hr : ∀ j, r j ≤ R) :
    log (Nat.card (Box S r)) ≤ Nat.card (J × S) * (R + 2) := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite S
  rw [log_card_Box, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := Int.floor_nonneg.mpr (exp_pos (r k.1)).le
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  have h' := (Int.floor_le (exp (r k.1))).trans (exp_le_exp.mpr (hr k.1))
  nlinarith [one_le_exp_iff.mpr hR, Real.add_one_le_exp (2:ℝ)]
variable {X : Type} [Finite X] [Nonempty X]
theorem log_range_le {Y : Type} [Fintype J] (f : X → Y)
    (c : Y → J → ℤ) (hc : Function.Injective c)
    (lo hi : J → ℝ) (h : ∀ x j, (c (f x) j : ℝ) ∈ Set.Icc (lo j) (hi j)) :
    log (Set.range f).ncard ≤ ∑ j, log (hi j - lo j + 1) := by
  let s (j : J) := Set.Icc ⌈lo j⌉ ⌊hi j⌋
  have hm (x : X) (j) : c (f x) j ∈ s j :=
    ⟨Int.ceil_le.mpr (h x j).1, Int.le_floor.mpr (h x j).2⟩
  let g (y : Set.range f) (j) : s j := ⟨c y j, by obtain ⟨_, x, rfl⟩ := y; exact hm x j⟩
  have hg : Function.Injective g := fun _ _ he =>
    Subtype.ext (hc (funext fun j => congrArg Subtype.val (congrFun he j)))
  rw [← Nat.card_coe_set_eq]
  refine (Real.log_le_log (by exact_mod_cast Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective g hg))).trans ?_
  have hn (j) : (s j).Nonempty := ⟨_, hm (Classical.arbitrary X) j⟩
  have hp (j) : 0 < (Nat.card (s j) : ℝ) := by
    have : Nonempty (s j) := (hn j).to_subtype
    exact_mod_cast Nat.card_pos
  rw [Nat.card_pi, Nat.cast_prod, Real.log_prod (fun j _ => (hp j).ne')]
  refine Finset.sum_le_sum fun j _ => Real.log_le_log (hp j) ?_
  rw [card_Icc (Set.nonempty_Icc.mp (hn j))]
  linarith [Int.le_ceil (lo j), Int.floor_le (hi j)]
theorem log_le_log_add {x y δ : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ y + y * δ) :
    log x ≤ log y + δ := by
  rw [← sub_le_iff_le_add', ← Real.log_div hx.ne' hy.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hy]
  linarith
private theorem log_widen {r ℓ : ℝ} (hr : 0 ≤ r) (hℓ : 0 ≤ ℓ) :
    log (2 * (exp r + exp (r+ℓ)) + 1) ≤
      log (2 * ⌊exp (r+ℓ)⌋ + 1 : ℝ) + 4 * exp (-ℓ) := by
  have h₁ := one_le_exp_iff.mpr hr
  have h₂ := one_le_exp_iff.mpr (add_nonneg hr hℓ)
  have hf := Int.lt_floor_add_one (exp (r+ℓ))
  have hy : exp (r+ℓ) ≤ 2 * ⌊exp (r+ℓ)⌋ + 1 := by linarith
  refine log_le_log_add (by positivity) (lt_of_lt_of_le (exp_pos _) hy) ?_
  have h₃ := mul_le_mul_of_nonneg_right hy (exp_pos (-ℓ)).le
  rw [← exp_add, add_neg_cancel_right] at h₃
  linarith
theorem log_range_sub [Finite J] (b : Module.Basis S ℤ (𝓞 K)) (f : X → J → 𝓞 K)
    (hr : ∀ j, 0 ≤ r j)
    (h : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j))
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    log (Set.range (fun z : X × Box S (fun j => r j + ℓ) =>
      f z.1 - z.2.val b)).ncard ≤
      log (Nat.card (Box S (fun j => r j + ℓ))) + Nat.card (J × S) * (4 * exp (-ℓ)) := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite S
  let c (y : J → 𝓞 K) (k : J × S) := b.equivFun (y k.1) k.2
  have hc : Function.Injective c := fun _ _ he => funext fun j =>
    b.equivFun.injective (funext fun i => congrFun he (j,i))
  let hi (k : J × S) := exp (r k.1) + exp (r k.1 + ℓ)
  refine (log_range_le _ c hc (fun k => -hi k) hi ?_).trans ?_
  · rintro ⟨x,y⟩ ⟨j,i⟩
    simp only [hi, c, Pi.sub_apply, map_sub, Int.cast_sub]
    exact abs_le.mp ((abs_sub _ _).trans (add_le_add (h x j i) (y.val_bound b j i)))
  · rw [log_card_Box, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [sub_neg_eq_add, ← two_mul]
    exact log_widen (hr _) hℓ
open Filter
theorem eventually_injOn_modO [NumberField K] {s : Set (𝓞 K)} (hs : s.Finite) :
    ∀ᶠ m : ℕ in atTop, Set.InjOn (modO m) s := by
  let b := NumberField.RingOfIntegers.basis K
  refine hs.eventually_all.mpr fun x _ => hs.eventually_all.mpr fun y _ => ?_
  have hh : ∀ᶠ m : ℕ in atTop, ∀ i, (b.equivFun (x-y) i).natAbs < m :=
    eventually_all.mpr fun _ => eventually_gt_atTop _
  filter_upwards [hh] with m hm hxy
  have hz : modO m (x-y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [← sub_eq_zero]
  refine b.equivFun.injective ?_
  rw [map_zero]
  funext i
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (m : ℤ)) _ (by simpa using hm i)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ModO.equiv_modO, hz]
  simp
omit [Nonempty X] in
theorem exists_bound (b : Module.Basis S ℤ (𝓞 K)) (f : X → 𝓞 K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x i, |(b.equivFun (f x) i : ℝ)| ≤ exp R := by
  obtain ⟨R, hR⟩ := Finite.exists_le
    (fun p : X × S => |(b.equivFun (f p.1) p.2 : ℝ)|)
  refine ⟨max R 0, le_max_right _ _, fun x i => (hR (x,i)).trans ?_⟩
  linarith [le_max_left R 0, Real.add_one_le_exp (max R 0)]
end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
end
end
end

-- OAI.NumberTheory.Beal.SectorTap.Site
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
open Cone MeasureTheory
variable {I J : Sector} {H s D : ℝ}
private theorem width_le_add
    {p : Plane} (hH : 0 ≤ H) (Q : Sector)
    (h : ∀ r ∈ I, r ∉ J → 0 < temp r p → r ∈ Q ∧ temp r p ≤ H) :
    I.width (fun r => max (temp r p) 0)
      ≤ J.width (fun r => max (temp r p) 0) + Q.mass * H := by
  let f (r : ℝ) := max (temp r p) 0
  have hf (r) : 0 ≤ f r := le_max_right ..
  have hi : Integrable f slopeVol := (integrable_temp p).sup (integrable_const _)
  change I.width f ≤ J.width f + _
  rw [← Q.width_const]
  unfold Sector.width
  rw [← integral_indicator I.measurableSet, ← integral_indicator J.measurableSet,
    ← integral_indicator Q.measurableSet]
  rw [← integral_add (hi.indicator J.measurableSet)
    ((integrable_const _).indicator Q.measurableSet)]
  refine integral_mono (hi.indicator I.measurableSet)
    ((hi.indicator J.measurableSet).add ((integrable_const _).indicator Q.measurableSet)) ?_
  intro r
  have hj : 0 ≤ (J : Set ℝ).indicator f r := Set.indicator_nonneg (fun _ _ => hf _) _
  have hq : 0 ≤ (Q : Set ℝ).indicator (fun _ => H) r := Set.indicator_nonneg (fun _ _ => hH) _
  dsimp only
  by_cases hr : r ∈ (I : Set ℝ)
  · rw [Set.indicator_of_mem hr]
    by_cases hrj : r ∈ (J : Set ℝ)
    · rw [Set.indicator_of_mem hrj]
      exact le_add_of_nonneg_right hq
    · rcases le_or_gt (temp r p) 0 with hn | hp
      · exact (max_le hn le_rfl).trans (add_nonneg hj hq)
      · obtain ⟨hrq, ht⟩ := h r hr hrj hp
        rw [Set.indicator_of_mem (SetLike.mem_coe.mpr hrq)]
        exact (max_le ht hH).trans (le_add_of_nonneg_left hj)
  · rw [Set.indicator_of_notMem hr]
    exact add_nonneg hj hq
private theorem base_line (hle : J ≤ I) (hside : J.lo = I.lo ∨ J.hi = I.hi)
    (hD : I.hi - I.lo ≤ D) {w : ℝ} (hw : 0 < w) :
    ∃ (a : Plane) (Q : Sector), Q.hi - Q.lo = w ∧
      (∀ r ∈ J, 0 ≤ temp r a) ∧ (∀ r ∈ I, temp r a ≤ D) ∧
      (∀ r ∈ I, r ∉ J → -w < temp r a → r ∈ Q ∧ temp r a ≤ 0) := by
  obtain ⟨hl, hh⟩ := Sector.le_iff.mp hle
  rcases hside with h | h
  · refine ⟨!₂[-1, J.hi], ⟨J.hi, J.hi + w, by linarith⟩, by dsimp; ring, ?_, ?_, ?_⟩
    all_goals simp [Sector.mem_iff, temp]
    all_goals grind
  · refine ⟨!₂[1, -J.lo], ⟨J.lo - w, J.lo, by linarith⟩, by dsimp; ring, ?_, ?_, ?_⟩
    all_goals simp [Sector.mem_iff, temp]
    all_goals grind
theorem exists_site (hle : J ≤ I) (hside : J.lo = I.lo ∨ J.hi = I.hi)
    (hD : I.hi - I.lo ≤ D) (hH : 0 ≤ H) (hs : 0 < s) :
    ∃ p : Plane, (∀ r ∈ J, H ≤ temp r p) ∧
      I.width (fun r => max (temp r p) 0) ≤ H * (1 + s*D) ∧
      I.width (fun r => max (temp r p) 0) ≤
        J.width (fun r => max (temp r p) 0) + H * s⁻¹ := by
  obtain ⟨a, Q, hw, hj, hi, hq⟩ := base_line hle hside hD (inv_pos.mpr hs)
  have : 0 < D := lt_of_lt_of_le (sub_pos.mpr I.lt) hD
  let p := H • (up 1 + s • a)
  have hp (r) : temp r p = H * (1 + s * temp r a) := by simp only [p, temp_smul, temp_add, temp_up]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro r hr
    rw [hp]
    exact le_mul_of_one_le_right hH
      (le_add_of_nonneg_right (mul_nonneg hs.le (hj r hr)))
  · calc
      _ ≤ I.width (fun _ => H * (1 + s*D)) := by
        refine I.width_mono (fun r hr => max_le ?_ (by positivity)) ((continuous_temp p).max continuous_const)
        rw [hp]
        gcongr
        exact hi r hr
      _ ≤ _ := by
        rw [I.width_const]
        exact mul_le_of_le_one_left (by positivity) I.mass_le_one
  · refine (width_le_add hH Q ?_).trans (add_le_add le_rfl ?_)
    · intro r hr hn
      rw [hp]
      intro h
      have ht := pos_of_mul_pos_right h hH
      have : -s⁻¹ < temp r a := by
        apply lt_of_mul_lt_mul_left _ hs.le
        rw [mul_neg, mul_inv_cancel₀ hs.ne']
        linarith
      obtain ⟨hrq, hre⟩ := hq r hr hn this
      exact ⟨hrq, mul_le_of_le_one_right hH (by simpa using
        (mul_nonpos_of_nonneg_of_nonpos hs.le hre))⟩
    · rw [mul_comm Q.mass]
      exact mul_le_mul_of_nonneg_left (Q.mass_le_sub.trans hw.le) hH
end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
end
end
end

-- OAI.NumberTheory.Beal.SectorTap.Casting
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
open Cone Filter NumberField Real
def fee (n H D R ℓ : ℝ) : ℝ :=
  H * n * (R + 14 + 4*D) * exp (-ℓ/4)
theorem fee_tendsto (n H D R : ℝ) :
    Tendsto (fee n H D R) atTop (nhds 0) := by
  have ht : Tendsto (fun ℓ : ℝ => -ℓ/4) atTop atBot :=
    tendsto_neg_atTop_atBot.atBot_div_const (by norm_num)
  unfold fee
  simpa using (Real.tendsto_exp_atBot.comp ht).const_mul (H*n*(R+14+4*D))
private theorem absorb {D R ℓ : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ) :
    (4 * (1+D) + (R+2*ℓ+2)) * (exp (ℓ/2))⁻¹ ≤
      (R + 14 + 4*D) * exp (-ℓ/4) := by
  rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_assoc, ← exp_add,
    show -ℓ/4 + ℓ/2 = ℓ/4 by ring]
  have hv := Real.add_one_le_exp (ℓ/4)
  have hw : 1 ≤ exp (ℓ/4) := one_le_exp_iff.mpr (by positivity)
  nlinarith
private theorem fee_bound {n H D R ℓ w v x y : ℝ}
    (hn : 0 ≤ n) (hH : 0 ≤ H) (hD : 0 ≤ D) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hw : 0 ≤ w) (hy : 0 ≤ y)
    (hu : w ≤ H * (1 + exp (ℓ/2) * D))
    (hv : w ≤ v + H * (exp (ℓ/2))⁻¹)
    (hb : y ≤ n * (R+2*ℓ+2))
    (hx : x ≤ y + n * (4 * exp (-ℓ))) :
    w*x - v*y ≤ fee n H D R ℓ := by
  have hs : 1 ≤ exp (ℓ/2) := one_le_exp_iff.mpr (by positivity)
  have hu' : w ≤ H * (exp (ℓ/2) * (1+D)) :=
    hu.trans (mul_le_mul_of_nonneg_left (by linarith) hH)
  calc
    _ = w * (x-y) + (w-v)*y := by ring
    _ ≤ (H * (exp (ℓ/2) * (1+D))) * (n * (4 * exp (-ℓ)))
        + (H * (exp (ℓ/2))⁻¹) * (n * (R+2*ℓ+2)) := by
      refine add_le_add ?_ (mul_le_mul ((sub_le_iff_le_add').mpr hv) hb hy (by positivity))
      rw [mul_comm w, mul_comm (H * _)]
      exact mul_le_mul ((sub_le_iff_le_add').mpr hx) hu' hw (by positivity)
    _ = H*n * ((4 * (1+D) + (R+2*ℓ+2)) * (exp (ℓ/2))⁻¹) := by
      have he : exp (ℓ/2) * exp (-ℓ) = (exp (ℓ/2))⁻¹ := by
        rw [← exp_add, ← exp_neg]
        congr 1
        ring
      rw [← he]
      ring
    _ ≤ H*n * ((R + 14 + 4*D) * exp (-ℓ/4)) :=
      mul_le_mul_of_nonneg_left (absorb hD hR hℓ) (by positivity)
    _ = _ := by rw [fee, mul_assoc (H*n)]
variable {ι : Type} {u : Ultrafilter ι}
variable {K X J S : Type} [Field K] [Finite X] [Nonempty X] [Finite J] [Finite S]
variable {A : Env X} {c : Cut} {H D R ℓ : ℝ} {r : J → ℝ}
variable {f : X → J → 𝓞 K}
private theorem exists_one (L : Series u) (b : Module.Basis S ℤ (𝓞 K))
    {I T : Sector} (houter : I ≤ c.I) (hle : T ≤ I) (hinner : c.J ≤ T)
    (hside : T.lo = I.lo ∨ T.hi = I.hi) (hD : I.hi - I.lo ≤ D)
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed I f) (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j + ℓ ≤ R + 2*ℓ)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) :
    ∃ e : Read L (fun _ => A.prod (Env.atom T (Box S (fun j => r j + ℓ)))),
      Extension A Prod.fst e (fee (Nat.card (J × S)) H D R ℓ) ∧
      ∀ (W : World L) z, W.Sees e z → ∀ j, W.HasTapMod c H 0
        (fun i w => f (z i w).1 j - (z i w).2.val b j) := by
  obtain ⟨p, hp, hu, hv⟩ := exists_site hle hside hD hH (exp_pos (ℓ/2))
  let g (z : X × Box S (fun j => r j + ℓ)) := f z.1 - z.2.val b
  have hg : (A.prod (Env.atom T _)).Typed I g := by
    intro z z' h
    unfold g
    rw [hf h.1, h.2 hle]
  have hD0 := (sub_nonneg.mpr I.lt.le).trans hD
  refine ⟨Read.tap p (fun _ => g), Extension.fresh_tap L T p g hg ?_ ?_, ?_⟩
  · intro x y y' h
    exact Box.val_injective b (sub_right_injective h)
  · exact fee_bound (by positivity) hH hD0 hR hℓ
      (I.width_nonneg (fun _ _ => le_max_right ..))
      (Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr Nat.card_pos))
      hu hv (log_card_Box_le (by positivity) hub) (log_range_sub b f hr hx hℓ)
  · intro W z hz j
    obtain ⟨ha, hat⟩ := World.sees_tap.mp hz
    have ht := ha.typed (.of_forall fun _ => hg.mono houter)
    exact World.hasTapMod_of_at (ht.map (fun _ y => y j))
      (ha.zero.map (fun _ z => g z j)) (hat.map fun _ y => y j)
      (fun r hr => hp r (hinner hr))
theorem exists_cast (L : Series u) (b : Module.Basis S ℤ (𝓞 K))
    (hD : c.I.hi - c.I.lo ≤ D)
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed c.I f) (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) :
    ∃ (Y : Type) (_ : Finite Y) (_ : Nonempty Y) (B : Env Y)
      (e : Read L (fun _ => B.prod (Env.atom c.J (Box S (fun j => r j + ℓ + ℓ)))))
      (proj : Y × Box S (fun j => r j + ℓ + ℓ) → X),
      Extension A proj e (2 * fee (Nat.card (J × S)) H D R ℓ) ∧
      ∀ (W : World L) z, W.Sees e z → ∀ j, W.HasTapMod c H 0
        (fun i w => f (proj (z i w)) j - (z i w).2.val b j) := by
  obtain ⟨hl, hh⟩ := Sector.le_iff.mp c.le
  let T : Sector := ⟨c.J.lo, c.I.hi, c.J.lt.trans_le hh⟩
  have ho : T ≤ c.I := Sector.le_iff.mpr ⟨hl, le_rfl⟩
  have hi : c.J ≤ T := Sector.le_iff.mpr ⟨le_rfl, hh⟩
  obtain ⟨e₁, k₁, s₁⟩ := exists_one (c := c) L b le_rfl ho hi (.inr rfl)
    hD hH hR hℓ hf hr (fun j => by linarith [hub j]) hx
  let g (z : X × Box S (fun j => r j + ℓ)) := z.2.val b
  have hg : (A.prod (Env.atom T _)).Typed T g := by
    intro z z' h
    unfold g
    rw [h.2 le_rfl]
  have hD' : T.hi - T.lo ≤ D := (sub_le_sub_left hl _).trans hD
  obtain ⟨e₂, k₂, s₂⟩ := exists_one (r := fun j => r j + ℓ)
    L b ho hi le_rfl (.inl rfl) hD' hH hR hℓ hg
    (fun j => add_nonneg (hr j) hℓ) (fun j => by linarith [hub j])
    (fun z j i => z.2.val_bound b j i)
  rw [two_mul]
  refine ⟨_, inferInstance, inferInstance, _, _, _, k₁.comp k₂, fun W z hz j => ?_⟩
  obtain ⟨hz₁,hz₂⟩ := k₂.sees_sup.mp hz
  refine ((s₁ W _ hz₁ j).add (s₂ W z hz₂ j)).congr <| .of_forall fun _ => funext fun _ => ?_
  exact sub_add_sub_cancel _ _ _
end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
end
end
end

-- OAI.NumberTheory.Beal.SectorTap.Exact
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter NumberField
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {K : Type} [Field K]
variable {c : Cut} {d : ℝ}
namespace World
private theorem decode
    {x y : W.Val (fun _ => 𝓞 K)}
    (hdiff : W.HasTapMod c d 0 (x - y))
    (ht : W.Typed c.J y) (hf : W.At 0 y)
    {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (φ : ∀ i, 𝓞 K →+ G i) (hi : ∀ᶠ i in u, Set.InjOn (φ i) (Set.range (y i)))
    (hx : W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => φ i (x i w))) :
    W.HasTapMod c d 0 x := by
  have h : W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => φ i (y i w)) :=
    (hx.sub (hdiff.send_exact φ)).congr (.of_forall fun _ => by ext; simp)
  have ha : W.At (up d) y :=
    (at_of_mask c.le (ht.map _) h).of_factors (hi.mono fun _ hi w v =>
      hi (Set.mem_range_self w) (Set.mem_range_self v))
  simpa using hdiff.add (hasTapMod_of_at (ht.mono c.le) hf ha (by simp))
end World
variable [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
namespace Read
open SectorTap
private theorem mask_ub_any (hf : A.Typed c.I f) (d ε : ℝ) (hε : 0 < ε) :
    ∃ s : Set (𝓞 K), s.Finite ∧
      ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u}
        {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
        (φ : ∀ i, 𝓞 K →+ G i), (∀ᶠ i in u, Set.InjOn (φ i) s) →
        ∀ {H : ι → Type} [∀ i, Finite (H i)] [∀ i, AddCommGroup (H i)]
          (ψ : ∀ i, 𝓞 K →+ H i),
          ((Probe.mask (I := c.I) c.J 0 (up d)).read (fun i x => ψ i (f x)) :
            Read L (fun _ => A)).UB
            ((Probe.mask (I := c.I) c.J 0 (up d)).read (fun i x => φ i (f x)))
            (Asymptotic.const u ε) := by
  let b := RingOfIntegers.basis K
  let S := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  obtain ⟨R,hR,hx⟩ := exists_bound b f
  obtain ⟨ℓ,hℓ,hsmall⟩ := ((eventually_ge_atTop 0).and
    ((fee_tendsto (Nat.card (Unit × S)) (max d 0) (c.I.hi - c.I.lo) R).eventually
      (ge_mem_nhds (half_pos hε)))).exists
  let g (y : Box S (fun _ : Unit => R+ℓ+ℓ)) := y.val b ()
  refine ⟨Set.range g, Set.finite_range _, ?_⟩
  intro ι u L G _ _ φ hi H _ _ ψ
  obtain ⟨Y,_,_,B,e,p,k,hs⟩ := exists_cast (c := c) (r := fun _ : Unit => R)
    L b le_rfl (le_max_right d 0) hR hℓ
    (hf.post (fun x (_ : Unit) => x)) (fun _ => hR) (fun _ => le_rfl) (fun x _ => hx x)
  refine (k.ub_of_le fun W z hz => ?_).weaken (Asymptotic.const_le.mpr
    (by rw [mul_comm]; exact (le_div_iff₀ (by norm_num)).mp hsmall))
  rw [World.sees_read (by exact .of_forall fun _ => hf.post _),
    World.sees_read (by exact .of_forall fun _ => hf.post _)]
  rintro ⟨ha, hm⟩
  have htd := (hs W z hz ()).mono (le_max_left ..)
  obtain ⟨ht,hf⟩ := World.assigns_atom.mp (World.assigns_prod.mp hz.assigns).2
  refine ⟨ha, (World.decode htd (ht.map fun _ => g)
    (hf.map fun _ => g) φ ?_ hm).send_exact ψ⟩
  refine hi.mono fun _ hi => hi.mono ?_
  rintro _ ⟨w,rfl⟩
  exact Set.mem_range_self _
theorem tapMod_ub (hf : A.Typed c.I f) (d ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u),
      (tapMod c d 0 f : Read L (fun _ => A)).UB (tapMod c d m f) (Asymptotic.const u ε) := by
  obtain ⟨s, hs, h⟩ := mask_ub_any hf d ε hε
  filter_upwards [eventually_gt_atTop 0, eventually_injOn_modO hs] with m hm hi
  intro ι u L
  have : NeZero m := ⟨hm.ne'⟩
  rw [tapMod_exact, tapMod_ne_zero]
  exact h (fun _ => (modO m).toAddMonoidHom) (.of_forall fun _ => hi)
    (fun i => (modO (SectorTap.seq u i)).toAddMonoidHom)
theorem mask_le_tapMod_exact [Fact (¬ CountableInterFilter u.toFilter)] (hf : A.Typed c.I f)
    {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (φ : ∀ i, 𝓞 K →+ G i) :
    ((Probe.mask (I := c.I) c.J 0 (up d)).read (fun i x => φ i (f x)) :
      Read L (fun _ => A)) ≤ tapMod c d 0 f := by
  rw [tapMod_exact, le_iff_ub_zero]
  refine ub_of_approx fun ε hε => ?_
  obtain ⟨s, hs, h⟩ := mask_ub_any hf d ε hε
  rw [zero_add]
  exact h (fun i => (modO (SectorTap.seq u i)).toAddMonoidHom)
    (seq_tendsto.eventually (eventually_injOn_modO hs)) φ
end Read
variable [Fact (¬ CountableInterFilter u.toFilter)] {m : ℕ}
namespace World
theorem sees_tapMod (hf : A.Typed c.I f) {x : W.Val (fun _ => X)} :
    W.Sees (Read.tapMod (A := A) c d m f) x ↔
      W.Assigns (fun _ => A) x ∧ W.HasTapMod c d m (fun i w => f (x i w)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · refine ⟨fun hx => ⟨hx.assigns, hx.assigns.typed (.of_forall fun _ => hf),
      hx.assigns.zero.map _, fun φ _ => ?_⟩, fun ⟨ha,h⟩ => sees_tapMod_of hf ha h⟩
    exact ((sees_read (by exact .of_forall fun _ => hf.post _)).mp
      (hx.mono (Read.mask_le_tapMod_exact hf φ))).2
  · have : NeZero m := ⟨hm⟩
    exact sees_tapMod_ne_zero hf
end World
namespace Read
theorem tapMod_mono (hf : A.Typed c.I f) {d' : ℝ} (hd : d ≤ d') :
    (tapMod c d m f : Read L (fun _ => A)) ≤ tapMod c d' m f := by
  refine le_iff.mpr fun W x => ?_
  rw [World.sees_tapMod hf, World.sees_tapMod hf]
  exact fun ⟨ha,h⟩ => ⟨ha,h.mono hd⟩
theorem tapMod_dvd (hf : A.Typed c.I f) {m' : ℕ} (hm : m ∣ m') :
    (tapMod c d m f : Read L (fun _ => A)) ≤ tapMod c d m' f := by
  refine le_iff.mpr fun W x => ?_
  rw [World.sees_tapMod hf, World.sees_tapMod hf]
  exact fun ⟨ha,h⟩ => ⟨ha,h.dvd hm⟩
omit [Fact (¬ CountableInterFilter u.toFilter)] in
theorem tapMod_le_tap (hf : A.Typed c.I f) :
    (tapMod c d m f : Read L (fun _ => A)) ≤ tap (up d) (fun _ => f) := by
  refine le_iff.mpr fun W x hx => ?_
  obtain ⟨ha,h⟩ := World.sees_tap.mp hx
  exact World.sees_tapMod_of hf ha (World.hasTapMod_of_at
    (ha.typed (.of_forall fun _ => hf)) (ha.zero.map _) h (by simp))
omit [Fact (¬ CountableInterFilter u.toFilter)] in
theorem tapMod_nonpos (hf : A.Typed c.I f) (hd : d ≤ 0) :
    (tapMod c d m f : Read L (fun _ => A)) = ⊥ := by
  refine le_bot_iff.mp <| le_iff.mpr fun W x hx => ?_
  exact World.sees_tapMod_of hf hx.assigns (World.hasTapMod_of_nonpos
    (hx.assigns.typed (.of_forall fun _ => hf)) (hx.assigns.zero.map _) hd)
theorem comap_tapMod {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y}
    {g : Y → X} (hg : B.Local A g) (hf : A.Typed c.I f) :
    ((tapMod (A := A) c d m f).comap (fun _ => g) : Read L (fun _ => B)) =
      tapMod c d m (fun y => f (g y)) := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_comap (.of_forall fun _ => hg), World.sees_tapMod hf,
    World.sees_tapMod (by exact hf.comp hg)]
  exact ⟨fun ⟨_,_,h⟩ => ⟨hx,h⟩, fun ⟨_,h⟩ =>
    ⟨hx,hx.map (.of_forall fun _ => hg),h⟩⟩
theorem raise_tapMod (hf : A.Typed c.I f) {t : ℝ} (ht : 0 ≤ t) :
    ((tapMod c d m f : Read L (fun _ => A)).raise t) =
      raise ⊥ t ⊔ tapMod c (d+t) m f := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_raise ht, World.sees_tapMod hf, World.sees_sup, World.sees_raise ht,
    World.sees_bot, World.sees_tapMod hf, World.shift_hasTapMod ht]
  refine ⟨fun ⟨ha, _, h⟩ => ⟨ha,hx,h⟩, fun ⟨ha,_,h⟩ => ⟨ha, ?_, h⟩⟩
  exact (show W.At (up t) x from by simpa [World.shift_at] using ha.zero).map _
end Read
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

-- OAI.NumberTheory.Beal.SectorTap.Interpolation
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Read
open Cone Filter NumberField
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {t : ℝ}
section
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {I J : Sector} {f : ∀ i, X i → Y i}
variable (hf : ∀ᶠ i in u, (A i).Typed I (f i)) (hle : J ≤ I)
include hf hle
theorem read_shift_focus (P : Probe L J Y) (a b : Plane)
    (h : ∀ r ∈ I, temp r (b+a) ≤ 0) :
    (((P.focus I b).shift a).read f : Read L A) = ((P.shift a).focus I 0).read f := by
  rw [Probe.shift_focus _ _ _ hle]
  refine Read.ext fun W x hx => ?_
  rw [World.sees_read hf, World.sees_read hf]
  have h0 := hx.zero.map f
  have h1 := h0.cool_on (hx.typed hf) (b := b+a) (by simpa using h)
  exact ⟨fun ⟨_,h⟩ => ⟨hx,h.change_focus hle h0⟩,
    fun ⟨_,h⟩ => ⟨hx,h.change_focus hle h1⟩⟩
theorem interp_read_focus_shift (P : Probe L J Y) {a b c : Plane}
    (h : c = (1 - t) • a + t • b) :
    Interp t (((P.shift a).focus I 0).read f : Read L A)
      (((P.shift b).focus I 0).read f) (((P.shift c).focus I 0).read f) := by
  let g (r : ℝ) := max (temp r a) (max (temp r b) (temp r c))
  have hg : Continuous g := by unfold g temp; fun_prop
  obtain ⟨M,hM⟩ := ((show IsCompact (I : Set ℝ) from isCompact_Icc).image hg).bddAbove
  have hm (r) (hr : r ∈ I) : temp r a ≤ M ∧ temp r b ≤ M ∧ temp r c ≤ M := by
    simpa [g] using hM (Set.mem_image_of_mem g hr)
  have k := interp_read_shift hf (P.focus I (up (-M))) h
  rw [read_shift_focus hf hle, read_shift_focus hf hle, read_shift_focus hf hle] at k
  · exact k
  all_goals
    intro r hr
    obtain ⟨ha,hb,hc⟩ := hm r hr
    rw [temp_add, temp_up]
    linarith
theorem interp_read_mask {a b c : Plane}
    (h : c = (1 - t) • a + t • b) :
    Interp t ((Probe.mask (I := I) J 0 a).read f : Read L A)
      ((Probe.mask (I := I) J 0 b).read f) ((Probe.mask (I := I) J 0 c).read f) := by
  simpa [Probe.mask, Probe.shift_tap] using
    interp_read_focus_shift (L := L) hf hle (Probe.tap 0) h
end
variable {K X : Type} [Field K] [NumberField K]
variable [Finite X] [Nonempty X] {A : Env X} {c : Cut} {f : X → 𝓞 K}
theorem interp_tapMod (hf : A.Typed c.I f) {d₀ d₁ d : ℝ} {m : ℕ}
    (h : d = (1-t) * d₀ + t * d₁) :
    Interp t (tapMod c d₀ m f : Read L (fun _ => A)) (tapMod c d₁ m f) (tapMod c d m f) := by
  have hd : up d = (1-t) • up d₀ + t • up d₁ := by rw [h, up_add, up_mul, up_mul]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [tapMod_exact, tapMod_exact, tapMod_exact]
    exact interp_read_mask (by exact .of_forall fun _ => hf.post _) c.le hd
  · have : NeZero m := ⟨hm⟩
    rw [tapMod_ne_zero, tapMod_ne_zero, tapMod_ne_zero]
    exact interp_read_mask (by exact .of_forall fun _ => hf.post _) c.le hd
end OAI.NumberTheory.Beal.ProbeCalculus.Read
end
end
end
