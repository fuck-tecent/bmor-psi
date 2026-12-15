import Conjectures.Erdos.Oai14Beal.ABCPart01
import Conjectures.Erdos.Oai14Beal.AuxWindowPriceTransfer
import Conjectures.Erdos.Oai14Beal.ConePart01
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart06
import Conjectures.Erdos.Oai14Beal.ProfilePart01
import Conjectures.Erdos.Oai14Beal.ProfilePart03
import Conjectures.Erdos.Oai14Beal.Projection
import Conjectures.Erdos.Oai14Beal.SectorTapPart01

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Packet.lean -/
section
section
noncomputable section

open NumberField
open scoped Matrix BigOperators

namespace OAI.NumberTheory.Beal
open WindowPrice Cone

namespace Angle

def leaf (g : Angle) (D : Band) : Band where
  lo := (1 - g.η) / 2 * D.lo
  hi := (1 + g.η) / 2 * D.hi
  pos := mul_pos (by linarith [g.small]) D.pos
  lt := by
    have := g.pos
    exact mul_lt_mul'' (by linarith) D.lt (by linarith [g.small]) D.pos.le

variable (g : Angle)

def cut : Cut := ⟨g.all, g.mid, g.mid_le⟩

@[simp] theorem leaf_lo (D : Band) : (g.leaf D).lo = (1 - g.η) / 2 * D.lo := rfl

@[simp] theorem leaf_hi (D : Band) : (g.leaf D).hi = (1 + g.η) / 2 * D.hi := rfl

end Angle

section
variable (K : Type) [Field K] (q : ℕ) (A : Type)

structure Leaf where
  α : Type
  [fin : Fintype α]
  [ne : Nonempty α]
  sig : α → Fin q → 𝓞 K

instance instNumberTheoryBealPacketLeaffin : OAI.fieldType (@Leaf.fin) := @Leaf.fin
instance instNumberTheoryBealPacketLeafne : OAI.fieldType (@Leaf.ne) := @Leaf.ne

structure Stage where
  δ : 𝓞 K
  M : Matrix (Fin q) (Fin q) (𝓞 K)

structure Packet where
  angle : Angle
  stage : Stage K q
  leaf : A → Leaf K q

structure Slot (K : Type) [Field K] [CharZero K] where
  σ : K ≃ₐ[ℚ] K
  band : Band

theorem Slot.ext {K : Type} [Field K] [CharZero K] {first second : Slot K}
    (e0 : first.σ = second.σ)
    (e1 : first.band = second.band) : first = second := by
  cases first; cases second; simp_all

end

variable {K : Type} [Field K] {q : ℕ} {A : Type}

namespace Leaf
variable [NumberField K] (R : Leaf K q)

def width : ℝ := Real.log (Fintype.card R.α) / (q * (Module.finrank ℚ K : ℝ))

def Shaped (ε : ℝ) : Prop :=
  Real.log (1 + 𝔼 i, 𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ (R.sig x i)‖ ^ 2) / 2 ≤
    R.width + OAI.NumberTheory.ABC.logRootDiscriminant K / 2 - Real.log (2 * Real.pi * Real.exp 1) / 2 + ε
end Leaf

namespace Stage
variable (S : Stage K q)

def mul (x y : Fin q → 𝓞 K) (k : Fin q) : 𝓞 K :=
  ∑ i, ∑ j,
    if i.val + j.val = k.val then x i * y j
    else if i.val + j.val = k.val + q then S.δ * (x i * y j) else 0

def gate (x y : Fin q → 𝓞 K) : Fin q → 𝓞 K :=
  S.mul (S.M *ᵥ x) (S.M *ᵥ y)

structure Tame [NumberField K] (R : Leaf K q) (c : ℝ) : Prop where
  input (σ : K →+* ℂ) (x : R.α) (i : Fin q) :
    ‖σ (R.sig x i)‖ ≤ Real.exp (R.width + c)
  output (σ : K →+* ℂ) (x y : R.α) (i : Fin q) :
    ‖σ (S.gate (R.sig x) (R.sig y) i)‖ ≤ Real.exp (2 * R.width + c)
end Stage

namespace Packet
variable (P : Packet K q A)

abbrev Assign := ∀ a, Bool → (P.leaf a).α

def env [Finite A] : Env P.Assign :=
  .pi fun a => .pi fun b => .atom (P.angle.side b) (P.leaf a).α

def sig (a : A) (b : Bool) (i : Fin q) (x : P.Assign) : 𝓞 K :=
  (P.leaf a).sig (x a b) i

def out (a : A) (i : Fin q) (x : P.Assign) : 𝓞 K :=
  P.stage.gate ((P.leaf a).sig (x a false)) ((P.leaf a).sig (x a true)) i

def row [Fintype A] (u : A → 𝓞 K) (i : Fin q) (x : P.Assign) : 𝓞 K :=
  ∑ a, u a * P.out a i x

section
variable [Finite A]

theorem typed_proj (a : A) (b : Bool) :
    P.env.Typed (P.angle.side b) (fun x => x a b) :=
  fun _ _ h => h a b le_rfl

theorem typed_sig (a : A) (b : Bool) (i : Fin q) :
    P.env.Typed (P.angle.side b) (P.sig a b i) :=
  (P.typed_proj a b).post (fun x => (P.leaf a).sig x i)

theorem typed {Y : Type} (f : P.Assign → Y) :
    P.env.Typed P.angle.all f :=
  fun _ _ h => congrArg f (funext fun a => funext fun b => h a b (P.angle.side_le b))

theorem typed_out (a : A) (i : Fin q) : P.env.Typed P.angle.all (P.out a i) :=
  P.typed _

end

theorem typed_row [Fintype A] (u : A → 𝓞 K) (i : Fin q) :
    P.env.Typed P.angle.all (P.row u i) :=
  P.typed _

section

variable [NumberField K] [Fintype A]

def markerWin (a : A) (s : Slot K) (b : Bool) (i : Fin q) : Win K P.env :=
  Win.marker (P.angle.side b) (fun x => s.σ⁻¹ • P.sig a b i x)
    ((P.typed_sig a b i).post (s.σ⁻¹ • ·))

def marker (a : A) (s : Slot K) (h : ℝ) : Test K P.env :=
  ∑ b : Bool, ∑ i : Fin q, Test.win (P.markerWin a s b i) (P.angle.leaf s.band) h

def markers (s : A → Multiset (Slot K)) (h : ℝ) : Test K P.env :=
  ∑ a, ((s a).map (fun z => P.marker a z h)).sum

def rowTap (u : A → 𝓞 K) (i : Fin q) (m : ℕ) : Tap K P.env :=
  ⟨P.angle.cut, P.row u i, P.typed_row u i, m⟩

def tap (u : A → 𝓞 K) (h : ℝ) (m : ℕ := 0) : Test K P.env :=
  ∑ i, Test.tap (P.rowTap u i m) h

def taps (B : Matrix A A (𝓞 K)) (h : A → ℝ) (m : ℕ := 0) : Test K P.env :=
  ∑ a, P.tap (B a) (h a) m
end

end Packet
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/Packet/Laws.lean -/
section
section
noncomputable section
open NumberField
open scoped BigOperators

namespace OAI.NumberTheory.Beal
open Cone WindowPrice

lemma expect_pi_eval {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [Fintype (∀ i, X i)]
    (i : ι) (f : X i → ℝ) :
    𝔼 x : (∀ i, X i), f (x i) = 𝔼 y, f y := by
  classical
  calc
    _ = 𝔼 p : X i × ((j : {j // j ≠ i}) → X j), f p.1 :=
      Fintype.expect_equiv (Equiv.piSplitAt i X) _ _ (fun _ => rfl)
    _ = _ := by rw [← Finset.univ_product_univ, Finset.expect_product]; simp

lemma expect_log_le {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ}
    (hf : ∀ i, 0 < f i) :
    (𝔼 i, Real.log (f i)) ≤ Real.log (𝔼 i, f i) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (p := f) (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (by intros; positivity) (by simp) (fun i _ => hf i)
  simpa only [Finset.expect_eq_sum_div_card, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum,
    div_eq_inv_mul] using h

namespace Angle
variable (g : Angle) (D : Band)

lemma leaf_scale (c : ℝ) (hc : 0 < c) :
    g.leaf (D.scale c hc) = (g.leaf D).scale c hc := by
  apply Band.ext <;> simp <;> ring

lemma leaf_len_ge : D.len ≤ (g.leaf D).len := by
  apply Real.log_le_log (div_pos D.hi_pos D.pos)
  rw [div_le_div_iff₀ D.pos (g.leaf D).pos, leaf_lo, leaf_hi]
  nlinarith [mul_pos (mul_pos g.pos D.pos) D.hi_pos]

lemma leaf_len_le : (g.leaf D).len ≤ D.len + 3 * g.η := by
  have l : 0 < (1 - g.η) / 2 := by linarith [g.small]
  have h : 0 < (1 + g.η) / 2 := by linarith [g.pos]
  rw [Band.len, leaf_hi, leaf_lo, mul_div_mul_comm, Real.log_mul (div_pos h l).ne'
    (div_pos D.hi_pos D.pos).ne', Band.len, add_comm, add_le_add_iff_left]
  apply (Real.log_le_sub_one_of_pos (div_pos h l)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ l]
  nlinarith [g.small, g.pos]

end Angle

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A : Type}

lemma Leaf.width_nonneg (R : Leaf K q) : 0 ≤ R.width := by
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) (by positivity)

lemma Leaf.log_card (R : Leaf K q) (hq : 0 < q) :
    Real.log (Fintype.card R.α) = q * (Module.finrank ℚ K : ℝ) * R.width := by
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  exact (mul_div_cancel₀ _ (by positivity)).symm

namespace Packet
variable (P : Packet K q A) [Fintype A]

lemma marker_pure (a : A) (s : Slot K) (h : ℝ) : (P.marker a s h).Pure := by
  simp [marker, Test.Pure, markerWin, Win.marker]

lemma markers_pure (s : A → Multiset (Slot K)) (h : ℝ) : (P.markers s h).Pure := by
  simp only [markers, Test.Pure, Test.all_sum]
  intro a _
  induction s a using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Test.all_add]
    exact ⟨P.marker_pure a t h, ih⟩

omit [NumberField K] in
lemma tap_taps (u : A → 𝓞 K) (h : ℝ) (m : ℕ) : (P.tap u h m).Taps := by
  simp [Test.Taps, tap]

omit [NumberField K] in
lemma taps_taps (B : Matrix A A (𝓞 K)) (h : A → ℝ) (m : ℕ) : (P.taps B h m).Taps := by
  simp [Test.Taps, taps, tap]

lemma markers_add (s t : A → Multiset (Slot K)) (h : ℝ) :
    P.markers (s+t) h = P.markers s h + P.markers t h := by
  simp [markers, Finset.sum_add_distrib]

@[simp] lemma markers_zero (h : ℝ) : P.markers 0 h = 0 := by simp [markers]

omit [NumberField K] in
@[simp] lemma scale_tap (u : A → 𝓞 K) (h : ℝ) (m : ℕ) (g : ℝ) :
    (P.tap u h m).scale g = P.tap u (g*h) m := by simp [tap, Test.tap]

omit [NumberField K] in
@[simp] lemma scale_taps (B : Matrix A A (𝓞 K)) (h : A → ℝ) (m : ℕ) (g : ℝ) :
    (P.taps B h m).scale g = P.taps B (fun a => g*h a) m := by simp [taps]

@[simp] lemma scale_marker (a : A) (s : Slot K) (h : ℝ) (g : ℝ) :
    (P.marker a s h).scale g = P.marker a s (g*h) := by simp [marker, Test.win]

@[simp] lemma scale_markers (s : A → Multiset (Slot K)) (h : ℝ) (g : ℝ) :
    (P.markers s h).scale g = P.markers s (g*h) := by
  simp [markers, map_multiset_sum]

@[simp] lemma fee_tap (u : A → 𝓞 K) (h : ℝ) (m : ℕ) : (P.tap u h m).fee = 0 :=
  (P.tap_taps u h m).fee

@[simp] lemma fee_taps (B : Matrix A A (𝓞 K)) (h : A → ℝ) (m : ℕ) :
    (P.taps B h m).fee = 0 :=
  (P.taps_taps B h m).fee

omit [NumberField K] in
lemma expect_sig [Fintype P.Assign] (a : A) (b : Bool) (i : Fin q) (f : 𝓞 K → ℝ) :
    (𝔼 x, f (P.sig a b i x)) = 𝔼 y, f ((P.leaf a).sig y i) := by
  let f' (y : (P.leaf a).α) := f ((P.leaf a).sig y i)
  exact (expect_pi_eval (X := fun a => Bool → (P.leaf a).α) a (fun x => f' (x b))).trans
    (expect_pi_eval (X := fun _ => (P.leaf a).α) b f')

lemma markerWin_rms (a : A) (s : Slot K) (b : Bool) (i : Fin q) :
    (P.markerWin a s b i).rms =
      Real.log (1 + 𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ ((P.leaf a).sig x i)‖ ^ 2) / 2 := by
  simp [markerWin, Win.marker, Win.rms, Cut.full]
  apply congrArg (fun x : ℝ => Real.log (1 + x))
  refine Eq.trans ?_ (OAI.NumberTheory.Transcendence.Arith.Emb.expect_comp (s.σ⁻¹).toRingHom _)
  refine Finset.expect_congr rfl fun σ _ => ?_
  let := Fintype.ofFinite P.Assign
  exact P.expect_sig a b i (fun y => ‖σ (s.σ⁻¹ • y)‖ ^ 2)

lemma fee_marker_le (a : A) (s : Slot K) (h : ℝ) {ε : ℝ} (sh : (P.leaf a).Shaped ε) :
    let D := P.angle.leaf s.band
    (P.marker a s h).fee ≤
      2 * P.angle.ω * q * D.width *
        (psi (D.lo / D.hi) +
          ((P.leaf a).width + OAI.NumberTheory.ABC.logRootDiscriminant K / 2 - Real.log (2 * Real.pi * Real.exp 1) / 2 + ε)) := by
  intro D
  let W (i : Fin q) := 1 + 𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ ((P.leaf a).sig x i)‖ ^ 2
  have price : (P.marker a s h).fee =
      2 * ∑ i, (P.angle.ω * D.width * (psi (D.lo / D.hi) + Real.log (W i) / 2)) := by
    have cm (b : Bool) (i : Fin q) : (P.markerWin a s b i).cut.I.mass = P.angle.ω :=
      P.angle.mass_side b
    simp [marker, Test.win, markerWin_rms, cm, W, D, two_mul]
  rw [price]
  obtain rfl | hq := eq_or_ne q 0
  · simp
  have : NeZero q := ⟨hq⟩
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect, Fintype.card_fin,
    Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.expect_div]
  simp only [← mul_assoc]
  rw [mul_right_comm (2 * P.angle.ω) D.width (q:ℝ)]
  have hω := P.angle.omega_pos
  have hD := D.width_pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  have hW (i) : 0 < W i := by unfold W; positivity
  refine (div_le_div_of_nonneg_right (expect_log_le hW) (by norm_num)).trans ?_
  unfold W
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  exact sh

end Packet
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/Packet/Full.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Packet
open NumberField Cone ProbeCalculus

variable {ι : Type} {u : Ultrafilter ι} (L : Series u)
variable {K : Type} [Field K] {q : ℕ} {A : Type} [Fintype A]

theorem cost_tap_id (P : Packet K q A) {h : ℝ} (hh : 0 ≤ h) :
    (Read.tap (up h) (fun _ => id) : Read L (fun _ => P.env)).cost =
      Asymptotic.const u
        (2 * h * P.angle.ω * ∑ a, Real.log (Fintype.card (P.leaf a).α)) := by
  simp only [env, Read.cost_tap_id_pi,
    Read.cost_tap_id_atom_up hh, Angle.mass_side, Nat.card_eq_fintype_card]
  simp only [← map_sum, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum, Asymptotic.const_inj]
  ring

end OAI.NumberTheory.Beal.Packet

end
end
end

/- OAI/NumberTheory/Beal/ScaledModel/ProfileRealization.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

structure RealizesProfile (W : World L.series) (c : Cut) (f : ℝ → ℝ)
    (x : W.Val (fun _ => 𝓞 K)) : Prop where
  typed : W.Typed c.I x
  floor : W.At 0 x
  has : W.Has (L.view c Shape.id 0 f) (fun j ω => L.glob j (x j ω))

end OAI.NumberTheory.Beal.ScaledModel

end
end
end

/- OAI/NumberTheory/Beal/WindowPrice/Read.lean -/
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

/- OAI/NumberTheory/Beal/ScaledModel/ProfileClosure.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
open Filter

namespace ScaledModel.RealizesProfile
variable {L} {W : World L.series} {c : Cut}
variable {x y : W.Val (fun _ => 𝓞 K)} {f g : ℝ → ℝ}

theorem congr (hx : L.RealizesProfile W c f x) (h : ∀ᶠ j in L.U, x j = y j) :
    L.RealizesProfile W c f y :=
  ⟨hx.typed.congr h, hx.floor.congr h,
    hx.has.congr (h.mono fun _ hj => by dsimp; rw [hj])⟩

theorem const (a : L.ι → 𝓞 K) : L.RealizesProfile W c f (fun j _ => a j) :=
  ⟨W.typed_const _ _, W.at_const _ _, W.has_const _ _⟩

@[simp] theorem zero : L.RealizesProfile W c f 0 := const _

theorem add (hx : L.RealizesProfile W c f x) (hy : L.RealizesProfile W c f y) :
    L.RealizesProfile W c f (x+y) :=
  ⟨hx.typed.add hy.typed, hx.floor.add hy.floor,
    by simpa only [Pi.add_apply, map_add] using! hx.has.add hy.has⟩

theorem neg (hx : L.RealizesProfile W c f x) : L.RealizesProfile W c f (-x) :=
  ⟨hx.typed.neg, hx.floor.neg,
    by simpa only [Pi.neg_apply, map_neg] using! hx.has.neg⟩

theorem sub (hx : L.RealizesProfile W c f x) (hy : L.RealizesProfile W c f y) :
    L.RealizesProfile W c f (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem sum {ι : Type*} {s : Finset ι} {x : ι → W.Val (fun _ => 𝓞 K)}
    (hx : ∀ i ∈ s, L.RealizesProfile W c f (x i)) : L.RealizesProfile W c f (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert i s h ih =>
    rw [Finset.sum_insert h]
    exact (hx _ (by simp)).add (ih fun _ hj => hx _ (by simp [hj]))

variable [WindowLaws L]

theorem mono (hx : L.RealizesProfile W c f x) (hf : Radial 0 f) (hg : Radial 0 g)
    (h : ∀ r, 0 < r → g r ≤ f r) : L.RealizesProfile W c g x :=
  ⟨hx.typed, hx.floor, hx.has.mono (view_mono hg hf h)⟩

theorem sup (hxf : L.RealizesProfile W c f x) (hxg : L.RealizesProfile W c g x)
    (hf : Radial 0 f) (hg : Radial 0 g) :
    L.RealizesProfile W c (fun r => max (f r) (g r)) x :=
  ⟨hxf.typed, hxf.floor, by rw [← view_sup hf hg]; exact World.has_sup.mpr ⟨hxf.has, hxg.has⟩⟩

theorem of_exact {d : ℝ} (hx : W.HasTapMod c d 0 x) (hf : Radial 0 f)
    (h : ∀ r, 0 < r → f r ≤ max 0 d) : L.RealizesProfile W c f x := by
  have he : W.HasTapMod c (max 0 d) 0 x := by
    rcases le_total 0 d with h|h
    · rwa [max_eq_right h]
    · exact World.hasTapMod_of_nonpos hx.typed hx.floor (max_le le_rfl h)
  refine ⟨hx.typed, hx.floor, World.Has.mono ?_ (view_le_mask hf h)⟩
  rw [up_zero]
  exact he.send (fun j => (L.glob j).toAddMonoidHom) (by simp)

theorem up_of_exact {d : ℝ} (hx : W.HasTapMod c d 0 x) (D : Band) :
    L.RealizesProfile W c (D.up 0 d) x := by
  apply of_exact hx (D.window_up ..).toRadial
  intro r hr
  by_cases h : r ∈ D
  · rw [D.up_of_mem _ _ h]
  · rw [D.up_of_notMem _ _ h]
    exact le_max_left ..

theorem of_at (ht : W.Typed c.I x) (h0 : W.At 0 x)
    {d : ℝ} (hd : W.At (up d) x) (hf : Radial 0 f)
    (h : ∀ r, 0 < r → f r ≤ max 0 d) : L.RealizesProfile W c f x :=
  of_exact (World.hasTapMod_of_at ht h0 hd (by simp)) hf h

theorem of_nonpos (ht : W.Typed c.I x) (h0 : W.At 0 x) (hf : Radial 0 f)
    (h : ∀ r, 0 < r → f r ≤ 0) : L.RealizesProfile W c f x :=
  of_exact (World.hasTapMod_of_nonpos ht h0 le_rfl) hf (by simpa)

theorem mul {I J : Sector} {h : ℝ → ℝ} (hx : L.RealizesProfile W (.full I) f x)
    (hy : L.RealizesProfile W (.full J) g y) (hf : Radial 0 f) (hg : Radial 0 g) (hh : Radial 0 h)
    (hI : I ≤ c.I) (hJ : J ≤ c.I) (he : EnergyLe I J c.J f g h) :
    L.RealizesProfile W c h (x * y) := by
  obtain ⟨tx, fx, px⟩ := hx
  obtain ⟨ty, fy, py⟩ := hy
  rw [view_full] at px py
  refine ⟨(tx.mono hI).mul (ty.mono hJ), fx.mul fy, ?_⟩
  simp only [Pi.mul_apply, map_mul]
  exact has_view_mul hf hg hh hI hJ he px py

theorem smul (hx : L.RealizesProfile W c f x) (hf : Radial 0 f) (a : 𝓞 K) :
    L.RealizesProfile W c f (a • x) := by
  refine ⟨hx.typed.map (fun _ z => a*z), hx.floor.map (fun _ z => a*z), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  exact has_view_const_mul hf _ hx.has

theorem smul_iff (hf : Radial 0 f) {a : 𝓞 K} (ha : a ≠ 0) :
    L.RealizesProfile W c f (a • x) ↔
      L.RealizesProfile W c (fun r => max 0 (f r - (κ * -Real.log (v.abv a)) / r)) x := by
  constructor
  · rintro ⟨tx, fx, px⟩
    have e : ∀ᶠ j in L.U, ∀ i k, (a • x) j i = (a • x) j k → x j i = x j k :=
      Eventually.of_forall fun _ _ _ => mul_left_cancel₀ ha
    have t := tx.of_factors e
    have u := fx.of_factors e
    refine ⟨t, u, ?_⟩
    rw [← view_pull_scale hf (L.val_glob ha), up_zero, World.has_pull, World.has_tap]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul] at px
    exact ⟨⟨t.map _, u.map _⟩, px⟩
  · rintro ⟨tx, fx, px⟩
    refine ⟨tx.map (fun _ z => a*z), fx.map (fun _ z => a*z), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact has_view_scale hf (L.val_glob ha) px

theorem smul_boost (hx : L.RealizesProfile W c f x) (hf : Radial 0 f) (hg : Radial 0 g)
    {a : 𝓞 K} (h : a ≠ 0 → ∀ r, 0 < r → 0 < g r →
      g r ≤ f r + (κ * -Real.log (v.abv a)) / r) :
    L.RealizesProfile W c g (a • x) := by
  by_cases ha : a = 0
  · simp [ha]
  rw [smul_iff hg ha]
  have hd := (L.val_glob ha).nonneg
  refine hx.mono hf (hg.tilt hd)
    fun r hr => max_le (hf.le hr) (sub_le_iff_le_add.mpr ?_)
  rcases le_or_gt (g r) 0 with hn | hp
  · exact hn.trans (add_nonneg (hf.le hr) (div_nonneg hd hr.le))
  · exact h ha r hr hp

private theorem boost (hg : Radial 0 g) {d : ℝ} (hd : 0 ≤ d) :
    ∃ h, Radial 0 h ∧ ∀ r, 0 < r → h r = if 0 < g r then g r + d / r else 0 := by
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
  · exact Measurable.ite (measurableSet_lt measurable_const hg.measurable)
      (hg.measurable.add (measurable_const.div measurable_id')) measurable_const
  · intro r hr
    split
    · exact add_nonneg (hg.le hr) (div_nonneg hd hr.le)
    · exact le_rfl
  · obtain ⟨l, hl, hl'⟩ := hg.lower
    obtain ⟨M, hM⟩ := hg.bdd
    refine ⟨M + d/l, fun r hr => ?_⟩
    split
    · next hp =>
        exact add_le_add (hM _ hr) (div_le_div_of_nonneg_left hd hl
          (le_of_not_gt fun h => hp.ne' (hl' _ hr h)))
    · exact add_nonneg ((hg.le hr).trans (hM _ hr)) (div_nonneg hd hl.le)
  · exact hg.near.mono fun r hr => by simp [hr]

theorem linearCombination {ι : Type*} (s : Finset ι) (a : ι → K)
    {x : ι → W.Val (fun _ => 𝓞 K)} {f : ι → ℝ → ℝ}
    (hx : ∀ i ∈ s, L.RealizesProfile W c (f i) (x i))
    (hy : ∀ j ω, (y j ω : K) = ∑ i ∈ s, a i * x i j ω)
    (hf : ∀ i ∈ s, Radial 0 (f i)) (hg : Radial 0 g)
    (h : ∀ i ∈ s, a i ≠ 0 → ∀ r, 0 < r → 0 < g r →
      g r ≤ f i r + (κ * -Real.log (v.abv (a i))) / r) :
    L.RealizesProfile W c g y := by
  obtain ⟨⟨b, hb⟩, hb'⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (𝓞 K)) s a
  have b_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have b_ne' : (b : K) ≠ 0 := by simpa
  have hnum : ∀ i ∈ s, ∃ n : 𝓞 K, (n : K) = b * a i := hb'
  choose! n hn using hnum
  have e : b • y = ∑ i ∈ s, n i • x i := by
    funext j ω
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    apply RingOfIntegers.ext
    push_cast
    change (b : K) * (y j ω : K) = ∑ i ∈ s, (n i : K) * (x i j ω : K)
    rw [hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [hn _ hi, mul_assoc]
  have hd := (L.val_glob b_ne).nonneg
  obtain ⟨f', hf', ef'⟩ := boost hg hd
  suffices hs : L.RealizesProfile W c f' (b • y) by
    rw [smul_iff hf' b_ne] at hs
    refine hs.mono (hf'.tilt hd) hg fun r hr => ?_
    rcases le_or_gt (g r) 0 with hn | hp
    · exact le_max_of_le_left hn
    · apply le_max_of_le_right; rw [ef' r hr, ite_eq_left hp, add_sub_cancel_right]
  rw [e]
  refine sum fun i hi => (hx i hi).smul_boost (hf i hi) hf' ?_
  intro hn_ne r hr hp
  have ai_ne : a i ≠ 0 := by
    intro hz
    exact hn_ne (by simpa [hz] using hn _ hi)
  rw [ef' r hr] at hp ⊢
  split
  · next pos =>
      rw [hn _ hi, map_mul, Real.log_mul ((v.abv.pos b_ne').ne') ((v.abv.pos ai_ne).ne'),
        neg_add, mul_add, add_div, add_comm ((κ * _) / r), ← add_assoc]
      exact add_le_add_left (h i hi ai_ne r hr pos) _
  · next hn => simp [hn] at hp

theorem of_cover {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    (hx : ∀ i ∈ s, L.RealizesProfile W c (f i) x)
    (hf : ∀ i ∈ s, Radial 0 (f i)) (hg : Radial 0 g)
    (h : ∀ r, 0 < r → ∃ i ∈ s, g r ≤ f i r) : L.RealizesProfile W c g x := by
  suffices ∃ f', Radial 0 f' ∧ L.RealizesProfile W c f' x ∧ ∀ i ∈ s, ∀ r, f i r ≤ f' r by
    obtain ⟨f', hf', hx', h'⟩ := this
    refine hx'.mono hf' hg fun r hr => ?_
    obtain ⟨i, hi, hi'⟩ := h r hr
    exact hi'.trans (h' i hi r)
  have hs : s.Nonempty := (h _ one_pos).imp fun _ hi => hi.1
  clear h
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    exact ⟨_, hf i (by simp), hx i (by simp), by simp⟩
  | cons i s _ _ ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at hf hx ⊢
    obtain ⟨f', hf', hx', h'⟩ := ih hx.2 hf.2
    exact ⟨_, hf.1.sup hf', hx.1.sup hx' hf.1 hf', fun _ => le_max_left ..,
      fun _ hj r => le_max_of_le_right (h' _ hj r)⟩

end ScaledModel.RealizesProfile
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/WindowPrice/PriceSystem.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice
open Cone OAI.NumberTheory.Transcendence.Arith

abbrev TestPrice.At {K : Type} [Field K] [NumberField K] (b : TestPrice K)
    (v : FinPlace K) (κ : ℝ) : Prop :=
  b.Transfer (fun L : ScaledModel v κ => L.testPrice)

structure PriceSystem (K : Type) [Field K] [NumberField K] where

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

theorem ScaledModel.testPrice_at {v : FinPlace K} (L : ScaledModel v κ) : L.testPrice.At v κ :=
  TestPrice.transfer_of_eq L rfl

theorem TestPrice.At.nonneg {b : TestPrice K} {v : FinPlace K} (h : b.At v κ) : 0 ≤ κ := by
  obtain ⟨L⟩ := h.nonempty
  exact L.nonneg

namespace PriceSystem
variable (P : PriceSystem K) {X : Type} [Finite X] [Nonempty X] {A : Env X} {t : Test K A}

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

end PriceSystem
end OAI.NumberTheory.Beal.WindowPrice

namespace OAI.NumberTheory.Beal.ScaledModel
export OAI.NumberTheory.Beal.WindowPrice.ScaledModel (testPrice_at)
end OAI.NumberTheory.Beal.ScaledModel

end
end
end

/- OAI/NumberTheory/Beal/WindowPrice/Sees.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

namespace WindowPrice
open Filter

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {L} {W : World L.series} {x : W.Val (fun _ => X)}

theorem Tap.sees_read {t : Tap K A} {h : ℝ} :
    W.Sees (t.read L h) x ↔ W.Assigns (fun _ => A) x ∧
      W.HasTapMod t.cut h t.m (fun j ω => t.x (x j ω)) :=
  World.sees_tapMod t.typed

omit [Finite X] [Nonempty X] in
theorem Win.glob_typed (w : Win K A) :
    ∀ᶠ j in L.U, A.Typed w.cut.I (fun y => L.glob j (w.x y)) :=
  Eventually.of_forall fun _ => w.typed.post _

theorem Win.sees_read {w : Win K A} {D : Band} {h s : ℝ} :
    W.Sees (w.read L D h s) x ↔ W.Assigns (fun _ => A) x ∧
      L.RealizesProfile W w.cut (D.lid 0 h s) (fun j ω => w.x (x j ω)) := by
  rw [read, World.sees_read w.glob_typed]
  exact and_congr_right fun hx =>
    ⟨fun hh => ⟨hx.typed (Eventually.of_forall fun _ => w.typed), hx.zero.map _, hh⟩, (·.has)⟩

end WindowPrice
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/WindowPrice/Frame.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Filter OAI.NumberTheory.Transcendence.Arith Topology Cone

structure Frame (K : Type) [Field K] [NumberField K] where
  C : TestPrice K
  W : FinPlace K → ℝ → TestPrice K
  v₀ : FinPlace K
  ι : Type
  lab : ι → ScaledModel v₀ 0
  ice : C.Transfer (fun i => (lab i).testPrice)
  warm (v : FinPlace K) {κ} (hk : 0 < κ) : (W v κ).At v κ

variable {K : Type} [Field K] [NumberField K]

namespace Frame
variable (F : Frame K)

lemma cold : F.C.At F.v₀ 0 :=
  F.ice.reindex F.lab (fun _ => rfl)

structure OK {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) : Prop where
  same (i : F.ι) (ht : t.Taps) : (F.lab i).testPrice.cost t = F.C.cost t
  hom {g : ℝ} (hg : 0 < g) : F.C.cost (t.scale g) = g * F.C.cost t
  dom (v : FinPlace K) {κ} (hk : 0 < κ) (ht : t.Pure) :
    (F.W v κ).cost t ≤ F.C.cost t
  pf {κ : ℝ} (hk : 0 < κ) {s : Finset (FinPlace K)} (ht : t.Covered s) :
    ∑ v ∈ s, v.place.weight * (F.C.cost t - (F.W v κ).cost t) ≤
      F.C.cost (t.discount κ) - F.C.cost t + κ * t.fee

lemma assemble (h : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (t : Test K A), F.OK t) : Nonempty (PriceSystem K) :=
  ⟨{ C := F.C
     W := F.W
     v₀ := F.v₀
     C_transfer' := F.ice.reindex (fun i => ⟨F.lab i, fun ht => (h _).same i ht⟩) (fun _ => rfl)
     W_transfer := F.warm
     C_scale := fun hg t => (h t).hom hg
     dom := fun v _ hk _ ht => (h _).dom v hk ht
     pf := fun hk _ _ ht => (h _).pf hk ht }⟩

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {A : Env X} {E : Env Y}

omit [NumberField K] [Finite X] [Nonempty X] in
private lemma discount_zero (t : Test K A) : t.discount 0 = t := by
  induction t using Test.induct <;> simp_all

lemma ok_limit (t : Test K A) (t' : ℕ → Test K E)
    (h : ∀ n, F.OK (t' n)) (τ : ℝ)
    (htaps : ∀ n, t.Taps → (t' n).Taps)
    (hpure : ∀ n, t.Pure → (t' n).Pure)
    (hcov : ∀ n s, t.Covered s → (t' n).Covered s)
    (hfee : ∀ n, (t' n).fee = t.fee)
    (lim : ∀ {b : TestPrice K} {v κ}, b.At v κ → ∀ (d : ℝ) {g : ℝ}, 0 < g →
      Tendsto (fun n => b.cost (((t' n).discount d).scale g)) atTop
        (𝓝 (b.cost ((t.discount d).scale g) + g * τ))) :
    F.OK t := by
  have price {b : TestPrice K} {v κ} (hb : b.At v κ) :
      Tendsto (fun n => b.cost (t' n)) atTop (𝓝 (b.cost t + τ)) := by
    simpa [discount_zero] using lim hb 0 one_pos
  constructor
  · intro i ht
    simpa using tendsto_nhds_unique_of_eventuallyEq
      (price (F.lab i).testPrice_at) (price F.cold)
      (.of_forall fun n => (h n).same i (htaps n ht))
  · intro g hg
    have hx := lim F.cold 0 hg
    simp only [discount_zero] at hx
    simpa [mul_add] using tendsto_nhds_unique_of_eventuallyEq hx
      ((price F.cold).const_mul g) (.of_forall fun n => (h n).hom hg)
  · intro v κ hk ht
    simpa using le_of_tendsto_of_tendsto' (price (F.warm v hk)) (price F.cold)
      fun n => (h n).dom v hk (hpure n ht)
  · intro κ hk s ht
    have lhs := tendsto_finsetSum s fun v _ =>
      ((price F.cold).sub (price (F.warm v hk))).const_mul v.place.weight
    have hx := lim F.cold κ one_pos
    simp only [one_mul, Test.scale_one] at hx
    simpa using le_of_tendsto_of_tendsto' lhs
      ((hx.sub (price F.cold)).add_const (κ * t.fee)) fun n => by
        rw [← hfee n]
        exact (h n).pf hk (hcov n s ht)

end Frame
end OAI.NumberTheory.Beal.WindowPrice

end
end
end

/- OAI/NumberTheory/Beal/Packet/Sees.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Packet
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus WindowPrice

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A : Type} [Fintype A]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable (P : Packet K q A) {x : W.Val (fun _ => P.Assign)}
variable {a : A} {s : Slot K} {u : A → 𝓞 K} {h : ℝ} {m : ℕ}

theorem sees_tap :
    W.Sees ((P.tap u h m).read L) x ↔ W.Assigns (fun _ => P.env) x ∧
      ∀ i, W.HasTapMod P.angle.cut h m (fun k w => P.row u i (x k w)) := by
  rw [tap, Test.read_sum, World.sees_finset_sup]
  simp only [Test.read_tap, Tap.sees_read, rowTap, Finset.mem_univ, forall_true_left]
  exact and_congr_right fun hx => forall_congr' fun _ => and_iff_right hx

theorem sees_taps {B : Matrix A A (𝓞 K)} {h : A → ℝ} :
    W.Sees ((P.taps B h m).read L) x ↔ W.Assigns (fun _ => P.env) x ∧
      ∀ a i, W.HasTapMod P.angle.cut (h a) m (fun k w => P.row (B a) i (x k w)) := by
  rw [taps, Test.read_sum, World.sees_finset_sup]
  exact and_congr_right fun hx => by simp only [P.sees_tap, hx, Finset.mem_univ,
    forall_true_left, true_and]

theorem sees_markers_iff {slots : A → Multiset (Slot K)} :
    W.Sees ((P.markers slots h).read L) x ↔ W.Assigns (fun _ => P.env) x ∧
      ∀ a, ∀ s ∈ slots a, W.Sees ((P.marker a s h).read L) x := by
  rw [markers, Test.read_sum, World.sees_finset_sup]
  refine and_congr_right fun hx => forall_congr' fun a => ?_
  rw [forall_prop_of_true (Finset.mem_univ _)]
  induction slots a using Multiset.induction_on with
  | empty => simp [hx]
  | cons s m ih => simp [ih, forall_eq_or_imp]

theorem read_marker_le_markers (L : ScaledModel v κ) {slots : A → Multiset (Slot K)}
    (hs : s ∈ slots a) (h : ℝ) :
    (P.marker a s h).read L ≤ (P.markers slots h).read L :=
  Read.le_iff.mpr fun _ _ hx => ((P.sees_markers_iff).mp hx).2 a s hs

theorem read_marker (L : ScaledModel v κ) (a : A) (s : Slot K) (h : ℝ) :
    (P.marker a s h).read L =
      Finset.univ.sup fun b => Finset.univ.sup fun i =>
        (P.markerWin a s b i).read L (P.angle.leaf s.band) h 0 := by
  simp only [marker, Test.read_sum, Test.read_win, Win.slope_one (w :=
    P.markerWin _ _ _ _) rfl]

theorem sees_marker :
    W.Sees ((P.marker a s h).read L) x ↔ W.Assigns (fun _ => P.env) x ∧
      ∀ b i, L.RealizesProfile W (.full (P.angle.side b)) ((P.angle.leaf s.band).up 0 h)
        (fun k w => s.σ⁻¹ • P.sig a b i (x k w)) := by
  rw [P.read_marker, World.sees_finset_sup]
  refine and_congr_right fun hx => ?_
  simp only [World.sees_finset_sup, Win.sees_read, hx, true_and,
    Band.lid_zero, Finset.mem_univ, forall_true_left]
  rfl

theorem sees_markers {slots : A → Multiset (Slot K)} :
    W.Sees ((P.markers slots h).read L) x ↔ W.Assigns (fun _ => P.env) x ∧
      ∀ a, ∀ s ∈ slots a, ∀ b i,
      L.RealizesProfile W (.full (P.angle.side b)) ((P.angle.leaf s.band).up 0 h)
        (fun k w => s.σ⁻¹ • P.sig a b i (x k w)) := by
  rw [P.sees_markers_iff]
  exact and_congr_right fun hx => by simp only [P.sees_marker, hx, true_and]

end OAI.NumberTheory.Beal.Packet

end
end
end

/- OAI/NumberTheory/Beal/WindowPrice/Local.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

namespace WindowPrice.Win
open Filter

variable [L.WindowLaws] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable (w : Win K A) {D E : Band} {h s h' s' : ℝ}

theorem read_mono_band (le : D ≤ E) (ht : ∀ r ∈ D, h + s/r ≤ h' + s'/r) :
    w.read L D h s ≤ w.read L E h' s' := by
  refine Probe.read_mono w.glob_typed <| L.view_mono (D.window_lid ..).toRadial
    (E.window_lid ..).toRadial fun r hr => ?_
  by_cases hd : r ∈ D
  · rw [D.lid_of_mem _ _ _ hd, E.lid_of_mem _ _ _ (le hd)]
    exact max_le_max_left _ (ht _ hd)
  · rw [D.lid_of_notMem _ _ _ hd]
    exact (E.window_lid ..).le hr

theorem read_mono_top (ht : ∀ r ∈ D, h + s/r ≤ h' + s'/r) :
    w.read L D h s ≤ w.read L D h' s' :=
  w.read_mono_band L le_rfl ht

theorem read_mono (hh : h ≤ h') (hs : s ≤ s') :
    w.read L D h s ≤ w.read L D h' s' :=
  w.read_mono_top L fun _ hr =>
    (add_le_add) hh (div_le_div_of_nonneg_right hs (D.mem_pos hr).le)

theorem read_le_exact {d} (ht : ∀ r ∈ D, h + s/r ≤ d) :
    w.read L D h s ≤ Read.tapMod w.cut d 0 w.x := by
  refine Read.le_iff.mpr fun W x h => ?_
  obtain ⟨ha, he⟩ := (World.sees_tapMod w.typed).mp h
  refine sees_read.mpr ⟨ha, .of_exact he (D.window_lid ..).toRadial fun r _ => ?_⟩
  by_cases hd : r ∈ D
  · rw [D.lid_of_mem _ _ _ hd]
    exact max_le_max_left _ (ht _ hd)
  · rw [D.lid_of_notMem _ _ _ hd]
    exact le_max_left ..

theorem read_le_tap_top {d} (ht : ∀ r ∈ D, h + s/r ≤ d) :
    w.read L D h s ≤ Read.tap (up d) (fun _ => w.x) :=
  (w.read_le_exact L ht).trans (Read.tapMod_le_tap w.typed)

theorem read_le_tap (hs : s ≤ 0) :
    w.read L D h s ≤ Read.tap (up h) (fun _ => w.x) :=
  w.read_le_tap_top L fun _ hr =>
    (add_le_of_nonpos_right) (div_nonpos_of_nonpos_of_nonneg hs (D.mem_pos hr).le)

theorem read_bot (ht : ∀ r ∈ D, h + s/r ≤ 0) : w.read L D h s = ⊥ :=
  le_bot_iff.mp <| by simpa using w.read_le_tap_top L ht

theorem read_bot_of_nonpos (hh : h ≤ 0) (hs : s ≤ 0) : w.read L D h s = ⊥ :=
  w.read_bot L fun _ hr =>
    (add_nonpos) hh (div_nonpos_of_nonpos_of_nonneg hs (D.mem_pos hr).le)

@[simp] theorem read_zero : w.read L D 0 0 = ⊥ := w.read_bot_of_nonpos L le_rfl le_rfl

open MeasureTheory

theorem read_ub_excess {a b : ℝ} (h₀ : ∀ r ∈ D, 0 ≤ a + b/r)
    (ht : ∀ r ∈ D, h + s/r ≤ (h' + s'/r) + (a + b/r)) :
    (w.read L D h s).UB (w.read L D h' s')
      (Asymptotic.const L.U (w.cut.J.mass * (D.len * a + b * D.width))) := by
  refine (Probe.read_ub w.glob_typed _ _).weaken ?_
  let f := D.lid 0 h s
  let g := D.lid 0 h' s'
  have hf : Window 0 f := D.window_lid ..
  have hg : Window 0 g := D.window_lid ..
  have hi : Integrable (fun r => max (f r - g r) 0) logHaar := by
    have hf' : Integrable f logHaar := by simpa using hf.logIntegrable
    have hg' : Integrable g logHaar := by simpa using hg.logIntegrable
    exact (hf'.sub hg').sup (integrable_zero ..)
  rw [L.view_defect hf.toRadial hg.toRadial hi, ScaledModel.Shape.card_id, Nat.cast_one, one_mul,
    Asymptotic.const_le]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  rw [show D.len * a + b * D.width = ∫ r, D.lid 0 a b r - 0 ∂logHaar by
    rw [D.integral_lid _ _ _ h₀, sub_zero]]
  refine integral_mono hi (D.window_lid ..).logIntegrable fun r => ?_
  by_cases hr : r ∈ D
  · simp only [f, g, sub_zero, D.lid_of_mem _ _ _ hr]
    rw [max_eq_right (h₀ _ hr)]
    exact max_le (sub_le_iff_le_add'.mpr (max_le
        (add_nonneg (le_max_left ..) (h₀ _ hr))
        ((ht _ hr).trans (add_le_add_left (le_max_right ..) _))))
      (h₀ _ hr)
  · simp [f, g, D.lid_of_notMem _ _ _ hr]

theorem read_ub_top {a : ℝ} (ha : 0 ≤ a)
    (ht : ∀ r ∈ D, h + s/r ≤ (h' + s'/r) + a) :
    (w.read L D h s).UB (w.read L D h' s')
      (Asymptotic.const L.U (w.cut.J.mass * D.len * a)) := by
  rw [mul_assoc, ← add_zero (D.len * a), ← zero_mul D.width]
  exact w.read_ub_excess L (by simpa using fun _ _ => ha) (by simpa)

theorem read_ub (hh : h' ≤ h) :
    (w.read L D h s).UB (w.read L D h' s)
      (Asymptotic.const L.U (w.cut.J.mass * D.len * (h-h'))) :=
  w.read_ub_top L (sub_nonneg.mpr hh) (fun _ _ => (by ring : _ = _).le)

theorem read_ub_bot (hh : 0 ≤ h) (hs : 0 ≤ s) :
    (w.read L D h s).UB ⊥
      (Asymptotic.const L.U (w.cut.J.mass * (D.len * h + s * D.width))) := by
  rw [← w.read_zero L (D := D)]
  exact w.read_ub_excess L (fun _ hr => add_nonneg hh (div_nonneg hs (D.mem_pos hr).le))
    (by simp)

theorem interp_read_top {t H S : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hle : ∀ r ∈ D, H + S/r ≤ (1-t) * (h + s/r) + t * (h' + s'/r)) :
    Read.Interp t (w.read L D h s) (w.read L D h' s') (w.read L D H S) := by
  refine L.interp_view (D.window_lid ..).toRadial (D.window_lid ..).toRadial
    (D.window_lid ..).toRadial ht ?_ w.glob_typed
  intro r _
  by_cases hr : r ∈ D
  · simp only [D.lid_of_mem _ _ _ hr]
    have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    exact max_le
      (add_nonneg (mul_nonneg ht' (le_max_left ..)) (mul_nonneg ht.1 (le_max_left ..)))
      ((hle r hr).trans (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_right ..) ht')
        (mul_le_mul_of_nonneg_left (le_max_right ..) ht.1)))
  · simp [D.lid_of_notMem _ _ _ hr]

theorem interp_read {t H : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hle : H ≤ (1-t)*h + t*h') :
    Read.Interp t (w.read L D h s) (w.read L D h' s) (w.read L D H s) :=
  w.interp_read_top L ht fun _ _ => (add_le_add_left hle _).trans_eq (by ring)

end WindowPrice.Win

theorem ScaledModel.view_shift_lid [L.WindowLaws] {t : ℝ} (ht : 0 ≤ t)
    (c : Cut) (S : Shape) (D : Band) (h s : ℝ) :
    (L.view c S 0 (D.lid 0 h s)).shift (up t) =
      L.view c S 0 (D.lid 0 (h+t) s) ⊔ Probe.tap (up t) := by
  have e : (fun r => D.lid 0 h s r + t) =
      (fun r => max t (D.lid 0 (h+t) s r)) := by
    funext r
    by_cases hr : r ∈ D
    · simp only [D.lid_of_mem _ _ _ hr, ← max_add_add_right, zero_add,
        ← max_assoc, max_eq_left ht]
      rw [add_right_comm]
    · simp [D.lid_of_notMem _ _ _ hr, ht]
  rw [L.view_shift (D.window_lid ..).toRadial, zero_add, e,
    ← L.view_raise (D.window_lid ..).toRadial ht]

namespace WindowPrice
open Filter

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

theorem Win.raise_read [L.WindowLaws] (w : Win K A) {D : Band} {h s t : ℝ} (ht : 0 ≤ t) :
    (w.read L D h s).raise t = Read.raise ⊥ t ⊔ w.read L D (h+t) s := by
  refine Read.ext fun W x ha => ?_
  unfold read
  rw [World.sees_raise ht, World.sees_read w.glob_typed, World.sees_sup,
    World.sees_raise ht, World.sees_bot, World.sees_read w.glob_typed]
  apply and_congr_right
  intro hx
  rw [← World.has_shift (a := up t), World.shift_shift, neg_add_cancel, World.shift_zero,
    L.view_shift_lid ht, World.has_sup, World.has_tap]
  have hd : W.At (up t) x := by simpa [World.shift_at] using hx.zero
  exact ⟨fun h => ⟨ha, h.1⟩, fun h => ⟨h.2, ha.typed w.glob_typed, hd.map (fun j => L.glob j ∘ w.x)⟩⟩

theorem Tap.read_mono (t : Tap K A) {h h' : ℝ} (hh : h ≤ h') :
    t.read L h ≤ t.read L h' :=
  Read.tapMod_mono t.typed hh

theorem Tap.read_bot (t : Tap K A) {h : ℝ} (hh : h ≤ 0) :
    t.read L h = ⊥ :=
  Read.tapMod_nonpos t.typed hh

@[simp] theorem Tap.read_zero (t : Tap K A) : t.read L 0 = ⊥ :=
  t.read_bot L le_rfl

theorem Tap.read_le_tap (t : Tap K A) (h : ℝ) :
    t.read L h ≤ Read.tap (up h) (fun _ => t.x) :=
  Read.tapMod_le_tap t.typed

theorem Tap.raise_read (x : Tap K A) {h t : ℝ} (ht : 0 ≤ t) :
    (x.read L h).raise t = Read.raise ⊥ t ⊔ x.read L (h+t) :=
  Read.raise_tapMod x.typed ht

variable {Y : Type} [Finite Y] [Nonempty Y] {E : Env Y} {f : Y → X} (hf : E.Local A f)

theorem Tap.read_pull (t : Tap K A) (h : ℝ) :
    (t.pull hf).read L h = (t.read L h).comap (fun _ => f) :=
  (Read.comap_tapMod hf t.typed).symm

theorem Win.read_pull (w : Win K A) (D : Band) (h s : ℝ) :
    (w.pull hf).read L D h s = (w.read L D h s).comap (fun _ => f) :=
  (Read.comap_read (.of_forall fun _ => hf) w.glob_typed _).symm

theorem Cmd.read_pull (c : Cmd K A) (h : ℝ) :
    (c.pull hf).read L h = (c.read L h).comap (fun _ => f) := by
  cases c with
  | tap t => exact t.read_pull ..
  | win w D => exact w.read_pull ..

theorem Test.read_pull (t : Test K A) :
    (t.pull hf).read L = (t.read L).comap (fun _ => f) := by
  induction t using Test.induct with
  | zero =>
    rw [map_zero, read_zero, read_zero, Read.comap_bot (.of_forall fun _ => hf)]
  | run => rw [pull_run, read_run, read_run, Cmd.read_pull]
  | add a b ha hb =>
    rw [map_add, read_add, ha, hb, read_add, Read.comap_sup (.of_forall fun _ => hf)]

theorem Tap.interp_read (x : Tap K A) {t h h' H : ℝ} (hle : H ≤ (1-t)*h + t*h') :
    Read.Interp t (x.read L h) (x.read L h') (x.read L H) :=
  (Read.interp_tapMod x.typed rfl).mono le_rfl le_rfl (x.read_mono L hle)

variable [L.WindowLaws]

theorem Cmd.read_mono (c : Cmd K A) {h h' : ℝ} (hh : h ≤ h') :
    c.read L h ≤ c.read L h' := by
  cases c with
  | tap x => exact x.read_mono L hh
  | win w D => exact w.read_mono L hh le_rfl

theorem Cmd.interp_read (c : Cmd K A) {t h h' H : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hle : H ≤ (1-t)*h + t*h') :
    Read.Interp t (c.read L h) (c.read L h') (c.read L H) := by
  cases c with
  | tap x => exact x.interp_read L hle
  | win w D => exact w.interp_read L ht hle

theorem Cmd.raise_read (c : Cmd K A) {h t : ℝ} (ht : 0 ≤ t) :
    (c.read L h).raise t = Read.raise ⊥ t ⊔ c.read L (h+t) := by
  cases c with
  | tap x => exact x.raise_read L ht
  | win w D => exact w.raise_read L ht

end WindowPrice
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/Packet/Bounds.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Packet
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus WindowPrice

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A : Type} [Fintype A]
variable {v : FinPlace K} {κ : ℝ}
variable (P : Packet K q A) (L : ScaledModel v κ) [L.WindowLaws]
variable (a : A) (s : Slot K) {g h : ℝ}

theorem read_marker_le_tap :
    (P.marker a s h).read L ≤ Read.tap (up h) (fun _ => id) := by
  rw [P.read_marker]
  refine Finset.sup_le fun b _ => Finset.sup_le fun i _ => ?_
  refine ((P.markerWin a s b i).read_le_tap L le_rfl).trans (Read.le_iff.mpr ?_)
  intro W x hx
  rw [World.sees_tap] at hx ⊢
  exact ⟨hx.1, hx.2.map _⟩

theorem read_marker_zero :
    (P.marker a s 0).read L = ⊥ :=
  le_bot_iff.mp (by simpa using P.read_marker_le_tap L a s (h := 0))

theorem read_marker_mono (hle : g ≤ h) :
    (P.marker a s g).read L ≤ (P.marker a s h).read L := by
  rw [P.read_marker, P.read_marker]
  exact Finset.sup_mono_fun fun _ _ =>
    Finset.sup_mono_fun fun _ _ => Win.read_mono L _ hle le_rfl

theorem read_marker_ub (hle : g ≤ h) :
    ((P.marker a s h).read L).UB ((P.marker a s g).read L)
      (Asymptotic.const L.U (2 * q * P.angle.ω * (P.angle.leaf s.band).len * (h - g))) := by
  have hd : 2 * q * P.angle.ω * (P.angle.leaf s.band).len * (h - g) =
      ∑ b : Bool, ∑ _i : Fin q, (P.angle.side b).mass *
        (P.angle.leaf s.band).len * (h - g) := by
    simp only [Angle.mass_side, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]
  rw [P.read_marker, P.read_marker, hd, map_sum]
  refine Read.ub_finset_sup fun b _ => ?_
  rw [map_sum]
  exact Read.ub_finset_sup fun i _ => (P.markerWin a s b i).read_ub L hle

theorem read_markers_le_tap (slots : A → Multiset (Slot K)) :
    (P.markers slots h).read L ≤ Read.tap (up h) (fun _ => id) := by
  refine Read.le_iff.mpr fun _ _ hx => P.sees_markers_iff.mpr ⟨hx.assigns,
    fun _ _ _ => hx.mono (P.read_marker_le_tap L _ _)⟩

end OAI.NumberTheory.Beal.Packet

end
end
end

/- OAI/NumberTheory/Beal/WindowPrice/Standard.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

namespace WindowPrice
open Filter

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

theorem Test.exists_ub (t : Test K A) (v : FinPlace K) (κ : ℝ) :
    ∃ c, ∀ (L : ScaledModel v κ) [L.WindowLaws], (t.read L).UB ⊥ (Asymptotic.const L.U c) := by
  induction t using Test.induct2 with
  | zero =>
    refine ⟨0, fun L _ => ?_⟩
    rw [map_zero, read_zero]
    exact Read.ub_refl _
  | add a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c+d, fun L _ => by simpa using (hc L).sup (hd L)⟩
  | tap x h =>
    refine ⟨x.cut.I.width (fun _ => max h 0) * Real.log (Set.range x.x).ncard,
      fun L _ => ?_⟩
    rw [read_tap]
    refine Read.UB.mono ?_ (x.read_le_tap L h) le_rfl
    simpa [Asymptotic.mk_const] using Read.tap_ub (A := fun _ => A) (L := L.series) (up h) 0
      (.of_forall fun _ => x.typed)
  | win w D h =>
    refine ⟨w.cut.J.mass * (D.len * max h 0 + max (w.slope v κ) 0 * D.width), fun L _ => ?_⟩
    rw [read_win]
    exact (w.read_ub_bot L (le_max_right h _) (le_max_right (w.slope v κ) _)).mono
      (w.read_mono L (le_max_left ..) (le_max_left ..)) le_rfl

end WindowPrice

namespace ScaledModel
open WindowPrice

variable [L.WindowLaws] {X : Type} [Finite X] [Nonempty X] {A : Env X}

theorem const_testPrice (t : Test K A) :
    Asymptotic.const L.U (L.testPrice.cost t) = (t.read L).cost := by
  obtain ⟨c, hc⟩ := t.exists_ub v κ
  exact Asymptotic.const_st_of_nonneg (b := c) (t.read L).cost_nonneg
    (by simpa using (hc L).cost)

theorem testPrice_le {t t' : Test K A} (h : t.read L ≤ t'.read L) :
    L.testPrice.cost t ≤ L.testPrice.cost t' := by
  rw [← Asymptotic.const_le (u := L.U), const_testPrice, const_testPrice]
  exact Read.cost_mono h

omit [L.WindowLaws] in
theorem testPrice_congr {t t' : Test K A} (h : t.read L = t'.read L) :
    L.testPrice.cost t = L.testPrice.cost t' :=
  congrArg (fun r => Asymptotic.st (Read.cost r)) h

theorem testPrice_le_of_ub {t t' : Test K A} {c : ℝ}
    (h : (t.read L).UB (t'.read L) (Asymptotic.const L.U c)) :
    L.testPrice.cost t ≤ L.testPrice.cost t' + c := by
  rw [← Asymptotic.const_le (u := L.U), map_add, const_testPrice, const_testPrice]
  exact h.cost

end ScaledModel
end OAI.NumberTheory.Beal

end
end
end
