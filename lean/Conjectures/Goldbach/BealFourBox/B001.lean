import Mathlib
import Conjectures.Goldbach.BealFourBox.B000
import Conjectures.Goldbach.BealFourBox.W000

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Packet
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
@[simp] theorem cut_I : g.cut.I = g.all := rfl
@[simp] theorem cut_J : g.cut.J = g.mid := rfl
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
instance {K : Type} [Field K] {q : ℕ} (r : Leaf K q) : Fintype r.α := r.fin
instance {K : Type} [Field K] {q : ℕ} (r : Leaf K q) : Nonempty r.α := r.ne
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
theorem Slot.ext {K : Type} [Field K] [CharZero K] {x y : Slot K}
    (he : x.σ = y.σ) (hb : x.band = y.band) : x = y := by
  cases x
  cases y
  congr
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

-- OAI.NumberTheory.Beal.Packet.Laws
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
  congr 2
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

-- OAI.NumberTheory.Beal.NeutralSubstitution.Syntax
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open NumberField OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
structure Signals (K : Type) [Field K] [NumberField K] {X : Type} (A : Env X)
    (J : Type) where
  cut : Cut
  y : J → X → Fin 2 → 𝓞 K
  typed : ∀ j, A.Typed cut.I (y j)
  t : J → ℝ
namespace Signals
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J : Type} (Y : Signals K A J) (s : Spectral.Input K)
def Large : Prop :=
  (∀ j, s.band.width ≤ Y.t j) ∧ (∀ j v, (s.flag v).w / 2 ≤ Y.t j)
def arg (j : J) (i : Fin 2) : Tap K A where
  cut := Y.cut
  x a := Y.y j a i
  typed := (Y.typed j).post (fun v => v i)
  m := 0
def flagArg (F : Spectral.Flag) (j : J) (i : Fin 2) : Tap K A where
  cut := Y.cut
  x a := ∑ k, (F.mat i k : 𝓞 K) * Y.y j a k
  typed := (Y.typed j).post (fun v => ∑ k, (F.mat i k : 𝓞 K) * v k)
  m := 0
variable [Fintype J]
def taps (d : ℝ) : Test K A :=
  ∑ j, ∑ i, Test.tap (Y.arg j i) (Y.t j - d)
def flagTaps (F : Spectral.Flag) : Test K A :=
  ∑ j, ∑ i, Test.tap (Y.flagArg F j i)
    (Y.t j + if i = 0 then F.w / 2 else -(F.w / 2))
lemma only_taps (d : ℝ) : (Y.taps d).Taps := by simp [Test.Taps, taps]
lemma flag_only_taps (F : Spectral.Flag) : (Y.flagTaps F).Taps := by simp [Test.Taps, flagTaps]
end Signals
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end
