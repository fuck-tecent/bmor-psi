import Mathlib
import Conjectures.Goldbach.BealFourBox.B001
import Conjectures.Goldbach.BealFourBox.B002
import Conjectures.Goldbach.BealFourBox.B003
import Conjectures.Goldbach.BealFourBox.B007
import Conjectures.Goldbach.BealFourBox.C000
import Conjectures.Goldbach.BealFourBox.C001
import Conjectures.Goldbach.BealFourBox.F001
import Conjectures.Goldbach.BealFourBox.H000
import Conjectures.Goldbach.BealFourBox.L005
import Conjectures.Goldbach.BealFourBox.W001
import Conjectures.Goldbach.BealFourBox.W002
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.SpectralBound.CostBounds
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.SpectralBound
open ProbeCalculus WindowPrice Cone Filter Profile
section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
def Afford (R B : Read L A) (d : ℝ) : Prop :=
  R.UB B (Asymptotic.const u d)
namespace Afford
variable {R R' B B' : Read L A} {d d' : ℝ}
theorem mono (h : Afford R B d) (hr : R' ≤ R) (hb : B ≤ B') :
    Afford R' B' d :=
  Read.UB.mono h hr hb
theorem weaken (h : Afford R B d) (hle : d ≤ d') :
    Afford R B d' :=
  Read.UB.weaken h (Asymptotic.const_le.mpr hle)
theorem trans (h : Afford R B d) (h' : Afford B B' d') : Afford R B' (d+d') := by
  unfold Afford
  rw [map_add]
  exact Read.UB.trans h h'
theorem attach (h : Afford R B d) : Afford (R ⊔ B) B d :=
  (Read.UB.sup_right h B).mono le_rfl (sup_le le_rfl le_rfl)
variable {J : Type*} [Fintype J] {f : J → Read L A}
theorem sum {c : J → ℝ} (h : ∀ j, Afford (f j) B (c j)) :
    Afford (Finset.univ.sup f) B (∑ j, c j) := by
  unfold Afford
  rw [map_sum]
  exact (Read.ub_finset_sup (fun j _ => h j)).mono le_rfl (Finset.sup_le (fun _ _ => le_rfl))
theorem many (h : ∀ j, Afford (f j) B d) :
    Afford (Finset.univ.sup f) B (Fintype.card J * d) := by
  simpa using sum h
theorem one {a : ℝ} (h : ∀ j, Afford (f j) B d)
    (h' : ∃ j, Afford (f j) B (d - a)) :
    Afford (Finset.univ.sup f) B (Fintype.card J * d - a) := by
  classical
  obtain ⟨j,hj⟩ := h'
  have hs := sum (B := B) (f := f) (c := fun i => d - if i = j then a else 0) (by
    intro i
    split
    · exact ‹i = j› ▸ hj
    · simpa using h i)
  simpa [Finset.sum_sub_distrib] using hs
variable {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {I : Sector} {g : ∀ i, X i → Y i}
theorem read (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (P Q : Probe L I Y) (hle : P.defect Q ≤ Asymptotic.const u d)
    (hq : ∀ (W : World L) (x : W.Val X), W.Sees B x → W.Has Q (fun i w => g i (x i w))) :
    Afford (P.read g) B d :=
  ((Probe.read_ub hg P Q).mono le_rfl <| Read.le_iff.mpr fun W x hx =>
    (World.sees_read hg).mpr ⟨hx.assigns,hq W x hx⟩).weaken hle
theorem base (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (P : Probe L I Y) (hp : Probe.tap 0 ≤ P) (hc : P.cap 0 = Asymptotic.const u d) :
    Afford (A := A) (P.read g) ⊥ d := by
  unfold Afford
  rw [← hc, ← Probe.defect_tap_right hp]
  exact Probe.read_ub_bot hg P
end Afford
end
open NumberField OAI.NumberTheory.Transcendence.Arith MeasureTheory
theorem Afford.win {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {L : ScaledModel v κ} [L.WindowLaws] {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (w : Win K A) (D : Band) {h : ℝ} (hh : 0 ≤ h)
    {B : Read L.series (fun _ => A)}
    {g : ℝ → ℝ} (hg : Window 0 g) (hle : ∀ r, 0 < r → g r ≤ D.up 0 h r)
    (hs : ∀ (W : World L.series) x, W.Sees B x →
      L.RealizesProfile W w.cut g (fun i ω => w.x (x i ω))) :
    Afford (w.read L D h 0) B (w.cut.J.mass * (D.len * h - ∫ r, g r ∂logHaar)) := by
  rw [Win.read, Band.lid_zero]
  refine read w.glob_typed _ (L.view w.cut Shape.id 0 g) ?_ (fun W x hx => (hs W x hx).has)
  have hc := L.view_cap_up (c := w.cut) (a := 0) (t := h) D
  rw [up_zero, max_eq_right hh, sub_zero, Probe.cap_zero] at hc
  rw [Probe.defect_of_ge (L.view_mono hg.toRadial (D.window_up ..).toRadial hle),
    hc, ← Probe.cap_zero, L.view_cap_zero hg, Shape.card_id, Nat.cast_one, one_mul,
    ← map_sub, mul_assoc, ← mul_sub]
end OAI.NumberTheory.Beal.SpectralBound
end
end
end

-- OAI.NumberTheory.Beal.Packet.Sees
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

-- OAI.NumberTheory.Beal.SpectralBound.ShallowMarkers
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.SpectralBound
open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}
namespace Cell
variable (L : ScaledModel v S.κ) (l : ℝ) (j : A × Fin q) (b : Bool)
def win (i : Letter s.m) (o : Slot K) : Read L.series (fun _ => S.P.env) :=
  (S.P.markerWin (j.1,i) o b j.2).read L (S.P.angle.leaf o.band) l 0
def live : Read L.series (fun _ => S.P.env) :=
  Finset.univ.sup fun τ : Gal(K/ℚ) =>
    win L l j b (.inl (.inl (s.slot τ))) ⟨τ, S.band⟩
def full : Read L.series (fun _ => S.P.env) :=
  (Finset.univ.sup fun o : S.old j.1 =>
    Finset.univ.sup fun i => win L l j b i o) ⊔ live L l j b
theorem shallow_le (ht : 0 < S.top) :
    (shallow S l).read L ≤ Finset.univ.sup fun j => Finset.univ.sup fun b => full L l j b := by
  rw [shallow, State.marks, S.oldMarks_eq_sum, S.newMarks_eq_sum]
  simp only [map_add, map_sum, Packet.scale_marker, div_mul_cancel₀ _ ht.ne',
    Test.read_add, Test.read_sum, Packet.read_marker, sup_le_iff, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left]
  constructor
  · intro x o i b k
    refine Finset.le_sup_of_le (Finset.mem_univ (x,k)) (Finset.le_sup_of_le
      (Finset.mem_univ b) (le_sup_of_le_left (Finset.le_sup_of_le
        (Finset.mem_univ o) (Finset.le_sup_of_le (Finset.mem_univ i) le_rfl))))
  · intro x τ b k
    refine Finset.le_sup_of_le (Finset.mem_univ (x,k)) (Finset.le_sup_of_le
      (Finset.mem_univ b) (le_sup_of_le_right (Finset.le_sup_of_le
        (Finset.mem_univ τ) le_rfl)))
def limit (S : State s q A) (l : ℝ) :=
  (s.band.len + 3 * S.P.angle.η) * l
structure Plan (d : ℝ) (coupon : Slot K → ℝ) : Prop where
  live_cost (j : A × Fin q) (b : Bool) :
    Afford (live L l j b) ⊥ (S.P.angle.ω * (Module.finrank ℚ K * limit S l - d))
  use_coupon (j : A × Fin q) (b : Bool) (o : Slot K) (hlen : o.band.len = s.band.len) :
    ∃ i, Afford (win L l j b i o) (live L l j b)
      (S.P.angle.ω * (limit S l - coupon o))
omit [Fintype A] in
private theorem length_limit (hl : 0 ≤ l) (o : Slot K)
    (hlen : o.band.len = s.band.len) :
    (S.P.angle.leaf o.band).len * l ≤ limit S l := by
  apply mul_le_mul_of_nonneg_right _ hl
  rw [← hlen]
  exact S.P.angle.leaf_len_le _
theorem win_save [L.WindowLaws] (hl : 0 ≤ l) (i : Letter s.m) (o : Slot K)
    (hlen : o.band.len = s.band.len)
    {B : Read L.series (fun _ => S.P.env)}
    {g : ℝ → ℝ} (hg : Window 0 g)
    (hle : ∀ r, 0 < r → g r ≤ (S.P.angle.leaf o.band).up 0 l r)
    (hs : ∀ (W : World L.series) x, W.Sees B x →
      L.RealizesProfile W (.full (S.P.angle.side b)) g
        (o.σ⁻¹ • fun n w => S.P.sig (j.1,i) b j.2 (x n w))) :
    Afford (win L l j b i o) B (S.P.angle.ω * (limit S l - ∫ r, g r ∂logHaar)) := by
  refine (Afford.win _ _ hl hg hle hs).weaken ?_
  simp only [Packet.markerWin, Win.marker, Cut.full, Angle.mass_side]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (length_limit l hl o hlen) _) S.P.angle.omega_pos.le
variable [L.WindowLaws]
theorem win_full (hl : 0 ≤ l) (i : Letter s.m) (o : Slot K)
    (hlen : o.band.len = s.band.len) :
    Afford (win L l j b i o) ⊥ (S.P.angle.ω * limit S l) := by
  refine Afford.weaken (Win.read_ub_bot L _ hl le_rfl) ?_
  simp only [Packet.markerWin, Win.marker, Cut.full, Angle.mass_side, zero_mul, add_zero]
  exact mul_le_mul_of_nonneg_left (length_limit l hl o hlen) S.P.angle.omega_pos.le
namespace Plan
variable {L l} {z : Scene s} {m : ℕ} {H : ℝ} {d : ℝ} {coupon : Slot K → ℝ}
variable (h : Plan L l d coupon) (hl : 0 ≤ l) (hr : Ready z S m H)
include h hl hr
private theorem old_cost (o : S.old j.1) :
    Afford (Finset.univ.sup fun i => win L l j b i o) (live L l j b)
      (S.P.angle.ω * (Fintype.card (Letter s.m) * limit S l - coupon o)) := by
  have hlen := hr.len _ _ (show o.1 ∈ _ from Multiset.coe_mem)
  rw [mul_sub, mul_left_comm]
  refine Afford.one (fun i => (win_full L l j b hl i o hlen).mono le_rfl bot_le) ?_
  rw [← mul_sub]
  exact h.use_coupon j b o hlen
private theorem full_cost :
    Afford (full L l j b) ⊥
      (S.P.angle.ω * ((Multiset.card (S.old j.1) * (Fintype.card (Letter s.m) * limit S l)
        - ∑ o : S.old j.1, coupon o) + (Module.finrank ℚ K * limit S l - d))) := by
  rw [mul_add]
  refine Afford.trans (Afford.attach ?_) (h.live_cost j b)
  rw [← Multiset.card_coe, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Afford.sum (h.old_cost j b hl hr)
theorem bound [Nonempty A] :
    S.cost L.testPrice (shallow S l) ≤
      capAt S l - 2*d - 2 * 𝔼 x, ∑ o : S.old x, coupon o := by
  rw [State.cost, div_le_iff₀' hr.denom_pos, ← Asymptotic.const_le (u := L.U), L.const_testPrice]
  have ub := Afford.sum fun j => Afford.many fun b => h.full_cost j b hl hr
  have ua := ub.mono (shallow_le L l hr.top_pos) le_rfl
  have uc := Read.UB.cost ua
  rw [Read.cost_bot, zero_add] at uc
  refine uc.trans (Asymptotic.const_le.mpr (le_of_eq ?_))
  rw [Fintype.card_bool, Nat.cast_ofNat, ← Finset.mul_sum]
  let old := (Fintype.card (Letter s.m) : ℝ) * limit S l
  let net := (Module.finrank ℚ K : ℝ) * limit S l - d
  let rebate (x : A) := ∑ o : S.old x, coupon o
  rw [S.sum_j_denom (fun x => Multiset.card (S.old x) * old - rebate x + net)]
  dsimp only [old, net, rebate]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty, ← Finset.expect_mul, ← State.h]
  unfold capAt limit
  ring
end Plan
end Cell
end OAI.NumberTheory.Beal.SpectralBound
end
end
end

-- OAI.NumberTheory.Beal.SpectralBound.Markers
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.SpectralBound
open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}
open Cell
variable {z : Scene s} {m : ℕ} {H : ℝ}
section Far
variable [IsGalois ℚ K] [JetAPI K]
    (L : ScaledModel v S.κ) [L.WindowLaws]
private theorem far_plan (hu : v.abv (discr K) = 1) :
    Plan L (Echo.depth s.band v.resPrime) 0
      (fun o => Echo.amount s.band S.κ o.band v.resPrime) := by
  have hl := (Echo.depth_pos s.band v.resPrime).le
  constructor
  · intro j b
    rw [sub_zero, mul_left_comm, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
    exact Afford.many fun _ => win_full L _ j b hl _ _ (s.band.len_scale _ S.κ_pos)
  · intro j b o hlen
    let τ := o.σ * frob v
    refine ⟨.inl (.inl (s.slot τ)), win_save L _ j b hl _ o hlen
      (Echo.window _ S.κ_pos _ _) (fun r _ => Echo.le_old _ S.κ_pos _ _ _ r) ?_⟩
    intro W x hx
    have h := (World.sees_finset_sup.mp hx).2 τ (Finset.mem_univ _)
    rw [win, Win.sees_read, Band.lid_zero] at h
    rw [show o.σ⁻¹ = frob v * τ⁻¹ by simp [τ], mul_smul]
    have hw := Echo.window s.band S.κ_pos o.band v.resPrime
    refine JetAPI.realizesProfile_frob S.κ_pos hu hw (fun _ => Echo.low _ S.κ_pos _ _) ?_
    exact h.2.mono (Band.window_up ..).toRadial
      (hw.dilate (Echo.p_pos _)).toRadial (fun r _ => Echo.le_new _ S.κ_pos _ _ _ r)
theorem far_lab [Nonempty A] (hv : v ∉ z.small) (hr : Ready z S m H) :
    S.cost L.testPrice (shallow S (Echo.depth s.band v.resPrime)) ≤
      capAt S (Echo.depth s.band v.resPrime) - S.rebate v.resPrime := by
  simpa only [State.rebate, mul_zero, sub_zero] using
    (far_plan L (z.covers.disc v hv)).bound (Echo.depth_pos ..).le hr
end Far
section Near
open MeasureTheory
variable [IsGalois ℚ K] (L : ScaledModel v S.κ) [L.WindowLaws]
private theorem live_near (hz : Prepared z) (hv : v ∈ z.small)
    (j : A × Fin q) (b : Bool) :
    Afford (live L z.low j b) ⊥
      (S.P.angle.ω * (Module.finrank ℚ K * limit S z.low - 2*z.loss v)) := by
  have hk := S.κ_pos
  obtain ⟨p⟩ := hz.leaf _ hv L hk (S.P.angle.side b)
  let f (i : s.Rows) := S.P.sig (j.1, .inl (.inl i)) b j.2
  let y (_ : L.ι) (x : S.P.Assign) (i : s.Rows) := modO p.N (f i x)
  have ty : ∀ᶠ n in L.U, S.P.env.Typed (S.P.angle.side b) (y n) :=
    .of_forall fun _ _ _ h => funext fun _ => congrArg _ (S.P.typed_sig _ _ _ h)
  let R : Read L.series (fun _ => S.P.env) := p.probe.read y
  have base : Afford R ⊥
      (S.P.angle.ω * (Module.finrank ℚ K * s.band.len * z.low - 2*z.loss v)) :=
    Afford.base ty p.probe p.floor (by rw [p.cap, Angle.mass_side])
  let D := s.band.scale (S.κ/2) (by positivity)
  have hi : ∫ r, D.up 0 z.low r ∂logHaar = s.band.len * z.low := by
    simpa only [max_eq_right z.low_pos.le, sub_zero, D, Band.len_scale] using D.integral_up 0 z.low
  have hle (r) (hr : 0 < r) :
      D.up 0 z.low r ≤ (S.P.angle.leaf S.band).up 0 z.low r := by
    by_cases hd : r ∈ D
    · rw [D.up_of_mem _ _ hd, Band.up_of_mem]
      apply S.P.angle.mem_leaf_of_double
      rw [State.band, Band.mem_scale, show 2*r/S.κ = r/(S.κ/2) by field_simp]
      exact (Band.mem_scale ..).mp hd
    · rw [D.up_of_notMem _ _ hd]; exact (Band.window_up ..).le hr
  have savingBound : Afford (live L z.low j b) R
      (Module.finrank ℚ K * (S.P.angle.ω * (limit S z.low - s.band.len * z.low))) := by
    rw [← hi, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
    refine Afford.many fun τ => win_save L _ _ _ z.low_pos.le _ _ (s.band.len_scale _ hk)
      (D.window_up _ _) hle ?_
    intro W x hx
    obtain ⟨ha,hp⟩ := (World.sees_read ty).mp hx
    exact p.supply (fun i n w => f i (x n w))
      (fun _ => ha.typed (.of_forall fun _ => S.P.typed_sig ..))
      (fun i => ha.zero.map (fun _ => f i)) hp τ
  exact (savingBound.trans base).weaken (le_of_eq (by ring))
theorem near_lab [Nonempty A] (hz : Prepared z) (hv : v ∈ z.small) (hr : Ready z S m H) :
    S.cost L.testPrice (shallow S z.low) ≤ capAt S z.low - 4*z.loss v := by
  have plan : Plan L z.low (2*z.loss v) (fun _ => 0) := by
    refine ⟨live_near L hz hv, ?_⟩
    intro j b o hlen
    simp only [sub_zero]
    exact ⟨.inl (.inr 0), (win_full L _ _ _ z.low_pos.le _ _ hlen).mono le_rfl bot_le⟩
  rw [show 4*z.loss v = 2*(2*z.loss v) by ring]
  simpa using plan.bound z.low_pos.le hr
end Near
end OAI.NumberTheory.Beal.SpectralBound
end
end
end

-- OAI.NumberTheory.Beal.SpectralBound.Local
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.SpectralBound
open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}
theorem Scene.flagH_mem (z : Scene s) (i : Coord s.m) :
    flagH s z.U z.t v i ∈ Set.Icc 0 z.U :=
  Act.mix_h_mem s v (sub_nonneg.mpr (z.flag_lt v).le) (z.flag_add_lt v).le (.inl i)
open Matrix
variable {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
def Tapped (W : World L.series) (c : Cut) (d : ℝ) (m : ℕ) {J : Type}
    (x : W.Val (fun _ => J → 𝓞 K)) : Prop :=
  ∀ i, W.HasTapMod c d m (fun n w => x n w i)
def Flagged (W : World L.series) (z : Scene s) (c : Cut) (d : ℝ)
    (x : W.Val (fun _ => Coord s.m → 𝓞 K)) : Prop :=
  ∀ i, W.HasTapMod c (d + flagH s z.U z.t v i) 0
    (fun n w => (cipherFlag s v *ᵥ x n w) i)
variable {z : Scene s} {c : Cut} {d : ℝ} {m : ℕ}
section
variable {x y : W.Val (fun _ => Coord s.m → 𝓞 K)}
theorem Tapped.left (h : Tapped W c d m (x+y)) (hy : Tapped W c d m y) :
    Tapped W c d m x := by
  rw [← add_sub_cancel_right x y]
  exact fun i => (h i).sub (hy i)
theorem Flagged.left (h : Flagged W z c d (x+y)) (hy : Flagged W z c d y) :
    Flagged W z c d x := by
  rw [← add_sub_cancel_right x y]
  intro i
  simp only [Pi.sub_apply, mulVec_sub]
  exact (h i).sub (hy i)
theorem Flagged.basal (h : Flagged W z c d x) : Tapped W c d 0 x :=
  (World.hasTapMod_mulVec_iff (cipherFlag_unit s v)).mp
    (fun i => (h i).mono (le_add_of_nonneg_right (z.flagH_mem i).1))
theorem flagged_iff :
    Flagged W z c d x ↔
      (∀ i, W.HasTapMod c (d + z.U) 0 (fun n w => cipherVal s (x n w) i)) ∧
        (∀ i, W.HasTapMod c (d + flagH s z.U z.t v (.inr i)) 0
          (fun n w => flagVal s v (x n w) i)) := by
  simp only [Flagged, cipherFlag_mulVec, Sum.forall]
  rfl
theorem flagged_of_at (ht : W.Typed c.I x) (hf : W.At 0 x)
    {H : ℝ} (ha : W.At (up H) x) (hle : d + z.U ≤ H) :
    Flagged W z c d x := by
  intro i
  let f := fun p => (cipherFlag s v *ᵥ p) i
  exact World.hasTapMod_of_at (ht.map (fun _ => f)) (hf.map (fun _ => f))
    (ha.map (fun _ => f)) (fun _ _ => by
      simpa using (add_le_add_right (z.flagH_mem (v := v) i).2 d).trans hle)
end
variable {J : Type}
def residue (m : ℕ) : (J → 𝓞 K) →+ (J → ModO K m) where
  toFun x i := modO m (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _
theorem Tapped.dvd {x : W.Val (fun _ => J → 𝓞 K)} (h : Tapped W c d 0 x) :
    Tapped W c d m x := fun i => (h i).dvd (dvd_zero _)
variable [NeZero m]
theorem tapped_iff [Finite J] {x : W.Val (fun _ => J → 𝓞 K)}
    (ht : W.Typed c.I x) (hf : W.At 0 x) :
    Tapped W c d m x ↔ W.Has (Probe.mask (I := c.I) c.J 0 (up d))
      (fun n w => residue m (x n w)) := by
  rw [World.has_mask_pi c.le]
  exact forall_congr' fun i => World.hasTapMod_iff_mod
    (ht.map (fun _ a => a i)) (hf.map (fun _ a => a i))
section
variable {x y : W.Val (fun _ => Coord s.m → 𝓞 K)} {hk : 0 < κ}
theorem Flagged.flagOverlap
    (P : L.FlagOverlap hk s c d z.t z.U (z.loss v) m)
    (h : Flagged W z c d (x + y)) (hy : Tapped W c d 0 y)
    (feed : ∀ τ, L.Feeds W c ⟨τ, s.band.scale κ hk⟩ (d+z.U)
      (fun n w => x n w (.inl (s.slot τ)))) :
    W.Has (P.probe.focus c.I 0) (fun n w => residue m (y n w)) := by
  have hx := P.by_marker (fun i n w => x n w i) (h.basal.left hy) feed
  suffices hp : W.Has (P.probe.focus c.I 0) (fun n w => residue m ((x + y) n w)) by
    rw [← add_sub_cancel_left x y]
    simp only [Pi.sub_apply, map_sub]
    exact hp.sub hx
  obtain ⟨hc,hf⟩ := flagged_iff.mp h
  refine P.by_taps (fun i n w => (x+y) n w i) h.basal ?_ ?_ ?_
  · intro i
    apply (hc i).congr
    refine .of_forall fun n => funext fun w => ?_
    simp only [cipherVal, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply]
  · apply (hf 0).congr
    refine .of_forall fun n => funext fun w => ?_
    simp only [flagVal, Finset.sum_apply, Pi.smul_apply]
  · apply (hf 1).congr
    refine .of_forall fun n => funext fun w => ?_
    simp only [flagVal, Finset.sum_apply, Pi.smul_apply]
end
end OAI.NumberTheory.Beal.SpectralBound
end
end
end

-- OAI.NumberTheory.Beal.SpectralBound.Evaluation
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.SpectralBound
open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}
namespace Eval
variable {L : ScaledModel v S.κ} {W : World L.series}
  {x y : W.Val (fun _ => S.P.Assign)}
  {z : Scene s} {m : ℕ} {H : ℝ}
def X (W : World L.series) (j : A × Fin q) (x : W.Val (fun _ => S.P.Assign)) :
    W.Val (fun _ => Coord s.m → 𝓞 K) := fun n w => S.X j (x n w)
def Z (W : World L.series) (j : A × Fin q) (x : W.Val (fun _ => S.P.Assign)) :
    W.Val (fun _ => Coord s.m → 𝓞 K) := fun n w => S.Z j (x n w)
open Calibration.State (archive flagTest mixTest)
theorem sees_archive :
    W.Sees (S.archive.read L) x ↔
      W.Sees (S.oldMarks.read L) x ∧
      (∀ j, Tapped W S.P.angle.cut (S.d j.1) 0 (X W j x)) ∧
      (∀ j, Tapped W S.P.angle.cut (S.d j.1) 0 (Z W j x)) := by
  rw [archive, Test.read_add, World.sees_sup, State.sees_taps]
  apply and_congr_right
  intro hx
  rw [and_iff_right hx.assigns, ← forall_and]
  refine forall_congr' fun j => ?_
  rw [Sum.forall]
  simp only [State.resp_idle]
  simp only [Act.idle, add_zero]
  rfl
theorem sees_idle_reserve (hx : W.Assigns (fun _ => S.P.env) x) :
    W.Sees ((S.reserve .idle m H).read L) x ↔
      ∀ j, Tapped W S.P.angle.cut H m (X W j x) ∧ Tapped W S.P.angle.cut H m (Z W j x) := by
  rw [State.sees_reserve, and_iff_right hx]
  refine forall_congr' fun j => ?_
  rw [Sum.forall]
  simp only [State.resp_idle]
  rfl
theorem sees_mix :
    W.Sees ((S.mixTest z.U z.t v).read L) x ↔
      W.Sees (S.oldMarks.read L) x ∧ W.Sees (S.newMarks.read L) x ∧
      (∀ j, Flagged W z S.P.angle.cut (S.d j.1) (X W j x + Z W j x)) ∧
      (∀ j, Tapped W S.P.angle.cut (S.d j.1) 0 (Z W j x)) := by
  rw [mixTest, State.marks, add_assoc, Test.read_add, World.sees_sup]
  refine and_congr_right fun hx => ?_
  rw [Test.read_add, World.sees_sup, State.sees_taps, and_iff_right hx.assigns]
  refine and_congr_right fun _ => ?_
  rw [← forall_and]
  refine forall_congr' fun j => ?_
  rw [Sum.forall]
  simp only [State.resp_mix, ← cipherFlag_mulVec]
  simp only [Act.mix, Sum.elim_inl, Sum.elim_inr, add_zero]
  rfl
theorem sees_flag :
    W.Sees ((S.flagTest z.U z.t v).read L) x ↔
      W.Sees (S.oldMarks.read L) x ∧ W.Sees (S.newMarks.read L) x ∧
      (∀ j, Flagged W z S.P.angle.cut (S.d j.1) (X W j x)) ∧
      (∀ j, Tapped W S.P.angle.cut (S.d j.1) 0 (Z W j x)) := by
  rw [flagTest, State.neutralTest, add_assoc, State.lockTest, add_right_comm _ (∑ _, _) _,
    S.flagTaps_eq z.U, State.marks, add_assoc, Test.read_add, World.sees_sup]
  refine and_congr_right fun hx => ?_
  simp only [Test.read_add, World.sees_sup, Test.read_sum, World.sees_finset_sup,
    State.sees_ask, hx.assigns, true_and, Finset.mem_univ, forall_true_left,
    flagged_iff, forall_and]
  rfl
theorem archive_unswap
    (hx : W.Assigns (fun _ => S.P.env) x)
    (h₁ : W.Sees (S.archive.read L) (fun n w => S.splice (x n w) (y n w)))
    (h₂ : W.Sees (S.archive.read L) (fun n w => S.splice (y n w) (x n w))) :
    W.Sees (S.archive.read L) x := by
  rw [sees_archive, State.oldMarks, Packet.sees_markers] at h₁ h₂ ⊢
  refine ⟨⟨hx,?_⟩, h₁.2.1, h₂.2.2⟩
  rintro ⟨a,i|i⟩
  · exact h₁.1.2 (a,.inl i)
  · exact h₂.1.2 (a,.inr i)
theorem new_unswap
    (hx : W.Assigns (fun _ => S.P.env) x)
    (h : W.Sees (S.newMarks.read L) (fun n w => S.splice (x n w) (y n w))) :
    W.Sees (S.newMarks.read L) x := by
  simp only [State.newMarks_eq_sum, Test.read_sum, World.sees_finset_sup,
    Packet.sees_marker] at h ⊢
  exact ⟨hx, fun a ha => ⟨hx, fun τ ht => ⟨hx, ((h.2 a ha).2 τ ht).2⟩⟩⟩
theorem feeds_scaled {r t : ℝ}
    (h : W.Sees ((S.newMarks.scale r).read L) x)
    (j : A × Fin q) (le : 4*t ≤ r*S.top) (τ : Gal(K/ℚ)) :
    L.Feeds W S.P.angle.cut ⟨τ,S.band⟩ t
      (fun n w => S.X j (x n w) (.inl (s.slot τ))) := by
  simp only [State.newMarks_eq_sum, map_sum, Packet.scale_marker, Test.read_sum,
    World.sees_finset_sup, Packet.sees_marker] at h
  unfold State.X State.primed
  refine ScaledModel.Feeds.pointwise_sum fun a _ => ?_
  exact (S.P.feeds_out x (a,.inl (.inl (s.slot τ))) le
    (((h.2 a (Finset.mem_univ _)).2 τ (Finset.mem_univ _)).2) _).smul _
theorem archive_of_mix (h : W.Sees ((S.mixTest z.U z.t v).read L) x) :
    W.Sees (S.archive.read L) x := by
  obtain ⟨ho, -, hf,hz⟩ := sees_mix.mp h
  exact sees_archive.mpr ⟨ho, fun j => (hf j).basal.left (hz j), hz⟩
theorem flag_unswap
    (hr : Ready z S m H)
    (hx : W.Assigns (fun _ => S.P.env) x)
    (hy : W.Assigns (fun _ => S.P.env) y)
    (h₁ : W.Sees ((S.mixTest z.U z.t v).read L) (fun n w => S.splice (x n w) (y n w)))
    (h₂ : W.Sees (S.archive.read L) (fun n w => S.splice (y n w) (x n w)))
    (ha : W.At (up H) y) :
    W.Sees ((S.flagTest z.U z.t v).read L) x := by
  obtain ⟨ho, -, hz⟩ := sees_archive.mp (archive_unswap hx (archive_of_mix h₁) h₂)
  obtain ⟨-, hn,hf,-⟩ := sees_mix.mp h₁
  exact sees_flag.mpr ⟨ho, new_unswap hx hn, fun j => (hf j).left (flagged_of_at
    (hy.typed (.of_forall fun _ => S.P.typed (S.Z j))) (hy.zero.map (fun _ => S.Z j))
    (ha.map (fun _ => S.Z j)) (hr.ceil _)), hz⟩
end Eval
end OAI.NumberTheory.Beal.SpectralBound
end
end
end

-- OAI.NumberTheory.Beal.SpectralBound.Reserve
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.SpectralBound
open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}
namespace Eval
open Real
variable {L : ScaledModel v S.κ} {W : World L.series}
  {x y : W.Val (fun _ => S.P.Assign)}
  {z : Scene s} {m : ℕ} [NeZero m] {H : ℝ}
abbrev Middle (L : ScaledModel v S.κ) (m : ℕ) [NeZero m] :=
  Probe L.series S.P.angle.mid (fun _ => Coord s.m → ModO K m)
def peek (Q : Middle L m) (f : S.P.Assign → Coord s.m → 𝓞 K) :
    Read L.series (fun _ => S.P.env) :=
  (Q.focus S.P.angle.all 0).read (fun _ x => residue m (f x))
theorem sees_peek (Q : Middle L m) (f : S.P.Assign → Coord s.m → 𝓞 K) :
    W.Sees (peek Q f) x ↔
      W.Assigns (fun _ => S.P.env) x ∧
      W.Has (Q.focus S.P.angle.all 0) (fun n w => residue m (f (x n w))) :=
  World.sees_read (.of_forall fun _ => S.P.typed _)
theorem sees_peek_tap (hx : W.Assigns (fun _ => S.P.env) x)
    (f : S.P.Assign → Coord s.m → 𝓞 K) :
    W.Sees (peek (Probe.tap (up H) : Middle L m) f) x ↔
      Tapped W S.P.angle.cut H m (fun n w => f (x n w)) := by
  rw [sees_peek, and_iff_right hx]
  exact (tapped_iff (c := S.P.angle.cut) (hx.typed (.of_forall fun _ => S.P.typed f))
    (hx.zero.map (fun _ => f))).symm
def allowance (S : State s q A) (m : ℕ) (d H : ℝ) :=
  ∑ _ : Coord s.m,
    S.P.angle.ω * ((H - d) * (Module.finrank ℚ K * log m))
omit [Fintype A] in
private theorem cap_allowance (d H : ℝ) :
    (Probe.tap (up H) : Middle L m).cap (up d) = Asymptotic.const L.U (allowance S m d H) := by
  rw [Probe.cap, Probe.len_tap, Probe.len_tap, Asymptotic.mk_const, Asymptotic.mk_const,
    ← map_sub, Nat.card_fun, ModO.card, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow,
    Sector.dot_up, Sector.dot_up, Angle.mass_mid, Nat.card_eq_fintype_card,
    allowance, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  ring
private theorem peek_upgrade (Q : Middle L m)
    (hle : Q ≤ Probe.tap (up H)) {d gain : ℝ}
    (hc : Asymptotic.const L.U gain ≤ Q.cap (up d))
    (f : S.P.Assign → Coord s.m → 𝓞 K) :
    Afford (peek (Probe.tap (up H) : Middle L m) f) (peek Q f) (allowance S m d H - gain) := by
  unfold Afford peek
  refine (Probe.read_ub (.of_forall fun _ => S.P.typed _) _ _).weaken ?_
  rw [Probe.defect_focus _ _ _ S.P.angle.mid_le, Probe.defect_of_ge hle,
    map_sub, ← cap_allowance]
  unfold Probe.cap at *
  exact le_sub_comm.mp (by rwa [sub_sub_sub_cancel_left])
abbrev Doors (z : Scene s) (L : ScaledModel v S.κ) (m : ℕ) [NeZero m] :=
  ∀ j : A × Fin q, L.FlagOverlap S.κ_pos s S.P.angle.cut (S.d j.1) z.t z.U (z.loss v) m
variable (P : Doors z L m)
def reserveReading : Read L.series (fun _ => S.P.env) :=
  S.archive.read L ⊔ Finset.univ.sup fun j => peek (P j).probe (S.Z j)
private theorem archive_le_reserveReading : S.archive.read L ≤ reserveReading P := le_sup_left
private theorem up_X (hr : Ready z S m H) (j : A × Fin q) :
    Afford (peek (Probe.tap (up H) : Middle L m) (S.X j)) (reserveReading P)
      (allowance S m (S.d j.1) H) := by
  let d := S.d j.1
  have hle : d ≤ H := (le_add_of_nonneg_right z.U_pos.le).trans (hr.ceil _)
  rw [← sub_zero (allowance ..)]
  refine (peek_upgrade (Probe.tap (up d))
    (Probe.tap_mono (by simp [hle])) (by simp [Probe.cap, d]) _).mono le_rfl ?_
  refine le_trans ?_ (archive_le_reserveReading P)
  exact Read.le_iff.mpr fun W x hx => (sees_peek_tap hx.assigns (S.X j)).mpr
    ((sees_archive.mp hx).2.1 j).dvd
private theorem up_Z (hr : Ready z S m H) (j : A × Fin q) :
    Afford (peek (Probe.tap (up H) : Middle L m) (S.Z j)) (reserveReading P)
      (allowance S m (S.d j.1) H - S.P.angle.ω * z.gain v) := by
  have hle := (P j).ceil.trans (Probe.tap_mono (b := up H)
    (fun _ _ => by simpa using hr.ceil j.1))
  refine (peek_upgrade (P j).probe hle ?_ (S.Z j)).mono le_rfl
    (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl))
  simpa only [Angle.cut_J, Angle.mass_mid] using! (P j).le_cap
private theorem afford_sup {R T B : Read L.series (fun _ => S.P.env)} {c d : ℝ}
    (h : Afford R B c) (k : Afford T B d) : Afford (R ⊔ T) B (c+d) := by
  unfold Afford at *
  simpa using h.sup k
theorem upgrade [Nonempty A] (hr : Ready z S m H) :
    Afford ((S.archivePlus m H).read L) (reserveReading P)
      (S.denom * (S.resCost .idle m H - z.gain v)) := by
  rw [mul_sub, ← S.sum_j_const (z.gain v), S.denom_mul_resCost, ← Finset.sum_sub_distrib]
  let both (j : A × Fin q) :=
    peek (Probe.tap (up H) : Middle L m) (S.X j) ⊔
    peek (Probe.tap (up H) : Middle L m) (S.Z j)
  have hrsv : (S.reserve .idle m H).read L ≤ Finset.univ.sup both := by
    refine Read.le_iff.mpr fun W x hx => (sees_idle_reserve hx.assigns).mpr fun j => ?_
    obtain ⟨a,b⟩ := World.sees_sup.mp ((World.sees_finset_sup.mp hx).2 j (Finset.mem_univ j))
    exact ⟨(sees_peek_tap hx.assigns _).mp a, (sees_peek_tap hx.assigns _).mp b⟩
  rw [State.archivePlus, add_comm, Test.read_add]
  refine (Afford.sum ?_).attach.mono (sup_le_sup hrsv (archive_le_reserveReading P)) le_rfl
  intro j
  rw [Fintype.sum_sum_type, add_sub_assoc]
  simp only [Act.idle, add_zero]
  exact afford_sup (up_X P hr j) (up_Z P hr j)
theorem reserveReading_unswap
    (hr : Ready z S m H)
    (hy : W.Assigns (fun _ => S.P.env) y)
    (h₁ : W.Sees ((S.mixTest z.U z.t v).read L) (fun n w => S.splice (x n w) (y n w)))
    (h₂ : W.Sees (S.archive.read L) (fun n w => S.splice (y n w) (x n w))) :
    W.Sees (reserveReading P) y := by
  refine World.sees_sup.mpr ⟨archive_unswap hy h₂ (archive_of_mix h₁),
    World.sees_finset_sup.mpr ⟨hy, fun j _ => (sees_peek _ _).mpr ⟨hy,?_⟩⟩⟩
  obtain ⟨-,hn,hf,hz⟩ := sees_mix.mp h₁
  refine (hf j).flagOverlap (P j) (hz j) ?_
  exact feeds_scaled (r := 1) (by simpa using hn) j (by rw [one_mul]; exact hr.top _)
end Eval
end OAI.NumberTheory.Beal.SpectralBound
end
end
end

-- OAI.NumberTheory.Beal.SpectralBound.Exchange
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.SpectralBound
open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}
open Eval
variable (L : ScaledModel v S.κ) {z : Scene s} {m : ℕ} {H : ℝ}
private theorem decouple [NeZero m] (P : Doors z L m) (hr : Ready z S m H) :
    ((S.flagTest z.U z.t v).read L).cost + (reserveReading P).cost ≤
      ((S.mixTest z.U z.t v).read L).cost + (S.archive.read L).cost := by
  conv_rhs => rw [← Read.prod_cost, ← Read.cost_comap (.of_forall fun _ => S.swapZ_isIso)]
  refine Read.cost_decouple ?_ (Read.tap (up H) (fun _ => id)) ?_
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_comap (.of_forall fun _ => S.swapZ_isIso.local), World.sees_prod,
      World.sees_right]
    rintro ⟨ha,h,k⟩
    exact ⟨ha,reserveReading_unswap P (x := fun n w => (x n w).1)
      hr (World.assigns_prod.mp ha).2 h k⟩
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup, World.sees_comap (.of_forall fun _ => S.swapZ_isIso.local),
      World.sees_prod, World.sees_left, World.sees_right, World.sees_tap]
    rintro ⟨⟨ha,h,k⟩,-,-,ht⟩
    obtain ⟨hx,hy⟩ := World.assigns_prod.mp ha
    exact ⟨ha,flag_unswap hr hx hy h k ht⟩
theorem exchange_lab [Nonempty A] [L.WindowLaws]
    (hz : Prepared z) (hv : v ∈ z.small) (hr : Ready z S m H) :
    S.cost L.testPrice (S.flagTest z.U z.t v) +
      S.cost L.testPrice (S.archivePlus m H) - S.resCost .idle m H + z.gain v ≤
    S.cost L.testPrice (S.mixTest z.U z.t v) + S.cost L.testPrice S.archive := by
  have : NeZero m := ⟨hr.m_pos.ne'⟩
  let P : Doors z L m := fun j =>
    (hz.flagOverlap v hv L S.κ_pos m hr.dvd S.P.angle.cut _ (hr.basal j.1)).some
  rw [show ∀ a b c : ℝ, a-b+c = a-(b-c) by intros; ring, sub_le_iff_le_add]
  unfold State.cost
  rw [← add_div, ← add_div, div_le_iff₀' hr.denom_pos, mul_add, mul_div_cancel₀ _ hr.denom_pos.ne',
    ← Asymptotic.const_le (u := L.U)]
  simp only [map_add, L.const_testPrice]
  calc
    _ ≤ _ := add_le_add le_rfl (Read.UB.cost (upgrade P hr))
    _ ≤ _ := by rw [← add_assoc]; exact add_le_add (decouple L P hr) le_rfl
end OAI.NumberTheory.Beal.SpectralBound
end
end
end

-- OAI.NumberTheory.Beal.SpectralBound.TotalCost
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.SpectralBound
open WindowPrice Calibration Spectral Weighted
open NumberField Real OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {s : Input K}
  {q : ℕ} {A : Type} [Fintype A]
  (z : Scene s) (S : State s q A)
def Scene.change (v : FinPlace K) : ℝ :=
  Module.finrank ℚ K * (2 * s.band.len * z.t + (s.flag v).w * s.S v)
theorem Scene.charge_eq (v : FinPlace K) :
    charge s v = z.gain v + 4 * z.loss v - z.change v := by
  unfold charge summand gain change
  ring
def backlog : ℝ :=
  4 * s.band.width * s.band.len * S.h
def margin (g : Rate) : ℝ :=
  6 * S.P.angle.η * (Fintype.card (Letter s.m) * S.h + Module.finrank ℚ K) +
    g.r 40000 / S.top
def Scene.penalty : ℝ :=
  (2 + 4 * Module.finrank ℚ K * s.band.width) + 1 +
    ∑ v ∈ z.small, (3 * v.place.weight + 1)
structure Balanced (g : Rate) (ε : ℝ) : Prop where
  oldFee : S.κ * S.oldMarks.fee / S.denom ≤ ε
  fee : S.κ * S.marks.fee / S.denom ≤
    4 * Module.finrank ℚ K * s.band.width *
      (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε)) + ε
  low (v) : v ∈ z.small →
    margin S g * z.low - (z.low / S.top) * (z.change v + ε) ≤ ε
  solvency : ∃ P : Finset Nat.Primes, Disjoint z.small (overPrimes K P) ∧
    backlog S - ε ≤ ∑ p ∈ P, (S.rebate p - margin S g * Echo.depth s.band p)
structure Settled (g : Rate) (ε : ℝ) (m : ℕ) (C : TestPrice K)
    (W : FinPlace K → TestPrice K) : Prop where
  ready : Ready z S m (g.r 500000)
  record : Record z S m (g.r 500000) C W
  good : S.Good C z.U z.t z.small g ε m
  balanced : Balanced z S g ε
private theorem margin_identity (g : Rate) (l : ℝ) (h : 0 < S.top) :
    margin S g * l = capAt S l + l / S.top * (g.r 40000 - S.budget) := by
  unfold margin capAt State.budget
  field_simp
  ring
namespace Settled
variable {z S} {g : Rate} {ε : ℝ} {m : ℕ} {C : TestPrice K} {W : FinPlace K → TestPrice K}
  (h : Settled z S g ε m C W)
include h
private theorem recede (v : FinPlace K)
    (T : Test K S.P.env) (ht : T.Taps)
    {anchor change : ℝ}
    (moved : S.cost C (S.marks + T) ≤ anchor + change)
    (bare : S.cost C T ≤ anchor - S.budget + g.r 40000)
    {l saving : ℝ} (hn : 0 ≤ l) (hl : l ≤ S.top)
    (shallow_bound : S.cost (W v) (shallow S l) ≤ capAt S l - saving) :
    saving - change - (margin S g * l - l / S.top * change) ≤
      anchor - S.cost (W v) (S.marks + T) := by
  rw [margin_identity _ _ _ h.ready.top_pos]
  have r := h.record.recession v T ht l hn hl
  have hr0 := div_nonneg hn h.ready.top_pos.le
  have hr1 := sub_nonneg.mpr ((div_le_one h.ready.top_pos).mpr hl)
  linear_combination r + shallow_bound + (1-l/S.top)*moved + (l/S.top)*bare
theorem far_lower (v : FinPlace K) (hv : v ∉ z.small) :
    S.rebate v.resPrime - margin S g * Echo.depth s.band v.resPrime ≤
      S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.pureTest z.U z.t) := by
  simpa only [sub_zero, mul_zero] using!
    h.recede v _ (S.taps_taps _) (change := 0) (by rw [add_zero]; exact le_rfl) h.good.pureBare
      (Echo.depth_pos _ _).le ((Echo.depth_le ..).trans h.ready.far_le) (h.record.far v hv)
private theorem mixed_lower (v : FinPlace K) (hv : v ∈ z.small) :
    4 * z.loss v - z.change v - 2*ε ≤
      S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.mixTest z.U z.t v) := by
  have hm : S.cost C (S.mixTest z.U z.t v) ≤
      S.cost C (S.pureTest z.U z.t) + (z.change v + ε) := by
    rw [← add_assoc]
    exact h.good.mixed v hv
  refine le_trans ?_
    (h.recede v _ (S.taps_taps _) hm (h.good.mixedBare v hv)
      z.low_pos.le h.ready.low_le (h.record.near v hv))
  linear_combination h.balanced.low v hv
theorem near_lower (v : FinPlace K) (hv : v ∈ z.small) :
    v.place.weight * charge s v - (3 * v.place.weight + 1) * ε ≤
      v.place.weight *
        (S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.flagTest z.U z.t v)) := by
  have reserve : S.cost C S.archive + S.resCost .idle m (g.r 500000) ≤
      S.cost C (S.archivePlus m (g.r 500000)) + ε :=
    h.good.sharp
  have plus := (h.record.archivePlus v).trans h.balanced.oldFee
  have hw := v.place.weight_pos
  rw [z.charge_eq]
  linear_combination plus + v.place.weight *
    (reserve + h.record.archive v + h.record.exchange v hv + h.mixed_lower v hv)
private theorem neutral_rhs :
    S.cost C (S.pureTest z.U (z.t - s.band.width)) -
      S.cost C (S.pureTest z.U z.t) + S.κ * S.marks.fee / S.denom ≤
    targetR s + backlog S + (2 + 4 * Module.finrank ℚ K * s.band.width) * ε := by
  have hc := h.good.pure
  unfold State.b at hc
  unfold targetR backlog
  linear_combination hc + h.balanced.fee
theorem bound : targetL s ≤ targetR s + z.penalty * ε := by
  obtain ⟨P,hd,hb⟩ := h.balanced.solvency
  have small :
      targetL s - (∑ v ∈ z.small, (3 * v.place.weight + 1)) * ε ≤
      ∑ v ∈ z.small, v.place.weight *
        (S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.flagTest z.U z.t v)) := by
    rw [← z.sum_charge, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum h.near_lower
  have large :
      backlog S - ε ≤
      ∑ v ∈ overPrimes K P, v.place.weight *
        (S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.pureTest z.U z.t)) := by
    refine hb.trans ?_
    rw [← sum_overPrimes K]
    refine Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (h.far_lower v ?_) v.place.weight_pos.le
    exact fun hv' => Finset.disjoint_left.mp hd hv' hv
  have joint := (add_le_add small large).trans ((h.record.neutral _ hd).trans h.neutral_rhs)
  unfold Scene.penalty
  linear_combination joint
end Settled
end OAI.NumberTheory.Beal.SpectralBound
end
end
end

