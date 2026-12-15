import Mathlib
import Conjectures.Goldbach.BealFourBox.B003
import Conjectures.Goldbach.BealFourBox.B007
import Conjectures.Goldbach.BealFourBox.B008
import Conjectures.Goldbach.BealFourBox.B010
import Conjectures.Goldbach.BealFourBox.B013
import Conjectures.Goldbach.BealFourBox.G003
import Conjectures.Goldbach.BealFourBox.L000
import Conjectures.Goldbach.BealFourBox.L004
import Conjectures.Goldbach.BealFourBox.L005
import Conjectures.Goldbach.BealFourBox.R001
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

-- OAI.NumberTheory.Beal.WindowPrice.Recession
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
namespace WindowPrice
open Filter
variable {X : Type} {A : Env X}
def Win.strip (w : Win K A) : Win K A :=
  { w with d := 1, ne := one_ne_zero, tau := 0, nonneg := le_rfl }
@[simp] private theorem strip_d (w : Win K A) : w.strip.d = 1 := rfl
@[simp] private theorem strip_tau (w : Win K A) : w.strip.tau = 0 := rfl
@[simp] private theorem strip_cut (w : Win K A) : w.strip.cut = w.cut := rfl
@[simp] private theorem strip_x (w : Win K A) : w.strip.x = w.x := rfl
@[simp] def Cmd.strip : Cmd K A → Cmd K A
  | .tap t => .tap t
  | .win w D => .win w.strip D
@[simp] def Cmd.premium (v : FinPlace K) (κ : ℝ) : Cmd K A → ℝ
  | .tap _ => 0
  | .win w D => w.cut.J.mass * (w.slope v κ * D.width)
namespace Test
def strip : Test K A →+ Test K A :=
  Multiset.mapAddMonoidHom fun ch => (ch.1.strip, ch.2)
def premium (v : FinPlace K) (κ : ℝ) : Test K A →+ ℝ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun ch => ch.1.premium v κ)
@[simp] theorem strip_run (c : Cmd K A) (h : ℝ) :
    (run c h).strip = run c.strip h := by simp [run, strip]
@[simp] theorem pure_strip (x : Test K A) : x.strip.Pure := by
  induction x using Test.induct2 <;> simp_all
@[simp] theorem premium_run (c : Cmd K A) (h : ℝ) :
    (run c h).premium v κ = c.premium v κ := by simp [run, premium]
theorem premium_of {x : Test K A} (hx : x.All (fun w => w.slope v κ = 0)) :
    x.premium v κ = 0 := by
  induction x using Test.induct2 <;> simp_all
theorem Mix.premium {a b : ℝ} {x y z : Test K A} (h : Mix a b x y z)
    (v : FinPlace K) (κ : ℝ) :
    z.premium v κ = x.premium v κ := by
  induction h <;> simp_all
variable [Finite X] [Nonempty X]
theorem read_strip (L : ScaledModel v 0) (x : Test K A) :
    read L x.strip = read L x := by
  induction x using Test.induct2 <;> simp_all
  rfl
set_option maxHeartbeats 1000000 in
theorem read_ub_strip [L.WindowLaws] (x : Test K A) :
    (x.read L).UB (read L x.strip) (Asymptotic.const L.U (x.premium v κ)) := by
  induction x using Test.induct2 with
  | zero =>
    simp only [map_zero]; exact Read.ub_refl _
  | tap =>
    simp; exact Read.ub_refl _
  | win w D h =>
    have hn : 0 ≤ w.slope v κ := (L.val_glob w.ne).nonneg
    have h' := w.read_ub_excess L (h := h) (h' := h) (s := w.slope v κ) (s' := 0)
      (a := 0) (b := w.slope v κ) (D := D)
      (fun _ hr => add_nonneg le_rfl (div_nonneg hn (D.mem_pos hr).le)) (by simp)
    have hd : w.strip.slope v κ = 0 := Win.slope_one (strip_d w)
    have hw : w.strip.read L D h 0 = w.read L D h 0 := rfl
    simp only [strip_run, read_run, Cmd.strip, Cmd.read, hd, hw, premium_run, Cmd.premium]
    simpa only [mul_zero, zero_add] using h'
  | add _ _ hx hy => simpa using hx.sup hy
end Test
omit [NumberField K] in
private theorem extrapolate {x y z : Test K A} (h : Test.Mix 1 1 x y z)
    {t : ℝ} (ht : 0 < t) :
    ∃ r, Test.Mix (1-t) t x r z ∧ Test.Mix 1 t⁻¹ x y r := by
  induction h with
  | zero => exact ⟨0, .zero, .zero⟩
  | run h =>
    refine ⟨_, .run (h.trans ?_), .run le_rfl⟩
    rw [mul_add, mul_inv_cancel_left₀ ht.ne']
    exact le_of_eq (by ring)
  | add _ _ hr hr' =>
    obtain ⟨r, h, hh⟩ := hr
    obtain ⟨r', h', hh'⟩ := hr'
    exact ⟨r+r', h.add h', hh.add hh'⟩
namespace GHZSystem
variable [Finite X] [Nonempty X]
theorem C_strip (P : GHZSystem K) (x : Test K A) :
    P.C.cost x.strip = P.C.cost x :=
  P.C_transfer.cost_congr (fun _ => x.read_strip _)
variable [Profiles] (P : GHZSystem K) (v : FinPlace K) (hκ : 0 < κ)
include hκ
theorem dom_premium (x : Test K A) :
    (P.W v κ).cost x ≤ P.C.cost x + x.premium v κ :=
  ((P.W_transfer v hκ).cost_le_of_ub (fun _ => x.read_ub_strip _)).trans
    (add_le_add_left ((P.dom v hκ x.pure_strip).trans_eq (P.C_strip x)) _)
theorem dom_unit {x : Test K A} (hx : x.All (fun w => v.abv w.d = 1)) :
    (P.W v κ).cost x ≤ P.C.cost x := by
  have e : x.premium v κ = 0 :=
    Test.premium_of fun _ _ _ hw => by simp [Win.slope, hx _ _ _ hw]
  simpa [e] using P.dom_premium v hκ x
open scoped Topology in
theorem recession {x y z : Test K A} (h : Test.Mix 1 1 x y z) :
    (P.W v κ).cost z ≤ (P.W v κ).cost x + P.C.cost y := by
  let f (t : ℝ) := (1-t)*(P.W v κ).cost x + P.C.cost y +
    t*(P.C.cost x + x.premium v κ)
  have hf : Continuous f := by unfold f; fun_prop
  have e : f 0 = (P.W v κ).cost x + P.C.cost y := by simp [f]
  rw [← e]
  apply ge_of_tendsto (hf.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
  obtain ⟨r, hz, hr⟩ := extrapolate h ht.1
  have er : (P.W v κ).cost r ≤ 1 * P.C.cost x + t⁻¹ * P.C.cost y + x.premium v κ :=
    (P.dom_premium v hκ r).trans (add_le_add
      (P.C_mix zero_le_one (inv_nonneg.mpr ht.1.le) hr) (hr.premium v κ).le)
  refine ((P.W_transfer v hκ).mix ⟨ht.1.le, ht.2⟩ hz).trans ?_
  refine (add_le_add_right (mul_le_mul_of_nonneg_left er ht.1.le) _).trans_eq ?_
  unfold f
  rw [mul_add t, mul_add t, mul_inv_cancel_left₀ ht.1.ne']
  ring
theorem recession_scale {s : ℝ} (hs : s ≤ 1) (t : Test K A) :
    (P.W v κ).cost t ≤ (P.W v κ).cost (t.scale s) + (1-s)*P.C.cost t := by
  rw [← P.C_scale_nonneg (sub_nonneg.mpr hs)]
  apply P.recession v hκ
  simpa using (Test.Mix.scale (r := s) (s := 1-s) (t := 1) (a := 1) (b := 1) t (by ring))
theorem recession_add {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {t : Test K A} (ht : t.Pure)
    (m : Test K A) :
    (P.W v κ).cost (t+m) ≤
      (P.W v κ).cost (m.scale s) + (1-s)*P.C.cost (t+m) + s*P.C.cost t := by
  have h : Test.Mix 1 1 (m.scale s) (m.scale (1-s)) m := by
    simpa using (Test.Mix.scale (r := s) (s := 1-s) (t := 1) (a := 1) (b := 1) m (by ring))
  refine (P.recession v hκ ((Test.Mix.pad_left t).add h)).trans ?_
  have e : (P.W v κ).cost (t.scale 0 + m.scale s) = (P.W v κ).cost (m.scale s) :=
    (P.W_transfer v hκ).cost_congr (fun L => by
      rw [Test.read_add, ht.read_scale_zero, bot_sup_eq])
  rw [e, add_assoc]
  refine add_le_add_right ?_ _
  rw [← P.C_add_scale_zero t m]
  apply P.C_transfer.mix hs
  refine (Test.Mix.refl t s).add ?_
  simpa using (Test.Mix.scale (r := 1) (s := 0) (t := 1-s) (a := 1-s) (b := s) m (by ring))
end GHZSystem
end WindowPrice
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.WindowPrice.Frame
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
    (t : Test K A), F.OK t) : Nonempty (GHZSystem K) :=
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

-- OAI.NumberTheory.Beal.WindowPrice.Unmask
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Filter Cone ProbeCalculus Asymptotic
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {G : Type} [AddCommGroup G] [Finite G]
  {I J J' T : Sector}
private lemma fresh
    (R : Read L (fun _ => A)) {f : X → G} (hf : A.Typed I f)
    (h : T ≤ I) {P Q : Probe L I (fun _ => G)}
    (hle : P ≤ Q)
    (hfresh : P.res T = .tap 0)
    (hdef : Q.defect P = (Q.res T).defect (.tap 0)) :
    (R.left (fun _ => Env.atom T G) ⊔ Q.read (fun _ z => f z.1 + z.2)).cost =
      (R ⊔ P.read (fun _ => f)).cost + Q.defect P := by
  let B := Env.atom T G
  let g (z : X × G) := f z.1 + z.2
  have htyp : (A.prod B).Typed I g :=
    fun _ _ e => congrArg₂ _ (hf e.1) (e.2 h)
  have hf' : ∀ᶠ _ in u.toFilter, A.Typed I f := .of_forall fun _ => hf
  have hg : ∀ᶠ _ in u.toFilter, (A.prod B).Typed I g := .of_forall fun _ => htyp
  have hfst : ∀ᶠ _ in u.toFilter, (A.prod B).Local A Prod.fst :=
    .of_forall fun _ => Env.local_fst
  have eq : (P.read (fun _ => f) : Read L (fun _ => A)).left (fun _ => B) =
      P.read (fun _ => g) := by
    refine Read.ext fun W z hz => ?_
    rw [World.sees_comap hfst, World.sees_read hf', World.sees_read hg]
    have hy : W.Has P (fun i w => (z i w).2) :=
      ((World.has_res h).mp (by
        rw [hfresh, World.has_tap]
        exact World.assigns_atom.mp (World.assigns_prod.mp hz).2)).2
    exact ⟨fun ⟨_, _, hx⟩ => ⟨hz, hx.add hy⟩,
      fun ⟨_, hx⟩ => ⟨hz, (World.assigns_prod.mp hz).1,
        (hx.sub hy).congr (.of_forall fun _ => by ext; simp [g])⟩⟩
  unfold Read.left at eq
  apply le_antisymm
  · rw [← Read.cost_left (fun _ => B) (R ⊔ _)]
    unfold Read.left
    rw [Read.comap_sup hfst, eq]
    exact ((Probe.read_ub hg Q P).sup_left _).cost
  · rw [hdef, ← Probe.cost_read_id]
    refine Read.cost_decouple' ?_ (Q.read (fun _ => f)) ?_
    · unfold Read.left
      rw [Read.comap_sup hfst, eq]
      exact sup_le_sup_left (Probe.read_mono hg hle) _
    · refine Read.le_iff.mpr fun W z hz => ?_
      have hg := ((World.sees_read hg).mp (World.sees_sup.mp (World.sees_sup.mp hz).1).2).2
      have hx := ((World.sees_read hf').mp
        ((World.sees_comap hfst).mp (World.sees_sup.mp hz).2).2).2
      rw [World.sees_comap (.of_forall fun _ => Env.local_snd),
        World.sees_read (.of_forall fun _ => Env.typed_atom),
        World.has_res h]
      have hy := (World.assigns_prod.mp hz.assigns).2
      exact ⟨hz.assigns, hy, (World.assigns_atom.mp hy).1,
        (hg.sub hx).congr (.of_forall fun _ => by ext; simp [g])⟩
lemma grow_mask
    (R : Read L (fun _ => A)) {f : X → G} (hf : A.Typed I f)
    (hs : J'.Bisect J T) (hi : J' ≤ I) {t : ℝ} (ht : 0 ≤ t) :
    (R.left (fun _ => Env.atom T G) ⊔
      (Probe.mask (I := I) J' 0 (up t)).read (fun _ z => f z.1 + z.2)).cost =
        (R ⊔ (Probe.mask (I := I) J 0 (up t)).read (fun _ => f)).cost +
          const u (T.mass * t * Real.log (Nat.card G)) := by
  let m (U : Sector) : Probe L I (fun _ => G) := Probe.mask U 0 (up t)
  have hl := hs.left_le.trans hi
  have hr := hs.right_le.trans hi
  have hon {U : Sector} (hu : U ≤ J') : (m J').res U = Probe.tap (up t) := by
    rw [← Probe.res_res _ hi hu, Probe.res_mask _ _ hi, Probe.res_tap _ hu]
  have hle : m J ≤ m J' :=
    (Probe.focus_le_iff hl (Probe.tap_le_mask hi (fun _ _ => by simp [ht]))).mpr
      (hon hs.left_le).ge
  have len {U : Sector} (hu : U ≤ I) :
      (m U).len = const u (U.mass * t * Real.log (Nat.card G)) := by
    simpa [Probe.len_tap, mk_const, m, Probe.mask] using Probe.cap_focus
      (Probe.tap (up t) : Probe L U (fun _ => G)) 0 hu
  have cost : (m J').defect (m J) = const u (T.mass * t * Real.log (Nat.card G)) := by
    have mass : J'.mass = J.mass + T.mass :=
      hs.elim (fun h => h.mass) fun h => h.mass.trans (add_comm ..)
    rw [Probe.defect_of_ge hle, len hi, len hl, mass, ← map_sub]
    congr 1
    ring
  rw [← cost]
  refine fresh R hf hr hle (Probe.res_mask_apart _ _ hl hr hs.apart) ?_
  rw [cost, hon hs.right_le, Probe.defect_of_ge (Probe.tap_mono (by simp [ht]))]
  simp [Probe.len_tap, mk_const]
end OAI.NumberTheory.Beal.WindowPrice
end
end

-- OAI.NumberTheory.Beal.WindowPrice.Reduce
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
def Tap.Literal (a : Tap K A) : Prop :=
  a.m ≠ 0 ∧ a.cut.J = a.cut.I
def Test.Literal (t : Test K A) : Prop :=
  ∀ a h, (.tap a, h) ∈ t → a.Literal
section Grow
variable {J' T : Sector} (a : Tap K A) (s : J'.Bisect a.cut.J T) (hi : J' ≤ a.cut.I)
private def grow : Tap K (A.prod (Env.atom T (ModO K a.m))) :=
  ⟨⟨a.cut.I, J', hi⟩, fun z => (modO_surjective (modO a.m (a.x z.1) + z.2)).choose,
    by
      intro x y e
      dsimp only
      rw [a.typed e.1, e.2 (s.right_le.trans hi)],
    a.m⟩
variable [Profiles] [Finite X] [Nonempty X]
private theorem grow_cost [NeZero a.m]
    {v : FinPlace K} {κ} {b : TestPrice K} (hb : b.At v κ) (t : Test K A) (h : ℝ) :
    b.cost (t.pull Env.local_fst + Test.tap (grow a s hi) h) =
      b.cost (t + Test.tap a h) +
        T.mass * max h 0 * Real.log (Nat.card (ModO K a.m)) := by
  refine hb.eq (.cost _) (.add (.cost _) (.const _)) fun L => ?_
  rw [← Asymptotic.const_inj (u := L.U), map_add, L.const_testPrice, L.const_testPrice]
  simp only [Test.read_add, Test.read_tap, Test.read_pull]
  rcases le_total h 0 with hh|hh
  · rw [Tap.read_bot _ _ hh, Tap.read_bot _ _ hh, sup_bot_eq, sup_bot_eq]
    simpa [hh] using Read.cost_left (fun _ => Env.atom T (ModO K a.m)) (t.read L)
  rw [max_eq_left hh]
  simp only [Tap.read, grow]
  rw [Read.tapMod_ne_zero, Read.tapMod_ne_zero]
  simp only [(modO_surjective _).choose_spec]
  exact grow_mask _ (a.typed.post (modO a.m)) s hi hh
end Grow
section Pull
variable {Y : Type} {E : Env Y} (t : Test K A)
omit [NumberField K] in
private lemma all_pull {f} (hf : E.Local A f) (p : Win K E → Prop) :
    (t.pull hf).All p ↔ t.All (fun w => p (w.pull hf)) := by
  induction t using Test.induct2 <;> simp_all
omit [NumberField K] in
private lemma discount_pull {f} (hf : E.Local A f) (d : ℝ) :
    (t.pull hf).discount d = (t.discount d).pull hf := by
  induction t using Test.induct2 <;> simp_all [Win.pull]
variable [Finite X] [Finite Y] [Nonempty Y]
private lemma rms_left (w : Win K A) :
    (w.pull (Env.local_fst (B := E))).rms = w.rms := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have hu : @Finset.univ (X × Y) (Fintype.ofFinite _) =
      (Finset.univ : Finset X) ×ˢ (Finset.univ : Finset Y) := by ext; simp
  simp only [Win.rms, hu, Finset.expect_product]
  simp [Win.pull] <;> rfl
private lemma fee_left :
    (t.pull (Env.local_fst (B := E))).fee = t.fee := by
  induction t using Test.induct2 <;> simp_all [rms_left] <;> simp_all [Win.pull]
end Pull
section Steps
variable [Profiles] [Finite X] [Nonempty X] (F : Frame K)
private lemma ok_grow (t : Test K A) (a : Tap K A) (h : ℝ) [NeZero a.m]
    {J' T : Sector} (s : J'.Bisect a.cut.J T) (hi : J' ≤ a.cut.I)
    (ih : F.OK (t.pull Env.local_fst + Test.tap (grow a s hi) h)) :
    F.OK (t + Test.tap a h) := by
  refine F.ok_limit _ _ (fun _ => ih)
    (T.mass * max h 0 * Real.log (Nat.card (ModO K a.m))) ?_ ?_ ?_ ?_ ?_
  · simp [Test.Taps, all_pull]
  · simp [Test.Pure, all_pull, Win.pull]
  · simp [Test.Covered, all_pull, Win.pull]
  · simp [fee_left]
  · intro b _ _ hb d g hg
    apply tendsto_const_nhds.congr'
    refine .of_forall fun _ => ?_
    simp only [map_add, Test.tap, Test.discount_run, Cmd.discount,
      mul_zero, sub_zero, Test.scale_run, discount_pull, ← Test.pull_scale]
    rw [grow_cost a s hi hb]
    have e : g * max h 0 = max (g*h) 0 := by
      rw [mul_max_of_nonneg _ _ hg.le, mul_zero]
    rw [← e]
    ring
private lemma tap_limit {v : FinPlace K} {κ} {b : TestPrice K} (hb : b.At v κ)
    (t : Test K A) (a : Tap K A) (h : ℝ) (ha : a.m = 0) :
    Tendsto (fun n => b.cost (t + Test.tap {a with m := n+1} h)) atTop
      (𝓝 (b.cost (t + Test.tap a h))) := by
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hxy, hy⟩ := exists_between hx
    filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (Read.tapMod_ub a.typed h _ (sub_pos.mpr hy))] with n hn
    refine hxy.trans_le (sub_le_sub_iff_left (b.cost (t + Test.tap a h)) |>.mp ?_)
    refine sub_le_iff_le_add'.mpr (hb.le (.cost _) (.add (.cost _) (.const _))
      (fun L => L.testPrice_le_of_ub ?_))
    simp only [Test.read_add, Test.read_tap, Tap.read, ha]
    exact (hn L.series).sup_left _
  · refine .of_forall fun n =>
      lt_of_le_of_lt (hb.le (.cost _) (.cost _) (fun L => L.testPrice_le ?_)) hx
    simp only [Test.read_add, Test.read_tap, Tap.read, ha]
    exact sup_le_sup_left (Read.tapMod_dvd a.typed (dvd_zero _)) _
private lemma ok_exact (t : Test K A) (a : Tap K A) (h : ℝ) (ha : a.m = 0)
    (ih : ∀ n : ℕ, F.OK (t + Test.tap {a with m := n+1} h)) :
    F.OK (t + Test.tap a h) := by
  refine F.ok_limit _ _ ih 0 (by simp) (by simp) (by simp) (by simp) ?_
  intro b _ _ hb d g _
  simp only [map_add, Test.tap, Test.discount_run, Cmd.discount,
    mul_zero, sub_zero, Test.scale_run, add_zero]
  exact tap_limit hb _ a _ ha
end Steps
private def gaps (I J : Sector) : ℕ :=
  (if J.lo = I.lo then 0 else 1) + if J.hi = I.hi then 0 else 1
private lemma grow_sector {I J : Sector} (h : J ≤ I) (hne : J ≠ I) :
    ∃ J' T : Sector, J'.Bisect J T ∧ J' ≤ I ∧ gaps I J' < gaps I J := by
  obtain ⟨hl, hu⟩ := Sector.le_iff.mp h
  rcases hl.eq_or_lt with he | hlt
  · have hlt : J.hi < I.hi := hu.lt_of_ne (fun e => hne (Sector.ext he.symm e))
    obtain ⟨T, ht⟩ := Sector.split_of_left he hlt
    exact ⟨I, T, .inl ht, le_rfl, by simp [gaps, he, hlt.ne]⟩
  · let J' : Sector := ⟨I.lo, J.hi, hlt.trans J.lt⟩
    obtain ⟨T, ht⟩ := Sector.split_of_right (I := J') hlt rfl
    exact ⟨J', T, .inr ht, Sector.le_iff.mpr ⟨le_rfl, hu⟩,
      by simp [J', gaps, hlt.ne']⟩
private def weight : Cmd K A → ℕ
  | .win _ _ => 0
  | .tap a => gaps a.cut.I a.cut.J + (if a.m = 0 then 1 else 0)
private def fuel : Test K A →+ ℕ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun ch => weight ch.1)
omit [NumberField K] in
private lemma fuel_run (c : Cmd K A) (h : ℝ) : fuel (Test.run c h) = weight c := by
  simp [fuel, Test.run]
omit [NumberField K] in
private lemma fuel_pull (t : Test K A)
    {Y : Type} {E : Env Y} {f} (hf : E.Local A f) :
    fuel (t.pull hf) = fuel t := by
  induction t using Test.induct2 <;> simp_all [fuel_run, weight, Tap.pull]
lemma Frame.reduce [Profiles] (F : Frame K)
    (h : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
      (t : Test K A), t.Literal → F.OK t) :
    Nonempty (GHZSystem K) := by
  apply F.assemble
  intro X _ _ A t
  induction he : (fuel t) using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hl : t.Literal
    · exact h t hl
    unfold Test.Literal at hl
    push Not at hl
    obtain ⟨a, d, hm, hbad⟩ := hl
    obtain ⟨t', ht'⟩ := Multiset.exists_cons_of_mem hm
    rw [← Multiset.singleton_add, add_comm] at ht'
    change t = t' + Test.tap a d at ht'
    subst t
    by_cases ha : a.m = 0
    · refine ok_exact F t' a d ha (fun m => ih _ ?_ _ rfl)
      simp [← he, fuel_run, weight, ha]
    · have : NeZero a.m := ⟨ha⟩
      obtain ⟨J', T, s, hi, hg⟩ := grow_sector a.cut.le (fun e => hbad ⟨ha, e⟩)
      refine ok_grow F t' a d s hi (ih _ ?_ _ rfl)
      simpa [← he, fuel_run, weight, fuel_pull, grow] using hg
end OAI.NumberTheory.Beal.WindowPrice
end
end

-- OAI.NumberTheory.Beal.WindowPrice.Solo
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone OAI.NumberTheory.Transcendence.Arith ProbeCalculus
variable {K : Type} [Field K] [NumberField K]
variable {X : Type} {A : Env X} {D : Type} (P : Mux K A Unit D 1)
namespace Mux
section
variable [Fintype D]
def windows (g d : ℝ) : Test K A :=
  ∑ i, Test.win (P.win i) (P.base i)
    (g * (P.top i 0 - d * ((P.win i).tau / (P.base i).hi)))
variable [Finite X] [Nonempty X]
structure Match (t : Test K A) : Prop where
  win : ∀ p, t.All p → ∀ i, p (P.win i)
  fee : ∑ i, (Cmd.win (P.win i) (P.base i)).fee = t.fee
  read {v : FinPlace K} {κ} (L : ScaledModel v κ) (g d : ℝ) :
    ((t.discount d).scale g).read L =
      ((P.tap ()).scale g).read L.series A ⊔ (P.windows g d).read L
end
def solo (tap : TapList X)
    (win : D → Win K A) (base : D → Band) (top : D → ℝ) :
    Mux K A Unit D 1 where
  off _ := 2
  off_pos _ := by norm_num
  tap _ := tap
  win := win
  base := base
  start _ := 2
  start_gt _ := by norm_num
  page _ _ := ()
  page_off _ j := by rw [Subsingleton.elim j 0]; simp
  top i _ := top i
variable [Finite X] [Nonempty X]
theorem exists_match (t : Test K A) (ht : t.Literal) :
    ∃ (D : Type) (_ : Fintype D) (P : Mux K A Unit D 1), P.Match t := by
  induction t using Test.induct2 with
  | zero =>
    refine ⟨Empty, inferInstance, solo 0 Empty.elim Empty.elim Empty.elim, ?_⟩
    constructor <;> simp [windows, solo]
  | tap a h =>
    obtain ⟨hm, hj⟩ := ht a h (by simp [Test.tap, Test.run])
    have : NeZero a.m := ⟨hm⟩
    refine ⟨Empty, inferInstance,
      solo (TapList.ask (fun x => modO a.m (a.x x)) h) Empty.elim Empty.elim Empty.elim,
      by simp, by simp, ?_⟩
    intro v κ L g d
    simp [windows, solo, Tap.read, Read.tapMod_ne_zero, hj]
    exact Probe.read_tap (.of_forall fun _ => a.typed.post (modO _)) _
  | win w B h =>
    refine ⟨Unit, inferInstance, solo 0 (fun _ => w) (fun _ => B) (fun _ => h), ?_⟩
    constructor <;> simp [windows, solo]
  | add t t' ih ih' =>
    obtain ⟨D, _, P, hP⟩ := ih (fun a d h => ht a d (by simp [h]))
    obtain ⟨D', _, Q, hQ⟩ := ih' (fun a d h => ht a d (by simp [h]))
    let R := solo (P.tap () + Q.tap ()) (Sum.elim P.win Q.win)
      (Sum.elim P.base Q.base)
      (Sum.elim (fun i => P.top i 0) (fun i => Q.top i 0))
    refine ⟨D ⊕ D', inferInstance, R, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨hp, hq⟩ := (Test.all_add ..).mp hp
      rintro (i | i)
      · exact hP.win p hp i
      · exact hQ.win p hq i
    · rw [Fintype.sum_sum_type, map_add, ← hP.fee, ← hQ.fee]
      rfl
    · intro v κ L g d
      have e : R.windows g d = P.windows g d + Q.windows g d := by
        unfold windows
        rw [Fintype.sum_sum_type]
        rfl
      rw [map_add, map_add, Test.read_add, hP.read, hQ.read, e, Test.read_add,
        show R.tap () = _ + _ from rfl, map_add, TapList.read_add]
      exact sup_sup_sup_comm ..
omit [Finite X] [Nonempty X] [NumberField K] in
theorem solo_scale_one : P.scale 1 1 one_pos = P := by
  have tx (t : TapList X) : t.scale 1 = t := by
    induction t using TapList.induct <;> simp_all
  simp [scale, tx]
omit [Finite X] [Nonempty X] [NumberField K] in
theorem solo_scale_comm (g h d : ℝ) (hd : 0 < d) :
    (P.scale h 1 one_pos).scale g d hd = (P.scale g d hd).scale h 1 one_pos := by
  have tx (t : TapList X) : (t.scale h).scale g = (t.scale g).scale h := by
    induction t using TapList.induct <;> simp_all [mul_left_comm]
  simp [scale, tx, mul_left_comm]
omit [Finite X] [Nonempty X] [NumberField K] in
theorem solo_scale_empty (he : D → False) (g d : ℝ) (hd : 0 < d) :
    P.scale g d hd = P.scale g 1 one_pos := by
  unfold scale
  congr 1
  funext i
  exact (he i).elim
variable [Fintype D] {v : FinPlace K} {κ} (L : ScaledModel v κ)
theorem solo_read (δ : D → ℝ) :
    P.read L δ () =
      (P.tap ()).read L.series A ⊔
        Finset.univ.sup (fun i =>
          (P.win i).read L (P.base i) (P.top i 0) (δ i + (P.win i).slope v κ)) := by
  simp [read, slot, band]
theorem solo_cost (δ : D → ℝ) :
    P.cost L δ = Asymptotic.st (P.read L δ ()).cost := by simp [cost]
namespace Match
variable {P} {t : Test K A} (h : P.Match t)
include h
lemma scaled (g : ℝ) :
    (P.scale g 1 one_pos).cost L 0 = L.testPrice.cost (t.scale g) := by
  have e : t.discount 0 = t := by
    clear h
    induction t using Test.induct <;> simp_all
  have hm := h.read L g 0
  rw [e] at hm
  rw [solo_cost, ScaledModel.testPrice]
  simp [hm, solo_read, windows]
lemma cost₀ : P.cost L 0 = L.testPrice.cost t := by
  simpa only [solo_scale_one, Test.scale_one] using h.scaled L 1
lemma discount_le [Profiles] {d : ℝ} (hd : 0 ≤ d) :
    P.cost L (P.discount d) ≤ L.testPrice.cost (t.discount d) := by
  rw [solo_cost]
  suffices le : (P.read L (P.discount d) ()).cost ≤
        Asymptotic.const L.U (L.testPrice.cost (t.discount d)) by
    rw [← Asymptotic.const_le (u := L.U), Asymptotic.const_st_of_nonneg (Read.cost_nonneg _) le]
    exact le
  rw [L.const_testPrice]
  apply Read.cost_mono
  have hm := h.read L 1 d
  rw [Test.scale_one] at hm
  rw [hm]
  conv_lhs =>
    arg 1
    rw [← solo_scale_one P]
  simp only [solo_read, tap_scale, windows, Test.read_sum, Test.read_win, one_mul,
    win_scale, base_scale, Band.scale_one, top_scale]
  refine sup_le_sup le_rfl (Finset.sup_mono_fun fun i _ => Win.read_mono_top L _ fun r hr => ?_)
  rw [add_div, ← add_assoc]
  refine add_le_add ?_ le_rfl
  rw [discount, neg_mul, neg_div, mul_div_assoc, ← sub_eq_add_neg]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (P.win i).nonneg ((P.base i).mem_pos hr) hr.2.le) hd)
end Match
end Mux
end OAI.NumberTheory.Beal.WindowPrice
end
end
end

-- OAI.NumberTheory.Beal.WindowPrice.Factors
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Mean
abbrev Factor := {x : ℝ // 0 < x}
private def targets : Set (Factor → ℝ) :=
  {f | Bdd f ∧ ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (w : J → Factor),
    ∀ g : Factor, 0 ≤ ∑ j, (g * w j).val * f (g * w j)}
private lemma plus {f h : Factor → ℝ} (hf : f ∈ targets) (hh : h ∈ targets) :
    f + h ∈ targets := by
  obtain ⟨bf, I, _, _, u, hf⟩ := hf
  obtain ⟨bh, J, _, _, v, hh⟩ := hh
  refine ⟨bf.add bh, I × J, inferInstance, inferInstance, fun p => u p.1 * v p.2, fun g => ?_⟩
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  apply add_nonneg
  · rw [Fintype.sum_prod_type_right]
    refine Finset.sum_nonneg fun j _ => ?_
    simpa only [mul_comm _ (v j), ← mul_assoc] using hf (g * v j)
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun i _ => ?_
    simpa only [mul_assoc] using hh (g * u i)
private lemma exists_targets : ∃ m : Mean Factor, ∀ f ∈ targets, 0 ≤ m f := by
  refine solve _ ⟨Bdd.const 0, Unit, inferInstance, inferInstance, fun _ => 1, by simp⟩
    (fun _ hf _ hh => ⟨_, plus hf hh, fun _ => le_rfl⟩) ?_ (fun _ h => h.1)
  rintro f ⟨-, J, _, _, w, hf⟩ ε hε
  by_contra! bad
  refine (hf 1).not_gt (Finset.sum_neg (fun j _ => ?_) Finset.univ_nonempty)
  exact mul_neg_of_pos_of_neg (1 * w j).2 ((lt_add_of_pos_right _ hε).trans (bad _))
def factorMean : Mean Factor := exists_targets.choose
lemma factorMean_le {f : Factor → ℝ} {c : ℝ} (hf : Bdd f)
    {J : Type} [Fintype J] [Nonempty J] (w : J → Factor)
    (h : ∀ g : Factor, ∑ j, (g * w j).val * f (g * w j) ≤
      (∑ j, (g * w j).val) * c) : factorMean f ≤ c := by
  rw [← sub_nonneg, ← factorMean.const c, ← Mean.sub]
  refine exists_targets.choose_spec _ ⟨(Bdd.const c).sub hf,
    J, inferInstance, inferInstance, w, fun g => ?_⟩
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  exact sub_nonneg.mpr (h g)
end OAI.NumberTheory.Beal.WindowPrice
end
end

-- OAI.NumberTheory.Beal.WindowPrice.Grid
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Filter Topology Sensor Cone OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {D : Type} {n : ℕ}
abbrev WindowProtocol (D : Type) (n : ℕ) := D → Fin (n+1)
abbrev Fiber (n : ℕ) (i : D) := WindowProtocol {i' : D // i' ≠ i} n
variable [DecidableEq D]
def line (i : D) : Fin (n+1) × Fiber n i ≃ WindowProtocol D n :=
  (Equiv.piSplitAt i (fun _ => Fin (n+1))).symm
private lemma coord (i : D) (f : Fiber n i) (j : Fin (n+1)) :
    line i (j, f) i = j := by simp [line]
private lemma other (i : D) (f : Fiber n i) (j : Fin (n+1)) (k : {k : D // k ≠ i}) :
    line i (j, f) k = f k := by simp [line, k.property]
variable [Fintype D]
def gridOffset (s : WindowProtocol D n) : ℝ :=
  ((n + 1 : ℕ) : ℝ) + 1 + ∑ i : D, (((n + 1 : ℕ) : ℝ) - (s i).val)
omit [DecidableEq D] in
lemma lt_gridOffset (s : WindowProtocol D n) : ((n + 1 : ℕ) : ℝ) < gridOffset s :=
  lt_add_of_lt_of_nonneg (lt_add_one _) (Finset.sum_nonneg fun i _ =>
    sub_nonneg.mpr (Nat.cast_le.mpr (s i).isLt.le))
lemma gridOffset_line (i : D) (f : Fiber n i) (j : Fin (n+1)) :
    gridOffset (line i (j, f)) = gridOffset (line i (0, f)) - j.val := by
  unfold gridOffset
  conv_lhs => rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  conv_rhs => rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  simp only [coord, other, Fin.val_zero, Nat.cast_zero]
  ring
variable {K : Type} [Field K] {X : Type} {A : Env X}
  (P : Mux K A Unit D 1) (g : Factor)
def ratioProd (s : WindowProtocol D n) : Factor :=
  ⟨∏ i, ratio (P.base i) ^ (s i).val, Finset.prod_pos fun _ _ => pow_pos (ratio_pos _) _⟩
def factor (s : WindowProtocol D n) : Factor :=
  g * P.ratioProd s
private lemma factor_line (i : D) (f : Fiber n i) (j : Fin (n+1)) :
    (P.factor g (line i (j, f))).val =
      (P.factor g (line i (0, f))).val * ratio (P.base i) ^ j.val := by
  simp only [factor, Positive.val_mul, ratioProd]
  conv_lhs => rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  conv_rhs => rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  simp only [coord, other, Fin.val_zero, pow_zero, one_mul]
  ring
def stretch : Mux K A Unit D 1 :=
  P.scale g.val g.val⁻¹ (inv_pos.mpr g.property)
def grid (n : ℕ) : Mux K A (WindowProtocol D n) (Σ i : D, Fiber n i) (n+1) where
  off := gridOffset
  off_pos s := lt_trans (by positivity) (lt_gridOffset s)
  tap s := (P.stretch (P.factor g s)).tap ()
  win F := P.win F.1
  base F := (P.stretch (P.factor g (line F.1 (0, F.2)))).base F.1
  start F := gridOffset (line F.1 (0, F.2))
  start_gt F := lt_gridOffset _
  page F j := line F.1 (j, F.2)
  page_off F j := gridOffset_line ..
  top F j := (P.stretch (P.factor g (line F.1 (j, F.2)))).top F.1 0
private lemma band_grid (F : Σ i : D, Fiber n i) (j : Fin (n+1)) :
    (P.grid g n).band F j =
      (P.stretch (P.factor g (line F.1 (j, F.2)))).base F.1 := by
  apply Band.ext <;> simp [band, bandAt, grid, stretch, factor_line _ _ _ _ j, mul_assoc]
variable [NumberField K] [Finite X]
lemma cost_grid [Nonempty X] {v : FinPlace K} {κ} (L : ScaledModel v κ) (δ : D → ℝ) (n : ℕ) :
    (P.grid g n).cost L (fun F => δ F.1) =
      ∑ s : WindowProtocol D n, (P.stretch (P.factor g s)).cost L δ := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [solo_cost]
  congr 2
  rw [solo_read, read]
  refine congrArg (_ ⊔ ·) (le_antisymm (Finset.sup_le fun F _ =>
    Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_))
  · split
    · next e =>
        subst s
        unfold slot
        rw [band_grid]
        refine Finset.le_sup_of_le (Finset.mem_univ F.1) ?_
        exact le_rfl
    · exact bot_le
  · obtain ⟨⟨j,f⟩, rfl⟩ := (line i).surjective s
    refine (Finset.le_sup_of_le (Finset.mem_univ ⟨i,f⟩)
      (Finset.le_sup_of_le (Finset.mem_univ j) ?_))
    rw [ite_eq_left (by rfl), slot, band_grid]
    exact le_rfl
def gridFee (n : ℕ) : ℝ :=
  ∑ i, P.weight i * (psi (ratio (P.base i)) + (P.win i).rms) /
    ∑ j : Fin (n+1), ratio (P.base i) ^ j.val
lemma fee_grid (n : ℕ) :
    (P.grid g n).fee =
      (∑ s : WindowProtocol D n, (P.factor g s).val) * P.gridFee n := by
  rw [fee, Fintype.sum_sigma, gridFee, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (line i).sum_comp (fun s => (P.factor g s).val), Fintype.sum_prod_type_right,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  have eq :=
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => P.factor_line g i f j
  have pos : 0 < ∑ j : Fin (n+1), ratio (P.base i) ^ j.val :=
    Finset.sum_pos (fun _ _ => pow_pos (ratio_pos _) _) Finset.univ_nonempty
  rw [eq, ← Finset.mul_sum, mul_assoc, mul_div_cancel₀ _ pos.ne']
  simp [grid, stretch, weight, div_eq_mul_inv]
  ring
omit [DecidableEq D] in
lemma Match.limit_gridFee [Nonempty X] {t : Test K A} (hm : P.Match t) :
    Tendsto (P.gridFee) atTop (𝓝 t.fee) := by
  rw [← hm.fee]
  refine tendsto_finsetSum _ fun i _ => ?_
  let q := ratio (P.base i)
  have lim : Tendsto (fun n : ℕ => ∑ j : Fin (n+1), q ^ j.val) atTop
      (𝓝 (1-q)⁻¹) := by
    simp only [Fin.sum_univ_eq_sum_range (fun j => q^j)]
    exact (hasSum_geometric_of_lt_one (ratio_pos _).le
      (ratio_lt _)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have width : (P.base i).width = (1-q) / (P.base i).lo := by
    rw [Band.width, sub_div, show q = _ / _ from rfl,
      div_right_comm (P.base i).lo, div_self (P.base i).pos.ne']
  rw [show (Cmd.win (P.win i) (P.base i)).fee =
      P.weight i * (psi q + (P.win i).rms) / (1-q)⁻¹ by
        simp only [Cmd.fee, width, weight, div_inv_eq_mul, q, ratio]; ring]
  exact tendsto_const_nhds.div lim
    (inv_ne_zero (sub_pos.mpr (ratio_lt _)).ne')
end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end
end

-- OAI.NumberTheory.Beal.WindowPrice.Candidate
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone OAI.NumberTheory.Transcendence.Arith Mean
variable {K : Type} [Field K]
namespace TestPrice
variable {ι : Type*} (p : Mean ι) (b : ι → TestPrice K)
def mean : TestPrice K where
  cost t := p (fun i => (b i).cost t)
private lemma Aff.mean_eq {f : TestPrice K → ℝ} (hf : Aff f) :
    f (mean p b) = p (fun i => f (b i)) := by
  induction hf with
  | const => simp
  | cost => rfl
  | add _ _ h1 h2 => simp only [Mean.add, h1, h2]
  | const_mul _ _ h => simp only [Mean.mul, h]
variable [pr : Profiles] [NumberField K] {v : FinPlace K} {κ : ℝ} {b}
include pr
lemma cost_bdd (h : ∀ i, (b i).At v κ)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) :
    Bdd (fun i => (b i).cost t) := by
  obtain ⟨c, hc⟩ := t.exists_ub v κ
  refine Bdd.of_interval (b := c) (fun i => (h i).cost_nonneg t) fun i => ?_
  simpa only [(h i).cost_zero, zero_add] using
    (h i).cost_le_of_ub (t := t) (c := c) (t' := 0) (fun L => by simpa only [Test.read_zero] using hc L)
private lemma Aff.bdd {f : TestPrice K → ℝ} (hf : Aff f) (h : ∀ i, (b i).At v κ) :
    Bdd (fun i => f (b i)) := by
  induction hf with
  | const => exact Bdd.const _
  | cost t => exact cost_bdd h t
  | add _ _ h1 h2 => exact h1.add h2
  | const_mul _ _ h => exact h.smul _
lemma mean_transfer (h : ∀ i, (b i).At v κ) : (mean p b).Transfer b := by
  refine ⟨fun hf hg he => ?_⟩
  rw [hf.mean_eq, hg.mean_eq]
  exact p.mono (hf.bdd h) (hg.bdd h) he
lemma mean_at (h : ∀ i, (b i).At v κ) : (mean p b).At v κ :=
  (mean_transfer p h).trans h
end TestPrice
namespace Pool
variable [NumberField K] {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.GHZSystem e} (Z : Gauss.Zoom S)
variable (v₀ : FinPlace K) {κ : ℝ}
def frozen (g : Factor) : ScaledModel v₀ 0 :=
  (Z.coldLab v₀).scale g.val g.property
def scaledWarm (v : FinPlace K) (hk : 0 < κ) (g : Factor) (z : Z.Z v κ) : ScaledModel v κ :=
  (Z.thermalLab hk z).scale g.val g.property
def thermal (v : FinPlace K) (hk : 0 < κ) (g : Factor) : TestPrice K :=
  TestPrice.mean (Z.mean v κ) fun z => (scaledWarm Z v hk g z).testPrice
lemma thermal_at [Profiles] (v : FinPlace K) (hk : 0 < κ) (g : Factor) :
    (thermal Z v hk g).At v κ :=
  TestPrice.mean_at _ fun _ => ScaledModel.testPrice_at _
variable [pr : Profiles]
def frame : Frame K where
  C := TestPrice.mean factorMean fun g => (frozen Z v₀ g).testPrice
  W v k := if hk : 0 < k then TestPrice.mean factorMean (thermal Z v hk) else (Z.coldLab v).testPrice
  v₀ := v₀
  ι := Factor
  lab := frozen Z v₀
  ice := TestPrice.mean_transfer _ (fun _ => ScaledModel.testPrice_at _)
  warm v k hk := by rw [dite_eq_left hk]; exact TestPrice.mean_at _ (thermal_at Z v hk)
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A)
def gap (s : Finset (FinPlace K)) (hk : 0 < κ) (g : Factor) : ℝ :=
  ∑ v ∈ s, v.place.weight * ((frozen Z v₀ g).testPrice.cost t - (thermal Z v hk g).cost t)
    - ((frozen Z v₀ g).testPrice.cost (t.discount κ) - (frozen Z v₀ g).testPrice.cost t)
include pr
lemma gap_bdd (s : Finset (FinPlace K)) (hk : 0 < κ) :
    Bdd (gap Z v₀ t s hk) :=
  (Bdd.sum s _ (fun v _ =>
    ((TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) t).sub
      (TestPrice.cost_bdd (thermal_at Z v hk) t)).smul v.place.weight)).sub
    ((TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) (t.discount κ)).sub
      (TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) t))
private lemma C_cost :
    (frame Z v₀).C.cost t = factorMean (fun g => (frozen Z v₀ g).testPrice.cost t) := rfl
private lemma W_cost (v : FinPlace K) (hk : 0 < κ) :
    ((frame Z v₀).W v κ).cost t = factorMean (fun g => (thermal Z v hk g).cost t) := by
  simp [frame, hk, TestPrice.mean]
lemma ok
    (same : t.Taps → ∀ g, (frozen Z v₀ g).testPrice.cost t = (Z.coldLab v₀).testPrice.cost t)
    (hom : ∀ {a : ℝ}, 0 < a → ∀ g, (frozen Z v₀ g).testPrice.cost (t.scale a) =
      a * (frozen Z v₀ g).testPrice.cost t)
    (dom : t.Pure → ∀ v {κ} (hk : 0 < κ) g z,
      (scaledWarm Z v hk g z).testPrice.cost t ≤ (frozen Z v₀ g).testPrice.cost t)
    (pf : ∀ s, t.Covered s → ∀ {κ} (hk : 0 < κ),
      factorMean (gap Z v₀ t s hk) ≤ κ * t.fee) :
    (frame Z v₀).OK t where
  same g ht := by
    change (frozen Z v₀ g).testPrice.cost t = _
    simp [C_cost, same ht]
    exact same ht g
  hom ha := by simp only [C_cost, hom ha, Mean.mul]
  dom v _ hk ht := by
    rw [C_cost, W_cost _ _ _ _ hk]
    refine factorMean.mono (TestPrice.cost_bdd (thermal_at Z v hk) t)
      (TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) t) fun g => ?_
    exact (Z.mean v _).le_const
      (TestPrice.cost_bdd (fun z => (scaledWarm Z v hk g z).testPrice_at) t) (dom ht v hk g)
  pf hk _ ht := by
    rw [← sub_le_iff_le_add']
    have h := pf _ ht hk
    unfold gap at h
    simpa only [C_cost, W_cost _ _ _ _ hk, Mean.sub, Mean.sum, Mean.mul]
      using h
end Pool
end OAI.NumberTheory.Beal.WindowPrice
end
end
end

-- OAI.NumberTheory.Beal.WindowPrice.ProtocolBounds
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.GHZSystem e} (Z : Gauss.Zoom S)
namespace Pool
variable (v₀ : FinPlace K)
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {D : Type} [Fintype D] (P : Mux K A Unit D 1)
variable {κ : ℝ}
variable (h : Z.WindowProtocol)
include h
private lemma stretch (g : Factor) (δ : D → ℝ) :
    (P.stretch g).cost (Z.coldLab v₀) δ =
      g.val * P.cost (frozen Z v₀ g) δ := by
  rw [frozen, (h P).cold_scale, mul_inv_cancel_left₀ g.property.ne']
  rfl
private lemma stretch_v (g : Factor) (v : FinPlace K) (hk : 0 < κ) (z : Z.Z v κ) :
    (P.stretch g).cost (Z.thermalLab hk z) 0 =
      g.val * P.cost (scaledWarm Z v hk g z) 0 := by
  rw [scaledWarm, (h P).thermal_scale, mul_inv_cancel_left₀ g.property.ne']
  rfl
private lemma homogeneous {a : ℝ} (ha : 0 < a) :
    (P.scale a 1 one_pos).cost (Z.coldLab v₀) 0 = a * P.cost (Z.coldLab v₀) 0 := by
  simpa using (h P).hom v₀ 0 ha
variable {t : Test K A} (m : P.Match t)
include m
private lemma same (ht : t.Taps) (g : Factor) :
    (frozen Z v₀ g).testPrice.cost t = (Z.coldLab v₀).testPrice.cost t := by
  apply mul_left_cancel₀ g.property.ne'
  rw [← m.cost₀, ← m.cost₀, ← stretch _ _ _ h, Mux.stretch,
    P.solo_scale_empty (m.win _ ht)]
  exact homogeneous Z v₀ P h g.property
private lemma hom {a : ℝ} (ha : 0 < a) (g : Factor) :
    (frozen Z v₀ g).testPrice.cost (t.scale a) = a * (frozen Z v₀ g).testPrice.cost t := by
  apply mul_left_cancel₀ g.property.ne'
  rw [← m.scaled, ← m.cost₀, mul_left_comm _ a,
    ← stretch _ _ _ h, ← stretch _ _ _ h]
  rw [Mux.stretch, Mux.stretch, P.solo_scale_comm]
  exact homogeneous Z v₀ _ h ha
private lemma dom (ht : t.Pure) (v : FinPlace K) (hk : 0 < κ)
    (g : Factor) (z : Z.Z v κ) :
    (scaledWarm Z v hk g z).testPrice.cost t ≤ (frozen Z v₀ g).testPrice.cost t := by
  rw [← m.cost₀, ← m.cost₀, ← mul_le_mul_iff_right₀ g.property,
    ← stretch _ _ _ h, ← stretch_v _ _ h]
  exact (h (P.stretch g)).dom v₀ (fun i => (m.win _ ht i).1) hk z _
section
variable [DecidableEq D] (g : Factor) (n : ℕ)
private lemma cold_grid :
    (P.grid g n).cost (Z.coldLab v₀) 0 =
      ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
        (frozen Z v₀ (P.factor g s)).testPrice.cost t := by
  refine (P.cost_grid g _ 0 n).trans (Finset.sum_congr rfl fun s _ => ?_)
  rw [stretch _ _ _ h, m.cost₀]
private lemma warm_grid (v : FinPlace K) (hk : 0 < κ) :
    Z.mean v κ (fun z => (P.grid g n).cost (Z.thermalLab hk z) 0) =
      ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
        (thermal Z v hk (P.factor g s)).cost t := by
  have eq (z : Z.Z v κ) :
      (P.grid g n).cost (Z.thermalLab hk z) 0 =
        ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
          (scaledWarm Z v hk (P.factor g s) z).testPrice.cost t := by
    refine (P.cost_grid g _ 0 n).trans (Finset.sum_congr rfl fun s _ => ?_)
    rw [stretch_v _ _ h, m.cost₀]
  simp only [eq, Mean.sum, Mean.mul]
  rfl
variable [pr : Profiles]
include pr
private lemma discount_grid (hk : 0 < κ) :
    (P.grid g n).cost (Z.coldLab v₀) ((P.grid g n).discount κ) ≤
      ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
        (frozen Z v₀ (P.factor g s)).testPrice.cost (t.discount κ) := by
  refine (P.cost_grid g _ (P.discount κ) n).trans_le (Finset.sum_le_sum fun s _ => ?_)
  rw [stretch _ _ _ h]
  exact mul_le_mul_of_nonneg_left (m.discount_le _ hk.le) (P.factor g s).property.le
private lemma gap_grid (V : Finset (FinPlace K)) (hc : t.Covered V) (hk : 0 < κ) :
    ∑ s : Mux.WindowProtocol D n, (P.factor g s).val * gap Z v₀ t V hk (P.factor g s) ≤
      (∑ s : Mux.WindowProtocol D n, (P.factor g s).val) * (κ * P.gridFee n) := by
  have ineq := ((h (P.grid g n)).pf v₀ (V := V) (fun i => m.win _ hc i.1) hk).trans
    (add_le_add (sub_le_sub (discount_grid Z v₀ P h m g n hk) le_rfl) le_rfl)
  simp only [cold_grid _ _ _ h m, warm_grid _ _ h m, P.fee_grid g n] at ineq
  rw [← sub_le_iff_le_add', mul_left_comm κ] at ineq
  refine le_trans (le_of_eq ?_) ineq
  simp only [gap, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 2
  all_goals rw [Finset.sum_comm]; simp only [mul_left_comm]
end
private lemma final_gap [Profiles]
    (V : Finset (FinPlace K)) (hc : t.Covered V) (hk : 0 < κ) :
    factorMean (gap Z v₀ t V hk) ≤ κ * t.fee := by
  classical
  refine ge_of_tendsto' ((Mux.Match.limit_gridFee P m).const_mul κ) fun n => ?_
  exact factorMean_le (gap_bdd Z v₀ t V hk) (P.ratioProd (n := n)) fun g =>
    gap_grid Z v₀ P h m g n V hc hk
omit m in
private theorem literal [Profiles] (ht : t.Literal) : (frame Z v₀).OK t := by
  obtain ⟨D, _, P, m⟩ := Mux.exists_match t ht
  exact ok Z v₀ t (same Z v₀ P h m) (hom Z v₀ P h m)
    (fun hp v _ hk => dom Z v₀ P h m hp v hk)
    (fun s hc _ hk => final_gap Z v₀ P h m s hc hk)
end Pool
theorem exists_system_of_sheet [Profiles]
    (v₀ : FinPlace K) (h : Z.WindowProtocol) : Nonempty (GHZSystem K) :=
  (Pool.frame Z v₀).reduce fun _ => Pool.literal Z v₀ h
end OAI.NumberTheory.Beal.WindowPrice
end
end

-- OAI.NumberTheory.Beal.WindowPrice.LocalLaws
section

end

-- OAI.NumberTheory.Beal.SectorTap.Tile
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Read
open Cone SectorTap NumberField Filter Real
variable {ι : Type} {u : Ultrafilter ι}
variable {K S : Type} [Field K] [NumberField K] [Finite S]
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {c : Cut} {d R ℓ : ℝ} {f : X → 𝓞 K}
private theorem tile_bound (L : Series u) (b : Module.Basis S ℤ (𝓞 K))
    (hd : 0 ≤ d) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed c.I f)
    (hb : ∀ x i, |(b.equivFun (f x) i : ℝ)| ≤ exp R)
    (p : ℕ) [NeZero p] {g : X → ModO K p}
    (hg : A.Typed c.J g) :
    (tapMod c d 0 (fun x => f x + ModO.rep b (g x)) :
      Read L (fun _ => A)).UB ⊥ (Asymptotic.const u
        (c.J.mass * d * (Nat.card S * log (p + 2 * exp (R+ℓ+ℓ))) +
          2 * fee (Nat.card (Unit × S)) d (c.I.hi - c.I.lo) R ℓ)) := by
  obtain ⟨Y,_,_,B,e,proj,k,hs⟩ := exists_cast (c := c) (r := fun _ : Unit => R)
    L b le_rfl hd hR hℓ (hf.post (fun x (_ : Unit) => x)) (fun _ => hR)
    (fun _ => le_rfl) (fun x _ => hb x)
  let z (x : X) := ModO.rep b (g x)
  let v (t : Y × Box S (fun _ : Unit => R+ℓ+ℓ)) := t.2.val b () + z (proj t)
  have hz : A.Typed c.J z := hg.post (ModO.rep b)
  have hv : (B.prod (Env.atom c.J _)).Typed c.J v := by
    intro t t' h
    unfold v
    rw [hz (k.loc h), h.2 le_rfl]
  have hcard : log (Set.range v).ncard ≤ Nat.card S * log (p + 2 * exp (R+ℓ+ℓ)) := by
    let := Fintype.ofFinite S
    refine (log_range_le v b.equivFun b.equivFun.injective
      (fun _ => -exp (R+ℓ+ℓ)) (fun _ => exp (R+ℓ+ℓ) + p - 1) ?_).trans ?_
    · intro t i
      obtain ⟨hz1,hz2⟩ := ModO.rep_bound b (g (proj t)) i
      have hzlo : 0 ≤ (b.equivFun (z (proj t)) i : ℝ) := by exact_mod_cast hz1
      have hzhi : (b.equivFun (z (proj t)) i : ℝ) + 1 ≤ p := by
        exact_mod_cast Int.add_one_le_iff.mpr hz2
      obtain ⟨hl,hh⟩ := abs_le.mp (t.2.val_bound b () i)
      simp only [v, map_add, Pi.add_apply, Int.cast_add]
      exact ⟨by linarith, by linarith⟩
    · simp [Nat.card_eq_fintype_card]
      ring_nf
      exact le_rfl
  rw [map_add]
  refine k.ub ?_
  have hu := tap_ub (L := L) (up d) 0 (.of_forall fun _ => hv)
  simp only [tap_zero, temp_up, temp_zero, sub_zero, max_eq_left hd, Sector.width_const,
    Asymptotic.mk_const] at hu
  refine ((hu.sup_right e).mono ?_ (sup_le_sup_right bot_le _)).weaken
    (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left hcard (mul_nonneg c.J.mass_pos.le hd)))
  refine le_iff.mpr fun W t ht => ?_
  obtain ⟨ht,he⟩ := World.sees_sup.mp ht
  obtain ⟨ha,hat⟩ := World.sees_tap.mp ht
  have htv : W.HasTapMod c d 0 (fun i w => v (t i w)) :=
    World.hasTapMod_of_at (ha.typed (.of_forall fun _ => hv.mono c.le)) (ha.zero.map _)
      hat (by simp)
  have hfz : A.Typed c.I (fun x => f x + z x) := fun _ _ h => by
    simp only [hf h, hz.mono c.le h]
  refine k.sees.mpr ⟨ha, World.sees_tapMod_of hfz (ha.map k.loc_ev) ?_⟩
  refine ((hs W t he ()).add htv).congr (.of_forall fun _ => funext fun _ => ?_)
  simp [v, z, ← add_assoc]
private theorem tile_small (a n d D R : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ n)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∃ ℓ : ℝ, 0 ≤ ℓ ∧
      a * (n * log (p + 2 * exp (R+ℓ+ℓ))) + 2 * fee n d D R ℓ
        ≤ a * n * log p + ε / log p := by
  let C := a*n*(2*exp R) + 2*(d*n*(R+14+4*D))
  have ht : Tendsto (fun p : ℕ => log p / 9) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have he : Tendsto (fun t : ℝ => (9*C) * (t * exp (-t))) atTop (nhds 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (9*C)
  filter_upwards [eventually_gt_atTop 1, (he.comp ht).eventually (ge_mem_nhds hε)] with p hp he
  let t := log p / 9
  change (9*C) * (t * exp (-t)) ≤ ε at he
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := hp1.trans' one_pos
  have hl := log_pos hp1
  have ht : 0 < t := by unfold t; positivity
  refine ⟨4*t, by positivity, ?_⟩
  have hx : log (p + 2 * exp (R+4*t+4*t)) ≤ log p + 2*exp R * exp (-t) := by
    refine log_le_log_add (by positivity) hp0 (le_of_eq ?_)
    rw [show R+4*t+4*t = R + -t + log p by unfold t; ring,
      exp_add, exp_add, exp_log hp0]
    ring
  calc
    _ ≤ a * (n * (log p + 2*exp R * exp (-t))) + 2 * fee n d D R (4*t) := by gcongr
    _ = a*n*log p + C*exp (-t) := by
      unfold C fee
      rw [show -(4*t)/4 = -t by ring]
      ring
    _ ≤ _ := by
      refine add_le_add le_rfl ((le_div_iff₀ hl).mpr ?_)
      rw [show log p = 9*t by unfold t; ring]
      linarith
theorem tile_ub (b : Module.Basis S ℤ (𝓞 K))
    (hd : 0 ≤ d) (hf : A.Typed c.I f) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ [NeZero p] {ι : Type} {u : Ultrafilter ι} (L : Series u),
      (tapMod c d 0 (fun x => f x.1 + ModO.rep b x.2) :
        Read L (fun _ => A.prod (Env.atom c.J (ModO K p)))).UB ⊥
        (Asymptotic.const u (c.J.mass * d * Module.finrank ℚ K * log p + ε / log p)) := by
  obtain ⟨R,hR,hb⟩ := exists_bound b f
  let := Fintype.ofFinite S
  have hcard : Module.finrank ℚ K = Nat.card S := by
    rw [← RingOfIntegers.rank, Module.finrank_eq_card_basis b, Nat.card_eq_fintype_card]
  have ha := mul_nonneg c.J.mass_pos.le hd
  filter_upwards [tile_small _ (Nat.card S) d (c.I.hi - c.I.lo) R ha
    (by positivity) ε hε] with p hp
  obtain ⟨ℓ,hℓ,h⟩ := hp
  intro _ ι u L
  refine (tile_bound L b hd hR hℓ (hf.comp Env.local_fst) (fun x => hb x.1) p
    (Env.local_atom.mp Env.local_snd)).weaken (Asymptotic.const_le.mpr ?_)
  simpa [Nat.card_prod, hcard] using h
end OAI.NumberTheory.Beal.ProbeCalculus.Read
end
end
end

-- OAI.NumberTheory.Beal.SectorTap.SweepDefinitions
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
open Cone NumberField Real
structure Residual {K : Type} [Field K] [NumberField K] {A : Type} [Fintype A]
    (B : Matrix A A (𝓞 K)) (h w : A → ℝ) (len : (K →+* ℂ) → A → ℝ) where
  rank : A → ℕ
  lo : (K →+* ℂ) → Matrix A A ℂ
  diag : ∀ σ a, lo σ a a = 1
  tri : ∀ σ a b, lo σ a b ≠ 0 → a = b ∨ rank b < rank a ∧ h a ≤ h b
  nonneg : ∀ σ a, 0 ≤ len σ a
  norm_sq : ∀ σ a,
    ∑ b, ‖(lo σ * B.map (fun x => σ x)) a b‖ ^ 2 * exp (2 * w b) ≤ exp (2 * len σ a)
def SweepEntropy (K : Type) [Field K] [NumberField K] (d : ℝ) : Prop :=
  ∀ {ι : Type} {u : Ultrafilter ι} [Fact (¬ CountableInterFilter u.toFilter)] (L : Series u)
    {A : Type} [Fintype A] {B : Matrix A A (𝓞 K)} {h w : A → ℝ} {len : (K →+* ℂ) → A → ℝ},
    Residual B h w len →
    ∀ {c : Cut} {t H R : ℝ}, c.I.hi - c.I.lo ≤ 2 → 0 ≤ t → t ≤ H →
    (∀ a, h a ∈ Set.Icc t H) → d ≤ R → (∀ a, w a ∈ Set.Icc 0 R) →
    ∀ {X : Type} [Finite X] [Nonempty X] {E : Env X} (f : A → X → 𝓞 K),
    (∀ a, E.Typed c.I (f a)) →
    (∀ (σ : K →+* ℂ) a x, ‖σ (f a x)‖ ≤ exp (w a + d)) →
    (Finset.univ.sup (fun a => Read.tapMod c (h a) 0 (fun x => ∑ b, B a b * f b x)) :
      Read L (fun _ => E)).Bound (Finset.univ.sup fun a => Read.tapMod c t 0 (f a))
      (Asymptotic.const u (c.J.mass * (∑ a, (h a - t) * ((∑ σ, len σ a) + d^2))
        + Fintype.card A * (d * H * R * exp (-d/4))))
end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
end
end
end

-- OAI.NumberTheory.Beal.SectorTap.SweepRecover
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap.Residual
open Cone NumberField
open scoped Matrix
variable {K : Type} [Field K] [NumberField K] {A : Type} [Fintype A]
variable {B : Matrix A A (𝓞 K)} {h w : A → ℝ} {len : (K →+* ℂ) → A → ℝ}
variable (r : Residual B h w len)
def value (a : A) (σ : K →+* ℂ) (y : A → 𝓞 K) : ℂ :=
  ∑ b, r.lo σ a b * σ ((B *ᵥ y) b)
theorem value_eq_sum (a : A) (σ : K →+* ℂ) (y : A → 𝓞 K) :
    r.value a σ y = ∑ b, (r.lo σ * B.map (fun x => σ x)) a b * σ (y b) := by
  simp [value, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_comm]
def code (a : A) (σ : K →+* ℂ) (y : A → 𝓞 K) : ℤ :=
  ⌊(r.value a σ y).re + (r.value a σ y).im⌋
private theorem lattice {x : 𝓞 K} (hx : ∀ σ : K →+* ℂ, |(σ x).re + (σ x).im| < 1) :
    x = 0 := by
  by_contra hn
  obtain ⟨σ,hσ⟩ := exists_conjugate_one_le_norm hn
  have hp := abs_lt.mp (hx σ)
  have hn := abs_lt.mp (hx ((starRingEnd ℂ).comp σ))
  simp only [RingHom.comp_apply, Complex.conj_re, Complex.conj_im] at hn
  refine (hσ.trans (Complex.norm_le_abs_re_add_abs_im _)).not_gt ?_
  rw [abs_eq_max_neg, abs_eq_max_neg, max_add, add_max, add_max, max_lt_iff, max_lt_iff,
    max_lt_iff]
  exact ⟨⟨hp.2,hn.2⟩,⟨by linarith, by linarith⟩⟩
private theorem inject {y z : A → 𝓞 K} {d : ℝ}
    (hc : ∀ a, d ≤ h a → ∀ σ, r.code a σ y = r.code a σ z)
    (a : A) (ha : d ≤ h a) :
    (B *ᵥ y) a = (B *ᵥ z) a := by
  induction a using (measure r.rank).wf.induction with
  | h a ih =>
    refine sub_eq_zero.mp (lattice fun σ => ?_)
    have he : r.value a σ y - r.value a σ z = σ ((B *ᵥ y) a - (B *ᵥ z) a : 𝓞 K) := by
      rw [value, value, ← Finset.sum_sub_distrib, Finset.sum_eq_single a]
      · simp [r.diag]
      · intro b _ hba
        by_cases hn : r.lo σ a b = 0
        · simp [hn]
        obtain ⟨hlt,hle⟩ := (r.tri σ a b hn).resolve_left (Ne.symm hba)
        rw [ih b hlt (ha.trans hle), sub_self]
      · simp
    rw [← he, Complex.sub_re, Complex.sub_im, sub_add_sub_comm]
    exact Int.abs_sub_lt_one_of_floor_eq_floor (hc a ha σ)
theorem recover {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {W : World L} {y : W.Val (fun _ => A → 𝓞 K)}
    (hc : ∀ a σ, W.At (up (h a)) (fun i v => r.code a σ (y i v))) (a : A) :
    W.At (up (h a)) (fun i v => (B *ᵥ y i v) a) := by
  have hat : W.At (up (h a))
      (fun i v (b : {b // h a ≤ h b}) σ => r.code b.val σ (y i v)) :=
    World.at_pi.mpr fun b => World.at_pi.mpr fun σ =>
      (hc b.val σ).cool (fun _ => by simpa using b.property)
  exact hat.of_factors (.of_forall fun _ _ _ he =>
    r.inject (fun b hb σ => congrFun (congrFun he ⟨b,hb⟩) σ) a le_rfl)
end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap.Residual
end
end
end

-- OAI.NumberTheory.Beal.SectorTap.SweepPrice
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
open Cone Real
open scoped BigOperators
open Equiv
private theorem zig_bound (n : ℤ) : (intEquivNat n : ℝ) ≤ 2 * |(n : ℝ)| := by
  have h : (intEquivNat n : ℤ) ≤ 2 * |n| := by
    cases n with
    | ofNat k =>
      change ((2 * k : ℕ) : ℤ) ≤ _
      simp
    | negSucc k =>
      change ((2 * k + 1 : ℕ) : ℤ) ≤ _
      rw [abs_of_neg (Int.negSucc_lt_zero k)]
      omega
  exact_mod_cast h
private def charge (s : ℝ) (n : ℤ) : ℝ :=
  s + (intEquivNat n + 1) * exp (-s)
private theorem charge_kraft (s : ℝ) (t : Finset ℤ) :
    ∑ n ∈ t, exp (-charge s n) ≤ 1 := by
  let E := exp (-s)
  let q := exp (-E)
  have hq : 0 ≤ q := (exp_pos _).le
  have hq' : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (exp_pos _))
  have h1q := sub_pos.mpr hq'
  have hs := intEquivNat.hasSum_iff.mpr
    ((hasSum_geometric_of_lt_one hq hq').mul_right (1-q))
  rw [inv_mul_cancel₀ h1q.ne'] at hs
  simp only [Function.comp_def] at hs
  refine le_trans ?_ (sum_le_hasSum t (by intros; positivity) hs)
  have h : q * E ≤ 1-q := by
    rw [le_sub_iff_add_le, ← mul_add_one]
    exact (mul_le_mul_of_nonneg_left (add_one_le_exp E) hq).trans
      (le_of_eq (by simp [q, ← exp_add]))
  refine Finset.sum_le_sum fun n _ => le_trans ?_ (mul_le_mul_of_nonneg_left h (pow_nonneg hq _))
  unfold q
  rw [show -charge s n = intEquivNat n * -E + (-E + -s) by unfold charge E; ring,
    exp_add, exp_nat_mul, exp_add]
private theorem charge_le {s : ℝ} (hs : 0 ≤ s) (z : ℂ) :
    charge s ⌊z.re + z.im⌋ ≤ (s + 5) + ‖z‖^2 * (2 * exp (-s)^2) := by
  have hf : |(⌊z.re + z.im⌋ : ℝ)| ≤ 2 * ‖z‖ + 1 := by
    have hr := abs_le.mp (Complex.abs_re_le_norm z)
    have hi := abs_le.mp (Complex.abs_im_le_norm z)
    rw [abs_le]
    constructor
    · linarith [Int.lt_floor_add_one (z.re + z.im)]
    · linarith [Int.floor_le (z.re + z.im)]
  unfold charge
  calc
    _ ≤ s + (2 * (2 * ‖z‖ + 1) + 1) * exp (-s) := by
      grw [zig_bound, hf]
    _ ≤ _ := by
      have he : exp (-s) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hs)
      linear_combination 3 * he + 2 * (sq_nonneg (‖z‖ * exp (-s) - 1))
theorem tap_floor_bound {ι : Type} {u : Ultrafilter ι} (L : Series u)
    {X : Type} [Fintype X] [Nonempty X] {E : Env X} {J : Sector}
    {a b s : ℝ} (hab : a ≤ b) (hs : 0 ≤ s) (z : X → ℂ)
    (ht : E.Typed J z) (hm : (𝔼 x, ‖z x‖^2) ≤ exp s ^ 2) :
    let f : ι → X → ℤ := fun _ x => ⌊(z x).re + (z x).im⌋
    (Read.tap (up b) f : Read L (fun _ => E)).Bound (Read.tap (up a) f)
      (Asymptotic.const u (J.mass * (b - a) * (s + 7))) := by
  refine (Read.tap_bound _ _ (.of_forall fun _ => ht.post (fun v => ⌊v.re + v.im⌋))
    (fun _ => charge s) (.of_forall fun _ t _ => charge_kraft s t)).weaken ?_
  simp only [temp_up, max_eq_left (sub_nonneg.mpr hab), Sector.width_const, tsum_fintype,
    Nat.card_eq_fintype_card, Asymptotic.mk_const, Asymptotic.const_le]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg J.mass_pos.le (sub_nonneg.mpr hab))
  rw [← Finset.card_univ, ← Finset.expect_eq_sum_div_card]
  refine (Finset.expect_le_expect fun x _ => charge_le hs (z x)).trans ?_
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.expect_mul]
  grw [hm]
  rw [mul_left_comm, ← mul_pow, ← exp_add, add_neg_cancel, exp_zero]
  linarith
end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
end
end
end

-- OAI.NumberTheory.Beal.SectorTap.SweepRaise
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap.Residual
open Cone Real NumberField
open scoped BigOperators Matrix
variable {X A : Type}
section Moment
variable [Fintype X]
private theorem flip_pair (f g : X → ℂ) (e : X ≃ X)
    (hf : ∀ x, f (e x) = f x) (hg : ∀ x, g (e x) = -g x) :
    (𝔼 x, ‖g x + f x‖^2) = (𝔼 x, ‖g x‖^2) + 𝔼 x, ‖f x‖^2 := by
  simp_rw [add_comm (g _) (f _)]
  rw [add_comm]
  have h : (𝔼 x, ‖f x - g x‖^2) = (𝔼 x, ‖f x + g x‖^2) :=
    Fintype.expect_equiv e _ _ fun x => by rw [hf, hg, sub_eq_add_neg]
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [two_mul]
  nth_rw 2 [← h]
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib, Finset.mul_expect]
  exact Finset.expect_congr rfl fun x _ => parallelogram_law_with_norm ℝ (f x) (g x)
private theorem flip_sum (f : X → A → ℂ)
    (hf : ∀ a, ∃ e : X ≃ X, (∀ x, f (e x) a = -f x a) ∧
      (∀ x b, b ≠ a → f (e x) b = f x b)) (s : Finset A) :
    (𝔼 x, ‖∑ a ∈ s, f x a‖^2) = ∑ a ∈ s, 𝔼 x, ‖f x a‖^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨e,he,h⟩ := hf a
    simp only [Finset.sum_insert ha]
    rw [← ih]
    exact flip_pair _ _ e (fun x => Finset.sum_congr rfl fun b hb =>
      h x b (ne_of_mem_of_not_mem hb ha)) he
end Moment
variable {K : Type} [Field K] [NumberField K] [Fintype A] [Nonempty X]
variable {B : Matrix A A (𝓞 K)} {h w : A → ℝ} {len : (K →+* ℂ) → A → ℝ}
variable (r : Residual B h w len)
private theorem moment [Fintype X] (y : X → A → 𝓞 K) (q : ℝ)
    (hy : ∀ a, ∃ e : X ≃ X, (∀ x, y (e x) a = -y x a) ∧
      (∀ x b, b ≠ a → y (e x) b = y x b))
    (hn : ∀ x (σ : K →+* ℂ) a, ‖σ (y x a)‖ ≤ exp (w a + q))
    (a : A) (σ : K →+* ℂ) :
    (𝔼 x, ‖r.value a σ (y x)‖^2) ≤ exp (len σ a + q)^2 := by
  simp_rw [value_eq_sum]
  rw [flip_sum]
  · rw [← exp_nat_mul, Nat.cast_ofNat, mul_add, exp_add]
    grw [← r.norm_sq σ a]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_assoc, ← exp_add, ← mul_add, two_mul, exp_add, ← pow_two]
    exact Finset.expect_le Finset.univ_nonempty (fun x _ => by
      rw [norm_mul, mul_pow]
      gcongr
      exact hn x σ b)
  · intro b
    obtain ⟨e,h₁,h₂⟩ := hy b
    exact ⟨e,fun x => by simp [h₁], fun x c h => by rw [h₂ x c h]⟩
variable {ι : Type} {u : Ultrafilter ι} [Finite X]
include r
theorem literal_bound (L : Series u) {E : Env X} {J : Sector}
    {t q : ℝ} (ht : ∀ a, t ≤ h a) (hq : 0 ≤ q) {y : X → A → 𝓞 K}
    (hy : E.Typed J y)
    (hflip : ∀ a, ∃ e : X ≃ X, (∀ x, y (e x) a = -y x a) ∧
      (∀ x b, b ≠ a → y (e x) b = y x b))
    (hn : ∀ x (σ : K →+* ℂ) a, ‖σ (y x a)‖ ≤ exp (w a + q)) :
    (Finset.univ.sup (fun a => Read.tap (up (h a)) (fun _ x => (B *ᵥ y x) a)) :
      Read L (fun _ => E)).Bound (Read.tap (up t) (fun _ => y))
      (Asymptotic.const u (J.mass * ∑ a, (h a - t) *
        ((∑ σ, len σ a) + Module.finrank ℚ K * (q + 7)))) := by
  let := Fintype.ofFinite X
  let p (a : A) (σ : K →+* ℂ) := J.mass * (h a - t) * (len σ a + q + 7)
  let R (d : ℝ) (a : A) (σ : K →+* ℂ) : Read L (fun _ => E) :=
    Read.tap (up d) fun _ x => r.code a σ (y x)
  have hb :
      (Finset.univ.sup fun a => Finset.univ.sup (R (h a) a)).Bound
        (Finset.univ.sup fun a => Finset.univ.sup (R t a))
        (∑ a, ∑ σ, Asymptotic.const u (p a σ)) :=
    Read.bound_finset_sup fun a _ => Read.bound_finset_sup fun σ _ =>
      tap_floor_bound L (ht a) (add_nonneg (r.nonneg σ a) hq) _
        (hy.post (r.value a σ)) (r.moment y q hflip hn a σ)
  have hp : (∑ a, ∑ σ, p a σ) =
      J.mass * ∑ a, (h a - t) * ((∑ σ, len σ a) + Module.finrank ℚ K * (q + 7)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold p
    rw [← Finset.mul_sum, mul_assoc]
    simp_rw [add_assoc (len _ _)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Embeddings.card]
  rw [← hp]
  simp only [← map_sum] at hb
  refine hb.mono (Read.le_iff.mpr fun W x => ?_) ?_
  · simp only [R, World.sees_finset_sup, Finset.mem_univ, forall_true_left, World.sees_tap]
    rintro ⟨hx,hc⟩
    exact ⟨hx,fun a => ⟨hx, r.recover (fun b σ => ((hc b).2 σ).2) a⟩⟩
  · refine Finset.sup_le fun a _ => Finset.sup_le fun σ _ =>
      Read.le_iff.mpr fun W x => ?_
    simp only [R, World.sees_tap]
    exact fun ⟨hx,hy⟩ => ⟨hx, hy.map _⟩
end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap.Residual
end
end
end

-- OAI.NumberTheory.Beal.SectorTap.SweepBasis
-- Copyright (c) 2024 Michail Karatarakis. All rights reserved.
-- Authors: Michail Karatarakis
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
open NumberField Module Real Filter
variable (K : Type) [Field K] [NumberField K]
theorem sweep_basis : ∀ᶠ d in atTop, ∃ b : Basis (K →+* ℂ) ℤ (𝓞 K),
    (∀ (x : 𝓞 K) r, (∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp r) →
      ∀ i, |(b.equivFun x i : ℝ)| ≤ exp (r + d)) ∧
    ∀ (x : 𝓞 K) r, (∀ i, |(b.equivFun x i : ℝ)| ≤ exp r) →
      ∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp (r + d) := by
  classical
  let b := (RingOfIntegers.basis K).reindex (equivReindex K).symm
  obtain ⟨c,hc⟩ : ∃ c, ∀ (x : 𝓞 K) i, |(b.equivFun x i : ℝ)| ≤ c * house (x : K) := by
    have h := house.basis_repr_norm_le_const_mul_house K
    simp only [Basis.repr_reindex, Finsupp.equivMapDomain_apply, Equiv.symm_symm, integralBasis_repr_apply,
      eq_intCast, Rat.cast_intCast, Complex.norm_intCast] at h
    simp only [b, Basis.equivFun_apply, Basis.repr_reindex, Finsupp.equivMapDomain_apply, Equiv.symm_symm]
    exact ⟨_,h⟩
  filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop c),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (ModO.repConstant b))] with d hd hd'
  refine ⟨b,fun x r h i => ?_, fun x r h σ => ?_⟩
  · have hx : house (x : K) ≤ exp r := (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr h
    rw [add_comm, exp_add]
    exact (hc x i).trans (mul_le_mul hd hx (house_nonneg _) (exp_pos _).le)
  · rw [add_comm, exp_add]
    exact (ModO.norm_le b x σ (exp_pos _).le h).trans
      (mul_le_mul_of_nonneg_right hd' (exp_pos _).le)
end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
end
end
end

-- OAI.NumberTheory.Beal.SectorTap.Sweep
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
open Cone Filter NumberField Real
open scoped Matrix
section
variable {K : Type} [Field K] [NumberField K] {A : Type} [Fintype A]
variable {B : Matrix A A (𝓞 K)} {h : A → ℝ}
variable {ι : Type} {u : Ultrafilter ι} [Fact (¬ CountableInterFilter u.toFilter)] {L : Series u}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {c : Cut} {t H δ : ℝ} {E : Env X} {F : Env Y}
private theorem transfer {f : A → X → 𝓞 K} {proj : Y → X} {y : Y → A → 𝓞 K}
    {e : Read L (fun _ => F)} {p : ℝ}
    (ht : t ≤ H) (hh : ∀ a, h a ≤ H)
    (hf : ∀ a, E.Typed c.I (f a)) (hy : F.Typed c.J y)
    (k : Extension E proj e δ)
    (hs : ∀ (W : World L) z, W.Sees e z → ∀ a, W.HasTapMod c H 0
      (fun i v => f a (proj (z i v)) - y (z i v) a))
    (hb : (Finset.univ.sup (fun a => Read.tap (up (h a)) (fun _ x => (B *ᵥ y x) a)) :
      Read L (fun _ => F)).Bound (Read.tap (up t) (fun _ => y)) (Asymptotic.const u p)) :
    (Finset.univ.sup (fun a => Read.tapMod c (h a) 0 (fun x => ∑ b, B a b * f b x)) :
      Read L (fun _ => E)).Bound (Finset.univ.sup fun a => Read.tapMod c t 0 (f a))
      (Asymptotic.const u (p + δ)) := by
  rw [map_add]
  refine k.bound ((hb.sup_right e).mono (Read.le_iff.mpr fun W z => ?_)
    (Read.le_iff.mpr fun W z => ?_))
  · rw [World.sees_sup, k.sees, World.sees_finset_sup, World.sees_finset_sup]
    rintro ⟨⟨hz,hr⟩,he⟩
    have hp := hz.map k.loc_ev
    refine ⟨hz,hp,fun a ha => ?_⟩
    have ht' : E.Typed c.I (fun x => ∑ b, B a b * f b x) := fun _ _ hx =>
      Finset.sum_congr rfl fun b _ => by rw [hf b hx]
    refine World.sees_tapMod_of ht' hp ?_
    have h1 : W.HasTapMod c (h a) 0 (fun i v => (B *ᵥ y (z i v)) a) :=
      (World.hasTapMod_iff_at
        (hz.typed (.of_forall fun _ => hy.post (fun v => (B *ᵥ v) a)))
        (hz.zero.map _)).mpr (World.sees_tap.mp (hr a ha)).2
    have h2 := World.hasTapMod_pointwise_sum (s := Finset.univ) (fun b _ =>
      ((hs W z he b).mono (hh a)).mul_left (B a b))
    refine (h2.add h1).congr (.of_forall fun _ => funext fun _ => ?_)
    simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  · rw [k.sees_sup, World.sees_sup, World.sees_tap, World.sees_finset_sup]
    rintro ⟨⟨-,hr⟩,he⟩
    refine ⟨⟨he.assigns, World.at_pi.mpr fun a => ?_⟩, he⟩
    have h1 := ((World.sees_tapMod (hf a)).mp (hr a (Finset.mem_univ a))).2
    have h2 : W.HasTapMod c t 0 (fun i v => y (z i v) a) :=
      (h1.sub ((hs W z he a).mono ht)).congr (.of_forall fun _ => funext fun _ => by simp)
    exact h2.at_exact (he.assigns.typed (.of_forall fun _ => hy.post (fun v => v a)))
end
private theorem fee_small {d R H n m : ℝ}
    (hd : 50 ≤ d) (hm : 8 * m ≤ d) (hR : d ≤ R) (hH : 0 ≤ H)
    (hn : 0 ≤ n) (hm0 : 0 ≤ m) :
    2 * fee (n * m) H 2 (3 * R) d ≤ n * (d * H * R * exp (-d/4)) := by
  have hR0 : 0 ≤ R := by linarith
  calc
    _ ≤ 2 * (H * (n*m) * (4*R) * exp (-d/4)) := by
      unfold fee
      gcongr
      linarith
    _ = n * ((8*m) * H * R * exp (-d/4)) := by ring
    _ ≤ _ := by gcongr
private theorem overhead {d m : ℝ} (hd : 50 ≤ d) (hm : 8 * m ≤ d) (hm0 : 0 ≤ m) :
    m * (5 * d + 7) ≤ d ^ 2 := by
  have hd0 : 0 ≤ d := by linarith
  calc
    _ ≤ m * (8 * d) := by gcongr; linarith
    _ = (8*m) * d := by ring
    _ ≤ d * d := by gcongr
    _ = _ := by ring
theorem sweep_entropy (K : Type) [Field K] [NumberField K] :
    ∀ᶠ d in atTop, SweepEntropy K d := by
  filter_upwards [sweep_basis K, eventually_ge_atTop 50,
    eventually_ge_atTop (8 * (Module.finrank ℚ K : ℝ))] with d hb hd hm
  obtain ⟨b,hbin,hbout⟩ := hb
  have hd0 : 0 ≤ d := le_trans (by norm_num) hd
  intro ι u _ L A _ B h w len r c t H R hc ht htH hh hR hw X _ _ E f hf hn
  have hH := ht.trans htH
  have hR0 := hd0.trans hR
  let rad (a : A) := w a + d + d
  have hr (a) : 0 ≤ rad a := add_nonneg (add_nonneg (hw a).1 hd0) hd0
  have hr' (a) : rad a ≤ 3 * R := by
    unfold rad
    linarith only [(hw a).2, hR]
  have hfv : E.Typed c.I (fun x a => f a x) := fun _ _ hx => funext fun a => hf a hx
  obtain ⟨Y,_,_,G,e,proj,k,hs⟩ := exists_cast L b hc hH (by positivity) hd0 hfv hr hr'
    (fun x a => hbin _ _ (fun σ => hn σ a x))
  let Z := Box (K →+* ℂ) (fun a => rad a + d + d)
  let y (x : Y × Z) := Box.val b x.2
  have hy : (G.prod (Env.atom c.J Z)).Typed c.J y :=
    (Env.local_atom.mp Env.local_snd).post (Box.val b)
  have hflip (a) : ∃ g : Y × Z ≃ Y × Z, (∀ x, y (g x) a = -y x a) ∧
      (∀ x b, b ≠ a → y (g x) b = y x b) := by
    obtain ⟨g,hg,hg'⟩ := Box.exists_flip (r := fun a => rad a + d + d) b a
    exact ⟨(Equiv.refl Y).prodCongr g, fun x => hg x.2, fun x => hg' x.2⟩
  have hyn (x) (σ : K →+* ℂ) (a) : ‖σ (y x a)‖ ≤ exp (w a + 5*d) := by
    rw [show w a + 5*d = rad a + d + d + d by unfold rad; ring]
    exact hbout _ _ (Box.val_bound b x.2 a) σ
  have hlit := r.literal_bound L (fun a => (hh a).1) (by positivity) hy hflip hyn
  refine (transfer htH (fun a => (hh a).2) hf hy k hs hlit).weaken
    (Asymptotic.const_le.mpr (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (overhead hd hm (by positivity)))
        (sub_nonneg.mpr (hh a).1)) c.J.mass_pos.le
  · rw [Nat.card_eq_fintype_card, Fintype.card_prod, Embeddings.card, Nat.cast_mul]
    exact fee_small hd hm hR hH (by positivity) (by positivity)
end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
end
end
end
