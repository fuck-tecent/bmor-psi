import Mathlib
import Conjectures.Goldbach.BealFourBox.L000

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.ProbeCalculus.SaturationAssignments
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation
namespace World
theorem shiftSeq_ctx (W : World L) (s : ι → Plane) (c : Chart L) :
    (W.shiftSeq s).ctx c = (W.ctx c).shift s :=
  (Ctx.shift_shift ..).symm
theorem assigns_iff : W.Assigns A x ↔ W.Local A x ∧ W.At 0 x := by
  unfold Assigns Local At AtSeq Ctx.Assigns
  rw [eventually_and]
  rw [and_and_and_comm, and_self]; rfl
theorem atSeq_const (W : World L) (s : ι → Plane) (f : ∀ i, X i) :
    W.AtSeq s (fun i _ => f i) :=
  ⟨adm_const .., .of_forall fun _ => Ctx.at_const ..⟩
theorem at_const (W : World L) (a : Plane) (f : ∀ i, X i) :
    W.At a (fun i _ => f i) :=
  atSeq_const ..
theorem Assigns.zero (hx : W.Assigns A x) : W.At 0 x :=
  (assigns_iff.mp hx).2
theorem Assigns.loc (hx : W.Assigns A x) : W.Local A x := (assigns_iff.mp hx).1
theorem assigns_const (W : World L) (A : ∀ i, Env (X i)) (f : ∀ i, X i) :
    W.Assigns A (fun i _ => f i) :=
  assigns_iff.mpr ⟨local_const .., at_const ..⟩
theorem Assigns.typed (hx : W.Assigns A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    W.Typed I (fun i w => f i (x i w)) :=
  hx.loc.typed hf
theorem assigns_atom :
    W.Assigns (fun i => Env.atom I (X i)) x ↔ W.Typed I x ∧ W.At 0 x := by
  rw [assigns_iff, local_atom]
@[simp] theorem atSeq_zero [∀ i, Zero (X i)] : W.AtSeq s (0 : W.Val X) :=
  W.atSeq_const _ (fun _ => 0)
@[simp] theorem at_zero [∀ i, Zero (X i)] : W.At a (0 : W.Val X) :=
  W.at_const _ (fun _ => 0)
variable [Costs]
theorem AtSeq.cool (hx : W.AtSeq s x)
    (h : ∀ᶠ i in u, ∀ r, temp r (t i) ≤ temp r (s i)) :
    W.AtSeq t x :=
  ⟨hx.1, hx.2.mono fun _ hc => hc.cool h⟩
theorem At.cool (hx : W.At a x) (h : ∀ r, temp r b ≤ temp r a) :
    W.At b x :=
  AtSeq.cool hx (.of_forall fun _ => h)
theorem AtSeq.cool_on (hx : W.AtSeq s x) (hi : W.Typed I x)
    (h : ∀ᶠ i in u, ∀ r ∈ I, temp r (t i) ≤ temp r (s i)) :
    W.AtSeq t x :=
  ⟨hx.1, (hx.2.and hi.2).mono fun _ hc => hc.1.cool_on hc.2 h⟩
theorem At.cool_on (hx : W.At a x) (hi : W.Typed I x)
    (h : ∀ r ∈ I, temp r b ≤ temp r a) :
    W.At b x :=
  AtSeq.cool_on hx hi (.of_forall fun _ => h)
theorem AtSeq.of_factors (hx : W.AtSeq s x)
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.AtSeq s y :=
  ⟨hx.1.of_factors h, hx.2.mono fun _ hc =>
    hc.of_factors (h.mono fun _ hi _ _ => hi _ _)⟩
theorem AtSeq.congr (hx : W.AtSeq s x) (h : ∀ᶠ i in u, x i = x' i) :
    W.AtSeq s x' :=
  hx.of_factors (h.mono fun i hi => by rw [hi]; simp)
theorem AtSeq.map (hx : W.AtSeq s x) (f : ∀ i, X i → Y i) :
    W.AtSeq s (fun i w => f i (x i w)) :=
  hx.of_factors (.of_forall fun i _ _ => congrArg (f i))
theorem AtSeq.pair (hx : W.AtSeq s x) (hy : W.AtSeq s y) :
    W.AtSeq s (fun i w => (x i w, y i w)) :=
  ⟨hx.1.pair hy.1, (hx.2.and hy.2).mono fun _ hc => hc.1.pair hc.2⟩
theorem AtSeq.map₂ (hx : W.AtSeq s x) (hy : W.AtSeq s y)
    (f : ∀ i, X i → Y i → Z i) :
    W.AtSeq s (fun i w => f i (x i w) (y i w)) :=
  (hx.pair hy).map fun i z => f i z.1 z.2
theorem atSeq_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : W.Val (fun i => ∀ j, X j i)} :
    W.AtSeq s x ↔ ∀ j, W.AtSeq s (fun i w => x i w j) := by
  refine ⟨fun h j => h.map fun _ x => x j, ?_⟩
  intro h
  exact ⟨adm_pi.mpr fun j => (h j).1,
    (eventually_all.mpr fun j => (h j).2).mono fun _ hc => Ctx.at_pi.mpr hc⟩
theorem At.of_factors (hx : W.At a x)
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.At a y :=
  AtSeq.of_factors hx h
theorem At.congr (hx : W.At a x) (h : ∀ᶠ i in u, x i = x' i) :
    W.At a x' :=
  AtSeq.congr hx h
theorem At.map (hx : W.At a x) (f : ∀ i, X i → Y i) :
    W.At a (fun i w => f i (x i w)) :=
  AtSeq.map hx f
theorem At.pair (hx : W.At a x) (hy : W.At a y) :
    W.At a (fun i w => (x i w, y i w)) :=
  AtSeq.pair hx hy
theorem At.map₂ (hx : W.At a x) (hy : W.At a y)
    (f : ∀ i, X i → Y i → Z i) :
    W.At a (fun i w => f i (x i w) (y i w)) :=
  AtSeq.map₂ hx hy f
theorem at_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : W.Val (fun i => ∀ j, X j i)} :
    W.At a x ↔ ∀ j, W.At a (fun i w => x i w j) :=
  atSeq_pi
theorem AtSeq.neg [∀ i, Neg (X i)] (hx : W.AtSeq s x) : W.AtSeq s (-x) :=
  hx.map fun _ a => -a
theorem AtSeq.add [∀ i, Add (X i)] (hx : W.AtSeq s x) (hx' : W.AtSeq s x') :
    W.AtSeq s (x + x') :=
  hx.map₂ hx' fun _ a b => a + b
theorem AtSeq.sub [∀ i, Sub (X i)] (hx : W.AtSeq s x) (hx' : W.AtSeq s x') :
    W.AtSeq s (x - x') :=
  hx.map₂ hx' fun _ a b => a - b
theorem AtSeq.mul [∀ i, Mul (X i)] (hx : W.AtSeq s x) (hx' : W.AtSeq s x') :
    W.AtSeq s (x * x') :=
  hx.map₂ hx' fun _ a b => a * b
theorem atSeq_sum {κ : Type*} [∀ i, AddCommMonoid (X i)]
    {x : κ → W.Val X} {d : Finset κ}
    (h : ∀ j ∈ d, W.AtSeq s (x j)) :
    W.AtSeq s (∑ j ∈ d, x j) := by
  classical
  induction d using Finset.induction with
  | empty => simp
  | @insert j d hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))
theorem At.neg [∀ i, Neg (X i)] (hx : W.At a x) : W.At a (-x) :=
  hx.map fun _ a => -a
theorem At.add [∀ i, Add (X i)] (hx : W.At a x) (hx' : W.At a x') :
    W.At a (x + x') :=
  hx.map₂ hx' fun _ a b => a + b
theorem At.sub [∀ i, Sub (X i)] (hx : W.At a x) (hx' : W.At a x') :
    W.At a (x - x') :=
  hx.map₂ hx' fun _ a b => a - b
theorem At.mul [∀ i, Mul (X i)] (hx : W.At a x) (hx' : W.At a x') :
    W.At a (x * x') :=
  hx.map₂ hx' fun _ a b => a * b
theorem at_sum {κ : Type*} [∀ i, AddCommMonoid (X i)]
    {x : κ → W.Val X} {d : Finset κ}
    (h : ∀ j ∈ d, W.At a (x j)) :
    W.At a (∑ j ∈ d, x j) := by
  classical
  induction d using Finset.induction with
  | empty => simp
  | @insert j d hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))
theorem Assigns.congr (hx : W.Assigns A x) (h : ∀ᶠ i in u, x i = x' i) :
    W.Assigns A x' :=
  assigns_iff.mpr ⟨hx.loc.congr h,hx.zero.congr h⟩
theorem Assigns.map (hx : W.Assigns A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Local (B i) (f i)) :
    W.Assigns B (fun i w => f i (x i w)) :=
  assigns_iff.mpr ⟨hx.loc.map hf,hx.zero.map _⟩
theorem assigns_prod {z : W.Val (fun i => X i × Y i)} :
    W.Assigns (fun i => (A i).prod (B i)) z ↔
      W.Assigns A (fun i w => (z i w).1) ∧ W.Assigns B (fun i w => (z i w).2) := by
  constructor
  · exact fun h => ⟨h.map (.of_forall fun _ => Env.local_fst),
                     h.map (.of_forall fun _ => Env.local_snd)⟩
  · rintro ⟨hx,hy⟩
    exact assigns_iff.mpr ⟨local_prod.mpr ⟨hx.loc, hy.loc⟩, hx.zero.pair hy.zero⟩
theorem assigns_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {A : ∀ j i, Env (X j i)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Assigns (fun i => Env.pi (fun j => A j i)) x ↔
      ∀ j, W.Assigns (A j) (fun i w => x i w j) := by
  simp_rw [assigns_iff]
  rw [local_pi, at_pi, forall_and]
theorem shiftSeq_atSeq : (W.shiftSeq t).AtSeq s x ↔ W.AtSeq (s-t) x := by
  unfold AtSeq
  simp_rw [shiftSeq_ctx, Ctx.at_shift]
  rfl
theorem shift_at : (W.shift b).At a x ↔ W.At (a-b) x :=
  shiftSeq_atSeq
theorem assigns_shift :
    (W.shiftSeq s).Assigns A x ↔ W.Local A x ∧ W.AtSeq (-s) x := by
  rw [assigns_iff, shiftSeq_local]
  change (_ ∧ (W.shiftSeq s).AtSeq 0 x) ↔ _
  rw [shiftSeq_atSeq, zero_sub]
omit [Costs] in
theorem Typed.finite (h : W.Typed I x) : ∀ᶠ i in u, (Set.range (x i)).Finite := by
  obtain ⟨c,hc⟩ := h.1.exists
  refine hc.mono fun i hi => (Set.finite_range (c.eval x i)).subset ?_
  rintro _ ⟨ω,rfl⟩
  exact ⟨_,hi ω⟩
theorem Adm.exists_at (h : W.Adm x) : ∃ t : ι → ℝ, W.AtSeq (fun i => up (t i)) x := by
  obtain ⟨c,hc,r⟩ := (W.eventually_root_le.and h).exists
  obtain ⟨t,ht⟩ := (W.ctx c).exists_at
  exact ⟨t, (lift_at hc (ht.map (c.eval x))).congr (r.mono fun _ hi => funext hi)⟩
end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.Occurrence
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
variable {Γ : Ctx L C} {Δ : Ctx L D} {Θ : Ctx L E}
variable {I J : Sector} {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P : Raw L X}
def shearEquiv {U V : Type} [AddCommGroup V] (f : U → V) : U × V ≃ U × V where
  toFun p := (p.1, f p.1 + p.2)
  invFun p := (p.1, -f p.1 + p.2)
  left_inv _ := Prod.ext rfl (neg_add_cancel_left ..)
  right_inv _ := Prod.ext rfl (add_neg_cancel_left ..)
theorem isIso_shearEquiv {U V : Type} [AddCommGroup V]
    {A : Env U} {B : Env V} {f : U → V} (hB : AdditiveEnv B)
    (hf : A.Local B f) :
    (A.prod B).IsIso (A.prod B) (shearEquiv f) :=
  Env.isIso_iff.mpr ⟨
    fun _ _ _ e => ⟨e.1, hB.add (hf e.1) e.2⟩,
    fun _ _ _ e => ⟨e.1, hB.add (hB.neg (hf e.1)) e.2⟩⟩
variable [Costs]
namespace Ctx
theorem free_valid {b : ∀ i, Body (L.lab i) (X i)}
    (hv : Valid L b)
    (h : ∀ᶠ i in u, ∃ d, Γ.b i = d + (b i).comap (x i)) :
    Γ.Free (fun i => (b i).comap (x i)) := by
  intro D _ _ Δ f e
  refine le_antisymm (price_le_of_fle rfl ?_) (price_le_more _ _)
  have hid := ((weak hv).idem.comap x).comap f
  intro ε hε
  filter_upwards [h, e.more, hid ε hε] with i hi he hid
  obtain ⟨c,hc⟩ := hi
  obtain ⟨d,hd⟩ := he
  rw [more_b, hd, hc, Body.comap_add, add_right_comm _ _ d]
  rw [add_assoc]
  simp only [Body.comap_add] at hid
  exact hid.add_left _
theorem occurs_att (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) :
    (Γ.att P x).Occurs P (fun i p => x i p.1) := by
  refine ⟨(fun _ => Prod.snd), Eventually.of_forall fun _ => Env.local_snd, ?_⟩
  exact free_valid P.valid (Eventually.of_forall fun _ => ⟨_, rfl⟩)
theorem price_eq_on
    {b c : ∀ i, Body (L.lab i) (D i)}
    (h : FLE L b c) (k : FLE L c b)
    (e : ∀ i, D i ≃ C i)
    (he : ∀ᶠ i in u, (Δ.A i).IsIso (Γ.A i) (e i))
    (hb : ∀ i, (Γ.b i).comap (e i) = b i)
    (hc : ∀ i, Δ.b i = c i) :
    Γ.price = Δ.price := by
  obtain rfl : Δ.b = c := funext hc
  let Θ : Ctx L D := {
    A := Δ.A, b := b
    sep := Γ.sep.mono fun i hi => by
      rw [← hb]
      exact hi.comap (e i).injective }
  have iso : Γ.Iso Θ e :=
    ⟨he, Eventually.of_forall fun i => (hb i).symm⟩
  rw [← iso.price]
  exact le_antisymm (price_le_of_fle rfl h) (price_le_of_fle rfl k)
theorem Occurs.inc_add (h : Γ.Occurs P x) (x' : ∀ i, C i → X i) :
    Γ.inc P (x+x') = Γ.inc P x' := by
  suffices (Γ.att P (x+x')).price = (Γ.att P x').price by
    rw [inc,inc,this]
  obtain ⟨y, hy, hf⟩ := h
  rw [← (hf.ext (Γ.att_ext P (x+x'))).price, ← (hf.ext (Γ.att_ext P x')).price]
  let base i := (Γ.b i).comap (Prod.fst : C i × P.Y i → C i)
  let a i (p : C i × P.Y i) := (x i p.1, y i p.1)
  let b i (p : C i × P.Y i) := (x' i p.1, p.2)
  refine price_eq_on (((weak P.valid).shear_fst a b).add_left base)
    (((weak P.valid).shear_snd a b).add_left base)
    (fun i => shearEquiv (y i)) (hy.mono fun i hi => isIso_shearEquiv (P.addB i) hi)
    ?_ ?_
  · intro i
    simp only [more_b, att_b, Body.comap_add, Body.comap_comap]
    rw [add_assoc, add_comm _ ((P.b i).comap _)]
    rfl
  · intro i
    simp only [more_b, att_b, Body.comap_comap]
    rw [add_assoc, add_comm _ ((P.b i).comap _)]
    rfl
theorem Occurs.supplies (h : Γ.Occurs P x) : Γ.Supplies P x := by
  intro D _ _ Δ f e
  simpa only [add_zero,inc_zero] using (h.ext e).inc_add 0
theorem supplies_att (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) :
    (Γ.att P x).Supplies P (fun i p => x i p.1) :=
  (Γ.occurs_att P x).supplies
theorem Supplies.inc_add (h : Γ.Supplies P x) (x' : ∀ i, C i → X i) :
    Γ.inc P (x+x') = Γ.inc P x' := by
  rw [← h.inc_att P (x+x'), ← h.inc_att P x']
  exact (Γ.occurs_att P x).inc_add (fun i p => x' i p.1)
theorem supplies_const (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, X i) :
    Γ.Supplies P (fun i _ => x i) := by
  refine Occurs.supplies ⟨_,Γ.local_const P.B (fun _ => 0),?_⟩
  exact (free_zero Γ).congr (((weak P.valid).const (fun i => (x i,0))).mono fun _ hi => hi.symm)
theorem Supplies.add (h : Γ.Supplies P x) (h' : Γ.Supplies P x') :
    Γ.Supplies P (x+x') := by
  intro D _ _ Δ f e
  exact ((h.ext e).inc_add (fun i d => x' i (f i d))).trans (h'.ext e).inc
theorem Supplies.neg (h : Γ.Supplies P x) : Γ.Supplies P (-x) := by
  intro D _ _ Δ f e
  have eq := (h.ext e).inc_add (-(fun i d => x i (f i d)))
  rw [add_neg_cancel,inc_zero] at eq
  exact eq.symm
end Ctx
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.Decoupling
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
variable {Γ : Ctx L C} {Δ : Ctx L D} {Θ : Ctx L E}
variable {I J : Sector} {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}
private theorem ray_uniform (s : ι → ℝ) (p : ι → ℝ → Prop)
    (h : ∀ t : ι → ℝ, s ≤ t → ∀ᶠ i in u, p i (t i)) :
    ∀ᶠ i in u, ∀ t, s i ≤ t → p i t := by
  have : ∀ i, ∃ t, s i ≤ t ∧ (p i t → ∀ t, s i ≤ t → p i t) := by
    intro i
    by_cases k : ∀ t, s i ≤ t → p i t
    · exact ⟨s i, le_rfl, fun _ => k⟩
    · push Not at k
      obtain ⟨t,hst,ht⟩ := k
      exact ⟨t,hst,fun h => (ht h).elim⟩
  choose t hst ht using this
  exact (h t hst).mono ht
private theorem ray_growth (g : ℝ → ℝ)
    (h : ∀ t, 0 ≤ t → 2 * g t ≤ g (t+t)) (hz : g 0 ≤ 0)
    {c : ℝ} (k : ∀ᶠ t in atTop, g t ≤ c)
    {t : ℝ} (ht : 0 ≤ t) : g t ≤ 0 := by
  rcases ht.eq_or_lt with rfl|ht
  · exact hz
  by_contra! hg
  have hp : Tendsto (fun n : ℕ => (2 : ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n,hn,hn'⟩ := (((hp.atTop_mul_const ht).eventually k).and
    ((hp.atTop_mul_const hg).eventually (eventually_gt_atTop c))).exists
  refine hn'.not_ge (le_trans ?_ hn)
  change 2^n * g t ≤ g (2^n * t)
  clear hn hn'
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,mul_assoc, two_mul (2^n * t)]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (h _ (by positivity))
theorem ray_bound {F : (ι → ℝ) → Asymptotic u}
    (rep : ∃ f : ι → ℝ → ℝ, ∀ t, F t = Asymptotic.mk u fun i => f i (t i))
    (mid : ∀ t, 0 ≤ t → F t + F t ≤ F 0 + F (t+t))
    (bd : ∃ c, ∀ᶠ t in atTop, F t ≤ c)
    {t} (ht : 0 ≤ t) : F t ≤ F 0 := by
  obtain ⟨f,hf⟩ := rep
  obtain ⟨c,hc⟩ := bd
  obtain ⟨c,rfl⟩ := Asymptotic.mk_surjective _ c
  obtain ⟨s,hs⟩ := eventually_atTop.1 hc
  simp only [hf, ← Asymptotic.mk_add, Asymptotic.mk_le] at mid hs ⊢
  intro ε hε
  filter_upwards [
    ray_uniform 0 (fun i t => f i t + f i t ≤ f i 0 + f i (t+t) + ε)
      (fun t ht => mid t ht ε hε),
    ray_uniform s (fun i t => f i t ≤ c i + ε)
      (fun t ht => hs t ht ε hε)] with i h k
  change f i (t i) ≤ f i 0 + ε
  rw [← sub_nonpos]
  refine ray_growth (fun t => f i t - (f i 0 + ε))
    ?_ (by linarith) (c := c i - f i 0) ?_ (ht i)
  · intro t ht; linarith [h t ht]
  · filter_upwards [eventually_ge_atTop (s i)] with t ht; linarith [k t ht]
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [Costs]
theorem Ctx.price_mid (Γ₀ Γ₁ Γm : Ctx L C)
    (e₀ : Γ₀.A = Γm.A) (e₁ : Γ₁.A = Γm.A)
    (h : ∀ᶠ i in u, Body.Slide (1/2) (Γ₀.b i) (Γ₁.b i) (Γm.b i)) :
    Γm.price + Γm.price ≤ Γ₀.price + Γ₁.price := by
  simp only [price,e₀,e₁,← Asymptotic.mk_add]
  apply Asymptotic.mk_mono
  filter_upwards [Γ₀.sep, Γ₁.sep, Γm.sep, h] with i h₀ h₁ hm hi
  have k := Costs.cost_slide (Γm.A i) hi ⟨by norm_num, by norm_num⟩ h₀ h₁ hm
  linarith
omit [Costs] in
theorem slide_mid_shift {K : PriceModel} {X : Type} (b : Body K X) (s : Plane) :
    Body.Slide (1/2) b (b.shift (s+s)) (b.shift s) := by
  simpa [← two_smul ℝ, smul_smul] using (Body.Slide.refl (t := 1/2) b).shift 0 (s+s)
theorem Ctx.price_shift_double (Γ : Ctx L C) (s : ι → Plane) :
    (Γ.shift s).price + (Γ.shift s).price =
      Γ.price + (Γ.shift (s+s)).price := by
  rw [← shift_shift, price_shift (Γ.shift s), price_shift]
  simp only [shift_A]
  abel
omit [Costs] in
theorem exists_bound_temp (I : Sector) (S : Finset Plane) :
    ∃ t, ∀ r ∈ I, ∀ a ∈ S, temp r a ≤ t := by
  obtain ⟨t,ht⟩ := (isCompact_Icc (a := I.lo) (b := I.hi)).bddAbove_image
    (continuous_topTemp S).continuousOn
  exact ⟨t, fun r hr _ ha => (le_topTemp ha r).trans (ht ⟨r,hr,rfl⟩)⟩
theorem Raw.exists_high_var (P : Raw L X) (I : ι → Sector) :
    ∃ t : ι → ℝ, ∀ ⦃C : ι → Type⦄ [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
      ⦃Γ : Ctx L C⦄ ⦃x : ∀ i, C i → X i⦄, (∀ᶠ i in u, (Γ.A i).Typed (I i) (x i)) →
      Γ.At (fun i => up (t i)) x → Γ.Supplies P x := by
  obtain ⟨S,hS⟩ := Eventually.choice (weak P.valid).taps
  choose t ht using fun i => exists_bound_temp (I i) (S i)
  refine ⟨t, fun _ _ _ Γ x hx ha => Ctx.Occurs.supplies ⟨_, Γ.local_const P.B (fun _ => 0), ?_⟩⟩
  refine (Ctx.free_taps_of_at ha hx (T := S)
    (Eventually.of_forall fun i => by simpa using ht i)).mono ?_
  filter_upwards [hS] with i hi
  refine (Body.comap_mono hi _).trans ?_
  rw [Body.comap_taps]
  exact Body.taps_mono _ (by rfl) (fun _ _ e => Prod.ext e rfl)
theorem Raw.exists_high (P : Raw L X) (I : Sector) :
    ∃ t : ι → ℝ, ∀ ⦃C : ι → Type⦄ [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
      ⦃Γ : Ctx L C⦄ ⦃x : ∀ i, C i → X i⦄, Γ.Typed I x →
      Γ.At (fun i => up (t i)) x → Γ.Supplies P x :=
  P.exists_high_var (fun _ => I)
namespace Ctx
theorem at_shift_up (Γ : Ctx L C) (s : ι → ℝ) :
    ∀ᶠ t : ι → ℝ in atTop,
      (Γ.shift (fun i => up (t i))).At (fun i => up (s i)) (fun _ => id) := by
  obtain ⟨r,hr⟩ := Γ.exists_at
  filter_upwards [eventually_ge_atTop (s-r)] with t ht
  exact at_shift.mpr (hr.cool (Eventually.of_forall fun i _ => by
    simpa using sub_le_comm.mp (ht i)))
theorem supplies_shift_up (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) :
    ∀ᶠ t : ι → ℝ in atTop, (Γ.shift (fun i => up (t i))).Supplies P x := by
  obtain ⟨I,hI⟩ := env_i_exists Γ.A
  obtain ⟨s,hs⟩ := P.exists_high_var I
  filter_upwards [Γ.at_shift_up s] with t ht
  exact hs (Eventually.of_forall fun i => (hI i).post (x i)) (ht.map x)
private theorem inc_prod_bdd (Γ : Ctx L C) (Δ : Ctx L D)
    (P : Raw L X) (z : ∀ i, C i × D i → X i) :
    ∃ c, ∀ᶠ t : ι → ℝ in atTop,
      (Γ.prod (Δ.shift (fun i => up (t i)))).inc P z ≤ c := by
  obtain ⟨I,hI⟩ := env_i_exists (Γ.prod Δ).A
  obtain ⟨s,hs⟩ := P.exists_high_var I
  let Γ' := Γ.more (fun i => Body.tap (L.lab i) (up (s i)) id)
  have h' : Γ'.At (fun i => up (s i)) (fun _ => id) :=
    at_body (Eventually.of_forall fun _ => by simp [Γ', add_assoc])
  refine ⟨Γ'.price - Γ.price, ?_⟩
  filter_upwards [Δ.at_shift_up s] with t ht
  let Δ' := Δ.shift (fun i => up (t i))
  have he : (Γ'.prod Δ').Supplies P z :=
    hs (Eventually.of_forall fun i => (hI i).post (z i))
      (((h'.ext (Γ'.prod_ext_left Δ')).pair
        (ht.ext (Γ'.prod_ext_right Δ'))).map z)
  have hm : ((Γ.prod Δ').att P z).price ≤ ((Γ'.prod Δ').att P z).price :=
    price_mono rfl (Eventually.of_forall fun _ => add_le_add (Body.comap_mono (add_le_add (Body.comap_mono (Body.le_add ..) _) le_rfl) _) le_rfl)
  change (Γ.prod Δ').inc P z ≤ _
  rw [inc]
  refine (sub_le_sub (sub_le_sub hm le_rfl) le_rfl).trans ?_
  rw [← zero_add (Γ'.price - _), ← he.inc, inc, price_prod, price_prod]
  exact le_of_eq (by abel)
private theorem inc_prod_mid (Γ : Ctx L C) (Δ : Ctx L D)
    (P : Raw L X) (z : ∀ i, C i × D i → X i) (s : ι → Plane) :
    (Γ.prod (Δ.shift s)).inc P z + (Γ.prod (Δ.shift s)).inc P z ≤
      (Γ.prod Δ).inc P z + (Γ.prod (Δ.shift (s+s))).inc P z := by
  simp only [inc, price_prod, sub_add_sub_comm]
  apply sub_le_sub _ le_rfl
  apply sub_le_sub
  · refine price_mid _ _ _ (by funext; simp) (by funext; simp) ?_
    exact Eventually.of_forall fun i =>
      (((Body.Slide.refl _).add ((slide_mid_shift _ (s i)).comap _)).comap _).add
        (Body.Slide.refl _)
  · exact le_of_eq (by
      rw [add_add_add_comm, ← price_shift_double]
      exact add_add_add_comm ..)
theorem inc_prod_shift_le (Γ : Ctx L C) (Δ : Ctx L D)
    (P : Raw L X) (z : ∀ i, C i × D i → X i)
    {t : ι → ℝ} (ht : 0 ≤ t) :
    (Γ.prod (Δ.shift (fun i => up (t i)))).inc P z ≤ (Γ.prod Δ).inc P z := by
  let G (s : ι → ℝ) := Γ.prod (Δ.shift (fun i => up (s i)))
  have hz : G 0 = Γ.prod Δ := by simp [G, ← Pi.zero_def]
  rw [← hz]
  refine ray_bound (F := fun s => (G s).inc P z) ?_ ?_ (inc_prod_bdd Γ Δ P z) ht
  · let cost {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
        (Θ : Ctx L E) (i) := (Θ.b i).cost (Θ.A i)
    refine ⟨fun i r => cost ((G (fun _ => r)).att P z) i -
      cost (G (fun _ => r)) i - cost P.seed i, ?_⟩
    intro s
    rw [inc]
    unfold price
    rw [← Asymptotic.mk_sub, ← Asymptotic.mk_sub]
    rfl
  · intro s _
    rw [hz]
    simp only [G, Pi.add_apply, up_add]
    exact inc_prod_mid Γ Δ P z (fun i => up (s i))
theorem inc_nonneg (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) :
    0 ≤ Γ.inc P x := by
  obtain ⟨t,ht,k⟩ := ((eventually_ge_atTop 0).and (Γ.supplies_shift_up P x)).exists
  have h := Γ.inc_prod_shift_le Γ P (fun i p => x i p.2) ht
  rwa [inc_prod_right _ _ _ x, inc_prod_right _ _ _ x, k.inc] at h
theorem inc_le_inc_add (Γ : Ctx L C) (Δ : Ctx L D)
    (P : Raw L X) (x : ∀ i, C i → X i) (y : ∀ i, D i → X i) :
    Γ.inc P x ≤ (Γ.prod Δ).inc P (fun i p => x i p.1 + y i p.2) := by
  obtain ⟨t,ht,k⟩ := ((eventually_ge_atTop 0).and (Δ.supplies_shift_up P y)).exists
  refine le_trans ?_ (Γ.inc_prod_shift_le Δ P _ ht)
  rw [← inc_prod_left Γ (Δ.shift (fun i => up (t i))) P x]
  have e := (k.ext (Γ.prod_ext_right _)).inc_add (fun i p => x i p.1)
  rw [add_comm] at e
  exact le_of_eq e.symm
end Ctx
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.RawProducts
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
variable {Γ : Ctx L C} {Δ : Ctx L D} {Θ : Ctx L E}
variable {I J : Sector} {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
namespace Ctx
def pi {κ : Type} [Fintype κ] {C : κ → ι → Type}
    [∀ j i, Finite (C j i)] [∀ j i, Nonempty (C j i)]
    (Γ : ∀ j, Ctx L (C j)) : Ctx L (fun i => ∀ j, C j i) where
  A i := Env.pi (fun j => (Γ j).A i)
  b i := ∑ j, ((Γ j).b i).comap (fun z => z j)
  sep := by
    have h : ∀ᶠ i in u, ∀ j, ((Γ j).b i).Sep :=
      eventually_all.mpr fun j => (Γ j).sep
    exact h.mono fun _ h => Body.sep_pi h
@[simp] theorem pi_A {κ : Type} [Fintype κ] {C : κ → ι → Type}
    [∀ j i, Finite (C j i)] [∀ j i, Nonempty (C j i)]
    (Γ : ∀ j, Ctx L (C j)) (i : ι) :
    (pi Γ).A i = Env.pi (fun j => (Γ j).A i) := rfl
@[simp] theorem pi_b {κ : Type} [Fintype κ] {C : κ → ι → Type}
    [∀ j i, Finite (C j i)] [∀ j i, Nonempty (C j i)]
    (Γ : ∀ j, Ctx L (C j)) (i : ι) :
    (pi Γ).b i = ∑ j, ((Γ j).b i).comap (fun z => z j) := rfl
end Ctx
variable [Costs]
theorem Ctx.price_pi {κ : Type} [Fintype κ] {C : κ → ι → Type}
    [∀ j i, Finite (C j i)] [∀ j i, Nonempty (C j i)]
    (Γ : ∀ j, Ctx L (C j)) : (Ctx.pi Γ).price = ∑ j, (Γ j).price := by
  unfold price
  rw [← Asymptotic.mk_sum]
  have h : ∀ᶠ i in u, ∀ j, ((Γ j).b i).Sep :=
    eventually_all.mpr fun j => (Γ j).sep
  exact Asymptotic.mk_congr (h.mono fun _ h => Costs.cost_pi _ h)
section
variable {b : ∀ i, Body (L.lab i) (X i)}
theorem Raw.seed_price_ofBody (h : Valid L b) : (Raw.ofBody h).seed.price = 0 := by
  rw [Ctx.price, ← map_zero (Asymptotic.mk u)]
  apply Asymptotic.mk_congr
  filter_upwards [(weak h).const (Y := fun _ => Unit) 0] with i hi
  have hz : (Raw.ofBody h).seed.b i = 0 := by
    simp only [seed_b, ofBody, Body.comap_comap]
    exact hi
  rw [hz, ← Body.tap_const (a := 0) (y := ())]
  exact Costs.cost_tap_zero _ _
theorem Ctx.inc_ofBody (Γ : Ctx L C) (h : Valid L b) (x : ∀ i, C i → X i) :
    Γ.inc (Raw.ofBody h) x =
      (Γ.more (fun i => (b i).comap (x i))).price - Γ.price := by
  have he : (Γ.more (fun i => (b i).comap (x i))).Iso (Γ.att (Raw.ofBody h) x)
      (fun _ => Equiv.prodPUnit _) :=
    ⟨Eventually.of_forall fun _ _ _ _ => ⟨And.left, fun h => ⟨h, Env.rel_refl⟩⟩,
     Eventually.of_forall fun _ => by
       simp only [att_b, more_b, Raw.ofBody, Body.comap_add, Body.comap_comap]
       rfl⟩
  rw [inc, he.price, Raw.seed_price_ofBody, sub_zero]
theorem Ctx.supplies_ofBody (h : Valid L b) :
    Γ.Supplies (Raw.ofBody h) x ↔ Γ.Free (fun i => (b i).comap (x i)) := by
  simp only [Supplies, inc_ofBody, Free, sub_eq_zero, Body.comap_comap,
    Function.comp_def]
end
theorem Ctx.inc_tap (Γ : Ctx L C) (s : ι → Plane) (x : ∀ i, C i → X i) :
    Γ.inc (Raw.tap s) x =
      (Γ.more (fun i => Body.tap (L.lab i) (s i) (x i))).price - Γ.price := by
  simp [Raw.tap, inc_ofBody]
theorem Ctx.supplies_tap :
    Γ.Supplies (Raw.tap s) x ↔ Γ.At s x := by
  simp [Raw.tap, supplies_ofBody, At]
theorem Raw.seed_price_prod (P : Raw L X) (Q : Raw L Y) :
    (P.prod Q).seed.price = P.seed.price + Q.seed.price := by
  have he : (P.prod Q).seed = P.seed.prod Q.seed := by
    refine Ctx.ext rfl ?_
    funext i
    simp only [seed_b, prod, Ctx.prod_b, Body.comap_add, Body.comap_comap]
    rfl
  rw [he, Ctx.price_prod]
theorem Ctx.inc_prod (Γ : Ctx L C) (P : Raw L X) (Q : Raw L Y)
    (x : ∀ i, C i → X i) (y : ∀ i, C i → Y i) :
    Γ.inc (P.prod Q) (fun i c => (x i c,y i c)) =
      Γ.inc P x + (Γ.att P x).inc Q (fun i p => y i p.1) := by
  have he : (Γ.att (P.prod Q) (fun i c => (x i c, y i c))).Iso
      ((Γ.att P x).att Q (fun i p => y i p.1))
      (fun _ => Equiv.prodAssoc ..) :=
    ⟨Eventually.of_forall fun _ _ _ _ => and_assoc,
     Eventually.of_forall fun _ => by
       simp only [att_b, Raw.prod, Body.comap_add, Body.comap_comap]
       exact add_assoc ..⟩
  unfold inc
  rw [he.price, Raw.seed_price_prod]
  abel
theorem Ctx.supplies_prod {P : Raw L X} {Q : Raw L Y} :
    Γ.Supplies (P.prod Q) (fun i c => (x i c,y i c)) ↔
      Γ.Supplies P x ∧ Γ.Supplies Q y := by
  constructor
  · intro h
    constructor
    · intro D _ _ Δ f e
      have he := h e
      rw [inc_prod _ _ _ (fun i d => x i (f i d)) (fun i d => y i (f i d))] at he
      exact ((add_eq_zero_iff_of_nonneg (inc_nonneg _ _ _) (inc_nonneg _ _ _)).mp he).1
    · intro D _ _ Δ f e
      have he := h e
      rw [inc_prod _ _ _ (fun i d => x i (f i d)) (fun i d => y i (f i d)),
          inc_swap _ _ _ _ (fun i d => y i (f i d))] at he
      exact ((add_eq_zero_iff_of_nonneg (inc_nonneg _ _ _) (inc_nonneg _ _ _)).mp he).1
  · intro h D _ _ Δ f e
    rw [inc_prod _ _ _ (fun i d => x i (f i d)) (fun i d => y i (f i d)),
        (h.1.ext e).inc, (h.1.ext e).inc_att _ (fun i d => y i (f i d)), (h.2.ext e).inc, add_zero]
section
variable {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
theorem Raw.seed_price_pi (P : ∀ j, Raw L (X j)) :
    (Raw.pi P).seed.price = ∑ j, (P j).seed.price := by
  have he : (Raw.pi P).seed = Ctx.pi (fun j => (P j).seed) := by
    refine Ctx.ext rfl ?_
    funext i
    simp only [seed_b, pi, Ctx.pi_b, Body.comap_sum, Body.comap_comap]
    rfl
  rw [he, Ctx.price_pi]
theorem Ctx.inc_pi {C : κ → ι → Type}
    [∀ j i, Finite (C j i)] [∀ j i, Nonempty (C j i)]
    (Γ : ∀ j, Ctx L (C j)) (P : ∀ j, Raw L (X j))
    (x : ∀ j i, C j i → X j i) :
    (Ctx.pi Γ).inc (Raw.pi P) (fun i z j => x j i (z j)) =
      ∑ j, (Γ j).inc (P j) (x j) := by
  have he : ((Ctx.pi Γ).att (Raw.pi P) (fun i z j => x j i (z j))).Iso
      (Ctx.pi (fun j => (Γ j).att (P j) (x j)))
      (fun _ => Equiv.arrowProdEquivProdArrow ..) :=
    ⟨Eventually.of_forall fun _ _ _ _ => forall_and,
     Eventually.of_forall fun _ => by
       simp only [pi_b, att_b, Raw.pi, Body.comap_add, Body.comap_sum,
         Body.comap_comap, Finset.sum_add_distrib]
       rfl⟩
  unfold inc
  rw [← he.price, price_pi, price_pi, Raw.seed_price_pi, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
end
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation
namespace World
section
variable {b b' : ∀ i, Body (L.lab i) (X i)}
theorem Free.congr (h : W.Free b x) (he : ∀ᶠ i in u, x i = x' i) : W.Free b x' :=
  ⟨h.1.congr he, h.2.mono fun _ hc => hc.congr (he.mono fun i hi => by
    unfold Chart.eval; rw [hi])⟩
theorem free_comap {f : ∀ i, Y i → X i} :
    W.Free (fun i => (b i).comap (f i)) y ↔
      W.Adm y ∧ W.Free b (fun i w => f i (y i w)) := by
  unfold Free
  simp only [Body.comap_comap, Function.comp_def]
  exact ⟨fun h => ⟨h.1, h.1.map f, h.2⟩, fun h => ⟨h.1,h.2.2⟩⟩
theorem free_add [Costs] :
    W.Free (fun i => b i + b' i) x ↔ W.Free b x ∧ W.Free b' x := by
  unfold Free
  simp only [Body.comap_add, Ctx.free_add, eventually_and]
  rw [and_and_and_comm, and_self]
theorem free_sum [Costs] {κ : Type} [Fintype κ]
    {b : κ → ∀ i, Body (L.lab i) (X i)} :
    W.Free (fun i => ∑ j, b j i) x ↔ W.Adm x ∧ ∀ j, W.Free (b j) x := by
  unfold Free
  simp only [Body.comap_sum, Ctx.free_sum, Finset.mem_univ, forall_true_left, eventually_all]
  exact ⟨fun h => ⟨h.1, fun j => ⟨h.1,h.2 j⟩⟩, fun h => ⟨h.1, fun j => (h.2 j).2⟩⟩
end
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P : Raw L X} {Q : Raw L Y}
theorem Supplies.congr (h : W.Supplies P x) (he : ∀ᶠ i in u, x i = x' i) :
    W.Supplies P x' :=
  ⟨h.1.congr he, h.2.mono fun _ hc => hc.congr (he.mono fun i hi => by
    unfold Chart.eval; rw [hi])⟩
variable [Costs]
theorem supplies_const (W : World L) (P : Raw L X) (x : ∀ i, X i) :
    W.Supplies P (fun i _ => x i) :=
  ⟨adm_const .., .of_forall fun _ => Ctx.supplies_const ..⟩
theorem Supplies.neg (h : W.Supplies P x) : W.Supplies P (-x) :=
  ⟨h.1.map (fun _ => (-·)), h.2.mono fun _ hc => hc.neg⟩
theorem Supplies.add (h : W.Supplies P x) (h' : W.Supplies P x') :
    W.Supplies P (x+x') :=
  ⟨(h.1.pair h'.1).map (fun _ z => z.1 + z.2),
    (h.2.and h'.2).mono fun _ hc => hc.1.add hc.2⟩
theorem supplies_shift :
    (W.shiftSeq s).Supplies (P.shift s) x ↔ W.Supplies P x := by
  unfold Supplies
  simp_rw [shiftSeq_ctx, Ctx.supplies_shift]
  rfl
theorem supplies_tap : W.Supplies (Raw.tap s) x ↔ W.AtSeq s x := by
  simp [Supplies, AtSeq, Ctx.supplies_tap]
theorem supplies_ofBody {b : ∀ i, Body (L.lab i) (X i)} (h : Valid L b) :
    W.Supplies (Raw.ofBody h) x ↔ W.Free b x := by
  simp [Supplies, Free, Ctx.supplies_ofBody]
theorem supplies_prod :
    W.Supplies (P.prod Q) (fun i w => (x i w, y i w)) ↔
      W.Supplies P x ∧ W.Supplies Q y := by
  unfold Supplies
  rw [and_and_and_comm, ← eventually_and]
  exact and_congr
    ⟨fun h => ⟨h.map (fun _ => Prod.fst), h.map (fun _ => Prod.snd)⟩, fun h => h.1.pair h.2⟩
    (eventually_congr (.of_forall fun _ => Ctx.supplies_prod))
theorem Supplies.eval (h : W.Supplies P x) {c : Chart L} (hc : W.root ≤ c)
    (r : c.Recovers x) : (W.ctx c).Supplies P (c.eval x) :=
  (lift_supplies hc).mp (h.congr (r.mono fun _ hi => (funext hi).symm))
theorem supplies_iff :
    W.Supplies P x ↔ ∃ y : W.Val P.Y, W.Local P.B y ∧
      W.Free P.b (fun i w => (x i w, y i w)) := by
  constructor
  · intro h
    obtain ⟨c,hc,r⟩ := (W.eventually_root_le.and h.1).exists
    let P' := P.shift (-W.offset)
    obtain ⟨p,hp,hmap⟩ := exists_att (c := c) P' _ (ctx_supplies.mp (h.eval hc r))
    let d : Chart L := ⟨_, c.ctx.att P' (c.eval x), p⟩
    have hd : W.root ≤ d := hc.trans hp
    let x' : ∀ i, d.C i → X i := fun i t => c.eval x i t.1
    have e : ∀ᶠ i in u, d.lift x' i = x i :=
      r.mono fun _ hi => funext fun ω => (congrArg _ (hmap _ ω)).trans (hi ω)
    have hocc : (W.ctx d).Occurs P x' := by
      rw [← Ctx.occurs_shift (s := -W.offset), ctx, Ctx.shift_shift, add_neg_cancel,
        Ctx.shift_zero]
      exact c.ctx.occurs_att ..
    obtain ⟨y,hy,hf⟩ := hocc
    exact ⟨d.lift y, lift_local hd hy,
      (lift_free hd hf).congr (e.mono fun _ hi =>
        funext fun ω => Prod.ext (congrFun hi ω) rfl)⟩
  · rintro ⟨y,hy,hf⟩
    exact ⟨hf.1.map (fun _ => Prod.fst), (hy.2.and hf.2).mono fun _ hc =>
      Ctx.Occurs.supplies ⟨_,hc.1,hc.2⟩⟩
theorem supplies_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    {P : ∀ j, Raw L (X j)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Supplies (Raw.pi P) x ↔ ∀ j, W.Supplies (P j) (fun i w => x i w j) := by
  simp_rw [supplies_iff]
  constructor
  · rintro ⟨y, hy, hf⟩ j
    exact ⟨_, local_pi.mp hy j, (free_comap.mp ((free_sum.mp hf).2 j)).2⟩
  · intro h
    choose y hy hf using h
    have had := (adm_pi (x := x)).mpr fun j => (hf j).1.map fun _ => Prod.fst
    have hloc : W.Local (Raw.pi P).B (fun i w j => y j i w) := local_pi.mpr hy
    exact ⟨_, hloc, free_sum.mpr ⟨had.pair hloc.1, fun j =>
      free_comap.mpr ⟨had.pair hloc.1, hf j⟩⟩⟩
end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.ReadLogic
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}
structure ProbeRequest (L : Series u) (X : ι → Type) where
  Y : ι → Type
  [fin : ∀ i, Finite (Y i)]
  [grp : ∀ i, AddCommGroup (Y i)]
  P : Raw L Y
  f : ∀ i, X i → Y i
instance (p : ProbeRequest L X) (i : ι) : Finite (p.Y i) := p.fin i
instance (p : ProbeRequest L X) (i : ι) : AddCommGroup (p.Y i) := p.grp i
namespace ProbeRequest
def semantics (A : ∀ i, Env (X i)) (p : ProbeRequest L X)
    (W : World L) (x : W.Val X) : Prop :=
  W.Assigns A x ∧ W.Supplies p.P (fun i w => p.f i (x i w))
abbrev join (p q : ProbeRequest L X) : ProbeRequest L X :=
  ⟨_, p.P.prod q.P, fun i x => (p.f i x, q.f i x)⟩
abbrev empty (L : Series u) (X : ι → Type) : ProbeRequest L X :=
  ⟨(fun _ => Unit), Raw.tap 0, fun _ _ => ()⟩
end ProbeRequest
def Read (L : Series u) {X : ι → Type} (A : ∀ i, Env (X i))
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] : Type 1 :=
  ↥(Set.range (ProbeRequest.semantics (L := L) A))
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S : Read L A} {p q : ProbeRequest L X} {x x' : W.Val X}
def World.Sees (W : World L) (R : Read L A) (x : W.Val X) : Prop :=
  R.1 W x
namespace Read
def mk (A : ∀ i, Env (X i)) (p : ProbeRequest L X) : Read L A :=
  ⟨_,p,rfl⟩
def rep (R : Read L A) : ProbeRequest L X :=
  R.2.choose
@[simp] theorem mk_rep (R : Read L A) : mk A R.rep = R :=
  Subtype.ext R.2.choose_spec
theorem ind {M : Read L A → Prop}
    (R : Read L A) (mk : ∀ p, M (mk A p)) : M R := by
  rw [← mk_rep R]
  apply mk
end Read
@[simp] theorem World.sees_mk :
    W.Sees (Read.mk A p) x ↔ W.Assigns A x ∧ W.Supplies p.P (fun i w => p.f i (x i w)) :=
  Iff.rfl
theorem World.Sees.assigns (hx : W.Sees R x) : W.Assigns A x := by
  cases R using Read.ind
  exact (sees_mk.mp hx).1
theorem Read.ext (h : ∀ (W : World L) (x : W.Val X), W.Assigns A x →
    (W.Sees R x ↔ W.Sees S x)) : R = S := by
  apply Subtype.ext
  funext W x
  change W.Sees R x = W.Sees S x
  exact propext ⟨fun hx => (h W x hx.assigns).mp hx,
    fun hx => (h W x hx.assigns).mpr hx⟩
variable [Costs]
theorem World.sees_join :
    W.Sees (Read.mk A (p.join q)) x ↔
      W.Sees (Read.mk A p) x ∧ W.Sees (Read.mk A q) x := by
  simp only [sees_mk, ProbeRequest.join]
  rw [supplies_prod (x := fun i w => p.f i (x i w)) (y := fun i w => q.f i (x i w))]
  exact (and_and_and_comm.trans (and_congr_left' (iff_of_eq (and_self _)))).symm
theorem World.sees_join_rep :
    W.Sees (Read.mk A (R.rep.join S.rep)) x ↔ W.Sees R x ∧ W.Sees S x := by
  rw [sees_join, Read.mk_rep, Read.mk_rep]
theorem World.sees_empty :
    W.Sees (Read.mk A (ProbeRequest.empty L X)) x ↔ W.Assigns A x := by
  rw [sees_mk, and_iff_left (supplies_const _ _ (fun _ => ()))]
namespace Read
instance : SemilatticeSup (Read L A) where
  le R S := ∀ (W : World L) (x : W.Val X), W.Sees S x → W.Sees R x
  le_refl _ _ _ := id
  le_trans _ _ _ h k W x hx := h W x (k W x hx)
  le_antisymm _ _ h k := ext fun W x _ => ⟨k W x, h W x⟩
  sup R S := mk A (R.rep.join S.rep)
  le_sup_left _ _ _ _ hx := (World.sees_join_rep.mp hx).1
  le_sup_right _ _ _ _ hx := (World.sees_join_rep.mp hx).2
  sup_le _ _ _ h k W x hx := World.sees_join_rep.mpr ⟨h W x hx, k W x hx⟩
end Read
instance : OrderBot (Read L A) where
  bot := Read.mk A (ProbeRequest.empty L X)
  bot_le _ _ _ hx := World.sees_empty.mpr hx.assigns
theorem Read.le_iff :
    R ≤ S ↔ ∀ (W : World L) (x : W.Val X), W.Sees S x → W.Sees R x :=
  Iff.rfl
namespace World
theorem Sees.mono (hx : W.Sees S x) (h : R ≤ S) : W.Sees R x :=
  Read.le_iff.mp h W x hx
theorem Sees.congr (hx : W.Sees R x) (h : ∀ᶠ i in u, x i = x' i) :
    W.Sees R x' := by
  cases R using Read.ind
  obtain ⟨ha,hs⟩ := sees_mk.mp hx
  exact sees_mk.mpr ⟨ha.congr h, hs.congr (h.mono fun _ hi => by rw [hi])⟩
theorem sees_const (W : World L) (R : Read L A) (f : ∀ i, X i) :
    W.Sees R (fun i _ => f i) := by
  cases R using Read.ind
  exact sees_mk.mpr ⟨assigns_const .., supplies_const ..⟩
@[simp] theorem sees_bot : W.Sees (⊥ : Read L A) x ↔ W.Assigns A x :=
  sees_empty
@[simp] theorem sees_sup : W.Sees (R ⊔ S) x ↔ W.Sees R x ∧ W.Sees S x :=
  sees_join_rep
theorem sees_finset_sup {κ : Type*} {d : Finset κ} {R : κ → Read L A} :
    W.Sees (d.sup R) x ↔ W.Assigns A x ∧ ∀ j ∈ d, W.Sees (R j) x := by
  classical
  induction d using Finset.induction with
  | empty => simp
  | @insert j d hj ih =>
    rw [Finset.sup_insert,sees_sup,ih,Finset.forall_mem_insert]
    exact and_left_comm
end World
theorem Read.mk_empty : mk A (ProbeRequest.empty L X) = ⊥ := by rfl
theorem Read.mk_join : mk A (p.join q) = mk A p ⊔ mk A q :=
  ext fun _ _ _ => World.sees_join.trans World.sees_sup.symm
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.ReadEvaluation
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}
abbrev Ctx.request (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :=
  Γ.att p.P (fun i z => p.f i (x i z))
abbrev Ctx.charge (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :=
  Γ.inc p.P (fun i z => p.f i (x i z))
abbrev Ctx.Fills (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :=
  Γ.Supplies p.P (fun i z => p.f i (x i z))
variable {p q : ProbeRequest L X}
theorem Ctx.request_ext (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :
    Γ.Ext (Γ.request p x) (fun _ => Prod.fst) :=
  att_ext ..
theorem Ctx.fills_request [Costs] (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :
    (Γ.request p x).Fills p (fun i z => x i z.1) :=
  supplies_att ..
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}
def Ctx.eval (Γ : Ctx L D) (R : Read L A) (x : ∀ i, D i → X i) : Asymptotic u :=
  Γ.charge R.rep x
variable [Costs]
theorem Read.mk_le_iff :
    mk A p ≤ mk A q ↔
      ∀ (D : ι → Type) [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
        (Γ : Ctx L D) (x : ∀ i, D i → X i), Γ.Assigns A x →
        Γ.Fills q x → Γ.Fills p x := by
  unfold Ctx.Fills
  rw [le_iff, ← World.supplies_iff_ctx (f := q.f) (g := p.f)]
  simp only [World.sees_mk]
  exact ⟨fun h W x hx k => (h W x ⟨hx,k⟩).2,
    fun h W x k => ⟨k.1,h W x k.1 k.2⟩⟩
omit [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] in
theorem Ctx.charge_le_add (hx : Γ.Assigns A x)
    (h : ∀ (D : ι → Type) [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
      (Γ : Ctx L D) (x : ∀ i, D i → X i), Γ.Assigns A x →
      Γ.Fills q x → Γ.charge p x ≤ d) :
    Γ.charge p x ≤ Γ.charge q x + d := by
  have k := h _ _ _ (hx.ext (Γ.request_ext q x)) (Γ.fills_request q x)
  refine le_trans ?_ (add_le_add le_rfl k)
  unfold charge request
  rw [inc_swap _ _ _ _ (fun i z => p.f i (x i z))]
  exact le_add_of_nonneg_right (inc_nonneg _ _ _)
namespace Ctx
theorem charge_mono (hx : Γ.Assigns A x) (h : Read.mk A p ≤ Read.mk A q) :
    Γ.charge p x ≤ Γ.charge q x := by
  rw [← add_zero (Γ.charge q x)]
  exact charge_le_add hx fun _ _ _ _ _ hy k =>
    (Read.mk_le_iff.mp h _ _ _ hy k).inc.le
theorem eval_mk (hx : Γ.Assigns A x) (p : ProbeRequest L X) :
    Γ.eval (Read.mk A p) x = Γ.charge p x :=
  le_antisymm (charge_mono hx (Read.mk_rep _).le) (charge_mono hx (Read.mk_rep _).ge)
theorem eval_mono (hx : Γ.Assigns A x) (h : R ≤ S) :
    Γ.eval R x ≤ Γ.eval S x :=
  charge_mono hx (by simpa)
theorem eval_nonneg (Γ : Ctx L D) (R : Read L A) (x : ∀ i, D i → X i) :
    0 ≤ Γ.eval R x :=
  inc_nonneg _ _ _
theorem eval_bot (hx : Γ.Assigns A x) :
    Γ.eval (⊥ : Read L A) x = 0 := by
  rw [← Read.mk_empty, eval_mk hx]
  exact (supplies_const _ _ (fun _ => ())).inc
theorem eval_mk_sup (hx : Γ.Assigns A x) (p : ProbeRequest L X) (S : Read L A) :
    Γ.eval (Read.mk A p ⊔ S) x =
      Γ.charge p x + (Γ.request p x).eval S (fun i z => x i z.1) := by
  cases S using Read.ind
  rw [← Read.mk_join, eval_mk hx, eval_mk (hx.ext (Γ.request_ext p x))]
  exact inc_prod ..
end Ctx
theorem Ctx.eval_sup (hx : Γ.Assigns A x) (R S : Read L A) :
    Γ.eval (R ⊔ S) x =
      Γ.eval R x + (Γ.request R.rep x).eval S (fun i z => x i z.1) := by
  simpa [eval] using eval_mk_sup hx R.rep S
theorem Read.le_of_eval (h : ∀ (D : ι → Type)
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    (Γ : Ctx L D) (x : ∀ i, D i → X i), Γ.Assigns A x →
    Γ.eval S x = 0 → Γ.eval R x ≤ 0) :
    R ≤ S := by
  rw [← mk_rep R, ← mk_rep S, mk_le_iff]
  intro D _ _ Γ x hx k D' _ _ Δ f e
  exact le_antisymm (h _ _ _ (hx.ext e) (k.ext e).inc) (Δ.eval_nonneg R _)
theorem Ctx.Iso.eval {f : ∀ i, H i ≃ D i} (h : Γ.Iso Δ f)
    (R : Read L A) (x : ∀ i, D i → X i) :
    Δ.eval R (fun i z => x i (f i z)) = Γ.eval R x :=
  h.inc R.rep.P (fun i z => R.rep.f i (x i z))
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.ReadBounds
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}
namespace Ctx
def base (L : Series u) (A : ∀ i, Env (X i)) : Ctx L X where
  A := A
  b i := Body.tap (L.lab i) 0 id
  sep := Eventually.of_forall fun _ => Body.sep_tap _
variable [Costs]
@[simp] theorem base_A (L : Series u) (A : ∀ i, Env (X i)) : (base L A).A = A := rfl
@[simp] theorem base_b (L : Series u) (A : ∀ i, Env (X i)) (i : ι) :
    (base L A).b i = Body.tap (L.lab i) 0 id := rfl
theorem price_base (L : Series u) (A : ∀ i, Env (X i)) :
    (base L A).price = 0 := by
  simp [price, Costs.cost_tap_zero, Asymptotic.mk_const]
theorem assigns_base (L : Series u) (A : ∀ i, Env (X i)) :
    (base L A).Assigns A (fun _ => id) :=
  ⟨Eventually.of_forall fun _ => Env.local_id,
    at_body (Eventually.of_forall fun _ => by simp)⟩
end Ctx
namespace Read
def cost (R : Read L A) : Asymptotic u :=
  (Ctx.base L A).eval R (fun _ => id)
def UB (R S : Read L A) (d : Asymptotic u) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Γ : Ctx L D⦄ ⦃x : ∀ i, D i → X i⦄,
    Γ.Assigns A x → Γ.eval R x ≤ Γ.eval S x + d
variable [Costs]
def Bound (R S : Read L A) (d : Asymptotic u) : Prop :=
  ∀ T, (R ⊔ T).cost ≤ (S ⊔ T).cost + d
@[simp] theorem cost_bot : (⊥ : Read L A).cost = 0 :=
  Ctx.eval_bot (Ctx.assigns_base ..)
theorem cost_mono (h : R ≤ S) : R.cost ≤ S.cost :=
  Ctx.eval_mono (Ctx.assigns_base ..) h
theorem cost_nonneg (R : Read L A) : 0 ≤ R.cost :=
  Ctx.eval_nonneg _ _ _
theorem le_iff_ub_zero : R ≤ S ↔ R.UB S 0 := by
  constructor
  · intro h D _ _ Γ x hx
    rw [add_zero]
    exact Ctx.eval_mono hx h
  · intro h
    apply le_of_eval
    intro D _ _ Γ x hx k
    simpa only [k, add_zero] using h hx
theorem UB.cost (h : R.UB S d) : R.cost ≤ S.cost + d :=
  h (Ctx.assigns_base ..)
theorem ub_zero (h : R ≤ S) : R.UB S 0 :=
  le_iff_ub_zero.mp h
theorem ub_refl (R : Read L A) : R.UB R 0 := ub_zero le_rfl
omit [Costs] in
theorem UB.trans (h : R.UB S d) (k : S.UB T e) : R.UB T (d+e) := by
  intro D _ _ Γ x hx
  rw [add_comm d, ← add_assoc]
  exact (h hx).trans (add_le_add (k hx) le_rfl)
theorem UB.mono (h : R.UB S d) (hr : R' ≤ R) (hs : S ≤ S') :
    R'.UB S' d := by
  simpa using (ub_zero hr).trans (h.trans (ub_zero hs))
omit [Costs] in
theorem UB.weaken (h : R.UB S d) (hd : d ≤ e) : R.UB S e :=
  fun _ _ _ _ _ hx => (h hx).trans (add_le_add le_rfl hd)
theorem UB.sup_left (h : R.UB S d) (T : Read L A) :
    (T ⊔ R).UB (T ⊔ S) d := by
  intro D _ _ Γ x hx
  rw [Ctx.eval_sup hx, Ctx.eval_sup hx, add_assoc]
  exact add_le_add le_rfl (h (hx.ext (Γ.request_ext T.rep x)))
theorem UB.sup_right (h : R.UB S d) (T : Read L A) :
    (R ⊔ T).UB (S ⊔ T) d := by
  rw [sup_comm R, sup_comm S]
  exact h.sup_left T
theorem UB.sup (h : R.UB S d) (k : R'.UB S' e) :
    (R ⊔ R').UB (S ⊔ S') (d+e) :=
  (h.sup_right _).trans (k.sup_left _)
omit [Costs] in
theorem ub_of_approx (h : ∀ ε : ℝ, 0 < ε → R.UB S (d + Asymptotic.const u ε)) :
    R.UB S d := by
  intro D _ _ Γ x hx
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  rw [add_assoc]
  exact h ε hε hx
theorem ub_finset_sup {κ : Type*} {d : Finset κ} {R S : κ → Read L A} {e : κ → Asymptotic u}
    (h : ∀ j ∈ d, (R j).UB (S j) (e j)) :
    (d.sup R).UB (d.sup S) (d.sum e) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using ub_refl (⊥ : Read L A)
  | @insert j d hj ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hj]
    exact (h j (by simp)).sup (ih fun k hk => h k (by simp [hk]))
theorem UB.bound (h : R.UB S d) : R.Bound S d :=
  fun T => (h.sup_right T).cost
theorem Bound.cost (h : R.Bound S d) : R.cost ≤ S.cost + d := by
  simpa using h ⊥
theorem bound_zero (h : R ≤ S) : R.Bound S 0 :=
  (ub_zero h).bound
theorem bound_refl (R : Read L A) : R.Bound R 0 := bound_zero le_rfl
theorem Bound.nonneg (h : R.Bound S d) : 0 ≤ d := by
  have k := (cost_mono (le_sup_right (a := R) (b := S))).trans (h S)
  simpa using k
theorem Bound.trans (h : R.Bound S d) (k : S.Bound T e) : R.Bound T (d+e) := by
  intro U
  rw [add_comm d, ← add_assoc]
  exact (h U).trans (add_le_add (k U) le_rfl)
theorem Bound.mono (h : R.Bound S d) (hr : R' ≤ R) (hs : S ≤ S') :
    R'.Bound S' d := by
  simpa using (bound_zero hr).trans (h.trans (bound_zero hs))
theorem Bound.weaken (h : R.Bound S d) (hd : d ≤ e) : R.Bound S e :=
  fun T => (h T).trans (add_le_add le_rfl hd)
theorem Bound.sup_right (h : R.Bound S d) (T : Read L A) :
    (R ⊔ T).Bound (S ⊔ T) d := by
  intro U
  rw [sup_assoc, sup_assoc]
  exact h _
theorem Bound.sup_left (h : R.Bound S d) (T : Read L A) :
    (T ⊔ R).Bound (T ⊔ S) d := by
  rw [sup_comm T R, sup_comm T S]
  exact h.sup_right T
theorem Bound.sup (h : R.Bound S d) (k : R'.Bound S' e) :
    (R ⊔ R').Bound (S ⊔ S') (d+e) :=
  (h.sup_right _).trans (k.sup_left _)
theorem bound_of_approx (h : ∀ ε : ℝ, 0 < ε → R.Bound S (d + Asymptotic.const u ε)) :
    R.Bound S d := by
  intro T
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  rw [add_assoc]
  exact h ε hε T
theorem bound_finset_sup {κ : Type*} {d : Finset κ} {R S : κ → Read L A} {e : κ → Asymptotic u}
    (h : ∀ j ∈ d, (R j).Bound (S j) (e j)) :
    (d.sup R).Bound (d.sup S) (d.sum e) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using bound_refl (⊥ : Read L A)
  | @insert j d hj ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hj]
    exact (h j (by simp)).sup (ih fun k hk => h k (by simp [hk]))
theorem UB.nonneg (h : R.UB S d) : 0 ≤ d :=
  h.bound.nonneg
end Read
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.ReadComap
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}
theorem Ctx.Assigns.map [Costs] {x : ∀ i, D i → X i} (hx : Γ.Assigns A x)
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Local (B i) (f i)) :
    Γ.Assigns B (fun i z => f i (x i z)) := by
  refine ⟨?_, hx.2.map f⟩
  filter_upwards [hx.1,hf] with i hi ki using ki.comp hi
theorem Ctx.Assigns.typed {x : ∀ i, D i → X i} (hx : Γ.Assigns A x)
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    Γ.Typed I (fun i z => f i (x i z)) := by
  filter_upwards [hx.1,hf] with i hi ki using ki.comp hi
abbrev ProbeRequest.comap (p : ProbeRequest L X) (f : ∀ i, Y i → X i) : ProbeRequest L Y :=
  ⟨_, p.P, fun i y => p.f i (f i y)⟩
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
def Read.comap (R : Read L A) (f : ∀ i, Y i → X i) : Read L B :=
  mk B (R.rep.comap f)
variable [Costs]
namespace World
variable {x : W.Val X}
theorem sees_comap
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Local (B i) (f i))
    {T : Read L B} :
    W.Sees (T.comap f : Read L A) x ↔
      W.Assigns A x ∧ W.Sees T (fun i w => f i (x i w)) := by
  rw [Read.comap, sees_mk]
  refine and_congr_right fun hx => ?_
  conv_rhs => rw [← Read.mk_rep T]
  rw [sees_mk, and_iff_right (hx.map hf)]
end World
theorem Ctx.eval_comap (hx : Γ.Assigns A x)
    (S : Read L B) (f : ∀ i, X i → Y i) :
    Γ.eval (S.comap f : Read L A) x = Γ.eval S (fun i z => f i (x i z)) :=
  eval_mk hx (S.rep.comap f)
namespace Read
open World
theorem comap_id (R : Read L A) : R.comap (fun _ => id) = R := by
  refine ext fun W x hx => ?_
  rw [sees_comap (Eventually.of_forall fun _ => Env.local_id), and_iff_right hx]
  rfl
section
variable {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i))
include hf
theorem comap_mk (p : ProbeRequest L X) :
    ((mk A p).comap f : Read L B) = mk B (p.comap f) := by
  refine ext fun W x hx => ?_
  simp only [sees_comap hf, sees_mk, hx, hx.map hf, true_and]
theorem comap_bot : ((⊥ : Read L A).comap f : Read L B) = ⊥ := by
  refine ext fun W x hx => ?_
  simp [sees_comap hf, hx, hx.map hf]
theorem comap_sup (R S : Read L A) :
    ((R ⊔ S).comap f : Read L B) = R.comap f ⊔ S.comap f := by
  refine ext fun W x hx => ?_
  simp [sees_comap hf, hx]
theorem comap_finset_sup {κ : Type*} (d : Finset κ) (R : κ → Read L A) :
    ((d.sup R).comap f : Read L B) = d.sup (fun j => (R j).comap f) := by
  refine ext fun W x hx => ?_
  simp [sees_comap hf, sees_finset_sup, hx, hx.map hf]
theorem comap_comap [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
    {g : ∀ i, Z i → Y i} (hg : ∀ᶠ i in u, (C i).Local (B i) (g i))
    (R : Read L A) :
    ((R.comap f : Read L B).comap g : Read L C) = R.comap (fun i z => f i (g i z)) := by
  have h : ∀ᶠ i in u, (C i).Local (A i) (fun z => f i (g i z)) := by
    filter_upwards [hf,hg] with i hi ki using hi.comp ki
  refine ext fun W x hx => ?_
  simp [sees_comap hg, sees_comap hf, sees_comap h, hx, hx.map hg]
theorem comap_mono (h : R ≤ S) : (R.comap f : Read L B) ≤ S.comap f := by
  rw [le_iff]
  intro W x
  rw [sees_comap hf, sees_comap hf]
  exact fun hx => ⟨hx.1, hx.2.mono h⟩
theorem comap_congr {g : ∀ i, Y i → X i} (h : ∀ᶠ i in u, f i = g i)
    (R : Read L A) :
    (R.comap f : Read L B) = R.comap g := by
  have hg : ∀ᶠ i in u, (B i).Local (A i) (g i) := by
    filter_upwards [hf,h] with i hi ki using ki ▸ hi
  refine ext fun W x hx => ?_
  simp only [sees_comap hf, sees_comap hg, hx, true_and]
  constructor <;> exact fun k => k.congr (h.mono fun _ hi => by rw [hi])
theorem UB.comap (h : R.UB S d) :
    (R.comap f : Read L B).UB (S.comap f) d := by
  intro D _ _ Γ x hx
  rw [Ctx.eval_comap hx, Ctx.eval_comap hx]
  exact h (hx.map hf)
end
theorem cost_comap {f : ∀ i, Y i ≃ X i}
    (hf : ∀ᶠ i in u, (B i).IsIso (A i) (f i))
    (R : Read L A) :
    (R.comap (fun i => f i) : Read L B).cost = R.cost := by
  have he : (Ctx.base L A).Iso (Ctx.base L B) f := by
    refine ⟨hf, Eventually.of_forall fun i => ?_⟩
    rw [Ctx.base_b, Ctx.base_b, Body.comap_tap]
    apply le_antisymm <;> apply Body.tap_mono
    · exact fun _ _ h => (f i).injective h
    · exact fun _ _ h => congrArg (f i) h
  rw [cost, cost, Ctx.eval_comap (Ctx.assigns_base ..)]
  exact he.eval R (fun _ => id)
end Read
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.ReadRealization
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}
namespace Ctx
theorem request_more (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i)
    (b : ∀ i, Body (L.lab i) (D i)) :
    (Γ.more b).request p x = (Γ.request p x).more (fun i => (b i).comap Prod.fst) := by
  refine Ctx.ext (by funext; simp [request]) ?_
  funext i
  simp only [request, att_b, more_b, Body.comap_add]
  exact add_right_comm ..
variable {b : ∀ i, Body (L.lab i) (D i)}
theorem Free.price_add (h : Γ.Free b) (c : ∀ i, Body (L.lab i) (D i)) :
    (Γ.more (fun i => b i + c i)).price = (Γ.more c).price := by
  have k := (h.ext (Γ.more_ext c)).price
  simp only [Body.comap_id, more_more] at k
  exact (show (fun i => b i + c i) = fun i => c i + b i from funext fun _ => add_comm ..) ▸ k
theorem Free.charge (h : Γ.Free b) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :
    (Γ.more b).charge p x = Γ.charge p x := by
  change ((Γ.more b).request p x).price - _ - _ = (Γ.request p x).price - _ - _
  rw [request_more, (h.ext (Γ.request_ext p x)).price, h.price]
end Ctx
namespace Read
open Ctx
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {R S : Read L A} {b c : ∀ i, Body (L.lab i) (X i)}
def Realizes (R : Read L A) (b : ∀ i, Body (L.lab i) (X i)) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Γ : Ctx L D⦄ ⦃x : ∀ i, D i → X i⦄,
    Γ.Assigns A x →
    Γ.eval R x = (Γ.more (fun i => (b i).comap (x i))).price - Γ.price
variable [Costs] {x : ∀ i, D i → X i}
theorem Realizes.eval_sup (h : R.Realizes b) (hx : Γ.Assigns A x) (S : Read L A) :
    Γ.eval (R ⊔ S) x =
      Γ.eval R x + (Γ.more (fun i => (b i).comap (x i))).eval S x := by
  rw [sup_comm, Ctx.eval_sup hx, h hx, h (hx.ext (Γ.request_ext S.rep x))]
  let c i := (b i).comap (x i)
  have e : ((Γ.request S.rep x).more (fun i => (b i).comap (fun z => x i z.1))) =
      (Γ.more c).request S.rep x := by
    rw [request_more]
    simp only [c, Body.comap_comap, Function.comp_def]
  rw [e]
  change ((Γ.request S.rep x).price - _ - _) + _ =
    (Γ.more c).price - _ + (((Γ.more c).request S.rep x).price - _ - _)
  abel
theorem realizes_bot : (⊥ : Read L A).Realizes (fun _ => 0) := by
  intro D _ _ Γ x hx
  simp only [eval_bot hx, Body.comap_zero, (free_zero Γ).price, sub_self]
theorem Realizes.sup (h : R.Realizes b) (k : S.Realizes c) :
    (R ⊔ S).Realizes (fun i => b i + c i) := by
  intro D _ _ Γ x hx
  rw [h.eval_sup hx, h hx]
  have hx' : (Γ.more (fun i => (b i).comap (x i))).Assigns A x :=
    hx.ext (Γ.more_ext _)
  rw [k hx', more_more]
  simp only [Body.comap_add]
  abel
theorem realizes_finset_sup {κ : Type*} {d : Finset κ}
    {R : κ → Read L A} {b : κ → ∀ i, Body (L.lab i) (X i)}
    (h : ∀ j ∈ d, (R j).Realizes (b j)) :
    (d.sup R).Realizes (fun i => ∑ j ∈ d, b j i) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using (realizes_bot (L := L) (A := A))
  | @insert j d hj ih =>
    simp only [Finset.sup_insert, Finset.sum_insert hj]
    exact (h j (by simp)).sup (ih fun k hk => h k (by simp [hk]))
theorem Realizes.cost (h : R.Realizes b) :
    R.cost = Asymptotic.mk u (fun i => (Body.tap (L.lab i) 0 id + b i).cost (A i)) := by
  rw [Read.cost, h (assigns_base ..), price_base, sub_zero]
  simp only [Body.comap_id]
  rfl
theorem Realizes.comap [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (h : R.Realizes b) {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i)) :
    (R.comap f : Read L B).Realizes (fun i => (b i).comap (f i)) := by
  intro D _ _ Γ x hx
  rw [eval_comap hx, h (hx.map hf)]
  simp only [Body.comap_comap, Function.comp_def]
theorem realizes_add_tap_zero_iff (f : ∀ i, X i → Y i) :
    R.Realizes (fun i => Body.tap (L.lab i) 0 (f i) + b i) ↔ R.Realizes b := by
  unfold Realizes
  refine forall_congr' fun D => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun Γ => forall_congr' fun x => imp_congr_right fun hx => ?_
  simp only [Body.comap_add, Body.comap_tap]
  rw [← Free.price_add (hx.2.map f) (fun i => (b i).comap (x i))]
  rfl
theorem Realizes.add_tap_zero (h : R.Realizes b) (f : ∀ i, X i → Y i) :
    R.Realizes (fun i => Body.tap (L.lab i) 0 (f i) + b i) :=
  (realizes_add_tap_zero_iff f).mpr h
omit [Costs] in
theorem Realizes.congr (h : R.Realizes b) (hbc : ∀ᶠ i in u, b i = c i) :
    R.Realizes c := by
  intro D _ _ Γ x hx
  rw [h hx]
  exact congrArg (· - Γ.price)
    (price_congr rfl (hbc.mono fun _ hi => by simp only [more_b, hi]))
theorem Realizes.of_frame (h : R.Realizes b)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u,
      (b i).FrameLE (c i) ε ∧ (c i).FrameLE (b i) ε) :
    R.Realizes c := by
  intro D _ _ Γ x hx
  rw [h hx]
  have p : FLE L b c := fun ε he' => (he ε he').mono fun _ => And.left
  have q : FLE L c b := fun ε he' => (he ε he').mono fun _ => And.right
  exact congrArg (· - Γ.price) (le_antisymm
    (price_le_of_fle rfl ((p.comap x).add_left Γ.b))
    (price_le_of_fle rfl ((q.comap x).add_left Γ.b)))
theorem Realizes.ub (h : R.Realizes b) (k : S.Realizes c) {d : ι → ℝ}
    (he : ∀ᶠ i in u, (b i).FrameLE (c i) (d i)) :
    R.UB S (Asymptotic.mk u d) := by
  intro D _ _ Γ x hx
  rw [h hx, k hx, sub_add_eq_add_sub]
  refine sub_le_sub ?_ le_rfl
  unfold price
  rw [← Asymptotic.mk_add]
  apply Asymptotic.mk_mono
  filter_upwards [he, Γ.sep] with i hi hs
  exact (((hi.comap (x i)).add_left (Γ.b i)).cost (Γ.A i)
    (hs.add_right _) (hs.add_right _))
theorem Realizes.le (h : R.Realizes b) (k : S.Realizes c)
    (he : ∀ᶠ i in u, b i ≤ c i) : R ≤ S := by
  apply le_iff_ub_zero.mpr
  rw [← map_zero (Asymptotic.mk u)]
  exact h.ub k (he.mono fun _ hi => Body.frameLE_of_le hi)
omit [Costs] in
private theorem mix_le_max (x y : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (1-t)*x + t*y ≤ max x y := by
  calc
    _ ≤ (1-t) * max x y + t * max x y := add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (le_max_right ..) ht.1)
    _ = _ := by ring
theorem le_sup_of_slide {Rm : Read L A} {bm : ∀ i, Body (L.lab i) (X i)}
    (h : R.Realizes b) (k : S.Realizes c) (hm : Rm.Realizes bm)
    (he : ∀ᶠ i in u, ∃ t ∈ Set.Icc (0:ℝ) 1, Body.Slide t (b i) (c i) (bm i)) :
    Rm ≤ R ⊔ S := by
  apply le_of_eval
  intro D _ _ Γ x hx hz
  have h0 := (eval_mono hx le_sup_left).trans hz.le
  have h1 := (eval_mono hx le_sup_right).trans hz.le
  rw [h hx, sub_nonpos] at h0
  rw [k hx, sub_nonpos] at h1
  rw [hm hx, sub_nonpos]
  refine le_trans ?_ (max_le h0 h1)
  unfold price
  rw [← Asymptotic.mk_max]
  apply Asymptotic.mk_mono
  filter_upwards [he, Γ.sep] with i hi hs
  obtain ⟨t,ht,hslide⟩ := hi
  exact (Costs.cost_slide (Γ.A i) ((Body.Slide.refl (Γ.b i)).add (hslide.comap (x i))) ht
    (hs.add_right _) (hs.add_right _) (hs.add_right _)).trans (mix_le_max _ _ ht)
end Read
section Body
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {b : ∀ i, Body (L.lab i) (Y i)}
abbrev ProbeRequest.ofBody (h : Valid L b) (f : ∀ i, X i → Y i) : ProbeRequest L X :=
  ⟨_, Raw.ofBody h, f⟩
theorem Read.realizes_mk_ofBody [Costs] [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (h : Valid L b) (f : ∀ i, X i → Y i) :
    (mk A (ProbeRequest.ofBody h f)).Realizes (fun i => (b i).comap (f i)) := by
  intro D _ _ Γ x hx
  rw [Ctx.eval_mk hx]
  simp only [Body.comap_comap]
  exact Γ.inc_ofBody h _
end Body
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.ReadModel
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}
structure Rig (L : Series u) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (B : ∀ i, Env (Y i)) where
  b : ∀ i, Body (L.lab i) (X i × Y i)
  fee : Asymptotic u
  enc : ∀ᶠ i in u, (b i).Encodes Prod.snd
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
variable {R S : Read L A} {x : ∀ i, D i → X i}
def Ctx.run (Γ : Ctx L D) (r : Rig L X B) (x : ∀ i, D i → X i) :
    Ctx L (fun i => D i × Y i) where
  A i := (Γ.A i).prod (B i)
  b i := (Γ.b i).comap Prod.fst + (r.b i).comap (fun p => (x i p.1,p.2))
  sep := by
    filter_upwards [Γ.sep, r.enc] with i hs he
    exact ((hs.encodes_comap _).add_right _).pair
      ((he.comap (fun p : D i × Y i => (x i p.1,p.2))).add_left _)
@[simp] theorem Ctx.run_A (Γ : Ctx L D) (r : Rig L X B) (x : ∀ i, D i → X i) (i : ι) :
    (Γ.run r x).A i = (Γ.A i).prod (B i) := rfl
@[simp] theorem Ctx.run_b (Γ : Ctx L D) (r : Rig L X B) (x : ∀ i, D i → X i) (i : ι) :
    (Γ.run r x).b i =
      (Γ.b i).comap Prod.fst + (r.b i).comap (fun p => (x i p.1,p.2)) := rfl
theorem Ctx.run_ext (Γ : Ctx L D) (r : Rig L X B) (x : ∀ i, D i → X i) :
    Γ.Ext (Γ.run r x) (fun _ => Prod.fst) :=
  ⟨.of_forall fun _ => Env.local_fst, .of_forall fun _ => ⟨_,rfl⟩⟩
def Read.Models (R : Read L A) (r : Rig L X B) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Γ : Ctx L D⦄ ⦃x : ∀ i, D i → X i⦄, Γ.Assigns A x →
    Γ.eval R x = (Γ.run r x).price - Γ.price - r.fee
namespace Rig
def basic (b : ∀ i, Body (L.lab i) (X i)) :
    Rig L X (fun _ => Env.atom default Unit) where
  b i := (b i).comap Prod.fst
  fee := 0
  enc := .of_forall fun _ => ⟨⊥, by simp, fun _ _ _ => rfl⟩
def ticket (p : ProbeRequest L X) : Rig L X p.P.B where
  b i := (p.P.b i).comap (fun z => (p.f i z.1,z.2))
  fee := p.P.seed.price
  enc := p.P.sep.mono fun _ hs => (hs.encodes_comap _).mono (fun _ _ e => (Prod.mk.inj e).2)
def comap (r : Rig L X B) (f : ∀ i, Z i → X i) : Rig L Z B where
  b i := (r.b i).comap (fun p => (f i p.1,p.2))
  fee := r.fee
  enc := r.enc.mono fun i he => he.comap (fun p : Z i × Y i => (f i p.1,p.2))
def join (r : Rig L X B) (s : Rig L X C) : Rig L X (fun i => (B i).prod (C i)) where
  b i := (r.b i).comap (fun p => (p.1,p.2.1)) + (s.b i).comap (fun p => (p.1,p.2.2))
  fee := r.fee + s.fee
  enc := by
    filter_upwards [r.enc,s.enc] with i hr hs
    exact ((hr.comap (fun p : X i × Y i × Z i => (p.1,p.2.1))).add_right _).pair
      ((hs.comap (fun p : X i × Y i × Z i => (p.1,p.2.2))).add_left _)
@[simp] theorem basic_b (b : ∀ i, Body (L.lab i) (X i)) (i : ι) :
    (basic b).b i = (b i).comap Prod.fst := rfl
@[simp] theorem basic_fee (b : ∀ i, Body (L.lab i) (X i)) : (basic b).fee = 0 := rfl
@[simp] theorem ticket_b (p : ProbeRequest L X) (i : ι) :
    (ticket p).b i = (p.P.b i).comap (fun z => (p.f i z.1,z.2)) := rfl
@[simp] theorem ticket_fee (p : ProbeRequest L X) :
    (ticket p).fee = p.P.seed.price := rfl
@[simp] theorem comap_b (r : Rig L X B) (f : ∀ i, Z i → X i) (i : ι) :
    (r.comap f).b i = (r.b i).comap (fun p => (f i p.1,p.2)) := rfl
@[simp] theorem comap_fee (r : Rig L X B) (f : ∀ i, Z i → X i) :
    (r.comap f).fee = r.fee := rfl
@[simp] theorem join_b (r : Rig L X B) (s : Rig L X C) (i : ι) :
    (r.join s).b i =
      (r.b i).comap (fun p => (p.1,p.2.1)) + (s.b i).comap (fun p => (p.1,p.2.2)) := rfl
@[simp] theorem join_fee (r : Rig L X B) (s : Rig L X C) :
    (r.join s).fee = r.fee + s.fee := rfl
end Rig
namespace Ctx
theorem run_ticket (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :
    Γ.run (.ticket p) x = Γ.request p x :=
  Ctx.ext (by funext; simp [request]) (by funext; simp [request, Function.comp_def])
theorem run_swap (Γ : Ctx L D) (r : Rig L X B) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :
    ((Γ.run r x).request p (fun i z => x i z.1)).Iso
      ((Γ.request p x).run r (fun i z => x i z.1)) (fun _ => swap3 ..) where
  env := .of_forall fun _ _ _ _ => and_right_comm
  body := .of_forall fun _ => by
    simp only [run_b, request, att_b, Body.comap_add, Body.comap_comap]
    exact add_right_comm ..
theorem run_join (Γ : Ctx L D) (r : Rig L X B) (s : Rig L X C) (x : ∀ i, D i → X i) :
    (Γ.run (r.join s) x).Iso ((Γ.run r x).run s (fun i z => x i z.1))
      (fun _ => Equiv.prodAssoc ..) where
  env := .of_forall fun _ _ _ _ => and_assoc
  body := .of_forall fun _ => by
    simp only [run_b, Rig.join_b, Body.comap_add, Body.comap_comap]
    exact add_assoc ..
theorem Free.run {b : ∀ i, Body (L.lab i) (D i)} (h : Γ.Free b)
    (r : Rig L X B) (x : ∀ i, D i → X i) :
    ((Γ.more b).run r x).price = (Γ.run r x).price := by
  have e : (Γ.more b).run r x = (Γ.run r x).more (fun i => (b i).comap Prod.fst) := by
    refine Ctx.ext (by funext; simp) ?_
    funext i
    simp only [run_b, more_b, Body.comap_add]
    exact add_right_comm ..
  rw [e]
  exact h (Γ.run_ext r x)
end Ctx
namespace Read
open Ctx
variable [Costs] {r : Rig L X B}
theorem models_basic {b : ∀ i, Body (L.lab i) (X i)} :
    R.Models (.basic b) ↔ R.Realizes b := by
  unfold Models Realizes
  refine forall_congr' fun D => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun Γ => forall_congr' fun x => imp_congr_right fun hx => ?_
  have e : (Γ.more (fun i => (b i).comap (x i))).Iso (Γ.run (.basic b) x)
      (fun _ => Equiv.prodPUnit _) :=
    ⟨.of_forall fun _ _ _ _ => ⟨And.left, fun h => ⟨h, Env.rel_refl⟩⟩,
      .of_forall fun _ => by
        simp only [run_b, Rig.basic_b, more_b, Body.comap_add, Body.comap_comap]
        rfl⟩
  rw [e.price, Rig.basic_fee, sub_zero]
theorem models_ticket (p : ProbeRequest L X) : (mk A p).Models (.ticket p) := by
  intro D _ _ Γ x hx
  rw [eval_mk hx, run_ticket]
  rfl
theorem Models.comap (h : R.Models r) {f : ∀ i, Z i → X i}
    (hf : ∀ᶠ i in u, (C i).Local (A i) (f i)) :
    (R.comap f : Read L C).Models (r.comap f) := by
  intro D _ _ Γ x hx
  have e : Γ.run (r.comap f) x = Γ.run r (fun i z => f i (x i z)) :=
    Ctx.ext (by funext; simp) (by funext; simp [Function.comp_def])
  rw [eval_comap hx, h (hx.map hf), e, Rig.comap_fee]
theorem Models.eval_sup (h : R.Models r) (hx : Γ.Assigns A x) (S : Read L A) :
    Γ.eval (R ⊔ S) x =
      Γ.eval R x + (Γ.run r x).eval S (fun i z => x i z.1) := by
  rw [sup_comm, Ctx.eval_sup hx, h hx, h (hx.ext (Γ.request_ext S.rep x))]
  rw [(Γ.run_swap r S.rep x).price]
  change ((Γ.request S.rep x).price - Γ.price - S.rep.P.seed.price) + _ =
    _ + (((Γ.run r x).request S.rep (fun i z => x i z.1)).price -
      (Γ.run r x).price - S.rep.P.seed.price)
  abel
theorem Models.sup {s : Rig L X C} (h : R.Models r) (k : S.Models s) :
    (R ⊔ S).Models (r.join s) := by
  intro D _ _ Γ x hx
  rw [h.eval_sup hx, h hx, k (hx.ext (Γ.run_ext r x)), (Γ.run_join r s x).price,
    Rig.join_fee]
  abel
end Read
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.ReadSplit
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ} {L : ι → Series v}
variable {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)} {B : ∀ i j, Env (Y i j)}
abbrev ProbeRequest.pack (p : ∀ i, ProbeRequest (L i) (X i)) :
    ProbeRequest (Series.pack u L) (fun z => X z.1 z.2) :=
  ⟨_, Raw.pack u (fun i => (p i).P), fun z => (p z.1).f z.2⟩
variable [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)]
variable [∀ i j, Finite (Y i j)] [∀ i j, Nonempty (Y i j)]
abbrev Rig.pack (r : ∀ i, Rig (L i) (X i) (B i)) :
    Rig (Series.pack u L) (fun z => X z.1 z.2) (fun z => B z.1 z.2) where
  b z := (r z.1).b z.2
  fee := Asymptotic.pack u v (fun i => (r i).fee)
  enc := (eventually_tensor ..).mpr (.of_forall fun i => (r i).enc)
namespace Ctx
variable {u}
variable {D : ι × κ → Type} [∀ z, Finite (D z)] [∀ z, Nonempty (D z)]
variable {Γ : Ctx (Series.pack u L) D} {Δ : ∀ i, Ctx (L i) (fun j => D (i,j))}
variable {x : ∀ z, D z → X z.1 z.2}
def Slices (Γ : Ctx (Series.pack u L) D) (Δ : ∀ i, Ctx (L i) (fun j => D (i,j))) : Prop :=
  ∀ᶠ i in u, ∀ j, Γ.A (i,j) = (Δ i).A j ∧ Γ.b (i,j) = (Δ i).b j
theorem slices_exists (Γ : Ctx (Series.pack u L) D) :
    ∃ Δ : ∀ i, Ctx (L i) (fun j => D (i,j)), Γ.Slices Δ := by
  classical
  let Δ i : Ctx (L i) (fun j => D (i,j)) :=
    if h : ∀ᶠ j in v, (Γ.b (i,j)).Sep then
      ⟨fun j => Γ.A (i,j), fun j => Γ.b (i,j), h⟩
    else base (L i) (fun j => Γ.A (i,j))
  refine ⟨Δ, ?_⟩
  filter_upwards [(eventually_tensor ..).mp Γ.sep] with i hi
  simp [Δ, hi]
theorem Slices.price (h : Γ.Slices Δ) :
    Γ.price = Asymptotic.pack u v (fun i => (Δ i).price) := by
  simp only [Ctx.price, Asymptotic.pack_mk]
  exact Asymptotic.mk_congr ((eventually_tensor ..).mpr (h.mono fun i hi =>
    .of_forall fun j => congrArg₂ _ (hi j).2 (hi j).1))
omit [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)] in
theorem Slices.request (h : Γ.Slices Δ) (p : ∀ i, ProbeRequest (L i) (X i))
    (x : ∀ z, D z → X z.1 z.2) :
    (Γ.request (ProbeRequest.pack u p) x).Slices
      (fun i => (Δ i).request (p i) (fun j => x (i,j))) := by
  filter_upwards [h] with i hi
  intro j
  simp only [Ctx.request, att_A, att_b, (hi j).1, (hi j).2]
  exact ⟨trivial,trivial⟩
omit [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)] in
theorem Slices.charge (h : Γ.Slices Δ) (p : ∀ i, ProbeRequest (L i) (X i))
    (x : ∀ z, D z → X z.1 z.2) :
    Γ.charge (ProbeRequest.pack u p) x =
      Asymptotic.pack u v (fun i => (Δ i).charge (p i) (fun j => x (i,j))) := by
  have hs : (ProbeRequest.pack u p).P.seed.Slices (fun i => (p i).P.seed) :=
    .of_forall fun _ _ => ⟨rfl,rfl⟩
  simp only [Ctx.charge, inc, Asymptotic.pack_sub]
  exact congrArg₂ _ (congrArg₂ _ (h.request p x).price h.price) hs.price
theorem Slices.run (h : Γ.Slices Δ) (r : ∀ i, Rig (L i) (X i) (B i))
    (x : ∀ z, D z → X z.1 z.2) :
    (Γ.run (Rig.pack u r) x).Slices (fun i => (Δ i).run (r i) (fun j => x (i,j))) := by
  filter_upwards [h] with i hi
  intro j
  simp only [run_A, run_b, (hi j).1, (hi j).2]
  exact ⟨trivial,trivial⟩
omit [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)] in
theorem Assigns.slices_exists [Costs]
    (hx : Γ.Assigns (fun z => A z.1 z.2) x) :
    ∃ (b : ∀ z, Body ((Series.pack u L).lab z) (D z))
      (Δ : ∀ i, Ctx (L i) (fun j => D (i,j))),
      Γ.Free b ∧ (Γ.more b).Slices Δ ∧
      ∀ᶠ i in u, (Δ i).Assigns (A i) (fun j => x (i,j)) := by
  let b z := Body.tap ((Series.pack u L).lab z) 0 (x z)
  obtain ⟨Δ,h⟩ := Ctx.slices_exists (Γ.more b)
  refine ⟨b, Δ, hx.2, h, ?_⟩
  filter_upwards [h, (eventually_tensor ..).mp hx.1] with i hi hx
  refine ⟨hx.mono fun j hj => ?_, at_body (.of_forall fun j => ?_)⟩
  · rw [← (hi j).1]
    exact hj
  · rw [← (hi j).2, more_b]
    simp [b,add_assoc]
end Ctx
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.ReadTap
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}
section
variable {X Y : Type}
open scoped Classical in
def tapCode (f : X → Y) (x : X) : X → ZMod 2 :=
  fun z => if f x = f z then 1 else 0
theorem tapCode_eq {f : X → Y} {x x' : X} :
    tapCode f x = tapCode f x' ↔ f x = f x' := by
  constructor
  · intro h
    simpa [tapCode] using congrFun h x'
  · intro h
    funext z
    unfold tapCode
    rw [h]
end
variable [∀ i, Finite (X i)]
abbrev ProbeRequest.tap (s : ι → Plane) (f : ∀ i, X i → Y i) : ProbeRequest L X :=
  ofBody (valid_tap s) (fun i => tapCode (f i))
variable [∀ i, Nonempty (X i)]
def Read.tapSeq (s : ι → Plane) (f : ∀ i, X i → Y i) : Read L A :=
  mk A (ProbeRequest.tap s f)
def Read.tap (a : Plane) (f : ∀ i, X i → Y i) : Read L A :=
  tapSeq (fun _ => a) f
variable [Costs]
namespace World
variable {x : W.Val X}
theorem sees_tapSeq {f : ∀ i, X i → Y i} :
    W.Sees (Read.tapSeq s f : Read L A) x ↔
      W.Assigns A x ∧ W.AtSeq s (fun i w => f i (x i w)) := by
  rw [Read.tapSeq, sees_mk]
  refine and_congr_right fun _ => ?_
  change W.Supplies (Raw.tap s) (fun i w => tapCode (f i) (x i w)) ↔ _
  rw [supplies_tap]
  exact ⟨fun h => h.of_factors (.of_forall fun _ _ _ => tapCode_eq.mp),
    fun h => h.of_factors (.of_forall fun _ _ _ => tapCode_eq.mpr)⟩
theorem sees_tap {f : ∀ i, X i → Y i} :
    W.Sees (Read.tap a f : Read L A) x ↔
      W.Assigns A x ∧ W.At a (fun i w => f i (x i w)) :=
  sees_tapSeq
end World
namespace Read
theorem realizes_tapSeq (s : ι → Plane) (f : ∀ i, X i → Y i) :
    (tapSeq s f : Read L A).Realizes (fun i => Body.tap (L.lab i) (s i) (f i)) := by
  refine (realizes_mk_ofBody (valid_tap s) (fun i => tapCode (f i))).congr (.of_forall fun _ => ?_)
  rw [Body.comap_tap, Function.id_comp]
  exact le_antisymm (Body.tap_mono _ _ fun _ _ => tapCode_eq.mpr)
    (Body.tap_mono _ _ fun _ _ => tapCode_eq.mp)
theorem realizes_tap (a : Plane) (f : ∀ i, X i → Y i) :
    (tap a f : Read L A).Realizes (fun i => Body.tap (L.lab i) a (f i)) :=
  realizes_tapSeq _ _
@[simp] theorem tap_zero (f : ∀ i, X i → Y i) : (tap 0 f : Read L A) = ⊥ := by
  refine ext fun W x hx => ?_
  simp [World.sees_tap, hx, hx.zero.map f]
theorem cost_tapSeq_atom (a : ι → Plane) :
    (tapSeq a (fun _ => id) : Read L (fun i => Env.atom I (X i))).cost =
      Asymptotic.mk u (fun i => I.width (fun r => max (temp r (a i)) 0) *
        Real.log (Nat.card (X i))) := by
  classical
  rw [(realizes_tapSeq ..).cost]
  refine Asymptotic.mk_congr (.of_forall fun i => ?_)
  beta_reduce
  rw [add_comm, ← Body.taps_singleton, ← Body.taps_singleton _ 0,
    ← Body.taps_union, Finset.singleton_union, Costs.cost_atom _ _ _ (Finset.insert_nonempty ..)]
  simp [Sector.w_pair]
theorem cost_tap_atom (a : Plane) :
    (tap a (fun _ => id) : Read L (fun i => Env.atom I (X i))).cost =
      Asymptotic.mk u (fun i => I.width (fun r => max (temp r a) 0) *
        Real.log (Nat.card (X i))) :=
  cost_tapSeq_atom _
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i))
include hf
theorem comap_tapSeq (s : ι → Plane) (g : ∀ i, X i → Z i) :
    ((tapSeq s g : Read L A).comap f : Read L B) =
      tapSeq s (fun i y => g i (f i y)) := by
  refine ext fun W x hx => ?_
  simp [World.sees_comap hf, World.sees_tapSeq, hx, hx.map hf]
theorem comap_tap (a : Plane) (g : ∀ i, X i → Z i) :
    ((tap a g : Read L A).comap f : Read L B) =
      tap a (fun i y => g i (f i y)) :=
  comap_tapSeq hf _ _
end Read
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.ReadRaise
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}
abbrev ProbeRequest.shift [Costs] (p : ProbeRequest L X) (s : ι → Plane) : ProbeRequest L X :=
  ⟨_, p.P.shift s, p.f⟩
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}
variable [Costs]
def Read.raise (R : Read L A) (t : ℝ) : Read L A :=
  tap (up t) (fun _ => id) ⊔ mk A (R.rep.shift (fun _ => up t))
namespace World
open Read
variable {x : W.Val X}
theorem sees_tap_sup_shift {t : ℝ} (ht : 0 ≤ t) (p : ProbeRequest L X) :
    W.Sees (tap (up t) (fun _ => id) ⊔ Read.mk A (p.shift (fun _ => up t))) x ↔
      (W.shift (-up t)).Sees (Read.mk A p) x := by
  let s : ι → Plane := fun _ => up t
  have e : (W.shift (-up t)).Assigns A x ↔ W.Assigns A x ∧ W.At (up t) x := by
    change (W.shiftSeq (-s)).Assigns A x ↔ _
    rw [assigns_shift, neg_neg, assigns_iff, and_assoc]
    exact and_congr_right (fun _ => ⟨fun h => ⟨At.cool h (fun _ => by simpa), h⟩, And.right⟩)
  rw [sees_sup, sees_tap, sees_mk, sees_mk, e, and_and_and_comm, and_self, ← and_assoc]
  refine and_congr Iff.rfl ?_
  change _ ↔ (W.shiftSeq (-s)).Supplies _ _
  rw [← supplies_shift (W := W.shiftSeq _) (s := s),
    shiftSeq_shiftSeq, neg_add_cancel, shiftSeq_zero]
theorem sees_raise {t : ℝ} (ht : 0 ≤ t) :
    W.Sees (R.raise t) x ↔ (W.shift (-up t)).Sees R x := by
  rw [raise, sees_tap_sup_shift ht, mk_rep]
end World
namespace Read
open Ctx World
theorem raise_mk {t : ℝ} (ht : 0 ≤ t) (p : ProbeRequest L X) :
    (mk A p).raise t = tap (up t) (fun _ => id) ⊔ mk A (p.shift (fun _ => up t)) :=
  ext fun _ _ _ => (sees_raise ht).trans (sees_tap_sup_shift ht p).symm
theorem cost_raise (R : Read L A) {t : ℝ} (ht : 0 ≤ t) :
    (R.raise t).cost = R.cost + (tap (up t) (fun _ => id) : Read L A).cost := by
  let Γ := base L A
  let s : ι → Plane := fun _ => up t
  have hx := assigns_base L A
  let b i := Body.tap (L.lab i) (up t) (id : X i → X i)
  have he : Γ.more b = (Γ.shift s).more Γ.b :=
    Ctx.ext (by funext; simp) (by funext; simp [b,Γ,s,add_comm])
  have hf : (Γ.shift s).Free Γ.b := by
    change (Γ.shift s).At 0 (fun _ => id)
    rw [at_shift]
    exact hx.2.cool (.of_forall fun _ _ => by simpa [s])
  have hy : (Γ.more b).Assigns A (fun _ => id) := hx.ext (Γ.more_ext b)
  rw [raise, cost, (realizes_tap ..).eval_sup hx, add_comm]
  simp only [Body.comap_id]
  refine congrArg₂ _ ?_ rfl
  rw [eval_mk hy, he, hf.charge]
  exact Γ.inc_shift R.rep.P R.rep.f s
theorem cost_raise_sub (R S : Read L A) {t : ℝ} (ht : 0 ≤ t) :
    (R.raise t).cost - (S.raise t).cost = R.cost - S.cost := by
  rw [cost_raise R ht, cost_raise S ht, add_sub_add_right_eq_sub]
end Read
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end
