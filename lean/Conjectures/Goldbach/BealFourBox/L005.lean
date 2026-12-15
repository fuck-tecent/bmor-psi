import Mathlib
import Conjectures.Goldbach.BealFourBox.B003
import Conjectures.Goldbach.BealFourBox.L003
import Conjectures.Goldbach.BealFourBox.L004
import Conjectures.Goldbach.BealFourBox.W001

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.ProbeCalculus.TapMatrix
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.World
open NumberField Matrix
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {K : Type} [Field K] {c : Cut} {d : ℝ} {m : ℕ}
lemma HasTapMod.natCast_mul {x : W.Val (fun _ => 𝓞 K)}
    (h : W.HasTapMod c d m x) (n : ℕ) :
    W.HasTapMod c d (m * n) (fun i w => (n : 𝓞 K) * x i w) where
  typed := h.typed.map _
  floor := h.floor.map _
  send φ hφ := h.send (fun i => (φ i).comp (AddMonoidHom.mulLeft n)) (by
    intro i z
    change φ i ((n : 𝓞 K) * _) = 0
    rw [← nsmul_eq_mul, ← mul_smul, mul_comm n, hφ])
variable {A B : Type} [Fintype B] {x : W.Val (fun _ => B → 𝓞 K)}
lemma hasTapMod_mulVec (M : Matrix A B (𝓞 K))
    (h : ∀ j, W.HasTapMod c d m (fun i w => x i w j)) (k : A) :
    W.HasTapMod c d m (fun i w => (M *ᵥ x i w) k) := by
  unfold mulVec dotProduct
  exact hasTapMod_pointwise_sum fun j _ => (h j).mul_left _
lemma hasTapMod_mulVec_iff [DecidableEq B] {M : Matrix B B (𝓞 K)} (hM : IsUnit M) :
    (∀ j, W.HasTapMod c d m (fun i w => (M *ᵥ x i w) j)) ↔
      ∀ j, W.HasTapMod c d m (fun i w => x i w j) := by
  refine ⟨?_, hasTapMod_mulVec M⟩
  obtain ⟨M, rfl⟩ := hM
  intro h
  simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using hasTapMod_mulVec (A := B) ↑M⁻¹ h
end OAI.NumberTheory.Beal.ProbeCalculus.World
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.Tuples
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
section Prod
variable {X Y : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {z : W.Val (fun i => X i × Y i)}
theorem World.sees_left {R : Read L A} :
    W.Sees (R.left B) z ↔
      W.Assigns (fun i => (A i).prod (B i)) z ∧ W.Sees R (fun i w => (z i w).1) :=
  sees_comap (.of_forall fun _ => Env.local_fst)
theorem World.sees_right {S : Read L B} :
    W.Sees (S.right A) z ↔
      W.Assigns (fun i => (A i).prod (B i)) z ∧ W.Sees S (fun i w => (z i w).2) :=
  sees_comap (.of_forall fun _ => Env.local_snd)
def Read.prod (R : Read L A) (S : Read L B) :
    Read L (fun i => (A i).prod (B i)) :=
  R.left B ⊔ S.right A
theorem World.sees_prod {R : Read L A} {S : Read L B} :
    W.Sees (R.prod S) z ↔ W.Sees R (fun i w => (z i w).1) ∧ W.Sees S (fun i w => (z i w).2) := by
  rw [Read.prod, sees_sup, sees_left, sees_right]
  constructor
  · exact fun h => ⟨h.1.2, h.2.2⟩
  · rintro ⟨h, k⟩
    have hz := assigns_prod (z := z) |>.mpr ⟨h.assigns, k.assigns⟩
    exact ⟨⟨hz, h⟩, ⟨hz, k⟩⟩
theorem Read.prod_cost (R : Read L A) (S : Read L B) :
    (R.prod S).cost = R.cost + S.cost :=
  cost_prod R S
theorem Read.prod_tap_id (a : Plane) :
    (tap a (fun _ => id) : Read L A).prod (tap a (fun _ => id) : Read L B) =
      tap a (fun _ => id) := by
  refine Read.ext fun W z hz => ?_
  rw [World.sees_prod, World.sees_tap, World.sees_tap, World.sees_tap]
  constructor
  · exact fun h => ⟨hz, h.1.2.pair h.2.2⟩
  · intro h
    obtain ⟨h₁, h₂⟩ := World.assigns_prod.mp hz
    exact ⟨⟨h₁, h.2.map (fun _ => Prod.fst)⟩, ⟨h₂, h.2.map (fun _ => Prod.snd)⟩⟩
theorem Read.cost_tap_id_prod (a : Plane) :
    (tap a (fun _ => id) : Read L (fun i => (A i).prod (B i))).cost =
      (tap a (fun _ => id) : Read L A).cost + (tap a (fun _ => id) : Read L B).cost := by
  rw [← prod_tap_id, prod_cost]
end Prod
section Pi
variable {κ : Type} [Fintype κ] {X : κ → ι → Type}
variable [∀ j i, Finite (X j i)] [∀ j i, Nonempty (X j i)]
variable {A : ∀ j i, Env (X j i)}
def Read.pi (R : ∀ j, Read L (A j)) :
    Read L (fun i => Env.pi (fun j => A j i)) :=
  Finset.univ.sup (fun j => (R j).comap (fun _ x => x j))
theorem World.sees_pi {R : ∀ j, Read L (A j)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Sees (Read.pi R) x ↔ ∀ j, W.Sees (R j) (fun i w => x i w j) := by
  have hloc (j) : ∀ᶠ i in u, (Env.pi (fun j => A j i)).Local (A j i) (fun x => x j) :=
    .of_forall fun _ _ _ _ h => h j
  rw [Read.pi, sees_finset_sup]
  constructor
  · exact fun h j => ((sees_comap (hloc j)).mp (h.2 j (Finset.mem_univ j))).2
  · intro h
    have hx := assigns_pi (x := x) |>.mpr fun j => (h j).assigns
    exact ⟨hx, fun j _ => (sees_comap (hloc j)).mpr ⟨hx, h j⟩⟩
theorem Read.pi_cost (R : ∀ j, Read L (A j)) :
    (pi R).cost = ∑ j, (R j).cost :=
  cost_pi R
theorem Read.pi_tap_id (a : Plane) :
    pi (fun j => (tap a (fun _ => id) : Read L (A j))) = tap a (fun _ => id) := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_pi, World.sees_tap, World.at_pi]
  constructor
  · exact fun h => ⟨hx, fun j => (World.sees_tap.mp (h j)).2⟩
  · exact fun h j => World.sees_tap.mpr ⟨World.assigns_pi.mp hx j, h.2 j⟩
theorem Read.cost_tap_id_pi (a : Plane) :
    (tap a (fun _ => id) : Read L (fun i => Env.pi (fun j => A j i))).cost =
      ∑ j, (tap a (fun _ => id) : Read L (A j)).cost := by
  rw [← pi_tap_id, pi_cost]
end Pi
theorem Read.cost_tap_id_atom_up {I : Sector} {X : Type} [Finite X] [Nonempty X]
    {h : ℝ} (hh : 0 ≤ h) :
    (tap (up h) (fun _ => id) : Read L (fun _ => Env.atom I X)).cost =
      Asymptotic.const u (I.mass * h * Real.log (Nat.card X)) := by
  simp [cost_tap_atom, Asymptotic.mk_const, hh]
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.Push
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
variable {I : Sector} {a : Plane}
variable {P P' : Probe L I X} {Q : Probe L I Y}
variable {x : W.Val X} {y : W.Val Y} {f : ∀ i, X i →+ Y i}
lemma World.Has.post_tapSeq {s} (hx : W.Has (Probe.tapSeq s : Probe L I X) x)
    (g : ∀ i, X i → Y i) :
    W.Has (Probe.tapSeq s : Probe L I Y) (fun i ω => g i (x i ω)) := by
  rw [World.has_tapSeq] at hx ⊢
  exact ⟨hx.1.map _, hx.2.map _⟩
lemma World.Has.post_tap (hx : W.Has (Probe.tap a : Probe L I X) x)
    (g : ∀ i, X i → Y i) :
    W.Has (Probe.tap a : Probe L I Y) (fun i ω => g i (x i ω)) :=
  hx.post_tapSeq g
def Probe.push (P : Probe L I X) (f : ∀ i, X i →+ Y i) : Probe L I Y :=
  (Probe.tapSeq (fun i => up (P.exists_le_tapSeq.choose i))).transfer f P
lemma World.Has.post_push (hx : W.Has P x) (f : ∀ i, X i →+ Y i) :
    W.Has (P.push f) (fun i ω => f i (x i ω)) := by
  rw [Probe.push, World.has_transfer]
  exact ⟨x,hx, by simp only [sub_self]; exact World.has_zero⟩
lemma World.has_push (hf : ∀ i, Function.Surjective (f i)) :
    W.Has (P.push f) y ↔ ∃ x, W.Has P x ∧ (fun i ω => f i (x i ω)) = y := by
  refine ⟨?_, by rintro ⟨x,hx,rfl⟩; exact hx.post_push f⟩
  rw [Probe.push, World.has_transfer]
  rintro ⟨x,hx,ht⟩
  refine ⟨_, ((ht.post_tapSeq (fun i => Function.surjInv (hf i))).mono
    P.exists_le_tapSeq.choose_spec).add hx, ?_⟩
  funext i ω
  simp [Function.surjInv_eq]
namespace Probe
lemma le_push_iff (hf : ∀ i, Function.Surjective (f i)) :
    Q ≤ P.push f ↔ ∀ (W : World L) (x : W.Val X), W.Has P x → W.Has Q (fun i ω => f i (x i ω)) := by
  refine ⟨fun h W x hx => (hx.post_push f).mono h, fun h => le_iff.mpr fun W y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := (World.has_push hf).mp hy
  exact h W x hx
lemma pull_le_iff_le_push (hf : ∀ i, Function.Surjective (f i)) (hp : tap a ≤ P) :
    Q.pull a f ≤ P ↔ Q ≤ P.push f := by
  rw [le_push_iff hf, le_iff]
  exact ⟨fun h W x hx => (World.has_pull.mp (h W x hx)).2,
    fun h W x hx => World.has_pull.mpr ⟨hx.mono hp, h W x hx⟩⟩
lemma tap_le_push (hf : ∀ i, Function.Surjective (f i)) (hp : tap a ≤ P) :
    tap a ≤ P.push f := by
  rw [← pull_le_iff_le_push hf hp, pull_tap]
  exact hp
lemma pull_push_le (hf : ∀ i, Function.Surjective (f i)) (hp : tap a ≤ P) :
    (P.push f).pull a f ≤ P :=
  (pull_le_iff_le_push hf hp).mpr le_rfl
lemma push_mono (hf : ∀ i, Function.Surjective (f i)) (h : P ≤ P') :
    P.push f ≤ P'.push f :=
  (le_push_iff hf).mpr fun _ _ hx => (hx.mono h).post_push f
lemma push_pull (hf : ∀ i, Function.Surjective (f i)) (hq : tap a ≤ Q) :
    (Q.pull a f).push f = Q := by
  refine le_antisymm (le_iff.mpr fun W y hy => ?_)
    ((pull_le_iff_le_push hf (tap_le_pull _ _ _)).mp le_rfl)
  let x : W.Val X := fun i ω => Function.surjInv (hf i) (y i ω)
  have e : (fun i ω => f i (x i ω)) = y := by funext i ω; exact Function.surjInv_eq _ _
  rw [World.has_push hf]
  refine ⟨x, World.has_pull.mpr ⟨(hy.mono hq).post_tap _, by rwa [e]⟩, e⟩
lemma pull_push_exact (g : ∀ i, Z i →+ X i)
    (hf : ∀ i, Function.Surjective (f i)) (h : ∀ i, Function.Exact (g i) (f i))
    (hp : tap a ≤ P) :
    (P.push f).pull a f = P.transfer g (tap a) := by
  apply le_antisymm <;> refine le_iff.mpr ?_ <;> intro W x <;>
    rw [World.has_transfer, World.has_pull, World.has_push hf]
  · rintro ⟨z,hz,hx⟩
    refine ⟨?_, _, hx, ?_⟩
    · apply ((hx.mono hp).add (hz.post_tap (fun i => g i))).congr
      exact Eventually.of_forall fun i => funext fun _ => sub_add_cancel ..
    · funext i ω
      rw [map_sub, (h i _).mpr ⟨_, rfl⟩, sub_zero]
  · rintro ⟨hx,b,hb,hbe⟩
    refine ⟨_, (hx.sub (hb.mono hp)).post_tap (fun i => Function.invFun (g i)), ?_⟩
    apply hb.congr
    refine Eventually.of_forall fun i => funext fun ω => ?_
    have hr : x i ω - b i ω ∈ Set.range (g i) :=
      (h i _).mp (by rw [map_sub, sub_eq_zero]; exact congrFun (congrFun hbe.symm i) ω)
    rw [Pi.sub_apply, Pi.sub_apply, Function.invFun_eq hr, sub_sub_cancel]
lemma cap_push (g : ∀ i, Z i →+ X i)
    (hf : ∀ i, Function.Surjective (f i)) (h : ∀ i, Function.Exact (g i) (f i))
    (hp : tap a ≤ P) :
    (P.push f).cap a = P.cap a - (P.pull a g).cap a := by
  rw [← cap_pull_of_surjective _ _ (tap_le_push hf hp) (Eventually.of_forall hf),
    pull_push_exact g hf h hp,
    cap, len_transfer _ _ le_rfl, defect_tap_right (tap_le_pull _ _ _), sub_right_comm]
  rfl
lemma push_eq_of_exact (g : ∀ i, Z i →+ X i)
    (hf : ∀ i, Function.Surjective (f i)) (h : ∀ i, Function.Exact (g i) (f i))
    (hp : tap a ≤ P) (hq : Q.pull a f ≤ P)
    (hc : P.cap a = Q.cap a + (P.pull a g).cap a) :
    P.push f = Q := by
  have : (P.push f).cap a = Q.cap a := by rw [cap_push g hf h hp, hc, add_sub_cancel_right]
  exact (eq_of_len ((pull_le_iff_le_push hf hp).mp hq) (sub_left_inj.mp this.symm)).symm
end Probe
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.Shift
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.World
open OAI.NumberTheory.Beal.Cone Filter
local instance : Cone.Costs := Cone.costs
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X : ι → Type} {A : ∀ i, Env (X i)} {x : W.Val X} {s : ι → Plane} {a : Plane}
theorem assigns_shiftSeq_iff (hx : W.Assigns A x) :
    (W.shiftSeq s).Assigns A x ↔ W.AtSeq (-s) x :=
  Internal.World.assigns_shiftSeq_iff hx
theorem assigns_shift_iff (hx : W.Assigns A x) :
    (W.shift a).Assigns A x ↔ W.At (-a) x :=
  assigns_shiftSeq_iff hx
end OAI.NumberTheory.Beal.ProbeCalculus.World
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.Raise
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Read
open Cone
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {X : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)} {t : ℝ}
theorem raise_bot (ht : 0 ≤ t) :
    (⊥ : Read L A).raise t = tap (up t) (fun _ => id) := by
  refine Read.ext fun W x ha => ?_
  rw [World.sees_raise ht, World.sees_bot, World.assigns_shift_iff ha,
    neg_neg, World.sees_tap, and_iff_right ha]
  rfl
theorem raise_mono {R S : Read L A} (ht : 0 ≤ t) (h : R ≤ S) :
    R.raise t ≤ S.raise t := by
  refine le_iff.mpr fun W x => ?_
  rw [World.sees_raise ht, World.sees_raise ht]
  exact fun hx => hx.mono h
theorem raise_sup (R S : Read L A) (ht : 0 ≤ t) :
    (R ⊔ S).raise t = R.raise t ⊔ S.raise t := by
  refine Read.ext fun W x _ => ?_
  rw [World.sees_raise ht, World.sees_sup, World.sees_sup, World.sees_raise ht, World.sees_raise ht]
theorem raise_finset_sup {κ : Type*} (s : Finset κ) (R : κ → Read L A) (ht : 0 ≤ t) :
    (s.sup R).raise t = raise ⊥ t ⊔ s.sup (fun i => (R i).raise t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.sup_insert, raise_sup _ _ ht, ih, Finset.sup_insert, sup_left_comm]
theorem raise_tap {Y : ι → Type} (a : Plane) (f : ∀ i, X i → Y i) (ht : 0 ≤ t) :
    (tap a f : Read L A).raise t = raise ⊥ t ⊔ tap (a+up t) f := by
  refine Read.ext fun W x ha => ?_
  rw [World.sees_raise ht, World.sees_tap, World.shift_at, World.sees_sup, World.sees_raise ht,
    World.sees_bot, World.sees_tap, sub_neg_eq_add, and_iff_right ha]
end OAI.NumberTheory.Beal.ProbeCalculus.Read
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.ResidueBound
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open Probe Cone Real NumberField
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
section
variable {X Y : ι → Type}
  [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
  {I J : Sector} {W : World L}
  {p a : Plane}
lemma World.has_focus_pull_of (h : J ≤ I) (f : ∀ i, X i →+ Y i)
    {Q : Probe L J Y} {x : W.Val X}
    (hf : W.Has (tap p : Probe L I X) x)
    (hx : W.Has (mask J p a : Probe L I X) x)
    (hy : W.Has (Q.focus I p) (fun i w => f i (x i w))) :
    W.Has ((Q.pull a f).focus I p) x := by
  refine (World.has_sup.mpr ⟨hx, (World.has_pull (f := f)).mpr ⟨hf, hy⟩⟩).mono ?_
  rw [focus_le_iff h (le_sup_of_le_right (tap_le_pull _ _ _)), res_sup _ _ h,
      res_mask _ _ h, res_pull _ _ _ h, res_focus _ _ h]
  refine Probe.le_iff.mpr ?_
  intro W z hz
  obtain ⟨h₁, h₂⟩ := World.has_sup.mp hz
  exact World.has_pull.mpr ⟨h₁, (World.has_pull.mp h₂).2⟩
variable {b : Plane}
  {Z : ι → Type} [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)] {A : ∀ i, Env (Z i)}
  {g : ∀ i, Z i → X i}
open Filter
lemma Probe.mask_upgrade (h : J ≤ I) (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (hab : ∀ r ∈ J, temp r a ≤ temp r b)
    (f : ∀ i, X i →+ Y i) (hf : ∀ᶠ i in u, Function.Surjective (f i))
    {Q : Probe L J Y} (h₀ : tap a ≤ Q) (h₁ : Q ≤ tap b) :
    ((mask (I := I) J 0 b).read g : Read L A).UB
      ((mask (I := I) J 0 a).read g ⊔
       (Q.focus I 0).read (fun i z => f i (g i z)))
      ((tap b : Probe L J X).cap a - Q.cap a) := by
  have hle : Q.pull a f ≤ tap b := by
    apply (pull_mono _ h₁).trans
    exact sup_le_iff.mp (by rw [← pull_raise _ _ hab, pull_tap]) |>.1
  have hu := read_ub hg (mask J 0 b) ((Q.pull a f).focus I 0)
  rw [← cap_pull_of_surjective f Q h₀ hf, cap, cap, sub_sub_sub_cancel_right]
  rw [mask, defect_focus _ _ _ h, defect_of_ge hle] at hu
  refine hu.mono le_rfl (Read.le_iff.mpr fun W z => ?_)
  rw [World.sees_sup, World.sees_read hg, World.sees_read hg,
    World.sees_read (by exact hg.mono fun i hi => hi.post _)]
  rintro ⟨⟨ha, hx⟩, -, hy⟩
  exact ⟨ha, World.has_focus_pull_of h f
    (World.has_tap.mpr ⟨hx.typed, ha.zero.map _⟩) hx hy⟩
end
variable {K : Type} [Field K] [NumberField K]
  {c : Cut} {Z : Type} [Finite Z] [Nonempty Z] {A : Env Z}
  {g : Z → 𝓞 K} {a b : ℝ} {M m : ℕ}
open Module
lemma Probe.cap_modO (I : Sector) (M : ℕ) [NeZero M] (a b : ℝ) :
    (Probe.tap (up b) : Probe L I (fun _ => ModO K M)).cap (up a) =
      Asymptotic.const u (I.mass * (b - a) * (finrank ℚ K * log M)) := by
  rw [cap, len_tap, len_tap, Asymptotic.mk_const, Asymptotic.mk_const, ← map_sub,
      ModO.card, Nat.cast_pow, Real.log_pow, I.dot_up, I.dot_up]
  congr 1
  ring
open Read (tapMod) in
lemma Read.tapMod_upgrade_probe (hg : A.Typed c.I g) (hab : a ≤ b)
    (hM : M ≠ 0) (hm : m ∣ M) [NeZero m]
    {Q : Probe L c.J (fun _ => ModO K m)}
    (h₀ : Probe.tap (up a) ≤ Q) (h₁ : Q ≤ Probe.tap (up b)) :
    (tapMod c b M g : Read L (fun _ => A)).UB
      (tapMod c a M g ⊔ (Q.focus c.I 0).read (fun _ z => modO m (g z)))
      (Asymptotic.const u (c.J.mass * (b - a) * (finrank ℚ K * log M)) - Q.cap (up a)) := by
  let : NeZero M := ⟨hM⟩
  have hk (y : ModO K m) : M • y = 0 := by
    obtain ⟨k, ek⟩ := hm
    rw [ek, mul_smul, ModO.smul_self]
  let f := ModO.liftAdd (modO m).toAddMonoidHom hk
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := modO_surjective y
    exact ⟨modO M x, ModO.liftAdd_modO ..⟩
  rw [Read.tapMod_ne_zero, Read.tapMod_ne_zero]
  simpa only [cap_modO, f, Function.comp_apply, ModO.liftAdd_modO] using!
    (mask_upgrade (A := fun _ => A) c.le
      (.of_forall fun _ => hg.post (modO M)) (by simp [hab])
      (fun _ => f) (.of_forall fun _ => hs) h₀ h₁)
namespace Read
lemma tapMod_upgrade (hg : A.Typed c.I g) (hab : a ≤ b) (hM : M ≠ 0) (hm : m ∣ M) :
    (tapMod c b M g : Read L (fun _ => A)).UB
      (tapMod c a M g ⊔ tapMod c b m g)
      (Asymptotic.const u (c.J.mass * (b - a) * (finrank ℚ K * (log M - log m)))) := by
  let : NeZero m := ⟨ne_zero_of_dvd_ne_zero hM hm⟩
  rw [mul_sub _ (log M), mul_sub, map_sub, tapMod_ne_zero c b m, ← cap_modO c.J m]
  exact tapMod_upgrade_probe hg hab hM hm (Probe.tap_mono (by simp [hab])) le_rfl
lemma tapMod_grow (hg : A.Typed c.I g) (hab : a ≤ b) (hM : M ≠ 0) :
    (tapMod c b M g : Read L (fun _ => A)).UB
      (tapMod c a M g)
      (Asymptotic.const u (c.J.mass * (b - a) * (finrank ℚ K * log M))) := by
  let : NeZero M := ⟨hM⟩
  have h := tapMod_upgrade_probe (L := L) hg hab hM dvd_rfl le_rfl
    (Probe.tap_mono (by simp [hab]))
  rw [cap_modO, sub_self, mul_zero, zero_mul, map_zero, sub_zero,
      ← mask, ← tapMod_ne_zero, sup_idem] at h
  exact h
end Read
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.Residue
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open NumberField Cone Filter Matrix
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {I J : Sector}
variable {K : Type} [Field K] [NumberField K] {N : ℕ} [NeZero N]
def World.HasResidue (W : World L) (P : Probe L I (fun _ => ModO K N)) (x : World.Val W (fun _ => 𝓞 K)) : Prop :=
  W.Has P (fun i w => modO N (x i w))
def Probe.ScalarStable (P : Probe L I (fun _ => ModO K N)) : Prop :=
  ∀ c : ModO K N, P.pull 0 (fun _ => .mulLeft c) ≤ P
theorem Probe.ScalarStable.focus {P : Probe L J (fun _ => ModO K N)} (h : P.ScalarStable) (hle : J ≤ I) :
    (P.focus I 0).ScalarStable := by
  intro c
  rw [pull_focus _ _ _ hle]
  exact focus_mono hle (h c)
namespace World
variable {P Q : Probe L I (fun _ => ModO K N)} {x y : W.Val (fun _ => 𝓞 K)}
theorem HasResidue.mono (hx : W.HasResidue P x) (h : Q ≤ P) : W.HasResidue Q x :=
  Has.mono hx h
@[simp] theorem hasResidue_zero : W.HasResidue P 0 := by
  change W.Has P (fun _ _ => modO N 0)
  exact has_const ..
theorem HasResidue.add (hx : W.HasResidue P x) (hy : W.HasResidue P y) :
    W.HasResidue P (x + y) := by
  simp only [HasResidue, Pi.add_apply, map_add]
  exact Has.add hx hy
theorem HasResidue.neg (hx : W.HasResidue P x) :
    W.HasResidue P (-x) := by
  simp only [HasResidue, Pi.neg_apply, map_neg]
  exact Has.neg hx
theorem HasResidue.sub (hx : W.HasResidue P x) (hy : W.HasResidue P y) :
    W.HasResidue P (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
theorem HasResidue.smul (hx : W.HasResidue P x) (h : P.ScalarStable) (a : 𝓞 K) :
    W.HasResidue P (a • x) := by
  simp only [HasResidue, Pi.smul_apply, smul_eq_mul, map_mul]
  exact (has_pull.mp (Has.mono hx (h (modO N a)))).2
theorem hasResidue_sum {A : Type*} {x : A → (World.Val W (fun _ => 𝓞 K))} {s : Finset A}
    (h : ∀ a ∈ s, W.HasResidue P (x a)) :
    W.HasResidue P (∑ a ∈ s, x a) := by
  simp only [HasResidue, Finset.sum_apply, map_sum]
  exact (has_sum h).congr (.of_forall fun _ => funext fun _ => by simp only [Finset.sum_apply])
theorem hasResidue_pointwise_sum {A : Type*} {x : A → (World.Val W (fun _ => 𝓞 K))} {s : Finset A}
    (h : ∀ a ∈ s, W.HasResidue P (x a)) :
    W.HasResidue P (fun i w => ∑ a ∈ s, x a i w) := by
  simpa only [← Finset.sum_apply] using hasResidue_sum h
theorem hasResidue_mulVec {A B : Type*} [Fintype B] (hp : P.ScalarStable)
    (M : Matrix A B (𝓞 K)) (z : ∀ _ : ι, W.Ω → B → 𝓞 K) (a : A)
    (hz : ∀ b, M a b ≠ 0 → W.HasResidue P (fun i w => z i w b)) :
    W.HasResidue P (fun i w => (M *ᵥ z i w) a) := by
  refine hasResidue_pointwise_sum (x := fun b i w => M a b * z i w b) fun b _ => ?_
  by_cases h : M a b = 0
  · simp only [h, zero_mul]
    exact hasResidue_zero
  · exact (hz b h).smul hp _
theorem hasResidue_focus {P : Probe L J (fun _ => ModO K N)} (hle : J ≤ I)
    (ht : W.Typed J x) :
    W.HasResidue (P.focus I 0) x ↔ W.HasResidue P x := by
  have h := has_res (x := fun i w => modO N (x i w)) (P := P.focus I 0) hle
  rw [Probe.res_focus _ _ hle, and_iff_right (ht.map _)] at h
  exact h.symm
theorem HasTapMod.hasResidue {c : Cut} {d : ℝ} {m : ℕ} {P : Probe L c.J (fun _ => ModO K N)}
    (hx : W.HasTapMod c d m x) (hd : N ∣ m) (hp : P ≤ Probe.tap (up d)) :
    W.HasResidue (P.focus c.I 0) x :=
  (hx.dvd hd).send_mod.mono (Probe.focus_mono c.le hp)
theorem HasTapMod.hasResidue_exact {c : Cut} {d : ℝ} {P : Probe L c.J (fun _ => ModO K N)}
    (hx : W.HasTapMod c d 0 x) (hp : P ≤ Probe.tap (up d)) :
    W.HasResidue (P.focus c.I 0) x :=
  hx.hasResidue (dvd_zero _) hp
end World
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end
