import Mathlib
import Conjectures.Goldbach.BealFourBox.B004
import Conjectures.Goldbach.BealFourBox.L000
import Conjectures.Goldbach.BealFourBox.L001
import Conjectures.Goldbach.BealFourBox.L002

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.ProbeCalculus.ProbeFocus
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe
def focus (P : Probe L J X) (I : Sector) (a : Plane) : Probe L I X :=
  if h : J ≤ I then (surgery P (tap a) h).choose else tap a
theorem res_focus (P : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P.focus I a).res J = P := by
  rw [focus, dite_eq_left h]
  exact (surgery P _ h).choose_spec.1
theorem res_focus_apart (P : Probe L J X) (a : Plane) (h : J ≤ I)
    (k : K ≤ I) (hk : J.Apart K) :
    (P.focus I a).res K = tap a := by
  rw [focus, dite_eq_left h]
  exact ((surgery P _ h).choose_spec.2 K k hk).trans (res_tap _ k)
@[simp] theorem focus_self (P : Probe L I X) (a : Plane) :
    P.focus I a = P :=
  (res_self _).symm.trans (res_focus _ _ le_rfl)
theorem eq_focus {P : Probe L J X} (h : J ≤ I)
    (hj : Q.res J = P) (hk : ∀ K ≤ I, J.Apart K → Q.res K = tap a) :
    Q = P.focus I a :=
  eq_of_res h (hj.trans (res_focus _ _ h).symm) (fun K k ha =>
    (hk K k ha).trans (res_focus_apart _ _ h k ha).symm)
theorem res_focus_mid (P : Probe L J X) (a : Plane) (k : K ≤ I)
    (h : J ≤ K) :
    (P.focus I a).res K = P.focus K a :=
  eq_focus h ((res_res _ k h).trans (res_focus _ _ (h.trans k))) (fun _ l ha =>
    (res_res _ k l).trans (res_focus_apart _ _ (h.trans k) (l.trans k) ha))
theorem focus_focus (P : Probe L K X) (a : Plane) (k : K ≤ J)
    (h : J ≤ I) :
    (P.focus J a).focus I a = P.focus I a :=
  (eq_focus h (res_focus_mid _ _ h k) (fun _ l ha =>
    res_focus_apart _ _ (k.trans h) l (ha.mono k le_rfl))).symm
theorem defect_focus (P Q : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P.focus I a).defect (Q.focus I a) = P.defect Q := by
  rw [defect_local h, res_focus _ _ h, res_focus _ _ h]
  intro K k ha
  rw [res_focus_apart _ _ h k ha, res_focus_apart _ _ h k ha]
theorem focus_mono {P Q : Probe L J X} (h : J ≤ I) (hle : P ≤ Q) :
    P.focus I a ≤ Q.focus I a := by
  rwa [← defect_eq_zero, defect_focus _ _ _ h, defect_eq_zero]
theorem focus_le_iff {P : Probe L J X} (h : J ≤ I) (hq : tap a ≤ Q) :
    P.focus I a ≤ Q ↔ P ≤ Q.res J :=
  ⟨fun hp => (res_focus _ _ h).ge.trans (res_mono h hp),
    fun hp => le_of_res h ((res_focus _ _ h).le.trans hp) (fun _ k ha => by
      rw [res_focus_apart _ _ h k ha, ← res_tap _ k]
      exact res_mono k hq)⟩
theorem focus_tap (a : Plane) (h : J ≤ I) :
    (tap a : Probe L J X).focus I a = tap a :=
  (eq_focus h (res_tap _ h) (fun _ k _ => res_tap _ k)).symm
theorem cap_focus (P : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P.focus I a).cap a = P.cap a := by
  rw [cap, ← focus_tap _ h, ← defect_sub_defect, defect_focus _ _ _ h,
    defect_focus _ _ _ h, defect_sub_defect]
  rfl
theorem focus_sup (P Q : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P ⊔ Q).focus I a = P.focus I a ⊔ Q.focus I a := by
  symm
  apply eq_focus h
  · rw [res_sup _ _ h, res_focus _ _ h, res_focus _ _ h]
  · intro K k ha
    rw [res_sup _ _ k, res_focus_apart _ _ h k ha, res_focus_apart _ _ h k ha, sup_idem]
theorem focus_inf (P Q : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P ⊓ Q).focus I a = P.focus I a ⊓ Q.focus I a := by
  symm
  apply eq_focus h
  · rw [res_inf _ _ h, res_focus _ _ h, res_focus _ _ h]
  · intro K k ha
    rw [res_inf _ _ k, res_focus_apart _ _ h k ha, res_focus_apart _ _ h k ha, inf_idem]
theorem shift_focus (P : Probe L J X) (a b : Plane) (h : J ≤ I) :
    (P.focus I a).shift b = (P.shift b).focus I (a+b) := by
  apply eq_focus h
  · rw [res_shift _ _ h, res_focus _ _ h]
  · intro K k ha
    rw [res_shift _ _ k, res_focus_apart _ _ h k ha, shift_tap]
theorem pull_focus (Q : Probe L J Y) (a : Plane) (f : ∀ i, X i →+ Y i) (h : J ≤ I) :
    (Q.focus I a).pull a f = (Q.pull a f).focus I a := by
  apply eq_focus h
  · rw [res_pull _ _ _ h, res_focus _ _ h]
  · intro K k ha
    rw [res_pull _ _ _ k, res_focus_apart _ _ h k ha, pull_tap]
theorem focus_raise (P : Probe L J X) (h : J ≤ I)
    (hab : ∀ r ∈ I, temp r a ≤ temp r b) :
    P.focus I a ⊔ tap b = (P ⊔ tap b).focus I b := by
  apply eq_focus h
  · rw [res_sup _ _ h, res_focus _ _ h, res_tap _ h]
  · intro K k ha
    rw [res_sup _ _ k, res_focus_apart _ _ h k ha, res_tap _ k]
    exact sup_eq_right.mpr (tap_mono fun r hr => hab r (k hr))
def mask (J : Sector) (a b : Plane) : Probe L I X :=
  (tap b : Probe L J X).focus I a
@[simp] theorem mask_self (a b : Plane) : (mask I a b : Probe L I X) = tap b :=
  focus_self _ _
theorem res_mask (a b : Plane) (h : J ≤ I) :
    (mask J a b : Probe L I X).res J = tap b := res_focus _ _ h
theorem res_mask_apart (a b : Plane) (h : J ≤ I)
    (k : K ≤ I) (hk : J.Apart K) :
    (mask J a b : Probe L I X).res K = tap a :=
  res_focus_apart _ _ h k hk
theorem mask_mono (h : J ≤ I) (hbc : ∀ r ∈ J, temp r b ≤ temp r c) :
    (mask J a b : Probe L I X) ≤ mask J a c :=
  focus_mono h (tap_mono hbc)
theorem tap_le_mask (h : J ≤ I) (hab : ∀ r ∈ J, temp r a ≤ temp r b) :
    (tap a : Probe L I X) ≤ mask J a b :=
  (focus_tap _ h).ge.trans (focus_mono h (tap_mono hab))
theorem mask_le_tap (h : J ≤ I) (hab : ∀ r ∈ I, temp r a ≤ temp r b) :
    (mask J a b : Probe L I X) ≤ tap b :=
  (focus_le_iff h (tap_mono hab)).mpr (res_tap _ h).ge
theorem shift_mask (a b c : Plane) (h : J ≤ I) :
    (mask J a b : Probe L I X).shift c = mask J (a+c) (b+c) := by
  rw [mask, mask, shift_focus _ _ _ h, shift_tap]
end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.ProbePack
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ}
variable {L : ι → Series v}
variable {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)} {B : ∀ i j, Env (Y i j)}
variable {I J : Sector}
namespace Probe
variable [∀ i j, Finite (X i j)] [∀ i j, AddCommGroup (X i j)]
    [∀ i j, Finite (Y i j)] [∀ i j, AddCommGroup (Y i j)]
variable (P Q : ∀ i, Probe (L i) I (X i))
def pack (P : ∀ i, Probe (L i) I (X i)) :
    Probe (Series.pack u L) I (fun z => X z.1 z.2) :=
  mk I (Raw.pack u (fun i => (P i).rep))
variable [Costs]
theorem defect_pack_raw (I : Sector) (P Q : ∀ i, Raw (L i) (X i)) :
    (mk I (Raw.pack u P)).defect (mk I (Raw.pack u Q)) =
      Asymptotic.pack u v (fun i => (mk I (P i)).defect (mk I (Q i))) := by
  simp only [defect_eq_mk, Asymptotic.pack_mk]
  refine congrArg _ (funext fun z => ?_)
  unfold Raw.defectAt
  rfl
theorem mk_pack (I : Sector) (P : ∀ i, Raw (L i) (X i)) :
    mk I (Raw.pack u P) = pack u (fun i => mk I (P i)) := by
  unfold pack
  apply le_antisymm <;> rw [← defect_eq_zero, defect_pack_raw] <;>
    simp only [mk_rep, defect_self] <;> exact map_zero (Asymptotic.pack u v)
theorem defect_pack :
    (pack u P).defect (pack u Q) = Asymptotic.pack u v (fun i => (P i).defect (Q i)) := by
  simp only [pack, defect_pack_raw, mk_rep]
theorem pack_tapSeq (a : ι → κ → Plane) :
    pack u (fun i => (tapSeq (a i) : Probe (L i) I (X i))) =
      tapSeq (fun z => a z.1 z.2) := by
  simp only [tapSeq, ← mk_pack]
theorem pack_tap (a : Plane) :
    pack u (fun i => (tap a : Probe (L i) I (X i))) = tap a :=
  pack_tapSeq _ _
theorem len_pack : (pack u P).len = Asymptotic.pack u v (fun i => (P i).len) := by
  let T (i) : Probe (L i) I (X i) := tap 0
  have ht : pack u T = tap 0 := pack_tap u 0
  calc
    (pack u P).len = (pack u P).defect (pack u T) - (pack u T).defect (pack u P) := by
      rw [defect_sub_defect, ht, len_tap_zero, sub_zero]
    _ = _ := by
      rw [defect_pack, defect_pack, ← Asymptotic.pack_sub]
      simp only [defect_sub_defect, T, len_tap_zero, sub_zero]
theorem pack_shiftSeq (a : ι → κ → Plane) :
    pack u (fun i => (P i).shiftSeq (a i)) = (pack u P).shiftSeq (fun z => a z.1 z.2) := by
  show pack u (fun i => mk I ((P i).rep.shift (a i))) = (mk I _).shiftSeq _
  rw [← mk_pack, ← mk_shift]
theorem pack_shift (a : Plane) :
    pack u (fun i => (P i).shift a) = (pack u P).shift a :=
  pack_shiftSeq _ _ _
theorem pack_ask (R : ∀ i, Probe (L i) I (Y i)) (f : ∀ i j, X i j →+ Y i j) :
    pack u (fun i => (P i).ask (R i) (f i)) =
      (pack u P).ask (pack u R) (fun z => f z.1 z.2) := by
  show pack u (fun i => mk I ((P i).rep.ask (R i).rep (f i))) =
    (mk I _).ask (mk I _) _
  rw [← mk_pack, ← mk_ask _ _ _ le_rfl]
theorem pack_pull (a : Plane) (f : ∀ i j, Y i j →+ X i j) :
    pack u (fun i => (P i).pull a (f i)) = (pack u P).pull a (fun z => f z.1 z.2) := by
  simp_rw [pull]
  rw [pack_ask, pack_tap]
theorem pack_transfer (R : ∀ i, Probe (L i) I (Y i)) (f : ∀ i j, Y i j →+ X i j) :
    pack u (fun i => (P i).transfer (f i) (R i)) =
      (pack u P).transfer (fun z => f z.1 z.2) (pack u R) := by
  show pack u (fun i => mk I ((R i).rep.tr I (P i).rep (f i))) =
    (mk I _).tr (mk I _) _
  rw [← mk_pack, ← mk_tr _ _ _ le_rfl]
theorem pack_prod (R : ∀ i, Probe (L i) I (Y i)) :
    pack u (fun i => (P i).prod (R i)) = (pack u P).prod (pack u R) := by
  show pack u (fun i => mk I ((P i).rep.prod (R i).rep)) = (mk I _).prod (mk I _)
  rw [← mk_pack, ← mk_prod]
theorem pack_res (h : J ≤ I) :
    pack u (fun i => (P i).res J) = (pack u P).res J := by
  show pack u (fun i => mk J (P i).rep) = (mk I _).res J
  rw [← mk_pack, ← mk_res _ h]
theorem pack_sup : pack u (fun i => P i ⊔ Q i) = pack u P ⊔ pack u Q :=
  pack_ask u P Q (fun _ _ => .id _)
theorem pack_inf : pack u (fun i => P i ⊓ Q i) = pack u P ⊓ pack u Q :=
  pack_transfer u Q P (fun _ _ => .id _)
theorem pack_pi {μ : Type} [Finite μ] {X : μ → ι → κ → Type}
    [∀ k i j, Finite (X k i j)] [∀ k i j, AddCommGroup (X k i j)]
    (P : ∀ k i, Probe (L i) I (X k i)) :
    pack u (fun i => pi (fun k => P k i)) = pi (fun k => pack u (P k)) := by
  let := Fintype.ofFinite μ
  show pack u (fun i => mk I (Raw.pi fun k => (P k i).rep)) =
    pi (fun k => mk I (Raw.pack u (fun i => (P k i).rep)))
  rw [← mk_pack, ← mk_pi]
theorem pack_focus (a : Plane) (h : I ≤ J) :
    pack u (fun i => (P i).focus J a) = (pack u P).focus J a := by
  apply eq_focus h
  · rw [← pack_res _ _ h]
    simp only [res_focus _ _ h]
  · intro K k ha
    rw [← pack_res _ _ k]
    simp only [res_focus_apart _ _ h k ha, pack_tap]
theorem pack_mask (a b : Plane) (h : J ≤ I) :
    pack u (fun i => (mask J a b : Probe (L i) I (X i))) = mask J a b := by
  simp only [mask, pack_focus _ _ _ h, pack_tap]
variable {u P Q}
theorem pack_mono (h : ∀ᶠ i in u, P i ≤ Q i) : pack u P ≤ pack u Q := by
  rw [← defect_eq_zero, defect_pack, ← map_zero (Asymptotic.pack u v)]
  exact Asymptotic.pack_congr (h.mono fun _ hi => defect_eq_zero.mpr hi)
theorem pack_congr (h : ∀ᶠ i in u, P i = Q i) : pack u P = pack u Q :=
  le_antisymm (pack_mono (h.mono fun _ hi => hi.le)) (pack_mono (h.mono fun _ hi => hi.ge))
theorem pack_ofBody (I : Sector) {b : ∀ i j, Body ((L i).lab j) (X i j)}
    (h : ∀ᶠ i in u, Valid (L i) (b i)) :
    pack u (fun i => ofBody (L i) I (b i)) =
      ofBody (Series.pack u L) I (fun z => b z.1 z.2) := by
  let b' (i) : ∀ j, Body ((L i).lab j) (X i j) :=
    if Valid (L i) (b i) then b i else fun _ => Body.tap _ 0 id
  have hv (i) : Valid (L i) (b' i) := by
    unfold b'
    split
    · assumption
    · exact valid_tap _
  have he : ∀ᶠ i in u, b' i = b i := h.mono fun _ hi => ite_eq_left hi
  refine Eq.trans (pack_congr (Q := fun i => ofBody (L i) I (b' i))
    (he.mono fun _ hi => by rw [hi])) ?_
  have hp := valid_pack (u := u) (.of_forall hv)
  rw [← ofBody_congr I hp ((eventually_tensor ..).mpr
    (he.mono fun i hi => .of_forall fun j => congrFun hi j)), ← mk_ofBody hp]
  simp_rw [← mk_ofBody (hv _)]
  rw [← mk_pack]
end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.ReadBridge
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
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
def Probe.read (P : Probe L I Y) (f : ∀ i, X i → Y i) : Read L A :=
  Read.mk A ⟨_,P.rep,f⟩
namespace World
variable {x : W.Val X}
theorem sees_read
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    {P : Probe L I Y} :
    W.Sees (P.read f : Read L A) x ↔
      W.Assigns A x ∧ W.Has P (fun i w => f i (x i w)) := by
  rw [Probe.read, sees_mk, has_iff]
  exact and_congr_right fun hx => (and_iff_right (hx.typed hf)).symm
end World
theorem Probe.read_mk (p : Raw L Y) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    (mk I p).read f = Read.mk A ⟨_,p,f⟩ :=
  Read.ext fun _ _ hx => by
    rw [World.sees_read hf, World.has_mk, World.sees_mk, and_iff_right (hx.typed hf)]
end
variable [Costs]
namespace Probe
open World
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
theorem cost_read_id (P : Probe L I Y) :
    (P.read (fun _ => id) : Read L (fun i => Env.atom I (Y i))).cost =
      P.defect (tap 0) := by
  rw [Read.cost, read, Ctx.eval_mk (Ctx.assigns_base ..)]
  have h := defect_mk_tap I P.rep 0
  rw [mk_rep] at h
  exact h.symm
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))
include hf
theorem read_ub (P Q : Probe L I Y) :
    (P.read f : Read L A).UB (Q.read f) (P.defect Q) := by
  intro D _ _ Γ x hx
  rw [read, read, Ctx.eval_mk hx, Ctx.eval_mk hx]
  apply Ctx.charge_le_add hx
  intro D' _ _ Δ y hy hq
  have k := Ctx.inc_le_defect (P := P.rep) (Q := Q.rep) (hy.typed hf) hq
  rw [mk_rep, mk_rep] at k
  exact k
theorem read_mono {P Q : Probe L I Y} (h : P ≤ Q) :
    (P.read f : Read L A) ≤ Q.read f := by
  rw [Read.le_iff]
  intro W x
  rw [sees_read hf, sees_read hf]
  exact fun k => ⟨k.1,k.2.mono h⟩
theorem read_sup (P Q : Probe L I Y) :
    ((P ⊔ Q).read f : Read L A) = P.read f ⊔ Q.read f :=
  Read.ext fun _ _ hx => by simp [sees_read hf, hx]
theorem read_tapSeq (s : ι → Plane) :
    ((tapSeq s : Probe L I Y).read f : Read L A) = Read.tapSeq s f :=
  Read.ext fun _ _ hx => by simp [sees_read hf, sees_tapSeq, has_tapSeq, hx.typed hf]
theorem read_tap (a : Plane) :
    ((tap a : Probe L I Y).read f : Read L A) = Read.tap a f :=
  read_tapSeq hf _
omit [Costs] in
theorem read_congr {g : ∀ i, X i → Y i} (h : ∀ᶠ i in u, f i = g i)
    (P : Probe L I Y) :
    (P.read f : Read L A) = P.read g := by
  have hg : ∀ᶠ i in u, (A i).Typed I (g i) := by
    filter_upwards [hf,h] with i hi ki using ki ▸ hi
  refine Read.ext fun _ _ hx => ?_
  simp only [sees_read hf, sees_read hg, hx, true_and]
  constructor <;> exact fun k => k.congr (h.mono fun _ hi => by rw [hi])
theorem read_ub_bot (P : Probe L I Y) :
    (P.read f : Read L A).UB ⊥ (P.defect (tap 0)) := by
  simpa [read_tap hf] using read_ub hf P (tap 0)
end Probe
namespace Read
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {t : ℝ}
theorem interp_read_shift [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (P : Probe L I Y) (h : c = (1 - t) • a + t • b) :
    Interp t ((P.shift a).read f : Read L A)
      ((P.shift b).read f) ((P.shift c).read f) := by
  simp only [Probe.shift, Probe.shiftSeq, Probe.read_mk _ hf]
  exact interp_ticket_shift ⟨_,P.rep,f⟩ h
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i))
include hf
theorem comap_read [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
    {g : ∀ i, X i → Z i} (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (P : Probe L I Z) :
    ((P.read g : Read L A).comap f : Read L B) =
      P.read (fun i y => g i (f i y)) := by
  have h : ∀ᶠ i in u, (B i).Typed I (fun y => g i (f i y)) := by
    filter_upwards [hg,hf] with i hi ki using hi.comp ki
  exact ext fun _ _ hx => by
    simp [World.sees_comap hf, World.sees_read hg, World.sees_read h, hx, hx.map hf]
end Read
namespace Probe
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {b : ∀ i, Body (L.lab i) (X i)}
theorem realizes_read_ofBody [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (h : Valid L b)
    {f : ∀ i, Y i → X i} (hf : ∀ᶠ i in u, (B i).Typed I (f i)) :
    ((ofBody L I b).read f : Read L B).Realizes (fun i => (b i).comap (f i)) := by
  rw [← mk_ofBody h, read_mk _ hf]
  exact Read.realizes_mk_ofBody h f
end Probe
namespace Read
variable {κ : Type} {v : Ultrafilter κ}
variable {L : ι → Series v} {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)}
variable [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)]
theorem pack_read [∀ i j, Finite (Y i j)] [∀ i j, AddCommGroup (Y i j)]
    (P : ∀ i, Probe (L i) I (Y i))
    {f : ∀ i j, X i j → Y i j}
    (hf : ∀ᶠ i in u, ∀ᶠ j in v, (A i j).Typed I (f i j)) :
    pack u (fun i => ((P i).read (f i) : Read (L i) (A i))) =
      (Probe.pack u P).read (fun z => f z.1 z.2) := by
  have p := Probe.mk_pack u I (fun i => (P i).rep)
  simp only [Probe.mk_rep] at p
  rw [← p, Probe.read_mk _ ((eventually_tensor ..).mpr hf)]
  exact pack_eq_mk (p := fun i => ⟨_,(P i).rep,f i⟩) _ (.of_forall fun _ => rfl)
end Read
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.ProbeProducts
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
namespace Raw
theorem port_prod (I : Sector) (P : Raw L X) (Q : Raw L Y) :
    ((P.port I).prod (Q.port I)).Iso ((P.prod Q).port I)
      (fun _ => Equiv.prodProdProdComm ..) where
  env := .of_forall fun i _ _ _ => by
    constructor
    · rintro ⟨h,hp,hq⟩
      exact ⟨⟨fun k => (congrArg Prod.fst (h k) : _),hp⟩,
        fun k => (congrArg Prod.snd (h k) : _),hq⟩
    · rintro ⟨⟨hx,hp⟩,hy,hq⟩
      exact ⟨fun k => Prod.ext (hx k) (hy k), hp, hq⟩
  body := .of_forall fun i => by
    rw [port_b, Ctx.prod_b, port_b, port_b,
      Body.comap_add, Body.comap_comap, Body.comap_comap]
    rfl
theorem port_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (I : Sector) (P : ∀ j, Raw L (X j)) :
    (Ctx.pi (fun j => (P j).port I)).Iso ((pi P).port I)
      (fun _ => (Equiv.arrowProdEquivProdArrow ..).symm) where
  env := .of_forall fun i _ _ _ =>
    ⟨fun h j => ⟨fun k => congrFun (h.1 k) j, h.2 j⟩,
      fun h => ⟨fun k => funext fun j => (h j).1 k, fun j => (h j).2⟩⟩
  body := .of_forall fun i => by
    rw [port_b, Ctx.pi_b, Body.comap_sum]
    simp only [port_b, Body.comap_comap]
    rfl
end Raw
variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe
theorem len_prod (P : Probe L I X) (Q : Probe L I Y) :
    (P.prod Q).len = P.len + Q.len := by
  rw [prod, len_mk, len_def, len_def]
  unfold Raw.len
  rw [(Raw.port_prod ..).price, Ctx.price_prod, Raw.seed_price_prod]
  abel
theorem len_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (P : ∀ j, Probe L I (X j)) :
    (pi P).len = ∑ j, (P j).len := by
  have he := mk_pi (I := I) (fun j => (P j).rep)
  simp only [mk_rep] at he
  rw [← he, len_mk]
  simp_rw [len_def]
  unfold Raw.len
  rw [(Raw.port_pi ..).price, Ctx.price_pi, Raw.seed_price_pi, Finset.sum_sub_distrib]
end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.Definitions
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
local instance : Cone.Costs := Cone.costs
variable {ι : Type} {u : Ultrafilter ι}
def Probe (L : Series u) (I : Sector) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] : Type 1 :=
  Internal.Probe L I X
def Read (L : Series u) {X : ι → Type} (A : ∀ i, Env (X i))
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] : Type 1 :=
  Internal.Read L A
def World (L : Series u) : Type 1 :=
  Internal.World L
def Samples (L : Series u) : Type 1 :=
  Internal.Samples L
instance (L : Series u) : Nonempty (Samples L) :=
  (inferInstance : Nonempty (Internal.Samples L))
variable {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane}
namespace World
abbrev Ω (_W : World L) := Samples L
abbrev Val (W : World L) (X : ι → Type) := ∀ i, W.Ω → X i
def Typed (W : World L) (I : Sector) (x : W.Val X) : Prop :=
  Internal.World.Typed W I x
def AtSeq (W : World L) (s : ι → Plane) (x : W.Val X) : Prop :=
  Internal.World.AtSeq W s x
def At (W : World L) (a : Plane) (x : W.Val X) : Prop :=
  W.AtSeq (fun _ => a) x
def Assigns (W : World L) (A : ∀ i, Env (X i)) (x : W.Val X) : Prop :=
  Internal.World.Assigns W A x
def Has [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (W : World L) (P : Probe L I X) (x : W.Val X) : Prop :=
  Internal.World.Has W P x
def Sees [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (W : World L) (R : Read L A) (x : W.Val X) : Prop :=
  Internal.World.Sees W R x
def shiftSeq (W : World L) (s : ι → Plane) : World L :=
  Internal.World.shiftSeq W s
def shift (W : World L) (a : Plane) : World L :=
  W.shiftSeq (fun _ => a)
end World
namespace Probe
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
instance : Lattice (Probe L I X) :=
  Internal.Probe.instLattice
def len (P : Probe L I X) : Asymptotic u :=
  Internal.Probe.len P
def defect (P Q : Probe L I X) : Asymptotic u :=
  (P ⊔ Q).len - Q.len
def tapSeq (s : ι → Plane) : Probe L I X :=
  Internal.Probe.tapSeq s
def tap (a : Plane) : Probe L I X :=
  tapSeq (fun _ => a)
def cap (P : Probe L I X) (a : Plane) : Asymptotic u :=
  P.len - (tap a : Probe L I X).len
def shiftSeq (P : Probe L I X) (s : ι → Plane) : Probe L I X :=
  Internal.Probe.shiftSeq P s
def shift (P : Probe L I X) (a : Plane) : Probe L I X :=
  P.shiftSeq (fun _ => a)
def pull (P : Probe L I Y) (a : Plane) (f : ∀ i, X i →+ Y i) : Probe L I X :=
  Internal.Probe.pull P a f
def transfer (Q : Probe L I Y) (f : ∀ i, X i →+ Y i)
    (P : Probe L I X) : Probe L I Y :=
  Internal.Probe.transfer Q f P
def pi {κ : Type} [Finite κ] {Y : κ → ι → Type}
    [∀ j i, Finite (Y j i)] [∀ j i, AddCommGroup (Y j i)]
    (Q : ∀ j, Probe L I (Y j)) : Probe L I (fun i => ∀ j, Y j i) :=
  Internal.Probe.pi Q
def prod (P : Probe L I X) (Q : Probe L I Y) :
    Probe L I (fun i => X i × Y i) :=
  Internal.Probe.prod P Q
def res (P : Probe L I X) (J : Sector) : Probe L J X :=
  Internal.Probe.res P J
def focus (P : Probe L J X) (I : Sector) (a : Plane) : Probe L I X :=
  Internal.Probe.focus P I a
def mask (J : Sector) (a b : Plane) : Probe L I X :=
  (tap b : Probe L J X).focus I a
def Close (P Q : Probe L I X) (d : Asymptotic u) : Prop :=
  P.defect Q ≤ d ∧ Q.defect P ≤ d
end Probe
def Probe.read [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    (P : Probe L I Y) (f : ∀ i, X i → Y i) : Read L A :=
  Internal.Probe.read P f
namespace Read
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
instance : SemilatticeSup (Read L A) :=
  Internal.Read.instSemilatticeSup
instance : OrderBot (Read L A) :=
  (inferInstance : OrderBot (Internal.Read L A))
def cost (R : Read L A) : Asymptotic u :=
  Internal.Read.cost R
def tapSeq (s : ι → Plane) (f : ∀ i, X i → Y i) : Read L A :=
  Internal.Read.tapSeq s f
def tap (a : Plane) (f : ∀ i, X i → Y i) : Read L A :=
  tapSeq (fun _ => a) f
def comap [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (R : Read L A) (f : ∀ i, Y i → X i) : Read L B :=
  Internal.Read.comap R f
def raise (R : Read L A) (t : ℝ) : Read L A :=
  Internal.Read.raise R t
def Bound (R S : Read L A) (d : Asymptotic u) : Prop :=
  ∀ T, (R ⊔ T).cost ≤ (S ⊔ T).cost + d
def UB (R S : Read L A) (d : Asymptotic u) : Prop :=
  Internal.Read.UB R S d
def Interp (t : ℝ) (R₀ R₁ Rm : Read L A) : Prop :=
  Internal.Read.Interp t R₀ R₁ Rm
end Read
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.TensorAction
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
local instance : Cone.Costs := Cone.costs
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
def Probe.ofBody (L : Series u) (I : Sector) {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (b : ∀ i, Body (L.lab i) (X i)) : Probe L I X :=
  Internal.Probe.ofBody L I b
def Read.Realizes [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (R : Read L A) (b : ∀ i, Body (L.lab i) (X i)) : Prop :=
  Internal.Read.Realizes R b
namespace Probe
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {b : ∀ i, Body (L.lab i) (X i)}
theorem len_ofBody (I : Sector) (h : Valid L b) :
    (ofBody L I b).len = Asymptotic.mk u (fun i => (b i).cost (Env.atom I (X i))) :=
  Internal.Probe.len_ofBody I h
theorem res_ofBody (h : Valid L b) (hji : J ≤ I) :
    (ofBody L I b).res J = ofBody L J b :=
  Internal.Probe.res_ofBody h hji
theorem shiftSeq_ofBody (I : Sector) (h : Valid L b) (s : ι → Plane) :
    (ofBody L I b).shiftSeq s = ofBody L I (fun i => (b i).shift (s i)) :=
  Internal.Probe.shiftSeq_ofBody I h s
theorem ofBody_congr (I : Sector) (h : Valid L b)
    {c : ∀ i, Body (L.lab i) (X i)} (hbc : ∀ᶠ i in u, b i = c i) :
    ofBody L I b = ofBody L I c :=
  Internal.Probe.ofBody_congr I h hbc
theorem realizes_read_ofBody [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (h : Valid L b)
    {f : ∀ i, Y i → X i} (hf : ∀ᶠ i in u, (B i).Typed I (f i)) :
    ((ofBody L I b).read f : Read L B).Realizes (fun i => (b i).comap (f i)) :=
  Internal.Probe.realizes_read_ofBody h hf
end Probe
theorem Valid.shift [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {b : ∀ i, Body (L.lab i) (X i)} (h : Valid L b) (s : ι → Plane) :
    Valid L (fun i => (b i).shift (s i)) :=
  Internal.valid_shift h s
namespace Read
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {R S : Read L A} {b c : ∀ i, Body (L.lab i) (X i)}
theorem realizes_bot : (⊥ : Read L A).Realizes (fun _ => 0) :=
  Internal.Read.realizes_bot
theorem realizes_tapSeq (s : ι → Plane) (f : ∀ i, X i → Y i) :
    (tapSeq s f : Read L A).Realizes (fun i => Body.tap (L.lab i) (s i) (f i)) :=
  Internal.Read.realizes_tapSeq s f
theorem realizes_tap (a : Plane) (f : ∀ i, X i → Y i) :
    (tap a f : Read L A).Realizes (fun i => Body.tap (L.lab i) a (f i)) :=
  realizes_tapSeq _ _
theorem Realizes.sup (h : R.Realizes b) (k : S.Realizes c) :
    (R ⊔ S).Realizes (fun i => b i + c i) :=
  Internal.Read.Realizes.sup h k
theorem realizes_finset_sup {κ : Type*} {d : Finset κ}
    {R : κ → Read L A} {b : κ → ∀ i, Body (L.lab i) (X i)}
    (h : ∀ j ∈ d, (R j).Realizes (b j)) :
    (d.sup R).Realizes (fun i => ∑ j ∈ d, b j i) :=
  Internal.Read.realizes_finset_sup h
theorem Realizes.cost (h : R.Realizes b) :
    R.cost = Asymptotic.mk u (fun i => (Body.tap (L.lab i) 0 id + b i).cost (A i)) :=
  Internal.Read.Realizes.cost h
theorem Realizes.comap [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (h : R.Realizes b) {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i)) :
    (R.comap f : Read L B).Realizes (fun i => (b i).comap (f i)) :=
  Internal.Read.Realizes.comap h hf
theorem Realizes.add_tap_zero (h : R.Realizes b) (f : ∀ i, X i → Y i) :
    R.Realizes (fun i => Body.tap (L.lab i) 0 (f i) + b i) :=
  Internal.Read.Realizes.add_tap_zero h f
theorem Realizes.congr (h : R.Realizes b) (hbc : ∀ᶠ i in u, b i = c i) :
    R.Realizes c :=
  Internal.Read.Realizes.congr h hbc
theorem Realizes.of_frame (h : R.Realizes b)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u,
      (b i).FrameLE (c i) ε ∧ (c i).FrameLE (b i) ε) :
    R.Realizes c :=
  Internal.Read.Realizes.of_frame h he
theorem Realizes.ub (h : R.Realizes b) (k : S.Realizes c) {d : ι → ℝ}
    (he : ∀ᶠ i in u, (b i).FrameLE (c i) (d i)) :
    R.UB S (Asymptotic.mk u d) :=
  Internal.Read.Realizes.ub h k he
theorem Realizes.le (h : R.Realizes b) (k : S.Realizes c)
    (he : ∀ᶠ i in u, b i ≤ c i) : R ≤ S :=
  Internal.Read.Realizes.le h k he
theorem le_sup_of_slide {Rm : Read L A} {bm : ∀ i, Body (L.lab i) (X i)}
    (h : R.Realizes b) (k : S.Realizes c) (hm : Rm.Realizes bm)
    (he : ∀ᶠ i in u, ∃ t ∈ Set.Icc (0:ℝ) 1, Body.Slide t (b i) (c i) (bm i)) :
    Rm ≤ R ⊔ S :=
  Internal.Read.le_sup_of_slide h k hm he
end Read
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.ProbeComplete
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
theorem diagonal (hu : ∃ n : ι → ℕ, Tendsto n u atTop)
    {D : Type} [Countable D] [Nonempty D] (p : D → ℕ → ι → Prop)
    (h : ∀ d, ∀ᶠ k in atTop, ∀ᶠ i in u, p d k i) :
    ∃ k : ι → ℕ, ∀ d, ∀ᶠ i in u, p d (k i) i := by
  obtain ⟨n,hn⟩ := hu
  obtain ⟨d,hd⟩ := exists_surjective_nat D
  have hfin (m : ℕ) : ∃ k, ∀ᶠ i in u, ∀ j : Fin m, p (d j) k i :=
    (show ∀ᶠ k in atTop, ∀ᶠ i in u, ∀ j : Fin m, p (d j) k i from
      by simp only [eventually_all]; exact fun _ => h _).exists
  choose k hk using hfin
  let q i m := ∀ j : Fin m, p (d j) (k m) i
  let m i := Nat.findGreatest (q i) (n i)
  refine ⟨k ∘ m, fun d' => ?_⟩
  obtain ⟨j,rfl⟩ := hd d'
  filter_upwards [hk (j+1), hn.eventually (eventually_ge_atTop (j+1))] with i hi hni
  have hj : j+1 ≤ m i := Nat.le_findGreatest hni hi
  have hq : q i (m i) := Nat.findGreatest_spec hni hi
  exact hq ⟨j,hj⟩
variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe
theorem exists_limit (hu : ∃ n : ι → ℕ, Tendsto n u atTop)
    (F : ℕ → Probe L I X)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, (F m).defect (F n) ≤ Asymptotic.const u ε) :
    ∃ P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (F n).Close P (Asymptotic.const u ε) := by
  let G n := (F n).rep
  choose N hN using h
  have hpair {ε : ℝ} (he : 0 < ε) {m k : ℕ} (hm : N ε he ≤ m) (hk : N ε he ≤ k) :
      ∀ᶠ i in u, Raw.defectAt I (G m) (G k) i ≤ ε + ε := by
    have hh : (mk I (G m)).defect (mk I (G k)) ≤ Asymptotic.const u ε := by
      simpa [G] using hN ε he m hm k hk
    rw [defect_eq_mk, ← Asymptotic.mk_const] at hh
    exact Asymptotic.mk_le.mp hh ε he
  let p (z : ℚ × ℕ) k i :=
    ∀ hq : (0 : ℝ) < z.1,
      Good ((G k).b i) z.1 ∧
      (N z.1 hq ≤ z.2 →
        Raw.defectAt I (G z.2) (G k) i ≤ z.1 + (z.1 : ℝ) ∧
        Raw.defectAt I (G k) (G z.2) i ≤ z.1 + (z.1 : ℝ))
  obtain ⟨k,hk⟩ := diagonal hu p (by
    intro z
    simp only [p, eventually_all, eventually_and]
    intro hq
    exact ⟨.of_forall fun k => (G k).valid _ hq, fun hm =>
      ⟨(eventually_ge_atTop _).mono fun _ h => hpair hq hm h,
       (eventually_ge_atTop _).mono fun _ h => hpair hq h hm⟩⟩)
  let P : Raw L X := {
    Y i := (G (k i)).Y i
    B i := (G (k i)).B i
    addB i := (G (k i)).addB i
    b i := (G (k i)).b i
    valid := by
      intro ε hε
      obtain ⟨q,hq,hqe⟩ := exists_rat_btwn hε
      exact (hk (q,0)).mono fun _ hi => good_mono (hi hq).1 hqe.le
  }
  have e (i : ι) : P.entry i = (G (k i)).entry i := rfl
  refine ⟨mk I P, fun ε hε => ?_⟩
  obtain ⟨q,hq,hqe⟩ := exists_rat_btwn (half_pos hε)
  have h2 : (q : ℝ) + q ≤ ε := by linarith
  filter_upwards [eventually_ge_atTop (N q hq)] with m hm
  have hmk : mk I (G m) = F m := mk_rep _
  rw [← hmk, Close, defect_eq_mk, defect_eq_mk, ← Asymptotic.mk_const]
  refine ⟨Asymptotic.mk_mono ((hk (q,m)).mono fun i hi => ?_),
    Asymptotic.mk_mono ((hk (q,m)).mono fun i hi => ?_)⟩
  · rw [Raw.defectAt, e]
    exact ((hi hq).2 hm).1.trans h2
  · rw [Raw.defectAt, e]
    exact ((hi hq).2 hm).2.trans h2
end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.ProbeMasks
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [Costs]
namespace World
open Probe
theorem Has.mask_map
    (hx : W.Has (Probe.mask J a b : Probe L I X) x)
    (h : J ≤ I) (f : ∀ i, X i →+ Y i) :
    W.Has (Probe.mask J a b : Probe L I Y) (fun i w => f i (x i w)) := by
  have e : (mask J a b : Probe L I X).ask (mask J a b : Probe L I Y) f = mask J a b := by
    apply eq_of_res h
    · rw [res_ask _ _ _ h, res_mask _ _ h, res_mask _ _ h]
      exact pull_tap ..
    · intro K k ha
      rw [res_ask _ _ _ k, res_mask_apart _ _ h k ha, res_mask_apart _ _ h k ha]
      exact pull_tap ..
  exact ((has_ask le_rfl).mp (e.symm ▸ hx)).2
theorem has_mask_of_injective (h : J ≤ I) (f : ∀ i, X i →+ Y i)
    (hf : ∀ᶠ i in u, Function.Injective (f i))
    (hx : W.Has (Probe.mask J a b : Probe L I Y) (fun i w => f i (x i w))) :
    W.Has (Probe.mask J a b : Probe L I X) x := by
  have ht : W.Typed I x := hx.typed.of_factors (hf.mono fun _ hi _ _ e => hi e)
  obtain ⟨P,hp⟩ : ∃ P : Probe L I X, W.Has P x := by
    obtain ⟨_,ha⟩ := ht.1.exists_at
    exact ⟨_,has_tapSeq.mpr ⟨ht,ha⟩⟩
  have key {K} (Q : Probe L K X) (c : Plane) :
      tap c ≤ Q.ask (tap c : Probe L K Y) f := by
    intro W z hz
    obtain ⟨hq,hc⟩ := (has_ask le_rfl).mp hz
    exact has_tap.mpr ⟨hq.typed, (has_tap.mp hc).2.of_factors (hf.mono fun _ hi _ _ e => hi e)⟩
  have le : mask J a b ≤ P.ask (mask J a b : Probe L I Y) f := by
    apply le_of_res h
    · rw [res_ask _ _ _ h, res_mask _ _ h, res_mask _ _ h]
      exact key _ _
    · intro K k ha
      rw [res_ask _ _ _ k, res_mask_apart _ _ h k ha, res_mask_apart _ _ h k ha]
      exact key _ _
  exact le _ _ ((has_ask le_rfl).mpr ⟨hp,hx⟩)
theorem has_mask_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (h : J ≤ I) (x : W.Val (fun i => ∀ j, X j i)) :
    W.Has (Probe.mask J a b : Probe L I _) x ↔
      ∀ j, W.Has (Probe.mask J a b : Probe L I (X j)) (fun i w => x i w j) := by
  constructor
  · exact fun hx j => hx.mask_map h (fun _ => Pi.evalAddMonoidHom _ j)
  · intro hx
    let := Fintype.ofFinite κ
    have e : x = ∑ j, (fun i w => Pi.single j (x i w j)) := by
      funext i w
      rw [Finset.sum_apply, Finset.sum_apply, Finset.univ_sum_single]
    rw [e]
    exact has_sum fun j _ => (hx j).mask_map h (fun i => AddMonoidHom.single (X · i) j)
theorem split (h : I.Split J K) (hx : W.Has (Probe.tap a : Probe L I X) x)
    (b : Plane) :
    ∃ y z, W.Has (Probe.tap a : Probe L J X) y ∧
      W.Has (Probe.tap a : Probe L K X) z ∧ W.At b (x - (y + z)) := by
  have le : (tap a : Probe L J X).patch
      ((tap a : Probe L K X).patch (tap b : Probe L I X)) ≤ tap a := by
    rw [le_split h, res_patch _ _ h.left_le, res_patch_bisect _ _ h.bisect,
      res_patch _ _ h.right_le, res_tap a h.left_le, res_tap a h.right_le]
    exact ⟨inf_le_left,inf_le_left⟩
  obtain ⟨y,hy,hxy⟩ := (has_patch h.left_le).mp (hx.mono le)
  obtain ⟨z,hz,ha⟩ := (has_patch h.right_le).mp hxy
  exact ⟨y,z,hy,hz, by rw [← sub_sub]; exact (has_tap.mp ha).2⟩
theorem fragment (h : J ≤ I) (hx : W.Has (Probe.tap a : Probe L I X) x)
    (b : Plane) :
    ∃ y, W.Has (Probe.tap a : Probe L J X) y ∧
      W.Has (Probe.mask J a b : Probe L I X) (x-y) := by
  rw [← has_patch h]
  apply hx.mono
  apply le_of_res h
  · rw [res_patch _ _ h, res_tap _ h]
    exact inf_le_left
  · intro K k ha
    refine (res_mono k (patch_le _ _ h)).trans ?_
    rw [res_mask_apart _ _ h k ha, res_tap _ k]
theorem has_focus_iff {P : Probe L J X} (h : J ≤ I)
    (hp : P ≤ Probe.tap b) (ht : W.Typed J x')
    (hd : W.Has (Probe.mask J a b : Probe L I X) (x-x')) :
    W.Has (P.focus I a) x ↔ W.Has P x' := by
  have hf := hd.mono (focus_mono h hp)
  have e : W.Has P x' ↔ W.Has (P.focus I a) x' := by
    simpa only [res_focus _ _ h, and_iff_right ht] using
      (has_res (x := x') (P := P.focus I a) h)
  rw [e]
  exact ⟨fun hx => by simpa using hx.sub hf, fun hx => by simpa using hf.add hx⟩
end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.ProbeLaws
section

end

-- OAI.NumberTheory.Beal.ProbeCalculus.ReadProduct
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
abbrev grid (x : ∀ i, D i → X i) (y : ∀ i, H i → Y i) (i) (z : D i × H i) :=
  (x i z.1, y i z.2)
theorem Ctx.Assigns.prod [Costs] {x : ∀ i, D i → X i} {y : ∀ i, H i → Y i}
    (hx : Γ.Assigns A x) (hy : Δ.Assigns B y) :
    (Γ.prod Δ).Assigns (fun i => (A i).prod (B i)) (grid x y) := by
  refine ⟨?_, (hx.2.ext (Γ.prod_ext_left Δ)).pair (hy.2.ext (Γ.prod_ext_right Δ))⟩
  filter_upwards [hx.1, hy.1] with i hx hy
  exact fun _ _ _ h => ⟨hx h.1, hy h.2⟩
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {y : ∀ i, H i → Y i}
namespace Read
abbrev left (B : ∀ i, Env (Y i)) (R : Read L A) :
    Read L (fun i => (A i).prod (B i)) :=
  R.comap fun _ => Prod.fst
abbrev right (A : ∀ i, Env (X i)) (S : Read L B) :
    Read L (fun i => (A i).prod (B i)) :=
  S.comap fun _ => Prod.snd
end Read
theorem Ctx.base_prod (L : Series u) (A : ∀ i, Env (X i)) (B : ∀ i, Env (Y i)) :
    base L (fun i => (A i).prod (B i)) = (base L A).prod (base L B) := by
  refine Ctx.ext rfl ?_
  funext i
  simp only [prod_b, base, Body.comap_tap, Function.id_comp, ← Body.tap_pair]
  rfl
variable [Costs]
namespace Ctx
open Read
theorem eval_left (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (S : Read L A) :
    (Γ.prod Δ).eval (S.left B) (grid x y) = Γ.eval S x := by
  rw [left, eval_comap (hx.prod hy)]
  exact inc_prod_left _ _ _ (fun i z => S.rep.f i (x i z))
theorem eval_right (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (T : Read L B) :
    (Γ.prod Δ).eval (T.right A) (grid x y) = Δ.eval T y := by
  rw [right, eval_comap (hx.prod hy)]
  exact inc_prod_right _ _ _ (fun i z => T.rep.f i (y i z))
theorem eval_sup_right (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (T : Read L B) (R : Read L (fun i => (A i).prod (B i))) :
    (Γ.prod Δ).eval (T.right A ⊔ R) (grid x y) =
      Δ.eval T y + (Γ.prod (Δ.request T.rep y)).eval R (grid x (fun i z => y i z.1)) := by
  have t : T.right A = Read.mk _ (T.rep.comap (fun _ => Prod.snd)) := by
    rw [← comap_mk (Eventually.of_forall fun _ => Env.local_snd), mk_rep]
  rw [t, eval_mk_sup (hx.prod hy)]
  let r i z := T.rep.f i (y i z)
  exact congrArg₂ _ (inc_prod_right _ _ _ r)
    ((Γ.prod_att_right Δ _ r).eval R (grid x (fun i z => y i z.1)))
theorem eval_prod (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (S : Read L A) (T : Read L B) :
    (Γ.prod Δ).eval (S.left B ⊔ T.right A) (grid x y) =
      Γ.eval S x + Δ.eval T y := by
  rw [sup_comm, eval_sup_right hx hy, eval_left hx (hy.ext (Δ.request_ext T.rep y)), add_comm]
end Ctx
namespace Read
open Ctx
omit [Costs] in
theorem cost_on_prod (R : Read L (fun i => (A i).prod (B i))) :
    R.cost = ((base L A).prod (base L B)).eval R (grid (fun _ => id) (fun _ => id)) := by
  rw [cost, base_prod]; rfl
theorem cost_prod (R : Read L A) (S : Read L B) :
    (R.left B ⊔ S.right A).cost = R.cost + S.cost := by
  rw [cost_on_prod, eval_prod (assigns_base ..) (assigns_base ..)]; rfl
theorem cost_left (B : ∀ i, Env (Y i)) (R : Read L A) : (R.left B).cost = R.cost := by
  rw [cost_on_prod, eval_left (assigns_base ..) (assigns_base ..)]; rfl
theorem cost_right (A : ∀ i, Env (X i)) (S : Read L B) : (S.right A).cost = S.cost := by
  rw [cost_on_prod, eval_right (assigns_base ..) (assigns_base ..)]; rfl
end Read
section Pi
variable {κ : Type} [Fintype κ] {X : κ → ι → Type}
variable [∀ j i, Finite (X j i)] [∀ j i, Nonempty (X j i)]
variable {A : ∀ j i, Env (X j i)}
abbrev ProbeRequest.pi (p : ∀ j, ProbeRequest L (X j)) :
    ProbeRequest L (fun i => ∀ j, X j i) :=
  ⟨_, Raw.pi (fun j => (p j).P), fun i x j => (p j).f i (x j)⟩
omit [Costs] in
theorem Ctx.base_pi (L : Series u) (A : ∀ j i, Env (X j i)) :
    base L (fun i => Env.pi (fun j => A j i)) =
      pi (fun j => base L (A j)) := by
  refine Ctx.ext rfl ?_
  funext i
  simp only [pi_b, base, Body.comap_tap, Function.id_comp]
  exact tap_pi ..
open World
theorem Read.sup_pi (R : ∀ j, Read L (A j)) :
    (Finset.univ.sup (fun j => (R j).comap (fun _ x => x j)) :
      Read L (fun i => Env.pi (fun j => A j i))) =
      Read.mk _ (ProbeRequest.pi (fun j => (R j).rep)) := by
  refine ext fun W x hx => ?_
  simp only [sees_finset_sup, Finset.mem_univ, forall_true_left,
    sees_mk, hx, true_and, ProbeRequest.pi, supplies_pi]
  refine forall_congr' fun j => ?_
  rw [sees_comap, and_iff_right hx]
  conv_lhs => rw [← Read.mk_rep (R j)]
  rw [sees_mk, and_iff_right (assigns_pi.mp hx j)]
  exact Eventually.of_forall fun _ _ _ _ h => h j
end Pi
theorem Read.cost_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, Nonempty (X j i)]
    {A : ∀ j i, Env (X j i)}
    (R : ∀ j, Read L (A j)) :
    (Finset.univ.sup (fun j => (R j).comap (fun _ x => x j)) :
      Read L (fun i => Env.pi (fun j => A j i))).cost =
        ∑ j, (R j).cost := by
  rw [sup_pi, cost, Ctx.eval_mk (Ctx.assigns_base ..), Ctx.base_pi]
  exact Ctx.inc_pi (fun j => Ctx.base L (A j))
    (fun j => (R j).rep.P) (fun j => (R j).rep.f)
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.ReadFresh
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
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {y : ∀ i, H i → Y i}
variable [Costs]
namespace Ctx
theorem eval_sup_comap (hx : Γ.Assigns A x)
    (R : Read L A) {T : Read L B} {f : ∀ i, X i → Y i}
    (h : Γ.Fills T.rep (fun i z => f i (x i z))) :
    Γ.eval (R ⊔ T.comap f) x = Γ.eval R x := by
  rw [eval_sup hx, eval_comap (hx.ext (Γ.request_ext R.rep x))]
  exact add_eq_left.mpr (h.ext (Γ.request_ext R.rep x)).inc
variable {R : Read L (fun i => (A i).prod (B i))} {S : Read L A} {T : Read L B}
theorem eval_unlock (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (U : Read L B) (hs : S.left B ≤ R ⊔ U.right A) :
    Γ.eval S x ≤ (Γ.prod Δ).eval R (grid x y) := by
  obtain ⟨t,ht,h⟩ := ((eventually_ge_atTop 0).and
    (Δ.supplies_shift_up U.rep.P (fun i z => U.rep.f i (y i z)))).exists
  let Δ' := Δ.shift (fun i => up (t i))
  have hy' : Δ'.Assigns B y :=
    ⟨hy.1, at_shift.mpr (hy.2.cool (Eventually.of_forall fun i _ => by simpa using ht i))⟩
  calc
    Γ.eval S x = (Γ.prod Δ').eval (S.left B) (grid x y) :=
      (eval_left hx hy' _).symm
    _ ≤ (Γ.prod Δ').eval (R ⊔ U.right A) (grid x y) :=
      eval_mono (hx.prod hy') hs
    _ = (Γ.prod Δ').eval R (grid x y) :=
      eval_sup_comap (hx.prod hy') _ (h.ext (Γ.prod_ext_right Δ'))
    _ ≤ _ := inc_prod_shift_le _ _ _ _ ht
theorem eval_decouple (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (ht : T.right A ≤ R) (U : Read L B) (hs : S.left B ≤ R ⊔ U.right A) :
    Γ.eval S x + Δ.eval T y ≤ (Γ.prod Δ).eval R (grid x y) := by
  rw [← sup_eq_right.mpr ht, eval_sup_right hx hy, add_comm]
  exact add_le_add le_rfl (eval_unlock hx (hy.ext (Δ.request_ext T.rep y)) U hs)
theorem eval_decouple' (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (hs : S.left B ≤ R) (U : Read L A) (ht : T.right A ≤ R ⊔ U.left B) :
    Γ.eval S x + Δ.eval T y ≤ (Γ.prod Δ).eval R (grid x y) := by
  let f i := Prod.swap (α := Y i) (β := X i)
  have hf : ∀ᶠ i in u, ((B i).prod (A i)).Local ((A i).prod (B i)) (f i) :=
    Eventually.of_forall fun _ _ _ _ h => ⟨h.2,h.1⟩
  rw [add_comm]
  have he : (Δ.prod Γ).eval (R.comap f : Read L (fun i => (B i).prod (A i))) (grid y x) =
      (Γ.prod Δ).eval R (grid x y) := by
    rw [eval_comap (hy.prod hx)]
    exact (Γ.iso_swap Δ).eval R (grid x y)
  rw [← he]
  refine eval_decouple hy hx ?_ U ?_
  · have h := Read.comap_mono hf hs
    rw [Read.left, Read.comap_comap (Eventually.of_forall fun _ => Env.local_fst) hf] at h
    exact h
  · have h := Read.comap_mono hf ht
    rw [Read.comap_sup hf, Read.left, Read.right,
      Read.comap_comap (Eventually.of_forall fun _ => Env.local_fst) hf,
      Read.comap_comap (Eventually.of_forall fun _ => Env.local_snd) hf] at h
    exact h
end Ctx
namespace Read
open Ctx
theorem cost_decouple {S : Read L A} {T : Read L B}
    {R : Read L (fun i => (A i).prod (B i))}
    (ht : T.right A ≤ R) (D : Read L B) (hs : S.left B ≤ R ⊔ D.right A) :
    S.cost + T.cost ≤ R.cost := by
  rw [cost_on_prod R]
  exact eval_decouple (assigns_base ..) (assigns_base ..) ht D hs
theorem cost_decouple' {S : Read L A} {T : Read L B}
    {R : Read L (fun i => (A i).prod (B i))}
    (hs : S.left B ≤ R) (D : Read L A) (ht : T.right A ≤ R ⊔ D.left B) :
    S.cost + T.cost ≤ R.cost := by
  rw [cost_on_prod R]
  exact eval_decouple' (assigns_base ..) (assigns_base ..) hs D ht
theorem ub_fresh {D : Read L A} {T : Read L B}
    {E : Read L (fun i => (A i).prod (B i))}
    (he : E.UB ⊥ e) (ht : T.right A ≤ E ⊔ D.left B)
    (h : (R.left B).UB (S.left B ⊔ E) d) :
    R.UB S (d + (e - T.cost)) := by
  have h' : (R.left B ⊔ E).UB (S.left B) (d+e) := by
    have h1 := h.sup_right E
    have h2 := he.sup_left (S.left B)
    rw [sup_assoc, sup_idem] at h1
    rw [sup_bot_eq] at h2
    exact h1.trans h2
  intro X _ _ Γ x hx
  rw [← add_sub_assoc, ← add_sub_assoc, le_sub_iff_add_le]
  have hy := assigns_base L B
  have k := h' (hx.prod hy)
  rw [eval_left hx hy] at k
  exact le_trans (eval_decouple' hx hy le_sup_left D
    (ht.trans (sup_le_sup le_sup_right le_rfl))) k
theorem bound_fresh {D : Read L A} {T : Read L B}
    {E : Read L (fun i => (A i).prod (B i))}
    (he : E.Bound ⊥ e) (ht : T.right A ≤ E ⊔ D.left B)
    (h : (R.left B).Bound (S.left B ⊔ E) d) :
    R.Bound S (d + (e - T.cost)) := by
  have h' : (R.left B ⊔ E).Bound (S.left B) (d+e) := by
    have h1 := h.sup_right E
    have h2 := he.sup_left (S.left B)
    rw [sup_assoc, sup_idem] at h1
    rw [sup_bot_eq] at h2
    exact h1.trans h2
  intro U
  rw [← add_sub_assoc, ← add_sub_assoc, le_sub_iff_add_le]
  have k := h' (U.left B)
  have left_sup (R U : Read L A) : (R ⊔ U).left B = R.left B ⊔ U.left B :=
    comap_sup (Eventually.of_forall fun _ => Env.local_fst) _ _
  rw [sup_right_comm, ← left_sup, ← left_sup, cost_left] at k
  exact le_trans (cost_decouple' le_sup_left D
    (ht.trans (sup_le_sup le_sup_right le_rfl))) k
end Read
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.ReadTapBounds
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
private theorem mean_const [Finite X] [Nonempty X] (c : ℝ) :
    (∑' _ : X, c) / Nat.card X = c := by
  let := Fintype.ofFinite X
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card]
  field_simp
private theorem mean_prod [Finite X] [Finite Y] [Nonempty Y] (f : X → ℝ) :
    (∑' z : X × Y, f z.1) / Nat.card (X × Y) = (∑' x : X, f x) / Nat.card X := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [tsum_fintype, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Fintype.card_prod,
    Nat.cast_mul, Nat.card_eq_fintype_card]
  rw [mul_comm _ (Fintype.card Y : ℝ)]
  exact mul_div_mul_left _ _ (by positivity)
private theorem kraft_range [Finite X] [Nonempty X] (f : X → Y) (s : Finset Y)
    (hs : (s : Set Y) ⊆ Set.range f) :
    ∑ _y ∈ s, Real.exp (-Real.log (Set.range f).ncard) ≤ 1 := by
  have hp : (0 : ℝ) < (Set.range f).ncard := by
    exact_mod_cast (Set.ncard_pos (Set.finite_range f)).mpr (Set.range_nonempty f)
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_neg, Real.exp_log hp,
      ← div_eq_mul_inv, div_le_one hp]
  have h := Set.ncard_le_ncard hs (Set.finite_range f)
  rw [Set.ncard_coe_finset] at h
  exact_mod_cast h
private theorem move_tap_le [Costs] {K : PriceModel} [Finite X] [Nonempty X]
    {d : Body K X} (hd : d.Sep) {A : Env X} {f : X → Y} (hf : A.Typed I f)
    (a b : Plane) (c : Y → ℝ)
    (hc : ∀ s : Finset Y, (s : Set Y) ⊆ Set.range f → ∑ y ∈ s, Real.exp (-c y) ≤ 1) :
    (d + Body.tap K a f).cost A ≤ (d + Body.tap K b f).cost A +
      I.width (fun r => max (temp r a - temp r b) 0) * ((∑' x, c (f x)) / Nat.card X) := by
  classical
  have h := Costs.cost_taps_le (hd.add_right (Body.tap K b f))
    hf (Finset.singleton_nonempty b) (by simp [add_assoc]) {a} c hc
  rw [Body.taps_singleton, Finset.union_comm, Finset.singleton_union,
      Sector.w_singleton, Sector.w_pair_sub, Sector.w_pair] at h
  simp only [temp_sub,temp_zero] at h
  exact (Costs.cost_mono A (hd.add_right _) ((hd.add_right _).add_right _)
    (add_le_add (Body.le_add ..) le_rfl)).trans h
end
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}
variable [Costs]
namespace Read
theorem eval_move_tap_le (hx : Γ.Assigns A x) (a b : ι → Plane)
    {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (c : ∀ i, Y i → ℝ)
    (hc : ∀ᶠ i in u, ∀ s : Finset (Y i), (s : Set (Y i)) ⊆ Set.range (f i) →
        ∑ y ∈ s, Real.exp (-c i y) ≤ 1) :
    Γ.eval (tapSeq a f : Read L A) x ≤ Γ.eval (tapSeq b f : Read L A) x +
      Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r (a i) - temp r (b i)) 0) *
          ((∑' z, c i (f i (x i z))) / Nat.card (D i))) := by
  rw [realizes_tapSeq a f hx, realizes_tapSeq b f hx, sub_add_eq_add_sub]
  refine sub_le_sub ?_ le_rfl
  rw [Ctx.price, Ctx.price, ← Asymptotic.mk_add]
  apply Asymptotic.mk_mono
  filter_upwards [Γ.sep, hx.typed hf, hc] with i hg hi hc
  simp only [Ctx.more_b, Ctx.more_A, Body.comap_tap, Function.comp_def]
  refine move_tap_le hg hi _ _ _ (fun s hs => hc s ?_)
  exact hs.trans (Set.range_comp_subset_range _ _)
theorem tapSeq_ub (a b : ι → Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    (tapSeq a f : Read L A).UB (tapSeq b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r (a i) - temp r (b i)) 0) *
          Real.log (Set.range (f i)).ncard)) := by
  intro D _ _ Γ x hx
  simpa only [mean_const] using eval_move_tap_le hx a b hf
    (fun i _ => Real.log (Set.range (f i)).ncard) (.of_forall fun i => kraft_range (f i))
theorem tapSeq_bound (a b : ι → Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (c : ∀ i, Y i → ℝ)
    (hc : ∀ᶠ i in u, ∀ s : Finset (Y i), (s : Set (Y i)) ⊆ Set.range (f i) →
        ∑ y ∈ s, Real.exp (-c i y) ≤ 1) :
    (tapSeq a f : Read L A).Bound (tapSeq b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r (a i) - temp r (b i)) 0) *
          ((∑' x, c i (f i x)) / Nat.card (X i)))) := by
  intro T
  have hx := Ctx.assigns_base L A
  rw [sup_comm _ T, sup_comm (tapSeq b f) T, cost, cost,
    Ctx.eval_sup hx, Ctx.eval_sup hx, add_assoc]
  apply add_le_add le_rfl
  simpa only [id_eq, mean_prod (fun x => c _ (f _ x))] using
    eval_move_tap_le (hx.ext (Ctx.request_ext _ T.rep (fun _ => id))) a b hf c hc
theorem tap_ub (a b : Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    (tap a f : Read L A).UB (tap b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r a - temp r b) 0) *
          Real.log (Set.range (f i)).ncard)) :=
  tapSeq_ub _ _ hf
theorem tap_bound (a b : Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (c : ∀ i, Y i → ℝ)
    (hc : ∀ᶠ i in u, ∀ s : Finset (Y i), (s : Set (Y i)) ⊆ Set.range (f i) →
        ∑ y ∈ s, Real.exp (-c i y) ≤ 1) :
    (tap a f : Read L A).Bound (tap b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r a - temp r b) 0) *
          ((∑' x, c i (f i x)) / Nat.card (X i)))) :=
  tapSeq_bound _ _ hf c hc
end Read
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end
