import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart01
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart02
import Conjectures.Erdos.Oai14Beal.Projection

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/ProbeCalculus/SaturationSupplies.lean -/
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

/- OAI/NumberTheory/Beal/ProbeCalculus/ProbeBasic.lean -/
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

structure Probe (L : Series u) (I : Sector) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] where
  ofPred ::
  pred : ∀ W : World L, W.Val X → Prop
  repr : ∃ p : Raw L X, pred = fun W x => W.Typed I x ∧ W.Supplies p x

def World.Has (W : World L) (P : Probe L I X) (x : W.Val X) : Prop :=
  P.pred W x

variable {P Q : Probe L I X}

namespace Probe

def mk (I : Sector) (P : Raw L X) : Probe L I X :=
  ⟨_,P,rfl⟩

theorem ext (h : ∀ (W : World L) (x : W.Val X), W.Has P x ↔ W.Has Q x) : P = Q := by
  have he : P.pred = Q.pred := by funext W x; exact propext (h W x)
  cases P; cases Q; cases he; rfl

instance : PartialOrder (Probe L I X) where
  le P Q := ∀ (W : World L) (x : W.Val X), W.Has Q x → W.Has P x
  le_refl _ _ _ h := h
  le_trans _ _ _ h k W x := (h W x) ∘ (k W x)
  le_antisymm _ _ h k := ext fun W x => ⟨k W x, h W x⟩

def rep (P : Probe L I X) : Raw L X := P.repr.choose

@[simp] theorem mk_rep (P : Probe L I X) : mk I P.rep = P := by
  refine ext fun W x => ?_
  unfold World.Has
  exact iff_of_eq (congrFun (congrFun P.repr.choose_spec W) x).symm

theorem mk_surjective : Function.Surjective (mk I : Raw L X → _) :=
  fun P => ⟨_,mk_rep P⟩

end Probe

theorem Probe.le_iff :
    P ≤ Q ↔ ∀ (W : World L) (x : W.Val X), W.Has Q x → W.Has P x :=
  Iff.rfl

namespace World

theorem Has.mono (hx : W.Has Q x) (h : P ≤ Q) : W.Has P x :=
  Probe.le_iff.mp h W x hx

theorem has_mk {P : Raw L X} :
    W.Has (Probe.mk I P) x ↔ W.Typed I x ∧ W.Supplies P x := Iff.rfl

theorem has_iff : W.Has P x ↔ W.Typed I x ∧ W.Supplies P.rep x := by
  rw [← has_mk, Probe.mk_rep]

theorem Has.typed (hx : W.Has P x) : W.Typed I x :=
  (has_iff.mp hx).1

theorem Has.congr (hx : W.Has P x) (h : ∀ᶠ i in u, x i = x' i) :
    W.Has P x' := by
  rw [has_iff] at hx ⊢
  exact ⟨hx.1.congr h, hx.2.congr h⟩

variable [Costs]

theorem has_const (W : World L) (P : Probe L I X) (f : ∀ i, X i) :
    W.Has P (fun i _ => f i) :=
  has_iff.mpr ⟨typed_const .., supplies_const ..⟩

@[simp] theorem has_zero : W.Has P 0 :=
  W.has_const _ (fun _ => 0)

theorem Has.add (hx : W.Has P x) (hx' : W.Has P x') :
    W.Has P (x + x') := by
  rw [has_iff] at hx hx' ⊢
  exact ⟨hx.1.add hx'.1, hx.2.add hx'.2⟩

theorem Has.neg (hx : W.Has P x) : W.Has P (-x) := by
  rw [has_iff] at hx ⊢
  exact ⟨hx.1.neg, hx.2.neg⟩

theorem Has.sub (hx : W.Has P x) (hx' : W.Has P x') :
    W.Has P (x - x') := by rw [sub_eq_add_neg]; exact hx.add hx'.neg

theorem has_sum {κ : Type*} {x : κ → W.Val X} {d : Finset κ}
    (h : ∀ j ∈ d, W.Has P (x j)) :
    W.Has P (∑ j ∈ d, x j) := by
  induction d using Finset.induction with
  | empty => simp
  | @insert j d hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))

end World

theorem Probe.mk_le_mk [Costs] {P Q : Raw L X} :
    Probe.mk I P ≤ Probe.mk I Q ↔
      ∀ (C : ι → Type) [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
        (Γ : Ctx L C) (x : ∀ i, C i → X i),
        Γ.Typed I x → Γ.Supplies Q x → Γ.Supplies P x := by
  simp only [Probe.le_iff, World.has_mk]
  constructor
  · intro h C _ _ Γ x hx hq
    exact World.generic_supplies.mp
      (h _ _ ⟨World.generic_typed hx, World.generic_supplies.mpr hq⟩).2
  · rintro h W x ⟨hx,hq⟩
    exact ⟨hx,hx.1,(hx.2.and hq.2).mono fun _ hc => h _ _ _ hc.1 hc.2⟩

end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/ProbeElementary.lean -/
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

variable {P : Probe L I X}

namespace Probe

def tapSeq (s : ι → Plane) : Probe L I X :=
  mk I (Raw.tap s)

def tap (a : Plane) : Probe L I X :=
  tapSeq (fun _ => a)

def res (P : Probe L I X) (J : Sector) : Probe L J X :=
  mk J P.rep

def prod (P : Probe L I X) (Q : Probe L I Y) :
    Probe L I (fun i => X i × Y i) :=
  mk I (P.rep.prod Q.rep)

def pi {κ : Type} [Finite κ] {Y : κ → ι → Type}
    [∀ j i, Finite (Y j i)] [∀ j i, AddCommGroup (Y j i)]
    (Q : ∀ j, Probe L I (Y j)) : Probe L I (fun i => ∀ j, Y j i) :=
  letI := Fintype.ofFinite κ
  mk I (Raw.pi (fun j => (Q j).rep))

def ofBody (L : Series u) (I : Sector) {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (b : ∀ i, Body (L.lab i) (X i)) : Probe L I X :=
  if h : Valid L b then mk I (Raw.ofBody h) else tap 0

def shiftSeq [Costs] (P : Probe L I X) (s : ι → Plane) : Probe L I X :=
  mk I (P.rep.shift s)

def shift [Costs] (P : Probe L I X) (a : Plane) : Probe L I X :=
  P.shiftSeq (fun _ => a)

theorem mk_tap (s : ι → Plane) : mk I (Raw.tap s) = (tapSeq s : Probe L I X) := rfl

theorem mk_ofBody {b : ∀ i, Body (L.lab i) (X i)} (h : Valid L b) :
    mk I (Raw.ofBody h) = ofBody L I b := by rw [ofBody, dite_eq_left h]

end Probe

namespace World

theorem has_res (h : J ≤ I) :
    W.Has (P.res J) x ↔ W.Typed J x ∧ W.Has P x := by
  rw [Probe.res, has_mk, has_iff (P := P)]
  exact ⟨fun hx => ⟨hx.1,hx.1.mono h,hx.2⟩, fun hx => ⟨hx.1,hx.2.2⟩⟩

end World

theorem Probe.mk_res (P : Raw L X) (h : J ≤ I) :
    mk J P = (mk I P).res J := by
  refine ext fun W x => ?_
  rw [World.has_res h, World.has_mk, World.has_mk]
  exact ⟨fun hx => ⟨hx.1,hx.1.mono h,hx.2⟩, fun hx => ⟨hx.1,hx.2.2⟩⟩

theorem World.shiftSeq_surjective (s : ι → Plane) :
    Function.Surjective (fun W : World L => W.shiftSeq s) :=
  fun W => ⟨W.shiftSeq (-s), by simp [shiftSeq_shiftSeq]⟩

variable [Costs]

namespace World

theorem has_tapSeq :
    W.Has (Probe.tapSeq s : Probe L I X) x ↔ W.Typed I x ∧ W.AtSeq s x := by
  rw [Probe.tapSeq, has_mk, supplies_tap]

theorem has_tap :
    W.Has (Probe.tap a : Probe L I X) x ↔ W.Typed I x ∧ W.At a x :=
  has_tapSeq

theorem has_shiftSeq :
    (W.shiftSeq s).Has (P.shiftSeq s) x ↔ W.Has P x := by
  rw [Probe.shiftSeq, has_mk, shiftSeq_typed, supplies_shift]
  exact has_iff.symm

theorem has_shift :
    (W.shift a).Has (P.shift a) x ↔ W.Has P x :=
  has_shiftSeq

theorem has_mk_prod {P : Raw L X} {Q : Raw L Y} {z : W.Val (fun i => X i × Y i)} :
    W.Has (Probe.mk I (P.prod Q)) z ↔
      W.Has (Probe.mk I P) (fun i w => (z i w).1) ∧
        W.Has (Probe.mk I Q) (fun i w => (z i w).2) := by
  simp only [has_mk]
  rw [and_and_and_comm]
  exact and_congr
    ⟨fun h => ⟨h.map _, h.map _⟩, fun h => h.1.pair h.2⟩
    supplies_prod

theorem has_mk_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    {P : ∀ j, Raw L (X j)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Has (Probe.mk I (Raw.pi P)) x ↔
      ∀ j, W.Has (Probe.mk I (P j)) (fun i w => x i w j) := by
  simp only [has_mk]
  rw [typed_pi, supplies_pi, forall_and]

theorem has_prod {Q : Probe L I Y} {z : W.Val (fun i => X i × Y i)} :
    W.Has (P.prod Q) z ↔
      W.Has P (fun i w => (z i w).1) ∧ W.Has Q (fun i w => (z i w).2) := by
  rw [Probe.prod, has_mk_prod, Probe.mk_rep, Probe.mk_rep]

theorem has_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    {P : ∀ j, Probe L I (X j)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Has (Probe.pi P) x ↔ ∀ j, W.Has (P j) (fun i w => x i w j) := by
  simp only [Probe.pi, has_mk_pi, Probe.mk_rep]

theorem has_ofBody {b : ∀ i, Body (L.lab i) (X i)} (h : Valid L b) :
    W.Has (Probe.ofBody L I b) x ↔ W.Typed I x ∧ W.Free b x := by
  rw [← Probe.mk_ofBody h, has_mk, supplies_ofBody]

end World

namespace Probe

open World

theorem mk_shift (P : Raw L X) (s : ι → Plane) :
    mk I (P.shift s) = (mk I P).shiftSeq s := by
  refine ext fun W x => ?_
  obtain ⟨W,rfl⟩ := shiftSeq_surjective s W
  rw [has_shiftSeq, has_mk, has_mk, shiftSeq_typed, supplies_shift]

theorem mk_prod (P : Raw L X) (Q : Raw L Y) :
    mk I (P.prod Q) = (mk I P).prod (mk I Q) :=
  ext fun _ _ => has_mk_prod.trans has_prod.symm

theorem mk_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (P : ∀ j, Raw L (X j)) :
    mk I (Raw.pi P) = pi (fun j => mk I (P j)) :=
  ext fun _ _ => has_mk_pi.trans has_pi.symm

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/ProbePort.lean -/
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

def port (P : Raw L X) (I : Sector) : Ctx L (fun i => X i × P.Y i) where
  A i := (Env.atom I (X i)).prod (P.B i)
  b := P.b
  sep := P.sep

@[simp] theorem port_A (P : Raw L X) (I : Sector) (i : ι) :
    (port P I).A i = (Env.atom I (X i)).prod (P.B i) := rfl

@[simp] theorem port_b (P : Raw L X) (I : Sector) (i : ι) :
    (port P I).b i = P.b i := rfl

def len (P : Raw L X) (I : Sector) : Asymptotic u :=
  (P.port I).price - P.seed.price

theorem typed_port (P : Raw L X) (I : Sector) :
    (P.port I).Typed I (fun _ => Prod.fst) :=
  .of_forall fun _ => Env.local_atom.mp Env.local_fst

theorem supplies_port [Costs] (P : Raw L X) (I : Sector) :
    (P.port I).Supplies P (fun _ => Prod.fst) :=
  Ctx.Occurs.supplies ⟨fun _ => Prod.snd, .of_forall fun _ => Env.local_snd,
    Ctx.free_valid P.valid (.of_forall fun _ => ⟨0, by rw [zero_add]; exact (Body.comap_id _).symm⟩)⟩

end Raw

namespace Ctx

def portSwap {A G U V : Type} [AddCommGroup G] (x : A → G) :
    (A × (G × V)) × U ≃ (A × (G × U)) × V where
  toFun z := ((z.1.1, x z.1.1 + z.1.2.1, z.2), z.1.2.2)
  invFun z := ((z.1.1, -x z.1.1 + z.1.2.1, z.2), z.1.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

theorem port_swap (P Q : Raw L X)
    {Γ : Ctx L C} {x : ∀ i, C i → X i} (hx : Γ.Typed I x) :
    ((Γ.prod (P.port I)).att Q (fun i z => -x i z.1 + z.2.1)).Iso
      ((Γ.prod (Q.port I)).att P (fun i z => x i z.1 + z.2.1))
      (fun i => portSwap (x i)) where
  env := by
    refine hx.mono fun i hi => Env.isIso_iff.mpr ⟨?_,?_⟩
    · rintro J _ _ ⟨⟨hc,hy,hv⟩,hu⟩
      exact ⟨⟨hc,(additiveEnv_atom I).add (Env.local_atom.mpr hi hc) hy,hu⟩,hv⟩
    · rintro J _ _ ⟨⟨hc,hy,hu⟩,hv⟩
      have ha := additiveEnv_atom (X := X i) I
      exact ⟨⟨hc,ha.add (ha.neg (Env.local_atom.mpr hi hc)) hy,hv⟩,hu⟩
  body := .of_forall fun i => by
    simp only [prod_b, att_b, Raw.port_b, Body.comap_add, Body.comap_comap,
      Function.comp_def, portSwap, Equiv.coe_fn_mk, neg_add_cancel_left]
    exact add_right_comm ..

variable [Costs]
variable {Γ : Ctx L C} {x : ∀ i, C i → X i}

theorem port_mixed (P : Raw L X) {Q : Raw L X}
    (hx : Γ.Typed I x) (hq : Γ.Supplies Q x) :
    (Γ.prod (Q.port I)).inc P (fun i z => x i z.1 + z.2.1) + Q.len I =
      (P.port I).inc Q (fun _ => Prod.fst) + P.len I := by
  have h : (Γ.prod (P.port I)).inc Q (fun i z => -x i z.1 + z.2.1) =
      (P.port I).inc Q (fun _ => Prod.fst) :=
    ((hq.neg.ext (Γ.prod_ext_left (P.port I))).inc_add (fun _ z => z.2.1)).trans
      (inc_prod_right Γ (P.port I) Q (fun _ => Prod.fst))
  rw [← h, inc, inc, (port_swap P Q hx).price, price_prod, price_prod]
  unfold Raw.len
  abel

theorem port_reciprocity (P Q : Raw L X) (I : Sector) :
    (Q.port I).inc P (fun _ => Prod.fst) + Q.len I =
      (P.port I).inc Q (fun _ => Prod.fst) + P.len I := by
  have hx : P.seed.Typed I (fun i _ => (0 : X i)) :=
    .of_forall fun _ _ _ _ => rfl
  rw [← port_mixed P hx (supplies_const ..)]
  simp only [zero_add]
  rw [← inc_prod_right P.seed (Q.port I) P (fun _ => Prod.fst)]

theorem inc_le_port (P : Raw L X) {Q : Raw L X}
    (hx : Γ.Typed I x) (hq : Γ.Supplies Q x) :
    Γ.inc P x ≤ (Q.port I).inc P (fun _ => Prod.fst) :=
  (Γ.inc_le_inc_add (Q.port I) P x (fun _ => Prod.fst)).trans
    (le_of_eq (add_right_cancel
      ((port_mixed P hx hq).trans (port_reciprocity P Q I).symm)))

end Ctx

namespace Probe

def len (P : Probe L I X) : Asymptotic u := P.rep.len I

theorem len_def (P : Probe L I X) : P.len = P.rep.len I := by unfold len; rfl

variable [Costs]

theorem port_inc_eq_zero {P Q : Raw L X} :
    (Q.port I).inc P (fun _ => Prod.fst) = 0 ↔ mk I P ≤ mk I Q := by
  rw [mk_le_mk]
  constructor
  · intro h _ _ _ Γ x hx hq _ _ _ Δ f he
    exact le_antisymm ((Ctx.inc_le_port P (hx.ext he) (hq.ext he)).trans h.le)
      (Δ.inc_nonneg _ _)
  · intro h
    exact (h _ _ _ (Q.typed_port I) (Q.supplies_port I)).inc

theorem len_mono_mk {P Q : Raw L X} (h : mk I P ≤ mk I Q) :
    P.len I ≤ Q.len I := by
  have he := Ctx.port_reciprocity Q P I
  rw [port_inc_eq_zero.mpr h, zero_add] at he
  exact (le_add_of_nonneg_left ((P.port I).inc_nonneg _ _)).trans he.le

theorem len_mk (I : Sector) (P : Raw L X) : (mk I P).len = P.len I :=
  le_antisymm (len_mono_mk (mk_rep _).le) (len_mono_mk (mk_rep _).ge)

variable {P Q : Probe L I X}

theorem len_strictMono : StrictMono (len : Probe L I X → Asymptotic u) := by
  intro P Q h
  obtain ⟨P,rfl⟩ := mk_surjective P
  obtain ⟨Q,rfl⟩ := mk_surjective Q
  have e := Ctx.port_reciprocity Q P I
  rw [port_inc_eq_zero.mpr h.le, zero_add] at e
  have hpos : 0 < (P.port I).inc Q (fun _ => Prod.fst) :=
    lt_of_le_of_ne ((P.port I).inc_nonneg _ _) (Ne.symm (mt port_inc_eq_zero.mp h.not_ge))
  rw [len_mk, len_mk, ← e]
  exact lt_add_of_pos_left _ hpos

theorem len_mono : Monotone (len : Probe L I X → Asymptotic u) :=
  len_strictMono.monotone

theorem eq_of_len (h : P ≤ Q) (hl : P.len = Q.len) : P = Q :=
  h.eq_or_lt.resolve_right (fun k => (len_strictMono k).ne hl)

theorem eq_of_len_le (h : P ≤ Q) (hl : Q.len ≤ P.len) : P = Q :=
  eq_of_len h (le_antisymm (len_mono h) hl)

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/ProbeLinear.lean -/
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

abbrev ask (P : Raw L X) (Q : Raw L Y) (f : ∀ i, X i →+ Y i) : Raw L X :=
  { P.prod Q with
    b := fun i => ((P.prod Q).b i).comap fun a => ((a.1,f i a.1),a.2)
    valid := valid_comap (P.prod Q).valid
      (fun i _ _ => Prod.ext (Prod.ext rfl (map_add (f i) _ _)) rfl)
      (fun _ _ _ e => Prod.ext (congrArg (fun a => a.1.1) e) (Prod.mk.inj e).2) }

abbrev tr (P : Raw L X) (I : Sector) (Q : Raw L Y) (f : ∀ i, X i →+ Y i) :
    Raw L Y where
  Y i := X i × (P.prod Q).Y i
  B i := (Env.atom I (X i)).prod ((P.prod Q).B i)
  addB i := (additiveEnv_atom I).prod ((P.prod Q).addB i)
  b i := ((P.prod Q).b i).comap fun a => ((a.2.1,a.1 + f i a.2.1),a.2.2)
  valid := by
    apply valid_comap (P.prod Q).valid
    · intro i a b
      refine Prod.ext (Prod.ext rfl ?_) rfl
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      exact add_add_add_comm ..
    · rintro i ⟨y,x,z⟩ ⟨y',x',z'⟩ e
      simp only [Prod.mk.injEq] at e
      obtain ⟨⟨rfl,h⟩,rfl⟩ := e
      rw [add_right_cancel h]

end Raw

namespace Probe

def ask (P : Probe L I X) (Q : Probe L J Y) (f : ∀ i, X i →+ Y i) : Probe L I X :=
  mk I (P.rep.ask Q.rep f)

def tr (P : Probe L I X) (Q : Probe L J Y) (f : ∀ i, X i →+ Y i) : Probe L J Y :=
  mk J (P.rep.tr I Q.rep f)

def pull (P : Probe L I Y) (a : Plane) (f : ∀ i, X i →+ Y i) : Probe L I X :=
  (tap a).ask P f

def transfer (Q : Probe L I Y) (f : ∀ i, X i →+ Y i)
    (P : Probe L I X) : Probe L I Y :=
  P.tr Q f

end Probe

def World.send (W : World L) (f : ∀ i, X i →+ Y i) : W.Val X →+ W.Val Y where
  toFun x i w := f i (x i w)
  map_zero' := funext fun i => funext fun _ => map_zero (f i)
  map_add' _ _ := funext fun i => funext fun _ => map_add (f i) _ _

omit [∀ i, Finite (X i)] [∀ i, Finite (Y i)] in
theorem World.Typed.send (hx : W.Typed I x) (f : ∀ i, X i →+ Y i) :
    W.Typed I (W.send f x) :=
  hx.map _

variable [Costs]

namespace World

section
variable {P : Raw L X} {Q : Raw L Y} {f : ∀ i, X i →+ Y i}

theorem has_mk_ask (h : I ≤ J) :
    W.Has (Probe.mk I (P.ask Q f)) x ↔
      W.Has (Probe.mk I P) x ∧ W.Has (Probe.mk J Q) (W.send f x) := by
  simp only [has_mk]
  constructor
  · rintro ⟨hx,hs⟩
    obtain ⟨z,hz,hf⟩ := supplies_iff.mp hs
    obtain ⟨hp,hq⟩ := supplies_prod.mp (supplies_iff.mpr ⟨z,hz,(free_comap.mp hf).2⟩)
    exact ⟨⟨hx,hp⟩,(hx.mono h).send f,hq⟩
  · rintro ⟨⟨hx,hp⟩,_,hq⟩
    obtain ⟨z,hz,hf⟩ := supplies_iff.mp (supplies_prod.mpr ⟨hp,hq⟩)
    exact ⟨hx,supplies_iff.mpr ⟨z,hz,free_comap.mpr ⟨hx.1.pair hz.1, hf⟩⟩⟩

theorem has_mk_tr (h : I ≤ J) :
    W.Has (Probe.mk J (P.tr I Q f)) y ↔
      ∃ x, W.Has (Probe.mk I P) x ∧ W.Has (Probe.mk J Q) (y + W.send f x) := by
  simp only [has_mk]
  constructor
  · rintro ⟨hy,hs⟩
    obtain ⟨xz,hxz,hf⟩ := supplies_iff.mp hs
    obtain ⟨hx,hz⟩ := local_prod.mp hxz
    have ht := local_atom.mp hx
    obtain ⟨hp,hq⟩ := supplies_prod.mp (supplies_iff.mpr ⟨_,hz,(free_comap.mp hf).2⟩)
    exact ⟨_, ⟨ht,hp⟩, hy.add ((ht.mono h).send _), hq⟩
  · rintro ⟨x, ⟨hx,hp⟩, hy, hq⟩
    have ht := hy.sub ((hx.mono h).send f)
    rw [add_sub_cancel_right] at ht
    obtain ⟨z,hz,hf⟩ := supplies_iff.mp (supplies_prod.mpr ⟨hp,hq⟩)
    exact ⟨ht,supplies_iff.mpr ⟨_, local_prod.mpr ⟨local_atom.mpr hx,hz⟩,
      free_comap.mpr ⟨ht.1.pair (hx.1.pair hz.1),hf⟩⟩⟩

end

variable {P : Probe L I X} {Q : Probe L J Y}

theorem has_ask {f : ∀ i, X i →+ Y i} (h : I ≤ J) :
    W.Has (P.ask Q f) x ↔ W.Has P x ∧ W.Has Q (W.send f x) := by
  rw [Probe.ask, has_mk_ask h, Probe.mk_rep, Probe.mk_rep]

theorem has_tr_add {f : ∀ i, X i →+ Y i} (h : I ≤ J) :
    W.Has (P.tr Q f) y ↔ ∃ x, W.Has P x ∧ W.Has Q (y + W.send f x) := by
  rw [Probe.tr, has_mk_tr h, Probe.mk_rep, Probe.mk_rep]

theorem has_tr {f : ∀ i, X i →+ Y i} (h : I ≤ J) :
    W.Has (P.tr Q f) y ↔ ∃ x, W.Has P x ∧ W.Has Q (y - W.send f x) := by
  rw [has_tr_add h]
  constructor
  · rintro ⟨x,hx,hy⟩
    exact ⟨-x, hx.neg, by rw [map_neg, sub_neg_eq_add]; exact hy⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨-x, hx.neg, by rw [map_neg, ← sub_eq_add_neg]; exact hy⟩

theorem has_pull {P : Probe L I Y} {f : ∀ i, X i →+ Y i} :
    W.Has (P.pull a f) x ↔ W.Has (Probe.tap a : Probe L I X) x ∧
      W.Has P (fun i w => f i (x i w)) :=
  has_ask le_rfl

theorem has_transfer {Q : Probe L I Y} {f : ∀ i, X i →+ Y i} :
    W.Has (Q.transfer f P) y ↔
      ∃ x : W.Val X, W.Has P x ∧ W.Has Q (fun i w => y i w - f i (x i w)) :=
  has_tr le_rfl

end World

namespace Probe

open World

theorem mk_ask (P : Raw L X) (Q : Raw L Y) (f : ∀ i, X i →+ Y i) (h : I ≤ J) :
    mk I (P.ask Q f) = (mk I P).ask (mk J Q) f :=
  ext fun _ _ => (has_mk_ask h).trans (has_ask h).symm

theorem mk_tr (P : Raw L X) (Q : Raw L Y) (f : ∀ i, X i →+ Y i) (h : I ≤ J) :
    mk J (P.tr I Q f) = (mk I P).tr (mk J Q) f :=
  ext fun _ _ => (has_mk_tr h).trans (has_tr_add h).symm

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/ProbeLattice.lean -/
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

def Probe.patch (P : Probe L I X) (Q : Probe L J X) : Probe L J X :=
  P.tr Q (fun _ => .id _)

variable [Costs] {P Q : Probe L I X}

namespace World

theorem has_ask_id {Q : Probe L J X} (h : I ≤ J) :
    W.Has (P.ask Q (fun _ => .id _)) x ↔ W.Has P x ∧ W.Has Q x :=
  has_ask h

theorem has_patch {Q : Probe L J X} (h : I ≤ J) :
    W.Has (P.patch Q) x ↔ ∃ y, W.Has P y ∧ W.Has Q (x-y) :=
  has_tr h

end World

namespace Probe
open World

instance : Lattice (Probe L I X) where
  sup P Q := P.ask Q (fun _ => .id _)
  inf P Q := P.patch Q
  le_sup_left _ _ _ _ h := ((has_ask_id le_rfl).mp h).1
  le_sup_right _ _ _ _ h := ((has_ask_id le_rfl).mp h).2
  sup_le _ _ _ h k _ _ hx := (has_ask_id le_rfl).mpr ⟨hx.mono h,hx.mono k⟩
  inf_le_left _ _ _ x h := (has_patch le_rfl).mpr ⟨x,h,by simp⟩
  inf_le_right _ _ _ _ h := (has_patch le_rfl).mpr ⟨0,has_zero,by simpa using h⟩
  le_inf _ _ _ h k _ _ hx := by
    obtain ⟨y,hy,hz⟩ := (has_patch le_rfl).mp hx
    simpa using (hz.mono k).add (hy.mono h)

end Probe

namespace World

@[simp] theorem has_sup : W.Has (P ⊔ Q) x ↔ W.Has P x ∧ W.Has Q x :=
  has_ask_id le_rfl

theorem has_inf :
    W.Has (P ⊓ Q) x ↔ ∃ y, W.Has P y ∧ W.Has Q (x-y) :=
  has_patch le_rfl

theorem has_sup' {κ : Type*} {d : Finset κ} {hd : d.Nonempty} {P : κ → Probe L I X} :
    W.Has (d.sup' hd P) x ↔ ∀ j ∈ d, W.Has (P j) x := by
  induction hd using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons j d hj hd ih => rw [Finset.sup'_cons hd, has_sup, ih]; simp

theorem has_inf' {κ : Type*} {d : Finset κ} {hd : d.Nonempty} {P : κ → Probe L I X} :
    W.Has (d.inf' hd P) x ↔
      ∃ y : κ → W.Val X, (∀ j ∈ d, W.Has (P j) (y j)) ∧ ∑ j ∈ d, y j = x := by
  constructor
  · induction hd using Finset.Nonempty.cons_induction generalizing x with
    | singleton =>
        rw [Finset.inf'_singleton]
        exact fun h => ⟨fun _ => x, by simpa, by simp⟩
    | cons j d hj hd ih =>
        rw [Finset.inf'_cons hd, has_inf]
        rintro ⟨y,hy,hz⟩
        obtain ⟨z,hz,hs⟩ := ih hz
        have he (k) (hk : k ∈ d) : Function.update z j y k = z k :=
          Function.update_of_ne (by rintro rfl; contradiction) _ _
        refine ⟨Function.update z j y, ?_, ?_⟩
        · intro k hk
          rcases Finset.mem_cons.mp hk with rfl|hk'
          · simpa
          · rw [he k hk']
            exact hz k hk'
        · rw [Finset.sum_cons, Function.update_self, Finset.sum_congr rfl he, hs,
            (add_sub_cancel)]
  · rintro ⟨y,hy,rfl⟩
    exact has_sum fun j hj => (hy j hj).mono (Finset.inf'_le _ hj)

end World

namespace Probe

open World

variable {R : Probe L I X}

theorem modular (Q : Probe L I X) (h : P ≤ R) :
    P ⊔ (Q ⊓ R) = (P ⊔ Q) ⊓ R := by
  refine le_antisymm (le_inf (sup_le_sup_left inf_le_left _) (sup_le h inf_le_right)) ?_
  rw [le_iff]
  intro W x hx
  obtain ⟨hp,hqr⟩ := has_sup.mp hx
  obtain ⟨y,hy,hz⟩ := has_inf.mp hqr
  exact has_inf.mpr ⟨y, has_sup.mpr ⟨by simpa using hp.sub (hz.mono h), hy⟩, hz⟩

theorem ask_id (P Q : Probe L I X) : P.ask Q (fun _ => .id _) = P ⊔ Q := rfl

theorem tr_id (P Q : Probe L I X) : P.tr Q (fun _ => .id _) = P ⊓ Q := rfl

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/ProbeValuation.lean -/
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

theorem prod_body (P : Raw L X) (Q : Raw L Y) (i : ι) :
    (P.prod Q).b i = (P.b i).comap (fun p => (p.1.1,p.2.1)) +
      (Q.b i).comap (fun p => (p.1.2,p.2.2)) := rfl

variable (P : Raw L X) (Q : Raw L Y) (f : ∀ i, X i →+ Y i)

theorem ask_body (i : ι) :
    (P.ask Q f).b i = ((P.prod Q).b i).comap (fun z => ((z.1, f i z.1), z.2)) := rfl

theorem tr_body (I : Sector) (i : ι) :
    (P.tr I Q f).b i = ((P.prod Q).b i).comap
      (fun z => ((z.2.1,z.1 + f i z.2.1), z.2.2)) := rfl

theorem seed_ask : (P.ask Q f).seed = (P.prod Q).seed := by
  refine Ctx.ext rfl (funext fun i => ?_)
  rw [seed_b, seed_b, ask_body, Body.comap_comap]
  simp only [Function.comp_def, map_zero]
  rfl

theorem seed_tr (I : Sector) : (P.tr I Q f).seed = (P.ask Q f).port I := by
  refine Ctx.ext rfl (funext fun i => ?_)
  rw [seed_b, port_b, tr_body, ask_body, Body.comap_comap]
  simp only [Function.comp_def, zero_add]

theorem port_ask (I : Sector) :
    ((P.ask Q f).port I).Iso ((P.port I).att Q (fun i z => f i z.1))
      (fun _ => Equiv.prodAssoc ..) where
  env := .of_forall fun _ _ _ _ => and_assoc
  body := .of_forall fun i => by
    rw [Ctx.att_b, port_b, port_b, ask_body, prod_body]
    simp only [Body.comap_add, Body.comap_comap]
    rfl

def trEquiv (i : ι) :
    Y i × X i × (P.Y i × Q.Y i) ≃ (X i × P.Y i) × (Y i × Q.Y i) where
  toFun z := ((z.2.1,z.2.2.1),(z.1 + f i z.2.1,z.2.2.2))
  invFun z := (z.2.1 - f i z.1.1,z.1.1,z.1.2,z.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

theorem port_tr (h : I ≤ J) :
    ((P.port I).prod (Q.port J)).Iso ((P.tr I Q f).port J) (trEquiv P Q f) where
  env := .of_forall fun i => Env.isIso_iff.mpr ⟨by
    rintro _ _ _ ⟨hy,hx,hp,hq⟩
    exact ⟨⟨hx,hp⟩, fun k => congrArg₂ (·+·) (hy k)
      (congrArg (f i) (hx (h.trans k))), hq⟩, by
    rintro _ _ _ ⟨⟨hx,hp⟩,hy,hq⟩
    exact ⟨fun k => congrArg₂ (·-·) (hy k) (congrArg (f i) (hx (h.trans k))),hx,hp,hq⟩⟩
  body := .of_forall fun i => by
    rw [Ctx.prod_b, port_b, port_b, port_b, tr_body, prod_body]
    simp only [Body.comap_add, Body.comap_comap]
    rfl

variable [Costs]

theorem len_ask (I : Sector) :
    (P.ask Q f).len I = P.len I + (P.port I).inc Q (fun i z => f i z.1) := by
  rw [len, len, Ctx.inc, ← (port_ask P Q f I).price, seed_ask, seed_price_prod]
  abel

theorem len_ask_add_tr (h : I ≤ J) :
    (P.ask Q f).len I + (P.tr I Q f).len J = P.len I + Q.len J := by
  unfold len
  rw [seed_tr, (port_tr P Q f h).price, Ctx.price_prod, seed_ask, seed_price_prod]
  abel

end Raw

def Probe.cap (P : Probe L I X) (a : Plane) : Asymptotic u :=
  P.len - (Probe.tap a : Probe L I X).len

variable [Costs]

namespace Probe

def defect (P Q : Probe L I X) : Asymptotic u :=
  (P ⊔ Q).len - Q.len

def Close (P Q : Probe L I X) (d : Asymptotic u) : Prop :=
  P.defect Q ≤ d ∧ Q.defect P ≤ d

theorem len_ask_add_tr (P : Probe L I X) (Q : Probe L J Y)
    (f : ∀ i, X i →+ Y i) (h : I ≤ J) :
    (P.ask Q f).len + (P.tr Q f).len = P.len + Q.len := by
  rw [ask, tr, len_mk, len_mk]
  rw [len_def P, len_def Q]
  exact P.rep.len_ask_add_tr Q.rep f h

theorem len_sup_add_len_inf (P Q : Probe L I X) :
    (P ⊔ Q).len + (P ⊓ Q).len = P.len + Q.len :=
  len_ask_add_tr P Q (fun _ => .id _) le_rfl

theorem defect_mk (I : Sector) (P Q : Raw L X) :
    (mk I P).defect (mk I Q) = (Q.port I).inc P (fun _ => Prod.fst) := by
  rw [defect, sup_comm, ← ask_id, ← mk_ask _ _ _ le_rfl, len_mk, len_mk,
    Raw.len_ask, add_sub_cancel_left]
  rfl

end Probe

theorem Ctx.inc_le_defect {P Q : Raw L X} {Γ : Ctx L C} {x : ∀ i, C i → X i}
    (hx : Γ.Typed I x) (hq : Γ.Supplies Q x) :
    Γ.inc P x ≤ (Probe.mk I P).defect (Probe.mk I Q) := by
  rw [Probe.defect_mk]
  exact inc_le_port P hx hq

end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/ProbeDefect.lean -/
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

theorem defect_nonneg (P Q : Probe L I X) : 0 ≤ P.defect Q :=
  sub_nonneg.mpr (len_mono le_sup_right)

@[simp] theorem defect_eq_zero : P.defect Q = 0 ↔ P ≤ Q := by
  rw [defect, sub_eq_zero, ← sup_eq_right]
  exact ⟨fun h => (eq_of_len le_sup_right h.symm).symm, congrArg len⟩

@[simp] theorem defect_le_zero : P.defect Q ≤ 0 ↔ P ≤ Q := by
  rw [← defect_eq_zero]
  exact ⟨fun h => le_antisymm h (defect_nonneg _ _), Eq.le⟩

@[simp] theorem defect_self (P : Probe L I X) : P.defect P = 0 := by simp

theorem defect_of_ge (h : Q ≤ P) : P.defect Q = P.len - Q.len := by
  rw [defect, sup_eq_left.mpr h]

theorem defect_eq_sub_inf (P Q : Probe L I X) :
    P.defect Q = P.len - (P ⊓ Q).len := by
  rw [defect, sub_eq_sub_iff_add_eq_add, len_sup_add_len_inf]

theorem len_sub_le_defect (P Q : Probe L I X) : P.len - Q.len ≤ P.defect Q :=
  sub_le_sub_right (len_mono le_sup_left) _

theorem defect_mono {P' Q' : Probe L I X} (hp : P ≤ P') (hq : Q' ≤ Q) :
    P.defect Q ≤ P'.defect Q' := by
  calc
    _ ≤ P'.defect Q := sub_le_sub_right (len_mono (sup_le_sup_right hp _)) _
    _ ≤ P'.defect Q' := by
      rw [defect_eq_sub_inf, defect_eq_sub_inf]
      exact sub_le_sub_left (len_mono (inf_le_inf_left _ hq)) _

theorem defect_sup_right (P Q R : Probe L I X) :
    (P ⊔ R).defect (Q ⊔ R) ≤ P.defect Q := by
  convert defect_mono (P := P) le_rfl (show Q ≤ Q ⊔ R from le_sup_left) using 1
  rw [defect, defect, sup_assoc, sup_eq_right.mpr le_sup_right]

theorem defect_inf_right (P Q R : Probe L I X) :
    (P ⊓ R).defect (Q ⊓ R) ≤ P.defect Q := by
  convert defect_mono (show P ⊓ R ≤ P from inf_le_left) (Q := Q) le_rfl using 1
  rw [defect_eq_sub_inf, defect_eq_sub_inf, inf_assoc,
    inf_eq_right.mpr inf_le_right, @inf_comm _ _ Q R, inf_assoc]

theorem cap_nonneg (h : tap a ≤ P) : 0 ≤ P.cap a :=
  sub_nonneg.mpr (len_mono h)

theorem defect_tap_right (h : tap a ≤ P) : P.defect (tap a) = P.cap a :=
  defect_of_ge h

theorem defect_triangle (P Q R : Probe L I X) :
    P.defect R ≤ P.defect Q + Q.defect R := by
  apply le_of_sub_nonpos
  rw [sub_add_eq_sub_sub_swap, sub_nonpos, defect, defect,
    sub_sub_sub_cancel_right]
  exact (len_sub_le_defect _ _).trans (defect_sup_right _ _ _)

end Probe

namespace World

theorem has_of_approx (hx : W.Typed I x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ Q : Probe L I X, W.Has Q x ∧ P.defect Q ≤ Asymptotic.const u ε) :
    W.Has P x := by
  rw [has_iff]
  refine ⟨hx, hx.1, ?_⟩
  filter_upwards [W.eventually_root_le, hx.1, hx.2] with c hc r ht
  intro D _ _ Δ f he
  refine le_antisymm (Asymptotic.le_of_forall_le_add_const fun ε hε => ?_) (Δ.inc_nonneg _ _)
  obtain ⟨Q,hq,hd⟩ := h ε hε
  have hs := ((has_iff.mp hq).2.eval hc r).ext he
  refine (Ctx.inc_le_defect (ht.ext he) hs).trans ?_
  rwa [Probe.mk_rep, Probe.mk_rep, zero_add]

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/ProbeProducts.lean -/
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

/- OAI/NumberTheory/Beal/ProbeCalculus/ProbeTap.lean -/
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

variable {b : ∀ i, Body (L.lab i) (X i)}

def naked (I : Sector) (h : Valid L b) : Ctx L X where
  A i := Env.atom I (X i)
  b := b
  sep := valid_sep h

theorem naked_iso (I : Sector) (h : Valid L b) :
    (naked I h).Iso ((ofBody h).port I) (fun _ => Equiv.prodPUnit _) where
  env := .of_forall fun _ _ _ _ =>
    ⟨fun k => k.1, fun k => ⟨k, Env.rel_refl⟩⟩
  body := .of_forall fun _ => rfl

end Raw

variable [Costs]

namespace Probe
section
variable {b : ∀ i, Body (L.lab i) (X i)}

theorem defect_mk_ofBody (I : Sector) (P : Raw L X) (h : Valid L b) :
    (mk I P).defect (ofBody L I b) = (Raw.naked I h).inc P (fun _ => id) := by
  rw [← mk_ofBody h, defect_mk]
  exact (Raw.naked_iso I h).inc P (fun _ => id)

theorem len_ofBody (I : Sector) (h : Valid L b) :
    (ofBody L I b).len = Asymptotic.mk u (fun i => (b i).cost (Env.atom I (X i))) := by
  rw [← mk_ofBody h, len_mk, Raw.len, (Raw.naked_iso I h).price,
    Raw.seed_price_ofBody, sub_zero]
  rfl

omit [Costs] in
theorem res_ofBody (h : Valid L b) (hji : J ≤ I) :
    (ofBody L I b).res J = ofBody L J b := by
  rw [← mk_ofBody h, ← mk_res _ hji, mk_ofBody]

theorem shiftSeq_ofBody (I : Sector) (h : Valid L b) (s : ι → Plane) :
    (ofBody L I b).shiftSeq s = ofBody L I (fun i => (b i).shift (s i)) := by
  rw [← mk_ofBody h, ← mk_ofBody (valid_shift h s), ← mk_shift]
  simp [Raw.ofBody, Raw.shift]

theorem ofBody_congr (I : Sector) (h : Valid L b)
    {c : ∀ i, Body (L.lab i) (X i)} (hbc : ∀ᶠ i in u, b i = c i) :
    ofBody L I b = ofBody L I c := by
  have hc : Valid L c := fun ε hε =>
    ((h _ hε).and hbc).mono fun _ hi => hi.2 ▸ hi.1
  refine ext fun W x => ?_
  rw [World.has_ofBody h, World.has_ofBody hc]
  unfold World.Free
  refine and_congr Iff.rfl (and_congr Iff.rfl (eventually_congr (.of_forall fun d => ?_)))
  constructor
  · exact fun hd => hd.congr (hbc.mono fun i hi => by rw [hi])
  · exact fun hd => hd.congr (hbc.mono fun i hi => by rw [hi])

end

abbrev tapPort (L : Series u) (I : Sector) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] (s : ι → Plane) : Ctx L X :=
  Raw.naked I (valid_tap s)

omit [Costs] in
theorem ofBody_tap (s : ι → Plane) :
    ofBody L I (fun i => Body.tap _ (s i) (id : X i → X i)) = tapSeq s :=
  (mk_ofBody (valid_tap s)).symm

theorem defect_mk_tap (I : Sector) (P : Raw L X) (s : ι → Plane) :
    (mk I P).defect (tapSeq s) = (tapPort L I X s).inc P (fun _ => id) := by
  rw [← ofBody_tap]
  exact defect_mk_ofBody _ _ _

section

variable {a b : ι → Plane}

theorem len_tapSeq (a : ι → Plane) :
    (tapSeq a : Probe L I X).len =
      Asymptotic.mk u (fun i => I.dot (a i) * Real.log (Nat.card (X i))) := by
  rw [← ofBody_tap, len_ofBody _ (valid_tap a)]
  refine congrArg (Asymptotic.mk u) (funext fun i => ?_)
  rw [Costs.drift_tap, drift_atom (L.lab i)]

theorem defect_tapSeq (a b : ι → Plane) :
    (tapSeq a : Probe L I X).defect (tapSeq b) =
      Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r (a i) - temp r (b i)) 0) * Real.log (Nat.card (X i))) := by
  rw [← mk_tap a, defect_mk_tap, Ctx.inc_tap, Ctx.price, Ctx.price, ← Asymptotic.mk_sub]
  refine congrArg (Asymptotic.mk u) (funext fun i => ?_)
  simp only [Ctx.more_A, Ctx.more_b, tapPort, Raw.naked]
  have hp := Body.taps_union (L.lab i) {a i} {b i} (id : X i → X i)
  rw [Body.taps_singleton, Body.taps_singleton, Finset.singleton_union] at hp
  rw [add_comm, ← hp, Costs.cost_atom _ _ _ (Finset.insert_nonempty ..),
    Costs.drift_tap, drift_atom (L.lab i), ← sub_mul, Sector.w_pair_sub,
    Sector.w_pair]
  simp

theorem tapSeq_mono (h : ∀ᶠ i in u, ∀ r ∈ I, temp r (a i) ≤ temp r (b i)) :
    (tapSeq a : Probe L I X) ≤ tapSeq b := by
  rw [le_iff]
  intro W x
  rw [World.has_tapSeq, World.has_tapSeq]
  exact fun k => ⟨k.1, k.2.cool_on k.1 h⟩

end

theorem len_tap (a : Plane) :
    (tap a : Probe L I X).len =
      Asymptotic.mk u (fun i => I.dot a * Real.log (Nat.card (X i))) :=
  len_tapSeq _

theorem defect_tap (a b : Plane) :
    (tap a : Probe L I X).defect (tap b) =
      Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r a - temp r b) 0) * Real.log (Nat.card (X i))) :=
  defect_tapSeq _ _

theorem tap_mono (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    (tap a : Probe L I X) ≤ tap b :=
  tapSeq_mono (.of_forall fun _ => h)

@[simp] theorem len_tap_zero : (tap 0 : Probe L I X).len = 0 := by
  simp [len_tap]
  exact map_zero (Asymptotic.mk u)

@[simp] theorem cap_zero (P : Probe L I X) : P.cap 0 = P.len := by simp [cap]

theorem exists_tapSeq_le (P : Probe L I X) :
    ∃ t : ι → ℝ, tapSeq (fun i => up (t i)) ≤ P := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  obtain ⟨t,ht⟩ := (P.port I).exists_at
  exact ⟨t, (port_inc_eq_zero (P := Raw.tap _)).mp (Ctx.supplies_tap.mpr
    (ht.map (fun _ => Prod.fst))).inc⟩

theorem exists_le_tapSeq (P : Probe L I X) :
    ∃ t : ι → ℝ, P ≤ tapSeq (fun i => up (t i)) := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  obtain ⟨t,ht⟩ := P.exists_high I
  exact ⟨t, (mk_le_mk (Q := Raw.tap _)).mpr
    (fun _ _ _ _ _ hx hs => ht hx (Ctx.supplies_tap.mp hs))⟩

end Probe

namespace World

omit [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]

theorem assigns_shiftSeq_iff (hx : W.Assigns A x) :
    (W.shiftSeq s).Assigns A x ↔ W.AtSeq (-s) x := by
  rw [assigns_shift, and_iff_right hx.loc]

theorem assigns_shift_iff (hx : W.Assigns A x) :
    (W.shift a).Assigns A x ↔ W.At (-a) x :=
  assigns_shiftSeq_iff hx

end World

end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/ProbeRestriction.lean -/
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

namespace Probe
open World
variable {P Q : Probe L I X}
@[simp] theorem res_self (P : Probe L I X) : P.res I = P :=
  mk_rep P

theorem res_res (P : Probe L I X) (h : J ≤ I) (k : K ≤ J) :
    (P.res J).res K = P.res K := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  rw [← mk_res _ h, ← mk_res _ k, ← mk_res _ (k.trans h)]

theorem res_mono (h : J ≤ I) (hle : P ≤ Q) : P.res J ≤ Q.res J := by
  rw [le_iff]
  intro W x
  rw [has_res h, has_res h]
  exact fun hx => ⟨hx.1,hx.2.mono hle⟩

theorem res_tapSeq (s : ι → Plane) (h : J ≤ I) :
    (tapSeq s : Probe L I X).res J = tapSeq s :=
  (mk_res (Raw.tap s) h).symm

theorem res_tap (a : Plane) (h : J ≤ I) :
    (tap a : Probe L I X).res J = tap a := res_tapSeq _ h

variable [Costs]

theorem defect_res_le (P Q : Probe L I X) (h : J ≤ I) :
    (P.res J).defect (Q.res J) ≤ P.defect Q := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  obtain ⟨Q,rfl⟩ := mk_surjective Q
  rw [← mk_res _ h, ← mk_res _ h, defect_mk]
  exact Ctx.inc_le_defect ((Q.typed_port J).mono (fun _ ht => ht.mono h)) (Q.supplies_port J)

theorem res_sup (P Q : Probe L I X) (h : J ≤ I) :
    (P ⊔ Q).res J = P.res J ⊔ Q.res J := by
  refine ext fun W x => ?_
  rw [has_res h, has_sup, has_sup, has_res h, has_res h]
  tauto

theorem res_shiftSeq (P : Probe L I X) (s : ι → Plane) (h : J ≤ I) :
    (P.shiftSeq s).res J = (P.res J).shiftSeq s := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  rw [← mk_shift, ← mk_res _ h, ← mk_res _ h, mk_shift]

theorem res_shift (P : Probe L I X) (a : Plane) (h : J ≤ I) :
    (P.shift a).res J = (P.res J).shift a := res_shiftSeq P _ h

theorem res_ask (P : Probe L I X) (Q : Probe L I Y) (f : ∀ i, X i →+ Y i) (h : J ≤ I) :
    (P.ask Q f).res J = (P.res J).ask (Q.res J) f := by
  refine ext fun W x => ?_
  rw [has_res h, has_ask le_rfl, has_ask le_rfl, has_res h, has_res h]
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩, h.1.send _, h.2.2⟩,
    fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩

theorem res_pull (Q : Probe L I Y) (a : Plane) (f : ∀ i, X i →+ Y i) (h : J ≤ I) :
    (Q.pull a f).res J = (Q.res J).pull a f := by
  rw [pull, res_ask _ _ _ h, res_tap _ h]
  rfl

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/ProbeShift.lean -/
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

open World

theorem eq_shiftSeq (h : ∀ (W : World L) (x : W.Val X),
    (W.shiftSeq s).Has P x ↔ W.Has Q x) :
    P = Q.shiftSeq s := by
  refine ext fun W x => ?_
  obtain ⟨W,rfl⟩ := World.shiftSeq_surjective s W
  rw [has_shiftSeq,h]

section
variable {a b : ι → Plane}

@[simp] theorem shiftSeq_zero (P : Probe L I X) : P.shiftSeq 0 = P := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  rw [← mk_shift, Raw.shift_zero]

theorem shiftSeq_shiftSeq (P : Probe L I X) (a b : ι → Plane) :
    (P.shiftSeq a).shiftSeq b = P.shiftSeq (a+b) := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  rw [← mk_shift, ← mk_shift, Raw.shift_shift, mk_shift]

theorem shiftSeq_tapSeq (a b : ι → Plane) :
    (tapSeq a : Probe L I X).shiftSeq b = tapSeq (a+b) := by
  refine (eq_shiftSeq ?_).symm
  intro W x
  rw [has_tapSeq, has_tapSeq, World.shiftSeq_typed, World.shiftSeq_atSeq, add_sub_cancel_right]

@[simp] theorem defect_shiftSeq (P Q : Probe L I X) (a : ι → Plane) :
    (P.shiftSeq a).defect (Q.shiftSeq a) = P.defect Q := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  obtain ⟨Q,rfl⟩ := mk_surjective Q
  rw [← mk_shift, ← mk_shift, defect_mk, defect_mk]
  exact (Q.port I).inc_shift ..

@[simp] theorem shiftSeq_le_shiftSeq_iff : P.shiftSeq a ≤ Q.shiftSeq a ↔ P ≤ Q := by
  rw [← defect_eq_zero, defect_shiftSeq, defect_eq_zero]

theorem shiftSeq_sup (P Q : Probe L I X) (a : ι → Plane) :
    (P ⊔ Q).shiftSeq a = P.shiftSeq a ⊔ Q.shiftSeq a := by
  refine (eq_shiftSeq ?_).symm
  intro W x
  simp only [has_sup, has_shiftSeq]

theorem shiftSeq_inf (P Q : Probe L I X) (a : ι → Plane) :
    (P ⊓ Q).shiftSeq a = P.shiftSeq a ⊓ Q.shiftSeq a := by
  refine (eq_shiftSeq ?_).symm
  intro W x
  simp only [has_inf, has_shiftSeq]

theorem defect_sub_defect (P Q : Probe L I X) :
    P.defect Q - Q.defect P = P.len - Q.len := by
  rw [defect,defect,sup_comm]
  abel

theorem len_shiftSeq (P : Probe L I X) (a : ι → Plane) :
    (P.shiftSeq a).len = P.len + (tapSeq a : Probe L I X).len := by
  rw [← zero_add a, ← shiftSeq_tapSeq, zero_add]
  rw [← sub_eq_iff_eq_add, ← defect_sub_defect,
    defect_shiftSeq, defect_shiftSeq, defect_sub_defect]
  exact sub_eq_self.mpr len_tap_zero

end

@[simp] theorem shift_zero (P : Probe L I X) : P.shift 0 = P :=
  shiftSeq_zero P

theorem shift_shift (P : Probe L I X) (a b : Plane) :
    (P.shift a).shift b = P.shift (a+b) :=
  shiftSeq_shiftSeq _ _ _

theorem shift_tap (a b : Plane) :
    (tap a : Probe L I X).shift b = tap (a+b) :=
  shiftSeq_tapSeq _ _

theorem len_shift (P : Probe L I X) (a : Plane) :
    (P.shift a).len = P.len + (tap a : Probe L I X).len :=
  len_shiftSeq _ _

@[simp] theorem defect_shift (P Q : Probe L I X) (a : Plane) :
    (P.shift a).defect (Q.shift a) = P.defect Q :=
  defect_shiftSeq _ _ _

@[simp] theorem shift_le_shift_iff : P.shift a ≤ Q.shift a ↔ P ≤ Q :=
  shiftSeq_le_shiftSeq_iff

theorem shift_sup (P Q : Probe L I X) (a : Plane) :
    (P ⊔ Q).shift a = P.shift a ⊔ Q.shift a :=
  shiftSeq_sup _ _ _

theorem shift_inf (P Q : Probe L I X) (a : Plane) :
    (P ⊓ Q).shift a = P.shift a ⊓ Q.shift a :=
  shiftSeq_inf _ _ _

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/ProbeDisplacement.lean -/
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

structure Entry (K : PriceModel) (X : Type) where
  Y : Type
  [fin : Finite Y]
  [grp : AddCommGroup Y]
  B : Env Y
  b : Body K (X × Y)

instance instNumberTheoryBealProbeCalculusProbeDisplacementEntryfin : OAI.fieldType (@Entry.fin) := @Entry.fin
instance instNumberTheoryBealProbeCalculusProbeDisplacementEntrygrp : OAI.fieldType (@Entry.grp) := @Entry.grp

def entry (P : Raw L X) (i : ι) : Entry (L.lab i) (X i) :=
  ⟨_, P.B i, P.b i⟩

def Entry.defect {K : PriceModel} {X : Type} [Finite X] [AddCommGroup X]
    (I : Sector) (P Q : Entry K X) : ℝ :=
  let A := (Env.atom I X).prod Q.B
  (Q.b.comap Prod.fst + P.b.comap (fun z : (X × Q.Y) × P.Y => (z.1.1,z.2))).cost (A.prod P.B) -
    Q.b.cost A - (P.b.comap (fun y => (0,y))).cost P.B

def defectAt (I : Sector) (P Q : Raw L X) (i : ι) : ℝ :=
  (P.entry i).defect I (Q.entry i)

end Raw
variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

theorem defect_eq_mk (I : Sector) (P Q : Raw L X) :
    (mk I P).defect (mk I Q) = Asymptotic.mk u (Raw.defectAt I P Q) := by
  rw [defect_mk, Ctx.inc, Ctx.price, Ctx.price, Ctx.price,
    ← Asymptotic.mk_sub, ← Asymptotic.mk_sub]
  rfl

theorem defect_shift_double (P : Probe L I X) (v : ι → Plane) :
    (P.shiftSeq v).defect P + (P.shiftSeq v).defect P ≤
      (P.shiftSeq (v+v)).defect P := by
  nth_rw 1 [← zero_add ((P.shiftSeq (v+v)).defect P), ← defect_self P]
  obtain ⟨P,rfl⟩ := mk_surjective P
  simp only [← mk_shift, defect_mk, Ctx.inc, Raw.seed_shift, sub_add_sub_comm]
  refine sub_le_sub (sub_le_sub ?_ le_rfl) (Ctx.price_shift_double _ _).ge
  refine Ctx.price_mid _ _ _ rfl rfl (.of_forall fun i => ?_)
  exact (Body.Slide.refl _).add ((slide_mid_shift _ _).comap _)

theorem displacement_le (P Q : Probe L I X) (s : ι → Plane) :
    (P.shiftSeq s).defect P ≤ (Q.shiftSeq s).defect Q := by
  let v (t : ι → ℝ) := fun i => t i • s i
  let F t := (P.shiftSeq (v t)).defect P - (Q.shiftSeq (v t)).defect Q
  have h₀ : F 0 = 0 := by simp [F, v, ← Pi.zero_def]
  suffices F 1 ≤ F 0 by simpa [h₀, F, v, ← Pi.zero_def, sub_nonpos] using this
  refine ray_bound ?_ ?_ ?_ zero_le_one
  · unfold F
    obtain ⟨P,rfl⟩ := mk_surjective P
    obtain ⟨Q,rfl⟩ := mk_surjective Q
    refine ⟨fun i r => Raw.defectAt I (P.shift (v (fun _ => r))) P i -
                       Raw.defectAt I (Q.shift (v (fun _ => r))) Q i, fun t => ?_⟩
    rw [← mk_shift, ← mk_shift, defect_eq_mk, defect_eq_mk, ← Asymptotic.mk_sub]
    apply congrArg (Asymptotic.mk u)
    funext i
    dsimp only [Raw.defectAt, Raw.entry, Raw.shift]
  · intro t _
    rw [h₀, zero_add]
    have hv : v (t+t) = v t + v t := funext fun _ => add_smul ..
    unfold F
    rw [sub_add_sub_comm,hv]
    refine sub_le_sub (defect_shift_double _ _)
      ((defect_triangle _ (Q.shiftSeq (v t)) _).trans ?_)
    rw [← shiftSeq_shiftSeq, defect_shiftSeq]
  · refine ⟨P.defect Q + Q.defect P, .of_forall fun t => ?_⟩
    unfold F
    rw [sub_le_iff_le_add, add_right_comm, add_assoc]
    refine (defect_triangle _ (Q.shiftSeq (v t)) _).trans
      (add_le_add (defect_shiftSeq ..).le (defect_triangle _ _ _))

theorem defect_shiftSeq_eq (P : Probe L I X) (a b : ι → Plane) :
    (P.shiftSeq a).defect (P.shiftSeq b) =
      (tapSeq a : Probe L I X).defect (tapSeq b) := by
  let Q := P.shiftSeq b
  have h : (Q.shiftSeq (a-b)).defect Q =
      ((tapSeq b).shiftSeq (a-b) : Probe L I X).defect (tapSeq b) :=
    le_antisymm (displacement_le _ _ _) (displacement_le _ _ _)
  unfold Q at h
  rwa [shiftSeq_shiftSeq, shiftSeq_tapSeq, add_sub_cancel] at h

section
variable {a b : ι → Plane}

theorem defect_shiftSeq_le (P : Probe L I X) (a b : ι → Plane) :
    (P.shiftSeq a).defect (P.shiftSeq b) ≤
      (tapSeq a : Probe L I X).defect (tapSeq b) :=
  (defect_shiftSeq_eq ..).le

theorem shiftSeq_mono (P : Probe L I X) (h : ∀ᶠ i in u, ∀ r ∈ I, temp r (a i) ≤ temp r (b i)) :
    P.shiftSeq a ≤ P.shiftSeq b := by
  rw [← defect_eq_zero, defect_shiftSeq_eq, defect_eq_zero]
  exact tapSeq_mono h

end

theorem defect_shift_le (P : Probe L I X) (a b : Plane) :
    (P.shift a).defect (P.shift b) ≤
      (tap a : Probe L I X).defect (tap b) :=
  defect_shiftSeq_le _ _ _

theorem shift_mono (P : Probe L I X) (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    P.shift a ≤ P.shift b :=
  P.shiftSeq_mono (.of_forall fun _ => h)

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/ProbePull.lean -/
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

open World

variable (f : ∀ i, X i →+ Y i) (F G : Probe L I Y)

theorem tap_le_pull (a : Plane) : tap a ≤ F.pull a f :=
  le_iff.mpr fun _ _ h => (has_pull.mp h).1

theorem pull_tap (a : Plane) : (tap a : Probe L I Y).pull a f = tap a := by
  refine le_antisymm ?_ (tap_le_pull f _ a)
  rw [le_iff]
  intro W x hx
  obtain ⟨ht,ha⟩ := has_tap.mp hx
  exact has_pull.mpr ⟨hx, has_tap.mpr ⟨ht.map _, ha.map _⟩⟩

theorem pull_sup (a : Plane) :
    (F ⊔ G).pull a f = F.pull a f ⊔ G.pull a f := by
  refine ext fun _ _ => ?_
  rw [has_pull,has_sup,has_sup,has_pull,has_pull]
  rw [and_and_and_comm, and_self]

theorem pull_mono {F G : Probe L I Y} (h : F ≤ G) :
    F.pull a f ≤ G.pull a f := by
  rw [← sup_eq_right, ← pull_sup, sup_eq_right.mpr h]

theorem shift_pull (a b : Plane) :
    (F.pull a f).shift b = (F.shift b).pull (a+b) f := by
  refine (eq_shiftSeq ?_).symm
  intro W x
  change (W.shift b).Has _ _ ↔ _
  rw [has_pull, ← shift_tap, has_shift, has_shift, has_pull]

theorem pull_raise (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    F.pull b f = F.pull a f ⊔ tap b := by
  refine ext fun _ _ => ?_
  rw [has_pull,has_sup,has_pull]
  exact ⟨fun k => ⟨⟨k.1.mono (tap_mono h),k.2⟩,k.1⟩, fun k => ⟨k.2,k.1.2⟩⟩

theorem has_pull_send :
    W.Has (F.pull a f) x ↔
      W.Has (tap a : Probe L I X) x ∧ W.Has F (W.send f x) :=
  has_pull

theorem has_transfer_send :
    W.Has (F.transfer f P) y ↔
      ∃ x, W.Has P x ∧ W.Has F (y - W.send f x) :=
  has_transfer

theorem transfer_le (P : Probe L I X) : F.transfer f P ≤ F := by
  rw [le_iff]
  intro W x hx
  rw [has_transfer_send]
  exact ⟨0, has_zero, by simpa⟩

theorem len_transfer (h : tap a ≤ P) :
    (F.transfer f P).len = F.len - (F.pull a f).defect P := by
  have hsup : F.pull a f ⊔ P = P.ask F f := by
    refine ext fun W x => ?_
    rw [has_sup, has_pull_send, has_ask le_rfl]
    exact ⟨fun k => ⟨k.2,k.1.2⟩, fun k => ⟨⟨k.1.mono h,k.2⟩,k.1⟩⟩
  rw [transfer, defect, hsup, sub_sub_eq_add_sub, eq_sub_iff_add_eq]
  rw [add_comm, len_ask_add_tr _ _ _ le_rfl, add_comm]

theorem pull_transfer (h : tap a ≤ P) :
    (F.transfer f P).pull a f = P ⊓ F.pull a f := by
  refine ext fun W x => ?_
  rw [has_pull_send, has_transfer_send, has_inf]
  constructor
  · rintro ⟨hx,z,hz,hf⟩
    refine ⟨z,hz,?_⟩
    rw [has_pull_send, map_sub]
    exact ⟨hx.sub (hz.mono h),hf⟩
  · rintro ⟨z,hz,hg⟩
    rw [has_pull_send,map_sub] at hg
    exact ⟨by simpa using hg.1.add (hz.mono h), z, hz, hg.2⟩

theorem le_transfer_iff (h : tap a ≤ P) :
    G ≤ F.transfer f P ↔ G ≤ F ∧ G.pull a f ≤ P := by
  constructor
  · intro k
    refine ⟨k.trans (transfer_le f F P), (pull_mono f k).trans ?_⟩
    rw [pull_transfer f F h]
    exact inf_le_left
  · rintro ⟨h₁,h₂⟩
    rw [le_iff]
    intro W y
    rw [has_transfer_send]
    rintro ⟨x,hx,hy⟩
    have k := hx.mono h₂
    rw [has_pull_send] at k
    simpa using (hy.mono h₁).add k.2

theorem exists_pull_interval (h : F ≤ G)
    (hp : F.pull a f ≤ P) (hq : P ≤ G.pull a f) :
    ∃ H : Probe L I Y, F ≤ H ∧ H ≤ G ∧ H.pull a f = P := by
  have ht := (tap_le_pull f F a).trans hp
  exact ⟨G.transfer f P, (le_transfer_iff f G F ht).mpr ⟨h,hp⟩,
    transfer_le f G P, by rw [pull_transfer f G ht, inf_eq_left.mpr hq]⟩

theorem defect_pull_le (a : Plane) :
    (F.pull a f).defect (G.pull a f) ≤ F.defect G := by
  have ht := tap_le_pull f G a
  have k := len_mono ((le_transfer_iff f F (F ⊓ G) ht).mpr
    ⟨inf_le_left,pull_mono f inf_le_right⟩)
  rw [len_transfer f F ht, le_sub_comm] at k
  rw [defect_eq_sub_inf F G]
  exact k

theorem cap_pull_le (h : tap a ≤ F) : (F.pull a f).cap a ≤ F.cap a := by
  rw [← defect_tap_right (tap_le_pull f F a), ← defect_tap_right h, ← pull_tap (Y := Y) f a]
  exact defect_pull_le _ _ _ _

theorem cap_pull_of_surjective (h : tap a ≤ F)
    (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    (F.pull a f).cap a = F.cap a := by
  have e : F.transfer f (tap a) = tap a := by
    refine le_antisymm ?_ ((le_transfer_iff f F _ le_rfl).mpr ⟨h,(pull_tap f a).le⟩)
    rw [le_iff]
    intro W y hy
    rw [has_transfer]
    let g := fun i => Function.invFun (f i)
    obtain ⟨ht,ha⟩ := has_tap.mp hy
    refine ⟨_, has_tap.mpr ⟨ht.map g,ha.map g⟩, has_zero.congr ?_⟩
    filter_upwards [hf] with i hi
    funext w
    rw [Function.rightInverse_invFun hi, sub_self]
    rfl
  have k := len_transfer f F (a := a) le_rfl
  rw [e, defect_tap_right (tap_le_pull f F a)] at k
  change _ = F.len - (tap a : Probe L I Y).len
  rw [k, sub_sub_cancel]

theorem defect_pull_interval
    (h : (G.pull a f).len - (F.pull a f).len = G.len - F.len)
    {U V : Probe L I Y} (hu₀ : F ≤ U) (hu₁ : U ≤ G) (hv₀ : F ≤ V) (hv₁ : V ≤ G) :
    (U.pull a f).defect (V.pull a f) = U.defect V := by
  let d (T : Probe L I Y) := (T.pull a f).len - T.len
  have hd : Antitone d := by
    intro R S hrs
    have k := defect_pull_le f S R a
    rw [defect_of_ge (pull_mono f hrs), defect_of_ge hrs] at k
    rw [← sub_nonpos, sub_sub_sub_comm] at k
    exact sub_nonpos.mp k
  have e (R S : Probe L I Y) :
      (S.pull a f).len - (R.pull a f).len = S.len - R.len ↔ d S = d R := by
    unfold d
    rw [sub_eq_sub_iff_add_eq_add, sub_eq_sub_iff_add_eq_add, add_comm S.len]
  have ec {T} (h₀ : F ≤ T) (h₁ : T ≤ G) : d T = d F :=
    le_antisymm (hd h₀) (((e F G).mp h).ge.trans (hd h₁))
  rw [defect, ← pull_sup, defect]
  exact (e ..).mpr ((ec (hu₀.trans le_sup_left) (sup_le hu₁ hv₁)).trans (ec hv₀ hv₁).symm)

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/ProbeComplete.lean -/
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
