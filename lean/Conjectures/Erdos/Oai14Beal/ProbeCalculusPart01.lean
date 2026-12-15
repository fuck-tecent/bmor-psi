import Conjectures.Erdos.Oai14Beal.BosePart01
import Conjectures.Erdos.Oai14Beal.ConePart01
import Conjectures.Erdos.Oai14Beal.ConePart02
import Conjectures.Erdos.Oai14Beal.DegreePart02
import Conjectures.Erdos.Oai14Beal.Projection

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/ProbeCalculus/Series.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι}

structure Series (u : Ultrafilter ι) where
  lab : ι → PriceModel

end OAI.NumberTheory.Beal.ProbeCalculus

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/Validity.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι}

structure Good {K : PriceModel} {X : Type} [Finite X] [AddCommGroup X]
    (b : Body K X) (ε : ℝ) : Prop where
  sep : b.Sep
  taps : ∃ s, b ≤ Body.taps K s id
  neg : (b.comap (fun x => -x)).FrameLE b ε
  shear :
    (b.comap Prod.fst + b.comap (fun p : X × X => p.1 + p.2)).FrameLE
      (b.comap Prod.fst + b.comap Prod.snd) ε

def Valid (L : Series u) {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (b : ∀ i, Body (L.lab i) (X i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, Good (b i) ε

end OAI.NumberTheory.Beal.ProbeCalculus

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/SeriesProducts.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter

variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ}

abbrev Series.pack (L : ι → Series v) : Series (tensor u v) :=
  ⟨fun z => (L z.1).lab z.2⟩

variable {L : ι → Series v}
variable {X : ι → κ → Type}

theorem valid_pack {u : Ultrafilter ι}
    [∀ i j, Finite (X i j)] [∀ i j, AddCommGroup (X i j)]
    {b : ∀ i j, Body ((L i).lab j) (X i j)}
    (h : ∀ᶠ i in u, Valid (L i) (b i)) :
    Valid (Series.pack u L) (fun z => b z.1 z.2) := by
  intro ε hε
  exact (h.mono fun _ hi => hi ε hε : ∀ᶠ i in u, ∀ᶠ j in v, Good (b i j) ε)

end OAI.NumberTheory.Beal.ProbeCalculus

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/RawProbes.lean -/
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

structure Ctx (L : Series u) (C : ι → Type)
    [∀ i, Finite (C i)] [∀ i, Nonempty (C i)] where
  A : ∀ i, Env (C i)
  b : ∀ i, Body (L.lab i) (C i)
  sep : ∀ᶠ i in u, (b i).Sep

namespace Ctx

theorem ext {Γ Δ : Ctx L C} (ha : Γ.A = Δ.A) (hb : Γ.b = Δ.b) : Γ = Δ := by
  cases Γ; cases Δ; simp_all

def price (Γ : Ctx L C) : Asymptotic u :=
  Asymptotic.mk u fun i => (Γ.b i).cost (Γ.A i)

def prod (Γ : Ctx L C) (Δ : Ctx L D) : Ctx L (fun i => C i × D i) where
  A i := (Γ.A i).prod (Δ.A i)
  b i := (Γ.b i).comap Prod.fst + (Δ.b i).comap Prod.snd
  sep := by
    filter_upwards [Γ.sep, Δ.sep] with i hg hd using hg.prod hd

@[simp] theorem prod_A (Γ : Ctx L C) (Δ : Ctx L D) (i : ι) :
    (prod Γ Δ).A i = (Γ.A i).prod (Δ.A i) := rfl

@[simp] theorem prod_b (Γ : Ctx L C) (Δ : Ctx L D) (i : ι) :
    (prod Γ Δ).b i = (Γ.b i).comap Prod.fst + (Δ.b i).comap Prod.snd := rfl

def more (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) : Ctx L C where
  A := Γ.A
  b i := Γ.b i + b i
  sep := Γ.sep.mono fun _ h => h.add_right _

@[simp] theorem more_A (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) (i : ι) :
    (more Γ b).A i = Γ.A i := rfl

@[simp] theorem more_b (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) (i : ι) :
    (more Γ b).b i = Γ.b i + b i := rfl

def shift (Γ : Ctx L C) (s : ι → Plane) : Ctx L C where
  A := Γ.A
  b i := (Γ.b i).shift (s i)
  sep := Γ.sep.mono fun _ h => h.shift _

@[simp] theorem shift_A (Γ : Ctx L C) (s : ι → Plane) (i : ι) :
    (shift Γ s).A i = Γ.A i := rfl

@[simp] theorem shift_b (Γ : Ctx L C) (s : ι → Plane) (i : ι) :
    (shift Γ s).b i = (Γ.b i).shift (s i) := rfl

def Typed (Γ : Ctx L C) (I : Sector) (x : ∀ i, C i → X i) : Prop :=
  ∀ᶠ i in u, (Γ.A i).Typed I (x i)

def Local (Γ : Ctx L C) (A : ∀ i, Env (X i)) (x : ∀ i, C i → X i) : Prop :=
  ∀ᶠ i in u, (Γ.A i).Local (A i) (x i)

structure Ext (Γ : Ctx L C) (Δ : Ctx L D) (f : ∀ i, D i → C i) : Prop where
  local' : Δ.Local Γ.A f
  more : ∀ᶠ i in u, ∃ b', Δ.b i = (Γ.b i).comap (f i) + b'

structure Iso (Γ : Ctx L C) (Δ : Ctx L D) (e : ∀ i, D i ≃ C i) : Prop where
  env : ∀ᶠ i in u, (Δ.A i).IsIso (Γ.A i) (e i)
  body : ∀ᶠ i in u, Δ.b i = (Γ.b i).comap (e i)

def Free (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Δ : Ctx L D⦄ ⦃f : ∀ i, D i → C i⦄, Γ.Ext Δ f →
    (Δ.more (fun i => (b i).comap (f i))).price = Δ.price

def At (Γ : Ctx L C) (s : ι → Plane) (x : ∀ i, C i → X i) : Prop :=
  Γ.Free (fun i => Body.tap (L.lab i) (s i) (x i))

def Assigns (Γ : Ctx L C) (A : ∀ i, Env (X i)) (x : ∀ i, C i → X i) : Prop :=
  Γ.Local A x ∧ Γ.At 0 x

end Ctx

structure AdditiveEnv {X : Type} [AddCommGroup X] (A : Env X) : Prop where
  add : ∀ ⦃I x x' y y'⦄, A.rel I x x' → A.rel I y y' → A.rel I (x + y) (x' + y')
  neg : ∀ ⦃I x x'⦄, A.rel I x x' → A.rel I (-x) (-x')

structure Raw (L : Series u) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] where
  Y : ι → Type
  [fin : ∀ i, Finite (Y i)]
  [grp : ∀ i, AddCommGroup (Y i)]
  B : ∀ i, Env (Y i)
  addB : ∀ i, AdditiveEnv (B i)
  b : ∀ i, Body (L.lab i) (X i × Y i)
  valid : Valid L b

instance instNumberTheoryBealProbeCalculusRawProbesRawfin : OAI.fieldType (@Raw.fin) := @Raw.fin
instance instNumberTheoryBealProbeCalculusRawProbesRawgrp : OAI.fieldType (@Raw.grp) := @Raw.grp

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]

theorem valid_sep {b : ∀ i, Body (L.lab i) (X i)}
    (h : Valid L b) : ∀ᶠ i in u, (b i).Sep :=
  (h _ one_pos).mono fun _ g => g.sep

theorem Raw.sep (P : Raw L X) : ∀ᶠ i in u, (P.b i).Sep :=
  valid_sep P.valid

def Raw.seed (P : Raw L X) : Ctx L P.Y where
  A := P.B
  b i := (P.b i).comap fun y => (0, y)
  sep := P.sep.mono fun _ h => h.comap (fun _ _ e => congrArg Prod.snd e)

@[simp] theorem Raw.seed_A (P : Raw L X) (i : ι) :
    (Raw.seed P).A i = P.B i := rfl

@[simp] theorem Raw.seed_b (P : Raw L X) (i : ι) :
    (Raw.seed P).b i = (P.b i).comap fun y => (0, y) := rfl

namespace Ctx

def att (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) :
    Ctx L (fun i => C i × P.Y i) where
  A i := (Γ.A i).prod (P.B i)
  b i := (Γ.b i).comap Prod.fst + (P.b i).comap (fun p => (x i p.1, p.2))
  sep := by
    filter_upwards [Γ.sep, P.sep] with i hg hp
    have h : ((P.b i).comap (fun p => (x i p.1, p.2))).Encodes Prod.snd :=
      (hp.encodes_comap _).mono fun _ _ e => (Prod.mk.inj e).2
    exact ((hg.encodes_comap _).add_right _).pair (h.add_left _)

@[simp] theorem att_A (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) (i : ι) :
    (att Γ P x).A i = (Γ.A i).prod (P.B i) := rfl

@[simp] theorem att_b (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) (i : ι) :
    (att Γ P x).b i = (Γ.b i).comap Prod.fst + (P.b i).comap (fun p => (x i p.1, p.2)) := rfl

def inc (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) : Asymptotic u :=
  (Γ.att P x).price - Γ.price - P.seed.price

def Supplies (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Δ : Ctx L D⦄ ⦃f : ∀ i, D i → C i⦄, Γ.Ext Δ f →
    Δ.inc P (fun i d => x i (f i d)) = 0

def Occurs (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) : Prop :=
  ∃ y : ∀ i, C i → P.Y i, Γ.Local P.B y ∧
    Γ.Free (fun i => (P.b i).comap fun c => (x i c, y i c))

end Ctx

namespace Raw

variable {κ : Type} {v : Ultrafilter κ}

abbrev pack (u : Ultrafilter ι) {L : ι → Series v} {X : ι → κ → Type}
    [∀ i j, Finite (X i j)] [∀ i j, AddCommGroup (X i j)]
    (P : ∀ i, Raw (L i) (X i)) :
    Raw (Series.pack u L) (fun z => X z.1 z.2) where
  Y z := (P z.1).Y z.2
  B z := (P z.1).B z.2
  addB z := (P z.1).addB z.2
  b z := (P z.1).b z.2
  valid := valid_pack (Eventually.of_forall fun i => (P i).valid)

end Raw

end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/Context.lean -/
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

namespace Ctx

theorem ext_refl (Γ : Ctx L C) : Γ.Ext Γ (fun _ => id) :=
  ⟨Eventually.of_forall fun _ => Env.local_id,
    Eventually.of_forall fun _ => ⟨0, by simp⟩⟩

theorem Ext.trans (h : Γ.Ext Δ f) {g : ∀ i, E i → D i} (k : Δ.Ext Θ g) :
    Γ.Ext Θ (fun i c => f i (g i c)) where
  local' := by
    filter_upwards [h.local', k.local'] with i hi ki using hi.comp ki
  more := by
    filter_upwards [h.more, k.more] with i hi ki
    obtain ⟨b,hb⟩ := hi
    obtain ⟨c,hc⟩ := ki
    exact ⟨b.comap (g i) + c, by rw [hc, hb, Body.comap_add, Body.comap_comap, add_assoc]; rfl⟩

theorem Ext.congr (h : Γ.Ext Δ f) {f' : ∀ i, D i → C i}
    (k : ∀ᶠ i in u, f i = f' i) : Γ.Ext Δ f' where
  local' := by
    filter_upwards [h.local', k] with i hi ki using ki ▸ hi
  more := by
    filter_upwards [h.more, k] with i hi ki using ki ▸ hi

theorem iso_refl (Γ : Ctx L C) : Γ.Iso Γ (fun i => Equiv.refl (C i)) :=
  ⟨Eventually.of_forall fun _ _ _ _ => Iff.rfl, Eventually.of_forall fun _ => by simp⟩

theorem Iso.trans (h : Γ.Iso Δ e) {d : ∀ i, E i ≃ D i} (k : Δ.Iso Θ d) :
    Γ.Iso Θ (fun i => (d i).trans (e i)) where
  env := by
    filter_upwards [k.env, h.env] with i ki hi using ki.trans hi
  body := by
    filter_upwards [k.body, h.body] with i ki hi
    rw [ki, hi, Body.comap_comap]; rfl

theorem Iso.symm (h : Γ.Iso Δ e) : Δ.Iso Γ (fun i => (e i).symm) where
  env := h.env.mono fun _ hi => hi.symm
  body := by
    filter_upwards [h.body] with i hi
    simp [hi]

theorem Iso.ext (h : Γ.Iso Δ e) : Γ.Ext Δ (fun i => e i) :=
  ⟨h.env.mono fun _ hi => hi.local,
    h.body.mono fun _ hi => ⟨0, by rw [add_zero]; exact hi⟩⟩

theorem prod_ext_left (Γ : Ctx L C) (Δ : Ctx L D) :
    Γ.Ext (Γ.prod Δ) (fun _ => Prod.fst) :=
  ⟨Eventually.of_forall fun _ => Env.local_fst, Eventually.of_forall fun _ => ⟨_, rfl⟩⟩

theorem prod_ext_right (Γ : Ctx L C) (Δ : Ctx L D) :
    Δ.Ext (Γ.prod Δ) (fun _ => Prod.snd) :=
  ⟨Eventually.of_forall fun _ => Env.local_snd,
    Eventually.of_forall fun _ => ⟨_, (add_comm _ _)⟩⟩

theorem iso_swap (Γ : Ctx L C) (Δ : Ctx L D) :
    (Γ.prod Δ).Iso (Δ.prod Γ) (fun _ => Equiv.prodComm ..) where
  env := Eventually.of_forall fun _ _ _ _ => and_comm
  body := Eventually.of_forall fun _ => by
    simp only [prod_b, Body.comap_add, Body.comap_comap]
    exact add_comm ..

theorem more_ext (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) :
    Γ.Ext (Γ.more b) (fun _ => id) :=
  ⟨Eventually.of_forall fun _ => Env.local_id,
    Eventually.of_forall fun i => ⟨b i, by simp⟩⟩

@[simp] theorem shift_zero (Γ : Ctx L C) : Γ.shift 0 = Γ :=
  Ctx.ext rfl (funext fun _ => by simp)

theorem shift_shift (Γ : Ctx L C) (s t : ι → Plane) :
    (Γ.shift s).shift t = Γ.shift (s+t) :=
  Ctx.ext rfl (funext fun _ => by simp)

theorem shift_prod (Γ : Ctx L C) (Δ : Ctx L D) (s : ι → Plane) :
    (Γ.prod Δ).shift s = (Γ.shift s).prod (Δ.shift s) :=
  Ctx.ext rfl (funext fun _ => by simp)

theorem Ext.shift (h : Γ.Ext Δ f) (s : ι → Plane) :
    (Γ.shift s).Ext (Δ.shift s) f where
  local' := h.local'
  more := by
    filter_upwards [h.more] with i hi
    obtain ⟨b,hb⟩ := hi
    exact ⟨b.shift (s i), by simp [hb]⟩

theorem Iso.shift (h : Γ.Iso Δ e) (s : ι → Plane) :
    (Γ.shift s).Iso (Δ.shift s) e where
  env := h.env
  body := h.body.mono fun _ hi => by simp [hi]

theorem Typed.ext (h : Γ.Typed I x) (k : Γ.Ext Δ f) :
    Δ.Typed I (fun i d => x i (f i d)) := by
  filter_upwards [h, k.local'] with i hi ki using hi.comp ki

theorem Local.ext (h : Γ.Local A x) (k : Γ.Ext Δ f) :
    Δ.Local A (fun i d => x i (f i d)) := by
  filter_upwards [h, k.local'] with i hi ki using hi.comp ki

theorem Local.congr (h : Γ.Local A x) (k : ∀ᶠ i in u, x i = x' i) : Γ.Local A x' := by
  filter_upwards [h, k] with i hi ki using ki ▸ hi

theorem local_const (Γ : Ctx L C) (A : ∀ i, Env (X i)) (x : ∀ i, X i) :
    Γ.Local A (fun i _ => x i) :=
  Eventually.of_forall fun _ _ _ _ _ => Env.rel_refl

variable [Costs]

theorem price_iso_of_eventually
    (h : ∀ᶠ i in u, ∃ e : D i ≃ C i, (Δ.A i).IsIso (Γ.A i) e ∧
      Δ.b i = (Γ.b i).comap e) :
    Δ.price = Γ.price := by
  apply Asymptotic.mk_congr
  filter_upwards [h, Γ.sep] with i hi hs
  obtain ⟨e,hA,hb⟩ := hi
  rw [hb]
  exact Costs.cost_iso hA hs

theorem Iso.price (h : Γ.Iso Δ e) : Δ.price = Γ.price := by
  apply price_iso_of_eventually
  filter_upwards [h.env, h.body] with i hi hb using ⟨_,hi,hb⟩

theorem price_prod (Γ : Ctx L C) (Δ : Ctx L D) :
    (Γ.prod Δ).price = Γ.price + Δ.price := by
  unfold price
  rw [← Asymptotic.mk_add]
  apply Asymptotic.mk_congr
  filter_upwards [Γ.sep, Δ.sep] with i hg hd using Costs.cost_prod _ _ hg hd

theorem price_shift (Γ : Ctx L C) (s : ι → Plane) :
    (Γ.shift s).price = Γ.price + Asymptotic.mk u (fun i => (Γ.A i).drift (s i)) := by
  unfold price
  rw [← Asymptotic.mk_add]
  exact Asymptotic.mk_congr (Γ.sep.mono fun _ h => Costs.cost_shift _ h _)

end Ctx

section

variable [Costs]
  (K : PriceModel)
  {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

include K

theorem drift_prod (A : Env X) (B : Env Y) (a : Plane) :
    (A.prod B).drift a = A.drift a + B.drift a := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  obtain ⟨S,rfl⟩ := B.rows_exists
  rw [← Rows.env_prod, Costs.drift K, Costs.drift K, Costs.drift K]
  exact Fintype.sum_sum_type (fun x : R.ι ⊕ S.ι => (Sum.elim R.tag S.tag x).dot a *
    Real.log (Nat.card (Sum.elim R.α S.α x)))

theorem drift_atom (I : Sector) (a : Plane) :
    (Env.atom I X).drift a = I.dot a * Real.log (Nat.card X) := by
  rw [← Rows.env_atom, Costs.drift K]
  simp [Rows.drift, Rows.atom]
  convert one_mul _ using 2
  exact_mod_cast Fintype.card_unique (α := Unit)

end
end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/Frames.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y : ι → Type}
variable {b c d b' c' : ∀ i, Body (L.lab i) (X i)}

def FLE (L : Series u) (b c : ∀ i, Body (L.lab i) (X i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, (b i).FrameLE (c i) ε

theorem fle_eq (h : ∀ᶠ i in u, b i = c i) : FLE L b c := by
  intro ε hε
  filter_upwards [h] with i hi
  rw [hi]
  exact fun _ _ _ _ _ _ => le_add_of_nonneg_right hε.le

theorem FLE.trans (h : FLE L b c) (k : FLE L c d) : FLE L b d := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with i hi ki
  simpa only [add_halves] using hi.trans ki

theorem FLE.add (h : FLE L b c) (k : FLE L b' c') :
    FLE L (fun i => b i + b' i) (fun i => c i + c' i) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with i hi ki
  simpa only [add_halves] using hi.add ki

theorem FLE.comap (h : FLE L b c) (f : ∀ i, Y i → X i) :
    FLE L (fun i => (b i).comap (f i)) (fun i => (c i).comap (f i)) :=
  fun ε hε => (h ε hε).mono fun _ hi => hi.comap _

theorem FLE.add_right (h : FLE L b c) (d : ∀ i, Body (L.lab i) (X i)) :
    FLE L (fun i => b i + d i) (fun i => c i + d i) :=
  h.add (fle_eq (Eventually.of_forall fun _ => rfl))

theorem FLE.add_left (h : FLE L b c) (d : ∀ i, Body (L.lab i) (X i)) :
    FLE L (fun i => d i + b i) (fun i => d i + c i) :=
  (fle_eq (Eventually.of_forall fun _ => rfl)).add h

theorem FLE.shift [Costs] (h : FLE L b c) (s : ι → Plane) :
    FLE L (fun i => (b i).shift (s i)) (fun i => (c i).shift (s i)) :=
  fun ε hε => (h ε hε).mono fun _ hi => hi.shift _

theorem Ctx.price_le_of_fle [Costs]
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {Γ Δ : Ctx L X}
    (he : Γ.A = Δ.A) (h : FLE L Γ.b Δ.b) :
    Γ.price ≤ Δ.price := by
  apply Asymptotic.mk_le.mpr
  intro ε hε
  filter_upwards [h ε hε, Γ.sep, Δ.sep] with i hi hg hd
  rw [he]
  exact hi.cost _ hg hd

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]

structure Weak (L : Series u) (b : ∀ i, Body (L.lab i) (X i)) : Prop where
  taps : ∀ᶠ i in u, ∃ s, b i ≤ Body.taps (L.lab i) s id
  neg : FLE L (fun i => (b i).comap (fun x => -x)) b
  shear :
    FLE L (fun i => (b i).comap Prod.fst + (b i).comap (fun p => p.1 + p.2))
      (fun i => (b i).comap Prod.fst + (b i).comap Prod.snd)

theorem weak (h : Valid L b) : Weak L b where
  taps := (h 1 one_pos).mono fun _ hi => hi.taps
  neg ε hε := (h ε hε).mono fun _ hi => hi.neg
  shear ε hε := (h ε hε).mono fun _ hi => hi.shear

theorem Weak.valid (h : Weak L b) (hs : ∀ᶠ i in u, (b i).Sep) : Valid L b := by
  intro ε hε
  filter_upwards [hs, h.taps, h.neg ε hε, h.shear ε hε] with i hs ht hn he
  exact ⟨hs,ht,hn,he⟩

theorem Weak.neg_fst (h : Weak L b) (x : ∀ i, Y i → X i) :
    FLE L (fun i => (b i).comap (fun c => -x i c)) (fun i => (b i).comap (x i)) := by
  simpa only [Body.comap_comap, Function.comp_def] using h.neg.comap x

theorem Weak.neg_snd (h : Weak L b) (x : ∀ i, Y i → X i) :
    FLE L (fun i => (b i).comap (x i)) (fun i => (b i).comap (fun c => -x i c)) := by
  simpa only [neg_neg] using h.neg_fst (fun i c => -x i c)

theorem Weak.shear_fst (h : Weak L b) (x y : ∀ i, Y i → X i) :
    FLE L (fun i => (b i).comap (x i) + (b i).comap (fun c => x i c + y i c))
      (fun i => (b i).comap (x i) + (b i).comap (y i)) := by
  simpa only [Body.comap_add, Body.comap_comap, Function.comp_def] using
    h.shear.comap (fun i c => (x i c, y i c))

theorem Weak.shear_snd (h : Weak L b) (x y : ∀ i, Y i → X i) :
    FLE L (fun i => (b i).comap (x i) + (b i).comap (y i))
      (fun i => (b i).comap (x i) + (b i).comap (fun c => x i c + y i c)) := by
  have k := h.shear_fst (fun i c => -x i c) (fun i c => x i c + y i c)
  simp only [neg_add_cancel_left] at k
  exact ((h.neg_snd x).add_right _).trans (k.trans ((h.neg_fst x).add_right _))

theorem taps_const {K : PriceModel} {X Y : Type} [Finite X]
    (s : Finset Plane) (y : Y) :
    Body.taps K s (fun _ : X => y) = 0 := by
  unfold Body.taps
  rw [← Body.view_bot]
  exact congrArg _ (OAI.NumberTheory.ExtendedRiemannHypothesis.View.ext fun _ _ _ => by simp)

theorem Weak.const (h : Weak L b) [∀ i, Finite (Y i)] (x : ∀ i, X i) :
    ∀ᶠ i in u, (b i).comap (fun _ : Y i => x i) = 0 := by
  filter_upwards [h.taps] with i hi
  obtain ⟨s,hs⟩ := hi
  refine le_antisymm ((Body.comap_mono hs _).trans ?_) (Body.nonneg _)
  rw [Body.comap_taps, Function.id_comp, taps_const]

theorem Weak.idem (h : Weak L b) : FLE L (fun i => b i + b i) b := by
  have k := h.shear_fst (fun _ => id) (fun _ _ => 0)
  simp only [add_zero, Body.comap_id] at k
  refine k.trans (fle_eq ?_)
  filter_upwards [h.const (Y := X) (fun _ => 0)] with i hi
  rw [hi, add_zero]

theorem Weak.comap (h : Weak L b) [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {f : ∀ i, Y i → X i} (hf : ∀ i x y, f i (x+y) = f i x + f i y) :
    Weak L (fun i => (b i).comap (f i)) where
  taps := by
    filter_upwards [h.taps] with i hi
    obtain ⟨s,hs⟩ := hi
    refine ⟨s, (Body.comap_mono hs _).trans ?_⟩
    rw [Body.comap_taps]
    exact Body.taps_mono _ (by rfl) (fun x y (e : x = y) => by rw [e])
  neg := by
    have neg (i) (y) : f i (-y) = - f i y := by
      have hz : f i 0 = 0 := by simpa using (hf i 0 0).symm
      exact eq_neg_of_add_eq_zero_left (by rw [← hf, neg_add_cancel, hz])
    simp only [Body.comap_comap, Function.comp_def, neg]
    exact h.neg_fst f
  shear := by
    simp only [Body.comap_comap, Function.comp_def, hf]
    exact h.shear_fst _ _

theorem Weak.add (h : Weak L b) (k : Weak L c) :
    Weak L (fun i => b i + c i) where
  taps := by
    classical
    filter_upwards [h.taps, k.taps] with i hi ki
    obtain ⟨s,hs⟩ := hi
    obtain ⟨t,ht⟩ := ki
    refine ⟨s ∪ t, ?_⟩
    rw [Body.taps_union]
    exact add_le_add hs ht
  neg := by
    simp only [Body.comap_add]
    exact h.neg.add k.neg
  shear := by
    simp only [Body.comap_add]
    convert h.shear.add k.shear using 1 <;> funext i <;> exact add_add_add_comm ..

theorem weak_zero : Weak L (fun i => (0 : Body (L.lab i) (X i))) where
  taps := Eventually.of_forall fun _ => ⟨∅, Body.nonneg _⟩
  neg := fle_eq (Eventually.of_forall fun _ => by simp)
  shear := fle_eq (Eventually.of_forall fun _ => by simp)

theorem weak_sum {κ : Type*} (p : Finset κ) {b : κ → ∀ i, Body (L.lab i) (X i)}
    (h : ∀ j, Weak L (b j)) : Weak L (fun i => ∑ j ∈ p, b j i) := by
  classical
  induction p using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact weak_zero
  | @insert j p hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

theorem Weak.shift [Costs] (h : Weak L b) (s : ι → Plane) :
    Weak L (fun i => (b i).shift (s i)) where
  taps := by
    filter_upwards [h.taps] with i hi
    obtain ⟨t,ht⟩ := hi
    have k := Body.shift_mono ht (s i)
    rw [Body.shift_taps] at k
    exact ⟨_,k⟩
  neg := by simpa only [Body.comap_shift] using h.neg.shift s
  shear := by simpa only [Body.comap_shift,Body.add_shift] using h.shear.shift s

theorem weak_tap (s : ι → Plane) :
    Weak L (fun i => Body.tap (L.lab i) (s i) (id : X i → X i)) where
  taps := Eventually.of_forall fun i => ⟨{s i}, by simp⟩
  neg := by
    apply fle_eq
    apply Eventually.of_forall
    intro i
    rw [Body.comap_tap, Function.id_comp]
    apply le_antisymm <;> apply Body.tap_mono
    · exact fun _ _ h => congrArg Neg.neg h
    · exact fun _ _ h => neg_injective h
  shear := by
    apply fle_eq
    apply Eventually.of_forall
    intro i
    simp only [Body.comap_tap, Function.id_comp, ← Body.tap_pair]
    apply le_antisymm <;> apply Body.tap_mono
    · exact fun x y (h : x = y) => by rw [h]
    · intro x y h
      obtain ⟨h,k⟩ := Prod.mk.inj h
      rw [h] at k
      exact Prod.ext h (add_left_cancel k)

end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/FreeProbes.lean -/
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

theorem tap_pi {κ : Type} [Fintype κ] (K : PriceModel)
    {X : Type} [Finite X] {Y : κ → Type} (a : Plane)
    (f : X → ∀ j, Y j) :
    Body.tap K a f = ∑ j, Body.tap K a (fun x => f x j) := by
  unfold Body.tap
  rw [← Body.view_join]
  refine congrArg _ (OAI.NumberTheory.ExtendedRiemannHypothesis.View.ext fun b x y => ?_)
  exact ⟨fun h j e => congrFun (h e) j, fun h e => funext fun j => h j e⟩

theorem env_i_exists (A : ∀ i, Env (X i)) :
    ∃ I : ι → Sector, ∀ i, (A i).Typed (I i) id :=
  Classical.axiomOfChoice fun i => (A i).typed_exists

namespace Ctx

variable {b c : ∀ i, Body (L.lab i) (C i)}

theorem price_congr {Δ : Ctx L C} (e : Γ.A = Δ.A) (h : ∀ᶠ i in u, Γ.b i = Δ.b i) :
    Γ.price = Δ.price :=
  Asymptotic.mk_congr <| h.mono fun _ hi => by simp only [e,hi]

theorem more_more (Γ : Ctx L C) (b c : ∀ i, Body (L.lab i) (C i)) :
    (Γ.more b).more c = Γ.more (fun i => b i + c i) :=
  Ctx.ext rfl (funext fun _ => add_assoc ..)

theorem shift_more (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) (s : ι → Plane) :
    (Γ.more b).shift s = (Γ.shift s).more (fun i => (b i).shift (s i)) :=
  Ctx.ext rfl (funext fun _ => Body.add_shift ..)

theorem Free.ext (h : Γ.Free b) (k : Γ.Ext Δ f) :
    Δ.Free (fun i => (b i).comap (f i)) := by
  intro E _ _ Θ g k'
  simpa only [Body.comap_comap, Function.comp_def] using h (k.trans k')

theorem Free.price (h : Γ.Free b) :
    (Γ.more b).price = Γ.price := by
  simpa only [Body.comap_id] using h (ext_refl Γ)

theorem Free.congr (h : Γ.Free b) (k : ∀ᶠ i in u, b i = c i) : Γ.Free c := by
  intro D _ _ Δ f e
  refine Eq.trans ?_ (h e)
  exact price_congr rfl (k.mono fun _ hi => by simp only [more_b,hi])

theorem free_zero (Γ : Ctx L C) : Γ.Free (fun _ => 0) := by
  intro D _ _ Δ f e
  exact price_congr rfl (Eventually.of_forall fun _ => by simp)

theorem Free.add (h : Γ.Free b) (k : Γ.Free c) :
    Γ.Free (fun i => b i + c i) := by
  intro D _ _ Δ f e
  have eq := k (e.trans (Δ.more_ext (fun i => (b i).comap (f i))))
  simpa only [Body.comap_add, more_more,id_eq] using eq.trans (h e)

theorem At.ext (h : Γ.At s x) (k : Γ.Ext Δ f) :
    Δ.At s (fun i d => x i (f i d)) := by
  unfold At at *
  simpa only [Body.comap_tap, Function.comp_def] using h.ext k

theorem At.congr (h : Γ.At s x) (k : ∀ᶠ i in u, x i = x' i) : Γ.At s x' :=
  Free.congr h <| k.mono fun _ hi => by rw [hi]

theorem Assigns.ext (h : Γ.Assigns A x) (k : Γ.Ext Δ f) :
    Δ.Assigns A (fun i d => x i (f i d)) :=
  ⟨h.1.ext k, h.2.ext k⟩

theorem Assigns.congr (h : Γ.Assigns A x) (k : ∀ᶠ i in u, x i = x' i) :
    Γ.Assigns A x' :=
  ⟨h.1.congr k, h.2.congr k⟩

theorem at_const (Γ : Ctx L C) (s : ι → Plane) (x : ∀ i, X i) :
    Γ.At s (fun i _ => x i) := by
  simpa only [At,Body.tap_const] using free_zero Γ

variable [Costs]

theorem price_mono {Δ : Ctx L C} (e : Γ.A = Δ.A) (h : ∀ᶠ i in u, Γ.b i ≤ Δ.b i) :
    Γ.price ≤ Δ.price := by
  apply Asymptotic.mk_mono
  filter_upwards [h, Γ.sep, Δ.sep] with i hi hg hd
  rw [e]
  exact Costs.cost_mono _ hg hd hi

theorem price_le_more (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) :
    Γ.price ≤ (Γ.more b).price :=
  price_mono rfl (Eventually.of_forall fun _ => Body.le_add ..)

theorem price_more_mono (Γ : Ctx L C) (h : ∀ᶠ i in u, b i ≤ c i) :
    (Γ.more b).price ≤ (Γ.more c).price :=
  price_mono rfl (h.mono fun _ hi => add_le_add le_rfl hi)

theorem Free.mono (h : Γ.Free b) (k : ∀ᶠ i in u, c i ≤ b i) : Γ.Free c := by
  intro D _ _ Δ f e
  refine le_antisymm (le_trans ?_ (h e).le) (price_le_more _ _)
  exact price_more_mono _ (k.mono fun _ hi => Body.comap_mono hi _)

theorem free_add : Γ.Free (fun i => b i + c i) ↔ Γ.Free b ∧ Γ.Free c := by
  refine ⟨fun h => ⟨h.mono ?_, h.mono ?_⟩, fun h => h.1.add h.2⟩
  · exact Eventually.of_forall fun _ => Body.le_add ..
  · exact Eventually.of_forall fun _ => le_add_of_nonneg_left (Body.nonneg _)

theorem free_sum {κ : Type*} {p : Finset κ} {b : κ → ∀ i, Body (L.lab i) (C i)} :
    Γ.Free (fun i => ∑ j ∈ p, b j i) ↔ ∀ j ∈ p, Γ.Free (b j) := by
  classical
  induction p using Finset.induction with
  | empty => simp [free_zero]
  | @insert j p hj ih => simp [hj, free_add, ih]

private theorem free_shift_imp (h : (Γ.shift s).Free (fun i => (b i).shift (s i))) :
    Γ.Free b := by
  intro D _ _ Δ f e
  have eq := h (e.shift s)
  simp only [Body.comap_shift, ← shift_more, price_shift, more_A] at eq
  exact add_right_cancel eq

theorem free_shift :
    (Γ.shift s).Free (fun i => (b i).shift (s i)) ↔ Γ.Free b := by
  refine ⟨free_shift_imp, fun h => free_shift_imp (s := -s) ?_⟩
  simpa [shift_shift]

theorem at_shift :
    (Γ.shift t).At s x ↔ Γ.At (s-t) x := by
  unfold At
  rw [← free_shift (Γ := Γ) (s := t)]
  simp

theorem At.of_factors (hx : Γ.At s x)
    (h : ∀ᶠ i in u, ∀ a b, x i a = x i b → y i a = y i b) :
    Γ.At s y :=
  Free.mono hx <| h.mono fun _ hi => Body.tap_mono _ _ hi

theorem At.map (hx : Γ.At s x) (f : ∀ i, X i → Y i) :
    Γ.At s (fun i c => f i (x i c)) :=
  hx.of_factors (Eventually.of_forall fun _ _ _ h => congrArg _ h)

theorem At.pair (hx : Γ.At s x) (hy : Γ.At s y) :
    Γ.At s (fun i c => (x i c, y i c)) := by
  simpa only [At, Body.tap_pair, free_add] using And.intro hx hy

theorem at_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : ∀ i, C i → ∀ j, X j i} :
    Γ.At s x ↔ ∀ j, Γ.At s (fun i c => x i c j) := by
  let := Fintype.ofFinite κ
  simp_rw [At, tap_pi _ _ (x _)]
  rw [free_sum]
  simp

theorem free_taps_of_at (hx : Γ.At s x) {I : ι → Sector}
    (hi : ∀ᶠ i in u, (Γ.A i).Typed (I i) (x i)) {T : ι → Finset Plane}
    (h : ∀ᶠ i in u, ∀ r ∈ I i, ∀ a ∈ T i, temp r a ≤ temp r (s i)) :
    Γ.Free (fun i => Body.taps (L.lab i) (T i) (x i)) := by
  intro D _ _ Δ f e
  let y i := x i ∘ f i
  let b i := Body.tap (L.lab i) (s i) (y i)
  let c i := Body.taps (L.lab i) (T i) (y i)
  simp only [Body.comap_taps]
  change (Δ.more c).price = Δ.price
  refine le_antisymm ?_ (price_le_more _ _)
  calc
    (Δ.more c).price ≤ ((Δ.more b).more c).price :=
      price_mono rfl (Eventually.of_forall fun _ => add_le_add (Body.le_add ..) le_rfl)
    _ = (Δ.more b).price := by
      apply Asymptotic.mk_congr
      filter_upwards [(Δ.more b).sep, hi, h, e.local'] with i hd hi h he
      apply Costs.cost_taps_eq hd (hi.comp he) (Finset.singleton_nonempty (s i))
      · change Δ.b i + b i + Body.taps _ _ (y i) ≤ _
        simp [b, add_assoc]
      · simpa using h
    _ = Δ.price := Free.price (hx.ext e)

theorem At.cool_typed (hx : Γ.At s x) {I : ι → Sector}
    (hi : ∀ᶠ i in u, (Γ.A i).Typed (I i) (x i))
    (h : ∀ᶠ i in u, ∀ r ∈ I i, temp r (t i) ≤ temp r (s i)) :
    Γ.At t x := by
  have k := free_taps_of_at hx hi (T := fun i => {t i}) <| h.mono fun i hi => by
    simpa using hi
  simpa only [At, Body.taps_singleton] using k

theorem At.cool_on (hx : Γ.At s x) (hi : Γ.Typed I x)
    (h : ∀ᶠ i in u, ∀ r ∈ I, temp r (t i) ≤ temp r (s i)) :
    Γ.At t x :=
  hx.cool_typed (I := fun _ => I) hi h

theorem At.cool (hx : Γ.At s x)
    (h : ∀ᶠ i in u, ∀ r, temp r (t i) ≤ temp r (s i)) :
    Γ.At t x := by
  obtain ⟨I,hi⟩ := env_i_exists Γ.A
  exact hx.cool_typed (Eventually.of_forall fun i => (hi i).post (x i))
    (h.mono fun _ hi r _ => hi r)

theorem at_body (h : ∀ᶠ i in u, Γ.b i + Body.tap (L.lab i) (s i) (x i) ≤ Γ.b i) :
    Γ.At s x := by
  intro D _ _ Δ f e
  refine le_antisymm (price_mono rfl ?_) (price_le_more _ _)
  filter_upwards [h, e.more] with i hi hm
  obtain ⟨b,hb⟩ := hm
  rw [more_b,hb,add_right_comm,← Body.comap_add]
  exact add_le_add (Body.comap_mono hi _) le_rfl

theorem exists_at (Γ : Ctx L C) :
    ∃ t : ι → ℝ, Γ.At (fun i => up (t i)) (fun _ => id) := by
  classical
  obtain ⟨I,hI⟩ := env_i_exists Γ.A
  let t i := if hs : (Γ.b i).Sep then (Costs.free_low hs (I i)).choose else 0
  refine ⟨t, ?_⟩
  intro D _ _ Δ f e
  apply Asymptotic.mk_congr
  filter_upwards [Γ.sep, Δ.sep, e.more, e.local'] with i hg hd hm he
  obtain ⟨c,hc⟩ := hm
  rw [add_comm] at hc
  rw [hc] at hd
  rw [more_A,more_b,hc,Body.comap_tap,Function.id_comp,
      ← Body.taps_singleton]
  apply (Costs.free_low hg (I i)).choose_spec ((hI i).comp he) _ hd
  simp [t,hg]

end Ctx
end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/Constructors.lean -/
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

section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {A : Env X} {B : Env Y}

theorem AdditiveEnv.prod (ha : AdditiveEnv A) (hb : AdditiveEnv B) :
    AdditiveEnv (A.prod B) where
  add _ _ _ _ _ hx hy := ⟨ha.add hx.1 hy.1, hb.add hx.2 hy.2⟩
  neg _ _ _ hx := ⟨ha.neg hx.1, hb.neg hx.2⟩

theorem additiveEnv_atom (I : Sector) : AdditiveEnv (Env.atom I X) where
  add _ _ _ _ _ hx hy h := congrArg₂ _ (hx h) (hy h)
  neg _ _ _ hx h := congrArg _ (hx h)

theorem additiveEnv_pi {κ : Type} [Finite κ] {X : κ → Type}
    [∀ j, AddCommGroup (X j)] {A : ∀ j, Env (X j)}
    (h : ∀ j, AdditiveEnv (A j)) :
    AdditiveEnv (Env.pi A) where
  add _ _ _ _ _ hx hy j := (h j).add (hx j) (hy j)
  neg _ _ _ hx j := (h j).neg (hx j)

end

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
variable {b : ∀ i, Body (L.lab i) (X i)} {b' : ∀ i, Body (L.lab i) (Y i)}

theorem good_mono {K : PriceModel} {X : Type} [Finite X] [AddCommGroup X]
    {b : Body K X} {d e : ℝ} (h : Good b d) (k : d ≤ e) : Good b e :=
  ⟨h.sep,h.taps,h.neg.mono k,h.shear.mono k⟩

theorem valid_comap (hb : Valid L b) {f : ∀ i, Z i → X i}
    (add : ∀ i x y, f i (x+y) = f i x + f i y) (inj : ∀ i, Function.Injective (f i)) :
    Valid L (fun i => (b i).comap (f i)) :=
  ((weak hb).comap add).valid <| (valid_sep hb).mono fun _ hs => hs.comap (inj _)

theorem valid_pair (hb : Valid L b) (hb' : Valid L b')
    {f : ∀ i, Z i → X i} {g : ∀ i, Z i → Y i}
    (addf : ∀ i x y, f i (x+y) = f i x + f i y)
    (addg : ∀ i x y, g i (x+y) = g i x + g i y)
    (inj : ∀ i x y, f i x = f i y → g i x = g i y → x = y) :
    Valid L (fun i => (b i).comap (f i) + (b' i).comap (g i)) := by
  apply (((weak hb).comap addf).add ((weak hb').comap addg)).valid
  filter_upwards [valid_sep hb, valid_sep hb'] with i hs hs'
  exact (((hs.encodes_comap _).add_right _).pair ((hs'.encodes_comap _).add_left _)).mono
    (fun x y e => inj i x y (Prod.mk.inj e).1 (Prod.mk.inj e).2)

theorem valid_sum {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    {b : ∀ j i, Body (L.lab i) (X j i)}
    (hb : ∀ j, Valid L (b j))
    {f : ∀ j i, Z i → X j i}
    (add : ∀ j i x y, f j i (x+y) = f j i x + f j i y)
    (inj : ∀ i x y, (∀ j, f j i x = f j i y) → x = y) :
    Valid L (fun i => ∑ j, (b j i).comap (f j i)) := by
  apply (weak_sum _ fun j => (weak (hb j)).comap (add j)).valid
  have hs : ∀ᶠ i in u, ∀ j, (b j i).Sep :=
    eventually_all.mpr fun j => valid_sep (hb j)
  filter_upwards [hs] with i hi
  let g (z : Z i) (j : κ) := f j i z
  have hg : Function.Injective g := fun x y e => inj i x y (congrFun e)
  simpa only [Body.comap_sum, Body.comap_comap, Function.comp_def, g] using (Body.sep_pi hi).comap hg

theorem valid_tap (s : ι → Plane) :
    Valid L (fun i => Body.tap (L.lab i) (s i) (id : X i → X i)) :=
  (weak_tap s).valid <| Eventually.of_forall fun _ => Body.sep_tap _

theorem valid_shift [Costs] (hb : Valid L b) (s : ι → Plane) :
    Valid L (fun i => (b i).shift (s i)) :=
  ((weak hb).shift s).valid <| (valid_sep hb).mono fun _ hs => hs.shift _

namespace Raw

abbrev ofBody (hb : Valid L b) : Raw L X where
  Y _ := Unit
  B _ := Env.atom default Unit
  addB _ := additiveEnv_atom _
  b i := (b i).comap Prod.fst
  valid := valid_comap hb (fun _ _ _ => rfl)
    (fun _ _ _ e => Prod.ext e (Subsingleton.elim ..))

abbrev tap (s : ι → Plane) : Raw L X :=
  ofBody (valid_tap s)

abbrev shift [Costs] (P : Raw L X) (s : ι → Plane) : Raw L X :=
  { P with b := fun i => (P.b i).shift (s i), valid := valid_shift P.valid s }

abbrev prod (P : Raw L X) (Q : Raw L Y) :
    Raw L (fun i => X i × Y i) where
  Y i := P.Y i × Q.Y i
  B i := (P.B i).prod (Q.B i)
  addB i := (P.addB i).prod (Q.addB i)
  b i := (P.b i).comap (fun p => (p.1.1,p.2.1)) + (Q.b i).comap (fun p => (p.1.2,p.2.2))
  valid := by
    apply valid_pair P.valid Q.valid
    · intros; rfl
    · intros; rfl
    · intro i x y h k
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      obtain ⟨k₁,k₂⟩ := Prod.mk.inj k
      exact Prod.ext (Prod.ext h₁ k₁) (Prod.ext h₂ k₂)

abbrev pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (P : ∀ j, Raw L (X j)) :
    Raw L (fun i => ∀ j, X j i) where
  Y i := ∀ j, (P j).Y i
  B i := Env.pi (fun j => (P j).B i)
  addB _ := additiveEnv_pi (fun j => (P j).addB _)
  b i := ∑ j, ((P j).b i).comap (fun p => (p.1 j, p.2 j))
  valid := by
    apply valid_sum (fun j => (P j).valid)
    · intros; rfl
    · intro i x y h
      exact Prod.ext (funext fun j => (Prod.mk.inj (h j)).1)
        (funext fun j => (Prod.mk.inj (h j)).2)

end Raw
end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/Attachment.lean -/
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

def swap3 (A B C : Type) : (A × B) × C ≃ (A × C) × B where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun y := ((y.1.1,y.2),y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P : Raw L X} {Q : Raw L Y}

theorem Raw.shift_zero [Costs] (P : Raw L X) : P.shift 0 = P := by
  cases P
  simp [shift]

theorem Raw.shift_shift [Costs] (P : Raw L X) (s t : ι → Plane) :
    (P.shift s).shift t = P.shift (s+t) := by
  simp [shift]

theorem Raw.seed_shift [Costs] (P : Raw L X) (s : ι → Plane) :
    (P.shift s).seed = P.seed.shift s :=
  Ctx.ext rfl (funext fun _ => Body.comap_shift ..)

namespace Ctx

theorem att_ext (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) :
    Γ.Ext (Γ.att P x) (fun _ => Prod.fst) :=
  ⟨Eventually.of_forall fun _ => Env.local_fst,
    Eventually.of_forall fun _ => ⟨_,rfl⟩⟩

theorem Ext.att (h : Γ.Ext Δ f) (P : Raw L X) (x : ∀ i, C i → X i) :
    (Γ.att P x).Ext (Δ.att P (fun i d => x i (f i d)))
      (fun i p => (f i p.1,p.2)) where
  local' := h.local'.mono fun _ hi _ _ _ e => ⟨hi e.1, e.2⟩
  more := by
    filter_upwards [h.more] with i hi
    obtain ⟨b,hb⟩ := hi
    refine ⟨b.comap Prod.fst, ?_⟩
    simp only [att_b,hb,Body.comap_add,Body.comap_comap]
    exact add_right_comm ..

theorem Iso.att (h : Γ.Iso Δ e) (P : Raw L X) (x : ∀ i, C i → X i) :
    (Γ.att P x).Iso (Δ.att P (fun i d => x i (e i d)))
      (fun i => (e i).prodCongr (Equiv.refl _)) where
  env := h.env.mono fun _ hi _ _ _ => and_congr (hi ..) Iff.rfl
  body := h.body.mono fun _ hi => by
    simp only [att_b,hi,Body.comap_add,Body.comap_comap]
    rfl

theorem att_swap (Γ : Ctx L C)
    (P : Raw L X) (Q : Raw L Y) (x : ∀ i, C i → X i) (y : ∀ i, C i → Y i) :
    ((Γ.att P x).att Q (fun i p => y i p.1)).Iso
      ((Γ.att Q y).att P (fun i p => x i p.1))
      (fun _ => swap3 ..) where
  env := Eventually.of_forall fun _ _ _ _ => and_right_comm
  body := Eventually.of_forall fun _ => by
    simp only [att_b,Body.comap_add,Body.comap_comap]
    exact add_right_comm ..

theorem inc_congr (Γ : Ctx L C) (P : Raw L X)
    (k : ∀ᶠ i in u, x i = x' i) :
    Γ.inc P x = Γ.inc P x' := by
  unfold inc
  have : (Γ.att P x).price = (Γ.att P x').price :=
    price_congr rfl (k.mono fun _ hi => by simp only [att_b,hi])
  rw [this]

theorem Supplies.inc (h : Γ.Supplies P x) : Γ.inc P x = 0 :=
  h (ext_refl Γ)

theorem Supplies.ext (h : Γ.Supplies P x) (k : Γ.Ext Δ f) :
    Δ.Supplies P (fun i d => x i (f i d)) :=
  fun _ _ _ _ _ e => h (k.trans e)

theorem Supplies.congr (h : Γ.Supplies P x) (k : ∀ᶠ i in u, x i = x' i) :
    Γ.Supplies P x' := by
  intro D _ _ Δ f he
  exact (inc_congr _ _ (k.mono fun _ hi => by simp only [hi])).trans (h he)

theorem Occurs.ext (h : Γ.Occurs P x) (k : Γ.Ext Δ f) :
    Δ.Occurs P (fun i d => x i (f i d)) := by
  obtain ⟨y,hy,hf⟩ := h
  refine ⟨_,hy.ext k,?_⟩
  simpa only [Body.comap_comap, Function.comp_def] using hf.ext k

theorem Occurs.congr (h : Γ.Occurs P x) (k : ∀ᶠ i in u, x i = x' i) :
    Γ.Occurs P x' := by
  obtain ⟨y,hy,hf⟩ := h
  exact ⟨y,hy,hf.congr (k.mono fun _ hi => by rw [hi])⟩

theorem Iso.supplies (h : Γ.Iso Δ e) :
    Δ.Supplies P (fun i d => x i (e i d)) ↔ Γ.Supplies P x := by
  refine ⟨fun k => ?_, fun k => k.ext h.ext⟩
  simpa using k.ext h.symm.ext

theorem prod_att_left (Γ : Ctx L C) (Δ : Ctx L D) (P : Raw L X)
    (x : ∀ i, C i → X i) :
    ((Γ.att P x).prod Δ).Iso ((Γ.prod Δ).att P (fun i p => x i p.1))
      (fun _ => swap3 ..) where
  env := Eventually.of_forall fun _ _ _ _ => and_right_comm
  body := Eventually.of_forall fun _ => by
    simp only [att_b,prod_b,Body.comap_add,Body.comap_comap]
    exact add_right_comm ..

theorem prod_att_right (Γ : Ctx L C) (Δ : Ctx L D) (P : Raw L X)
    (x : ∀ i, D i → X i) :
    (Γ.prod (Δ.att P x)).Iso ((Γ.prod Δ).att P (fun i p => x i p.2))
      (fun _ => Equiv.prodAssoc ..) where
  env := Eventually.of_forall fun _ _ _ _ => and_assoc
  body := Eventually.of_forall fun _ => by
    simp only [att_b,prod_b,Body.comap_add,Body.comap_comap]
    exact add_assoc ..

theorem att_zero (Γ : Ctx L C) (P : Raw L X) :
    Γ.att P 0 = Γ.prod P.seed := by
  refine Ctx.ext rfl ?_
  funext i
  simp only [att_b,prod_b,Raw.seed_b,Body.comap_comap]
  rfl

variable [Costs]

theorem shift_att (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) (s : ι → Plane) :
    (Γ.att P x).shift s = (Γ.shift s).att (P.shift s) x := by
  refine Ctx.ext rfl ?_
  funext i
  simp [Raw.shift]

theorem inc_shift (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) (s : ι → Plane) :
    (Γ.shift s).inc (P.shift s) x = Γ.inc P x := by
  have h :
      (fun i => ((Γ.att P x).A i).drift (s i)) =
      fun i => (Γ.A i).drift (s i) + (P.seed.A i).drift (s i) :=
    funext fun i => drift_prod (L.lab i) _ _ _
  unfold inc
  rw [← shift_att, Raw.seed_shift, price_shift, price_shift, price_shift,
    h, Asymptotic.mk_add]
  abel

theorem supplies_shift :
    (Γ.shift s).Supplies (P.shift s) x ↔ Γ.Supplies P x := by
  constructor
  · intro h D _ _ Δ f he
    rw [← inc_shift _ _ _ s]
    exact h (he.shift s)
  · intro h D _ _ Δ f he
    have he' : Γ.Ext (Δ.shift (-s)) f := by simpa [shift_shift] using he.shift (-s)
    rw [← inc_shift _ _ _ (-s), Raw.shift_shift, add_neg_cancel, Raw.shift_zero]
    exact h he'

theorem occurs_shift :
    (Γ.shift s).Occurs (P.shift s) x ↔ Γ.Occurs P x := by
  unfold Occurs
  refine exists_congr fun y => and_congr Iff.rfl ?_
  rw [← free_shift (Γ := Γ) (s := s)]
  simp [Raw.shift]

theorem Iso.inc (h : Γ.Iso Δ e) (P : Raw L X) (x : ∀ i, C i → X i) :
    Δ.inc P (fun i d => x i (e i d)) = Γ.inc P x := by
  unfold Ctx.inc
  rw [(h.att P x).price,h.price]

theorem inc_prod_left (Γ : Ctx L C) (Δ : Ctx L D) (P : Raw L X)
    (x : ∀ i, C i → X i) :
    (Γ.prod Δ).inc P (fun i p => x i p.1) = Γ.inc P x := by
  unfold inc
  rw [(Γ.prod_att_left Δ P x).price, price_prod, price_prod]
  abel

theorem inc_prod_right (Γ : Ctx L C) (Δ : Ctx L D) (P : Raw L X)
    (x : ∀ i, D i → X i) :
    (Γ.prod Δ).inc P (fun i p => x i p.2) = Δ.inc P x := by
  unfold inc
  rw [(Γ.prod_att_right Δ P x).price, price_prod, price_prod]
  abel

theorem inc_zero (Γ : Ctx L C) (P : Raw L X) : Γ.inc P 0 = 0 := by
  rw [inc, att_zero, price_prod]
  abel

theorem inc_swap (Γ : Ctx L C)
    (P : Raw L X) (Q : Raw L Y) (x : ∀ i, C i → X i) (y : ∀ i, C i → Y i) :
    Γ.inc P x + (Γ.att P x).inc Q (fun i p => y i p.1) =
      Γ.inc Q y + (Γ.att Q y).inc P (fun i p => x i p.1) := by
  unfold inc
  rw [(Γ.att_swap P Q x y).price]
  abel

theorem Supplies.inc_att (h : Γ.Supplies P x) (Q : Raw L Y) (y : ∀ i, C i → Y i) :
    (Γ.att P x).inc Q (fun i p => y i p.1) = Γ.inc Q y := by
  have e := Γ.inc_swap P Q x y
  rwa [h.inc,zero_add,(h.ext (Γ.att_ext Q y)).inc,add_zero] at e

theorem Supplies.att (h : Γ.Supplies P x) :
    (Γ.att P x).Supplies Q (fun i p => y i p.1) ↔ Γ.Supplies Q y := by
  refine ⟨?_,fun k => k.ext (Γ.att_ext P x)⟩
  intro k D _ _ Δ f he
  have hh := k (he.att P x)
  exact ((h.ext he).inc_att Q (fun i d => y i (f i d))).symm.trans hh

end Ctx
end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/Occurrence.lean -/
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

/- OAI/NumberTheory/Beal/ProbeCalculus/Decoupling.lean -/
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
    price_mono rfl (Eventually.of_forall fun _ =>
      (add_le_add) (Body.comap_mono (add_le_add (Body.comap_mono (Body.le_add ..) _) le_rfl) _) le_rfl)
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

/- OAI/NumberTheory/Beal/ProbeCalculus/RawProducts.lean -/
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
