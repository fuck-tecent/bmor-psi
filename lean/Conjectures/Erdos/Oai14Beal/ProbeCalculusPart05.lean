import Conjectures.Erdos.Oai14Beal.BosePart01
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart03
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart04
import Conjectures.Erdos.Oai14Beal.Projection

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/ProbeCalculus/ReadRealization.lean -/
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
    _ ≤ (1-t) * max x y + t * max x y :=
      (add_le_add) (mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr ht.2))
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

/- OAI/NumberTheory/Beal/ProbeCalculus/ReadModel.lean -/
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
    (Ctx.run Γ r x).A i = (Γ.A i).prod (B i) := rfl

@[simp] theorem Ctx.run_b (Γ : Ctx L D) (r : Rig L X B) (x : ∀ i, D i → X i) (i : ι) :
    (Ctx.run Γ r x).b i = (Γ.b i).comap Prod.fst + (r.b i).comap (fun p => (x i p.1,p.2)) := rfl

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

@[simp] theorem basic_b (b : ∀ i, Body (L.lab i) (X i)) (i : ι) :
    (basic b).b i = (b i).comap Prod.fst := rfl

@[simp] theorem basic_fee (b : ∀ i, Body (L.lab i) (X i)) :
    (basic b).fee = 0 := rfl

def ticket (p : ProbeRequest L X) : Rig L X p.P.B where
  b i := (p.P.b i).comap (fun z => (p.f i z.1,z.2))
  fee := p.P.seed.price
  enc := p.P.sep.mono fun _ hs => (hs.encodes_comap _).mono (fun _ _ e => (Prod.mk.inj e).2)

@[simp] theorem ticket_b (p : ProbeRequest L X) (i : ι) :
    (ticket p).b i = (p.P.b i).comap (fun z => (p.f i z.1,z.2)) := rfl

@[simp] theorem ticket_fee (p : ProbeRequest L X) :
    (ticket p).fee = p.P.seed.price := rfl

def comap (r : Rig L X B) (f : ∀ i, Z i → X i) : Rig L Z B where
  b i := (r.b i).comap (fun p => (f i p.1,p.2))
  fee := r.fee
  enc := r.enc.mono fun i he => he.comap (fun p : Z i × Y i => (f i p.1,p.2))

@[simp] theorem comap_b (r : Rig L X B) (f : ∀ i, Z i → X i) (i : ι) :
    (comap r f).b i = (r.b i).comap (fun p => (f i p.1,p.2)) := rfl

@[simp] theorem comap_fee (r : Rig L X B) (f : ∀ i, Z i → X i) :
    (comap r f).fee = r.fee := rfl

def join (r : Rig L X B) (s : Rig L X C) : Rig L X (fun i => (B i).prod (C i)) where
  b i := (r.b i).comap (fun p => (p.1,p.2.1)) + (s.b i).comap (fun p => (p.1,p.2.2))
  fee := r.fee + s.fee
  enc := by
    filter_upwards [r.enc,s.enc] with i hr hs
    exact ((hr.comap (fun p : X i × Y i × Z i => (p.1,p.2.1))).add_right _).pair
      ((hs.comap (fun p : X i × Y i × Z i => (p.1,p.2.2))).add_left _)

@[simp] theorem join_b (r : Rig L X B) (s : Rig L X C) (i : ι) :
    (join r s).b i = (r.b i).comap (fun p => (p.1,p.2.1)) + (s.b i).comap (fun p => (p.1,p.2.2)) := rfl

@[simp] theorem join_fee (r : Rig L X B) (s : Rig L X C) :
    (join r s).fee = r.fee + s.fee := rfl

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

/- OAI/NumberTheory/Beal/ProbeCalculus/ReadTap.lean -/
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

/- OAI/NumberTheory/Beal/ProbeCalculus/ReadSplit.lean -/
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

/- OAI/NumberTheory/Beal/ProbeCalculus/ReadRaise.lean -/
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

/- OAI/NumberTheory/Beal/ProbeCalculus/ReadTapBounds.lean -/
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

/- OAI/NumberTheory/Beal/ProbeCalculus/ReadInterpolation.lean -/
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

theorem Ctx.price_slide [Costs] {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    {Γ₀ Γ₁ Γm : Ctx L D} (e₀ : Γ₀.A = Γm.A) (e₁ : Γ₁.A = Γm.A)
    (h : ∀ᶠ i in u, Body.Slide t (Γ₀.b i) (Γ₁.b i) (Γm.b i)) :
    Γm.price ≤ (1 - t) • Γ₀.price + t • Γ₁.price := by
  simp only [price, e₀, e₁, ← Asymptotic.mk_const_mul, ← Asymptotic.mk_add]
  exact Asymptotic.mk_mono (by
    filter_upwards [h, Γ₀.sep, Γ₁.sep, Γm.sep] with i hi h₀ h₁ hm
    exact Costs.cost_slide _ hi ht h₀ h₁ hm)

private theorem mix_eq (t : ℝ) (x : Asymptotic u) :
    (1 - t) • x + t • x = x := by rw [← add_smul, sub_add_cancel, one_smul]

theorem Ctx.price_shift_mix [Costs] (Γ : Ctx L D)
    {t : ℝ} (h : c = (1-t) • a + t • b) :
    (Γ.shift (fun _ => c)).price =
      (1-t) • (Γ.shift (fun _ => a)).price + t • (Γ.shift (fun _ => b)).price := by
  simp only [price_shift, h, Costs.drift_mix, Asymptotic.mk_add, Asymptotic.mk_const_mul, smul_add]
  rw [add_add_add_comm ((1-t) • Γ.price), mix_eq]

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R₀ R₁ Rm S₀ S₁ Sm : Read L A} {t : ℝ}

structure Blend (t : ℝ) (R₀ R₁ Rm : Read L A) where
  Y : ι → Type
  [fin : ∀ i, Finite (Y i)]
  [ne : ∀ i, Nonempty (Y i)]
  B : ∀ i, Env (Y i)
  r₀ : Rig L X B
  r₁ : Rig L X B
  rm : Rig L X B
  h₀ : R₀.Models r₀
  h₁ : R₁.Models r₁
  hm : Rm.Models rm
  slide : ∀ᶠ i in u, Body.Slide t (r₀.b i) (r₁.b i) (rm.b i)
  fee : rm.fee = (1 - t) • r₀.fee + t • r₁.fee

instance instNumberTheoryBealProbeCalculusReadInterpolationBlendfin : OAI.fieldType (@Blend.fin) := @Blend.fin
instance instNumberTheoryBealProbeCalculusReadInterpolationBlendne : OAI.fieldType (@Blend.ne) := @Blend.ne

def Interp (t : ℝ) (R₀ R₁ Rm : Read L A) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ S₀ S₁ Sm : Read L A, Nonempty (Blend t S₀ S₁ Sm) ∧
      S₀.UB R₀ (Asymptotic.const u ε) ∧ S₁.UB R₁ (Asymptotic.const u ε) ∧
      Rm.UB Sm (Asymptotic.const u ε)

variable [Costs] {x : ∀ i, D i → X i}

theorem Blend.eval (h : Blend t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : Γ.Assigns A x) :
    Γ.eval Rm x ≤ (1 - t) • Γ.eval R₀ x + t • Γ.eval R₁ x := by
  simp only [h.hm hx, h.h₀ hx, h.h₁ hx, smul_sub, sub_add_sub_comm, mix_eq, h.fee]
  refine sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl
  refine Ctx.price_slide ht (by funext; simp) (by funext; simp) ?_
  exact h.slide.mono fun _ hi => (Body.Slide.refl _).add (hi.comap _)

theorem Interp.eval (h : Interp t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : Γ.Assigns A x) :
    Γ.eval Rm x ≤ (1 - t) • Γ.eval R₀ x + t • Γ.eval R₁ x := by
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  obtain ⟨S₀,S₁,Sm,⟨k⟩,h₀,h₁,hm⟩ := h _ (half_pos hε)
  refine (hm hx).trans ?_
  have hk := (k.eval ht hx).trans (add_le_add
    (smul_le_smul_of_nonneg_left (h₀ hx) (sub_nonneg.mpr ht.2))
    (smul_le_smul_of_nonneg_left (h₁ hx) ht.1))
  rw [smul_add, smul_add, add_add_add_comm, mix_eq] at hk
  exact (add_le_add hk le_rfl).trans (by rw [add_assoc, ← map_add, add_halves])

theorem Blend.interp (h : Blend t R₀ R₁ Rm) :
    Interp t R₀ R₁ Rm := by
  intro ε hε
  have k : 0 ≤ Asymptotic.const u ε := Asymptotic.const_nonneg.mpr hε.le
  exact ⟨_,_,_,⟨h⟩,(ub_refl _).weaken k,(ub_refl _).weaken k,(ub_refl _).weaken k⟩

theorem blend_refl (t : ℝ) (R : Read L A) :
    Nonempty (Blend t R R R) := by
  induction R using Read.ind
  exact ⟨⟨_, _, _, _, _, models_ticket _, models_ticket _, models_ticket _,
    .of_forall fun _ => .refl _, (mix_eq ..).symm⟩⟩

theorem Blend.sup (h : Blend t R₀ R₁ Rm) (k : Blend t S₀ S₁ Sm) :
    Nonempty (Blend t (R₀ ⊔ S₀) (R₁ ⊔ S₁) (Rm ⊔ Sm)) := by
  refine ⟨⟨_, _, _, _, _, h.h₀.sup k.h₀, h.h₁.sup k.h₁, h.hm.sup k.hm, ?_, ?_⟩⟩
  · filter_upwards [h.slide, k.slide] with i hi ki
    exact (hi.comap _).add (ki.comap _)
  · rw [Rig.join_fee, Rig.join_fee, Rig.join_fee, smul_add, smul_add, h.fee, k.fee]
    exact add_add_add_comm ..

theorem Interp.cost (h : Interp t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Rm.cost ≤ (1 - t) • R₀.cost + t • R₁.cost :=
  h.eval ht (Ctx.assigns_base ..)

theorem Interp.mono (h : Interp t R₀ R₁ Rm)
    (h₀ : R₀ ≤ S₀) (h₁ : R₁ ≤ S₁) (hm : Sm ≤ Rm) :
    Interp t S₀ S₁ Sm := by
  intro ε hε
  obtain ⟨_,_,_,k,k₀,k₁,km⟩ := h ε hε
  exact ⟨_,_,_, k, k₀.mono le_rfl h₀, k₁.mono le_rfl h₁, km.mono hm le_rfl⟩

theorem Interp.le_sup (h : Interp t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Rm ≤ R₀ ⊔ R₁ := by
  apply le_of_eval
  intro D _ _ Γ x hx he
  have h₀ := (Ctx.eval_mono hx le_sup_left).trans he.le
  have h₁ := (Ctx.eval_mono hx le_sup_right).trans he.le
  exact (h.eval ht hx).trans (add_nonpos
    (smul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) h₀)
    (smul_nonpos_of_nonneg_of_nonpos ht.1 h₁))

theorem interp_refl (t : ℝ) (R : Read L A) : Interp t R R R :=
  (blend_refl t R).some.interp

theorem Interp.sup (h : Interp t R₀ R₁ Rm) (k : Interp t S₀ S₁ Sm) :
    Interp t (R₀ ⊔ S₀) (R₁ ⊔ S₁) (Rm ⊔ Sm) := by
  intro ε hε
  obtain ⟨_,_,_,⟨bh⟩,h₀,h₁,hm⟩ := h _ (half_pos hε)
  obtain ⟨_,_,_,⟨bk⟩,k₀,k₁,km⟩ := k _ (half_pos hε)
  rw [← add_halves ε, map_add]
  exact ⟨_,_,_, bh.sup bk, h₀.sup k₀, h₁.sup k₁, hm.sup km⟩

theorem interp_finset_sup {κ : Type*} {d : Finset κ} {R₀ R₁ Rm : κ → Read L A}
    (h : ∀ j ∈ d, Interp t (R₀ j) (R₁ j) (Rm j)) :
    Interp t (d.sup R₀) (d.sup R₁) (d.sup Rm) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using interp_refl t (⊥ : Read L A)
  | @insert j d hj ih =>
    simp only [Finset.sup_insert]
    exact (h j (by simp)).sup (ih fun k hk => h k (by simp [hk]))

theorem Interp.comap [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (h : Interp t R₀ R₁ Rm)
    {f : ∀ i, Y i → X i} (hf : ∀ᶠ i in u, (B i).Local (A i) (f i)) :
    Interp t (R₀.comap f : Read L B) (R₁.comap f) (Rm.comap f) := by
  intro ε hε
  obtain ⟨_,_,_,⟨bh⟩,h₀,h₁,hm⟩ := h ε hε
  refine ⟨_,_,_, ?_, h₀.comap hf, h₁.comap hf, hm.comap hf⟩
  exact ⟨⟨_, _, _, _, _, bh.h₀.comap hf, bh.h₁.comap hf, bh.hm.comap hf,
    bh.slide.mono (fun _ hi => hi.comap _), bh.fee⟩⟩

omit [Costs] in
theorem interp_of_approx (h : ∀ ε : ℝ, 0 < ε →
    ∃ S₀ S₁ Sm : Read L A, Interp t S₀ S₁ Sm ∧
      S₀.UB R₀ (Asymptotic.const u ε) ∧ S₁.UB R₁ (Asymptotic.const u ε) ∧
      Rm.UB Sm (Asymptotic.const u ε)) :
    Interp t R₀ R₁ Rm := by
  intro ε hε
  obtain ⟨_,_,_,k,h₀,h₁,hm⟩ := h _ (half_pos hε)
  obtain ⟨_,_,_,bk,k₀,k₁,km⟩ := k _ (half_pos hε)
  rw [← add_halves ε, map_add]
  exact ⟨_,_,_, bk, k₀.trans h₀, k₁.trans h₁, hm.trans km⟩

section
variable {R S : Read L A} {b c bm : ∀ i, Body (L.lab i) (X i)}

theorem interp_of_slide
    (h : R.Realizes b) (k : S.Realizes c) (hm : Rm.Realizes bm)
    (he : ∀ᶠ i in u, Body.Slide t (b i) (c i) (bm i)) :
    Interp t R S Rm := by
  exact Blend.interp ⟨_, _, _, _, _, models_basic.mpr h, models_basic.mpr k,
    models_basic.mpr hm, he.mono (fun _ hi => hi.comap _), by simp⟩

end

theorem interp_tap (f : ∀ i, X i → Y i) (h : c = (1 - t) • a + t • b) :
    Interp t (tap a f : Read L A) (tap b f) (tap c f) := by
  subst c
  exact interp_of_slide (realizes_tap ..) (realizes_tap ..) (realizes_tap ..)
    (.of_forall fun _ => Body.slide_tap ..)

theorem interp_ticket_shift (p : ProbeRequest L X) (h : c = (1 - t) • a + t • b) :
    Interp t (mk A (p.shift (fun _ => a))) (mk A (p.shift (fun _ => b)))
      (mk A (p.shift (fun _ => c))) := by
  refine Blend.interp ⟨_, _, _, _, _, models_ticket _, models_ticket _, models_ticket _, ?_, ?_⟩
  · subst c
    exact .of_forall fun i => ((Body.Slide.refl (p.P.b i)).shift a b).comap _
  · simp only [Rig.ticket_fee, ProbeRequest.shift, Raw.seed_shift]
    exact Ctx.price_shift_mix _ h

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/ReadPack.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ} {L : ι → Series v}
variable {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)} {B : ∀ i j, Env (Y i j)}

namespace Read

variable [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)]
variable (R S : ∀ i, Read (L i) (A i))

def pack (R : ∀ i, Read (L i) (A i)) :
    Read (Series.pack u L) (fun z => A z.1 z.2) :=
  mk _ (ProbeRequest.pack u (fun i => (R i).rep))

variable [Costs]

section
variable {u R S}
variable {p q : ∀ i, ProbeRequest (L i) (X i)}

theorem ub_mk_pack {d : ι → Asymptotic v}
    (h : ∀ᶠ i in u, (mk (A i) (p i)).UB (mk (A i) (q i)) (d i)) :
    (mk (fun z => A z.1 z.2) (ProbeRequest.pack u p)).UB
      (mk _ (ProbeRequest.pack u q)) (Asymptotic.pack u v d) := by
  intro D _ _ Γ x hx
  obtain ⟨b, Δ, hb, hs, hΔ⟩ := hx.slices_exists
  rw [Ctx.eval_mk hx, Ctx.eval_mk hx,
    ← hb.charge (ProbeRequest.pack u p), ← hb.charge (ProbeRequest.pack u q),
    hs.charge, hs.charge, ← Asymptotic.pack_add]
  apply Asymptotic.pack_mono
  filter_upwards [h, hΔ] with i hi hΔ
  simpa only [Ctx.eval_mk hΔ] using hi hΔ

theorem mk_pack_mono (h : ∀ᶠ i in u, mk (A i) (p i) ≤ mk (A i) (q i)) :
    mk (fun z : ι × κ => A z.1 z.2) (ProbeRequest.pack u p) ≤ mk _ (ProbeRequest.pack u q) := by
  rw [le_iff_ub_zero, ← map_zero (Asymptotic.pack u v)]
  exact ub_mk_pack (h.mono fun _ => ub_zero)

theorem ub_pack {d : ι → Asymptotic v}
    (h : ∀ᶠ i in u, (R i).UB (S i) (d i)) :
    (pack u R).UB (pack u S) (Asymptotic.pack u v d) := by
  unfold pack
  exact ub_mk_pack (by simpa)

theorem pack_mono (h : ∀ᶠ i in u, R i ≤ S i) : pack u R ≤ pack u S := by
  unfold pack
  exact mk_pack_mono (by simpa)

theorem pack_congr (h : ∀ᶠ i in u, R i = S i) : pack u R = pack u S :=
  le_antisymm (pack_mono (h.mono fun _ hi => hi.le)) (pack_mono (h.mono fun _ hi => hi.ge))

end

theorem pack_eq_mk {u : Ultrafilter ι} (R : ∀ i, Read (L i) (A i))
    {p : ∀ i, ProbeRequest (L i) (X i)}
    (h : ∀ᶠ i in u, R i = mk (A i) (p i)) :
    pack u R = mk _ (ProbeRequest.pack u p) := by
  unfold pack
  apply le_antisymm <;> apply mk_pack_mono
  · exact h.mono fun i hi => ((mk_rep _).trans hi).le
  · exact h.mono fun i hi => ((mk_rep _).trans hi).ge

theorem cost_pack : (pack u R).cost = Asymptotic.pack u v (fun i => (R i).cost) := by
  rw [cost, pack, Ctx.eval_mk (Ctx.assigns_base ..)]
  have hs : (Ctx.base (Series.pack u L) (fun z => A z.1 z.2)).Slices
      (fun i => Ctx.base (L i) (A i)) :=
    .of_forall fun _ _ => ⟨rfl,rfl⟩
  rw [hs.charge]
  rfl

theorem pack_sup : pack u (fun i => R i ⊔ S i) = pack u R ⊔ pack u S := by
  rw [pack_eq_mk (p := fun i => (R i).rep.join (S i).rep)]
  · rw [pack, pack, ← mk_join]
  · exact .of_forall fun i => by rw [mk_join, mk_rep, mk_rep]

theorem pack_bot : pack u (fun i => (⊥ : Read (L i) (A i))) = ⊥ := by
  rw [pack_eq_mk (p := fun i => ProbeRequest.empty (L i) (X i))]
  · exact mk_empty
  · exact .of_forall fun _ => mk_empty.symm

theorem pack_finset_sup {μ : Type*} (s : Finset μ) (R : μ → ∀ i, Read (L i) (A i)) :
    pack u (fun i => s.sup (fun k => R k i)) = s.sup (fun k => pack u (R k)) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sup_empty, pack_bot]
  | @insert j s hj ih => simp only [Finset.sup_insert, pack_sup, ih]

theorem pack_tapSeq (a : ι → κ → Plane) (f : ∀ i j, X i j → Y i j) :
    pack u (fun i => (tapSeq (a i) (f i) : Read (L i) (A i))) =
      tapSeq (fun z : ι × κ => a z.1 z.2) (fun z : ι × κ => f z.1 z.2) :=
  pack_eq_mk (p := fun i => ProbeRequest.tap (a i) (f i)) _ (.of_forall fun _ => rfl)

theorem pack_tap (a : Plane) (f : ∀ i j, X i j → Y i j) :
    pack u (fun i => (tap a (f i) : Read (L i) (A i))) =
      tap a (fun z : ι × κ => f z.1 z.2) :=
  pack_tapSeq ..

theorem pack_raise {t : ℝ} (ht : 0 ≤ t) :
    pack u (fun i => (R i).raise t) = (pack u R).raise t := by
  conv_rhs => rw [pack, raise_mk ht]
  simp only [raise, pack_sup, pack_tap]
  exact congrArg (fun p => _ ⊔ p)
    (pack_eq_mk (p := fun i => (R i).rep.shift (fun _ => up t)) _ (.of_forall fun _ => rfl))

variable {u}

theorem pack_comap [∀ i j, Finite (Y i j)] [∀ i j, Nonempty (Y i j)]
    {f : ∀ i j, Y i j → X i j}
    (hf : ∀ᶠ i in u, ∀ᶠ j in v, (B i j).Local (A i j) (f i j)) :
    pack u (fun i => ((R i).comap (f i) : Read (L i) (B i))) =
      (pack u R).comap (fun z => f z.1 z.2) := by
  conv_rhs => rw [pack]
  rw [comap_mk ((eventually_tensor ..).mpr hf)]
  exact pack_eq_mk (p := fun i => (R i).rep.comap (f i)) _
    (hf.mono fun i hi => by rw [← comap_mk hi, mk_rep])

variable {R S}

theorem models_pack [∀ i j, Finite (Y i j)] [∀ i j, Nonempty (Y i j)]
    {r : ∀ i, Rig (L i) (X i) (B i)} (h : ∀ᶠ i in u, (R i).Models (r i)) :
    (pack u R).Models (Rig.pack u r) := by
  intro D _ _ Γ x hx
  obtain ⟨b, Δ, hb, hs, hΔ⟩ := hx.slices_exists
  rw [pack, Ctx.eval_mk hx, ← hb.charge, ← hb.run, ← hb.price,
      hs.charge, (hs.run r x).price, hs.price]
  have hf : (Rig.pack u r).fee = Asymptotic.pack u v (fun i => (r i).fee) := rfl
  rw [hf, ← Asymptotic.pack_sub, ← Asymptotic.pack_sub]
  apply Asymptotic.pack_congr
  filter_upwards [h, hΔ] with i hi hΔ
  have k := hi hΔ
  exact k

theorem realizes_pack {b : ∀ i j, Body ((L i).lab j) (X i j)}
    (h : ∀ᶠ i in u, (R i).Realizes (b i)) :
    (pack u R).Realizes (fun z => b z.1 z.2) := by
  have he : Rig.pack u (fun i => Rig.basic (b i)) = Rig.basic (fun z => b z.1 z.2) := by
    simp [Rig.pack, Rig.basic, ← Pi.zero_def]
  rw [← models_basic, ← he]
  exact models_pack (h.mono fun _ => models_basic.mpr)

theorem blend_pack (u : Ultrafilter ι) {Rm : ∀ i, Read (L i) (A i)} {t : ℝ}
    (k : ∀ i, Blend t (R i) (S i) (Rm i)) :
    Nonempty (Blend t (pack u R) (pack u S) (pack u Rm)) := by
  refine ⟨⟨_, _, _, _, _,
    models_pack (r := fun i => (k i).r₀) (.of_forall fun i => (k i).h₀),
    models_pack (r := fun i => (k i).r₁) (.of_forall fun i => (k i).h₁),
    models_pack (r := fun i => (k i).rm) (.of_forall fun i => (k i).hm),
    (eventually_tensor ..).mpr (.of_forall fun i => (k i).slide), ?_⟩⟩
  simp only [← map_smul, ← map_add]
  exact Asymptotic.pack_congr (.of_forall fun i => (k i).fee)

theorem interp_pack {Rm : ∀ i, Read (L i) (A i)} {t : ℝ}
    (h : ∀ᶠ i in u, Interp t (R i) (S i) (Rm i)) :
    Interp t (pack u R) (pack u S) (pack u Rm) := by
  intro ε hε
  have pick (i : ι) :
      ∃ a b c, Nonempty (Blend t a b c) ∧ (Interp t (R i) (S i) (Rm i) →
        a.UB (R i) (Asymptotic.const v ε) ∧ b.UB (S i) (Asymptotic.const v ε) ∧
        (Rm i).UB c (Asymptotic.const v ε)) := by
    by_cases k : Interp t (R i) (S i) (Rm i)
    · obtain ⟨_,_,_,h1,h2⟩ := k ε hε
      exact ⟨_,_,_,h1,fun _ => h2⟩
    · exact ⟨_,_,_,blend_refl t (R i),fun hk => (k hk).elim⟩
  choose a b c hb hq using pick
  rw [← Asymptotic.pack_const_const u v]
  exact ⟨_,_,_, blend_pack u (fun i => (hb i).some),
    ub_pack (h.mono fun i k => (hq i k).1),
    ub_pack (h.mono fun i k => (hq i k).2.1),
    ub_pack (h.mono fun i k => (hq i k).2.2)⟩

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/ProbeAngular.lean -/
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
open MeasureTheory Topology

private theorem separator_point (h : I.Split J K) (p q M ε : ℝ) (hε : 0 < ε) :
    ∃ a, (∀ r ∈ J, temp r a ≤ 0) ∧
      K.width (fun r => max (q - (p + temp r a)) 0) * M ≤ ε := by
  let a (n : ℕ) : Plane := (n : ℝ) • !₂[1,-K.lo]
  have ht n r : temp r (a n) = n * (r-K.lo) := by
    unfold a
    rw [temp_smul]
    simp [temp, sub_eq_add_neg]
  let f n r := max (q - (p + temp r (a n))) 0
  have hd : Tendsto (fun n => K.width (f n)) atTop (𝓝 0) := by
    unfold Sector.width
    rw [← integral_zero (G := ℝ) (μ := slopeVol.restrict K)]
    refine tendsto_integral_of_dominated_convergence (fun _ => max (q-p) 0)
      (fun n => (show Continuous (f n) from (continuous_const.sub (continuous_const.add (continuous_temp (a n)))).max continuous_const).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem K.measurableSet] with r hr
      unfold f
      rw [Real.norm_of_nonneg (le_max_right ..), ht]
      have hb : 0 ≤ (n:ℝ) * (r-K.lo) :=
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hr.1)
      exact max_le_max (by linarith) le_rfl
    · have he : ∀ᵐ r ∂slopeVol, r ≠ K.lo := by simp [ae_iff]
      filter_upwards [ae_restrict_mem K.measurableSet, ae_restrict_of_ae he] with r hr ne
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const
        (sub_pos.mpr (lt_of_le_of_ne hr.1 ne.symm))).eventually (eventually_ge_atTop (q-p))]
        with n hn
      unfold f
      rw [ht, max_eq_right (by linarith)]
  obtain ⟨n,hn⟩ := ((hd.mul_const M).eventually
    (ge_mem_nhds (by simpa using hε))).exists
  refine ⟨a n, fun r hr => ?_,hn⟩
  rw [ht]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (sub_nonpos.mpr (hr.2.trans h.2.1.le))

variable [Costs]
variable {P Q : Probe L I X}

theorem separator (P Q : Probe L I X) (h : I.Split J K) (ε : ℝ) (hε : 0 < ε) :
    ∃ s, ((P.res J).shiftSeq s ≤ P.res J) ∧
      (Q.res K).defect ((P.res K).shiftSeq s) ≤ Asymptotic.const u ε := by
  obtain ⟨p,hp⟩ := (P.res K).exists_tapSeq_le
  obtain ⟨q,hq⟩ := (Q.res K).exists_le_tapSeq
  choose s hs hd using fun i =>
    separator_point h (p i) (q i) (Real.log (Nat.card (X i))) ε hε
  refine ⟨s, ?_, (defect_mono hq (shiftSeq_le_shiftSeq_iff.mpr hp)).trans ?_⟩
  · apply le_trans _ (shiftSeq_zero _).le
    exact shiftSeq_mono _ (.of_forall fun i r hr => by simpa using hs i r hr)
  · rw [shiftSeq_tapSeq, defect_tapSeq, ← Asymptotic.mk_const]
    exact Asymptotic.monotone_mk fun i => by simpa using hd i

theorem defect_two_stage (hle : P ≤ Q) (s : ι → Plane) :
    Q.defect P = Q.defect (P.shiftSeq s ⊔ P) +
      (Q.shiftSeq s).defect (Q ⊔ P.shiftSeq s) := by
  have h : (Q.shiftSeq s).defect Q = (P.shiftSeq s).defect P :=
    le_antisymm (displacement_le _ _ _) (displacement_le _ _ _)
  rw [defect_of_ge hle]
  unfold defect at *
  rw [sup_left_comm Q, sup_eq_left.mpr hle, sup_left_comm (Q.shiftSeq s),
    sup_eq_left.mpr (shiftSeq_le_shiftSeq_iff.mpr hle),
    sup_comm (P.shiftSeq s) Q, sup_comm Q (Q.shiftSeq s)]
  linear_combination (norm := abel) -h

theorem add_defect_le (hle : P ≤ Q) (h : I.Split J K) :
    (Q.res J).defect (P.res J) + (Q.res K).defect (P.res K) ≤ Q.defect P := by
  refine Asymptotic.le_of_forall_le_add_const fun ε hε => ?_
  obtain ⟨s,hj,hk⟩ := separator P Q h ε hε
  rw [defect_two_stage hle s, add_assoc]
  refine add_le_add ?_ ?_
  · simpa only [res_sup _ _ h.left_le, res_shiftSeq _ _ h.left_le, sup_eq_right.mpr hj]
      using defect_res_le Q (P.shiftSeq s ⊔ P) h.left_le
  · refine le_trans ?_ (add_le_add (defect_res_le _ _ h.right_le) hk)
    rw [← defect_shiftSeq (Q.res K) (P.res K) s, res_sup _ _ h.right_le,
      res_shiftSeq _ _ h.right_le, res_shiftSeq _ _ h.right_le]
    apply le_trans (defect_triangle _ (Q.res K ⊔ (P.res K).shiftSeq s) _)
    rw [defect_of_ge le_sup_right]
    exact le_rfl

theorem len_split (P : Probe L I X) (h : I.Split J K) :
    P.len = (P.res J).len + (P.res K).len := by

  let d (Q : Probe L I X) := Q.len - ((Q.res J).len + (Q.res K).len)
  have hm : Monotone d := by
    intro P Q hle
    unfold d
    have hadd := add_defect_le hle h
    rw [defect_of_ge hle, defect_of_ge (res_mono h.left_le hle),
      defect_of_ge (res_mono h.right_le hle)] at hadd
    linear_combination (norm := (abel_nf; exact le_rfl)) hadd
  have hz s : d (tapSeq s) = 0 := by
    unfold d
    rw [sub_eq_zero, res_tapSeq _ h.left_le, res_tapSeq _ h.right_le]
    simp only [len_tapSeq, ← Asymptotic.mk_add, h.dot, add_mul]
  obtain ⟨s,hs⟩ := P.exists_tapSeq_le
  obtain ⟨t,ht⟩ := P.exists_le_tapSeq
  exact sub_eq_zero.mp <| le_antisymm ((hm ht).trans (hz _).le) ((hz _).ge.trans (hm hs))

theorem len_bisect (P : Probe L I X) (h : I.Bisect J K) :
    P.len = (P.res J).len + (P.res K).len :=
  h.elim (len_split _) fun s => (len_split P s).trans (add_comm ..)

theorem len_partition (P : Probe L I X) {p : Finset Sector} (h : I.Partition p) :
    P.len = ∑ J ∈ p, (P.res J).len := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  exact (h.sum (fun I => (mk I P).len)
    (fun _ _ _ s => by rw [len_split _ s, ← mk_res _ s.left_le, ← mk_res _ s.right_le])).trans
      (Finset.sum_congr rfl fun _ hj => by rw [← mk_res _ (h.le hj)])

theorem defect_partition (P Q : Probe L I X) {p : Finset Sector} (h : I.Partition p) :
    P.defect Q = ∑ J ∈ p, (P.res J).defect (Q.res J) := by
  rw [defect, len_partition _ h, len_partition Q h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ hj => ?_
  rw [res_sup _ _ (h.le hj)]
  rfl

theorem le_partition {p : Finset Sector} (h : I.Partition p) :
    P ≤ Q ↔ ∀ J ∈ p, P.res J ≤ Q.res J := by
  simp only [← defect_eq_zero]
  rw [defect_partition _ _ h]
  exact Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => defect_nonneg _ _)

theorem le_bisect (h : I.Bisect J K) :
    P ≤ Q ↔ P.res J ≤ Q.res J ∧ P.res K ≤ Q.res K := by
  rw [le_partition h.pair]
  simp

theorem le_split (h : I.Split J K) :
    P ≤ Q ↔ P.res J ≤ Q.res J ∧ P.res K ≤ Q.res K :=
  le_bisect h.bisect

theorem defect_local (h : J ≤ I) (hout : ∀ K ≤ I, J.Apart K → P.res K ≤ Q.res K) :
    P.defect Q = (P.res J).defect (Q.res J) := by
  induction h using Sector.subsector_induction with
  | self => simp
  | @split I I' K s h _ ih =>
    rw [defect_partition _ _ s.pair, Finset.sum_pair s.apart.ne,
      defect_eq_zero.mpr (hout K s.right_le (s.apart.mono h le_rfl)), add_zero, ih,
      res_res _ s.left_le h, res_res _ s.left_le h]
    intro U hu ha
    rw [res_res _ s.left_le hu, res_res _ s.left_le hu]
    exact hout U (hu.trans s.left_le) ha

theorem le_of_res (h : J ≤ I) (h₁ : P.res J ≤ Q.res J)
    (h₂ : ∀ K ≤ I, J.Apart K → P.res K ≤ Q.res K) :
    P ≤ Q := by
  rwa [← defect_eq_zero, defect_local h h₂, defect_eq_zero]

theorem eq_of_res (h : J ≤ I) (h₁ : P.res J = Q.res J)
    (h₂ : ∀ K ≤ I, J.Apart K → P.res K = Q.res K) :
    P = Q :=
  le_antisymm
    (le_of_res h h₁.le (fun K k a => (h₂ K k a).le))
    (le_of_res h h₁.ge (fun K k a => (h₂ K k a).ge))

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/ProbeSplice.lean -/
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

theorem patch_le (P : Probe L J X) (Q : Probe L I X) (h : J ≤ I) : P.patch Q ≤ Q :=
  fun _ _ hx => (has_patch h).mpr ⟨0,has_zero, by simpa using hx⟩

theorem res_patch (P : Probe L J X) (Q : Probe L I X) (h : J ≤ I) :
    (P.patch Q).res J = P ⊓ Q.res J := by
  refine ext fun W x => ?_
  rw [has_res h, has_patch h, has_inf]
  simp only [has_res h]
  constructor
  · rintro ⟨ht,y,hp,hq⟩
    exact ⟨y,hp,ht.sub hp.typed,hq⟩
  · rintro ⟨y,hp,ht,hq⟩
    exact ⟨by simpa using ht.add hp.typed, y,hp,hq⟩

theorem len_patch (P : Probe L J X) (Q : Probe L I X) (h : J ≤ I) :
    (P.patch Q).len = Q.len - (Q.res J).len + ((P.patch Q).res J).len := by
  have ha : P.ask Q (fun _ => .id _) = P ⊔ Q.res J := by
    refine ext fun W x => ?_
    rw [has_ask_id h, has_sup, has_res h]
    exact ⟨fun hx => ⟨hx.1,hx.1.typed,hx.2⟩, fun hx => ⟨hx.1,hx.2.2⟩⟩
  rw [res_patch _ _ h]
  have add : (P ⊔ Q.res J).len + (P.patch Q).len = P.len + Q.len := by
    rw [← ha]
    exact len_ask_add_tr _ _ _ h
  linear_combination (norm := abel) add - len_sup_add_len_inf P (Q.res J)

theorem res_patch_bisect (P : Probe L J X) (Q : Probe L I X) (h : I.Bisect J K) :
    (P.patch Q).res K = Q.res K := by
  apply eq_of_len (res_mono h.right_le (patch_le _ _ h.left_le))
  have e := len_patch P Q h.left_le
  rw [len_bisect _ h, len_bisect Q h, add_sub_cancel_left, add_comm] at e
  exact add_right_cancel e

omit [Costs] in
theorem res_surjective (h : J ≤ I) :
    Function.Surjective (fun P : Probe L I X => P.res J) :=
  fun P => ⟨mk I P.rep, (mk_res _ h).symm.trans (mk_rep P)⟩

theorem splice (P : Probe L J X) (Q : Probe L K X) (h : I.Bisect J K) :
    ∃ R : Probe L I X, R.res J = P ∧ R.res K = Q := by
  obtain ⟨P,rfl⟩ := res_surjective h.left_le P
  obtain ⟨Q,rfl⟩ := res_surjective h.right_le Q
  refine ⟨(P.res J).patch ((Q.res K).patch (P ⊔ Q)), ?_, ?_⟩
  · rw [res_patch _ _ h.left_le, res_patch_bisect _ _ h.symm]
    exact inf_eq_left.mpr (res_mono h.left_le le_sup_left)
  · rw [res_patch_bisect _ _ h, res_patch _ _ h.right_le]
    exact inf_eq_left.mpr (res_mono h.right_le le_sup_right)

theorem surgery (P : Probe L J X) (Q : Probe L I X) (h : J ≤ I) :
    ∃ R : Probe L I X, R.res J = P ∧ ∀ K ≤ I, J.Apart K → R.res K = Q.res K := by
  induction h using Sector.subsector_induction with
  | self => exact ⟨P,res_self _,fun _ k ha => (ha.symm.not_le k).elim⟩
  | @split I I' K s h he ih =>
    obtain ⟨R,rj,rk⟩ := ih (Q.res I')
    obtain ⟨S,si,sk⟩ := splice R (Q.res K) s
    refine ⟨S, by rw [← res_res _ s.left_le h, si, rj], fun U hu ha => ?_⟩
    rcases he U hu ha with hu' | hu'
    · rw [← res_res _ s.left_le hu', si, rk _ hu' ha, res_res _ s.left_le hu']
    · rw [← res_res _ s.right_le hu', sk, res_res _ s.right_le hu']

theorem res_inf (P Q : Probe L I X) (h : J ≤ I) :
    (P ⊓ Q).res J = P.res J ⊓ Q.res J := by
  refine le_antisymm (le_inf (res_mono h inf_le_left) (res_mono h inf_le_right)) ?_
  obtain ⟨R,rj,rk⟩ := surgery (P.res J ⊓ Q.res J) (P ⊓ Q) h
  rw [← rj]
  exact res_mono h (le_inf
    (le_of_res h (rj.le.trans inf_le_left) (fun K k ha =>
      (rk K k ha).le.trans (res_mono k inf_le_left)))
    (le_of_res h (rj.le.trans inf_le_right) (fun K k ha =>
      (rk K k ha).le.trans (res_mono k inf_le_right))))

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/ProbeFocus.lean -/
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

/- OAI/NumberTheory/Beal/ProbeCalculus/ProbePack.lean -/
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
