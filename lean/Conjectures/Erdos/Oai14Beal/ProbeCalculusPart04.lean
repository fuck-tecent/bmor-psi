import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart03
import Conjectures.Erdos.Oai14Beal.Projection

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/ProbeCalculus/ReadLogic.lean -/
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

instance instNumberTheoryBealProbeCalculusReadLogicProbeRequestfin : OAI.fieldType (@ProbeRequest.fin) := @ProbeRequest.fin
instance instNumberTheoryBealProbeCalculusReadLogicProbeRequestgrp : OAI.fieldType (@ProbeRequest.grp) := @ProbeRequest.grp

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
  induction R using Read.ind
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
  induction R using Read.ind
  obtain ⟨ha,hs⟩ := sees_mk.mp hx
  exact sees_mk.mpr ⟨ha.congr h, hs.congr (h.mono fun _ hi => by rw [hi])⟩

theorem sees_const (W : World L) (R : Read L A) (f : ∀ i, X i) :
    W.Sees R (fun i _ => f i) := by
  induction R using Read.ind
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

/- OAI/NumberTheory/Beal/ProbeCalculus/ReadEvaluation.lean -/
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
  induction S using Read.ind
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

/- OAI/NumberTheory/Beal/ProbeCalculus/ReadBounds.lean -/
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

@[simp] theorem base_A (L : Series u) (A : ∀ i, Env (X i)) (i : ι) :
    (base L A).A i = A i := rfl

@[simp] theorem base_b (L : Series u) (A : ∀ i, Env (X i)) (i : ι) :
    (base L A).b i = Body.tap (L.lab i) 0 id := rfl

variable [Costs]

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

/- OAI/NumberTheory/Beal/ProbeCalculus/ReadComap.lean -/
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

/- OAI/NumberTheory/Beal/ProbeCalculus/ReadProduct.lean -/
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
  simp only [prod_b, base_b, Body.comap_tap, Function.id_comp, ← Body.tap_pair]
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
  rw [sup_comm, eval_sup_right hx hy, eval_left hx (hy.ext (Δ.request_ext T.rep y)),
    (add_comm)]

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
  simp only [pi_b, base_b, Body.comap_tap, Function.id_comp]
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

/- OAI/NumberTheory/Beal/ProbeCalculus/ReadFresh.lean -/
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
