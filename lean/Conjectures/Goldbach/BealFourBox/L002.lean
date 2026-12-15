import Mathlib
import Conjectures.Goldbach.BealFourBox.L000
import Conjectures.Goldbach.BealFourBox.L001

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.ProbeCalculus.ReadInterpolation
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
instance (p : Blend t R₀ R₁ Rm) (i : ι) : Finite (p.Y i) := p.fin i
instance (p : Blend t R₀ R₁ Rm) (i : ι) : Nonempty (p.Y i) := p.ne i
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
  cases R using Read.ind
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

-- OAI.NumberTheory.Beal.ProbeCalculus.ReadPack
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

-- OAI.NumberTheory.Beal.ProbeCalculus.ProbeBasic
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

-- OAI.NumberTheory.Beal.ProbeCalculus.ProbeElementary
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

-- OAI.NumberTheory.Beal.ProbeCalculus.ProbeLinear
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

-- OAI.NumberTheory.Beal.ProbeCalculus.ProbeLattice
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
        · rw [Finset.sum_cons, Function.update_self, Finset.sum_congr rfl he, hs, add_sub_cancel]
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

-- OAI.NumberTheory.Beal.ProbeCalculus.ProbePort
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
    (P.port I).A i = (Env.atom I (X i)).prod (P.B i) := rfl
@[simp] theorem port_b (P : Raw L X) (I : Sector) : (P.port I).b = P.b := rfl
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

-- OAI.NumberTheory.Beal.ProbeCalculus.ProbeValuation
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

-- OAI.NumberTheory.Beal.ProbeCalculus.ProbeDefect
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

-- OAI.NumberTheory.Beal.ProbeCalculus.ProbeTap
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

-- OAI.NumberTheory.Beal.ProbeCalculus.ProbeShift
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

-- OAI.NumberTheory.Beal.ProbeCalculus.ProbeDisplacement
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
instance {K : PriceModel} {X : Type} (p : Entry K X) : Finite p.Y := p.fin
instance {K : PriceModel} {X : Type} (p : Entry K X) : AddCommGroup p.Y := p.grp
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

-- OAI.NumberTheory.Beal.ProbeCalculus.ProbeRestriction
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

-- OAI.NumberTheory.Beal.ProbeCalculus.ProbeAngular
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
      (fun n => (show Continuous (f n) by unfold f; simp only [ht]; fun_prop).aestronglyMeasurable)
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

-- OAI.NumberTheory.Beal.ProbeCalculus.ProbeSplice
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

-- OAI.NumberTheory.Beal.ProbeCalculus.ProbePull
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
