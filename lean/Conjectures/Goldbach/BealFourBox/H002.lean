import Mathlib
import Conjectures.Goldbach.BealFourBox.B000
import Conjectures.Goldbach.BealFourBox.B007
import Conjectures.Goldbach.BealFourBox.B013
import Conjectures.Goldbach.BealFourBox.F001
import Conjectures.Goldbach.BealFourBox.H000
import Conjectures.Goldbach.BealFourBox.H001

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Jets.Place
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.Transcendence.Arith NumberField Filter OAI.NumberTheory.ABC.Witt
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (b : Budget v.resPrime) {P : Prism v.resPrime K}
structure Placed (C : Coeff Z.U P.R (X Z b)) : Prop where
  compatibility (x : 𝓞 K) :
    ∀ᶠ j in Z.U, C.rep (P.of x) j = lit Z b j (modO _ x)
  teich {x} (hx : P.isTeich x) (hne : x ≠ 0) :
    ∃ z : ℂ_[(v.resPrime.val)], ‖z‖ ≤ 1 ∧ z ≠ 0 ∧
      (∀ i, P.w i x = ((v.resPrime.val):ℝ)^(2*b.n) * (-Real.log ‖z‖)) ∧
      ∀ᶠ j in Z.U, C.rep x j = Over.l (W.teich (Red.mk (v.resPrime.val) (Z.sec z j)))
  eta (s : ℕ) (τ : Gal(K/ℚ)) :
    ∀ᶠ j in Z.U, listen Z b s τ j (C.rep (P.eta (s, emb v τ)) j) = 0
private def sectionHom : OC v.resPrime →+* (GermRing (Z.U.toFilter)) Z.R where
  toFun x := (GermRing.mk (Z.U.toFilter)) (Z.sec x)
  map_one' := by
    rw [← map_one (GermRing.mk (Z.U.toFilter)), GermRing.eq]
    exact Eventually.of_forall Z.sec_one
  map_zero' := by
    rw [GermRing.eq_zero]
    exact Eventually.of_forall Z.sec_zero
  map_add' x y := by
    rw [← map_add, GermRing.eq]
    exact Z.sec_add x.property y.property
  map_mul' x y := by
    rw [← map_mul, GermRing.eq]
    exact Z.sec_mul x.property y.property
private def sectionRed (k : ℕ) :
    OC v.resPrime →+* (GermRing (Z.U.toFilter)) (fun j => Red k (Z.R j)) :=
  (GermRing.map (fun _ => Red.mk k)).comp (sectionHom Z)
private lemma sectionRed_def (k : ℕ) (x : OC v.resPrime) :
    sectionRed Z k x = (GermRing.mk (Z.U.toFilter)) (fun j => Red.mk k (Z.sec x j)) :=
  GermRing.map_mk _ _
private structure PlacedGerm (φ : P.R →+* (GermRing (Z.U.toFilter)) (X Z b)) : Prop where
  of (x : 𝓞 K) : φ (P.of x) = (GermRing.mk (Z.U.toFilter)) (fun _ => Over.r x)
  teich {x} (hx : P.isTeich x) :
    ∃ z : OC v.resPrime, φ x = (GermRing.mk (Z.U.toFilter)) (fun j => Over.l (W.teich (Red.mk (v.resPrime.val) (Z.sec z j)))) ∧
      ∀ σ, P.ev (0, σ) x = (z : ℂ_[(v.resPrime.val)]) ^ ((v.resPrime.val) ^ (2*b.n))
private theorem exists_germ (h : P.Lifts) : ∃ φ, PlacedGerm (P := P) Z b φ := by
  let o : 𝓞 K →+* (GermRing (Z.U.toFilter)) (X Z b) := ((GermRing.mk (Z.U.toFilter))).comp (RingHom.pi (fun _ => Over.r))
  let f : WittVector (v.resPrime.val) ((GermRing (Z.U.toFilter)) (fun j => Red (v.resPrime.val) (Z.R j))) →+* (GermRing (Z.U.toFilter)) (X Z b) :=
    (GermRing.map (fun _ => Over.l)).comp GermRing.witt
  obtain ⟨φ,ho,ht⟩ := h.lift (2*b.n) (GermRing.cast_zero (fun _ => Red.cast_self))
    (sectionRed Z (v.resPrime.val)) o f
  refine ⟨φ, ho, fun {x} hx => ?_⟩
  obtain ⟨z,hz,he⟩ := ht x hx
  refine ⟨z,?_,he⟩
  unfold f at hz
  rw [hz, sectionRed_def, RingHom.comp_apply, GermRing.witt_teich, GermRing.map_mk]
private def evalHom (i : Slot v.resPrime K) : P.R →+* (GermRing (Z.U.toFilter)) (Q Z b) :=
  (sectionRed Z ((v.resPrime.val)^b.n)).comp ((P.ev i).codRestrict (OC v.resPrime) (P.norm_ev_le_one i))
private lemma evalHom_def (i : Slot v.resPrime K) (x : P.R) :
    evalHom Z b i x = (GermRing.mk (Z.U.toFilter)) (fun j => Red.mk _ (Z.sec (P.ev i x) j)) :=
  sectionRed_def Z _ _
private lemma eval_germ (h : P.Lifts) {φ} (hφ : PlacedGerm (P := P) Z b φ)
    (s : ℕ) (τ : Gal(K/ℚ)) :
    (GermRing.map (listen Z b s τ)).comp φ = evalHom Z b (s, emb v τ) := by
  apply h.hom_ext
  · refine ⟨b.n, ?_⟩
    rw [← Nat.cast_pow]
    exact GermRing.cast_zero (fun _ => Red.cast_self)
  · intro x
    rw [RingHom.comp_apply, hφ.of, GermRing.map_mk, evalHom_def, P.ev_of, GermRing.eq]
    refine Eventually.of_forall fun j => ?_
    rw [listen_r, branch_def, emb_apply, ← Z.sec_embedding]
    rfl
  · intro x hx
    obtain ⟨z,hz,he⟩ := hφ.teich hx
    have he' : P.ev (s, emb v τ) x = (z : ℂ_[(v.resPrime.val)]) ^ ((v.resPrime.val) ^ (2*b.n+s)) := by
      rw [pow_add, pow_mul, ← he (emb v τ)]
      simpa only [zero_add] using P.teich_consistent hx 0 s (emb v τ) (emb v τ)
    rw [RingHom.comp_apply, hz, GermRing.map_mk, evalHom_def, he', GermRing.eq]
    filter_upwards [Z.sec_pow z.property ((v.resPrime.val)^(2*b.n+s))] with j hj
    rw [listen_l, late, W.late_teich, hj]
theorem place (h : P.Lifts) : ∃ C, Placed (P := P) Z b C := by
  obtain ⟨φ,hφ⟩ := exists_germ Z b h
  choose f hf using fun x => GermRing.surj _ (φ x)
  let C : Coeff Z.U P.R (X Z b) := {
    rep := f
    one := (GermRing.eq (y := 1)).mp (by rw [hf, map_one, map_one])
    add := fun x y => (GermRing.eq (y := f x + f y)).mp (by rw [hf, map_add, map_add, hf, hf])
    mul := fun x y => (GermRing.eq (y := f x * f y)).mp (by rw [hf, map_mul, map_mul, hf, hf])
  }
  refine ⟨C, ⟨?_, ?_, ?_⟩⟩
  · intro x
    simpa only [lit_modO] using GermRing.eq.mp ((hf _).trans (hφ.of x))
  · intro x hx hne
    obtain ⟨z,hz,he⟩ := hφ.teich hx
    refine ⟨z, z.property, ?_, ?_, GermRing.eq.mp ((hf _).trans hz)⟩
    · intro h0
      exact P.teich_ne hx hne (0, emb v 1)
        (by rw [he, h0, zero_pow (pow_ne_zero _ v.resPrime.prop.ne_zero)])
    · intro i
      rw [P.teich_w hx i (0, i.2), Prism.w, he, norm_pow, Real.log_pow]
      simp
  · intro s τ
    have := DFunLike.congr_fun (eval_germ Z b h hφ s τ) (P.eta (s, emb v τ))
    rw [RingHom.comp_apply, ← hf, GermRing.map_mk, evalHom_def,
      P.ev_eta_self, GermRing.eq] at this
    simpa using this
end OAI.NumberTheory.Beal.Jets.Build
end
end

-- OAI.NumberTheory.Beal.Jets.Main
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter OAI.NumberTheory.ABC.Witt
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)
variable {k s : ℕ}
open Over
private lemma has_focus_sup {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {A Y : ι → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    {I J : Sector} (h : J ≤ I)
    {D : Type} (s : Finset D) (P : BProbe L J Y)
    (f : D → ∀ i, A i →+ Y i) {W : World L} {x : W.Val A} :
    W.Has ((s.sup (fun d => P.pull (f d))).raw.focus I 0) x ↔
      W.Has (Probe.tap 0 : Probe L I _) x ∧
      ∀ d ∈ s, W.Has (P.raw.focus I 0) (fun i ω => f d i (x i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Probe.focus_tap _ h]
  | @insert d s _ ih =>
    rw [Finset.sup_insert, BProbe.raw_sup, Probe.focus_sup _ _ _ h, World.has_sup, ih,
      BProbe.raw_pull, ← Probe.pull_focus _ _ _ h, World.has_pull,
      Finset.forall_mem_insert, and_and_and_comm, and_self]
def mainProbe (I : Sector) (g : Strip b) : BProbe Z.series I (X Z b) :=
  Finset.univ.sup (fun i => (base Z hκ b I g).pull (fun _ => proj i))
variable {Z b hκ} {I J : Sector} {Ω : World Z.series} {g : Strip b}
variable {x y : Ω.Val (X Z b)}
lemma tracks_main : Tracks ((mainProbe Z hκ b) I) :=
  tracks_finset_sup _ (fun _ => (((deep Z hκ b le_rfl)).tracks I).pull _)
lemma has_focus_main (h : J ≤ I) :
    Ω.Has (((mainProbe Z hκ b) J g).raw.focus I 0) x ↔
      Ω.Has (Probe.tap 0 : Probe Z.series I _) x ∧
      ∀ i, Ω.Has (((base Z hκ b) J g).raw.focus I 0) (fun j ω => proj i (x j ω)) := by
  rw [mainProbe, has_focus_sup h]
  simp
lemma has_main :
    Ω.Has ((mainProbe Z hκ b) I g).raw x ↔
      Ω.Has (Probe.tap 0 : Probe Z.series I _) x ∧
      ∀ i, Ω.Has ((base Z hκ b) I g).raw (fun j ω => proj i (x j ω)) := by
  simpa only [Probe.focus_self] using
    has_focus_main (hκ := hκ) (J := I) (x := x) (g := g) le_rfl
lemma cap_main :
    ((mainProbe Z hκ b) I g).cap = b.n * (Module.finrank ℚ K * g.area) := by
  let P := Probe.pi (fun _ : Ix K => ((base Z hκ b) I g).raw)
  have e : ((mainProbe Z hκ b) I g).raw = P.pull 0 (fun _ => equiv.toAddMonoidHom) := by
    unfold P
    apply le_antisymm <;> refine Probe.le_iff.mpr (fun W z => ?_) <;>
      rw [World.has_pull, World.has_pi, has_main] <;> exact id
  have hp : Probe.tap 0 ≤ P := Probe.le_iff.mpr (fun W z hz =>
    World.has_tap.mpr ⟨hz.typed, World.at_pi.mpr (fun i =>
      (World.has_tap.mp ((World.has_pi.mp hz i).mono ((base Z hκ b) I g).floor)).2)⟩)
  have c : ((mainProbe Z hκ b) I g).cap = ∑ _i : Ix K, ((base Z hκ b) I g).cap := by
    apply BProbe.scale_inj Z.U I
    rw [BProbe.scale_cap, e, ← Probe.cap_zero,
      Probe.cap_pull_of_surjective _ _ hp (Eventually.of_forall (fun _ => equiv.surjective)),
      Probe.cap_zero, map_sum]
    simp only [P, Probe.len_pi, BProbe.scale_cap]
  rw [c, Finset.sum_const, base, Project.cap]
  simp [Ix, mul_left_comm]
lemma has_main_mul (hx : Ω.Has ((mainProbe Z hκ b) I g).raw x) (y : ∀ j, X Z b j) :
    Ω.Has ((mainProbe Z hκ b) I g).raw (fun j ω => y j * x j ω) := by
  obtain ⟨ht,hb⟩ := has_main.mp hx
  refine has_main.mpr ⟨BProbe.tap_map ht _, fun i => ?_⟩
  refine (World.has_sum (d := Finset.univ) (fun k _ =>
    ((deep Z hκ b le_rfl)).has_mul (fun j => proj i (y j * r (basis K k))) (hb k))).congr
    (Eventually.of_forall (fun j => funext fun ω => ?_))
  rw [proj_mul_left, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)
lemma stable_main (z : ∀ j, X Z b j) :
    ((mainProbe Z hκ b) I g).pull (fun j => .mulLeft (z j)) ≤ (mainProbe Z hκ b) I g :=
  BProbe.le_iff.mpr fun _ _ hx =>
    BProbe.has_pull.mpr ⟨hx.mono ((mainProbe Z hκ b) I g).floor, has_main_mul hx z⟩
lemma gate_main (a : Angle) {f g h : Strip b} (he : Strip.Gate a f g h)
    (hx : Ω.Has ((mainProbe Z hκ b) a.left f).raw x) (hy : Ω.Has ((mainProbe Z hκ b) a.right g).raw y) :
    Ω.Has (((mainProbe Z hκ b) a.mid h).raw.focus a.all 0) (x * y) := by
  refine (has_focus_main a.mid_le).mpr ⟨?_, fun i => ?_⟩
  · obtain ⟨tx,ax⟩ := World.has_tap.mp (has_main.mp hx).1
    obtain ⟨ty,ay⟩ := World.has_tap.mp (has_main.mp hy).1
    exact World.has_tap.mpr ⟨(tx.mono a.left_le).map₂ (ty.mono a.right_le) (fun _ a b => a * b), ax.map₂ ay (fun _ a b => a * b)⟩
  · refine (World.has_sum (d := Finset.univ) (fun k _ =>
      ((deep Z hκ b le_rfl)).gate a he ((has_main.mp (has_main_mul hx (fun _ => r (basis K k)))).2 i)
        ((has_main.mp hy).2 k))).congr (Eventually.of_forall (fun j => funext fun ω => ?_))
    rw [Pi.mul_apply, Pi.mul_apply, proj_mul_left, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Pi.mul_apply, Pi.mul_apply, mul_comm, mul_comm _ (x j ω)]
lemma saturate_main {D : Band} {t : ℝ} (hD : Period v.resPrime D) (hg : g.Flat D t) :
    ((mainProbe Z hκ b) I g).pull (fun j => (lit Z b j).toAddMonoidHom) = BProbe.tap t := by
  refine le_antisymm ((BProbe.le_tap hg.1).mpr ((tracks_main.ceil hg.ceil).pull hg.1 _))
    (BProbe.le_iff.mpr fun W z hz => ?_)
  obtain ⟨ht,hz'⟩ := BProbe.has_pull.mp hz
  obtain ⟨tz,az⟩ := World.has_tap.mp ht
  rw [BProbe.raw_tap hg.1, World.has_tap]
  let e := ModO.equiv (basis K) ((v.resPrime.val)^b.n)
  have a : W.At (up t) (fun j ω => e (z j ω)) := by
    let c (j : Z.ι) := ZMod.castHom (ringChar.dvd (t_cast Z b.n j)) (T Z b.n j)
    refine World.at_pi.mpr fun i => base_at Z hκ b hD hg c _
      (tz.map (fun _ z => e z i)) (az.map (fun _ z => e z i))
      (((has_main.mp hz').2 i).congr
        (Eventually.of_forall fun j => funext fun ω => by
          obtain ⟨w, hw⟩ := modO_surjective (z j ω)
          change proj i (lit Z b j _) = _
          rw [← hw, lit_modO, ← literal_modO (t_cast Z b.n j)]
          exact literal_proj _ (c j) _ i))
  exact ⟨tz, (a.map (fun _ => e.symm)).congr
    (Eventually.of_forall fun _ => funext fun _ => e.symm_apply_apply _)⟩
lemma teich_main {P : Prism v.resPrime K} {C : Coeff Z.U P.R (X Z b)}
    (hC : Placed Z b C)
    (I : Sector) {c} (s : Slot v.resPrime K) {f g : Strip b}
    (hc : P.isTeich c) (hne : c ≠ 0)
    (hg : ∀ r, 0 < r → g r = max 0 (f r - P.w s c / r)) :
    ((mainProbe Z hκ b) I f).pull (C.act c) = (mainProbe Z hκ b) I g := by
  obtain ⟨z,hz,hn,hw,he⟩ := hC.teich hc hne
  rw [hw s] at hg
  rw [mainProbe, mainProbe, BProbe.pull_finset_sup]
  refine Finset.sup_congr rfl (fun i _ => ?_)
  rw [← base_teich Z hκ b I hz hn hg, BProbe.pull_pull, BProbe.pull_pull]
  refine BProbe.pull_congr _ (he.mono fun j hj x => ?_)
  change proj i (C.rep c j * x) = _
  rw [hj, proj_l_mul]
  rfl
end OAI.NumberTheory.Beal.Jets.Build
end
end
end

-- OAI.NumberTheory.Beal.Jets.Lower
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Filter NumberField Build
namespace Build
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {v : FinPlace K} {κ : ℝ}
private def reindex (v : FinPlace K) : Gal(K/ℚ) ≃ (K →+* ℂ_[v.resPrime]) :=
  Equiv.ofBijective (emb v) (by
    classical
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun σ τ h => ?_, ?_⟩
    · apply inv_injective
      ext x
      apply v.embedding.injective
      exact (algebraMap _ ℂ_[v.resPrime]).injective (DFunLike.congr_fun h x)
    · rw [NumberField.Embeddings.card, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank])
variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)
private def ghost (s : Slot v.resPrime K) (I : Sector) (g : Strip b) :
    BProbe Z.series I (X Z b) :=
  if hs : s.1 ≤ b.shifts then
    ((high Z hκ b hs).heights I g).pull
      (fun j => (listen Z b s.1 ((reindex v).symm s.2) j).toAddMonoidHom)
  else ⊥
variable {Z hκ b}
variable {s : Slot v.resPrime K}
private lemma ghost_tracks (hs : s.1 ≤ b.shifts) (I : Sector) :
    Tracks ((ghost Z hκ b) s I) := by
  unfold ghost
  simp only [dite_eq_left hs]
  exact ((high Z hκ b hs).tracks I).pull _
private lemma ghost_le (hs : s.1 ≤ b.shifts) (I : Sector) (g : Strip b) :
    (ghost Z hκ b) s I g ≤ (mainProbe Z hκ b) I g := by
  refine BProbe.le_iff.mpr fun W x hx => ?_
  obtain ⟨ht,hb⟩ := has_main.mp hx
  rw [ghost, dite_eq_left hs, BProbe.has_pull]
  let τ := (reindex v).symm s.2
  refine ⟨ht, (World.has_sum (d := Finset.univ) (fun i _ =>
    (high Z hκ b hs).has_mul (fun j => branch Z b τ j (Over.basis K i))
      (has_late Z hκ b hs g (hb i)))).congr
    (Eventually.of_forall fun j => funext fun ω => ?_)⟩
  change _ = listen Z b _ _ _ _
  rw [Finset.sum_apply, Finset.sum_apply, listen_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..
variable {P : Prism v.resPrime K} {C : Coeff Z.U P.R (X Z b)}
private lemma ghost_killed (hC : Placed Z b C) (hs : s.1 ≤ b.shifts)
    (I : Sector) (g : Strip b) :
    ((ghost Z hκ b) s I g).pull (C.act (P.eta s)) = ⊥ := by
  rw [ghost, dite_eq_left hs, BProbe.pull_pull]
  let τ := (reindex v).symm s.2
  have he : emb v τ = s.2 := (reindex v).apply_symm_apply _
  have h := hC.eta s.1 τ
  rw [he, Prod.mk.eta] at h
  refine (BProbe.pull_congr _ (h.mono fun j hj x => ?_)).trans (BProbe.pull_zero _)
  change listen Z b s.1 τ j (C.rep _ j * x) = 0
  rw [map_mul, hj, zero_mul]
variable (hκ)
private def assemble (hC : Placed Z b C) : Frame Z.series P b where
  X := X Z b
  literal := lit Z b
  C := C
  compatible := hC.compatibility
  F := mainProbe Z hκ b
  cap_F _ _ := cap_main
  ceil_F _ _ := tracks_main.ceil
  sup_F _ := tracks_main.sup
  cool_F _ := tracks_main.cool
  interp_F _ := tracks_main.curved
  saturate _ _ _ _ hD hg _ := saturate_main hD hg
  stable _ _ := stable_main
  teich := teich_main hC
  gate a := gate_main a
  ghost := (ghost Z hκ b)
  ghost_le := ghost_le
  ghost_killed := ghost_killed hC
  sup_ghost hs I := (ghost_tracks hs I).sup
  interp_ghost hs I := (ghost_tracks hs I).curved
  cap_ghost_le hs I g := by
    rw [ghost, dite_eq_left hs]
    apply (BProbe.cap_pull_le _ _).trans
    simp [Project.cap]
  le_cap_ghost hs I _ _ _ hD hg _ := by
    rw [ghost, dite_eq_left hs]
    exact le_cap_high Z hκ b hs I hD hg _
private lemma realized (hC : Placed Z b C) : Realized (assemble hκ hC) := by
  intro n hn τ g W c x ht ha
  let l (j : Z.ι) (z : 𝓞 K) := lit Z b j (modO _ z)
  let y := τ⁻¹ • x
  let z : W.Val Z.R := fun j ω => Z.glob j (y j ω)
  change W.Has (((ghost Z hκ b) (n, emb v τ) c.J g).raw.focus c.I 0) (fun j ω => l j (x j ω)) ↔ _
  have ty : W.Typed c.I y := ht.map (fun _ => (τ⁻¹ • ·))
  have ay : W.At 0 y := ha.map (fun _ => (τ⁻¹ • ·))
  have em : (reindex v).symm (emb v τ) = τ := (reindex v).symm_apply_apply τ
  rw [ghost, dite_eq_left (show (n, emb v τ).1 ≤ b.shifts from hn), em, BProbe.raw_pull,
      ← Probe.pull_focus _ _ _ c.le, World.has_pull,
      and_iff_right (World.has_tap.mpr ⟨ht.map l, ha.map l⟩)]
  have e : (fun j ω => (listen Z b n τ j).toAddMonoidHom (l j (x j ω))) =
      fun j ω => (Red.mk _).toAddMonoidHom (z j ω) := by
    funext j ω
    change listen _ _ _ _ _ (lit _ _ _ (modO _ _)) = _
    rw [lit_modO, listen_r, branch_def]
    rfl
  rw [e]
  have hp := (high Z hκ b hn).has_focus c g z
  rw [and_iff_right (World.has_tap.mpr ⟨ty.map _,ay.map _⟩)] at hp
  rw [← hp]
  exact ⟨fun h => ⟨ty,ay,h⟩, fun h => h.has⟩
end Build
theorem lower [Profiles] (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (h : Prisms K) : Lower K := by
  intro v
  obtain ⟨P,hP⟩ := h v.resPrime
  refine ⟨P, ?_⟩
  intro κ Z hκ b
  obtain ⟨_,hC⟩ := place Z b hP
  exact ⟨_, realized hκ hC⟩
end OAI.NumberTheory.Beal.Jets
end
end

-- OAI.NumberTheory.Beal.JetBounds.Coefficients
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, CommRing (X i)] [∀ i, Finite (X i)]
variable {P Q : BProbe L I X}
variable {κ : Type*} {s : Finset κ}
namespace ProbeCalculus.BProbe
def Stable (P : BProbe L I X) : Prop :=
  ∀ c : ∀ i, X i, P.pull (fun i => .mulLeft (c i)) ≤ P
theorem Stable.sup (h : P.Stable) (h' : Q.Stable) : (P ⊔ Q).Stable :=
  fun c => (pull_sup ..).trans_le (sup_le_sup (h c) (h' c))
theorem stable_finset_sup {p : κ → BProbe L I X} (h : ∀ i ∈ s, (p i).Stable) :
    (s.sup p).Stable :=
  fun c => (pull_finset_sup ..).trans_le (Finset.sup_mono_fun fun i hi => h i hi c)
theorem Stable.pull {Y : ι → Type} [∀ i, CommRing (Y i)] [∀ i, Finite (Y i)]
    (h : P.Stable) (f : ∀ i, Y i →+* X i) :
    (P.pull (fun i => (f i).toAddMonoidHom)).Stable := by
  intro c
  refine le_trans ?_ (pull_mono _ (h fun i => f i (c i)))
  rw [pull_pull, pull_pull]
  exact (pull_congr _ (Eventually.of_forall fun i x => map_mul (f i) _ _)).le
theorem Stable.pull_mul (h : P.Stable) (c : ∀ i, X i) :
    (P.pull (fun i => .mulLeft (c i))).Stable := by
  intro d
  refine le_trans ?_ (pull_mono _ (h d))
  rw [pull_pull, pull_pull]
  exact (pull_congr _ (Eventually.of_forall fun _ _ => mul_left_comm ..)).le
end ProbeCalculus.BProbe
namespace Jets.Coeff
open ProbeCalculus.BProbe
variable {R : Type} [CommRing R] (C : Coeff u R X)
variable {a b : R}
omit [∀ i, Finite (X i)] in
theorem zero : ∀ᶠ i in u, C.rep 0 i = 0 := by
  simpa using C.add 0 0
omit [∀ i, Finite (X i)] in
theorem act_apply (a : R) (i : ι) (x : X i) : C.act a i x = C.rep a i * x := rfl
def star (a : R) (P : BProbe L I X) : BProbe L I X := P.pull (C.act a)
theorem star_mono (a : R) (h : P ≤ Q) : C.star a P ≤ C.star a Q :=
  pull_mono _ h
theorem star_le (h : P.Stable) (a : R) : C.star a P ≤ P :=
  h _
theorem stable_star (h : P.Stable) (a : R) : (C.star a P).Stable :=
  h.pull_mul _
@[simp] theorem star_bot (a : R) : C.star a (⊥ : BProbe L I X) = ⊥ :=
  pull_bot _
theorem star_sup (a : R) (P Q : BProbe L I X) :
    C.star a (P ⊔ Q) = C.star a P ⊔ C.star a Q :=
  pull_sup ..
theorem star_finset_sup (a : R) (s : Finset κ) (p : κ → BProbe L I X) :
    C.star a (s.sup p) = s.sup (fun i => C.star a (p i)) :=
  pull_finset_sup ..
theorem cool_star (a : R) (P : BProbe L I X) (t : ℝ) :
    (C.star a P).cool t = C.star a (P.cool t) :=
  cool_pull ..
@[simp] theorem star_one (P : BProbe L I X) : C.star 1 P = P := by
  refine (pull_congr P ?_).trans (pull_id P)
  filter_upwards [C.one] with i h x
  simp [act_apply, h]
theorem star_mul (a b : R) (P : BProbe L I X) :
    C.star (a*b) P = C.star b (C.star a P) := by
  unfold star
  rw [pull_pull]
  refine pull_congr _ ?_
  filter_upwards [C.mul a b] with i h x
  rw [AddMonoidHom.coe_comp, Function.comp_apply, act_apply, act_apply, act_apply,
    h, mul_assoc]
theorem star_swap (a b : R) (P : BProbe L I X) :
    C.star a (C.star b P) = C.star b (C.star a P) := by
  rw [← star_mul, mul_comm, star_mul]
theorem star_anti (h : P.Stable) (hd : a ∣ b) : C.star b P ≤ C.star a P := by
  obtain ⟨_, rfl⟩ := hd
  rw [star_mul]
  exact C.star_le (C.stable_star h _) _
theorem kill_dvd (h : C.star a P = ⊥) (hd : a ∣ b) : C.star b P = ⊥ := by
  obtain ⟨_, rfl⟩ := hd
  rw [star_mul, h, star_bot]
theorem kill_down (h : P ≤ Q) (hk : C.star a Q = ⊥) : C.star a P = ⊥ :=
  le_bot_iff.mp ((C.star_mono a h).trans_eq hk)
theorem star_zero_of (P : BProbe L I X) (h : ∀ᶠ i in u, C.rep a i = 0) : C.star a P = ⊥ := by
  refine (pull_congr _ ?_).trans (pull_zero _)
  filter_upwards [h] with i hi x
  simp [act_apply, hi]
@[simp] theorem star_zero (P : BProbe L I X) : C.star 0 P = ⊥ :=
  C.star_zero_of P C.zero
theorem star_add (a b : R) (P : BProbe L I X) :
    C.star (a+b) P ≤ C.star a P ⊔ C.star b P := by
  refine (pull_congr _ ?_).trans_le (pull_add_le _ _ _)
  filter_upwards [C.add a b] with i h x
  simp [act_apply, h, add_mul]
theorem star_sum (s : Finset κ) (f : κ → R) (P : BProbe L I X) :
    C.star (∑ i ∈ s, f i) P ≤ s.sup (fun i => C.star (f i) P) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert]
    exact (C.star_add _ _ _).trans (sup_le_sup le_rfl ih)
theorem kill_sum (s : Finset κ) (f : κ → R) (h : ∀ i ∈ s, C.star (f i) P = ⊥) :
    C.star (∑ i ∈ s, f i) P = ⊥ :=
  le_bot_iff.mp <| (C.star_sum _ _ _).trans (Finset.sup_le fun i hi => (h i hi).le)
theorem star_congr (h : C.star (a-b) P = ⊥) : C.star a P = C.star b P := by
  have aux (a b : R) (h : C.star (a-b) P = ⊥) : C.star a P ≤ C.star b P := by
    simpa only [sub_add_cancel, h, bot_sup_eq] using C.star_add (a-b) b P
  exact le_antisymm (aux a b h) (aux b a (C.kill_dvd h (by rw [← neg_sub a b, dvd_neg])))
def ker (a : R) (P : BProbe L I X) : BProbe L I X :=
  ⟨P.raw.transfer (C.act a) (Probe.tap 0),
    (Probe.le_transfer_iff _ _ _ le_rfl).mpr ⟨P.floor, (Probe.pull_tap ..).le⟩,
    bd_of_le (Probe.transfer_le (C.act a) P.raw (Probe.tap 0))⟩
theorem has_ker {W : World L} {x : W.Val X} :
    W.Has (C.ker a P).raw x ↔
      ∃ y : W.Val X, W.Has (Probe.tap 0 : Probe L I X) y ∧
        W.Has P.raw (fun i w => x i w - C.rep a i * y i w) :=
  World.has_transfer (Q := P.raw) (f := C.act a) (P := Probe.tap 0) (y := x)
theorem le_ker : P ≤ C.ker a Q ↔ P ≤ Q ∧ C.star a P = ⊥ := by
  rw [← le_bot_iff]
  exact Probe.le_transfer_iff (C.act a) Q.raw P.raw (a := 0) (P := Probe.tap 0) le_rfl
theorem ker_le (a : R) (P : BProbe L I X) : C.ker a P ≤ P :=
  (C.le_ker.mp le_rfl).1
@[simp] theorem kill_ker (a : R) (P : BProbe L I X) :
    C.star a (C.ker a P) = ⊥ :=
  (C.le_ker.mp le_rfl).2
theorem ker_mono (a : R) (h : P ≤ Q) : C.ker a P ≤ C.ker a Q :=
  C.le_ker.mpr ⟨(C.ker_le _ _).trans h, C.kill_ker ..⟩
theorem ker_interval (hl : C.ker a Q ≤ P) (hu : P ≤ Q) :
    C.ker a P = C.ker a Q :=
  le_antisymm (C.ker_mono a hu) (C.le_ker.mpr ⟨hl, C.kill_ker ..⟩)
theorem ker_dvd (hd : a ∣ b) (P : BProbe L I X) : C.ker a P ≤ C.ker b P :=
  C.le_ker.mpr ⟨C.ker_le _ _, C.kill_dvd (C.kill_ker ..) hd⟩
def loss (a : R) (P : BProbe L I X) : ℝ :=
  P.cap - (C.star a P).cap
theorem cap_star (a : R) (P : BProbe L I X) : (C.star a P).cap = P.cap - C.loss a P :=
  (sub_sub_cancel ..).symm
theorem cap_ker (a : R) (P : BProbe L I X) :
    (C.ker a P).cap = C.loss a P := by
  unfold loss
  rw [← defect_bot (C.star a P)]
  apply scale_inj u I
  rw [map_sub, scale_cap, scale_cap, scale_defect]
  exact Probe.len_transfer (C.act a) P.raw (a := 0) (P := Probe.tap 0) le_rfl
theorem cap_add (a : R) (P : BProbe L I X) :
    (C.star a P).cap + (C.ker a P).cap = P.cap := by
  rw [cap_ker, loss, add_sub_cancel]
@[simp] theorem loss_one (P : BProbe L I X) : C.loss 1 P = 0 := by simp [loss]
theorem loss_of_kill (h : C.star a P = ⊥) : C.loss a P = P.cap := by simp [loss, h]
theorem loss_eq_defect (a : R) (h : P.Stable) :
    C.loss a P = P.defect (C.star a P) :=
  (defect_of_ge (C.star_le h a)).symm
theorem loss_mul_eq (a b : R) (P : BProbe L I X) :
    C.loss (a*b) P = C.loss a P + C.loss b (C.star a P) := by
  rw [loss, loss, loss, star_mul, sub_add_sub_cancel]
theorem loss_mul (h : P.Stable) (a b : R) :
    C.loss (a*b) P ≤ C.loss a P + C.loss b P := by
  rw [loss_mul_eq]
  exact add_le_add le_rfl (pull_loss_mono _ (C.star_le h _))
theorem loss_mul_of_le (h : P.Stable) (hle : C.ker b P ≤ C.star a P) :
    C.loss (a*b) P = C.loss a P + C.loss b P := by
  rw [loss_mul_eq, ← cap_ker C b, C.ker_interval hle (C.star_le h _), cap_ker]
theorem loss_pow (h : P.Stable) (a : R) (n : ℕ) :
    C.loss (a^n) P ≤ n * C.loss a P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (C.loss_mul h ..).trans (add_le_add ih le_rfl)
theorem loss_finset_sup (s : Finset κ) (p : κ → BProbe L I X)
    (h : ∀ i ∈ s, (p i).Stable) (a : R) :
    C.loss a (s.sup p) ≤ ∑ i ∈ s, C.loss a (p i) := by
  rw [C.loss_eq_defect _ (stable_finset_sup h), star_finset_sup]
  exact (defect_finset_sup ..).trans_eq
    (Finset.sum_congr rfl fun i hi => (C.loss_eq_defect _ (h i hi)).symm)
structure Full (x : R) (n : ℕ) (P : BProbe L I X) : Prop where
  stable : P.Stable
  nilp : C.star (x^n) P = ⊥
  rank : P.cap = n * C.loss x P
namespace Full
variable {C} {x : R} {n : ℕ} (h : C.Full x n P)
variable {i j : ℕ}
include h
theorem loss_pow_eq (hi : i ≤ n) : C.loss (x^i) P = i * C.loss x P := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  apply le_antisymm (C.loss_pow h.stable ..)
  apply le_of_add_le_add_right (a := j * C.loss x P)
  rw [← add_mul, ← Nat.cast_add, ← h.rank, ← C.loss_of_kill h.nilp, pow_add]
  exact (C.loss_mul h.stable ..).trans (add_le_add le_rfl (C.loss_pow h.stable ..))
theorem ker_pow (hi : i ≤ n) : C.ker (x^i) P = C.star (x^(n-i)) P := by
  symm
  refine eq_of_cap_le (C.le_ker.mpr ⟨C.star_le h.stable _, ?_⟩) ?_
  · rw [← star_mul, ← pow_add, Nat.sub_add_cancel hi, h.nilp]
  rw [cap_ker, cap_star, h.loss_pow_eq hi, h.loss_pow_eq (Nat.sub_le ..),
    Nat.cast_sub hi, h.rank, sub_mul, sub_sub_cancel]
theorem ker_le_star (hi : 2*i ≤ n) : C.ker (x^i) P ≤ C.star (x^i) P := by
  rw [h.ker_pow (by omega : i ≤ n)]
  exact C.star_anti h.stable (pow_dvd_pow _ (by omega))
theorem loss_mul_eq_of_dvd (hi : 2*i ≤ n) (hd : a*b ∣ x^i) :
    C.loss (a*b) P = C.loss a P + C.loss b P :=
  C.loss_mul_of_le h.stable <| calc
    _ ≤ C.ker (x^i) P := C.ker_dvd (dvd_of_mul_left_dvd hd) _
    _ ≤ _ := (h.ker_le_star hi).trans (C.star_anti h.stable (dvd_of_mul_right_dvd hd))
theorem loss_prod_eq_of_dvd (hi : 2*i ≤ n) (s : Finset κ) (f : κ → R)
    (hd : (∏ i ∈ s, f i) ∣ x^i) :
    C.loss (∏ i ∈ s, f i) P = ∑ i ∈ s, C.loss (f i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hk ih =>
    rw [Finset.prod_insert hk] at hd
    rw [Finset.prod_insert hk, Finset.sum_insert hk,
      h.loss_mul_eq_of_dvd hi hd, ih (dvd_of_mul_left_dvd hd)]
theorem ker_factor (hi : 2*i ≤ n) (he : b*a = x^i) :
    C.ker a P = C.star (x^(n-i)*b) P := by
  have hi' : i ≤ n := by omega
  symm
  refine eq_of_cap_le (C.le_ker.mpr ⟨C.star_le h.stable _, ?_⟩) ?_
  · rw [← star_mul, mul_assoc, he, ← pow_add, Nat.sub_add_cancel hi', h.nilp]
  rw [cap_ker, cap_star, le_sub_iff_add_le', h.rank]
  refine (add_le_add (C.loss_mul h.stable ..) le_rfl).trans ?_
  rw [add_assoc, ← h.loss_mul_eq_of_dvd hi (dvd_of_eq he), he,
    h.loss_pow_eq hi', h.loss_pow_eq (Nat.sub_le ..), Nat.cast_sub hi',
    sub_mul, sub_add_cancel]
end Full
end Jets.Coeff
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.Curved
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Profile Filter NumberField
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
namespace ProbeCalculus.BProbe
variable {X Y Z : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
def read (P : BProbe L I X) (g : ∀ i, Z i → X i) :
    Read L (fun i => Env.atom I (Z i)) :=
  P.raw.read g
omit [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)] in
theorem atom_typed {g : ∀ i, Z i → X i} :
    ∀ᶠ i in u, (Env.atom I (Z i)).Typed I (g i) :=
  Eventually.of_forall fun _ => Env.typed_atom
theorem sees_read {W : World L} {z : W.Val Z} {P : BProbe L I X} {g : ∀ i, Z i → X i} :
    W.Sees (P.read g) z ↔
      W.Assigns (fun i => Env.atom I (Z i)) z ∧ W.Has P.raw (fun i w => g i (z i w)) :=
  World.sees_read atom_typed
theorem cost_read_id (P : BProbe L I X) :
    (P.read (fun _ => id)).cost = scale u I P.cap := by
  simpa only [read, Probe.cost_read_id, raw_bot, defect_bot] using
    (scale_defect P ⊥).symm
theorem read_pull (P : BProbe L I Y) (f : ∀ i, X i →+ Y i) (g : ∀ i, Z i → X i) :
    (P.pull f).read g = P.read (fun i z => f i (g i z)) := by
  refine Read.ext fun W z hz => ?_
  obtain ⟨ht, ha⟩ := World.assigns_atom.mp hz
  rw [sees_read, sees_read, has_pull, World.has_tap, and_iff_right (ht.map g),
    and_iff_right (ha.map g)]
end ProbeCalculus.BProbe
namespace Jets
open ProbeCalculus.BProbe
variable {p : Nat.Primes} {b : Budget p}
variable {D : Band} {t E : ℝ} {f g k : Strip b}
namespace Curved
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P : Strip b → BProbe L I X}
theorem pull (h : Curved P) (e : ∀ i, Y i →+ X i) : Curved (fun g => (P g).pull e) := by
  intro t f g k hc Z _ _ z
  change Read.Interp t (read _ z) (read _ z) (read _ z)
  rw [read_pull, read_pull, read_pull]
  exact h hc _
theorem cap_convex (h : Curved P) (hc : Strip.Chord t f g k) :
    (P k).cap ≤ (1-t) * (P f).cap + t * (P g).cap := by
  rw [← scale_le u I, map_add, ← smul_eq_mul, map_smul, ← smul_eq_mul, map_smul,
    ← cost_read_id, ← cost_read_id, ← cost_read_id]
  exact (h hc _).cost hc.1
theorem saturation (h : Curved P) (c : ℝ) (hE : 0 < E)
    (upper : ∀ g, (P g).cap ≤ c * g.area)
    (lower : ∀ (g : Strip b) {D t}, Period p D → g.Flat D t → g.Low E →
      c * g.area ≤ (P g).cap)
    (hs : g.Simple) : (P g).cap = c * g.area := by
  obtain ⟨D, hd, ho⟩ := hs
  obtain ⟨f, k, t, _, _, ht, hc, hf, hl⟩ := Strip.reflect ho hE
  apply (upper g).antisymm
  by_contra! hlt
  refine lt_irrefl (c * k.area) <| calc
    _ ≤ (P k).cap := lower _ hd hf hl
    _ ≤ _ := h.cap_convex hc
    _ < (1-t) * (c * f.area) + t * (c * g.area) := add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (upper _) (sub_nonneg.mpr hc.1.2))
        (mul_lt_mul_of_pos_left hlt ht)
    _ = _ := by rw [hc.area]; ring
end Curved
variable {K : Type} [Field K] [NumberField K]
variable {P : Prism p K} (T : Frame L P b)
theorem cap_tap_prime (K : Type) [Field K] [NumberField K] (p : Nat.Primes)
    (m : ℕ) (ht : 0 ≤ t) :
    (tap t : BProbe L I (fun _ => ModO K (p.val ^ m))).cap =
      m * (Module.finrank ℚ K * (Real.log p.val * t)) := by
  rw [cap_tap ht, ModO.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
  ring
namespace Frame
variable (I)
theorem stable_F (g : Strip b) : (T.F I g).Stable := T.stable I g
@[simp] theorem F_bot : T.F I ⊥ = ⊥ := by rw [← cap_eq_zero]; simp [cap_F]
theorem F_sup (f g : Strip b) : T.F I (f ⊔ g) = T.F I f ⊔ T.F I g :=
  T.sup_F I (fun _ _ => rfl)
theorem F_mono : Monotone (T.F I) :=
  fun _ _ h => sup_eq_right.mp ((T.F_sup ..).symm.trans (congrArg _ (sup_eq_right.mpr h)))
theorem cap_split (hd : Disjoint f g) {A B : BProbe L I T.X}
    (ha : A ≤ T.F I f) (hb : B ≤ T.F I g) :
    (A ⊔ B).cap = A.cap + B.cap := by
  have hf := cap_modular (T.F I f) (T.F I g)
  rw [← F_sup, cap_F, cap_F, cap_F, Strip.area_sup hd, mul_add, mul_add, add_eq_left] at hf
  have := (cap_mono (inf_le_inf ha hb)).trans_eq hf
  rw [← cap_modular, this.antisymm (cap_nonneg _), add_zero]
theorem saturation {A : Strip b → BProbe L I T.X}
    (curved : Curved A)
    (sub : ∀ g, A g ≤ T.F I g) (sup : ∀ f g, A (f ⊔ g) = A f ⊔ A g)
    (c : ℝ) (hE : 0 < E)
    (upper : ∀ g, (A g).cap ≤ c * g.area)
    (lower : ∀ (g : Strip b) {D t}, Period p D → g.Flat D t → g.Low E →
      c * g.area ≤ (A g).cap)
    (g : Strip b) : (A g).cap = c * g.area := by
  refine Strip.induction_simple (fun _ => curved.saturation c hE upper lower) ?_ g
  intro f g hd hf hg
  rw [sup, T.cap_split I hd (sub _) (sub _), hf, hg, Strip.area_sup hd, mul_add]
theorem cap_ghost {s : Slot p K} (hs : s.1 ≤ b.shifts) (g : Strip b) :
    (T.ghost s I g).cap = g.area := by
  rw [← one_mul g.area]
  exact T.saturation I (T.interp_ghost hs I) (T.ghost_le hs I)
    (fun _ _ => T.sup_ghost hs I fun _ _ => rfl) 1
    (div_pos (log_prime_pos p) (pow_pos (one_pos.trans (prime_gt p)) s.1))
    (fun g => (T.cap_ghost_le hs I g).trans_eq (one_mul _).symm)
    (fun g _ _ hd hf hl => (one_mul _).trans_le (T.le_cap_ghost hs I g hd hf hl)) g
theorem F_cool (g : Strip b) (ht : 0 ≤ t) :
    (T.F I g).cool t = T.F I (g.cool t) :=
  T.cool_F I ht (fun _ _ => g.cool_apply ht _)
theorem star_F {c : P.R} (s : Slot p K) (hc : P.isTeich c) (hn : c ≠ 0)
    (g : Strip b) :
    T.C.star c (T.F I g) = T.F I (g.tilt (P.w s c)) :=
  T.teich I s hc hn (fun _ hr => g.tilt_apply (P.w_nonneg ..) hr)
def lit (i : ι) : ModO K (p.val ^ b.n) →+ T.X i :=
  (T.literal i).toAddMonoidHom
theorem cap_lit_F (hs : g.Simple) :
    ((T.F I g).pull T.lit).cap = (T.F I g).cap := by
  rw [cap_F, ← mul_assoc]
  apply Curved.saturation (Curved.pull (T.interp_F I) T.lit) _ (log_prime_pos p) _ _ hs
  · intro g
    rw [mul_assoc, ← T.cap_F I]
    exact cap_pull_le ..
  · intro f D t hd hf hl
    have he : (T.F I f).pull T.lit = _ := T.saturate I f hd hf hl
    rw [he, cap_tap_prime K p b.n hf.1, hf.area, hd.len, mul_assoc]
variable {I}
theorem cap_lit {A : BProbe L I T.X} (hs : g.Simple) (ha : A ≤ T.F I g) :
    (A.pull T.lit).cap = A.cap :=
  cap_pull_sub _ ha (T.cap_lit_F I hs)
theorem lit_star (a : 𝓞 K) (A : BProbe L I T.X) :
    (T.C.star (P.of a) A).pull T.lit =
      (A.pull T.lit).pull (fun _ => .mulLeft (modO _ a)) := by
  rw [Coeff.star, pull_pull, pull_pull]
  refine pull_congr _ ?_
  filter_upwards [T.compatible a] with i h x
  change T.C.rep (P.of a) i * T.literal i x = T.literal i (modO _ a * x)
  rw [map_mul, h]
end Frame
end Jets
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.FullRank
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]
variable {I : Sector}
section Reduction
variable {m n : ℕ}
def reduce (h : m ∣ n) : ModO K n →+* ModO K m :=
  ModO.lift (modO m) (by obtain ⟨_, rfl⟩ := h; simp)
@[simp] theorem reduce_modO (h : m ∣ n) (x : 𝓞 K) :
    reduce h (modO n x) = modO m x := ModO.lift_modO ..
theorem surj_reduce (h : m ∣ n) :
    Function.Surjective (reduce (K := K) h) := by
  intro y
  obtain ⟨x, rfl⟩ := modO_surjective y
  exact ⟨_, reduce_modO h x⟩
def down (h : m ∣ n) (_ : ι) : ModO K n →+ ModO K m :=
  (reduce h).toAddMonoidHom
@[simp] theorem down_modO (h : m ∣ n) (i : ι) (x : 𝓞 K) :
    down h i (modO n x) = modO m x := reduce_modO h x
theorem surj_down (h : m ∣ n) :
    ∀ᶠ (i : ι) in u, Function.Surjective (down (K := K) h i) :=
  Eventually.of_forall fun _ => surj_reduce h
variable {t : ℝ}
theorem tap_pull_le {A B C : Type} [Finite A] [Finite B] [Finite C]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (ht : 0 ≤ t) (f : A →+ B) (g : A →+ C)
    (h : ∀ x : A, g x = 0 → f x = 0) :
    (tap t).pull (fun _ => f) ≤
      ((tap t).pull (fun _ => g) : BProbe L I (fun _ => A)) := by
  refine le_iff.mpr fun W x hx => ?_
  rw [has_pull, raw_tap ht] at hx ⊢
  let r := Function.invFun g
  have eq (x) : f (r (g x)) = f x := by
    rw [← sub_eq_zero, ← map_sub]
    exact h _ (by rw [map_sub, sub_eq_zero]; exact Function.invFun_eq ⟨_, rfl⟩)
  exact ⟨hx.1, by simpa only [eq] using tap_map hx.2 (fun _ y => f (r y))⟩
variable [NumberField K]
theorem tap_mul [NeZero m] [NeZero n] (ht : 0 ≤ t) (hd : m ∣ n)
    (c : ℕ) (hc : n = c*m) :
    (tap t).pull (fun _ => .mulLeft (modO n c)) =
      ((tap t).pull (down hd) : BProbe L I (fun _ => ModO K n)) := by
  have hz : (c : 𝓞 K) ≠ 0 := by
    exact_mod_cast (left_ne_zero_of_mul (hc ▸ NeZero.ne n))
  have hk (x : ModO K n) : modO n c * x = 0 ↔ reduce hd x = 0 := by
    obtain ⟨y, rfl⟩ := modO_surjective x
    rw [← map_mul, reduce_modO, modO_eq_zero, modO_eq_zero, hc, Nat.cast_mul,
      mul_dvd_mul_iff_left hz]
  exact le_antisymm (tap_pull_le ht _ (reduce hd).toAddMonoidHom fun x => (hk x).mpr)
    (tap_pull_le ht (reduce hd).toAddMonoidHom _ fun x => (hk x).mp)
end Reduction
theorem cp_norm_p (p : Nat.Primes) : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
def threshold (p : Nat.Primes) (m : ℕ) : ℝ := Real.log p.val / p.val ^ m
theorem threshold_pos (p : Nat.Primes) (m : ℕ) : 0 < threshold p m :=
  div_pos (log_prime_pos p) (pow_pos (one_pos.trans (prime_gt p)) m)
@[simp] theorem threshold_zero (p : Nat.Primes) : threshold p 0 = Real.log p.val := by
  simp [threshold]
theorem threshold_le (p : Nat.Primes) (m : ℕ) : threshold p m ≤ Real.log p.val :=
  div_le_self (log_prime_pos p).le (one_le_pow₀ (prime_gt p).le)
variable [NumberField K] {b : Budget p} {P : Prism p K} {g : Strip b}
namespace Frame
variable (T : Frame L P b) (I)
theorem teich_p_pow (m d : ℕ) (g : Strip b) :
    T.C.star ((P.teich m p.val)^d) (T.F I g) =
      T.F I (g.tilt (d * threshold p m)) := by
  let s : Slot p K := (m, Classical.ofNonempty)
  have he : P.ev s (P.teich m p.val) = p.val :=
    P.ev_teich m s.2 _ (by rw [cp_norm_p]; exact inv_le_one_of_one_le₀ (prime_gt p).le)
  have hw : P.w s (P.teich m p.val) = threshold p m := by
    rw [Prism.w, he, cp_norm_p, Real.log_inv, neg_neg]; rfl
  rw [T.star_F I s (P.teich_pow (P.isTeich_teich ..) _) ?_, P.w_pow, hw]
  intro h0
  have := congrArg (P.ev s) h0
  rw [map_zero, map_pow, he] at this
  exact pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero) this
theorem kill_teich_p_pow (m d : ℕ) (hl : g.Low (d * threshold p m)) :
    T.C.star ((P.teich m p.val)^d) (T.F I g) = ⊥ := by
  rw [teich_p_pow, Strip.tilt_eq_bot hl, F_bot]
variable {m : ℕ}
theorem kill_p_sub_xi (hl : g.Low (threshold p m)) :
    T.C.star (p.val - P.xi m) (T.F I g) = ⊥ := by
  rw [P.xi_def, sub_sub_cancel]
  simpa using T.kill_teich_p_pow I m 1 (by simpa using hl)
theorem star_p (hl : g.Low (threshold p m)) {A : BProbe L I T.X} (ha : A ≤ T.F I g) :
    T.C.star p.val A = T.C.star (P.xi m) A :=
  T.C.star_congr (T.C.kill_down ha (T.kill_p_sub_xi I hl))
private theorem dvd_choose {q d n i : ℕ} (hi : i ≤ d) (hd : d ≤ n)
    (h : q^d * d.factorial ∣ n) :
    q^i ∣ n.choose i := by
  cases i with
  | zero => simp
  | succ i =>
    rcases n with _|n
    · omega
    rw [← mul_dvd_mul_iff_right (Nat.succ_ne_zero i), ← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left
      ((mul_dvd_mul (pow_dvd_pow q hi) (Nat.dvd_factorial (by omega) hi)).trans h) _
theorem nilp_p (A : BProbe L I T.X) :
    T.C.star ((p.val : P.R)^b.n) A = ⊥ := by
  apply T.C.star_zero_of
  filter_upwards [T.compatible ((p.val ^ b.n : ℕ) : 𝓞 K)] with i h
  rwa [map_natCast, Nat.cast_pow, map_natCast, ModO.cast_self, map_zero] at h
theorem nilp (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.star (P.xi m ^ b.n) (T.F I g) = ⊥ := by
  obtain ⟨d, hd, he, hdvd⟩ := b.enough
  have hl : g.Low (d * threshold p m) := by
    refine fun _ hr => (g.low hr).trans ?_
    rw [threshold, ← mul_div_assoc, le_div_iff₀' (pow_pos (one_pos.trans (prime_gt p)) m)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (prime_gt p).le hm) b.pos.le).trans he
  rw [P.xi_def, sub_eq_neg_add, add_pow]
  refine T.C.kill_sum _ _ fun i _ => ?_
  rcases le_or_gt d i with hi | hi
  · refine T.C.kill_dvd (T.kill_teich_p_pow I m d hl) ?_
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      ((pow_dvd_pow _ hi).trans (pow_dvd_pow_of_dvd (by simp) _)) _) _
  · refine T.C.kill_dvd (T.nilp_p I _) ?_
    rw [mul_assoc]
    refine dvd_mul_of_dvd_right ?_ _
    have hh := Nat.cast_dvd_cast (α := P.R) (dvd_choose hi.le hd hdvd)
    rw [Nat.cast_pow] at hh
    exact dvd_trans (by rw [← pow_add, Nat.sub_add_cancel (hi.le.trans hd)])
      (mul_dvd_mul dvd_rfl hh)
variable {D : Band} {t : ℝ}
theorem lit_xi_pow (hd : Period p D) (hf : g.Flat D t) (hl : g.Low (threshold p m))
    (i j : ℕ) (h : b.n = i + j) :
    (T.C.star (P.xi m ^ i) (T.F I g)).pull T.lit =
      (tap t).pull (down (pow_dvd_pow p.val (by omega : j ≤ b.n))) := by
  have hp : T.C.star ((p.val : P.R)^i) (T.F I g) = _ :=
    T.C.star_congr (T.C.kill_dvd (T.kill_p_sub_xi I hl) (sub_dvd_pow_sub_pow ..))
  have he : (T.F I g).pull T.lit = tap t :=
    T.saturate I _ hd hf (hl.mono (threshold_le ..))
  rw [← hp, ← Nat.cast_pow, ← map_natCast P.of, T.lit_star, he]
  exact tap_mul hf.1 _ _ (by rw [h, pow_add])
theorem loss_xi_ge (hm : m ≤ b.shifts) (g : Strip b) :
    Module.finrank ℚ K * g.area ≤ T.C.loss (P.xi m) (T.F I g) := by
  have hb : 0 < b.n := Nat.lt_of_lt_of_le (by decide) b.big
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hb : (0 : ℝ) < b.n)
  rw [← T.cap_F I, ← T.C.loss_of_kill (T.nilp I hm g)]
  exact T.C.loss_pow (T.stable_F I g) _ _
theorem cap_star_xi (hm : m ≤ b.shifts) (g : Strip b) :
    (T.C.star (P.xi m) (T.F I g)).cap =
      ((b.n : ℝ)-1) * Module.finrank ℚ K * g.area := by
  refine T.saturation I (A := fun g => T.C.star (P.xi m) (T.F I g))
    (Curved.pull (T.interp_F I) _) (fun g => T.C.star_le (T.stable_F I _) _)
    (fun f g => by rw [F_sup, Coeff.star_sup]) _ (threshold_pos p m) ?_ ?_ g
  · intro g
    rw [T.C.cap_star, cap_F, mul_assoc, sub_mul, one_mul]
    exact sub_le_sub_left (T.loss_xi_ge I hm g) _
  · intro g D t hd hf hl
    have hb : 1 ≤ b.n := le_trans (by decide) b.big
    have he := T.lit_xi_pow I hd hf hl 1 (b.n-1) (by omega)
    rw [pow_one] at he
    refine le_trans ?_ (cap_pull_le T.lit _)
    rw [he, cap_pull _ _ (surj_down _), cap_tap_prime K p _ hf.1, hf.area,
      hd.len, Nat.cast_sub hb, Nat.cast_one, mul_assoc]
theorem loss_xi (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.loss (P.xi m) (T.F I g) = Module.finrank ℚ K * g.area := by
  rw [Coeff.loss, cap_F, T.cap_star_xi I hm, mul_assoc, sub_mul, one_mul, sub_sub_cancel]
theorem full (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.Full (P.xi m) b.n (T.F I g) :=
  ⟨T.stable_F I g, T.nilp I hm g, by rw [T.loss_xi I hm, cap_F]⟩
variable {s : Slot p K}
theorem ghost_le_ker (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.ghost s I g ≤ T.C.ker (P.eta s) (T.F I g) :=
  T.C.le_ker.mpr ⟨T.ghost_le hs I g, T.ghost_killed hs I g⟩
theorem loss_eta_ge (hs : s.1 ≤ b.shifts) (g : Strip b) :
    g.area ≤ T.C.loss (P.eta s) (T.F I g) := by
  rw [← T.cap_ghost I hs, ← Coeff.cap_ker]
  exact cap_mono (T.ghost_le_ker I hs g)
theorem loss_eta (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.C.loss (P.eta s) (T.F I g) = g.area := by
  obtain ⟨m, σ⟩ := s
  have hi : 2*1 ≤ b.n := le_trans (by decide) b.big
  have he : ∑ _ : (K →+* ℂ_[p]), g.area =
      ∑ τ, T.C.loss (P.eta (m,τ)) (T.F I g) := by
    rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul,
      ← (T.full I (m := m) hs g).loss_prod_eq_of_dvd hi _ _ (by rw [pow_one, P.xi_eq_prod]),
      ← P.xi_eq_prod, T.loss_xi I hs]
  exact ((Finset.sum_eq_sum_iff_of_le (fun τ _ => T.loss_eta_ge I (s := (m,τ)) hs g)).mp
    he σ (Finset.mem_univ _)).symm
theorem ghost_eq_ker (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.ghost s I g = T.C.ker (P.eta s) (T.F I g) :=
  eq_of_cap_le (T.ghost_le_ker I hs g)
    (by rw [Coeff.cap_ker, T.loss_eta I hs, T.cap_ghost I hs])
end Frame
end OAI.NumberTheory.Beal.Jets
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.Jet
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]
namespace Frame
variable [NumberField K] {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {m j : ℕ} {s : Slot p K} {f g : Strip b} {t : ℝ}
def block (m j : ℕ) (g : Strip b) : BProbe L I T.X :=
  T.C.star (P.xi m ^ (b.n-j)) (T.F I g)
theorem stable_block (m j : ℕ) (g : Strip b) : (T.block I m j g).Stable :=
  T.C.stable_star (T.stable_F I g) _
theorem block_le (m j : ℕ) (g : Strip b) : T.block I m j g ≤ T.F I g :=
  T.C.star_le (T.stable_F I g) _
@[simp] theorem block_bot (m j : ℕ) : T.block I m j ⊥ = ⊥ := by simp [block]
theorem block_mono (m j : ℕ) : Monotone (T.block I m j) :=
  fun _ _ h => T.C.star_mono _ (T.F_mono I h)
theorem block_one_le_two (m : ℕ) (g : Strip b) : T.block I m 1 g ≤ T.block I m 2 g :=
  T.C.star_anti (T.stable_F I g) (pow_dvd_pow _ (by omega))
theorem cancel_block (m : ℕ) (g : Strip b) :
    T.C.star (P.xi m) (T.block I m 2 g) = T.block I m 1 g := by
  rw [block, ← Coeff.star_mul, ← pow_succ,
    show b.n-2+1 = b.n-1 by have := b.big; omega, block]
theorem block_teich (m j : ℕ) (s : Slot p K) {z : P.R} (hz : P.isTeich z) (hn : z ≠ 0)
    (g : Strip b) :
    T.C.star z (T.block I m j g) = T.block I m j (g.tilt (P.w s z)) := by
  rw [block, Coeff.star_swap, T.star_F I s hz hn, block]
theorem block_eq_ker (hm : m ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    T.block I m j g = T.C.ker (P.xi m ^ j) (T.F I g) :=
  ((T.full I hm g).ker_pow (by have := b.big; omega)).symm
theorem kill_block (hm : m ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    T.C.star (P.xi m ^ j) (T.block I m j g) = ⊥ := by
  rw [T.block_eq_ker I hm hj, Coeff.kill_ker]
theorem cap_block (hm : m ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    (T.block I m j g).cap = j * (Module.finrank ℚ K * g.area) := by
  rw [T.block_eq_ker I hm hj, Coeff.cap_ker,
    (T.full I hm g).loss_pow_eq (by have := b.big; omega), T.loss_xi I hm]
theorem lit_block {D : Band} (hd : Period p D) (hf : g.Flat D t) (hl : g.Low (threshold p m))
    (hj : j ≤ b.n) :
    (T.block I m j g).pull T.lit = (tap t).pull (down (pow_dvd_pow p.val hj)) :=
  T.lit_xi_pow I hd hf hl _ _ (Nat.sub_add_cancel hj).symm
def jet (s : Slot p K) (j : ℕ) (g : Strip b) : BProbe L I T.X :=
  T.C.star (P.coeta s ^ j) (T.block I s.1 j g)
theorem stable_jet (s : Slot p K) (j : ℕ) (g : Strip b) : (T.jet I s j g).Stable :=
  T.C.stable_star (T.stable_block I _ _ _) _
theorem jet_le_block (s : Slot p K) (j : ℕ) (g : Strip b) :
    T.jet I s j g ≤ T.block I s.1 j g :=
  T.C.star_le (T.stable_block I _ _ _) _
theorem jet_le (s : Slot p K) (j : ℕ) (g : Strip b) :
    T.jet I s j g ≤ T.F I g :=
  (T.jet_le_block _ _ _ _).trans (T.block_le _ _ _ _)
@[simp] theorem jet_bot (s : Slot p K) (j : ℕ) : T.jet I s j ⊥ = ⊥ := by simp [jet]
theorem jet_mono (s : Slot p K) (j : ℕ) : Monotone (T.jet I s j) :=
  fun _ _ h => T.C.star_mono _ (T.block_mono I _ _ h)
theorem ceil_jet (s : Slot p K) (j : ℕ) (hc : g.Ceil t) :
    (T.jet I s j g).Ceil t :=
  (T.ceil_F I g hc).of_le (T.jet_le _ _ _ _)
theorem jet_sup (s : Slot p K) (j : ℕ) (f g : Strip b) :
    T.jet I s j (f ⊔ g) = T.jet I s j f ⊔ T.jet I s j g := by
  simp only [jet, block, F_sup, Coeff.star_sup]
theorem jet_cool (s : Slot p K) (j : ℕ) (g : Strip b) (ht : 0 ≤ t) :
    (T.jet I s j g).cool t = T.jet I s j (g.cool t) := by
  simp only [jet, block, Coeff.cool_star, T.F_cool I _ ht]
theorem curved_jet (s : Slot p K) (j : ℕ) : Curved (T.jet I s j) :=
  Curved.pull (Curved.pull (T.interp_F I) _) _
theorem cancel (s : Slot p K) (g : Strip b) :
    T.C.star (P.eta s) (T.jet I s 2 g) = T.jet I s 1 g := by
  rw [jet, ← Coeff.star_mul, sq, mul_assoc, P.coeta_mul, mul_comm, Coeff.star_mul,
    cancel_block, jet, pow_one]
theorem one_le_two (s : Slot p K) (g : Strip b) : T.jet I s 1 g ≤ T.jet I s 2 g := by
  rw [← cancel]
  exact T.C.star_le (T.stable_jet I _ _ _) _
theorem jet_teich (s : Slot p K) (j : ℕ) {z : P.R} (hz : P.isTeich z) (hn : z ≠ 0)
    (g : Strip b) :
    T.C.star z (T.jet I s j g) = T.jet I s j (g.tilt (P.w s z)) := by
  rw [jet, Coeff.star_swap, T.block_teich I _ _ s hz hn, jet]
theorem jet_eq_ker (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    T.jet I s j g = T.C.ker (P.eta s ^ j) (T.F I g) := by
  rw [jet, block, ← Coeff.star_mul]
  exact ((T.full I hs g).ker_factor (by have := b.big; omega : 2*j ≤ b.n)
    (by rw [← mul_pow, P.coeta_mul])).symm
theorem kill_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    T.C.star (P.eta s ^ j) (T.jet I s j g) = ⊥ := by
  rw [T.jet_eq_ker I hs hj, Coeff.kill_ker]
theorem star_congr (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) {a c : P.R}
    (hd : P.eta s ^ j ∣ a - c) (g : Strip b) :
    T.C.star a (T.jet I s j g) = T.C.star c (T.jet I s j g) :=
  T.C.star_congr (T.C.kill_dvd (T.kill_jet I hs hj g) hd)
theorem one_eq_ker (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.jet I s 1 g = T.C.ker (P.eta s) (T.F I g) := by
  rw [T.jet_eq_ker I hs (by decide), pow_one]
theorem one_eq_ghost (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.jet I s 1 g = T.ghost s I g := by
  rw [T.one_eq_ker I hs, T.ghost_eq_ker I hs]
theorem kill_one (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.C.star (P.eta s) (T.jet I s 1 g) = ⊥ := by
  rw [T.one_eq_ker I hs, Coeff.kill_ker]
theorem cap_one (hs : s.1 ≤ b.shifts) (g : Strip b) :
    (T.jet I s 1 g).cap = g.area := by
  rw [T.one_eq_ghost I hs, T.cap_ghost I hs]
theorem cap_mixed (hs : s.1 ≤ b.shifts) (hg : g ≤ f) :
    (T.jet I s 1 f ⊔ T.jet I s 2 g).cap = f.area + g.area := by
  have hf := T.one_eq_ker I hs f
  rw [← T.C.cap_add (P.eta s), T.C.ker_interval (hf.symm.trans_le le_sup_left) ?_,
    ← hf, Coeff.star_sup, T.kill_one I hs, cancel, bot_sup_eq,
    T.cap_one I hs, T.cap_one I hs, add_comm]
  exact sup_le (T.jet_le _ _ _ _) ((T.jet_le _ _ _ _).trans (T.F_mono I hg))
theorem cap_two (hs : s.1 ≤ b.shifts) (g : Strip b) :
    (T.jet I s 2 g).cap = 2 * g.area := by
  rw [two_mul, ← T.cap_mixed I hs le_rfl, sup_eq_right.mpr (T.one_le_two _ _ _)]
theorem jet_zero (hs : s.1 ≤ b.shifts) (g : Strip b) : T.jet I s 0 g = ⊥ := by
  simpa using T.kill_jet I hs (by decide : 0 ≤ 2) g
theorem cap_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    (T.jet I s j g).cap = j * g.area := by
  interval_cases j
  · simp [T.jet_zero I hs]
  · rw [T.cap_one I hs, Nat.cast_one, one_mul]
  · rw [T.cap_two I hs, Nat.cast_ofNat]
theorem one_scalar (hs : s.1 ≤ b.shifts) {a : P.R} (ha : P.ev s a ≠ 0)
    (g : Strip b) :
    T.C.star a (T.jet I s 1 g) = T.jet I s 1 (g.tilt (P.w s a)) := by
  let z := P.teich s.1 (P.ev s a)
  have he : P.ev s z = P.ev s a :=
    P.ev_teich _ s.2 _ (P.norm_ev_le_one ..)
  have hw : P.w s z = P.w s a := by rw [Prism.w, he, Prism.w]
  have hn : z ≠ 0 := fun h => ha (by rw [← he, h, map_zero])
  have hd : P.eta s ^ 1 ∣ a - z := by
    rw [pow_one, ← P.ker, map_sub, he, sub_self]
  rw [T.star_congr I hs (by decide) hd, T.jet_teich I _ _ (P.isTeich_teich ..) hn, hw]
theorem cap_star_two (hs : s.1 ≤ b.shifts) (a : P.R) (g : Strip b) :
    2 * (T.C.star a (T.jet I s 1 g)).cap ≤ (T.C.star a (T.jet I s 2 g)).cap := by
  conv_rhs => rw [← T.C.cap_add (P.eta s), Coeff.star_swap, cancel]
  rw [two_mul]
  refine add_le_add le_rfl (cap_mono (T.C.le_ker.mpr
    ⟨T.C.star_mono _ (T.one_le_two _ _ _), ?_⟩))
  rw [Coeff.star_swap, T.kill_one I hs, Coeff.star_bot]
theorem le_cap_star_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2)
    {a : P.R} (ha : P.ev s a ≠ 0) (g : Strip b) :
    j * (g.tilt (P.w s a)).area ≤ (T.C.star a (T.jet I s j g)).cap := by
  rw [← T.cap_one I hs, ← T.one_scalar I hs ha]
  interval_cases j
  · simpa only [Nat.cast_zero, zero_mul] using cap_nonneg _
  · rw [Nat.cast_one, one_mul]
  · rw [Nat.cast_ofNat]; exact T.cap_star_two I hs ..
theorem jet_unit (hs : s.1 ≤ b.shifts) (hj : j ≤ 2)
    {a : P.R} (ha : ‖P.ev s a‖ = 1) (g : Strip b) :
    T.C.star a (T.jet I s j g) = T.jet I s j g := by
  have hn : P.ev s a ≠ 0 := norm_ne_zero_iff.mp (ha.symm ▸ one_ne_zero)
  refine eq_of_cap_le (T.C.star_le (T.stable_jet I _ _ _) _) ?_
  refine le_trans ?_ (T.le_cap_star_jet I hs hj hn g)
  simp [T.cap_jet I hs hj, Prism.w, ha]
end Frame
end OAI.NumberTheory.Beal.Jets
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.Tile
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]
variable {I : Sector} {t : ℝ}
namespace ProbeCalculus.BProbe
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable (g : ∀ i, Y i → X i)
theorem read_bot : (⊥ : BProbe L I X).read g = ⊥ := by
  rw [read, raw_bot, Probe.read_tap atom_typed, Read.tap_zero]
theorem read_sup (P Q : BProbe L I X) : (P ⊔ Q).read g = P.read g ⊔ Q.read g :=
  Probe.read_sup atom_typed ..
theorem read_finset_sup {α : Type*} (S : Finset α) (p : α → BProbe L I X) :
    (S.sup p).read g = S.sup (fun i => (p i).read g) :=
  through_sup (fun p => read p g) (read_sup g) (read_bot g) ..
theorem cost_read_sub (P Q : BProbe L I X) :
    (P.read g).cost - (Q.read g).cost ≤ scale u I (P.defect Q) := by
  rw [sub_le_iff_le_add', scale_defect]
  exact (Probe.read_ub atom_typed ..).cost
theorem cost_read_le (P : BProbe L I X) : (P.read g).cost ≤ scale u I P.cap := by
  simpa only [read_bot, Read.cost_bot, sub_zero, defect_bot] using cost_read_sub g P ⊥
theorem cost_read_eq_of_le {P Q : BProbe L I X} (h : P ≤ Q)
    (he : (Q.read g).cost = scale u I Q.cap) :
    (P.read g).cost = scale u I P.cap :=
  (cost_read_le _ _).antisymm (by
    simpa only [he, defect_of_ge h, map_sub, sub_le_sub_iff_left] using cost_read_sub g Q P)
theorem raise_cool (P : BProbe L I X) (ht : 0 ≤ t) :
    ((P.cool t).read g).raise t =
      (Read.tap (up t) (fun _ => id)) ⊔ P.read g := by
  refine Read.ext fun W y hy => ?_
  have yt := (World.assigns_atom.mp hy).1
  rw [World.sees_sup, World.sees_tap, sees_read, and_iff_right hy, and_iff_right hy,
    World.sees_raise ht, sees_read, World.assigns_atom, World.shift_typed,
    and_iff_right yt, World.shift_at, zero_sub, neg_neg, raw_cool P ht, World.has_sup,
    World.has_shift, World.has_tap, World.shift_typed, World.shift_at, zero_sub, neg_neg]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, yt.map g, h.1.map g⟩⟩
end ProbeCalculus.BProbe
namespace Jets
variable {b : Budget p}
theorem Curved.cost_sat {X Y : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)] {A : Strip b → BProbe L I X}
    (h : Curved A) (c : ℝ) (hc : ∀ g, (A g).cap = c * g.area)
    (y : ∀ i, Y i → X i)
    {E : ℝ} (hE : 0 < E)
    (tiny : ∀ (g : Strip b) {D t}, Period p D → g.Flat D t → g.Low E →
      ((A g).read y).cost = scale u I (A g).cap)
    {g : Strip b} (hs : g.Simple) : ((A g).read y).cost = scale u I (A g).cap := by
  obtain ⟨D, hd, ho⟩ := hs
  obtain ⟨f, k, t, _, _, ht, chord, hf, hl⟩ := Strip.reflect ho hE
  have eq : ((A k).read y).cost =
      (1-t) • scale u I (A f).cap + t • scale u I (A g).cap := by
    rw [tiny k hd hf hl, hc, hc, hc, ← map_smul, ← map_smul, ← map_add,
      chord.area, smul_eq_mul, smul_eq_mul]
    congr 1
    ring
  apply (cost_read_le _ _).antisymm
  by_contra! lt
  exact lt_irrefl _ <| calc
    ((A k).read y).cost ≤
        (1-t) • ((A f).read y).cost + t • ((A g).read y).cost :=
      (h chord y).cost chord.1
    _ < ((A k).read y).cost := by
      rw [eq]
      exact add_lt_add_of_le_of_lt
        (smul_le_smul_of_nonneg_left (cost_read_le _ _) (sub_nonneg.mpr chord.1.2))
        (smul_lt_smul_of_pos_left lt ht)
namespace Frame
variable [NumberField K] {P : Prism p K} (T : Frame L P b)
variable {m j : ℕ} {g : Strip b}
theorem cost_tile (hm : m ≤ b.shifts) (hj : j ≤ 2)
    (y : ModO K (p.val ^ j) → 𝓞 K) (hy : ∀ x, modO _ (y x) = x)
    (hs : g.Simple) {A : BProbe L I T.X} (ha : A ≤ T.block I m j g) :
    ((A.pull T.lit).read (fun _ x => modO _ (y x))).cost = scale u I A.cap := by
  rw [read_pull]
  refine cost_read_eq_of_le _ ha ?_
  have curved : Curved (T.block I m j) := Curved.pull (T.interp_F I) _
  refine Curved.cost_sat curved (j * Module.finrank ℚ K)
    (fun f => (T.cap_block I hm hj f).trans (mul_assoc ..).symm)
    _ (threshold_pos p m) ?_ hs
  intro f D t hd hf hl
  have jb : j ≤ b.n := by have := b.big; omega
  have e (i : ι) : (fun x => down (pow_dvd_pow p.val jb) i (modO _ (y x))) = id :=
    funext fun x => (down_modO ..).trans (hy x)
  rw [← read_pull, T.lit_block I hd hf hl jb, read_pull, funext e,
    cost_read_id, cap_tap_prime K p j hf.1, T.cap_block I hm hj,
    hf.area, hd.len]
end Frame
end Jets
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.Gate
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]
namespace ProbeCalculus.World
variable {c : Cut} {W : World L}
section
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q : BProbe L c.J X} {F : BProbe L c.J Y}
variable {x x' : W.Val X}
def Supplies (W : World L) (c : Cut) (P : BProbe L c.J X) (x : W.Val X) : Prop :=
  W.Has (P.raw.focus c.I 0) x
@[simp] theorem supplies_full {I : Sector} {P : BProbe L I X} :
    W.Supplies (.full I) P x ↔ W.Has P.raw x := by
  change W.Has (P.raw.focus I 0) x ↔ _
  rw [Probe.focus_self]
theorem Supplies.mono (hx : W.Supplies c P x) (h : Q ≤ P) : W.Supplies c Q x :=
  Has.mono hx (Probe.focus_mono c.le h)
theorem Supplies.congr (hx : W.Supplies c P x) (h : ∀ᶠ i in u, x i = x' i) :
    W.Supplies c P x' :=
  Has.congr hx h
theorem Supplies.add (hx : W.Supplies c P x) (hx' : W.Supplies c P x') :
    W.Supplies c P (x+x') :=
  Has.add hx hx'
theorem supplies_bot :
    W.Supplies c ⊥ x ↔ W.Has (Probe.tap 0 : Probe L c.I X) x := by
  rw [Supplies, raw_bot, Probe.focus_tap _ c.le]
theorem supplies_pull {f : ∀ i, X i →+ Y i} :
    W.Supplies c (F.pull f) x ↔ W.Supplies c ⊥ x ∧
      W.Supplies c F (fun i w => f i (x i w)) := by
  rw [supplies_bot, Supplies, raw_pull, ← Probe.pull_focus _ _ _ c.le,
    has_pull, Supplies]
theorem Supplies.image {f : ∀ i, X i →+ Y i} (hx : W.Supplies c (F.pull f) x) :
    W.Supplies c F (fun i w => f i (x i w)) :=
  (supplies_pull.mp hx).2
theorem supplies_sup : W.Supplies c (P ⊔ Q) x ↔ W.Supplies c P x ∧ W.Supplies c Q x := by
  simp only [Supplies, raw_sup, Probe.focus_sup _ _ _ c.le, has_sup]
theorem supplies_finset_sup {α : Type*} {S : Finset α} {p : α → BProbe L c.J X}
    (hx : W.Supplies c ⊥ x) :
    W.Supplies c (S.sup p) x ↔ ∀ i ∈ S, W.Supplies c (p i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hx]
  | insert _ _ _ ih => rw [Finset.sup_insert, supplies_sup, ih, Finset.forall_mem_insert]
end
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {P : BProbe L c.J X} {x : W.Val X}
theorem Supplies.mul_const (hx : W.Supplies c P x) (h : P.Stable) (d : ∀ i, X i) :
    W.Supplies c P (fun i w => d i * x i w) :=
  (hx.mono (h d)).image
theorem supplies_bot_mul {I J : Sector} (hi : I ≤ c.I) (hj : J ≤ c.I)
    {y : W.Val X}
    (hx : W.Has (Probe.tap 0 : Probe L I X) x)
    (hy : W.Has (Probe.tap 0 : Probe L J X) y) :
    W.Supplies c ⊥ (x * y) :=
  supplies_bot.mpr (has_tap.mpr ⟨(hx.typed.mono hi).mul (hy.typed.mono hj),
    (has_tap.mp hx).2.mul (has_tap.mp hy).2⟩)
end ProbeCalculus.World
namespace Jets
abbrev output (a : Angle) : Cut := ⟨a.all, a.mid, a.mid_le⟩
namespace Frame
variable [NumberField K] {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) {s : Slot p K} {f g k : Strip b}
variable {I : Sector} {c : Cut} {a : Angle}
def etaVal (W : World L) (s : Slot p K) : W.Val T.X :=
  fun i _ => T.C.rep (P.eta s) i
variable {W : World L} {x y : W.Val T.X}
theorem supply_eta {A : BProbe L c.J T.X}
    (hx : W.Supplies c (T.C.star (P.eta s) A) x) :
    W.Supplies c A (T.etaVal W s * x) :=
  World.Supplies.image hx
theorem correct (hs : s.1 ≤ b.shifts) (hx : W.Has (T.jet I s 1 f).raw x) :
    ∃ x' e, W.Has (T.F I f).raw x' ∧ W.Has (Probe.tap 0 : Probe L I _) e ∧
      x = x' + T.etaVal W s * e := by
  rw [T.one_eq_ker I hs, Coeff.has_ker] at hx
  obtain ⟨e, h, hx⟩ := hx
  exact ⟨x - T.etaVal W s * e, e, hx, h, (sub_add_cancel ..).symm⟩
theorem gate_F (h : Strip.Gate a f g k)
    (hx : W.Has (T.F a.left f).raw x)
    (hy : W.Has (T.F a.right g).raw y) :
    W.Supplies (output a) (T.F a.mid k) (x*y) :=
  T.gate a h hx hy
private theorem mul_expand {d x' y' e z : W.Val T.X}
    (hx : x = x' + d*e) (hy : y = y' + d*z) :
    x*y = x'*y' + d*(e*y + x'*z) := by rw [hx, hy]; ring
theorem gate_one (hs : s.1 ≤ b.shifts) (h : Strip.Gate a f g k)
    (hx : W.Has (T.jet a.left s 1 f).raw x)
    (hy : W.Has (T.jet a.right s 1 g).raw y) :
    W.Supplies (output a) (T.jet a.mid s 1 k) (x*y) := by
  obtain ⟨x', e, hx', he, ex⟩ := T.correct hs hx
  obtain ⟨y', z, hy', hz, ey⟩ := T.correct hs hy
  rw [T.mul_expand ex ey]
  refine ((T.gate_F h hx' hy').mono (T.jet_le _ _ _ _)).add (T.supply_eta ?_)
  rw [T.kill_one _ hs]
  exact (World.supplies_bot_mul (c := output a) a.left_le a.right_le he
    (hy.mono (floor _))).add (World.supplies_bot_mul a.left_le a.right_le
      (hx'.mono (floor _)) hz)
theorem gate_two (hs : s.1 ≤ b.shifts)
    (hf : Strip.Gate a f ⊥ k) (hg : Strip.Gate a ⊥ g k)
    (hx : W.Has (T.jet a.left s 1 f).raw x)
    (hy : W.Has (T.jet a.right s 1 g).raw y) :
    W.Supplies (output a) (T.jet a.mid s 2 k) (x*y) := by
  obtain ⟨x', e, hx', he, ex⟩ := T.correct hs hx
  obtain ⟨y', z, hy', hz, ey⟩ := T.correct hs hy
  rw [T.mul_expand ex ey]
  have yz : W.Has (T.F a.right ⊥).raw y' := by
    rw [F_bot]
    exact hy'.mono (floor _)
  refine ((T.gate_F hf hx' yz).mono (T.jet_le _ _ _ _)).add (T.supply_eta ?_)
  rw [cancel]
  refine (T.gate_one hs hg (by rw [jet_bot]; exact he) hy).add
    ((T.gate_F hf hx' ?_).mono (T.jet_le _ _ _ _))
  rw [F_bot]
  exact hz
end Frame
end Jets
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.Bridge
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe
open OAI.NumberTheory.Transcendence.Arith Profile
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}
theorem exists_budget (p : Nat.Primes) (E : ℝ) (s n : ℕ) :
    ∃ b : Budget p, E ≤ b.energy ∧ s ≤ b.shifts ∧ n ≤ b.n := by
  obtain ⟨d, hd⟩ := exists_nat_gt ((p.val:ℝ)^s * max E 1 / Real.log p.val)
  let m := p.val^d * d.factorial
  have hm : 0 < m := mul_pos (pow_pos p.prop.pos d) (Nat.factorial_pos d)
  let l := 4+n+d
  have hl : l ≤ m*l := Nat.le_mul_of_pos_left l hm
  rw [div_lt_iff₀ (log_prime_pos p)] at hd
  refine ⟨⟨max E 1, lt_max_of_lt_right one_pos, s, m*l, ?_,
    d, ?_, hd.le, dvd_mul_right _ l⟩, le_max_left .., le_rfl, ?_⟩
  all_goals exact le_trans (by dsimp [l]; omega) hl
structure Ready (T : Frame L.series P b) : Prop where
  pos : 0 < κ
  real : Realized T
theorem available (h : Available v P) (L : ScaledModel v κ) (hk : 0 < κ)
    (E : ℝ) (s n : ℕ) :
    ∃ (b : Budget v.resPrime) (T : Frame L.series P b),
      Ready T ∧ E ≤ b.energy ∧ s ≤ b.shifts ∧ n ≤ b.n := by
  obtain ⟨b, he, hs, hn⟩ := exists_budget v.resPrime E s n
  obtain ⟨T, r⟩ := h L hk b
  exact ⟨b, T, ⟨hk, r⟩, he, hs, hn⟩
theorem emb_norm (v : FinPlace K) (τ : Gal(K/ℚ)) (x : K) :
    ‖emb v τ x‖ = v.abv (τ⁻¹ x) := by simp [emb_apply]
theorem discr_norm (v : FinPlace K) :
    ‖(discr K : ℂ_[v.resPrime])‖ = v.abv (discr K) := by
  simpa using emb_norm v 1 (discr K)
theorem emb_inj (v : FinPlace K) : Function.Injective (emb v) := by
  intro σ τ h
  rw [← inv_inj]
  ext x
  apply (emb v 1).injective
  simpa [emb_apply] using DFunLike.congr_fun h x
theorem emb_surj (v : FinPlace K) [IsGalois ℚ K] : Function.Surjective (emb v) := by
  refine (Fintype.bijective_iff_injective_and_card (emb v)).mpr ⟨emb_inj v, ?_⟩ |>.surjective
  rw [Embeddings.card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
variable {c : Cut} {A : BProbe L.series c.J T.X}
namespace Frame
def global (T : Frame L.series P b) (i : L.ι) : 𝓞 K →+* T.X i :=
  (T.literal i).comp (modO _)
def push (T : Frame L.series P b) (W : World L.series) :
    W.Val (fun _ => 𝓞 K) →+* W.Val T.X where
  toFun x i w := T.global i (x i w)
  map_zero' := funext fun i => funext fun _ => map_zero (T.global i)
  map_one' := funext fun i => funext fun _ => map_one (T.global i)
  map_mul' _ _ := funext fun i => funext fun _ => map_mul (T.global i) _ _
  map_add' _ _ := funext fun i => funext fun _ => map_add (T.global i) _ _
theorem push_smul (T : Frame L.series P b) (x : W.Val (fun _ => 𝓞 K)) (a : 𝓞 K) :
    T.push W (a • x) = fun i w => T.global i a * T.push W x i w :=
  funext fun i => funext fun _ => map_mul (T.global i) _ _
theorem supply_smul (h : A.Stable) (hx : W.Supplies c A (T.push W x)) (a : 𝓞 K) :
    W.Supplies c A (T.push W (a • x)) := by
  rw [push_smul]
  exact hx.mul_const h _
theorem supply_star {a : 𝓞 K} (hx : W.Supplies c (T.C.star (P.of a) A) (T.push W x)) :
    W.Supplies c A (T.push W (a • x)) := by
  rw [push_smul]
  exact hx.image.congr <| (T.compatible a).mono fun i hi =>
    funext fun w => congrArg (· * T.push W x i w) hi
theorem supply_exact {t : ℝ} (hc : A.Ceil t) (hx : W.HasTapMod c t 0 x) :
    W.Supplies c A (T.push W x) :=
  (hx.send_exact (fun i => (T.global i).toAddMonoidHom)).mono (Probe.focus_mono c.le hc)
theorem supply_lit (ht : W.Typed c.I x) (hf : W.At 0 x)
    (hx : W.Supplies c A (T.push W x)) :
    W.Supplies c (A.pull T.lit) (fun i w => modO _ (x i w)) :=
  World.supplies_pull.mpr
    ⟨World.supplies_bot.mpr (World.has_tap.mpr ⟨ht.map _, hf.map _⟩), hx⟩
end Frame
def freq (v : FinPlace K) (κ : ℝ) (m : ℕ) : ℝ :=
  κ * v.resPrime.val ^ m
@[simp] theorem freq_zero : freq v κ 0 = κ := by simp [freq]
theorem freq_pos (hk : 0 < κ) {m : ℕ} : 0 < freq v κ m :=
  mul_pos hk (pow_pos (one_pos.trans (prime_gt _)) _)
theorem scaled_win (hk : 0 < κ) (m : ℕ) (g : Strip b) :
    Window 0 (fun r => g (r / freq v κ m)) := by
  simpa only [div_eq_inv_mul] using g.win.dilate (inv_pos.mpr (freq_pos (v := v) (m := m) hk))
namespace Ready
variable (h : Ready T)
variable {m : ℕ} {τ : Gal(K/ℚ)} {g : Strip b} {f : ℝ → ℝ}
include h
theorem iff_realizesProfile (hm : m ≤ b.shifts) (ht : W.Typed c.I x) (hf : W.At 0 x) :
    W.Supplies c (T.jet c.J (m,emb v τ) 1 g) (T.push W x) ↔
      L.RealizesProfile W c (fun r => g (r / freq v κ m)) (τ⁻¹ • x) := by
  rw [T.one_eq_ghost c.J (s := (m,_)) hm]
  exact h.real hm τ g c x ht hf
omit h in
theorem typed (hx : L.RealizesProfile W c f (τ⁻¹ • x)) : W.Typed c.I x := by
  rw [← smul_inv_smul τ x]
  exact hx.typed.map fun _ x => τ • x
omit h in
theorem floor (hx : L.RealizesProfile W c f (τ⁻¹ • x)) : W.At 0 x := by
  rw [← smul_inv_smul τ x]
  exact hx.floor.map fun _ x => τ • x
variable [Profiles]
theorem of_realizesProfile (hm : m ≤ b.shifts) (hx : L.RealizesProfile W c f (τ⁻¹ • x)) (hw : Window 0 f)
    (le : ∀ r, 0 < r → g r ≤ f (freq v κ m * r)) :
    W.Supplies c (T.jet c.J (m,emb v τ) 1 g) (T.push W x) := by
  apply (h.iff_realizesProfile hm (typed hx) (floor hx)).mpr
  apply hx.mono hw.toRadial (scaled_win h.pos m g).toRadial
  intro r hr
  refine (le _ (div_pos hr (freq_pos h.pos))).trans ?_
  rw [mul_div_cancel₀ _ (freq_pos h.pos).ne']
theorem realizesProfile (hm : m ≤ b.shifts) (ht : W.Typed c.I x) (hf : W.At 0 x)
    (hx : W.Supplies c (T.jet c.J (m,emb v τ) 1 g) (T.push W x))
    (hw : Window 0 f) (le : ∀ r, 0 < r → f (freq v κ m * r) ≤ g r) :
    L.RealizesProfile W c f (τ⁻¹ • x) := by
  refine ((h.iff_realizesProfile hm ht hf).mp hx).mono
    (scaled_win h.pos m g).toRadial hw.toRadial ?_
  intro r hr
  refine le_trans ?_ (le _ (div_pos hr (freq_pos h.pos)))
  rw [mul_div_cancel₀ _ (freq_pos h.pos).ne']
end Ready
end OAI.NumberTheory.Beal.Jets
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.Requests
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe
open OAI.NumberTheory.Transcendence.Arith Profile
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}
variable {q t l u : ℝ} {D : Band} {a : Angle}
namespace Strip
section
variable {p : Nat.Primes} {b : Budget p} {g f f' : Strip b}
def Wants (g : Strip b) (q : ℝ) (D : Band) (t : ℝ) : Prop :=
  g.Ceil t ∧ ∀ r, 0 < r → q*r ∉ D → g r = 0
theorem Wants.le (h : g.Wants q D t) (r : ℝ) (hr : 0 < r) : g r ≤ D.up 0 t (q*r) := by
  by_cases hd : q*r ∈ D
  · rw [D.up_of_mem _ _ hd]
    exact (h.1 r hr).trans (le_max_right ..)
  · rw [h.2 r hr hd, D.up_of_notMem _ _ hd]
def leaf (b : Budget p) (hq : 0 < q) (a : Angle) (D : Band) (t : ℝ) : Strip b :=
  clip b _ (((a.leaf D).window_up 0 t).dilate hq)
theorem leaf_le (hq : 0 < q) (r : ℝ) (hr : 0 < r) :
    leaf b hq a D t r ≤ (a.leaf D).up 0 t (q*r) := by
  rw [leaf, clip_apply hr]
  exact min_le_left ..
theorem ratio_pos (a : Angle) : 0 < (1-a.η)/2 := by linarith [a.small]
def Lit (a : Angle) (f : Strip b) (q : ℝ) (D : Band) (t : ℝ) : Prop :=
  ∀ {r r' : ℝ}, 0 < r → q*r ∈ D →
    r' ∈ Set.Icc ((1-a.η)/2*r) ((1+a.η)/2*r) →
    min (r * ((1-a.η)/2*t)) b.energy ≤ r' * f r'
theorem lit_bot : Lit a (⊥ : Strip b) q D 0 := by
  intro r r' _ _ _
  rw [bot_apply, mul_zero, mul_zero, mul_zero]
  exact min_le_left ..
theorem lit_leaf (hq : 0 < q) (ht : 0 ≤ t) :
    Lit a (leaf b hq a D t) q D t := by
  intro r r' hr hd h
  have hr' := (mul_pos (ratio_pos a) hr).trans_le h.1
  have hleaf : q*r' ∈ a.leaf D := by
    constructor
    · rw [Angle.leaf_lo]
      exact (mul_le_mul_of_nonneg_left hd.1 (ratio_pos a).le).trans
        ((mul_left_comm ..).trans_le (mul_le_mul_of_nonneg_left h.1 hq.le))
    · rw [Angle.leaf_hi]
      refine (mul_le_mul_of_nonneg_left h.2 hq.le).trans_lt ?_
      rw [mul_left_comm]
      exact mul_lt_mul_of_pos_left hd.2 (by linarith [a.pos])
  rw [leaf, clip_apply hr', (a.leaf D).up_of_mem _ _ hleaf, max_eq_right ht,
    mul_min_of_nonneg _ _ hr'.le, mul_div_cancel₀ _ hr'.ne',
    mul_left_comm r, ← mul_assoc]
  exact min_le_min (mul_le_mul_of_nonneg_right h.1 ht) le_rfl
theorem Wants.gate (hg : g.Wants q D t) (ht : t ≤ (1-a.η)/2 * (l+u))
    (hl : Lit a f q D l) (hu : Lit a f' q D u) :
    Gate a f f' g := by
  intro r₁ r₂ r hr _ h₁ h₂
  have n₁ : 0 ≤ r₁ * f r₁ :=
    mul_nonneg ((mul_pos (ratio_pos a) hr).trans_le h₁.1).le (f.nonneg _)
  have n₂ : 0 ≤ r₂ * f' r₂ :=
    mul_nonneg ((mul_pos (ratio_pos a) hr).trans_le h₂.1).le (f'.nonneg _)
  by_cases hd : q*r ∈ D
  · rcases min_le_iff.mp (hl hr hd h₁) with h | h
    · rcases min_le_iff.mp (hu hr hd h₂) with h' | h'
      · refine le_trans ?_ (add_le_add h h')
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left ((hg.1 r hr).trans ht) hr.le
      · exact (g.low hr).trans (h'.trans (le_add_of_nonneg_left n₁))
    · exact (g.low hr).trans (h.trans (le_add_of_nonneg_right n₂))
  · rw [hg.2 r hr hd, mul_zero]
    exact add_nonneg n₁ n₂
end
end Strip
namespace Ready
variable [Profiles] (h : Ready T)
variable {m : ℕ} {τ : Gal(K/ℚ)} {g : Strip b}
include h
theorem leaf {I : Sector} (hm : m ≤ b.shifts)
    (hx : L.RealizesProfile W (.full I) ((a.leaf D).up 0 t) (τ⁻¹ • x)) :
    W.Has (T.jet I (m,emb v τ) 1
      (Strip.leaf b (freq_pos (v := v) (m := m) h.pos) a D t)).raw (T.push W x) :=
  World.supplies_full.mp (h.of_realizesProfile hm hx ((a.leaf D).window_up ..) (Strip.leaf_le _))
section
variable (hm : m ≤ b.shifts)
variable (hx : L.RealizesProfile W (.full a.left) ((a.leaf D).up 0 l) (τ⁻¹ • x))
variable (hy : L.RealizesProfile W (.full a.right) ((a.leaf D).up 0 u) (τ⁻¹ • y))
variable (hl : 0 ≤ l) (hu : 0 ≤ u) (hg : g.Wants (freq v κ m) D t)
include hm hx hy hl hu hg
theorem mul_one (ht : t ≤ (1-a.η)/2 * (l+u)) :
    W.Supplies a.cut (T.jet a.mid (m,emb v τ) 1 g) (T.push W (x*y)) := by
  rw [map_mul]
  refine T.gate_one (s := (m,_)) hm ?_ (h.leaf hm hx) (h.leaf hm hy)
  exact hg.gate ht (Strip.lit_leaf _ hl) (Strip.lit_leaf _ hu)
theorem mul_two (ht : t ≤ (1-a.η)/2 * min l u) :
    W.Supplies a.cut (T.jet a.mid (m,emb v τ) 2 g) (T.push W (x*y)) := by
  rw [map_mul]
  rw [mul_min_of_nonneg _ _ (Strip.ratio_pos a).le, le_min_iff] at ht
  refine T.gate_two (s := (m,_)) hm ?_ ?_ (h.leaf hm hx) (h.leaf hm hy)
  · refine hg.gate ?_ (Strip.lit_leaf _ hl) Strip.lit_bot
    simpa using ht.1
  · refine hg.gate ?_ Strip.lit_bot (Strip.lit_leaf _ hu)
    simpa using ht.2
end
theorem feeds (hm : m ≤ b.shifts) {c : Cut} {s : OAI.NumberTheory.Beal.Slot K}
    (hx : L.Feeds W c s t x) (hg : g.Wants (freq v κ m) s.band t) :
    W.Supplies c (T.jet c.J (m,emb v s.σ) 2 g) (T.push W x) := by
  induction hx with
  | exact hx => exact Frame.supply_exact (T.ceil_jet _ _ _ hg.1) hx
  | add _ _ ih jh => rw [map_add]; exact (ih hg).add (jh hg)
  | smul _ z ih => exact Frame.supply_smul (T.stable_jet _ _ _ _) (ih hg) z
  | @mul a s t u x y ht hx hy =>
    have hu : 0 ≤ u := le_trans (mul_nonneg (by norm_num) hg.1.nonneg) ht
    apply h.mul_two hm hx hy hu hu hg
    rw [min_self]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (by linarith [a.small] : (1:ℝ)/4 ≤ _) hu)
    linarith
end Ready
end OAI.NumberTheory.Beal.Jets
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.Aligned
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]
variable [NumberField K] {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {m j : ℕ} {s : Slot p K} {f g : Strip b} {t : ℝ}
variable {D : Band} {α : Type*}
namespace Strip
open Profile MeasureTheory
def High (g : Strip b) (D : Band) (t : ℝ) : Prop :=
  g.On D ∧ ∀ r ∈ D, t ≤ r * g r
theorem High.mono (h : g.High D t) {v : ℝ} (hle : v ≤ t) : g.High D v :=
  ⟨h.1, fun r hr => hle.trans (h.2 r hr)⟩
theorem tilt_energy (g : Strip b) (ht : 0 ≤ t) {r : ℝ} (hr : 0 < r) :
    r * g.tilt t r = max 0 (r * g r - t) := by
  rw [tilt_apply g ht hr, mul_max_of_nonneg _ _ hr.le, mul_zero,
    mul_sub, mul_div_cancel₀ _ hr.ne']
theorem High.tilt {v : ℝ} (h : g.High D (v+t)) (ht : 0 ≤ t) :
    (g.tilt t).High D v := by
  refine ⟨h.1.of_le (g.tilt_le t), fun r hr => ?_⟩
  rw [tilt_energy g ht (D.mem_pos hr)]
  exact le_max_of_le_right (le_sub_iff_add_le.mpr (h.2 r hr))
theorem On.area_eq (h : g.On D) :
    g.area = ∫ r in D, g r ∂logHaar :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero h).symm
theorem On.area_sub (h : g.On D) (hf : f.On D) :
    g.area - f.area = ∫ r in D, g r - f r ∂logHaar := by
  rw [h.area_eq, hf.area_eq,
    integral_sub g.integral.integrableOn f.integral.integrableOn]
theorem area_sub_tilt_le (h : g.On D) (ht : 0 ≤ t) :
    g.area - (g.tilt t).area ≤ t * D.width := by
  rw [h.area_sub (h.of_le (g.tilt_le t)), ← D.integral_inv, ← integral_const_mul]
  refine setIntegral_mono_on (g.integral.sub (g.tilt t).integral).integrableOn
    (D.integrable_inv.const_mul _) D.measurableSet ?_
  intro r hr
  change g r - g.tilt t r ≤ _
  rw [tilt_apply g ht (D.mem_pos hr), ← div_eq_mul_inv, sub_le_comm]
  exact le_max_right ..
theorem area_sub_tilt_eq (h : g.High D t) (ht : 0 ≤ t) :
    g.area - (g.tilt t).area = t * D.width := by
  rw [h.1.area_sub (h.1.of_le (g.tilt_le t)), ← D.integral_inv, ← integral_const_mul]
  refine setIntegral_congr_fun D.measurableSet fun r hr => ?_
  rw [tilt_apply g ht (D.mem_pos hr), max_eq_right (sub_nonneg.mpr
    ((div_le_iff₀' (D.mem_pos hr)).mpr (h.2 r hr))), sub_sub_cancel, div_eq_mul_inv]
end Strip
variable {S : Finset α} {σ : α → Slot p K} {a : P.R}
namespace Prism
variable (P)
def charge (j : ℕ) (S : Finset α) (σ : α → Slot p K) (a : P.R) : ℝ :=
  j * ∑ i ∈ S, P.w (σ i) a
theorem charge_nonneg (j : ℕ) (S : Finset α) (σ : α → Slot p K) (a : P.R) :
    0 ≤ P.charge j S σ a :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => P.w_nonneg ..)
variable [LinearOrder α]
def contacts (S : Finset α) (σ : α → Slot p K) : ℝ :=
  ∑ i ∈ S, ∑ k ∈ S.filter (· < i), P.w (σ i) (P.eta (σ k))
theorem contacts_nonneg (S : Finset α) (σ : α → Slot p K) :
    0 ≤ P.contacts S σ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => P.w_nonneg ..
@[simp] theorem contacts_empty (σ : α → Slot p K) :
    P.contacts ∅ σ = 0 := by simp [contacts]
theorem contacts_insert (σ : α → Slot p K) {x : α} (h : ∀ i ∈ S, x < i) :
    P.contacts (insert x S) σ =
      P.contacts S σ + ∑ i ∈ S, P.w (σ i) (P.eta (σ x)) := by
  have hx : x ∉ S := fun hx => lt_irrefl _ (h x hx)
  have he : (insert x S).filter (· < x) = ∅ := by
    ext k
    simp
    exact fun hk => hk.elim (by rintro rfl; exact le_rfl) (fun hk => (h _ hk).le)
  rw [contacts, Finset.sum_insert hx, he, Finset.sum_empty, zero_add, contacts,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.filter_insert, ite_eq_left (h i hi), Finset.sum_insert
    (fun hm => hx (Finset.mem_filter.mp hm).1), add_comm]
theorem contacts_charge (σ : α → Slot p K) {x : α} (h : ∀ i ∈ S, x < i) (j : ℕ) :
    (j:ℝ)^2 * P.contacts (insert x S) σ =
      (j:ℝ)^2 * P.contacts S σ + P.charge j S σ (P.eta (σ x)^j) := by
  rw [P.contacts_insert σ h, charge]
  simp_rw [w_pow, ← Finset.mul_sum]
  rw [mul_add, sq, mul_assoc (j:ℝ) _ (∑ i ∈ S, _)]
end Prism
namespace Frame
def joint (j : ℕ) (S : Finset α) (σ : α → Slot p K) (g : Strip b) : BProbe L I T.X :=
  S.sup fun i => T.jet I (σ i) j g
theorem joint_le (j : ℕ) (S : Finset α) (σ : α → Slot p K) (g : Strip b) :
    T.joint I j S σ g ≤ T.F I g :=
  Finset.sup_le fun _ _ => T.jet_le _ _ _ _
theorem stable_joint (j : ℕ) (S : Finset α) (σ : α → Slot p K) (g : Strip b) :
    (T.joint I j S σ g).Stable :=
  stable_finset_sup fun _ _ => T.stable_jet I _ _ _
theorem loss_jet_le (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) (ha : P.ev s a ≠ 0)
    (hg : g.On D) : T.C.loss a (T.jet I s j g) ≤ D.width * (j * P.w s a) := by
  rw [Coeff.loss, T.cap_jet I hs hj]
  refine (sub_le_sub_left (T.le_cap_star_jet I hs hj ha g) _).trans ?_
  rw [← mul_sub, mul_comm D.width, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Strip.area_sub_tilt_le hg (P.w_nonneg ..))
    (Nat.cast_nonneg _)
theorem loss_joint_le (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj : j ≤ 2)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) (hg : g.On D) :
    T.C.loss a (T.joint I j S σ g) ≤ D.width * P.charge j S σ a := by
  rw [Prism.charge, Finset.mul_sum, Finset.mul_sum]
  exact (T.C.loss_finset_sup S _ (fun _ _ => T.stable_jet I _ _ _) a).trans
    (Finset.sum_le_sum fun i hi => T.loss_jet_le I (hs i hi) hj (ha i hi) hg)
theorem exists_complement (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj₀ : 1 ≤ j) (hj : j ≤ 2)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) :
    ∃ c : P.R, (∀ i ∈ S, P.ev (σ i) c ≠ 0) ∧
      P.charge j S σ a + P.charge j S σ c = j * (S.card * P.charge j S σ a) ∧
      ∀ g, T.C.star (a*c) (T.joint I j S σ g) =
        T.joint I j S σ (g.tilt (P.charge j S σ a)) := by
  obtain ⟨z, c, hz, hn, hw, hd⟩ := P.common_teich S σ j a ha
  have dvd i (hi : i ∈ S) : P.eta (σ i) ^ j ∣ z - a*c :=
    (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun i => P.eta (σ i)) hi) j).trans hd
  have eq i (hi : i ∈ S) : P.ev (σ i) z = P.ev (σ i) (a*c) := by
    rw [← sub_eq_zero, ← map_sub, P.ker]
    exact (dvd_pow_self _ (by omega : j ≠ 0)).trans (dvd i hi)
  have hc i (hi : i ∈ S) : P.ev (σ i) c ≠ 0 := by
    have := P.teich_ne hz hn (σ i)
    rw [eq i hi, map_mul] at this
    exact right_ne_zero_of_mul this
  refine ⟨c, hc, ?_, ?_⟩
  · rw [Prism.charge, Prism.charge, ← mul_add, ← Finset.sum_add_distrib,
      ← nsmul_eq_mul S.card, ← Finset.sum_const]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← P.w_mul (ha i hi) (hc i hi), Prism.w, ← eq i hi]
    exact hw _
  · intro g
    rw [joint, Coeff.star_finset_sup, joint]
    refine Finset.sup_congr rfl fun i hi => ?_
    rw [← T.star_congr I (hs i hi) hj (dvd i hi), T.jet_teich I _ _ hz hn, hw, Prism.charge]
theorem loss_joint_of (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj₀ : 1 ≤ j) (hj : j ≤ 2)
    (ht : 0 ≤ t)
    (cap : ∀ g : Strip b, g.High D t →
      (T.joint I j S σ g).cap = j * (S.card * g.area) - D.width * t)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) (hg : g.High D (t + P.charge j S σ a)) :
    T.C.loss a (T.joint I j S σ g) = D.width * P.charge j S σ a := by
  obtain ⟨c, hc, eq, star⟩ := T.exists_complement I hs hj₀ hj ha
  have hn := P.charge_nonneg j S σ a
  apply (T.loss_joint_le I hs hj ha hg.1).antisymm
  apply le_of_add_le_add_right (a := D.width * P.charge j S σ c)
  calc
    _ = T.C.loss (a*c) (T.joint I j S σ g) := by
      rw [← mul_add, eq, Coeff.loss, star,
        cap _ (hg.mono (le_add_of_nonneg_right hn)), cap _ (hg.tilt hn),
        sub_sub_sub_cancel_right, ← mul_sub, ← mul_sub,
        Strip.area_sub_tilt_eq (hg.mono (le_add_of_nonneg_left ht)) hn]
      ring
    _ ≤ _ := (T.C.loss_mul (T.stable_joint I _ _ _ _) ..).trans
      (add_le_add le_rfl (T.loss_joint_le I hs hj hc hg.1))
theorem peel [DecidableEq α] {x : α}
    (hx : (σ x).1 ≤ b.shifts) (hj : j ≤ 2) (S : Finset α) (g : Strip b) :
    (T.joint I j (insert x S) σ g).cap =
      (T.C.star (P.eta (σ x)^j) (T.joint I j S σ g)).cap + j * g.area := by
  have he : T.joint I j (insert x S) σ g =
      T.jet I (σ x) j g ⊔ T.joint I j S σ g := Finset.sup_insert
  rw [← T.C.cap_add (P.eta (σ x)^j), T.C.ker_interval ?_ (T.joint_le _ _ _ _ _),
    ← T.jet_eq_ker I hx hj, T.cap_jet I hx hj, he,
    Coeff.star_sup, T.kill_jet I hx hj, bot_sup_eq]
  rw [he, ← T.jet_eq_ker I hx hj]
  exact le_sup_left
variable [LinearOrder α]
theorem cap_joint (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (inj : Set.InjOn σ S)
    (hj₀ : 1 ≤ j) (hj : j ≤ 2)
    (hg : g.High D ((j:ℝ)^2 * P.contacts S σ)) :
    (T.joint I j S σ g).cap =
      j * (S.card * g.area) - D.width * ((j:ℝ)^2 * P.contacts S σ) := by
  induction S using Finset.induction_on_min generalizing g with
  | empty => simp [joint]
  | insert x S hx ih =>
    have sub := Finset.subset_insert x S
    have mx := Finset.mem_insert_self x S
    have nx : x ∉ S := fun h => lt_irrefl _ (hx x h)
    have shifts := fun i hi => hs i (sub hi)
    have ih' g := @ih g shifts (inj.mono sub)
    have nz i (hi : i ∈ S) : P.ev (σ i) (P.eta (σ x)^j) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ (P.ev_eta_ne (fun he => (hx i hi).ne (inj mx (sub hi) he.symm)))
    rw [P.contacts_charge σ hx j] at hg ⊢
    have pos := mul_nonneg (sq_nonneg (j:ℝ)) (P.contacts_nonneg S σ)
    rw [T.peel I (hs x mx) hj, Coeff.cap_star,
      T.loss_joint_of I shifts hj₀ hj pos ih' nz hg,
      ih' _ (hg.mono (le_add_of_nonneg_right (P.charge_nonneg ..))),
      Finset.card_insert_of_notMem nx, Nat.cast_add, Nat.cast_one]
    ring
theorem cap_star_joint (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (inj : Set.InjOn σ S)
    (hj₀ : 1 ≤ j) (hj : j ≤ 2) (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0)
    (hg : g.High D ((j:ℝ)^2 * P.contacts S σ + P.charge j S σ a)) :
    (T.C.star a (T.joint I j S σ g)).cap =
      j * (S.card * g.area) - D.width * ((j:ℝ)^2 * P.contacts S σ + P.charge j S σ a) := by
  have pos := mul_nonneg (sq_nonneg (j:ℝ)) (P.contacts_nonneg S σ)
  rw [Coeff.cap_star, T.loss_joint_of I hs hj₀ hj pos
    (fun _ => T.cap_joint I hs inj hj₀ hj) ha hg, T.cap_joint I hs inj hj₀ hj
      (hg.mono (le_add_of_nonneg_right (P.charge_nonneg ..))),
    mul_add, sub_add_eq_sub_sub]
end Frame
end OAI.NumberTheory.Beal.Jets
end
end
end
