import Conjectures.Goldbach.OaiDec12B19Schanuel.Part026Plane
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part033TailLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part046Radial
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part049Disc
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part052Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part053NormalRegister
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part058DiskProducts
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part069Blocks
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part075Cost
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part082Distance
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part097RecordBounds
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part106Invariance
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part112Equivariance
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Pair
section

/-!
# Label spaces and vertical actions

A `Strand` records label spaces at each scale and a Gaussian matrix action.
We define products, equivalences and the action of return maps on states.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTest

open Growth Circuit Return CAT
open scoped Alphabet unitInterval

variable {ι : Type} {B : ScaledFamily ι}

structure Strand (B : ScaledFamily ι) where
  X : ι → Type
  alphabet : ∀ i, Alphabet (X i)
  rot : ∀ i, GaussianGL →* Equiv.Perm (X i)

instance fieldsch19559p0 : OAI.schProjectionType (@Strand.alphabet) := @Strand.alphabet

variable {S T U V : Strand B}

namespace Strand

/-- StateFamily states on a strand -/
abbrev At (S : Strand B) := StateFamily B S.X

abbrev hot (S : Strand B) : S.At := StateFamily.anchor B S.X 1

/-- Vertical action on the states. -/
abbrev act (S : Strand B) (i : ι) (g : GaussianGL) : B.arena i (S.X i) → B.arena i (S.X i) :=
  run (S.rot i g)

lemma isometry_act (S : Strand B) (i : ι) (g : GaussianGL) : Isometry (S.act i g) :=
  isometry_run _

/-- Vertical action of a return script. -/
abbrev repaint (p : RotationTree ι GaussianGL) (x : S.At) : S.At :=
  fun i => p.run i (S.act i) (x i)

lemma repaint_apply (p : RotationTree ι GaussianGL) (x : S.At) (i : ι) :
    repaint p x i = p.run i (S.act i) (x i) := rfl

/-- A script applied with any family of gates fixes the hot point. -/
lemma run_hot {Γ : Type} (p : RotationTree ι Γ) (i : ι) (g : Γ → Equiv.Perm (S.X i)) :
    p.run i (fun a => run (g a)) (S.hot i) = S.hot i := by
  refine p.run_prop (P := (· = S.hot i)) ?_ ?_ ?_ i rfl
  · intro a x hx
    rw [hx]
    exact (B.arena i).run_anchor _ _
  · intro t x y hx hy
    rw [hx, hy, chord_same]
  · intro f hf
    rw [show f = ContinuousMap.const _ (S.hot i) from ContinuousMap.ext hf, wCenter_const]

lemma repaint_hot (S : Strand B) (p : RotationTree ι GaussianGL) :
    repaint p S.hot = S.hot :=
  funext fun i => run_hot p i (S.rot i)

abbrev prod (S T : Strand B) : Strand B where
  X i := S.X i × T.X i
  alphabet i := inferInstance
  rot i := {
    toFun g := Equiv.prodCongr (S.rot i g) (T.rot i g)
    map_one' := by rw [map_one, map_one]; rfl
    map_mul' := fun _ _ => by rw [map_mul, map_mul]; rfl }

abbrev mate (x : S.At) (y : T.At) : (S.prod T).At := x.pack y

lemma hot_prod (S T : Strand B) : (S.prod T).hot = mate S.hot T.hot :=
  funext fun i => (B.arena i).anchor_prod ..

lemma mate_apply (x : S.At) (y : T.At) (i : ι) : mate x y i = (Wiring.pack (x i) (y i)) := rfl

lemma sq_mate (x x' : S.At) (y y' : T.At) :
    StateFamily.sq (mate x y) (mate x' y') = x.sq x' + y.sq y' := by
  simp only [StateFamily.sq, ← Scale.eval_add]
  exact B.eval_congr (.of_forall fun i => Nice.sq_pack (x i) (x' i) (y i) (y' i))

lemma d_mate_right (x x' : S.At) (y : T.At) :
    StateFamily.distRoot (mate x y) (mate x' y) = x.distRoot x' :=
  B.root.eval_congr (.of_forall fun i => dist_pack_right (x i) (x' i) (y i))

lemma d_mate_left (x : S.At) (y y' : T.At) :
    StateFamily.distRoot (mate x y) (mate x y') = y.distRoot y' :=
  B.root.eval_congr (.of_forall fun i => dist_pack_left (x i) (y i) (y' i))

/-- Chord, typed. -/
abbrev weft (x y : S.At) (t : I) : S.At := x.geo y t

lemma weft_self (x : S.At) (t : I) : weft x x t = x :=
  funext fun _ => chord_same ..

lemma weft_mate (x x' : S.At) (y y' : T.At) (t : I) :
    weft (mate x y) (mate x' y') t = mate (weft x x' t) (weft y y' t) :=
  funext fun i => chord_pack (x i) (x' i) (y i) (y' i) t

lemma run_pair {Γ X Y : Type} {A : StateSpace} (p : RotationTree ι Γ) (i : ι)
    (e : Γ → Equiv.Perm X) (f : Γ → Equiv.Perm Y) (x : A X) (y : A Y) :
    p.run i (fun g => run (Equiv.prodCongr (e g) (f g))) ((Wiring.pack x y)) =
      (Wiring.pack (p.run i (fun g => run (e g)) x) (p.run i (fun g => run (f g)) y)) := by
  -- As in Return/Apply.
  refine p.run_rel₃ (R := fun u v w => u = (Wiring.pack v w)) ?_ ?_ ?_ i rfl
  · rintro g _ v w rfl
    exact run_par (e g) (f g) v w
  · rintro t _ v w _ v' w' rfl rfl
    exact chord_pack v v' w w' t
  · intro u v w hu
    exact (PreservesInterpolation.wMap_pack.map v w u (fun z => (hu z).symm)).symm

lemma repaint_mate (p : RotationTree ι GaussianGL) (x : S.At) (y : T.At) :
    repaint p (mate x y) = mate (repaint p x) (repaint p y) :=
  funext fun i => run_pair p i (S.rot i) (T.rot i) (x i) (y i)

/-- Equivalence of strands -/
structure Zip (S T : Strand B) where
  perm : ∀ i, S.X i ≃ T.X i
  rotates : ∀ i g a, perm i (S.rot i g a) = T.rot i g (perm i a)

namespace Zip

abbrev send (e : Zip S T) (x : S.At) : T.At := fun i => run (e.perm i) (x i)

lemma hot (e : Zip S T) : e.send S.hot = T.hot :=
  funext fun i => (B.arena i).run_anchor (e.perm i) 1

lemma send_sq (e : Zip S T) (x y : S.At) :
    StateFamily.sq (e.send x) (e.send y) = x.sq y :=
  B.eval_congr (.of_forall fun i => congrArg (· ^ 2) (dist_run (e.perm i) (x i) (y i)))

lemma repaint_send (e : Zip S T) (p : RotationTree ι GaussianGL) (x : S.At) :
    repaint p (e.send x) = e.send (repaint p x) := by
  funext i
  symm
  -- As in Return/Apply.
  refine p.run_rel (actX := S.act i) (actY := T.act i)
    (R := fun u v => run (e.perm i) u = v) ?_ ?_ ?_ i rfl
  · rintro g u _ rfl
    rw [act, act, ← run_seq, ← run_seq]
    congr 1
    exact Equiv.ext (e.rotates i g)
  · rintro t u _ u' _ rfl rfl
    exact run_chord (e.perm i) u u' t
  · intro u v h
    exact (PreservesInterpolation.wMap_run (e.perm i)).map u v h

abbrev refl (S : Strand B) : Zip S S where
  perm _ := Equiv.refl _
  rotates _ _ _ := rfl

lemma refl_send (x : S.At) : (refl S).send x = x :=
  funext fun i => run_id (x i)

abbrev symm (e : Zip S T) : Zip T S where
  perm i := (e.perm i).symm
  rotates i g a := (e.perm i).symm_apply_eq.mpr (by rw [e.rotates, Equiv.apply_symm_apply])

lemma symm_send (e : Zip S T) (x : S.At) : e.symm.send (e.send x) = x :=
  funext fun i => run_inv (e.perm i) (x i)

abbrev trans (e : Zip S T) (f : Zip T U) : Zip S U where
  perm i := (e.perm i).trans (f.perm i)
  rotates i g a := by rw [Equiv.trans_apply, e.rotates, f.rotates]; rfl

lemma trans_send (e : Zip S T) (f : Zip T U) (x : S.At) :
    (e.trans f).send x = f.send (e.send x) :=
  funext fun i => run_seq (e.perm i) (f.perm i) (x i)

abbrev prod (e : Zip S U) (f : Zip T V) : Zip (S.prod T) (U.prod V) where
  perm i := Equiv.prodCongr (e.perm i) (f.perm i)
  rotates i g a := Prod.ext (e.rotates i g a.1) (f.rotates i g a.2)

lemma prod_send (e : Zip S U) (f : Zip T V) (x : S.At) (y : T.At) :
    (e.prod f).send (mate x y) = mate (e.send x) (f.send y) :=
  funext fun i => run_par (e.perm i) (f.perm i) (x i) (y i)

end Zip

/-- Equivalence of states via equivalence of strands -/
def Alike (x : S.At) (y : T.At) : Prop :=
  ∃ e : Zip S T, e.send x = y

namespace Alike

variable {x : S.At} {y : T.At} {z : U.At}

lemma refl (x : S.At) : Alike x x :=
  ⟨_, Zip.refl_send x⟩

lemma symm : Alike x y → Alike y x := by
  rintro ⟨e, rfl⟩
  exact ⟨_, e.symm_send x⟩

lemma trans : Alike x y → Alike y z → Alike x z := by
  rintro ⟨e, rfl⟩ ⟨f, rfl⟩
  exact ⟨_, e.trans_send f x⟩

lemma prod {x' : U.At} {y' : V.At} :
    Alike x x' → Alike y y' → Alike (mate x y) (mate x' y') := by
  rintro ⟨e, rfl⟩ ⟨f, rfl⟩
  exact ⟨_, e.prod_send f x y⟩

variable (x y z)

lemma swap : Alike (mate x y) (mate y x) :=
  ⟨⟨fun _ => Equiv.prodComm .., fun _ _ _ => rfl⟩,
    funext fun i => run_swap (x i) (y i)⟩

lemma assoc : Alike (mate (mate x y) z) (mate x (mate y z)) :=
  ⟨⟨fun _ => Equiv.prodAssoc .., fun _ _ _ => rfl⟩,
    funext fun i => run_assoc (x i) (y i) (z i)⟩

lemma shuffle (w : V.At) :
    Alike (mate (mate x y) (mate z w)) (mate (mate x z) (mate y w)) := by
  refine (assoc ..).trans (.trans (.prod (.refl x) ?_) (.symm (.assoc ..)))
  exact (assoc ..).symm.trans (.trans (.prod (.swap y z) (.refl w)) (.assoc ..))

end Alike

/-- A family of commuting gates, e.g. for a horizontal action -/
structure Tow (S : Strand B) (Γ : Type) where
  gate : ∀ i, Γ → Equiv.Perm (S.X i)
  comm : ∀ i a g, Commute (gate i a) (S.rot i g)

namespace Tow

variable {Γ : Type} (e : Tow S Γ)

abbrev pull (p : RotationTree ι Γ) (x : S.At) : S.At :=
  fun i => p.run i (fun a => run (e.gate i a)) (x i)

lemma pull_hot (p : RotationTree ι Γ) : e.pull p S.hot = S.hot :=
  funext fun i => run_hot p i (e.gate i)

abbrev pad (T : Strand B) : Tow (S.prod T) Γ where
  gate i a := Equiv.prodCongr (e.gate i a) (Equiv.refl _)
  comm i a g := Equiv.ext fun x =>
    Prod.ext (DFunLike.congr_fun (e.comm i a g).eq x.1) rfl

lemma pad_pull_hot (T : Strand B) (p : RotationTree ι Γ) (x : S.At) :
    (e.pad T).pull p (mate x T.hot) = mate (e.pull p x) T.hot := by
  funext i
  refine (run_pair p i (e.gate i) (fun _ => Equiv.refl _) (x i) (T.hot i)).trans ?_
  rw [run_hot]
  rfl

end Tow

end Strand

end OAI.NumberTheory.Transcendence.Schanuel.EllipticTest

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Criterion
section

section
noncomputable section

open OAI.Analysis

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Circuit Return CAT
open scoped Alphabet unitInterval

namespace EllipticReturn.Probe

variable {A : StateSpace} {X Y G : Type} [Group G]
variable {ρ : G →* Equiv.Perm X} {Δ : A X → ℝ}

lemma continuous (h : Probe ρ Δ) : Continuous Δ :=
  have ht : LipschitzWith 10 Δ := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [Real.dist_eq, NNReal.coe_ofNat] using h.lip x y
  ht.continuous

lemma bigger {H : Type} [Group H] (τ : H →* Equiv.Perm X) (j : G →* H)
    (h : Probe (τ.comp j) Δ) : Probe τ Δ :=
  {h with invariant := fun e he => h.invariant e (fun g => he (j g))}

lemma precomp (h : Probe ρ Δ) {τ : G →* Equiv.Perm Y} {f : A Y → A X}
    (hf : Isometry f) (hw : WMap f)
    (he : ∀ e : Equiv.Perm Y, (∀ g, Commute e (τ g)) →
      ∃ e' : Equiv.Perm X, (∀ g, Commute e' (ρ g)) ∧ ∀ x, f (run e x) = run e' (f x)) :
    Probe τ (fun x => Δ (f x)) where
  nonneg _ := h.nonneg _
  lip x y := (h.lip (f x) (f y)).trans_eq (by rw [hf.dist_eq])
  chord_le x y t := by
    rw [hf.map_chord]
    exact h.chord_le ..
  w_le u b hu := by
    let v : C(Circle, A X) := ⟨_, hw.continuous.comp u.continuous⟩
    rw [hw.map u v (fun _ => rfl)]
    exact h.w_le v b hu
  invariant e he' x := by
    obtain ⟨e', hcomm, hx⟩ := he e he'
    rw [hx, h.invariant _ hcomm]

lemma relabel (h : Probe ρ Δ) {τ : G →* Equiv.Perm Y}
    (e : Y ≃ X) (he : ∀ g a, e (τ g a) = ρ g (e a)) :
    Probe τ (fun x => Δ (run e x)) := by
  refine h.precomp (isometry_run (show (GateSystem.Gate Y X) from e)) (PreservesInterpolation.wMap_run (show (GateSystem.Gate Y X) from e))
    (fun p hp => ?_)
  refine ⟨e.symm.trans (p.trans e), fun g => ?_, fun x => ?_⟩
  · apply Equiv.ext
    intro a
    obtain ⟨b, rfl⟩ := e.surjective a
    change e (p (e.symm (ρ g (e b)))) = ρ g (e (p (e.symm (e b))))
    rw [← he, ← he, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact congrArg e (DFunLike.congr_fun (hp g).eq b)
  · change run e (run p x) = run ((GateSystem.seq (invG e) (GateSystem.seq p e))) (run e x)
    rw [run_seq, run_inv, run_seq]

end EllipticReturn.Probe

namespace EllipticTest

open EllipticReturn Strand Filter

variable {ι : Type} {B : ScaledFamily ι} {S T : Strand B}

structure Trial (S : Strand B) where
  Δ : ∀ i, B.arena i (S.X i) → ℝ
  ok : ∀ᶠ i in B.U, Probe (S.rot i) (Δ i)

namespace Trial

/-- Numerical value of the test -/
def val (d : Trial S) (x : S.At) : RealGerm B.U :=
  B.root.eval fun i => d.Δ i (x i)

lemma val_nonneg (d : Trial S) (x : S.At) : 0 ≤ d.val x :=
  B.root.eval_nonneg (d.ok.mono fun _ h => h.nonneg _)

lemma val_sub (d : Trial S) (x y : S.At) :
    |d.val x - d.val y| ≤ 10 * x.distRoot y := by
  rw [val, val, ← Scale.eval_sub, ← Scale.eval_abs, StateFamily.distRoot,
    ← map_ofNat (algebraMap ℝ (RealGerm B.U)) 10, ← B.root.eval_const_mul]
  exact B.root.eval_mono (d.ok.mono fun _ h => h.lip ..)

lemma val_weft (d : Trial S) (x y : S.At) (t : I) :
    d.val (weft x y t) ≤ max (d.val x) (d.val y) := by
  rw [val, val, val, ← Scale.eval_max]
  exact B.root.eval_mono (d.ok.mono fun _ h => h.chord_le ..)

lemma val_pull (d : Trial S) {Γ : Type} (e : Tow S Γ) (p : RotationTree ι Γ) (x : S.At) :
    d.val (e.pull p x) ≤ d.val x := by
  refine B.root.eval_mono (d.ok.mono fun i h => ?_)
  refine p.run_prop (P := fun y => d.Δ i y ≤ d.Δ i (x i)) ?_ ?_ ?_ i le_rfl
  · intro a y hy
    rwa [h.invariant _ (e.comm i a)]
  · intro t y z hy hz
    exact (h.chord_le y z t).trans (max_le hy hz)
  · intro u hu
    exact h.w_le u _ hu

/-- Pull a trial back along a relabeling -/
abbrev back (d : Trial T) (e : Zip S T) : Trial S where
  Δ i x := d.Δ i (run (e.perm i) x)
  ok := d.ok.mono fun i h => h.relabel (e.perm i) (e.rotates i)

lemma val_back (d : Trial T) (e : Zip S T) (x : S.At) :
    (d.back e).val x = d.val (e.send x) := rfl

/-- Plug in an input on the left -/
abbrev plugLeft (d : Trial (S.prod T)) (x : S.At) : Trial T where
  Δ i y := d.Δ i ((Wiring.pack (x i) y))
  ok := d.ok.mono fun i h => by
    refine h.precomp (isometry_pack_left (x i)) ⟨(isometry_pack_left (x i)).continuous, ?_⟩ ?_
    · intro u v hu
      simpa only [wCenter_const] using
        PreservesInterpolation.wMap_pack.map (ContinuousMap.const _ (x i)) u v hu
    · intro e he
      refine ⟨Equiv.prodCongr (Equiv.refl _) e, ?_, ?_⟩
      · exact fun g => Equiv.ext fun a => Prod.ext rfl (DFunLike.congr_fun (he g).eq a.2)
      · intro y
        refine Eq.trans ?_ (run_par idG e (x i) y).symm
        rw [run_id]

lemma val_plugLeft (d : Trial (S.prod T)) (x : S.At) (y : T.At) :
    (d.plugLeft x).val y = d.val (mate x y) := rfl

end Trial

/-- Base states -/
abbrev BaseFam (B : ScaledFamily ι) := ∀ ⦃S : Strand B⦄, S.At → Prop

structure Grounded (P : BaseFam B) : Prop where
  hot (S : Strand B) : P (Strand.hot S)
  zip {S T : Strand B} (e : Zip S T) {x : S.At} : P x → P (e.send x)
  mate {S T : Strand B} {x : S.At} {y : T.At} : P x → P y → P (mate x y)

def Pass (P : BaseFam B) (x : S.At) (ε : ℝ) : Prop :=
  ∀ (d : Trial S) (b : RealGerm B.U), (∀ y, P y → d.val y ≤ b) →
    d.val x ≤ b + algebraMap ℝ _ ε

namespace Pass

variable {P : BaseFam B} {x x' : S.At} {y : T.At} {ε ε' : ℝ}

lemma mono (hx : Pass P x ε) (h : ε ≤ ε') : Pass P x ε' :=
  fun d b hb => (hx d b hb).trans (add_le_add le_rfl ((algebraMap_strictMono _).monotone h))

lemma base (hx : P x) : Pass P x 0 :=
  fun _ _ hb => by rw [map_zero, add_zero]; exact hb x hx

lemma weft (hx : Pass P x ε) (hx' : Pass P x' ε) (t : I) :
    Pass P (Strand.weft x x' t) ε :=
  fun d b hb => (d.val_weft x x' t).trans (max_le (hx d b hb) (hx' d b hb))

lemma tow (hx : Pass P x ε) {Γ : Type} (e : Tow S Γ) (p : RotationTree ι Γ) :
    Pass P (e.pull p x) ε :=
  fun d b hb => (d.val_pull e p x).trans (hx d b hb)

lemma close (hx : Pass P x ε) {r : ℝ} (hd : x.distRoot x' ≤ algebraMap ℝ _ r) :
    Pass P x' (ε + 10 * r) := by
  rw [StateFamily.distRoot_comm] at hd
  intro d b hb
  rw [map_add, ← add_assoc, map_mul, map_ofNat]
  exact ((sub_le_iff_le_add').mp (abs_le.mp (d.val_sub x' x)).2).trans
    (add_le_add (hx d b hb) (mul_le_mul_of_nonneg_left hd (by norm_num)))

lemma alike (hx : Pass P x ε) (h : Grounded P) (e : Alike x y) :
    Pass P y ε := by
  obtain ⟨f, rfl⟩ := e
  exact fun d b hb => hx (d.back f) b (fun _ hz => hb _ (h.zip f hz))

lemma base_mate (hx : P x) (hy : Pass P y ε) (h : Grounded P) :
    Pass P (mate x y) ε :=
  fun d b hb => hy (d.plugLeft x) b (fun _ hz => hb _ (h.mate hx hz))

lemma mate_base (hx : Pass P x ε) (hy : P y) (h : Grounded P) :
    Pass P (mate x y) ε :=
  (base_mate hy hx h).alike h (.swap ..)

/-- Product of passes -/
lemma prod (hx : Pass P x ε) (hy : Pass P y ε') (h : Grounded P) :
    Pass P (mate x y) (ε + ε') := by
  intro d b hb
  rw [map_add, ← add_assoc]
  exact hy (d.plugLeft x) _ (fun _ hz => hx.mate_base hz h d b hb)

end Pass

/-!
## Stabilization

We relax by allowing padding with the hot state on an auxiliary strand.
This enables a cancellation principle by dilution; see below.
-/

def Padded (P : BaseFam B) (x : S.At) (ε : ℝ) : Prop :=
  ∃ T : Strand B, Pass P (mate x T.hot) ε

def Steady (P : BaseFam B) (x : S.At) : Prop :=
  ∀ ε > 0, Padded P x ε

variable {P : BaseFam B} {x x' : S.At} {y : T.At} {ε ε' : ℝ}

lemma Padded.cancel_hot (hx : Padded P (mate x T.hot) ε) (h : Grounded P) : Padded P x ε := by
  obtain ⟨U, hU⟩ := hx
  refine ⟨T.prod U, ?_⟩
  rw [hot_prod]
  exact hU.alike h (.assoc ..)

lemma Padded.close (hx : Padded P x ε) {r : ℝ} (hd : x.distRoot x' ≤ algebraMap ℝ _ r) :
    Padded P x' (ε + 10 * r) := by
  obtain ⟨U, hU⟩ := hx
  exact ⟨U, hU.close (by rwa [d_mate_right])⟩

lemma Pass.steady (hx : Pass P x 0) (h : Grounded P) : Steady P x :=
  fun _ he => ⟨S, (hx.mate_base (h.hot S) h).mono he.le⟩

namespace Steady

lemma base (hx : P x) (h : Grounded P) : Steady P x :=
  (Pass.base hx).steady h

lemma hot (h : Grounded P) (S : Strand B) : Steady P S.hot :=
  base (h.hot S) h

lemma of_approx (hx : ∀ r > (0:ℝ), ∃ z : S.At, Steady P z ∧ z.distRoot x ≤ algebraMap ℝ _ r) :
    Steady P x := by
  intro ε he
  obtain ⟨z, hz, hd⟩ := hx (ε / 20) (by positivity)
  rw [show ε = ε / 2 + 10 * (ε / 20) by ring]
  exact (hz _ (half_pos he)).close hd

lemma of_approx_sq
    (hx : ∀ r > (0:ℝ), ∃ z : S.At, Steady P z ∧ z.sq x ≤ algebraMap ℝ _ r) :
    Steady P x := by
  refine of_approx (fun r hr => ?_)
  obtain ⟨z, hz, hd⟩ := hx (r^2) (by positivity)
  exact ⟨z, hz, (z.distRoot_le_iff _ hr.le).mpr hd⟩

lemma congr (hx : Steady P x) (hd : x.sq x' = 0) : Steady P x' :=
  of_approx_sq fun _ hr => ⟨x, hx, by
    rw [hd, ← map_zero (algebraMap ℝ (RealGerm B.U))]
    exact (algebraMap_strictMono _).monotone hr.le⟩

lemma prod (hx : Steady P x) (hy : Steady P y) (h : Grounded P) :
    Steady P (mate x y) := by
  intro ε he
  obtain ⟨U, hU⟩ := hx _ (half_pos he)
  obtain ⟨V, hV⟩ := hy _ (half_pos he)
  refine ⟨U.prod V, ?_⟩
  rw [hot_prod, ← add_halves ε]
  exact (hU.prod hV h).alike h (.shuffle ..)

lemma chord (hx : Steady P x) (hx' : Steady P x') (h : Grounded P) (t : I) :
    Steady P (weft x x' t) := by
  intro ε he
  obtain ⟨U, hU⟩ := hx ε he
  obtain ⟨V, hV⟩ := hx' ε he
  refine ⟨U.prod V, ?_⟩
  rw [← weft_self (U.prod V).hot t, ← weft_mate, hot_prod]
  apply Pass.weft
  · exact (hU.mate_base (h.hot V) h).alike h (.assoc ..)
  · exact (hV.mate_base (h.hot U) h).alike h
      (.trans (.assoc ..) (.prod (.refl _) (.swap ..)))

lemma alike (hx : Steady P x) (h : Grounded P) (e : Alike x y) : Steady P y := by
  intro ε he
  obtain ⟨U, hU⟩ := hx ε he
  exact ⟨U, hU.alike h (e.prod (.refl _))⟩

lemma tow (hx : Steady P x) {Γ : Type} (e : Tow S Γ) (p : RotationTree ι Γ) :
    Steady P (e.pull p x) := by
  intro ε he
  obtain ⟨U, hU⟩ := hx ε he
  exact ⟨U, by rw [← e.pad_pull_hot]; exact hU.tow _ _⟩

/-! ## Dilution and cancellation -/

/-- Dilute a spectator: average with itself in a separate register. -/
private lemma dilute (hx : Steady P (mate x y)) (h : Grounded P) :
    ∃ U : Strand B, ∃ z : U.At, Steady P (mate x z) ∧ z.sq U.hot = y.sq T.hot / 2 := by
  have h₁ := (hx.prod (hot h T) h).alike h (.assoc ..)
  have h₂ := h₁.alike h (.prod (.refl _) (.swap ..))
  have h₃ := h₁.chord h₂ h halfTime
  rw [weft_mate, weft_self, weft_mate] at h₃
  refine ⟨T.prod T, _, h₃, ?_⟩
  rw [hot_prod, sq_mate]
  rw [StateFamily.sq, StateFamily.sq, StateFamily.sq, ← Scale.eval_add,
    ← map_ofNat (algebraMap ℝ (RealGerm B.U)) 2, ← B.eval_div_const]
  refine B.eval_congr (.of_forall fun i => ?_)
  simp only [weft, StateFamily.geo, dist_chord_left, dist_chord_right, coe_halfTime]
  rw [dist_comm (T.hot i) (y i)]
  ring

open scoped Topology in
private lemma dilute_arbitrarily (hx : Steady P (mate x y)) (h : Grounded P)
    {C : ℝ} (hd : y.sq T.hot ≤ algebraMap ℝ _ C) (r : ℝ) (hr : 0 < r) :
    ∃ U : Strand B, ∃ z : U.At, Steady P (mate x z) ∧ z.sq U.hot ≤ algebraMap ℝ _ r := by
  have hN (n : ℕ) : ∃ U : Strand B, ∃ z : U.At, Steady P (mate x z) ∧
      z.sq U.hot ≤ algebraMap ℝ _ (C / 2^n) := by
    induction n with
    | zero => rw [pow_zero, div_one]; exact ⟨_, _, hx, hd⟩
    | succ n ih =>
      obtain ⟨U, z, hz, hc⟩ := ih
      obtain ⟨V, t, ht, he⟩ := dilute hz h
      refine ⟨V, t, ht, ?_⟩
      rw [he, pow_succ, ← div_div, map_div₀, map_ofNat]
      gcongr
  have ht : Tendsto (fun n : ℕ => C / 2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hr)).exists
  obtain ⟨U, z, hz, hc⟩ := hN n
  exact ⟨U, z, hz, hc.trans ((algebraMap_strictMono _) hn).le⟩

lemma fst (hx : Steady P (mate x y)) (h : Grounded P)
    {C : ℝ} (hd : y.sq T.hot ≤ algebraMap ℝ _ C) :
    Steady P x := by
  intro ε he
  obtain ⟨U, z, hz, hc⟩ := dilute_arbitrarily hx h hd ((ε / 20)^2) (by positivity)
  rw [show ε = ε / 2 + 10 * (ε / 20) by ring]
  refine ((hz _ (half_pos he)).close (x' := mate x U.hot) ?_).cancel_hot h
  rw [d_mate_left]
  exact (z.distRoot_le_iff _ (by positivity)).mpr hc

lemma snd (hx : Steady P (mate x y)) (h : Grounded P)
    {C : ℝ} (hd : x.sq S.hot ≤ algebraMap ℝ _ C) :
    Steady P y :=
  (hx.alike h (.swap ..)).fst h hd

end Steady

end EllipticTest

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Family
section

/-!
# Transport along elliptic paths

The quadrilateral tests imply compatibility of a family of transported
states with the return maps in the limiting metric.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Return Circuit CAT Growth Filter EllipticReturn
open scoped Alphabet Topology

namespace EllipticTest

open Strand

variable {ι : Type} {R : Rules} {U : Ultrafilter ι} {s : RotationTree ι GaussianGL → Prop}

/-- Geometry and reference paths -/
structure Course (R : Rules) (U : Ultrafilter ι) (s : RotationTree ι GaussianGL → Prop) where
  H : ι → ℝ
  Y : ι → ℝ
  δ : ι → ℝ
  small : Tendsto δ U (𝓝 0)
  geom : ∀ᶠ i in U, R.geom (H i) (Y i) (δ i)
  fits : FitsAt U s R.S H Y δ
  path : ι → CompactRegion → CompactRegion → BoundaryRotation Deck
  good : ∀ᶠ i in U, ∀ a b,
    Nonempty (TileReturn R.S (H i) (Y i) (δ i) a b (path i a b))
  stay (i) : path i regionI regionI = .const 1
  last (i) : path i regionI regionTranslate = .const M

namespace Course

lemma exists_of_fits (R : Rules) (h : Fits U s) : Nonempty (Course R U s) := by
  classical
  obtain ⟨H, Y, hH, hY, hfit⟩ := h R.S R.finite R.one_mem
  have : UL.Free U := ⟨⟨_, tendsto_nat_floor_atTop.comp hH⟩⟩
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hg (n : ℕ) : ∀ᶠ i in U, R.geom (H i) (Y i) (r n) ∧ 4 ≤ Y i := by
    obtain ⟨L, hL, hl⟩ := R.geom_freq _ (hr n)
    filter_upwards [hH.eventually (eventually_ge_atTop L),
      hH.eventually (eventually_ge_atTop 4),
      hY.eventually (eventually_ge_atTop L)] with i h₁ h₂ h₃
    have hi : 0 < H i := zero_lt_one.trans_le (hL.trans h₁)
    have h₄ : L * H i ≤ Y i := (le_div_iff₀ hi).mp h₃
    exact ⟨hl _ h₁ _ h₄, h₂.trans ((le_mul_of_one_le_left hi.le hL).trans h₄)⟩
  obtain ⟨d, hd, hg'⟩ := UL.diagonal hg
  let δ := r ∘ d
  have small : Tendsto δ U (𝓝 0) := hr'.comp hd
  let path (i : ι) (a b : CompactRegion) : BoundaryRotation Deck :=
    if a = regionI ∧ b = regionI then .const 1
    else if a = regionI ∧ b = regionTranslate then .const M
    else if ok : R.geom (H i) (Y i) (δ i) then (R.returns ok a b).choose
    else .const 1
  have ne : regionTranslate ≠ regionI := by
    intro e
    have hi := congrArg (fun p : CompactRegion => (p.val : ℂ)) e
    change ((M • regionI.val : UpperHalfPlane) : ℂ) = regionI.val at hi
    rw [coe_M_smul, add_eq_left] at hi
    norm_num at hi
  refine ⟨H, Y, δ, small, hg'.mono fun _ => And.left, hfit δ (fun i => hr _) small,
    path, ?_, by simp [path], by simp [path, ne]⟩
  filter_upwards [hg'] with i hi
  intro a b
  have ok : R.geom (H i) (Y i) (δ i) := hi.1
  dsimp only [path]
  rw [dite_eq_left ok]
  split
  · next hab =>
      rcases hab with ⟨rfl, rfl⟩
      exact ⟨.refl R.one_mem hi.2 (hr _).le _⟩
  split
  · next hab =>
      rcases hab with ⟨rfl, rfl⟩
      exact ⟨.translate R.one_mem hi.2 (hr _).le⟩
  exact (R.returns ok a b).choose_spec

variable (c : Course R U s)

/-- Abbreviation for valid paths -/
abbrev Valid (i : ι) (a b : CompactRegion) (p : BoundaryRotation Deck) : Prop :=
  Nonempty (TileReturn R.S (c.H i) (c.Y i) (c.δ i) a b p)

lemma in_script (a b : ι → CompactRegion) (p : ι → BoundaryRotation Deck)
    (hp : ∀ᶠ i in U, c.Valid i (a i) (b i) (p i)) :
    s (quad (fun i => c.path i regionI (b i)) (fun i => c.path i regionI (a i)) p
      (fun i => c.path i (b i) regionI)) :=
  c.fits a b _ _ _ _ (c.good.mono fun _ h => h ..) (c.good.mono fun _ h => h ..)
    hp (c.good.mono fun _ h => h ..)

end Course

variable {B : ScaledFamily ι} {S : Strand B}

namespace Strand

variable (S)

abbrev deck (i : ι) : Deck →* Equiv.Perm (S.X i) :=
  (S.rot i).comp cayley

abbrev slide (i : ι) (p : BoundaryRotation Deck) (x : B.arena i (S.X i)) :=
  p.run (fun g => run (S.deck i g)) x

lemma slide_hot (i : ι) (p : BoundaryRotation Deck) : S.slide i p (S.hot i) = S.hot i := by
  simpa only [RotationTree.brush_run] using run_hot (.brush fun _ => p) i (S.deck i)

lemma dist_slide_hot (i : ι) (p : BoundaryRotation Deck) (x : B.arena i (S.X i)) :
    dist (S.slide i p x) (S.hot i) ≤ dist x (S.hot i) := by
  have h := (RotationTree.brush fun _ => p).dist_run_le i
    (act := fun g => run (S.deck i g)) (fun g => isometry_run _) x (S.hot i)
  rw [RotationTree.brush_run, RotationTree.brush_run] at h
  exact (show dist (S.slide i p x) (S.hot i) = dist (S.slide i p x) (S.slide i p (S.hot i)) by
    rw [slide_hot]).le.trans h

lemma fee_slide_hot [∀ i, (B.arena i).Buffered] (i : ι) (p : BoundaryRotation Deck)
    (x : B.arena i (S.X i)) (t : ℝ) :
    tailNorm (S.slide i p x) (S.hot i) t ≤ tailNorm x (S.hot i) t := by
  calc
    _ = tailNorm (S.slide i p x) (S.slide i p (S.hot i)) t := by rw [slide_hot]
    _ ≤ tailNorm x (S.hot i) t := by
      unfold slide
      apply BoundaryRotation.tailNorm_run_le
      intro g u v
      exact (tailNorm_run (S.deck i g) u v t).le

end Strand

namespace Course

variable (c : Course R B.U s)

/-- Our family of states -/
abbrev family (x : S.At) (i : ι) (a : CompactRegion) : B.arena i (S.X i) :=
  S.slide i (c.path i regionI a) (x i)

lemma base_family (x : S.At) (i : ι) : c.family x i regionI = x i := by
  rw [family, c.stay, slide, BoundaryRotation.const_run, map_one]
  exact run_id _

lemma last_family (x : S.At) (i : ι) :
    c.family x i regionTranslate = run (S.deck i M) (c.family x i regionI) := by
  rw [base_family, family, c.last, slide, BoundaryRotation.const_run]

private lemma quad_bound {X : Type*} [MetricSpace X] [Space X] {x o a b z : X}
    (ha : dist a o ≤ dist x o) (hb : dist b o ≤ dist x o)
    (hz : dist z o ≤ dist (chord a b halfTime) o) :
    dist b a ^ 2 ≤ 8 * dist x o * dist z x := by
  have hm := cn a b halfTime o
  rw [coe_halfTime, dist_comm o, dist_comm o a, dist_comm o b, dist_comm a b] at hm
  have ha' := pow_le_pow_left₀ dist_nonneg ha 2
  have hb' := pow_le_pow_left₀ dist_nonneg hb 2
  have hz' := pow_le_pow_left₀ dist_nonneg hz 2
  have ht := mul_le_mul_of_nonneg_left (dist_triangle x z o)
    (show 0 ≤ dist x o from dist_nonneg)
  rw [dist_comm x z] at ht
  linear_combination 4 * hm + 2 * ha' + 2 * hb' + 4 * hz' + 8 * ht +
    4 * sq_nonneg (dist z o - dist x o)

private abbrev script (a b : ι → CompactRegion) (p : ι → BoundaryRotation Deck) :=
  quad (fun i => c.path i regionI (b i)) (fun i => c.path i regionI (a i)) p
    (fun i => c.path i (b i) regionI)

private lemma script_bound (x : S.At) (a b : ι → CompactRegion) (p : ι → BoundaryRotation Deck) (i : ι) :
    dist (S.slide i (p i) (c.family x i (a i))) (c.family x i (b i)) ^ 2 ≤
      8 * dist (x i) (S.hot i) * dist (repaint (c.script a b p) x i) (x i) := by
  apply quad_bound
  · exact S.dist_slide_hot i (c.path i regionI (b i)) _
  · exact (S.dist_slide_hot i (p i) (c.family x i (a i))).trans
      (S.dist_slide_hot i (c.path i regionI (a i)) _)
  · rw [repaint_apply, script, quad_run]
    exact S.dist_slide_hot i (c.path i (b i) regionI) _

private lemma uniform {K : Type} [Nonempty K] {P : ι → K → Prop}
    (h : ∀ a : ι → K, ∀ᶠ i in U, P i (a i)) :
    ∀ᶠ i in U, ∀ z, P i z := by
  classical
  filter_upwards [h (fun i => Classical.epsilon (fun z => ¬P i z))] with i hi z
  by_contra hz
  exact Classical.epsilon_spec (p := fun z => ¬P i z) ⟨z, hz⟩ hi

variable {x : S.At} {L : ℝ}

lemma small_motion (hx : ∀ q, s q → StateFamily.sq (repaint q x) x = 0)
    (hl : ∀ᶠ i in B.U, √(B.weight i) * dist (x i) (S.hot i) < L) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in B.U, ∀ a b p, c.Valid i a b p →
      √(B.weight i) * dist (S.slide i p (c.family x i a)) (c.family x i b) < ε := by
  have : Nonempty CompactRegion := ⟨regionI⟩
  have : Nonempty (BoundaryRotation Deck) := ⟨.const M⟩
  refine uniform fun a => uniform fun b => uniform fun p => Ultrafilter.eventually_imp.mpr ?_
  intro hp
  let y := repaint (c.script a b p) x
  have h0 : y.distRoot x = 0 :=
    (y.distRoot_eq_zero_iff _).mpr (hx _ (c.in_script a b p hp))
  have ht : Tendsto (fun i => √(B.weight i) * dist (y i) (x i)) B.U (𝓝 0) :=
    B.root.eval_eq_zero_iff.mp h0
  have ht' := ht.const_mul (8 * L)
  rw [mul_zero] at ht'
  filter_upwards [hl, ht'.eventually_lt_const (show 0 < ε^2 by positivity)] with i hi him
  refine lt_of_pow_lt_pow_left₀ 2 he.le ?_
  calc
    _ ≤ √(B.weight i) ^ 2 * (8 * dist (x i) (S.hot i) * dist (y i) (x i)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (c.script_bound ..) (sq_nonneg _)
    _ = 8 * (√(B.weight i) * dist (x i) (S.hot i)) * (√(B.weight i) * dist (y i) (x i)) := by ring
    _ ≤ 8 * L * (√(B.weight i) * dist (y i) (x i)) := by gcongr
    _ < _ := him

end Course

end EllipticTest

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Detection
section

/-!
# Detection

Further properties of steady states for the EllipticTest argument.

* Pass is closed under W disk interpolation.
* Steady states are invariant under any rotation fixing all base states
  (via a displacement probe).
* A criterion for vanishing spin of steady states, given a supply of spin probes.

In the last bullet the hypothesis goes across all strands, as we will apply on a padded
strand where the state has Pass with a specified tolerance. The resulting spin information
descends to the original strand.
-/

section
noncomputable section

open OAI.Analysis

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open CAT Growth Return Circuit Filter Metric
open scoped Alphabet

namespace EllipticReturn.Probe

variable {A : StateSpace} {X G : Type} [Group G] {Δ : A X → ℝ}

lemma rim {ρ : G →* Equiv.Perm X} (h : Probe ρ Δ)
    {f : ℂ → A X} (hf : WHolo f (closedBall 0 1)) :
    ∃ w : Circle, ∀ z ∈ closedBall (0 : ℂ) 1, Δ (f z) ≤ Δ (f w) := by
  let u : C(Circle, A X) := ⟨_, hf.continuousOn.comp_continuous continuous_subtype_val
    (fun z => sphere_subset_closedBall z.property)⟩
  obtain ⟨w, -, hw⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (h.continuous.comp u.continuous).continuousOn
  refine ⟨w, fun z hz => ?_⟩
  rw [hf.eq_fill u (fun _ => rfl) hz]
  rcases disk_cases hz with hj|⟨v,rfl⟩
  · rw [fill_eq hj]
    exact h.w_le _ _ (fun _ => hw (Set.mem_univ _))
  · rw [fill_circle]
    exact hw (Set.mem_univ v)

lemma movement (ρ : G →* Equiv.Perm X) (g : G) :
    Probe ρ (fun x : A X => dist (run (ρ g) x) x) where
  nonneg _ := dist_nonneg
  lip x y := by
    rw [← Real.dist_eq]
    refine (dist_dist_dist_le ..).trans ?_
    rw [dist_run]
    linarith [dist_nonneg (x := x) (y := y)]
  invariant e he x := by
    have hc : ((GateSystem.seq e (ρ g)) : (GateSystem.Gate X X)) = (GateSystem.seq (ρ g) e) := (he g).eq.symm
    rw [← run_seq, hc, run_seq, dist_run]
  chord_le x y t := by
    rw [run_chord]
    refine (dist_chord_le ..).trans ((add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ (dist (run (ρ g) y) y)) (sub_nonneg.mpr t.2.2))
      (mul_le_mul_of_nonneg_left (le_max_right (dist (run (ρ g) x) x) _) t.2.1)).trans ?_)
    rw [← add_mul, sub_add_cancel, one_mul]
  w_le u b hu := by
    have hb : 0 ≤ b := dist_nonneg.trans (hu 1)
    have hm : WMap (fun x : A X => run (ρ g) x) := PreservesInterpolation.wMap_run _
    let v : C(Circle, A X) := ⟨_, hm.continuous.comp u.continuous⟩
    rw [hm.map u v (fun _ => rfl)]
    refine (lipschitz_wCenter.dist_le_mul v u).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact (ContinuousMap.dist_le hb).mpr hu

end EllipticReturn.Probe

namespace EllipticTest

open EllipticReturn Strand

variable {ι : Type} {B : ScaledFamily ι} {S : Strand B} {P : BaseFam B} {x : S.At}

lemma Pass.rim {ε : ℝ} (f : ∀ i, ℂ → B.arena i (S.X i))
    (hf : ∀ i, WHolo (f i) (closedBall 0 1))
    (hr : ∀ w : ι → Circle, Pass P (fun i => f i (w i) : S.At) ε)
    (z : ι → ℂ) (hz : ∀ i, z i ∈ closedBall (0 : ℂ) 1) :
    Pass P (fun i => f i (z i) : S.At) ε := by
  intro d b hb
  have h (i : ι) (hi : Probe (S.rot i) (d.Δ i)) :
      ∃ w : Circle, d.Δ i (f i (z i)) ≤ d.Δ i (f i w) := by
    obtain ⟨w, hw⟩ := hi.rim (hf i)
    exact ⟨w, hw _ (hz i)⟩
  choose! w hw using h
  refine le_trans ?_ (hr w d b hb)
  exact B.root.eval_mono (d.ok.mono hw)

abbrev turnBy (g : GaussianGL) (x : S.At) : S.At :=
  fun i => S.act i g (x i)

private lemma turn_hot (g : GaussianGL) (S : Strand B) :
    turnBy g S.hot = S.hot :=
  funext fun i => (B.arena i).run_anchor _ _

private lemma turn_mate (g : GaussianGL) (x : S.At) {T : Strand B} (y : T.At) :
    turnBy g (mate x y) = mate (turnBy g x) (turnBy g y) :=
  funext fun i => run_par (S.rot i g) (T.rot i g) (x i) (y i)

lemma Steady.movement (hx : Steady P x) (g : GaussianGL)
    (h : ∀ (T : Strand B) (y : T.At), P y → StateFamily.sq (turnBy g y) y = 0) :
    StateFamily.sq (turnBy g x) x = 0 := by
  rw [← StateFamily.distRoot_eq_zero_iff]
  apply le_antisymm _ (StateFamily.distRoot_nonneg ..)
  rw [← x.distRoot_self]
  refine trim_gap ?_
  intro ε he
  change StateFamily.distRoot (turnBy g x) x ≤ x.distRoot x + algebraMap ℝ _ ε
  rw [StateFamily.distRoot_self]
  obtain ⟨T, ht⟩ := hx ε he
  let d : Trial (S.prod T) :=
    ⟨_, .of_forall fun i => Probe.movement ((S.prod T).rot i) g⟩
  have hpass : StateFamily.distRoot (turnBy g (mate x T.hot)) (mate x T.hot) ≤ 0 + algebraMap ℝ _ ε :=
    ht d 0 fun y hy => ((StateFamily.distRoot_eq_zero_iff ..).mpr (h _ y hy)).le
  rwa [turn_mate, turn_hot, d_mate_right] at hpass

/-- A way of producing small spin probes for arbitrary tolerance -/
def HasSpinner (P : BaseFam B) [∀ i, (B.arena i).Buffered] (g : GaussianGL) : Prop :=
  ∀ (S : Strand B), ∀ ε > (0 : ℝ), ∃ d : Trial S,
    (∀ᶠ i in B.U, ∀ x, VanishingTail x (S.hot i) →
      LengthTransfer.TangentBound (S.hot i) x (S.rot i g) (3 * d.Δ i x)) ∧
    ∀ x, P x → d.val x ≤ algebraMap ℝ _ ε

/-- Macroscopically vanishing spin -/
def SpinFree (x : S.At) (g : GaussianGL) : Prop :=
  ∀ ε > (0 : ℝ), ∃ r : ι → ℝ,
    (∀ᶠ i in B.U, LengthTransfer.TangentBound (S.hot i) (x i) (S.rot i g) (r i)) ∧
    ∃ w ≤ ε, B.root.eval r = algebraMap ℝ _ w

private lemma unpad_spin (x : S.At) {T : Strand B} (i : ι) (g : GaussianGL) (r : ℝ)
    (h : LengthTransfer.TangentBound ((S.prod T).hot i) (mate x T.hot i) ((S.prod T).rot i g) r) :
    LengthTransfer.TangentBound (S.hot i) (x i) (S.rot i g) r := by
  intro ε he
  obtain ⟨t, ht, hd⟩ := h ε he
  rw [hot_prod, mate_apply, mate_apply,
    chord_pack (S.hot i) (x i) (T.hot i) (T.hot i), chord_same] at hd
  let p := chord (S.hot i) (x i) t
  change dist (run ((GateSystem.par (S.rot i g) (T.rot i g))) ((Wiring.pack p (T.hot i)))) ((Wiring.pack p (T.hot i))) ≤ _ at hd
  have heq : run (T.rot i g) (T.hot i) = T.hot i := (B.arena i).run_anchor _ _
  rw [run_par, heq, dist_pack_right] at hd
  exact ⟨t, ht, hd⟩

lemma Steady.spin_free [∀ i, (B.arena i).Buffered] (hx : Steady P x) {g : GaussianGL}
    (h : HasSpinner P g)
    (hl : ∀ᶠ i in B.U, VanishingTail (x i) (S.hot i)) :
    SpinFree x g := by
  intro ε he
  have ht : 0 < ε / 6 := by positivity
  obtain ⟨T, htpass⟩ := hx _ ht
  obtain ⟨d, hd, hok⟩ := h (S.prod T) _ ht
  let y := mate x T.hot
  refine ⟨fun i => 3 * d.Δ i (y i), ?_, ?_⟩
  · filter_upwards [hl, hd] with i hli hdi
    apply unpad_spin (T := T)
    apply hdi
    rw [hot_prod, mate_apply, mate_apply]
    exact hli.pack (.refl _)
  · have hu : d.val y ≤ algebraMap ℝ _ (ε / 6 + ε / 6) := by
      rw [map_add]
      exact htpass d _ hok
    obtain ⟨u, ⟨-, hu'⟩, eu⟩ := B.root.read_nonneg (d.val_nonneg _) hu
    exact ⟨3 * u, by linarith, by rw [Scale.eval_const_mul, eu, map_mul]⟩

end EllipticTest

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Uniformity
section

/-!
# Uniform elliptic calibration

The same calibration parameters must work at almost every scale along the ultrafilter.
-/

section

namespace OAI.NumberTheory.Transcendence.Schanuel

open EllipticReturn Filter

def Lit {ι : Type} (M : DigitScale ι) [∀ i, (M.arena i).Buffered] : Prop :=
  ∃ R, ∀ᶠ i in M.U, HasCalibration R (M.arena i) (M.k i)

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Calibration
section

/-!
# Uniform calibration and spin

We transport vertically fixed states along elliptic paths to apply the
fixed-scale calibration inequality. Uniform tail bounds control the error.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTest

open EllipticReturn Return Growth Filter CAT Strand
open scoped Alphabet

variable {ι : Type} (M : DigitScale ι)

private lemma remove (i : ι) (r : ℝ) :
    √(M.weight i) * (r * √(M.r i)) = r := by
  rw [M.weight_eq, Real.sqrt_inv, mul_left_comm,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (M.r_pos i)).ne', mul_one]

private lemma lt_scale (i : ι) {a b : ℝ} (h : √(M.weight i) * a < b) :
    a < b * √(M.r i) :=
  (mul_lt_mul_iff_right₀ (Real.sqrt_pos.mpr (M.weight_pos i))).mp
    (h.trans_eq (remove ..).symm)

variable [∀ i, (M.arena i).Buffered]
variable {s : RotationTree ι GaussianGL → Prop} {R : Rules} {S : Strand M.toScaledFamily}
variable (c : Course R M.U s) {η : ℝ}

/-- Calibration on an elliptic course -/
lemma calibrate (hη : 0 < η) (Δ : ∀ i, M.arena i (S.X i) → ℝ)
    (hl : ∀ᶠ i in M.U, CalibratedProbe R (M.k i) (c.H i) (c.Y i) (c.δ i) η (S.deck i) (Δ i))
    (x : S.At)
    (hp : ∀ p, s p → StateFamily.sq (repaint p x) x = 0)
    (hb : ∃ B > (0 : ℝ), ∀ᶠ i in M.U, √(M.weight i) * dist (x i) (S.hot i) < B)
    (htail : ∀ y > (0 : ℝ), ∃ t > (0 : ℝ), ∀ᶠ i in M.U,
      √(M.weight i) * tailNorm (x i) (S.hot i) (t * √(M.r i)) < y) :
    M.root.eval (fun i => Δ i (x i)) ≤ algebraMap ℝ _ (R.C * η) := by
  obtain ⟨B, hB, hbx⟩ := hb
  obtain ⟨y, hy, rate⟩ := R.rate_exists η hη
  obtain ⟨t, ht, hf⟩ := htail y hy
  obtain ⟨ζ, hζ, rate'⟩ := rate t ht
  obtain ⟨T, hT, hf'⟩ := htail ζ hζ
  obtain ⟨ε, he, hr⟩ := rate' T hT B hB
  rw [← trim_const]
  apply trim_mono
  filter_upwards [hl, hbx, hf, hf', c.small_motion hp hbx he,
    c.small.eventually_lt_const he] with i lamp hbi hfi hfi' hm hd
  have prep : Prepared R (M.k i) (c.H i) (c.Y i) (c.δ i) η t T B y ζ ε (S.deck i)
      (c.family x i) := {
    rate := hr
    small := hd
    end_eq := c.last_family x i
    bounded a := (S.dist_slide_hot ..).trans_lt (lt_scale M i hbi)
    fee a := (S.fee_slide_hot ..).trans_lt (lt_scale M i hfi)
    fee' a := (S.fee_slide_hot ..).trans_lt (lt_scale M i hfi')
    move a b p h := lt_scale M i (hm a b p ⟨h⟩) }
  have h := lamp.calibrate _ prep
  rw [Course.base_family] at h
  exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq (remove M i _)

lemma spinner {P : BaseFam M.toScaledFamily}
    (hl : Lit M) (hg : Fits M.U s)
    (hp : ∀ {T : Strand M.toScaledFamily} (x : T.At), P x →
      (∀ p, s p → StateFamily.sq (repaint p x) x = 0) ∧
      (∃ B > (0 : ℝ), ∀ᶠ i in M.U, √(M.weight i) * dist (x i) (T.hot i) < B) ∧
      (∀ y > (0 : ℝ), ∃ t > (0 : ℝ), ∀ᶠ i in M.U,
        √(M.weight i) * tailNorm (x i) (T.hot i) (t * √(M.r i)) < y)) :
    HasSpinner P (cayley EllipticReturn.M) := by
  obtain ⟨R, hR⟩ := hl
  obtain ⟨c⟩ := Course.exists_of_fits R hg
  intro T ε he
  have hη := div_pos he R.C_pos
  obtain ⟨Δ, hd⟩ : ∃ Δ : ∀ i, M.arena i (T.X i) → ℝ, ∀ᶠ i in M.U,
      CalibratedProbe R (M.k i) (c.H i) (c.Y i) (c.δ i) (ε / R.C) (T.deck i) (Δ i) := by
    refine ⟨fun i => Classical.epsilon
      (CalibratedProbe R (M.k i) (c.H i) (c.Y i) (c.δ i) (ε / R.C) (T.deck i)), ?_⟩
    filter_upwards [c.geom, hR] with i hi hl
    exact Classical.epsilon_spec (hl _ _ _ hi _ hη _ (T.deck i))
  refine ⟨⟨Δ, hd.mono fun _ h => Probe.bigger _ cayley h.toProbe⟩,
    hd.mono fun _ h => h.spin, fun x hx => ?_⟩
  obtain ⟨hr, hb, hf⟩ := hp x hx
  exact (calibrate M c hη Δ hd x hr hb hf).trans_eq
    (congrArg _ (mul_div_cancel₀ ε R.C_pos.ne'))

end OAI.NumberTheory.Transcendence.Schanuel.EllipticTest

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Twin
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTest

open Growth LimitState Register Return Strand
open scoped Alphabet unitInterval

variable {ι : Type} {B : ScaledFamily ι} {n : ι → ℕ} {α β : Type} [Finite α] [Finite β]

variable (B n α) in
abbrev loom : Strand B where
  X i := ComplexDigits (n i) (α ⊕ α)
  alphabet _ := inferInstance
  rot i := rotorAct (n i) α

variable [StateSpace.Facts]

def TwinTest (P : BaseFam B) (x : Register B n (α ⊕ α)) : Prop :=
  Steady (S := (loom B n α)) P x.rep

variable {P : BaseFam B} {x x' : Register B n (α ⊕ α)} {y : Register B n (β ⊕ β)}

namespace TwinTest

lemma steady (hx : TwinTest P x) : Steady (S := (loom B n α)) P x.rep := hx

lemma congr (hx : TwinTest P x) (hd : x.sq x' = 0) : TwinTest P x' :=
  hx.steady.congr hd

lemma via {a : (loom B n α).At} (ha : a.Represents x) :
    TwinTest P x ↔ Steady P a :=
  ⟨fun hx => hx.steady.congr (by rw [x.represents.sq_eq ha, sq_self]),
   fun h => h.congr (by rw [ha.sq_eq x.represents, sq_self])⟩

lemma geo (hx : TwinTest P x) (hx' : TwinTest P x') (h : Grounded P) (t : I) :
    TwinTest P (LimitState.geo x x' t) :=
  (via (x.represents.geo x'.represents t)).mpr (hx.steady.chord hx'.steady h t)

lemma lim {u : ℕ → Register B n (α ⊕ α)} (hu : ∀ k, TwinTest P (u k)) (h : SqLim u x) :
    TwinTest P x := by
  refine Steady.of_approx_sq fun r hr => ?_
  obtain ⟨k, hk⟩ := (h r hr).exists
  exact ⟨_, (hu k).steady, hk⟩

omit [StateSpace.Facts] in
private abbrev zipper (B : ScaledFamily ι) (n : ι → ℕ) (α β : Type) [Finite α] [Finite β] :
    Zip ((loom B n α).prod (loom B n β)) (loom B n (α ⊕ β)) where
  perm i := (Twin.binary (n i) α β).toEquiv
  rotates _ g a := Twin.binary_rotor g a.1 a.2

private lemma via_braid (h : Grounded P) :
    TwinTest P (Return.braid x y) ↔
      Steady P (mate (S := (loom B n α)) (T := (loom B n β)) x.rep y.rep) := by
  let z := zipper B n α β
  let a := mate (S := (loom B n α)) (T := (loom B n β)) x.rep y.rep
  have ha : (z.send a).Represents (Return.braid x y) := by
    rw [braid_rel]
    exact (x.represents.pack y.represents).run (fun _ => Twin.binary ..)
  rw [via ha]
  have e : Alike a (z.send a) := ⟨z, rfl⟩
  exact ⟨fun hh => hh.alike h e.symm, fun hh => hh.alike h e⟩

lemma braid (hx : TwinTest P x) (hy : TwinTest P y) (h : Grounded P) :
    TwinTest P (Return.braid x y) :=
  (via_braid h).mpr (hx.steady.prod hy.steady h)

lemma fst (hb : TwinTest P (Return.braid x y)) (h : Grounded P)
    {c : ℝ} (hd : y.sq (anchor _ _ 1) ≤ algebraMap ℝ _ c) :
    TwinTest P x :=
  ((via_braid h).mp hb).fst h ((y.represents.sq_eq (StateFamily.represents_anchor ..)).trans_le hd)

lemma snd (hb : TwinTest P (Return.braid x y)) (h : Grounded P)
    {c : ℝ} (hd : x.sq (anchor _ _ 1) ≤ algebraMap ℝ _ c) :
    TwinTest P y :=
  ((via_braid h).mp hb).snd h ((x.represents.sq_eq (StateFamily.represents_anchor ..)).trans_le hd)

/-! ## Horizontal painting -/

private abbrev gate (m : ℕ) (α : Type) [Finite α] (g : GaussianGL) :
    ComplexDigits m ((α ⊕ α) ⊕ α ⊕ α) ≃+ ComplexDigits m ((α ⊕ α) ⊕ α ⊕ α) :=
  (ComplexDigits.binary ..).trans
    (((rotorAdd _ _ g).prodCongr (rotorAdd _ _ g)).trans (ComplexDigits.binary ..).symm)

private abbrev double (B : ScaledFamily ι) (n : ι → ℕ) (α : Type) [Finite α] :
    Tow (loom B n (α ⊕ α)) GaussianGL where
  gate i g := (gate (n i) α g).toEquiv
  comm _ g h := Equiv.ext fun u => (Twin.rotor_both h g u).symm

lemma paint (hx : TwinTest P (pair x x')) (p : RotationTree ι GaussianGL) :
    TwinTest P (pair (Return.paint p x) (Return.paint p x')) := by
  suffices TwinTest P (p.applyObj (fun i => gate (n i) α) (pair x x')) by
    unfold pair Return.paint
    rw [← RotationTree.applyObj_pack,
      ← p.applyObj_relabel _ (fun i => gate (n i) α) (fun _ => (ComplexDigits.binary ..).symm)]
    · exact this
    · intro i g a
      simp only [gate, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  exact (via (p.represents_apply _ (pair x x').represents)).mpr
    (hx.steady.tow (double ..) p)

end TwinTest
end OAI.NumberTheory.Transcendence.Schanuel.EllipticTest

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.ProductSquares
section

/-!
Macroscopic squares of products.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Growth.LimitState Filter MovingFlags
open scoped Alphabet Matrix

variable [StateSpace.Facts]

theorem Growth.LimitState.sq_packPi {ι : Type*} {B : ScaledFamily ι} {J : Type} [Fintype J]
    {X : J → ι → Type} [∀ j i, AddCommGroup (X j i)] [∀ j i, Alphabet (X j i)]
    (x y : ∀ j, LimitState B (X j)) :
    sq (packPi x) (packPi y) = ∑ j, sq (x j) (y j) := by
  rw [← (packPi_represents x).sq_eq (packPi_represents y), StateFamily.sq_packPi]
  simp only [sq_rep]

namespace Register

variable {ι : Type} {B : ScaledFamily ι} {n : ι → ℕ}

theorem sq_conj {α : Type} [Finite α] (x y : Register B n α) :
    sq (conj x) (conj y) = sq x y :=
  sq_relabel (.addEquiv _) _ _

theorem sq_reindex {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')
    (x y : Register B n α) :
    sq (reindex e x) (reindex e y) = sq x y := by
  unfold reindex
  rw [sq_relabel (.addEquiv _)]

theorem sq_pair {α₁ α₂ : Type} [Finite α₁] [Finite α₂]
    (x₁ y₁ : Register B n α₁) (x₂ y₂ : Register B n α₂) :
    sq (pair x₁ x₂) (pair y₁ y₂) = sq x₁ y₁ + sq x₂ y₂ := by
  unfold pair
  rw [sq_relabel (.addEquiv _), sq_pack]

theorem sq_deck {J : Type} [Fintype J] {α : J → Type} [∀ j, Finite (α j)]
    (x y : ∀ j, Register B n (α j)) :
    sq (deck x) (deck y) = ∑ j, sq (x j) (y j) := by
  unfold deck
  rw [sq_relabel (.addEquiv _), sq_packPi]

theorem sq_lineup {J : Type} [Fintype J]
    (x y : J → Register B n Unit) :
    sq (lineup x) (lineup y) = ∑ j, sq (x j) (y j) := by
  unfold lineup
  rw [sq_relabel (.addEquiv _), sq_packPi]

end Register
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Radius
section

/-!
# Radial lengths of calibrated pairs

Translation by 2 has a Cayley matrix with off-diagonal entries `i` and `-i`.
Invariance under `i` gives the hypotheses of the radial comparison estimate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTest

open Growth LimitState Register Return EllipticReturn Circuit Filter CAT
open scoped Alphabet Topology
local instance {V W : Type} [Alphabet V] [Alphabet W] :
    Alphabet (GateSystem.pair V W) := inferInstanceAs (Alphabet (V × W))
section gate

variable {m : ℕ} {α : Type} [Finite α]

/-- Cayley translation gate on a pair. -/
private def swing (m : ℕ) (α : Type) [Finite α] :
    ComplexDigits m α × ComplexDigits m α ≃+ ComplexDigits m α × ComplexDigits m α :=
  (ComplexDigits.binary ..).symm.trans
    ((rotorAdd _ _ (cayley M)).trans (ComplexDigits.binary ..))

private abbrev ji (x : ComplexDigits m α) := ComplexDigits.slotG _ _ gI x

private lemma swing_apply (x y : ComplexDigits m α) :
    swing m α (x, y) = (x - ji x + ji y, -ji x + (y + ji y)) := by
  rw [swing, AddEquiv.trans_apply, AddEquiv.trans_apply, rotorAdd_apply, rotorAct_binary,
    AddEquiv.apply_symm_apply, cayley_M]
  simp [ji]

omit [Finite α] in
private lemma ji_twice (x : ComplexDigits m α) : ji (ji x) = -x := by
  simp [ji, ← ComplexDigits.slotG_mul, show gI * gI = -1 by decide]

private lemma swing_left (x : ComplexDigits m α) :
    swing m α (ji x, 0) + (-x + -ji x, 0) = (0, x) := by
  have h : ji (0 : ComplexDigits m α) = 0 := map_zero _
  rw [swing_apply, ji_twice, h]
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel

private lemma swing_right (x : ComplexDigits m α) :
    swing m α (0, -ji x) + (0, -x + ji x) = (x, 0) := by
  have h : ji (0 : ComplexDigits m α) = 0 := map_zero _
  have hm : ji (-ji x) = -ji (ji x) := map_neg _ _
  rw [swing_apply, hm, ji_twice, h]
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel

private lemma spin_swing {A : StateSpace} (x y : A (ComplexDigits m α)) {r : ℝ}
    (h : LengthTransfer.TangentBound (A.anchor _ 1)
      (run (ComplexDigits.binary ..).symm.toEquiv ((Wiring.pack x y))) (rotorAct _ _ (cayley M)) r) :
    LengthTransfer.TangentBound (A.anchor _ 1) ((Wiring.pack x y)) (swing m α).toEquiv r := by
  let e : (GateSystem.Gate (ComplexDigits m (α ⊕ α)) (ComplexDigits m α × ComplexDigits m α)) := (ComplexDigits.binary ..).toEquiv
  have he : (GateSystem.seq e ((swing m α).toEquiv)) = (GateSystem.seq (rotorAct _ _ (cayley M)) e) := by
    apply Equiv.ext
    intro z
    change swing m α (ComplexDigits.binary _ _ _ z) = _
    rw [swing, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
    rfl
  erw [← run_inv' e ((Wiring.pack x y)), ← A.run_anchor e 1]
  exact h.run e he

end gate

private lemma liquid {A : StateSpace} [A.Buffered] {X : Type} [Alphabet X] [AddCommGroup X]
    {x : A X} {l u : ℝ} (hx : StateSpace.Caps l u x) :
    VanishingTail x (A.anchor _ 1) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ s, s * tailNorm x (A.anchor _ 1) s ≤ C := ⟨_, hx.tailNorm_anchor 1⟩
  refine liquid_of_exists fun ε he => ?_
  obtain ⟨s, hs⟩ := exists_gt (max 0 (C / ε))
  exact ⟨s, le_of_mul_le_mul_left ((hC s).trans
    ((div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hs)).le) ((le_max_left _ _).trans_lt hs)⟩

variable {ι : Type} {B : ScaledFamily ι} [StateSpace.Facts]
variable {n : ι → ℕ} {α : Type} [Finite α]

private lemma radial (x : Register B n α)
    (h : ∃ c : ℝ, sq (anchor _ _ 1) x ≤ algebraMap ℝ _ c) :
    ∃ u : ℝ, sq (anchor _ _ 1) x = algebraMap ℝ _ (u^2) ∧
      Tendsto (fun i => √(B.weight i) * dist ((B.arena i).anchor _ 1) (x.rep i)) B.U (𝓝 u) := by
  have he := distRoot_real_of_sq h.choose_spec
  rw [← (StateFamily.represents_anchor ..).distRoot_eq x.represents] at he
  refine ⟨_, ?_, B.root.eval_tendsto_iff.mp he.symm⟩
  rw [← (StateFamily.represents_anchor ..).sq_eq x.represents]
  exact B.eval_sq_eq_of_root he.symm

variable [∀ i, (B.arena i).Buffered] {P : BaseFam B} {x y : Register B n α}

lemma TwinTest.gauge (h : TwinTest P (pair x y)) (hp : HasSpinner P (cayley M))
    (hx : ImaginaryInvariant x) (hy : ImaginaryInvariant y)
    (dx : ∃ c : ℝ, sq (anchor _ _ 1) x ≤ algebraMap ℝ _ c)
    (dy : ∃ c : ℝ, sq (anchor _ _ 1) y ≤ algebraMap ℝ _ c) :
    sq (anchor _ _ 1) x = sq (anchor _ _ 1) y := by
  let z : (loom B n α).At :=
    (x.rep.pack y.rep).run (fun _ => (ComplexDigits.binary ..).symm.toEquiv)
  have hz : z.Represents (pair x y) := represents_pair x.represents y.represents
  obtain ⟨_, _, hc⟩ := hz.live.bounded
  have hs := ((via hz).mp h).spin_free hp (hc.mono fun _ => liquid)

  obtain ⟨u, eu, hu⟩ := radial x dx
  obtain ⟨v, ev, hv⟩ := radial y dy
  suffices |u - v| ≤ 0 by
    rw [eu, ev, sub_eq_zero.mp (abs_nonpos_iff.mp this)]
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨r, hr, w, hw, heq⟩ := hs (ε / 6) (by positivity)
  have mx : Map (fun _ => ji) x x := hx
  have my : Map (fun _ => ji) y y := hy
  calc
    |u - v| ≤ 6 * w := LengthTransfer.radial_bound x.represents y.represents
      (hr.mono fun i => spin_swing (x.rep i) (y.rep i))
      (fun _ => swing_left) (fun _ => swing_right) mx ((map_neg_self x).add mx.neg)
      my.neg ((map_neg_self y).add my) hu hv (B.root.eval_tendsto_iff.mp heq)
    _ ≤ 0 + ε := by linarith

end OAI.NumberTheory.Transcendence.Schanuel.EllipticTest

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Basic
section

/-!
# Vertical calibration of pairs

`EllipticTest s x y` applies `TwinTest` to the family of states with a uniform
tail bound that are fixed in the limiting metric by the returns in `s`.
The relation is preserved by interpolation and passage to limits.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Return Growth LimitState Register EllipticReturn Filter
open scoped Alphabet unitInterval

variable {ι : Type} {s : RotationTree ι GaussianGL → Prop} {n : ι → ℕ} {α β : Type} [Finite α] [Finite β]
variable {B : ScaledFamily ι} [∀ i, (B.arena i).Buffered]

namespace EllipticTest

open Strand

/-- Our chosen base family -/
private def river (B : ScaledFamily ι) [∀ i, (B.arena i).Buffered]
    (s : RotationTree ι GaussianGL → Prop) : BaseFam B :=
  fun {S} x => StateFamily.UniformTail S.hot x ∧
    ∀ p, s p → StateFamily.sq (repaint p x) x = 0

private lemma grounded : Grounded (river B s) where
  hot S := ⟨.refl _, fun p _ => by rw [repaint_hot]; exact StateFamily.sq_self _⟩
  zip e _ hx := ⟨by rw [← e.hot]; exact hx.1.run _, fun p hp => by
    rw [Zip.repaint_send, Zip.send_sq]; exact hx.2 p hp⟩
  mate hx hy := ⟨by rw [hot_prod]; exact hx.1.pack hy.1, fun p hp => by
    rw [repaint_mate, sq_mate, hx.2 p hp, hy.2 p hp, add_zero]⟩

end EllipticTest

variable [StateSpace.Facts]

open EllipticTest in
/-- Vertical calibration -/
def EllipticTest (s : RotationTree ι GaussianGL → Prop) (x y : Register B n α) : Prop :=
  TwinTest (river B s) (pair x y)

namespace EllipticTest

open Strand

section
variable {x x' y y' : Register B n α}

private lemma woven (h : EllipticTest s x y) : TwinTest (river B s) (pair x y) := h

lemma congr (h : EllipticTest s x y) (hx : sq x x' = 0) (hy : sq y y' = 0) :
    EllipticTest s x' y' :=
  h.woven.congr (by rw [sq_pair, hx, hy, add_zero])

lemma geo (h : EllipticTest s x y) (h' : EllipticTest s x' y') (t : I) :
    EllipticTest s (LimitState.geo x x' t) (LimitState.geo y y' t) := by
  rw [EllipticTest, ← geo_pair]
  exact h.woven.geo h'.woven grounded _

lemma lim {u v : ℕ → Register B n α} (h : ∀ k, EllipticTest s (u k) (v k))
    (hu : SqLim u x) (hv : SqLim v y) : EllipticTest s x y :=
  TwinTest.lim (fun k => (h k).woven) (hu.pair hv)

variable {a b : Register B n β}

lemma product (h : EllipticTest s x y) (h' : EllipticTest s a b) :
    EllipticTest s (pair x a) (pair y b) := by
  rw [EllipticTest, ← braid_pair]
  exact h.woven.braid h'.woven grounded

omit [∀ i, (B.arena i).Buffered] in
private lemma here_two : Here (anchor _ _ 1) (pair x a) ↔
    Here (anchor _ _ 1) x ∧ Here (anchor _ _ 1) a := by
  rw [← pair_anchor, here_pair]

lemma unpair (h : EllipticTest s (pair x a) (pair y b))
    (hx : Here (anchor _ _ 1) (pair x a))
    (hy : Here (anchor _ _ 1) (pair y b)) :
    EllipticTest s x y ∧ EllipticTest s a b := by
  rw [EllipticTest, ← braid_pair] at h
  rw [here_two] at hx hy
  refine ⟨?_, ?_⟩
  · exact h.fst grounded (here_two.mpr ⟨hx.2, hy.2⟩).normal.symm.sq_finite.choose_spec
  · exact h.snd grounded (here_two.mpr ⟨hx.1, hy.1⟩).normal.symm.sq_finite.choose_spec

private lemma base_pair
    (hf : MetricFixed s (pair x y))
    (hx : UniformTail (anchor _ _ 1) x)
    (hy : UniformTail (anchor _ _ 1) y)
    {v : (loom B n α).At}
    (hv : v.Represents (pair x y)) :
    river B s v := by
  refine ⟨((StateFamily.represents_anchor ..).finance_iff hv).mpr ?_, fun p hp => ?_⟩
  · rw [← pair_anchor]
    exact (hx.pack hy).relabel (.addEquiv _)
  · exact ((paint_represents p hv).sq_eq hv).trans (hf p hp)

/-- Inclusion of MetricFixed pairs satisfying the tail condition. -/
lemma of_fast
    (hf : MetricFixed s (pair x y))
    (hx : UniformTail (anchor _ _ 1) x)
    (hy : UniformTail (anchor _ _ 1) y) :
    EllipticTest s x y :=
  Steady.base (base_pair hf hx hy (pair x y).represents) grounded

/-- Disc propagation from MetricFixed and UniformTail on the rim. -/
lemma disc {u v : (ι → ClosedUnitDisc) → Register B n α}
    (hu : Disc u) (hv : Disc v)
    (hf : ∀ w, MetricFixed s (pair (u (rim w)) (v (rim w))))
    (h₁ : ∀ w, UniformTail (anchor _ _ 1) (u (rim w)))
    (h₂ : ∀ w, UniformTail (anchor _ _ 1) (v (rim w)))
    (z : ι → ClosedUnitDisc) :
    EllipticTest s (u z) (v z) := by
  obtain ⟨f, h, -, hf'⟩ := hu.pair hv
  rw [EllipticTest, TwinTest.via (hf' z)]
  refine (Pass.rim (S := loom B n α) f h (fun w => Pass.base ?_) (fun i => z i)
    (fun i => (z i).property)).steady grounded
  exact base_pair (hf w) (h₁ w) (h₂ w) (hf' (rim w))

omit [StateSpace.Facts] [∀ i, (B.arena i).Buffered] in
private lemma repaint_const (g : GaussianGL) {S : Strand B} (v : S.At) :
    repaint (.const g) v = turnBy g v := by
  funext i
  rw [repaint_apply, RotationTree.const, RotationTree.run, BoundaryRotation.const_run]

/-- Any constant rotation in the script class fixes EllipticTest pairs in the hot normal component. -/
lemma rotational (h : EllipticTest s x y)
    (hx : Here (anchor _ _ 1) x) (hy : Here (anchor _ _ 1) y)
    (g : GaussianGL) (hg : s (.const g)) :
    paint (.const g) (pair x y) = pair x y := by
  have hh := here_two.mpr ⟨hx, hy⟩
  have hrot := hh.relabel (.addEquiv (fun _ => rotorAdd _ _ g))
  rw [relabel_anchor (.addEquiv _)] at hrot
  simp only [rotorAdd_toEquiv, ← paint_const] at hrot
  apply (hrot.normal₂ hh).eq
  rw [← (paint_represents _ (pair x y).represents).sq_eq (pair x y).represents]
  change StateFamily.sq (repaint (S := loom B n α) _ _) _ = 0
  rw [repaint_const]
  refine h.woven.steady.movement g (fun T z hz => ?_)
  rw [← repaint_const]
  exact hz.2 _ hg

lemma imaginaryInvariant (h : EllipticTest s x y)
    (hc : Charged s)
    (hx : Here (anchor _ _ 1) x) (hy : Here (anchor _ _ 1) y) :
    ImaginaryInvariant x ∧ ImaginaryInvariant y := by
  rw [← dye_imag, ← dye_imag, ← pair_inj, ← paint_phase]
  exact h.rotational hx hy _ hc.imag_ok

end

/-! ## DigitScale conclusions -/

variable {M : DigitScale ι} [∀ i, (M.arena i).Buffered]
variable {x x' y y' : Register M.toScaledFamily n α}

omit [StateSpace.Facts] in
private lemma spinner' (hl : Lit M) (hf : Fits M.U s) :
    HasSpinner (river M.toScaledFamily s) (cayley EllipticReturn.M) := by
  apply spinner M hl hf
  intro T z hz
  refine ⟨hz.2, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hz.1.symm.dist_bounded
    obtain ⟨b, hb⟩ := exists_gt (max 0 c)
    obtain ⟨hp, h⟩ := max_lt_iff.mp hb
    exact ⟨b, hp, hc.mono fun _ hi => hi.trans_lt h⟩
  · intro ε he
    obtain ⟨r, hr, h⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (hz.1.symm.eventually (half_pos he))).exists
    refine ⟨r, hr, h.mono fun i hi => ?_⟩
    rw [show r / √(M.weight i) = r * √(M.r i) by
      rw [M.weight_eq, Real.sqrt_inv, div_inv_eq_mul]] at hi
    exact hi.trans_lt (half_lt_self he)

lemma norm (h : EllipticTest s x y)
    (hc : Charged s) (hl : Lit M) (hf : Fits M.U s)
    (hx : Here (anchor M.toScaledFamily _ 1) x) (hy : Here (anchor M.toScaledFamily _ 1) y) :
    sq (anchor M.toScaledFamily _ 1) x = sq (anchor M.toScaledFamily _ 1) y :=
  let ⟨px, py⟩ := h.imaginaryInvariant hc hx hy
  h.woven.gauge (spinner' hl hf) px py hx.normal.sq_finite hy.normal.sq_finite

omit [∀ i, (M.arena i).Buffered] in
private lemma deficit (hx : Here (anchor M.toScaledFamily _ 1) x) (hx' : Here (anchor M.toScaledFamily _ 1) x') :
    x = x' ↔ sq (anchor M.toScaledFamily _ 1) (LimitState.geo x x' CAT.halfTime) = (sq (anchor M.toScaledFamily _ 1) x + sq (anchor M.toScaledFamily _ 1) x') / 2 := by
  constructor
  · rintro rfl
    simp
  · intro he
    refine (hx.normal₂ hx').eq (le_antisymm ?_ (sq_ge_zero ..))
    have h := sq_geo (anchor M.toScaledFamily _ 1) x x' CAT.halfTime
    rw [he, CAT.coe_halfTime] at h
    rw [map_div₀, map_one, map_ofNat] at h
    linear_combination 4 * h

lemma inj (h : EllipticTest s x y) (h' : EllipticTest s x' y')
    (hc : Charged s) (hl : Lit M) (hf : Fits M.U s)
    (hx : Here (anchor M.toScaledFamily _ 1) x) (hy : Here (anchor M.toScaledFamily _ 1) y)
    (hx' : Here (anchor M.toScaledFamily _ 1) x') (hy' : Here (anchor M.toScaledFamily _ 1) y') :
    x = x' ↔ y = y' := by
  rw [deficit hx hx', deficit hy hy', h.norm hc hl hf hx hy, h'.norm hc hl hf hx' hy',
    (h.geo h' _).norm hc hl hf (hx.geo hx' _) (hy.geo hy' _)]

variable [Return.Facts]

lemma projected {u v r : Register M.toScaledFamily n (α ⊕ α)}
    (h : EllipticTest s u v)
    (hr : Seat s r) (hu : Here r u) (hv : Here r v) :
    EllipticTest s (press s r u) (press s r v) :=
  (projectionLaws M).press_rel (EllipticTest s) hr hu hv lim geo
    (fun p _ => fun h => h.woven.paint p) h

lemma ladder (h : EllipticTest s x y) (h' : EllipticTest s x' y')
    (hc : Charged s)
    (hx : Here (anchor M.toScaledFamily _ 1) x) (hy : Here (anchor M.toScaledFamily _ 1) y)
    (hx' : Here (anchor M.toScaledFamily _ 1) x') (hy' : Here (anchor M.toScaledFamily _ 1) y') :
    EllipticTest s (fit s (anchor M.toScaledFamily _ 1) x x').1 (fit s (anchor M.toScaledFamily _ 1) y y').1 ∧
    EllipticTest s (fit s (anchor M.toScaledFamily _ 1) x x').2 (fit s (anchor M.toScaledFamily _ 1) y y').2 := by
  have hot : Seat s ((anchor M.toScaledFamily _ 1) : Register M.toScaledFamily n (α ⊕ α)) := seat_hot _
  have ha := here_two.mpr ⟨hx, hx'⟩
  have hb := here_two.mpr ⟨hy, hy'⟩
  have split {a b} := (projectionLaws M).pair_fit (x := a) (y := b) hc hot ⟨_, _, pair_anchor _⟩
  apply unpair
  · rw [split ha, split hb]
    exact (h.product h').projected hot ha hb
  · rw [split ha]
    exact (projectionLaws M).here_press hot ha
  · rw [split hb]
    exact (projectionLaws M).here_press hot hb

end EllipticTest
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end
