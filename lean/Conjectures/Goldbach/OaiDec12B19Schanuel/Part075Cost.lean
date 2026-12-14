import Conjectures.Goldbach.OaiDec12B19Schanuel.Part033TailLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part036Transfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part046Radial
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part052Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part053NormalRegister
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part054Completeness
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part069Blocks

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Return.TailBound
section

/-!
# Tails under return scripts
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open CAT MeasureTheory

variable {ι Γ X : Type*} [MetricSpace X] [Space X] [WSpace X] [Tail X] [WTail X]

lemma RotationTree.tailNorm_run_le (p : RotationTree ι Γ) (i : ι) {act : Γ → X → X} (s : ℝ)
    (h : ∀ γ x y, tailNorm (act γ x) (act γ y) s ≤ tailNorm x y s) (x y : X) :
    tailNorm (p.run i act x) (p.run i act y) s ≤ tailNorm x y s := by
  -- As in dist_run_le.
  refine p.run_rel (R := fun u v => tailNorm u v s ≤ tailNorm x y s) ?_ ?_ ?_ i le_rfl
  · intro γ u v huv
    exact (h γ u v).trans huv
  · intro t u v u' v' huv huv'
    refine (tFee_chord_le' ..).trans ((add_le_add
      (mul_le_mul_of_nonneg_left huv (sub_nonneg.mpr t.2.2))
      (mul_le_mul_of_nonneg_left huv' t.2.1)).trans ?_)
    rw [← add_mul, sub_add_cancel, one_mul]
  · intro u v huv
    refine (tailNorm_wCenter_le ..).trans ?_
    calc
      _ ≤ ∫ _z : Circle, tailNorm x y s ∂circleMeasure :=
        integral_mono (loop_integrable (continuous_tailNorm u.continuous v.continuous continuous_const))
          (integrable_const _) huv
      _ = _ := by simp

lemma BoundaryRotation.tailNorm_run_le (p : BoundaryRotation Γ) {act : Γ → X → X} (s : ℝ)
    (h : ∀ γ x y, tailNorm (act γ x) (act γ y) s ≤ tailNorm x y s) (x y : X) :
    tailNorm (p.run act x) (p.run act y) s ≤ tailNorm x y s := by
  simpa only [RotationTree.brush_run] using (RotationTree.brush fun _ => p).tailNorm_run_le () s h x y

end OAI.NumberTheory.Transcendence.Schanuel.Return

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Return.Action
section

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Return.RotationTree
open CAT Growth Filter
open scoped Alphabet unitInterval

variable {ι Γ : Type*}

section arena
variable {A : StateSpace} {X Y : Type}
  [AddCommGroup X] [AddCommGroup Y]

def applyStateSpace (p : RotationTree ι Γ) (i : ι) (r : Γ → X ≃+ X) (x : A X) : A X :=
  p.run i (fun g => Circuit.run (r g).toEquiv) x

variable (p : RotationTree ι Γ) (i : ι) (r : Γ → X ≃+ X)

theorem dist_applyStateSpace (x y : A X) :
    dist (p.applyStateSpace i r x) (p.applyStateSpace i r y) ≤ dist x y := by
  apply dist_run_le
  intro g; exact Circuit.isometry_run _

theorem fixed_applyStateSpace (x : A X)
    (h : ∀ g, Circuit.run (r g).toEquiv x = x) :
    p.applyStateSpace i r x = x := by
  refine run_prop (P := fun y => y = x) ?_ ?_ ?_ _ _ rfl
  · rintro g y rfl; exact h g
  · rintro t y z rfl rfl; simp
  · intro u hu
    rw [show u = ContinuousMap.const _ x from ContinuousMap.ext hu, wCenter_const]

theorem applyStateSpace_anchor [Alphabet X] (t : ℝ) :
    p.applyStateSpace i r (A.anchor X t) = A.anchor X t := by
  apply fixed_applyStateSpace
  intro g; exact A.run_anchor _ _

theorem length_applyStateSpace (x : A X) :
    A.length (p.applyStateSpace i r x) = A.length x := by
  refine run_prop (P := fun y => A.length y = A.length x) ?_ ?_ ?_ _ _ rfl
  · intro g a ha; rw [StateSpace.length_run, ha]
  · intro t a b ha hb
    rw [StateSpace.length_chord, ha, hb, ← add_mul, sub_add_cancel, one_mul]
  · intro u hu
    rw [StateSpace.length_wCenter]
    simp [hu]

theorem applyStateSpace_shift (x : A X) (t : ℝ) :
    p.applyStateSpace i r (A.shift x t) = A.shift (p.applyStateSpace i r x) t := by
  symm
  refine run_rel (R := fun a b => A.shift a t = b) ?_ ?_ ?_ _ _ rfl
  · rintro g a _ rfl; exact (A.run_shift ..).symm
  · rintro s a _ c _ rfl rfl; exact (A.isometry_shift t).map_chord ..
  · intro u v hu; exact (A.wMap_shift t).map _ _ hu

variable [StateSpace.Facts]

theorem caps_applyStateSpace {l u : ℝ} {x : A X} (h : StateSpace.Caps l u x) :
    StateSpace.Caps l u (p.applyStateSpace i r x) := by
  refine run_prop (P := StateSpace.Caps l u) ?_ ?_ ?_ _ _ h
  · intro g a ha; exact ha.run _
  · intro t a b ha hb; exact ha.chord hb _
  · intro v hv; exact StateSpace.caps_wCenter _ hv

open MeasureTheory in
theorem defect_applyStateSpace (s : Γ → Y ≃+ Y)
    (f : X → Y) (h : ∀ g a, f (r g a) = s g (f a))
    (x : A X) (y : A Y) :
    StateSpace.defect f (p.applyStateSpace i r x) (p.applyStateSpace i s y) ≤ StateSpace.defect f x y := by
  refine run_rel (R := fun a b => StateSpace.defect f a b ≤ StateSpace.defect f x y) ?_ ?_ ?_ _ _ le_rfl
  · intro g a b hab
    rw [StateSpace.defect_run, StateSpace.defect_run_target]
    have : (fun x => (s g).symm (f ((r g).toEquiv x))) = f := by
      funext x
      change (s g).symm (f (r g x)) = _
      rw [h, AddEquiv.symm_apply_apply]
    rwa [this]
  · intro t a b a' b' hab hab'
    refine (StateSpace.defect_chord ..).trans ?_
    refine (add_le_add
      (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr t.2.2))
      (mul_le_mul_of_nonneg_left hab' t.2.1)).trans ?_
    rw [← add_mul, sub_add_cancel, one_mul]
  · intro u v huv
    refine (StateSpace.defect_wCenter ..).trans ?_
    calc
      _ ≤ ∫ _z : Circle, StateSpace.defect f x y ∂circleMeasure := by
        refine integral_mono_of_nonneg ?_ (integrable_const _) (.of_forall huv)
        exact Eventually.of_forall fun _ => StateSpace.defect_nonneg ..
      _ = _ := by simp

open scoped Circuit

variable (s : Γ → Y ≃+ Y)

omit [StateSpace.Facts] in
theorem applyStateSpace_run (e : X ≃ Y) (h : ∀ g a, e (r g a) = s g (e a)) (x : A X) :
    p.applyStateSpace i s (Circuit.run e x) = Circuit.run e (p.applyStateSpace i r x) := by
  symm
  refine run_rel (R := fun (a : A X) (b : A Y) => Circuit.run e a = b) ?_ ?_ ?_ _ _ rfl
  · rintro g a _ rfl
    rw [← Circuit.run_seq, ← Circuit.run_seq]
    congr 1
    exact Equiv.ext (h g)
  · rintro t a _ c _ rfl rfl; exact Circuit.run_chord ..
  · intro u v hu; exact (Circuit.PreservesInterpolation.wMap_run _).map _ _ hu

omit [StateSpace.Facts] in
theorem applyStateSpace_pack (x : A X) (y : A Y) :
    p.applyStateSpace i (fun g => (r g).prodCongr (s g)) ((Circuit.Wiring.pack x y))
      = (Circuit.Wiring.pack (p.applyStateSpace i r x) (p.applyStateSpace i s y)) := by
  refine run_rel₃ (R := fun a (b : A X) (c : A Y) => a = (Circuit.Wiring.pack b c)) ?_ ?_ ?_ _ _ rfl
  · rintro g _ b c rfl
    exact Circuit.run_par _ _ _ _
  · rintro t _ b c _ b' c' rfl rfl; exact Circuit.chord_pack ..
  · intro u v w hu
    exact (Circuit.PreservesInterpolation.wMap_pack.map v w u (fun z => (hu z).symm)).symm

end arena

variable {B : ScaledFamily ι} {X Y : ι → Type}
  [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable (p : RotationTree ι Γ)
  (r : ∀ i, Γ → X i ≃+ X i)
  (s : ∀ i, Γ → Y i ≃+ Y i)

def applyRaw (x : StateFamily B X) : StateFamily B X :=
  fun i => p.applyStateSpace i (r i) (x i)

theorem sq_applyRaw (x y : StateFamily B X) :
    StateFamily.sq (p.applyRaw r x) (p.applyRaw r y) ≤ StateFamily.sq x y :=
  B.eval_mono (.of_forall fun _ =>
    pow_le_pow_left₀ dist_nonneg (dist_applyStateSpace ..) 2)

theorem length_applyRaw (x : StateFamily B X) :
    StateFamily.length (p.applyRaw r x) = StateFamily.length x :=
  B.eval_congr (.of_forall fun _ => length_applyStateSpace ..)

theorem applyRaw_anchor [∀ i, Alphabet (X i)] (t : ℝ) :
    p.applyRaw r (StateFamily.anchor B X t) = StateFamily.anchor B X t :=
  funext fun _ => applyStateSpace_anchor ..

theorem applyRaw_shift (x : StateFamily B X) (t : ℝ) :
    p.applyRaw r (StateFamily.shift x t) = StateFamily.shift (p.applyRaw r x) t :=
  funext fun _ => applyStateSpace_shift ..

theorem applyRaw_pack (x : StateFamily B X) (y : StateFamily B Y) :
    p.applyRaw (fun i g => (r i g).prodCongr (s i g)) (StateFamily.pack x y)
      = StateFamily.pack (p.applyRaw r x) (p.applyRaw s y) :=
  funext fun _ => applyStateSpace_pack ..

variable [StateSpace.Facts]

theorem caps_applyRaw {x : StateFamily B X} {l u : ℝ} (hx : StateFamily.Caps l u x) :
    StateFamily.Caps l u (p.applyRaw r x) :=
  hx.mono fun _ h => caps_applyStateSpace _ _ _ h

theorem defect_applyRaw (x : StateFamily B X) (y : StateFamily B Y) (f : ∀ i, X i → Y i)
    (h : ∀ᶠ i in B.U, ∀ g a, f i (r i g a) = s i g (f i a)) :
    StateFamily.defect f (p.applyRaw r x) (p.applyRaw s y) ≤ StateFamily.defect f x y :=
  B.eval_mono (h.mono fun _ h => defect_applyStateSpace _ _ _ _ _ h _ _)

theorem D_applyRaw (x y : StateFamily B X) :
    StateFamily.D (p.applyRaw r x) (p.applyRaw r y) ≤ StateFamily.D x y :=
  defect_applyRaw p r r y x _ (.of_forall fun _ _ _ => rfl)

theorem live_applyRaw {x : StateFamily B X} (hx : x.Admissible) :
    (p.applyRaw r x).Admissible where
  bounded := by
    obtain ⟨_, _, h⟩ := hx.bounded
    exact ⟨_, _, caps_applyRaw _ _ h⟩
  self_id := le_antisymm ((D_applyRaw _ _ x x).trans_eq hx.self_id) (StateFamily.defect_nonneg ..)
  self_neg := by
    refine le_antisymm ?_ (StateFamily.defect_nonneg ..)
    rw [← hx.self_neg]
    exact defect_applyRaw _ _ _ _ _ _ (.of_forall fun _ _ _ => (map_neg ..).symm)

theorem equivalent_applyRaw {x y : StateFamily B X} (h : x.Equivalent y) :
    (p.applyRaw r x).Equivalent (p.applyRaw r y) :=
  ⟨le_antisymm ((D_applyRaw ..).trans_eq h.le) (StateFamily.D_nonneg ..),
    le_antisymm ((D_applyRaw ..).trans_eq h.ge) (StateFamily.D_nonneg ..)⟩

variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]

def applyObj (x : LimitState B X) : LimitState B X := (p.applyRaw r x.rep).obj

theorem represents_apply {x : StateFamily B X} {a : LimitState B X} (hx : x.Represents a) :
    (p.applyRaw r x).Represents (p.applyObj r a) :=
  (live_applyRaw p r a.live_rep).represents.congr (live_applyRaw p r hx.live)
    (equivalent_applyRaw _ _ (hx.equivalent a.represents))

theorem length_applyObj (x : LimitState B X) :
    (p.applyObj r x).length = x.length :=
  (represents_apply p r x.represents).length_eq.symm.trans (length_applyRaw ..)

theorem D_applyObj (x y : LimitState B X) :
    LimitState.D (p.applyObj r x) (p.applyObj r y) ≤ LimitState.D x y :=
  ((represents_apply p r x.represents).D_eq (represents_apply p r y.represents)).symm.le.trans
    (D_applyRaw p r x.rep y.rep)

theorem applyObj_mono : Monotone (p.applyObj (B := B) r) :=
  fun _ _ h => LimitState.le_def.mpr
    (le_antisymm ((D_applyObj ..).trans_eq (LimitState.le_def.mp h)) (LimitState.D_nonneg ..))

theorem applyObj_anchor (t : ℝ) :
    p.applyObj r (LimitState.anchor B X t) = LimitState.anchor B X t :=
  (represents_apply p r (StateFamily.represents_anchor ..)).unique (StateFamily.represents_anchor ..) (applyRaw_anchor ..)

theorem applyObj_band {l u : ℝ} {x : LimitState B X} (h : LimitState.Band l u x) :
    LimitState.Band l u (p.applyObj r x) :=
  ⟨h.ordered, by simpa only [applyObj_anchor] using p.applyObj_mono r h.lower,
    by simpa only [applyObj_anchor] using p.applyObj_mono r h.upper⟩

theorem applyObj_shift (x : LimitState B X) (t : ℝ) :
    p.applyObj r (x.shift t) = (p.applyObj r x).shift t :=
  (represents_apply p r (x.represents.shift t)).unique ((represents_apply p r x.represents).shift t) (applyRaw_shift ..)

theorem applyObj_pack (x : LimitState B X) (y : LimitState B Y) :
    p.applyObj (fun i g => (r i g).prodCongr (s i g)) (x.pack y)
      = (p.applyObj r x).pack (p.applyObj s y) :=
  (represents_apply _ _ (x.represents.pack y.represents)).unique
    ((represents_apply p r x.represents).pack (represents_apply p s y.represents)) (applyRaw_pack ..)

theorem defect_applyObj {f : ∀ i, X i → Y i} (hf : B.QuasiAdditive f)
    (h : ∀ᶠ i in B.U, ∀ g a, f i (r i g a) = s i g (f i a))
    (x : LimitState B X) (y : LimitState B Y) :
    LimitState.defect f (p.applyObj r x) (p.applyObj s y) ≤ LimitState.defect f x y := by
  rw [← (represents_apply p r x.represents).defect_eq (represents_apply p s y.represents) hf]
  exact defect_applyRaw p r s x.rep y.rep f h

theorem map_applyObj {x : LimitState B X} {y : LimitState B Y} {f : ∀ i, X i → Y i}
    (h : ∀ᶠ i in B.U, ∀ g a, f i (r i g a) = s i g (f i a))
    (hf : LimitState.Map f x y) :
    LimitState.Map f (p.applyObj r x) (p.applyObj s y) :=
  ⟨hf.quasi, le_antisymm ((defect_applyObj p r s hf.quasi h x y).trans_eq hf.vanishes)
    (LimitState.defect_nonneg ..)⟩

end OAI.NumberTheory.Transcendence.Schanuel.Return.RotationTree

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.TailGrading
section

/-!
# Grading by ray flows

A flag grade of an actual representative can be realized at
vanishing normalized squared-distance cost by raising the quotient
way above the kernel. This is a direct consequence of separation.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.StateFamily
open CAT
open scoped unitInterval

open Filter
open scoped Alphabet NNReal

variable {ι : Type*} {B : ScaledFamily ι} {X Q K : ι → Type}
    [StateSpace.Facts] [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]

theorem Admissible.sq_raise {x : StateFamily B X} (hx : x.Admissible) {l u : ℝ} (hc : Caps l u x)
    {e : ∀ i, X i ≃ Q i × K i} (he : Tile e) {s : ℝ≥0} (hs : u - l ≤ (s : ℝ)) :
    sq (fun i => StateSpace.raise s (StateFamily.run e x i))
      (((StateFamily.gradeQuotient e x).shift s).pack (StateFamily.gradeKernel e x)) = 0 := by
  refine le_antisymm ?_ (B.eval_nonneg (Eventually.of_forall fun _ => sq_nonneg _))
  rw [← mul_zero (algebraMap ℝ _ (36 * (2 * (u - l)))), ← hx.self_id, defect, ← Scale.eval_const_mul]
  refine B.eval_mono (hc.mono fun i hi => (pow_le_pow_left₀ dist_nonneg
    (StateSpace.separation (he i) hi hs) 2).trans ?_)
  rw [mul_pow, mul_assoc (36:ℝ)]
  norm_num
  exact StateSpace.displacement_sq_le id hi.lower hi.upper hi.ordered

end OAI.NumberTheory.Transcendence.Schanuel.Growth.StateFamily

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.ScaledTails
section

/-!
# Displacement estimates in the rescaled space

A binary equivalence relation on raw sequences: normalized L² tails
of the move are uniformly small (along the ultrafilter) beyond a
sufficiently large normalized strike.

Non-locally-compact case: even among sequences at bounded normalized
distance not everyone is financed. Financed implies distance bounded;
on anchors we have equivalence.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel
open CAT
open scoped unitInterval

open Filter
open scoped Alphabet NNReal

namespace StateSpace

variable {A : StateSpace} [A.Buffered] {X Q K : Type}

lemma tailNorm_shift_shift (x y : A X) (t s : ℝ) :
    tailNorm (A.shift x t) (A.shift y t) s = tailNorm x y s :=
  letI := A.alphabet x
  (A.anchorLine X).tailNorm_shift_shift (A.parallel x) (A.parallel y) _ _

lemma tailNorm_raise (x y : A (Q × K)) (t : ℝ≥0) (s : ℝ) :
    tailNorm (raise t x) (raise t y) s ≤ tailNorm x y s :=
  letI := A.alphabet x
  Ray.tailNorm_flow_le ..

end StateSpace
namespace Growth.StateFamily

variable {ι : Type*} {B : ScaledFamily ι} [∀ i, (B.arena i).Buffered] {X Y Q K : ι → Type}

def UniformTail (x y : StateFamily B X) : Prop :=
  ∀ ε > (0 : ℝ), ∃ R : ℝ, 0 ≤ R ∧
    ∀ᶠ i in B.U, (√(B.weight i)) * tailNorm (x i) (y i) (R / (√(B.weight i))) ≤ ε

variable {x y z w : StateFamily B X}

lemma UniformTail.of_le {z w : StateFamily B Y} (h : UniformTail x y)
    (g : ∀ᶠ i in B.U, ∀ s, tailNorm (z i) (w i) s ≤ tailNorm (x i) (y i) s) : UniformTail z w := by
  intro ε hε
  obtain ⟨R, hR, b⟩ := h ε hε
  exact ⟨R, hR, (b.and g).mono fun i hi =>
    (mul_le_mul_of_nonneg_left (hi.2 _) (Real.sqrt_nonneg _)).trans hi.1⟩

lemma UniformTail.refl (x : StateFamily B X) : UniformTail x x :=
  fun _ hε => ⟨0, le_rfl, Eventually.of_forall fun _ => by rw [tailNorm_self, mul_zero]; exact hε.le⟩

lemma UniformTail.symm (h : UniformTail x y) : UniformTail y x :=
  h.of_le (Eventually.of_forall fun _ _ => (tailNorm_comm ..).le)

lemma UniformTail.trans (h : UniformTail x y) (g : UniformTail y z) : UniformTail x z := by
  intro ε hε
  obtain ⟨R, hR, b⟩ := h (ε/2) (half_pos hε)
  obtain ⟨S, hS, c⟩ := g (ε/2) (half_pos hε)
  refine ⟨R + S, add_nonneg hR hS, (b.and c).mono ?_⟩
  rintro i ⟨b', c'⟩
  rw [add_div]
  refine (mul_le_mul_of_nonneg_left
    (tailNorm_triangle _ (y i) _ (by positivity) (by positivity)) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_add]
  exact (add_le_add b' c').trans_eq (add_halves _)

/-- Eventual strikes formulation. -/
lemma UniformTail.eventually (h : UniformTail x y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ i in B.U, (√(B.weight i)) * tailNorm (x i) (y i) (R / (√(B.weight i))) ≤ ε := by
  obtain ⟨r, -, b⟩ := h ε hε
  refine (eventually_ge_atTop r).mono fun R hR => b.mono fun i hi =>
    (mul_le_mul_of_nonneg_left (tailNorm_antitone _ _
      (div_le_div_of_nonneg_right hR (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)).trans hi

lemma UniformTail.dist_bounded (h : UniformTail x y) :
    ∃ C : ℝ, ∀ᶠ i in B.U, (√(B.weight i)) * dist (x i) (y i) ≤ C := by
  obtain ⟨R, hR, b⟩ := h 1 zero_lt_one
  refine ⟨1 + R, b.mono fun i hi => ?_⟩
  rcases (Real.sqrt_nonneg (B.weight i)).eq_or_lt with e | e
  · rw [← e, zero_mul]; positivity
  refine (mul_le_mul_of_nonneg_left (dist_le_tailNorm _ _
    (div_nonneg hR e.le)) e.le).trans ?_
  rw [mul_add, mul_div_cancel₀ _ e.ne']
  gcongr

lemma UniformTail.sq_finite (h : UniformTail x y) :
    ∃ C : ℝ, sq x y ≤ algebraMap ℝ _ C := by
  obtain ⟨C, b⟩ := h.dist_bounded
  refine ⟨C^2, ?_⟩
  rw [sq, Scale.eval, ← trim_const]
  refine trim_mono (b.mono fun i hi => ?_)
  simpa only [mul_pow, Real.sq_sqrt (B.nonneg i)] using
    pow_le_pow_left₀ (by positivity) hi 2

omit [∀ i, (B.arena i).Buffered] in
private lemma move_small {ε : ℝ} (hε : 0 < ε)
    (h : sq x y ≤ algebraMap ℝ _ (ε^2 / 2)) :
    ∀ᶠ i in B.U, (√(B.weight i)) * dist (x i) (y i) ≤ ε := by
  rw [sq, Scale.eval, ← trim_const] at h
  refine (trim_le_iff.mp h (ε^2 / 2) (by positivity)).mono fun i hi =>
    le_of_sq_le_sq ?_ hε.le
  rw [mul_pow, Real.sq_sqrt (B.nonneg i)]
  exact hi.le.trans_eq (add_halves _)

lemma finance_of_sq_zero (h : sq x y = 0) : UniformTail x y := by
  intro ε hε
  refine ⟨0, le_rfl, ?_⟩
  simp only [zero_div, tailNorm_zero]
  refine move_small hε (h.le.trans ?_)
  rw [map_div₀, map_pow, map_ofNat]
  positivity

lemma finance_of_approx (h : ∀ ε > (0 : ℝ), ∃ z w : StateFamily B X,
    UniformTail z w ∧ sq z x ≤ algebraMap ℝ _ ε ∧ sq w y ≤ algebraMap ℝ _ ε) :
    UniformTail x y := by
  intro ε hε
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨z, w, g, hz, hw⟩ := h ((ε/3)^2 / 2) (by positivity)
  obtain ⟨R, hR, b⟩ := g (ε/3) hδ
  refine ⟨R, hR, ?_⟩
  filter_upwards [b, move_small hδ hz, move_small hδ hw] with i hi hx hy
  have d := (abs_sub_le_iff.mp (tailNorm_lip_pair (z i) (w i) (x i) (y i) (R / (√(B.weight i))))).2
  linear_combination hi + hx + hy + (√(B.weight i)) * d

@[simp] lemma finance_run_iff (e : ∀ i, X i ≃ Y i) (x y : StateFamily B X) :
    UniformTail (run e x) (run e y) ↔ UniformTail x y := by
  constructor <;> intro h <;> refine h.of_le (Eventually.of_forall fun i s => ?_)
  · exact (Circuit.tailNorm_run (e i) (x i) (y i) s).ge
  · exact (Circuit.tailNorm_run (e i) (x i) (y i) s).le

lemma UniformTail.run (h : UniformTail x y) (e : ∀ i, X i ≃ Y i) : UniformTail (run e x) (run e y) :=
  (finance_run_iff ..).mpr h

lemma UniformTail.pack (h : UniformTail x y) {z w : StateFamily B Y} (g : UniformTail z w) :
    UniformTail (pack x z) (pack y w) := by
  refine UniformTail.trans (y := StateFamily.pack y z) (h.of_le ?_) (g.of_le ?_)
  · exact Eventually.of_forall fun _ _ => (Circuit.tailNorm_pack_right ..).le
  · exact Eventually.of_forall fun _ _ => (Circuit.tailNorm_pack_left ..).le

@[simp] lemma finance_pack_iff (x y : StateFamily B X) (z w : StateFamily B Y) :
    UniformTail (pack x z) (pack y w) ↔ UniformTail x y ∧ UniformTail z w := by
  refine ⟨fun h => ⟨h.of_le ?_, h.of_le ?_⟩, fun h => h.1.pack h.2⟩
  · exact Eventually.of_forall fun _ _ => Circuit.tailNorm_pack_lower_right ..
  · exact Eventually.of_forall fun _ _ => Circuit.tailNorm_pack_lower_left ..

@[simp] lemma finance_shift_iff (x y : StateFamily B X) (s : ℝ) :
    UniformTail (shift x s) (shift y s) ↔ UniformTail x y := by
  simp only [UniformTail, shift, StateSpace.tailNorm_shift_shift]

lemma UniformTail.shift (h : UniformTail x y) (s : ℝ) :
    UniformTail (shift x s) (shift y s) :=
  (finance_shift_iff ..).mpr h

lemma UniformTail.chord (h : UniformTail x z) (g : UniformTail y w) (t : ι → I) :
    UniformTail (B := B) (X := X) (fun i => chord (x i) (y i) (t i)) (fun i => chord (z i) (w i) (t i)) := by
  intro ε hε
  obtain ⟨R, hR, b, c⟩ := ((eventually_ge_atTop 0).and ((h.eventually hε).and (g.eventually hε))).exists
  refine ⟨R, hR, (b.and c).mono ?_⟩
  rintro i ⟨b', c'⟩
  refine (mul_le_mul_of_nonneg_left (tFee_chord_le' ..) (Real.sqrt_nonneg _)).trans ?_
  have ht : 0 ≤ (t i : ℝ) := (t i).2.1
  have ht' : 0 ≤ 1 - (t i : ℝ) := sub_nonneg.mpr (t i).2.2
  linear_combination (1 - (t i : ℝ)) * b' + (t i : ℝ) * c'

lemma UniformTail.geo (h : UniformTail x z) (g : UniformTail y w) (t : I) :
    UniformTail (geo x y t) (geo z w t) :=
  h.chord g fun _ => t

/-- Anchors with finite squared distance are financed. General version. -/
lemma finance_of_tailNorm_mul_le (fin : ∃ C : ℝ, sq x y ≤ algebraMap ℝ _ C)
    (h : ∀ᶠ i in B.U, ∀ s,
      s * tailNorm (x i) (y i) s ≤ 100 * dist (x i) (y i) ^ 2) :
    UniformTail x y := by
  intro ε hε
  obtain ⟨C, hC⟩ := fin
  obtain ⟨R, hR⟩ := exists_gt (max 0 (100 * (C+1) / ε))
  rw [max_lt_iff] at hR
  refine ⟨R, hR.1.le, ?_⟩
  rw [sq, Scale.eval, ← trim_const] at hC
  filter_upwards [h, trim_le_iff.mp hC 1 zero_lt_one] with i hi b
  apply le_of_mul_le_mul_left _ hR.1
  calc
    _ = ((√(B.weight i)))^2 * (R / (√(B.weight i)) * tailNorm (x i) (y i) (R / (√(B.weight i)))) := by
      by_cases g : (√(B.weight i)) = 0
      · simp [g]
      · field_simp
    _ ≤ _ := by
      rw [Real.sq_sqrt (B.nonneg i)]
      have hw := B.nonneg i
      linear_combination (B.weight i) * (hi (R / (√(B.weight i)))) + 100 * b.le +
        ((div_lt_iff₀ hε).mp hR.2).le

lemma finance_anchor_iff [∀ i, Alphabet (X i)] (b t : ℝ) :
    UniformTail (anchor B X b) (anchor B X t) ↔
      ∃ C : ℝ, sq (anchor B X b) (anchor B X t) ≤ algebraMap ℝ _ C :=
  ⟨UniformTail.sq_finite, fun h => finance_of_tailNorm_mul_le h
    (Eventually.of_forall fun _ => StateSpace.Buffered.tailNorm_anchor _ _ _)⟩

variable [StateSpace.Facts] [∀ i, AddCommGroup (X i)]
    [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]

/-- Grading on live sequences protects tails, via the flow
realization of grading afforded by flag separation. -/
lemma UniformTail.grade (h : UniformTail x y) (hx : x.Admissible) (hy : y.Admissible)
    {e : ∀ i, X i ≃ Q i × K i} (he : Tile e) :
    UniformTail (gradeQuotient e x) (gradeQuotient e y) ∧ UniformTail (gradeKernel e x) (gradeKernel e y) := by
  obtain ⟨l, u, cx, cy⟩ := hx.bounded.pair hy.bounded
  let s : ℝ≥0 := ⟨u - l, sub_nonneg.mpr cx.ordered⟩
  have hs : u - l ≤ (s : ℝ) := le_rfl
  rw [← finance_shift_iff _ _ (s : ℝ), ← finance_pack_iff]
  refine (finance_of_sq_zero (hx.sq_raise cx he hs)).symm.trans
    (UniformTail.trans ?_ (finance_of_sq_zero (hy.sq_raise cy he hs)))
  exact (h.run e).of_le (Eventually.of_forall fun _ _ => StateSpace.tailNorm_raise ..)

end Growth.StateFamily
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Return.Orbits
section

/-!
# Joint fixed points of rotations

A rotation acts simultaneously on two copies of the register. We define
metric fixed points for a family of such actions at a given bit width.
Eligibility requires the seed and its high-bit restriction to be fixed.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β : Type}

/-- Constant permutation script. -/
def RotationTree.const (g : GaussianGL) : RotationTree ι GaussianGL :=
  .brush fun _ => .const g

/-- Script class including two particular constant scripts ensuring phase
invariance and splitting. -/
structure Charged (s : RotationTree ι GaussianGL → Prop) : Prop where
  imag_ok : s (.const (phase imag imag))
  reflect_ok : s (.const (phase (-1) 1))

variable {B : ScaledFamily ι} {n : ι → ℕ} [Finite α]

def paintRaw (p : RotationTree ι GaussianGL)
    (x : StateFamily B (fun i => ComplexDigits (n i) (α ⊕ α))) : StateFamily B (fun i => ComplexDigits (n i) (α ⊕ α)) :=
  p.applyRaw (fun i => rotorAdd (n i) α) x

theorem paintRaw_apply (p : RotationTree ι GaussianGL)
    (x : StateFamily B (fun i => ComplexDigits (n i) (α ⊕ α))) (i : ι) :
    paintRaw p x i = p.run i (fun g => Circuit.run (rotorAct (n i) α g)) (x i) := rfl

variable [StateSpace.Facts]

/-- Macroscopic script action. -/
def paint (p : RotationTree ι GaussianGL) (x : Register B n (α ⊕ α)) : Register B n (α ⊕ α) :=
  p.applyObj (fun i => rotorAdd (n i) α) x

/-- Metric fixedness (not a priori order fixedness!). -/
def MetricFixed (s : RotationTree ι GaussianGL → Prop) (x : Register B n (α ⊕ α)) : Prop :=
  ∀ p, s p → (paint p x).sq x = 0

/-- Growth bound on the permutations occurring at script leaves. -/
def BoundedGaussianGL (M : DigitScale ι) (g : ι → GaussianGL) : Prop :=
  M.Wide (matrixGerm M.U (fun i => (g i).1.map GaussianInt.toComplex)) ∧
  M.Wide (matrixGerm M.U (fun i => (g i)⁻¹.val.map GaussianInt.toComplex))

/-- Script eligible if rotations satisfy growth bounds and seed dimer is
metrically fixed both at full width and on high bits. -/
structure Eligible (M : DigitScale ι) (m : ι → ℕ)
    (seed : FullRegister M (Unit ⊕ Unit)) (p : RotationTree ι GaussianGL) : Prop where
  wide : p.Limited (BoundedGaussianGL M)
  full : (paint p seed).sq seed = 0
  high : (paint p (Register.highBits m seed)).sq (Register.highBits m seed) = 0

theorem fast_seed (M : DigitScale ι) (m : ι → ℕ)
    (seed : FullRegister M (Unit ⊕ Unit)) : MetricFixed (Eligible M m seed) seed :=
  fun _ h => h.full

theorem fast_seed_high (M : DigitScale ι) (m : ι → ℕ)
    (seed : FullRegister M (Unit ⊕ Unit)) :
    MetricFixed (Eligible M m seed) (Register.highBits m seed) :=
  fun _ h => h.high

def ImaginaryInvariant (x : Register B n α) : Prop :=
  LimitState.Map (fun i => ComplexDigits.slotG (n i) α imag) x x

theorem paint_represents (p : RotationTree ι GaussianGL)
    {a : Register B n (α ⊕ α)} {x : StateFamily B (fun i => ComplexDigits (n i) (α ⊕ α))} (h : x.Represents a) :
    (paintRaw p x).Represents (paint p a) :=
  p.represents_apply _ h

variable (p : RotationTree ι GaussianGL)

theorem length_paint (x : Register B n (α ⊕ α)) : (paint p x).length = x.length :=
  p.length_applyObj ..

theorem D_paint (x y : Register B n (α ⊕ α)) : (paint p x).D (paint p y) ≤ x.D y :=
  p.D_applyObj ..

theorem paint_mono : Monotone (paint (α := α) (B := B) (n := n) p) :=
  p.applyObj_mono _

theorem paint_anchor (t : ℝ) :
    paint p (LimitState.anchor B (fun i => ComplexDigits (n i) (α ⊕ α)) t) = LimitState.anchor B _ t :=
  p.applyObj_anchor ..

theorem paint_band {l u : ℝ} {x : Register B n (α ⊕ α)} (h : LimitState.Band l u x) :
    LimitState.Band l u (paint p x) :=
  p.applyObj_band _ h

theorem paint_shift (x : Register B n (α ⊕ α)) (t : ℝ) :
    paint p (x.shift t) = (paint p x).shift t :=
  p.applyObj_shift ..

variable [Finite β]

theorem paint_map {m : ι → ℕ} {x : Register B n (α ⊕ α)} {y : Register B m (β ⊕ β)}
    {f : ∀ i, ComplexDigits (n i) (α ⊕ α) → ComplexDigits (m i) (β ⊕ β)}
    (h : ∀ᶠ i in B.U, ∀ g a, f i (rotorAct _ _ g a) = rotorAct _ _ g (f i a))
    (hf : LimitState.Map f x y) :
    LimitState.Map f (paint p x) (paint p y) :=
  p.map_applyObj _ _ h hf

theorem paint_highBits {m : ι → ℕ} (h : m ≤ n) (x : Register B n (α ⊕ α)) :
    Register.highBits m (paint p x) ≤ paint p (Register.highBits m x) :=
  (Register.highBits_le h).mpr <|
    paint_map p (.of_forall fun i g _ => rotorAct_map (Bits.high (h i)) g _) (Register.map_high h x)

theorem paint_lowBits {m : ι → ℕ} (h : m ≤ n) (x : Register B n (α ⊕ α)) :
    paint p (Register.lowBits m x) ≤ Register.lowBits m (paint p x) :=
  (Register.le_lowBits h).mpr <|
    paint_map p (.of_forall fun i g _ => rotorAct_map (Bits.low (h i)).toAddMonoidHom g _)
      (Register.map_low h x)

theorem RotationTree.applyObj_relabel {Γ : Type} {X Y : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
    (p : RotationTree ι Γ) (r : ∀ i, Γ → X i ≃+ X i) (s : ∀ i, Γ → Y i ≃+ Y i)
    (e : ∀ i, X i ≃+ Y i) (h : ∀ i g a, e i (r i g a) = s i g (e i a))
    (x : LimitState B X) :
    p.applyObj s (LimitState.relabel (fun i => (e i).toEquiv) x) =
      LimitState.relabel (fun i => (e i).toEquiv) (p.applyObj r x) :=
  (p.represents_apply s (x.represents.run e)).unique ((p.represents_apply r x.represents).run e)
    (funext fun i => p.applyStateSpace_run i _ _ (e i).toEquiv (h i) _)

theorem paint_relabel {m : ι → ℕ} (e : ∀ i, ComplexDigits (n i) (α ⊕ α) ≃+ ComplexDigits (m i) (β ⊕ β))
    (h : ∀ i g a, e i (rotorAct _ _ g a) = rotorAct _ _ g (e i a))
    (x : Register B n (α ⊕ α)) :
    paint p (LimitState.relabel (fun i => (e i).toEquiv) x) =
      LimitState.relabel (fun i => (e i).toEquiv) (paint p x) :=
  p.applyObj_relabel _ _ e h x

theorem paint_reindex (e : α ≃ β) (x : Register B n (α ⊕ α)) :
    paint p (Register.reindex (e.sumCongr e) x) = Register.reindex (e.sumCongr e) (paint p x) :=
  paint_relabel _ _ (fun _ _ => rotorAct_reindex _ e) _

/-- Pairing twin states horizontally (i.e. pairing then reshuffling).
For products this will equal the pair of pairs. -/
def braid (x : Register B n (α ⊕ α)) (y : Register B n (β ⊕ β)) :
    Register B n ((α ⊕ β) ⊕ α ⊕ β) :=
  Register.reindex (Twin.shuffle ..) (Register.pair x y)

theorem braid_rel (x : Register B n (α ⊕ α)) (y : Register B n (β ⊕ β)) :
    braid x y =
      LimitState.relabel (fun _ => (Twin.binary ..).toEquiv) (x.pack y) :=
  (LimitState.relabel_trans (.addEquiv _) (.addEquiv _) _).symm

theorem paint_braid (x : Register B n (α ⊕ α)) (y : Register B n (β ⊕ β)) :
    paint p (braid x y) = braid (paint p x) (paint p y) := by
  rw [braid_rel, braid_rel]
  unfold paint
  rw [← RotationTree.applyObj_pack]
  exact p.applyObj_relabel _ _ _ (fun _ g a => Twin.binary_rotor g a.1 a.2) _

omit [StateSpace.Facts] in
theorem paintRaw_const (g : GaussianGL) (x : StateFamily B (fun i => ComplexDigits (n i) (α ⊕ α))) :
    paintRaw (.const g) x = StateFamily.run (fun i => rotorAct (n i) α g) x := by
  funext i
  rw [paintRaw_apply, RotationTree.const, RotationTree.run, BoundaryRotation.const_run]
  rfl

theorem paint_const (g : GaussianGL) (x : Register B n (α ⊕ α)) :
    paint (.const g) x =
      LimitState.relabel (fun i => rotorAct (n i) α g) x :=
  (paint_represents (.const g) x.represents).unique (x.represents.run (fun i => rotorAdd (n i) α g))
    (paintRaw_const ..)

/-- Phase rotation (Gaussian unit) of one tray. -/
def dye (u : GaussianIntˣ) (x : Register B n α) : Register B n α :=
  LimitState.relabel (fun _ => (ComplexDigits.slotPhase _ _ u).toEquiv) x

theorem dye_eq (u : GaussianIntˣ) (x : Register B n α) :
    dye u x = x ↔ LimitState.Map (fun i => ComplexDigits.slotG (n i) α u) x x :=
  ⟨fun h => (LimitState.le_relabel (.addEquiv _)).mp h.ge,
    fun h => LimitState.relabel_eq_of_length (.addEquiv _) h le_rfl⟩

theorem dye_imag (x : Register B n α) : dye imag x = x ↔ ImaginaryInvariant x := dye_eq ..

theorem dye_one (x : Register B n α) : dye 1 x = x := by
  exact (dye_eq ..).mpr ((LimitState.map_id_iff.mpr le_rfl).congr_eventually
    (.of_forall fun _ _ => (ComplexDigits.slotG_one _).symm))

theorem dye_neg_one (x : Register B n α) : dye (-1) x = x := by
  exact (dye_eq ..).mpr ((LimitState.map_neg_self x).congr_eventually
    (.of_forall fun _ _ => (ComplexDigits.slotPhase_neg_one _).symm))

theorem paint_phase (u v : GaussianIntˣ) (x y : Register B n α) :
    paint (.const (phase u v)) (Register.pair x y) = Register.pair (dye u x) (dye v y) := by
  rw [paint_const]
  simp_rw [← rotorAdd_toEquiv]
  unfold Register.pair dye
  rw [← LimitState.relabel_prod (.addEquiv _) (.addEquiv _),
    ← LimitState.relabel_trans (.addEquiv _) (.addEquiv (fun _ => rotorAdd _ _ _)),
    ← LimitState.relabel_trans (.prod (.addEquiv _) (.addEquiv _)) (.addEquiv _)]
  congr 1
  funext i
  ext z : 1
  exact (ComplexDigits.binary ..).eq_symm_apply.mpr (by
    change ComplexDigits.binary _ _ _ (rotorAct _ _ (phase u v) ((ComplexDigits.binary ..).symm z)) = _
    rw [binary_phase, AddEquiv.apply_symm_apply]
    rfl)

open Matrix in
theorem arrow_scalarG [DecidableEq α] (g : GaussianInt) (x y : Register B n α) :
    Register.Arrow (constGerm B.U (GaussianInt.toComplex g) • (1 : Matrix α α (UltraGerm B.U ℂ))) x y ↔
      LimitState.Map (fun i => ComplexDigits.slotG (n i) α g) y x := by
  let := Fintype.ofFinite α
  let z := (scalar α g).map GaussianInt.toComplex
  have e : matrixGerm B.U (fun _ => zᵀ) =
      constGerm B.U (GaussianInt.toComplex g) • (1 : Matrix α α (UltraGerm B.U ℂ)) := by
    rw [matrixGerm_const]
    ext i j
    by_cases h : i = j
    · subst j; simp [z, scalar_apply]
    · simp [z, scalar_apply, h]
  rw [← e, Register.arrow_flicker]
  congr! 3
  funext a
  simp only [transpose_transpose, z, ComplexDigits.round_Gaussian, ComplexDigits.actG_scalar_eq]

theorem imaginaryInvariant_iff [DecidableEq α] (x : Register B n α) :
    ImaginaryInvariant x ↔ Register.Arrow (constGerm B.U Complex.I • (1 : Matrix α α (UltraGerm B.U ℂ))) x x := by
  have e : GaussianInt.toComplex imag = Complex.I := by apply Complex.ext <;> simp [imag]
  rw [← e, arrow_scalarG]
  rfl

variable {M : DigitScale ι} {m : ι → ℕ}

theorem imaginaryInvariant_maxwell {x : Register M.toScaledFamily n α} (h : Register.Maxwell M x) :
    ImaginaryInvariant x := by
  classical
  exact (imaginaryInvariant_iff _).mpr (h _ (M.K.log.sub_const _))

theorem highBits_fixed (h : m ≤ n) {x : Register B n (α ⊕ α)} (hx : paint p x = x) :
    paint p (Register.highBits m x) = Register.highBits m x := by
  have hh := paint_highBits p h x
  rw [hx] at hh
  exact (LimitState.eq_of_length_le hh (length_paint ..).le).symm

theorem lowBits_fixed (h : m ≤ n) {x : Register B n (α ⊕ α)} (hx : paint p x = x) :
    paint p (Register.lowBits m x) = Register.lowBits m x := by
  have hh := paint_lowBits p h x
  rw [hx] at hh
  exact LimitState.eq_of_length_le hh (length_paint ..).ge

omit [StateSpace.Facts] in
theorem BoundedGaussianGL.const (M : DigitScale ι) (g : GaussianGL) : BoundedGaussianGL M (fun _ => g) :=
  ⟨LogScale.All.constGerm _, LogScale.All.constGerm _⟩

theorem eligible_fixed {seed : FullRegister M (Unit ⊕ Unit)} (h : m ≤ M.width)
    (hw : p.Limited (BoundedGaussianGL M)) (he : paint p seed = seed) :
    Eligible M m seed p where
  wide := hw
  full := by rw [he, ← LimitState.sq_rep]; simp [StateFamily.sq]
  high := by rw [highBits_fixed _ h he, ← LimitState.sq_rep]; simp [StateFamily.sq]

theorem charged_eligible (h : m ≤ M.width) {x y : FullRegister M Unit}
    (hx : ImaginaryInvariant x) (hy : ImaginaryInvariant y) :
    Charged (Eligible M m (Register.pair x y)) := by
  constructor
  · exact eligible_fixed _ h (RotationTree.limited_brush.mpr fun _ => BoundedGaussianGL.const ..)
      (by rw [paint_phase, (dye_imag _).mpr hx, (dye_imag _).mpr hy])
  · exact eligible_fixed _ h (RotationTree.limited_brush.mpr fun _ => BoundedGaussianGL.const ..)
      (by rw [paint_phase, dye_neg_one, dye_one])

end OAI.NumberTheory.Transcendence.Schanuel.Return

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.TailBounds
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth
open CAT
open scoped unitInterval

open Filter
open scoped Alphabet

variable {ι : Type*} {B : ScaledFamily ι} [∀ i, (B.arena i).Buffered] {X Y Q K : ι → Type}
    [StateSpace.Facts]
    [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
    [∀ i, AddCommGroup (Q i)] [∀ i, Alphabet (Q i)]
    [∀ i, AddCommGroup (K i)] [∀ i, Alphabet (K i)]
    {x y z w : LimitState B X}

def LimitState.UniformTail (x y : LimitState B X) : Prop :=
  x.rep.UniformTail y.rep

lemma StateFamily.Represents.finance_iff {a b : StateFamily B X} (ha : a.Represents x) (hb : b.Represents y) :
    UniformTail a b ↔ x.UniformTail y := by
  have h : a.UniformTail x.rep := finance_of_sq_zero (by rw [ha.sq_eq x.represents, LimitState.sq_self])
  have g : b.UniformTail y.rep := finance_of_sq_zero (by rw [hb.sq_eq y.represents, LimitState.sq_self])
  unfold LimitState.UniformTail
  exact ⟨fun f => h.symm.trans (f.trans g), fun f => h.trans (f.trans g.symm)⟩

namespace LimitState

lemma UniformTail.refl (x : LimitState B X) : UniformTail x x := StateFamily.UniformTail.refl _

lemma UniformTail.symm (h : UniformTail x y) : UniformTail y x :=
  StateFamily.UniformTail.symm h

lemma UniformTail.trans (h : UniformTail x y) (g : UniformTail y z) : UniformTail x z :=
  StateFamily.UniformTail.trans h g

lemma UniformTail.rep (h : UniformTail x y) : x.rep.UniformTail y.rep := h

lemma UniformTail.sq_finite (h : UniformTail x y) :
    ∃ C : ℝ, sq x y ≤ algebraMap ℝ _ C :=
  h.rep.sq_finite

lemma finance_of_sq_zero (h : sq x y = 0) : UniformTail x y :=
  StateFamily.finance_of_sq_zero h

lemma finance_of_approx (h : ∀ ε > (0 : ℝ), ∃ z w : LimitState B X,
    UniformTail z w ∧ sq z x ≤ algebraMap ℝ _ ε ∧ sq w y ≤ algebraMap ℝ _ ε) :
    UniformTail x y := by
  refine StateFamily.finance_of_approx fun ε hε => ?_
  obtain ⟨z,w,h'⟩ := h ε hε
  exact ⟨z.rep, w.rep, h'⟩

lemma finance_of_sqLim {a b : ℕ → LimitState B X} (ha : SqLim a x) (hb : SqLim b y)
    (h : ∀ n, UniformTail (a n) (b n)) : UniformTail x y := by
  refine finance_of_approx fun ε hε => ?_
  obtain ⟨n,hn⟩ := ((ha ε hε).and (hb ε hε)).exists
  exact ⟨_, _, h n, hn⟩

@[simp] lemma finance_pack_iff (x y : LimitState B X) (z w : LimitState B Y) :
    UniformTail (pack x z) (pack y w) ↔ UniformTail x y ∧ UniformTail z w :=
  ((x.represents.pack z.represents).finance_iff (y.represents.pack w.represents)).symm.trans
    (StateFamily.finance_pack_iff ..)

lemma UniformTail.pack (h : UniformTail x y) {z w : LimitState B Y} (g : UniformTail z w) :
    UniformTail (pack x z) (pack y w) :=
  (finance_pack_iff ..).mpr ⟨h,g⟩

@[simp] lemma finance_shift_iff (x y : LimitState B X) (s : ℝ) :
    UniformTail (shift x s) (shift y s) ↔ UniformTail x y :=
  ((x.represents.shift s).finance_iff (y.represents.shift s)).symm.trans
    (StateFamily.finance_shift_iff ..)

lemma UniformTail.shift (h : UniformTail x y) (s : ℝ) :
    UniformTail (shift x s) (shift y s) :=
  (finance_shift_iff ..).mpr h

lemma UniformTail.geo (h : UniformTail x z) (g : UniformTail y w) (t : I) :
    UniformTail (geo x y t) (geo z w t) :=
  ((x.represents.geo y.represents t).finance_iff (z.represents.geo w.represents t)).mp (h.rep.geo g.rep t)

lemma UniformTail.relabel (h : UniformTail x y) {e : ∀ i, X i ≃ Y i} (he : B.QuasiAdditiveEquiv e) :
    UniformTail (relabel e x) (relabel e y) :=
  (StateFamily.finance_of_sq_zero (x.represents.close_run he (LimitState.relabel e x).represents)).symm.trans
    ((h.rep.run e).trans
      (StateFamily.finance_of_sq_zero (y.represents.close_run he (LimitState.relabel e y).represents)))

lemma finance_relabel_iff {e : ∀ i, X i ≃ Y i} (he : B.QuasiAdditiveEquiv e) :
    UniformTail (relabel e x) (relabel e y) ↔ UniformTail x y := by
  refine ⟨fun h => ?_, fun h => h.relabel he⟩
  simpa only [relabel_symm_cancel he] using h.relabel he.symm

lemma UniformTail.gradeQuotient (h : UniformTail x y) {e : ∀ i, X i ≃ Q i × K i} (he : Tile e) :
    UniformTail (gradeQuotient e x) (gradeQuotient e y) :=
  ((x.represents.gradeQuotient he).finance_iff (y.represents.gradeQuotient he)).mp
    (h.rep.grade x.live_rep y.live_rep he).1

lemma UniformTail.gradeKernel (h : UniformTail x y) {e : ∀ i, X i ≃ Q i × K i} (he : Tile e) :
    UniformTail (gradeKernel e x) (gradeKernel e y) :=
  ((x.represents.gradeKernel he).finance_iff (y.represents.gradeKernel he)).mp
    (h.rep.grade x.live_rep y.live_rep he).2

variable {f : ∀ i, X i → Y i}

lemma UniformTail.graphQuotient (h : UniformTail x y) {z w : LimitState B Y} (g : UniformTail z w) (hf : B.QuasiAdditive f) :
    UniformTail (graphQuotient f x z) (graphQuotient f y w) := by
  rw [graphQuotient_def, graphQuotient_def]
  exact ((h.pack g).relabel hf.mix).gradeQuotient Tile.refl

lemma UniformTail.graphKernel (h : UniformTail x y) {z w : LimitState B Y} (g : UniformTail z w) (hf : B.QuasiAdditive f) :
    UniformTail (graphKernel f x z) (graphKernel f y w) := by
  rw [graphKernel_def, graphKernel_def]
  exact ((h.pack g).relabel hf.mix).gradeKernel Tile.refl

lemma UniformTail.forward (h : UniformTail x y) (hf : B.QuasiAdditive f) (u : ℝ) :
    UniformTail (forward f u x) (forward f u y) := by
  rw [forward_def, forward_def]
  exact h.graphQuotient (.refl _) hf

lemma UniformTail.back {z w : LimitState B Y} (g : UniformTail z w) (hf : B.QuasiAdditive f) (l : ℝ) :
    UniformTail (back f l z) (back f l w) := by
  rw [back_def, back_def]
  exact (UniformTail.refl _).graphKernel g hf

lemma UniformTail.inf (h : UniformTail x y) (g : UniformTail z w) :
    UniformTail (x ⊓ z) (y ⊓ w) := by
  rw [← gradeQuotient_diff, ← gradeQuotient_diff]
  exact (h.pack g).gradeQuotient Tile.diff

lemma UniformTail.sup (h : UniformTail x y) (g : UniformTail z w) :
    UniformTail (x ⊔ z) (y ⊔ w) := by
  rw [← gradeKernel_diff, ← gradeKernel_diff]
  exact (h.pack g).gradeKernel Tile.diff

lemma UniformTail.between_left (h : UniformTail x y) (hx : x ≤ z) (hy : z ≤ y) :
    UniformTail x z := by
  simpa only [inf_eq_left.mpr hx, inf_eq_right.mpr hy] using h.inf (.refl z)

lemma UniformTail.between_right (h : UniformTail x y) (hx : x ≤ z) (hy : z ≤ y) :
    UniformTail z y :=
  (h.between_left hx hy).symm.trans h

lemma finance_anchor_iff (b t : ℝ) :
    UniformTail (anchor B X b) (anchor B X t) ↔
      ∃ C : ℝ, sq (anchor B X b) (anchor B X t) ≤ algebraMap ℝ _ C := by
  rw [← (StateFamily.represents_anchor B X b).finance_iff (StateFamily.represents_anchor B X t),
    StateFamily.finance_anchor_iff,
    (StateFamily.represents_anchor B X b).sq_eq (StateFamily.represents_anchor B X t)]

lemma finance_of_mass (h : ∃ C : ℝ, B.mass X ≤ algebraMap ℝ _ C) (x y : LimitState B X) :
    UniformTail x y := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨b,t,hx,hy⟩ := exists_band_pair x y
  have f : UniformTail (anchor B X b) (anchor B X t) := by
    rw [finance_anchor_iff, sq_anchor]
    refine ⟨(b-t)^2 * C, ?_⟩
    rw [map_mul, map_pow, map_sub]
    exact mul_le_mul_of_nonneg_left hC (sq_nonneg _)
  exact (f.between_left hx.lower hx.upper).symm.trans (f.between_left hy.lower hy.upper)

end LimitState
end OAI.NumberTheory.Transcendence.Schanuel.Growth

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Return.Projection
section

/-!
# The return projection

Project onto simultaneous metric fixed points in a normal class. For a
pair of independent registers, the projection splits into two components.
The projection laws apply both at full width and on the high digits.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open Growth LimitState Register MovingFlags
open scoped Alphabet

variable {ι : Type}

/-- Script class using only wide leaf rotations. -/
def Modest (M : DigitScale ι) (s : RotationTree ι GaussianGL → Prop) : Prop :=
  ∀ p, s p → p.Limited (BoundedGaussianGL M)

variable [StateSpace.Facts]

section defs
variable {B : ScaledFamily ι} {n : ι → ℕ} {α : Type} [Finite α]
variable (s : RotationTree ι GaussianGL → Prop)

/-- Seat for a return projector. -/
structure Seat (r : Register B n (α ⊕ α)) : Prop where
  band : Band 0 1 r
  fast : MetricFixed s r

def press (r x : Register B n (α ⊕ α)) : Register B n (α ⊕ α) :=
  LimitState.project (fun p : {p // s p} => paint p.val) r x

def fit (r : Register B n (α ⊕ α)) (x y : Register B n α) : Register B n α × Register B n α := by
  classical
  exact if h : ∃ z : Register B n α × Register B n α, pair z.1 z.2 = press s r (pair x y)
    then h.choose else (x, y)

end defs

section
variable {B : ScaledFamily ι} {n : ι → ℕ} {α : Type} [Finite α]
variable (s : RotationTree ι GaussianGL → Prop)

/-- Actual (order) fixed point. -/
def Firm (x : Register B n (α ⊕ α)) : Prop :=
  ∀ p, s p → paint p x = x

theorem firm_anchor (t : ℝ) : Firm s (anchor B (fun i => ComplexDigits (n i) (α ⊕ α)) t) :=
  fun p _ => paint_anchor p t

theorem Firm.fast {s : RotationTree ι GaussianGL → Prop} {x : Register B n (α ⊕ α)} (hx : Firm s x) :
    MetricFixed s x := by
  intro p hp
  rw [hx p hp, ← LimitState.sq_rep]
  simp [StateFamily.sq]

theorem fast_anchor (t : ℝ) : MetricFixed s (anchor B (fun i => ComplexDigits (n i) (α ⊕ α)) t) :=
  (firm_anchor s t).fast

theorem seat_hot : Seat s (anchor B (fun i => ComplexDigits (n i) (α ⊕ α)) 1) :=
  ⟨⟨zero_le_one, anchor_mono zero_le_one, le_rfl⟩, fast_anchor _ _⟩

variable {s} {x y : Register B n (α ⊕ α)}

theorem Firm.shift (hx : Firm s x) (t : ℝ) : Firm s (x.shift t) := by
  intro p hp; rw [paint_shift, hx p hp]

theorem Firm.inf (hx : Firm s x) (hy : Firm s y) : Firm s (x ⊓ y) :=
  fun p hp => LimitState.eq_of_length_le
    (le_inf (((paint_mono p) inf_le_left).trans_eq (hx p hp))
      (((paint_mono p) inf_le_right).trans_eq (hy p hp))) (length_paint ..).ge

theorem Firm.sup (hx : Firm s x) (hy : Firm s y) : Firm s (x ⊔ y) :=
  fun p hp => (LimitState.eq_of_length_le
    (sup_le ((hx p hp).ge.trans ((paint_mono p) le_sup_left))
      ((hy p hp).ge.trans ((paint_mono p) le_sup_right))) (length_paint ..).le).symm

theorem Firm.lowBits {m : ι → ℕ} (hx : Firm s x) (h : m ≤ n) : Firm s (lowBits m x) :=
  fun p hp => lowBits_fixed p h (hx p hp)

theorem Firm.highBits {m : ι → ℕ} (hx : Firm s x) (h : m ≤ n) : Firm s (highBits m x) :=
  fun p hp => highBits_fixed p h (hx p hp)

end

theorem modest_eligible (M : DigitScale ι) (m : ι → ℕ) (seed : FullRegister M (Unit ⊕ Unit)) :
    Modest M (Eligible M m seed) :=
  fun _ h => h.wide

variable (M : DigitScale ι) (s : RotationTree ι GaussianGL → Prop)
variable (n : ι → ℕ) (α : Type) [Finite α]

/-- Return projector laws at any bus width. -/
structure ProjectionLaws : Prop where
  here_press {r x : (Register M.toScaledFamily n (α ⊕ α))} : Seat s r → Here r x → Here r (press s r x)
  fast_press {r x : (Register M.toScaledFamily n (α ⊕ α))} : Seat s r → Here r x → MetricFixed s (press s r x)
  press_fast {r x : (Register M.toScaledFamily n (α ⊕ α))} : Seat s r → Here r x → MetricFixed s x → press s r x = x
  D_press {r x y : (Register M.toScaledFamily n (α ⊕ α))} : Seat s r → Here r x → Here r y →
    D (press s r x) (press s r y) ≤ D x y

  /-- Any closed, convex, jointly invariant relation is stable under projection. -/
  press_rel {r x y : (Register M.toScaledFamily n (α ⊕ α))} (R : (Register M.toScaledFamily n (α ⊕ α)) → (Register M.toScaledFamily n (α ⊕ α)) → Prop)
    (hr : Seat s r) (hx : Here r x) (hy : Here r y)
    (hlim : ∀ {u v a b}, (∀ k : ℕ, R (u k) (v k)) → SqLim u a → SqLim v b → R a b)
    (hgeo : ∀ {a b c d}, R a b → R c d → ∀ t, R (geo a c t) (geo b d t))
    (hpaint : ∀ p, s p → ∀ {a b}, R a b → R (paint p a) (paint p b)) :
    R x y → R (press s r x) (press s r y)

  /-- High-bit kernel comparison. -/
  highBits_press {r x : (Register M.toScaledFamily n (α ⊕ α))} {m : ι → ℕ} {r' : Register M.toScaledFamily m (α ⊕ α)}
    (h : m ≤ n) (hr : Seat s r) (hr' : Seat s r')
    (hn : Normal r' (highBits m r)) (hx : Here r x) :
    highBits m (press s r x) ≤ press s r' (highBits m x)

  /-- In the hot normal class, metric-fixed implies actually fixed. -/
  firm_hot {x : (Register M.toScaledFamily n (α ⊕ α))} : Here (anchor _ _ 1) x → MetricFixed s x → Firm s x

  /-- High-bit restriction is fast if already fast below it. -/
  firm_highBits {x : (Register M.toScaledFamily n (α ⊕ α))} {m : ι → ℕ} {z : Register M.toScaledFamily m (α ⊕ α)}
    (h : m ≤ n) (hx : MetricFixed s x) (hz : MetricFixed s z)
    (hn : Here (anchor _ _ 1) z) (hb : Band 0 1 x)
    (hle : z ≤ highBits m x) : Firm s (highBits m x)

  /-- The projection splits in a class based at a product. -/
  pair_fit {r : (Register M.toScaledFamily n (α ⊕ α))} {x y : (Register M.toScaledFamily n α)} (hs : Charged s) (hr : Seat s r)
    (he : ∃ a b : (Register M.toScaledFamily n α), pair a b = r) (hx : Here r (pair x y)) :
    pair (fit s r x y).1 (fit s r x y).2 = press s r (pair x y)

  fast_reindex {β : Type} [Finite β] {x : (Register M.toScaledFamily n (α ⊕ α))} (hx : MetricFixed s x) (e : α ≃ β) :
    MetricFixed s (reindex (e.sumCongr e) x)

  fast_braid {β : Type} [Finite β] {x : (Register M.toScaledFamily n (α ⊕ α))} {y : Register M.toScaledFamily n (β ⊕ β)}
    (hx : MetricFixed s x) (hy : MetricFixed s y) : MetricFixed s (braid x y)

  /-- Pairwise-horizontal product. -/
  fast_pair {β : Type} [Finite β] {x x' : (Register M.toScaledFamily n α)} {y y' : Register M.toScaledFamily n β}
    (hx : MetricFixed s (pair x x')) (hy : MetricFixed s (pair y y')) :
    MetricFixed s (pair (pair x y) (pair x' y'))

/-- Further laws for full-width plates. -/
structure Stage (α : Type) [Fintype α] [DecidableEq α] : Prop where
  /-- Horizontal small GL (same in both dimer components). -/
  fast_push {x y : FullRegister M α} {g h : Matrix α α (UltraGerm M.U ℂ)} :
    Modest M s → M.SmallGL g h →
    FullRegister.Padded x → FullRegister.Padded y → MetricFixed s (pair x y) →
      MetricFixed s (pair (push g x) (push g y))

  /-- Horizontal wide GL. -/
  fast_turn {x y : FullRegister M α} {g h : Matrix α α (UltraGerm M.U ℂ)} :
    Modest M s → M.WideGL g h →
    FullRegister.Padded x → FullRegister.Padded y → MetricFixed s (pair x y) →
      MetricFixed s (pair (FullRegister.turn g x) (FullRegister.turn g y))

/-- Assembly node for the return projector. -/
class Facts : Prop where
  projectionLaws [StateSpace.Facts] {ι : Type} (M : DigitScale ι) {s n α} [Finite α] : ProjectionLaws M s n α
  stage [StateSpace.Facts] {ι : Type} (M : DigitScale ι) {s α} [Fintype α] [DecidableEq α] : Stage M s α

export Facts (projectionLaws stage)

variable [Facts]
variable {s n α}

/-- Projector form of relation preservation, for a single predicate. -/
theorem press_prop (P : (Register M.toScaledFamily n (α ⊕ α)) → Prop) {r x : (Register M.toScaledFamily n (α ⊕ α))}
    (hr : Seat s r) (hx : Here r x)
    (hlim : ∀ {u a}, (∀ k : ℕ, P (u k)) → SqLim u a → P a)
    (hgeo : ∀ {a b}, P a → P b → ∀ t, P (geo a b t))
    (hpaint : ∀ p, s p → ∀ {a}, P a → P (paint p a)) :
    P x → P (press s r x) :=
  (projectionLaws M).press_rel (fun x _ => P x) hr hx hx (fun h hx _ => hlim h hx)
    (fun hx hy => hgeo hx hy) (fun p hp => fun hx => hpaint p hp hx)

theorem press_eq_iff {r x : (Register M.toScaledFamily n (α ⊕ α))} (hr : Seat s r) (hx : Here r x) :
    press s r x = x ↔ MetricFixed s x :=
  ⟨fun h => h ▸ (projectionLaws M).fast_press hr hx,
    (projectionLaws M).press_fast hr hx⟩

theorem press_mono {r x y : (Register M.toScaledFamily n (α ⊕ α))} (hr : Seat s r) (hx : Here r x)
    (hy : Here r y) (h : x ≤ y) :
    press s r x ≤ press s r y :=
  LimitState.le_def.mpr (le_antisymm (((projectionLaws M).D_press hr hx hy).trans_eq (LimitState.le_def.mp h))
    (LimitState.D_nonneg ..))

theorem press_idem {r x : (Register M.toScaledFamily n (α ⊕ α))} (hr : Seat s r) (hx : Here r x) :
    press s r (press s r x) = press s r x :=
  (projectionLaws M).press_fast hr ((projectionLaws M).here_press hr hx) ((projectionLaws M).fast_press hr hx)

end OAI.NumberTheory.Transcendence.Schanuel.Return

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Return.Cost
section

/-!
# Compatibility: the return projector and finance

`finance_press`: tail control survives projection onto joint return invariants.
-/

section

namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open Growth LimitState CAT
open scoped Alphabet

variable {ι α : Type} [Finite α] {n : ι → ℕ}
variable {B : ScaledFamily ι} [∀ i, (B.arena i).Buffered]

theorem finance_paintRaw (p : RotationTree ι GaussianGL)
    {x y : StateFamily B (fun i => ComplexDigits (n i) (α ⊕ α))} (h : StateFamily.UniformTail x y) :
    StateFamily.UniformTail (paintRaw p x) (paintRaw p y) := by
  refine h.of_le (.of_forall fun i s => ?_)
  rw [paintRaw_apply, paintRaw_apply]
  apply p.tailNorm_run_le
  intro _ _ _
  simp

variable [StateSpace.Facts]

theorem finance_paint (p : RotationTree ι GaussianGL)
    {x y : Register B n (α ⊕ α)} (h : UniformTail x y) :
    UniformTail (paint p x) (paint p y) :=
  ((paint_represents p x.represents).finance_iff (paint_represents p y.represents)).mp
    (finance_paintRaw p h.rep)

variable [Facts]
variable (M : DigitScale ι) [∀ i, (M.arena i).Buffered]
variable {s : RotationTree ι GaussianGL → Prop}
variable {r x y : Register M.toScaledFamily n (α ⊕ α)}

theorem finance_press (hr : Seat s r) (hx : Here r x) (hy : Here r y) :
    UniformTail x y → UniformTail (press s r x) (press s r y) :=
  (projectionLaws M).press_rel UniformTail hr hx hy (fun h ha hb => finance_of_sqLim ha hb h)
    UniformTail.geo (fun p _ => finance_paint p)

theorem finance_hot_press (hx : Here (anchor _ _ 1) x)
    (h : UniformTail (anchor _ _ 1) x) :
    UniformTail (anchor _ _ 1) (press s (anchor _ _ 1) x) := by
  have hr : Seat s (anchor M.toScaledFamily (fun i => ComplexDigits (n i) (α ⊕ α)) 1) := seat_hot s
  -- The anchor is itself fixed, so we can apply joint invariance.
  have hh : Here (anchor M.toScaledFamily (fun i => ComplexDigits (n i) (α ⊕ α)) 1) (anchor _ _ 1) :=
    ⟨hr.band, .refl _⟩
  simpa only [(projectionLaws M).press_fast hr hh hr.fast] using finance_press M hr hh hx h

end OAI.NumberTheory.Transcendence.Schanuel.Return

end
end
