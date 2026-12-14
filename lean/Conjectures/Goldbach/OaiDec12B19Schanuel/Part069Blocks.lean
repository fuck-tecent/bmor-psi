import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.MetricSpace.Gluing
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part019Siegel
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part021ThetaNorm
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part039Decoding
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part060FourthMoment
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part064Shear

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

private lemma invProdEq69 {G : Type*} [Group G] (x y : G) : (x*y)⁻¹ = y⁻¹*x⁻¹ := mul_inv_rev _ _

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Deck
section

/-!
# Deck group for modular lambda

The upper left entry is congruent to one modulo four, fixing the sign of
the matrix. The covering property leaves the labeling of the cusps open.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
open scoped MatrixGroups
open CongruenceSubgroup UpperHalfPlane

private lemma even_product {a b : ℤ} (ha : (a : ZMod 2) = 0) (hb : (b : ZMod 2) = 0) :
    (a : ZMod 4) * b = 0 := by
  rw [← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb
  exact mul_dvd_mul ha hb

private lemma entry11 {g : SL(2, ℤ)} (hg : g ∈ Γ(2)) (h : (g 0 0 : ZMod 4) = 1) :
    (g 1 1 : ZMod 4) = 1 := by
  rcases Gamma_mem.mp hg with ⟨_, h1, h2, _⟩
  have := congrArg (fun z : ℤ => (z : ZMod 4)) g.property
  rwa [Matrix.det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_mul, even_product h1 h2,
    sub_zero, Int.cast_one, h, one_mul] at this

def Deck : Subgroup SL(2, ℤ) where
  carrier := {g | g ∈ Γ(2) ∧ (g 0 0 : ZMod 4) = 1}
  one_mem' := by simp
  mul_mem' {f g} hf hg := by
    refine ⟨Γ(2).mul_mem hf.1 hg.1, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Int.cast_add, Int.cast_mul, Int.cast_mul,
      even_product (Gamma_mem.mp hf.1).2.1 (Gamma_mem.mp hg.1).2.2.1, add_zero,
      hf.2, hg.2, one_mul]
  inv_mem' {g} hg := by
    refine ⟨Γ(2).inv_mem hg.1, ?_⟩
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact entry11 hg.1 hg.2

lemma mem_deck (g : SL(2, ℤ)) :
    g ∈ Deck ↔ g ∈ Γ(2) ∧ (g 0 0 : ZMod 4) = 1 := .rfl

lemma deck_entry11 {g : SL(2, ℤ)} (h : g ∈ Deck) : (g 1 1 : ZMod 4) = 1 :=
  entry11 h.1 h.2

instance : Deck.FiniteIndex :=
  Subgroup.finiteIndex_of_le (H := Γ(2) ⊓ Γ(4)) fun _g hg => ⟨hg.1, (Gamma_mem.mp hg.2).1⟩

def M : Deck :=
  ⟨ModularGroup.T ^ (2 : ℤ), ModularGroup_T_pow_mem_Gamma 2 2 (dvd_refl _), by
    rw [ModularGroup.coe_T_zpow]; simp⟩

lemma coe_M_smul (τ : ℍ) : ((M • τ : ℍ) : ℂ) = τ + 2 := by
  change ((ModularGroup.T ^ (2 : ℤ) • τ : ℍ) : ℂ) = _
  rw [modular_T_zpow_smul]; simp [add_comm]

abbrev CompactRegion := { τ : ℍ // ‖(τ : ℂ)‖ ≤ 4 ∧ 3/4 ≤ τ.im }

def high (z : ℂ) : ℝ := max ‖z‖ (max ‖z‖⁻¹ ‖z - 1‖⁻¹)

structure Lambda (l : ℍ → ℂ) : Prop where
  hol : DifferentiableOn ℂ (l ∘ ofComplex) {z | 0 < z.im}
  ne_zero (τ : ℍ) : l τ ≠ 0
  ne_one (τ : ℍ) : l τ ≠ 1
  surj (z : ℂ) : z ≠ 0 → z ≠ 1 → ∃ τ, l τ = z
  fiber (τ υ : ℍ) : l τ = l υ ↔ ∃ g : Deck, g • τ = υ
  cusp (g : SL(2, ℤ)) : ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ, ∀ τ : ℍ,
    1/2 ≤ τ.im → a * τ.im ≤ Real.log (high (l (g • τ))) + C
  free (g : Deck) (τ : ℍ) : g • τ = τ → g = 1
  der_ne (τ : ℍ) : deriv (l ∘ ofComplex) (τ : ℂ) ≠ 0
  qcov (S : Set ℂ) (hS : ∀ z, z ∈ S ↔ z ≠ 0 ∧ z ≠ 1) :
    IsQuotientCoveringMap
      (fun τ => (⟨l τ, (hS _).mpr ⟨ne_zero _, ne_one _⟩⟩ : S)) Deck

def ExistsLambda : Prop := ∃ l, Lambda l

lemma Lambda.invar {l : ℍ → ℂ} (h : Lambda l) (g : Deck) (τ : ℍ) : l (g • τ) = l τ :=
  ((h.fiber _ _).mpr ⟨g, rfl⟩).symm

lemma Lambda.continuous {l : ℍ → ℂ} (h : Lambda l) : Continuous l := by
  have : Continuous ((l ∘ ofComplex) ∘ UpperHalfPlane.coe) :=
    h.hol.continuousOn.comp_continuous continuous_coe fun τ => τ.im_pos
  simpa [Function.comp_def] using this

lemma isCompact_region :
    IsCompact {τ : ℍ | ‖(τ : ℂ)‖ ≤ 4 ∧ 3/4 ≤ τ.im} := by
  rw [isEmbedding_coe.isCompact_iff]
  convert! (isCompact_closedBall (0 : ℂ) 4).inter_right
    (isClosed_le (f := fun _ => (3/4 : ℝ)) continuous_const Complex.continuous_im)
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Metric.mem_closedBall,
    dist_zero_right]
  constructor
  · rintro ⟨τ, h, rfl⟩; exact h
  · exact fun h => ⟨⟨z, lt_of_lt_of_le (by norm_num) h.2⟩, h, rfl⟩

instance : CompactSpace CompactRegion := isCompact_iff_compactSpace.mp isCompact_region

def regionI : CompactRegion := ⟨I, by norm_num, by norm_num⟩

def regionTranslate : CompactRegion := ⟨M • I, by
  rw [coe_M_smul]
  exact le_trans (norm_add_le ..) (by norm_num), by
  change 3/4 ≤ Complex.im _
  rw [coe_M_smul]; norm_num⟩

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Return.Rotation
section

/-!
# Disk rotations

A rotation on each boundary arc is interpolated along geodesics with the
identity using a continuous cutoff. The center of the resulting disk
defines an operation on the space. Composition and pointwise chords
generate trees of such operations. We give criteria for the operations
to preserve relations.
-/

section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open CAT Filter
open scoped unitInterval Topology

/-- W-disk operation data with finite-valued rotations, continuously cut off. -/
structure BoundaryRotation (Γ : Type*) where
  a : C(Circle, I)
  g : Circle → Γ
  finite : (Set.range g).Finite
  locally : ∀ z, a z ≠ 0 → ∀ᶠ w in 𝓝 z, g w = g z

variable {Γ : Type*} {X : Type*} [MetricSpace X] [Space X]
variable {Y : Type*} [MetricSpace Y] [Space Y]

namespace BoundaryRotation

def const (γ : Γ) : BoundaryRotation Γ where
  a := ContinuousMap.const _ 1
  g _ := γ
  finite := (Set.finite_singleton γ).subset (by rintro _ ⟨_, rfl⟩; rfl)
  locally _ _ := Eventually.of_forall fun _ => rfl

/-- Continuous boundary values on which the brush takes W center. -/
def boundary (b : BoundaryRotation Γ) (act : Γ → X → X) (x : X) : C(Circle, X) where
  toFun z := chord x (act (b.g z) x) (b.a z)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : b.a z = 0
    · rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
      simp only [hz, chord_zero, dist_chord_left]
      obtain ⟨C, hC⟩ := (b.finite.image fun g => dist x (act g x)).bddAbove
      have h := ((continuous_subtype_val.comp b.a.continuous).mul_const C).tendsto z
      simp only [Function.comp_apply, hz, show (↑(0:I) : ℝ) = 0 from rfl, zero_mul] at h
      exact squeeze_zero
        (fun w => mul_nonneg (b.a w).2.1 dist_nonneg)
        (fun w => mul_le_mul_of_nonneg_left
          (hC ⟨b.g w, ⟨w, rfl⟩, rfl⟩) (b.a w).2.1) h
    · have h : Continuous fun w => chord x (act (b.g z) x) (b.a w) :=
        continuous_chord continuous_const continuous_const b.a.continuous
      refine h.continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [b.locally z hz] with w hw
      simp only [hw]

@[simp]
lemma boundary_apply (b : BoundaryRotation Γ) (act : Γ → X → X) (x : X) (z : Circle) :
    boundary b act x z = chord x (act (b.g z) x) (b.a z) := rfl

variable [WSpace X]

def run (b : BoundaryRotation Γ) (act : Γ → X → X) (x : X) : X :=
  wCenter (boundary b act x)

@[simp] lemma const_run (γ : Γ) (act : Γ → X → X) (x : X) :
    (const γ).run act x = act γ x := by
  rw [run, show (const γ).boundary act x = ContinuousMap.const _ (act γ x) from ?_, wCenter_const]
  exact ContinuousMap.ext fun _ => chord_one x _

end BoundaryRotation

/-- A script of brush operations indexed by `ι`, of uniform finite
shape. Chords may be taken at varying times. -/
inductive RotationTree (ι Γ : Type*)
| brush (b : ι → BoundaryRotation Γ)
| comp (p q : RotationTree ι Γ)
| mix (p q : RotationTree ι Γ) (t : ι → I)

variable {ι : Type*}
variable [WSpace X] [WSpace Y]

namespace RotationTree

/-- Perform the script at a given index. -/
def run : RotationTree ι Γ → ι → (Γ → X → X) → X → X
  | .brush b, i, act, x => (b i).run act x
  | .comp p q, i, act, x => p.run i act (q.run i act x)
  | .mix p q t, i, act, x => chord (p.run i act x) (q.run i act x) (t i)

@[simp] lemma brush_run (b : ι → BoundaryRotation Γ) (i : ι) (act : Γ → X → X) (x : X) :
    (brush b).run i act x = (b i).run act x := by rw [run]

@[simp] lemma comp_run (p q : RotationTree ι Γ) (i : ι) (act : Γ → X → X) (x : X) :
    (p.comp q).run i act x = p.run i act (q.run i act x) := by rw [run]

@[simp] lemma mix_run (p q : RotationTree ι Γ) (t : ι → I) (i : ι) (act : Γ → X → X) (x : X) :
    (p.mix q t).run i act x = chord (p.run i act x) (q.run i act x) (t i) := by rw [run]

/-- A relation across two W-spaces, if compatible with the operations,
is preserved under a joint run. -/
lemma run_rel {actX : Γ → X → X} {actY : Γ → Y → Y} {R : X → Y → Prop}
    (hr : ∀ γ {x y}, R x y → R (actX γ x) (actY γ y))
    (hc : ∀ t {x y x' y'}, R x y → R x' y' → R (chord x x' t) (chord y y' t))
    (hw : ∀ {u v}, (∀ z, R (u z) (v z)) → R (wCenter u) (wCenter v))
    (p : RotationTree ι Γ) (i : ι) {x y} (h : R x y) :
    R (p.run i actX x) (p.run i actY y) := by
  induction p generalizing x y with
  | brush b =>
    rw [brush_run, brush_run, BoundaryRotation.run, BoundaryRotation.run]
    refine hw fun z => ?_
    rw [BoundaryRotation.boundary_apply, BoundaryRotation.boundary_apply]
    exact hc _ h (hr _ h)
  | comp p q hp hq =>
    rw [comp_run, comp_run]
    exact hp (hq h)
  | mix p q t hp hq =>
    rw [mix_run, mix_run]
    exact hc _ (hp h) (hq h)

lemma run_prop {actX : Γ → X → X} {P : X → Prop}
    (hr : ∀ γ {x}, P x → P (actX γ x))
    (hc : ∀ t {x x'}, P x → P x' → P (chord x x' t))
    (hw : ∀ {u}, (∀ z, P (u z)) → P (wCenter u))
    (p : RotationTree ι Γ) (i : ι) {x} (h : P x) :
    P (p.run i actX x) := by
  exact run_rel (actX := actX) (actY := actX) (R := fun x _ => P x)
    (fun γ => hr γ) (fun t => hc t) (fun h => hw h) p i (x := x) (y := x) h

variable {Z : Type*} [MetricSpace Z] [Space Z] [WSpace Z]

lemma run_rel₃ {actX : Γ → X → X} {actY : Γ → Y → Y} {actZ : Γ → Z → Z}
    {R : X → Y → Z → Prop}
    (hr : ∀ γ {x y z}, R x y z → R (actX γ x) (actY γ y) (actZ γ z))
    (hc : ∀ t {x y z x' y' z'}, R x y z → R x' y' z' →
      R (chord x x' t) (chord y y' t) (chord z z' t))
    (hw : ∀ {u v w}, (∀ z, R (u z) (v z) (w z)) → R (wCenter u) (wCenter v) (wCenter w))
    (p : RotationTree ι Γ) (i : ι) {x y z} (h : R x y z) :
    R (p.run i actX x) (p.run i actY y) (p.run i actZ z) := by
  induction p generalizing x y z with
  | brush b =>
    rw [brush_run, brush_run, brush_run, BoundaryRotation.run, BoundaryRotation.run, BoundaryRotation.run]
    refine hw fun w => ?_
    rw [BoundaryRotation.boundary_apply, BoundaryRotation.boundary_apply, BoundaryRotation.boundary_apply]
    exact hc _ h (hr _ h)
  | comp p q hp hq =>
    rw [comp_run, comp_run, comp_run]
    exact hp (hq h)
  | mix p q t hp hq =>
    rw [mix_run, mix_run, mix_run]
    exact hc _ (hp h) (hq h)

lemma dist_run_le (p : RotationTree ι Γ) (i : ι) {act : Γ → X → X}
    (h : ∀ γ, Isometry (act γ)) (x y : X) :
    dist (p.run i act x) (p.run i act y) ≤ dist x y := by
  refine run_rel (R := fun a b => dist a b ≤ dist x y) ?_ ?_ ?_ p i le_rfl
  · intro γ a b hab
    exact ((h γ).dist_eq a b).le.trans hab
  · intro t a b c d hab hcd
    refine (dist_chord_le _ _ _ _ _).trans ?_
    refine (add_le_add
      (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr t.2.2))
      (mul_le_mul_of_nonneg_left hcd t.2.1)).trans ?_
    rw [← add_mul, sub_add_cancel, one_mul]
  · intro u v huv
    have hh := lipschitz_wCenter.dist_le_mul u v
    simp only [NNReal.coe_one, one_mul] at hh
    exact hh.trans ((ContinuousMap.dist_le dist_nonneg).mpr huv)

/-- Every simultaneous choice of rotations occurring at a brush leaf
lies in the admissible growth class `ok`. -/
def Limited (ok : (ι → Γ) → Prop) : RotationTree ι Γ → Prop
  | .brush b => ∀ z : ι → Circle, ok (fun i => (b i).g (z i))
  | .comp p q => Limited ok p ∧ Limited ok q
  | .mix p q _ => Limited ok p ∧ Limited ok q

variable {ok : (ι → Γ) → Prop}

@[simp] lemma limited_brush {b} :
    Limited ok (brush b) ↔ ∀ z : ι → Circle, ok (fun i => (b i).g (z i)) := by
  rw [Limited]

@[simp] lemma limited_comp {p q} :
    Limited ok (comp p q) ↔ Limited ok p ∧ Limited ok q := by rw [Limited]

@[simp] lemma limited_mix {p q t} :
    Limited ok (mix p q t) ↔ Limited ok p ∧ Limited ok q := by rw [Limited]

variable {F G : ι → Type*}
  [∀ i, MetricSpace (F i)] [∀ i, Space (F i)] [∀ i, WSpace (F i)]
  [∀ i, MetricSpace (G i)] [∀ i, Space (G i)] [∀ i, WSpace (G i)]

def runs (p : RotationTree ι Γ) (act : ∀ i, Γ → F i → F i)
    (x : ∀ i, F i) (i : ι) : F i :=
  p.run i (act i) (x i)

lemma runs_rel {act : ∀ i, Γ → F i → F i} {act' : ∀ i, Γ → G i → G i}
    {R : (∀ i, F i) → (∀ i, G i) → Prop}
    (hr : ∀ γ, ok γ → ∀ {x y}, R x y →
      R (fun i => act i (γ i) (x i)) (fun i => act' i (γ i) (y i)))
    (hc : ∀ (t : ι → I) {x y x' y'}, R x y → R x' y' →
      R (fun i => chord (x i) (x' i) (t i)) (fun i => chord (y i) (y' i) (t i)))
    (hw : ∀ {u : ∀ i, C(Circle, F i)} {v : ∀ i, C(Circle, G i)},
      (∀ z : ι → Circle, R (fun i => u i (z i)) (fun i => v i (z i))) →
      R (fun i => wCenter (u i)) (fun i => wCenter (v i)))
    {p : RotationTree ι Γ} (hp : Limited ok p) {x y} (h : R x y) :
    R (p.runs act x) (p.runs act' y) := by
  induction p generalizing x y with
  | brush b =>
    rw [limited_brush] at hp
    unfold runs
    simp only [brush_run, BoundaryRotation.run]
    refine hw fun z => ?_
    simp only [BoundaryRotation.boundary_apply]
    exact hc _ h (hr _ (hp z) h)
  | comp p q ihp ihq =>
    rw [limited_comp] at hp
    unfold runs
    simp only [comp_run]
    exact ihp hp.1 (ihq hp.2 h)
  | mix p q t ihp ihq =>
    rw [limited_mix] at hp
    unfold runs
    simp only [mix_run]
    exact hc t (ihp hp.1 h) (ihq hp.2 h)

lemma runs_prop {act : ∀ i, Γ → F i → F i}
    {P : (∀ i, F i) → Prop}
    (hr : ∀ γ, ok γ → ∀ {x}, P x → P (fun i => act i (γ i) (x i)))
    (hc : ∀ (t : ι → I) {x x'}, P x → P x' → P (fun i => chord (x i) (x' i) (t i)))
    (hw : ∀ {u : ∀ i, C(Circle, F i)},
      (∀ z : ι → Circle, P (fun i => u i (z i))) →
      P (fun i => wCenter (u i)))
    {p : RotationTree ι Γ} (hp : Limited ok p) {x} (h : P x) :
    P (p.runs act x) := by
  exact runs_rel (act := act) (act' := act) (R := fun x _ => P x)
    (fun γ h _ _ => hr γ h)
    (fun t _ _ _ _ => hc t)
    (fun h => hw h)
    hp (x := x) (y := x) h

end RotationTree

end OAI.NumberTheory.Transcendence.Schanuel.Return

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.CAT.Glue
section

/-! # Inter-space W distance over a link

Suppose two CAT W spaces X,Y contain isometric copies of a nonempty
CAT space Z, coherently for W centers (given loops related via a
loop in Z, the pair of centers again comes from Z).
The glue distance between X,Y respects center contraction:
the glue distance between two centers is at most the mean glue
distance. Used when Z comes from a mask.

For the proof we also give a simple continuous selection lemma for
open-geoconvex constraints. -/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT.Glue
open Metric MeasureTheory Filter
open scoped Topology unitInterval

theorem continuous_choice {B Z : Type*}
    [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [MetricSpace Z] [Space Z] [Nonempty Z]
    (U : B → Set Z) (hn : ∀ b, (U b).Nonempty)
    (hg : ∀ b, Geoconvex (U b)) (ho : ∀ z, IsOpen {b | z ∈ U b}) :
    ∃ f : C(B,Z), ∀ b, f b ∈ U b := by
  let upgrade (s : Set B) := ∀ f : C(B,Z), ∃ g : C(B,Z),
    ∀ b, b ∈ s ∨ f b ∈ U b → g b ∈ U b
  suffices h : upgrade Set.univ by
    obtain ⟨f,hf⟩ := h (ContinuousMap.const _ (Classical.ofNonempty : Z))
    exact ⟨f, fun b => hf b (.inl trivial)⟩
  refine isCompact_univ.induction_on (p := upgrade) ?_ ?_ ?_ ?_
  · exact fun f => ⟨f, fun _ h => h.resolve_left id⟩
  · intro s t h ht f
    obtain ⟨g,hg⟩ := ht f
    exact ⟨g,fun b hb => hg b (hb.imp_left fun hb => h hb)⟩
  · intro s t hs ht f
    obtain ⟨g,hg⟩ := hs f
    obtain ⟨k,hk⟩ := ht g
    refine ⟨k, fun b hb => hk b ?_⟩
    rcases hb with (h|h)|h
    · exact .inr (hg b (.inl h))
    · exact .inl h
    · exact .inr (hg b (.inr h))
  · intro b _
    obtain ⟨z,hz⟩ := hn b
    obtain ⟨k,hk,ck,sk⟩ := exists_mem_nhds_isClosed_subset ((ho z).mem_nhds hz)
    obtain ⟨u,hu,hu',bd⟩ := exists_continuous_zero_one_of_isClosed
      (ho z).isClosed_compl ck (Set.disjoint_left.mpr (fun _ ha hb => ha (sk hb)))
    let t (b : B) : I := ⟨u b,bd b⟩
    have tc : Continuous t := u.continuous.subtype_mk _
    refine ⟨k,by simpa using hk, fun f =>
      ⟨⟨_,continuous_chord f.continuous (continuous_const (y := z)) tc⟩,fun c hc => ?_⟩⟩
    change chord (f c) z (t c) ∈ U c
    rcases hc with h | h
    · rw [show t c = 1 from Subtype.ext (hu' h),chord_one]
      exact sk h
    · by_cases hz : z ∈ U c
      · exact hg c h hz _
      · rw [show t c = 0 from Subtype.ext (hu hz),chord_zero]
        exact h

variable {X Y Z : Type*}
  [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  [Nonempty Z] {f : Z → X} {g : Z → Y} (hf : Isometry f) (hg : Isometry g)

def jump (x : X) (y : Y) : ℝ := dist (toGlueL hf hg x) (toGlueR hf hg y)

private def cost (f : Z → X) (g : Z → Y) (x : X) (y : Y) (z : Z) :=
  dist x (f z) + dist y (g z)

private lemma jump_eq (x : X) (y : Y) :
    jump hf hg x y = ⨅ z, cost f g x y z := by
  change glueDist f g 0 (.inl x) (.inr y) = _
  simp [glueDist,cost]

lemma continuous_jump : Continuous (Function.uncurry (jump hf hg)) :=
  ((toGlueL_isometry hf hg).continuous.comp continuous_fst).dist
    ((toGlueR_isometry hf hg).continuous.comp continuous_snd)

private lemma jump_le (x : X) (y : Y) (z : Z) :
    jump hf hg x y ≤ cost f g x y z := by
  rw [jump_eq]
  exact ciInf_le ⟨0,Set.forall_mem_range.mpr fun _ => by unfold cost; positivity⟩ z

lemma jump_right (x : X) (z : Z) : jump hf hg x (g z) = dist x (f z) := by
  rw [jump, ← (show toGlueL hf hg (f z) = toGlueR hf hg (g z)
    from congrFun (toGlue_commute hf hg) z), (toGlueL_isometry hf hg).dist_eq]

private lemma approxJump (x : X) (y : Y) {ε : ℝ} (he : 0 < ε) :
    ∃ z, cost f g x y z < jump hf hg x y + ε := by
  rw [jump_eq]
  exact exists_lt_of_ciInf_lt (lt_add_of_pos_right _ he)

include hf hg
variable [Space X] [Space Y] [Space Z]

omit [Nonempty Z] in
private lemma cost_chord (x x' : X) (y y' : Y) (z z' : Z) (t : I) :
    cost f g (chord x x' t) (chord y y' t) (chord z z' t) ≤
      (1 - (t : ℝ)) * cost f g x y z + t * cost f g x' y' z' := by
  unfold cost
  rw [hf.map_chord,hg.map_chord]
  linear_combination dist_chord_le x x' (f z) (f z') t +
    dist_chord_le y y' (g z) (g z') t

lemma jump_chord (x x' : X) (y y' : Y) (t : I) :
    jump hf hg (chord x x' t) (chord y y' t) ≤
      (1 - (t : ℝ)) * jump hf hg x y + t * jump hf hg x' y' := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨z,hz⟩ := approxJump hf hg x y he
  obtain ⟨z',hz'⟩ := approxJump hf hg x' y' he
  apply ((jump_le hf hg _ _ _).trans (cost_chord hf hg x x' y y' z z' t)).trans
  have h₀ := t.property.1
  have h₁ := sub_nonneg.mpr t.property.2
  linear_combination (1 - (t : ℝ)) * hz.le + (t : ℝ) * hz'.le

variable [WSpace X] [WSpace Y]

theorem jump_center
    (wc : ∀ w : C(Circle,Z), ∃ z : Z,
      f z = wCenter ⟨_, hf.continuous.comp w.continuous⟩ ∧
      g z = wCenter ⟨_, hg.continuous.comp w.continuous⟩)
    (u : C(Circle,X)) (v : C(Circle,Y)) :
    jump hf hg (wCenter u) (wCenter v) ≤ ∫ a, jump hf hg (u a) (v a) ∂circleMeasure := by
  let d (a : Circle) := jump hf hg (u a) (v a)
  have dc : Continuous d := (continuous_jump hf hg).comp
    (u.continuous.prodMk v.continuous)
  apply le_of_forall_pos_le_add
  intro ε he
  let U (a : Circle) := {z | cost f g (u a) (v a) z < d a + ε}
  have c (a : Circle) : Geoconvex (U a) := by
    intro z hz z' hz' t
    simp only [U, Set.mem_ofPred_eq] at hz hz' ⊢
    rw [← chord_same (u a) t, ← chord_same (v a) t]
    apply (cost_chord hf hg ..).trans_lt
    rcases le_total (cost f g (u a) (v a) z) (cost f g (u a) (v a) z') with h|h
    · apply lt_of_le_of_lt _ hz'
      nlinarith [t.property.2]
    · apply lt_of_le_of_lt _ hz
      nlinarith [t.property.1]
  obtain ⟨w,hw⟩ := continuous_choice U (fun _ => approxJump hf hg _ _ he) c
    (fun _ => isOpen_lt ((u.continuous.dist continuous_const).add
      (v.continuous.dist continuous_const)) (dc.add continuous_const))
  obtain ⟨z,hz,hz'⟩ := wc w
  apply (jump_le hf hg _ _ z).trans
  rw [cost,hz,hz']
  apply (add_le_add (dist_wCenter_le ..) (dist_wCenter_le ..)).trans
  have iu := loop_integrable (u.continuous.dist (hf.continuous.comp w.continuous))
  have iv := loop_integrable (v.continuous.dist (hg.continuous.comp w.continuous))
  refine Eq.le (integral_add iu iv).symm |>.trans ?_
  refine (integral_mono (iu.add iv) (loop_integrable (dc.add (continuous_const (y := ε))))
    (fun a => le_of_lt (hw a))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (loop_integrable dc) (integrable_const _)]
  simp [d]

end OAI.NumberTheory.Transcendence.Schanuel.CAT.Glue
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Tile
section

/-!
# Return disks with tile bounds

Most boundary points of a holomorphic disk in the upper half-plane land
near a deck translate of the target. The tile and depth bounds apply
also on the exceptional set.
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

open UpperHalfPlane Return Metric MeasureTheory
open scoped MatrixGroups

def InTile (Y : ℝ) (w : ℍ) : Prop :=
  1 / 2 ≤ w.im ∧ w.im ≤ Y ∧ |w.re| ≤ 5

def TileSize (Y : ℝ) (γ : SL(2, ℤ)) : Prop :=
  ∀ i j : Fin 2, |(γ i j : ℝ)| ≤ Real.exp Y

/-- Return from `a` (target chart for most boundary points modulo deck)
to `b` (tag for center). `S` will be a fixed finite set. `H` is accuracy,
`Y` bounds depths and label log-norms. `ε` bounds exceptional cost. -/
structure TileReturn (S : Set SL(2, ℤ)) (H Y ε : ℝ) (a b : CompactRegion) (p : BoundaryRotation Deck) where
  τ : ℂ → ℍ
  hol : AnalyticOnNhd ℂ (fun z => (τ z : ℂ)) (closedBall 0 1)
  center : ‖(τ 0 : ℂ) - (b.1 : ℂ)‖ ≤ Real.exp (-H)
  size (z : Circle) : TileSize Y (p.g z)
  tile (z : Circle) : ∃ δ ∈ S, InTile Y (δ • (p.g z)⁻¹ • τ z)
  q : C(Circle, ℝ)
  nonneg (z : Circle) : 0 ≤ q z
  mean : (∫ z, q z ∂circleMeasure) ≤ ε
  good (z : Circle) : q z < 1 / 2 →
    p.a z = 1 ∧ ‖(((p.g z)⁻¹ • τ z : ℍ) : ℂ) - (a.1 : ℂ)‖ ≤ Real.exp (-H)
  smooth (z : Circle) : p.a z ≠ 1 → Y ≤ q z

variable {Y : ℝ}

theorem InTile.of_region (a : CompactRegion) (hY : 4 ≤ Y) : InTile Y a.1 := by
  have h := a.prop
  have bi : a.1.im ≤ 4 := (Complex.im_le_norm (a.1 : ℂ)).trans h.1
  have br : |a.1.re| ≤ 4 := (Complex.abs_re_le_norm (a.1 : ℂ)).trans h.1
  exact ⟨(by linarith [h.2]), bi.trans hY, br.trans (by norm_num)⟩

theorem TileSize.one (hY : 4 ≤ Y) : TileSize Y (1 : SL(2, ℤ)) := by
  have he : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  intro i j
  change |(((1 : Matrix (Fin 2) (Fin 2) ℤ) i j) : ℝ)| ≤ _
  by_cases h : i = j
  · rw [h, Matrix.one_apply_eq, Int.cast_one, abs_one]; exact he
  · rw [Matrix.one_apply_ne h, Int.cast_zero, abs_zero]; positivity

theorem M_val : M.val.val = !![1, 2; 0, 1] := by
  change ((ModularGroup.T ^ (2 : ℤ)).val) = _
  rw [ModularGroup.coe_T_zpow]

theorem TileSize.translation (hY : 4 ≤ Y) : TileSize Y M := by
  have he := Real.add_one_le_exp Y
  intro i j
  rw [M_val]
  fin_cases i <;> fin_cases j <;> norm_num <;> linarith

theorem TileSize.inv {γ : SL(2, ℤ)} (h : TileSize Y γ) : TileSize Y γ⁻¹ := by
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp <;> exact h _ _

namespace TileReturn

variable {S : Set SL(2, ℤ)} {H ε : ℝ}

def const (hS : 1 ∈ S) (hY : 4 ≤ Y) (he : 0 ≤ ε) (a b : CompactRegion) (g : Deck)
    (hg : TileSize Y g) (hb : b.1 = g • a.1) : TileReturn S H Y ε a b (.const g) where
  τ _ := b.1
  hol := analyticOnNhd_const
  center := by simp; positivity
  size _ := hg
  tile _ := ⟨1, hS, by simpa [BoundaryRotation.const, hb] using InTile.of_region a hY⟩
  q := 0
  nonneg _ := le_rfl
  mean := by simpa using he
  good _ _ := ⟨rfl, by simp [BoundaryRotation.const, hb]; positivity⟩
  smooth _ hn := False.elim (hn rfl)

def refl (hS : 1 ∈ S) (hY : 4 ≤ Y) (he : 0 ≤ ε) (a : CompactRegion) :
    TileReturn S H Y ε a a (.const 1) :=
  const hS hY he a a 1 (TileSize.one hY) (one_smul _ _).symm

def translate (hS : 1 ∈ S) (hY : 4 ≤ Y) (he : 0 ≤ ε) :
    TileReturn S H Y ε regionI regionTranslate (.const M) :=
  const hS hY he _ _ _ (TileSize.translation hY) rfl

def back (hS : 1 ∈ S) (hY : 4 ≤ Y) (he : 0 ≤ ε) :
    TileReturn S H Y ε regionTranslate regionI (.const M⁻¹) :=
  const hS hY he _ _ _ (TileSize.translation hY).inv (inv_smul_smul _ _).symm

end TileReturn
end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Return.GaussianGL
section

/-!
# Rotors on twins

In return operations for the Schanuel grid proof we use unimodular Gaussian
matrices as rotations on a *twin* register: two packets of wires.
Conventions in this file are always LABEL coordinates.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Matrix

namespace Line
variable {n : ℕ}

def actG (z : GaussianInt) : Line n →+ Line n where
  toFun x := ((z.re : Bits n)*x.1 - (z.im : Bits n)*x.2,
    (z.im : Bits n)*x.1 + (z.re : Bits n)*x.2)
  map_zero' := by simp
  map_add' x y := Prod.ext (by dsimp; ring) (by dsimp; ring)

lemma actG_apply (z : GaussianInt) (x : Line n) :
    actG z x = ((z.re : Bits n)*x.1 - (z.im : Bits n)*x.2,
      (z.im : Bits n)*x.1 + (z.re : Bits n)*x.2) := rfl

@[simp] lemma actG_zero (x : Line n) : actG 0 x = 0 := by simp [actG_apply]
@[simp] lemma actG_one (x : Line n) : actG 1 x = x := by simp [actG_apply]

lemma actG_add (z w : GaussianInt) (x : Line n) :
    actG (z+w) x = actG z x + actG w x := by
  apply Prod.ext <;> simp [actG_apply] <;> ring

lemma actG_mul (z w : GaussianInt) (x : Line n) :
    actG (z*w) x = actG z (actG w x) := by
  apply Prod.ext <;> simp [actG_apply] <;> ring

lemma actG_sum {ι : Type*} (s : Finset ι) (z : ι → GaussianInt) (x : Line n) :
    actG (∑ i ∈ s, z i) x = ∑ i ∈ s, actG (z i) x :=
  map_sum (⟨⟨fun z => actG z x, actG_zero x⟩, fun z w => actG_add z w x⟩ :
    GaussianInt →+ Line n) _ _

lemma actG_natCast (k : ℕ) (x : Line n) : actG k x = k • x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, actG_add, ih, actG_one, succ_nsmul]

lemma actG_map {m : ℕ} (z : GaussianInt) (f : Bits n →+ Bits m) (x : Line n) :
    Prod.map f f (actG z x) = actG z (Prod.map f f x) := by
  simp [actG_apply, ← zsmul_eq_mul]

end Line

namespace ComplexDigits
variable {n : ℕ} {α β δ : Type} [Fintype α]

/-- Action of a Gaussian matrix on labels. -/
def actG (A : Matrix β α GaussianInt) : ComplexDigits n α →+ ComplexDigits n β where
  toFun x i := ∑ j, Line.actG (A i j) (x j)
  map_zero' := funext fun _ => by simp
  map_add' _ _ := funext fun _ => by simp [Finset.sum_add_distrib]

lemma actG_apply (A : Matrix β α GaussianInt) (x : ComplexDigits n α) (i : β) :
    actG A x i = ∑ j, Line.actG (A i j) (x j) := rfl

lemma actG_add (A B : Matrix β α GaussianInt) (x : ComplexDigits n α) :
    actG (A+B) x = actG A x + actG B x := by
  funext i
  simp only [actG_apply, Matrix.add_apply, Line.actG_add, Finset.sum_add_distrib, Pi.add_apply]

lemma actG_zero (x : ComplexDigits n α) : actG (β := β) 0 x = 0 := by
  funext i
  simp [actG_apply]

lemma actG_mul [Fintype β] (B : Matrix δ β GaussianInt) (A : Matrix β α GaussianInt)
    (x : ComplexDigits n α) : actG (B * A) x = actG B (actG A x) := by
  funext i
  simp only [actG_apply, Matrix.mul_apply, Line.actG_sum, Line.actG_mul, map_sum]
  rw [Finset.sum_comm]

lemma actG_map {m : ℕ} (f : Bits n →+ Bits m) (A : Matrix β α GaussianInt) (x : ComplexDigits n α) :
    (fun i => Prod.map f f (actG A x i)) = actG A (fun i => Prod.map f f (x i)) := by
  funext i
  rw [actG_apply, actG_apply]
  refine (map_sum (f.prodMap f) (fun j => Line.actG (A i j) (x j)) _).trans ?_
  exact Finset.sum_congr rfl fun _ _ => Line.actG_map ..

lemma actG_four {τ : Type} [Fintype β]
    (a : Matrix δ α GaussianInt) (b : Matrix δ β GaussianInt)
    (c : Matrix τ α GaussianInt) (d : Matrix τ β GaussianInt)
    (x : ComplexDigits n α) (y : ComplexDigits n β) :
    actG (fromBlocks a b c d) (Sum.elim x y) =
      Sum.elim (actG a x + actG b y) (actG c x + actG d y) := by
  funext i
  cases i <;> simp [actG_apply, Fintype.sum_sum_type]

variable [DecidableEq α]

lemma actG_scalar (z : GaussianInt) (x : ComplexDigits n α) (i : α) :
    actG (Matrix.scalar α z) x i = Line.actG z (x i) := by
  rw [actG_apply, scalar_apply, Finset.sum_eq_single i]
  · rw [diagonal_apply_eq]
  · intro j _ h
    rw [diagonal_apply_ne _ h.symm, Line.actG_zero]
  · simp

lemma actG_one (x : ComplexDigits n α) : actG 1 x = x := funext fun i => by
  rw [← map_one (Matrix.scalar α), actG_scalar, Line.actG_one]

def permG (n : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    GL α GaussianInt →* Equiv.Perm (ComplexDigits n α) where
  toFun g := {
    toFun := actG g.1
    invFun := actG g.2
    left_inv _ := by rw [← actG_mul, g.inv_val, actG_one]
    right_inv _ := by rw [← actG_mul, g.val_inv, actG_one] }
  map_one' := Equiv.ext fun _ => actG_one _
  map_mul' a b := Equiv.ext fun _ => actG_mul a.1 b.1 _

lemma permG_apply (g : GL α GaussianInt) (x : ComplexDigits n α) :
    permG n α g x = actG g.1 x := rfl

end ComplexDigits

namespace Return

/-- Our rotations: 2×2 invertible Gaussian matrices in label coordinates. -/
abbrev GaussianGL := GL (Fin 2) GaussianInt

namespace Twin
variable (α : Type) [Fintype α] [DecidableEq α]
variable {R : Type*} [CommSemiring R]

/-- Two identical packets, with 2×2 matrices operating pointwise. -/
def mat : Matrix (Fin 2) (Fin 2) R →+* Matrix (α ⊕ α) (α ⊕ α) R where
  toFun A := fromBlocks
    (scalar α (A 0 0)) (scalar α (A 0 1))
    (scalar α (A 1 0)) (scalar α (A 1 1))
  map_zero' := by simp
  map_one' := by simp
  map_add' A B := by simp only [Matrix.add_apply, map_add, fromBlocks_add]
  map_mul' A B := by
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_apply (n := Fin 2), Fin.sum_univ_two, map_add, map_mul]

lemma mat_apply (A : Matrix (Fin 2) (Fin 2) R) : mat α A =
    fromBlocks (scalar α (A 0 0)) (scalar α (A 0 1))
      (scalar α (A 1 0)) (scalar α (A 1 1)) := rfl

def gl : GL (Fin 2) R →* GL (α ⊕ α) R := Units.map (mat α).toMonoidHom

lemma val_gl (g : GL (Fin 2) R) : (gl α g).1 = mat α g.1 := rfl

lemma map_mat {S : Type*} [CommSemiring S] (f : R →+* S) (A : Matrix (Fin 2) (Fin 2) R) :
    (mat α A).map f = mat α (A.map f) := by
  have h (x : R) : (scalar α x).map f = scalar α (f x) := by
    ext i j
    by_cases hij : i = j <;> simp [scalar_apply, hij]
  rw [mat_apply, mat_apply, fromBlocks_map, h, h, h, h]
  rfl

lemma transpose_mat (A : Matrix (Fin 2) (Fin 2) R) :
    (mat α A)ᵀ = mat α Aᵀ := by
  rw [mat_apply, mat_apply, fromBlocks_transpose]
  simp [scalar_apply]

/-- Vertical and horizontal actions commute. -/
lemma mat_interchange {β : Type} [Fintype β] [DecidableEq β]
    (A : Matrix (Fin 2) (Fin 2) R) (B : Matrix α β R) :
    mat α A * fromBlocks B 0 0 B = fromBlocks B 0 0 B * mat β A := by
  have h (z : R) : scalar α z * B = B * scalar β z := by
    ext i j
    rw [scalar_apply, scalar_apply, diagonal_mul, mul_diagonal, mul_comm]
  simp only [mat_apply, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h]

end Twin

def spin (n : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    GaussianGL →* Equiv.Perm (ComplexDigits n (α ⊕ α)) :=
  (ComplexDigits.permG n (α ⊕ α)).comp (Twin.gl α)

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]

lemma spin_apply (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) :
    spin n α g x = ComplexDigits.actG (Twin.mat α g.1) x := rfl

lemma spin_inl (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) (i : α) :
    spin n α g x (.inl i) =
    Line.actG (g.1 0 0) (x (.inl i)) + Line.actG (g.1 0 1) (x (.inr i)) := by
  have h : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := funext fun j => by cases j <;> rfl
  conv_lhs => rw [h, spin_apply, Twin.mat_apply, ComplexDigits.actG_four]
  rw [Sum.elim_inl, Pi.add_apply, ComplexDigits.actG_scalar, ComplexDigits.actG_scalar]
  rfl

lemma spin_inr (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) (i : α) :
    spin n α g x (.inr i) =
    Line.actG (g.1 1 0) (x (.inl i)) + Line.actG (g.1 1 1) (x (.inr i)) := by
  have h : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := funext fun j => by cases j <;> rfl
  conv_lhs => rw [h, spin_apply, Twin.mat_apply, ComplexDigits.actG_four]
  rw [Sum.elim_inr, Pi.add_apply, ComplexDigits.actG_scalar, ComplexDigits.actG_scalar]
  rfl

lemma spin_precomp {β : Type} [Fintype β] [DecidableEq β]
    (g : GaussianGL) (f : β → α) (x : ComplexDigits n (α ⊕ α)) :
    spin n α g x ∘ Sum.map f f =
      spin n β g (x ∘ Sum.map f f) := by
  funext i
  cases i <;> simp only [Function.comp_apply, Sum.map_inl, Sum.map_inr, spin_inl, spin_inr]

lemma spin_map {m : ℕ} (f : Bits n →+ Bits m) (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) :
    (fun i => Prod.map f f (spin n α g x i)) =
    spin m α g (fun i => Prod.map f f (x i)) := by
  simp only [spin_apply]
  exact ComplexDigits.actG_map ..

end Return
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.CayleyBasis
section

/-!
# Cayley basis for the deck action

A Gaussian change of basis conjugates the contragredient representation.
The level two congruence preserves integrality of the resulting matrices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

open Matrix
open scoped MatrixGroups

def gI : GaussianInt := ⟨0, 1⟩

@[simp] theorem coe_gI : (gI : ℂ) = Complex.I := by
  simp [gI, GaussianInt.toComplex_def']

def basis : (Matrix (Fin 2) (Fin 2) GaussianInt) := !![-gI, 1; gI, 1]
def basis' : (Matrix (Fin 2) (Fin 2) GaussianInt) := !![gI, -gI; 1, 1]

theorem basis_mul : basis * basis' = 1 + 1 := by
  ext i j
  all_goals fin_cases i <;> fin_cases j <;>
    simp [basis, basis', gI, Matrix.mul_apply, Fin.sum_univ_two]

theorem basis'_mul : basis' * basis = 1 + 1 := by
  ext i j
  all_goals fin_cases i <;> fin_cases j <;>
    simp [basis, basis', gI, Matrix.mul_apply, Fin.sum_univ_two]

theorem basis_cancel {A B : (Matrix (Fin 2) (Fin 2) GaussianInt)} (h : A * basis = B * basis) : A = B := by
  have e := congrArg (· * basis') h
  simp only [mul_assoc, basis_mul, mul_add, mul_one] at e
  ext i j
  · have r := congrArg (fun M => (M i j).re) e
    simp at r
    omega
  · have r := congrArg (fun M => (M i j).im) e
    simp at r
    omega

def contra : SL(2, ℤ) →* (Matrix (Fin 2) (Fin 2) GaussianInt) where
  toFun γ := (γ⁻¹).val.transpose.map (Int.castRingHom GaussianInt)
  map_one' := by simp
  map_mul' a b := by
    rw [invProdEq69]
    change (((b⁻¹).val * (a⁻¹).val).transpose.map (Int.castRingHom GaussianInt)) = _
    rw [Matrix.transpose_mul, Matrix.map_mul]

@[simp] theorem contra_apply (γ) (i j) : contra γ i j = (γ⁻¹).val j i := rfl

private theorem congr_two (g : Deck) : ∃ P : (Matrix (Fin 2) (Fin 2) GaussianInt), contra g.val = 1 + (P + P) := by
  have h := CongruenceSubgroup.Gamma_mem'.mp (g⁻¹).property.1
  have d (i j : Fin 2) :
      2 ∣ (g.val⁻¹).val j i - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
    push_cast
    rw [sub_eq_zero]
    have e := congrArg (fun b => b.val j i) h
    change (((g.val⁻¹).val j i : ℤ) : ZMod 2) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) j i at e
    simpa [Matrix.one_apply, eq_comm] using e
  choose p hp using d
  refine ⟨Matrix.of fun i j => p i j, ?_⟩
  ext i j : 1
  have e : (g.val⁻¹).val j i =
      (1 : Matrix (Fin 2) (Fin 2) ℤ) i j + (p i j + p i j) := by linarith [hp i j]
  simp [e, Matrix.one_apply]

theorem exists_cayley : ∃ f : Deck →* GL (Fin 2) GaussianInt,
    ∀ g, (f g).val * basis = basis * contra g.val := by
  have ex (g : Deck) : ∃ A : (Matrix (Fin 2) (Fin 2) GaussianInt), A * basis = basis * contra g.val := by
    obtain ⟨P, hp⟩ := congr_two g
    exact ⟨1 + basis * P * basis', by simp [hp, mul_add, add_mul, mul_assoc, basis'_mul]⟩
  choose A h using ex
  let f : Deck →* (Matrix (Fin 2) (Fin 2) GaussianInt) := {
    toFun := A
    map_one' := basis_cancel (by rw [h]; simp)
    map_mul' g g' := basis_cancel (by
      rw [h, Subgroup.coe_mul, map_mul, mul_assoc, h, ← mul_assoc (A g), h, mul_assoc])
  }
  exact ⟨f.toHomUnits, h⟩

def cayley : Deck →* GL (Fin 2) GaussianInt := exists_cayley.choose

theorem cayley_mul (g : Deck) :
    (cayley g).val * basis = basis * contra g.val :=
  exists_cayley.choose_spec _

theorem cayley_M :
    (cayley M).val = !![1 - gI, gI; -gI, 1 + gI] := by
  apply basis_cancel
  rw [cayley_mul]
  ext i j
  all_goals fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, M_val, basis, gI]

private theorem mul_bound {A B : (Matrix (Fin 2) (Fin 2) GaussianInt)} {a b : ℝ}
    (ha : ∀ i j, ‖(A i j : ℂ)‖ ≤ a) (hb : ∀ i j, ‖(B i j : ℂ)‖ ≤ b)
    (i j : Fin 2) : ‖((A * B) i j : ℂ)‖ ≤ 2 * (a * b) := by
  rw [Matrix.mul_apply, map_sum]
  calc
    _ ≤ ∑ k, ‖((A i k * B k j : GaussianInt) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin 2, a * b := Finset.sum_le_sum fun k _ => by
      rw [map_mul, norm_mul]
      exact mul_le_mul (ha i k) (hb k j) (norm_nonneg _) ((norm_nonneg _).trans (ha i k))
    _ = _ := by simp

theorem norm_cayley_le {g : Deck} {Y : ℝ} (h : TileSize Y g) (i j : Fin 2) :
    ‖((cayley g).val i j : ℂ)‖ ≤ 2 * Real.exp Y := by
  have b : ∀ i j, ‖(basis i j : ℂ)‖ ≤ 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [basis]
  have c : ∀ i j, ‖(contra g.val i j : ℂ)‖ ≤ Real.exp Y := by
    intro i j; simpa using h.inv j i
  have d : ∀ i j, ‖(basis' i j : ℂ)‖ ≤ 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [basis']
  have e := mul_bound (mul_bound b c) d i j
  rw [← cayley_mul, mul_assoc, basis_mul, mul_add, mul_one,
    Matrix.add_apply, map_add, ← two_mul, norm_mul] at e
  norm_num at e
  linarith

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Disk
section

/-!
Return disks with controlled modular lambda values.
-/

section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

open UpperHalfPlane Return Metric Real
open scoped MatrixGroups

/-- Return disk landing near a prescribed target (modulo deck),
with brush, tile and depth bounds. Also controls λ-values near,
yet punctured around, the target. -/
structure ReturnDisk (l : ℍ → ℂ) (S : Set SL(2, ℤ)) (H Y δ : ℝ)
    (a b : CompactRegion) (p : BoundaryRotation Deck) extends TileReturn S H Y δ a b p where
  avoids (z : ℂ) (hz : z ∈ closedBall 0 1) : exp (-5*H) ≤ ‖l (τ z) - l a‖
  near (z : Circle) (hz : q z < 1/2) : ‖l (τ z) - l a‖ ≤ exp (-4*H)
  analytic : AnalyticOnNhd ℂ (fun z => l (τ z)) (closedBall 0 1)

/-- Trips available with prescribed starting λ-value;
and nonvacuous tile-return geometry for every pair. -/
structure HasReturnDisks (l : ℍ → ℂ) (S : Set SL(2, ℤ)) (H Y δ : ℝ) : Prop where
  trip (a b : CompactRegion) (w : ℂ)
      (hw : ‖w - l b‖ ≤ exp (-2*H))
      (hd : exp (-3*H) ≤ ‖w - l a‖) :
      ∃ p, ∃ t : ReturnDisk l S H Y δ a b p, l (t.τ 0) = w
  nonempty (a b : CompactRegion) : ∃ p, Nonempty (TileReturn S H Y δ a b p)

/-- Trips can be made at large scales, with linear budget once the mean
penalty tolerance is fixed, and a fixed finite set of tile corrections. -/
def ReturnDisksAtScale : Prop :=
  ∀ l : ℍ → ℂ, Lambda l →
    ∃ S : Set SL(2, ℤ), S.Finite ∧ 1 ∈ S ∧
      ∀ δ > 0, ∃ L ≥ 1, ∀ H ≥ L, ∀ Y ≥ L*H, HasReturnDisks l S H Y δ

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Return.Registers
section

/-!
# Rotors on label registers

Exact permutation action on dyadic twins (pairs of slots), formulas,
commutation with horizontal action on slots; and rounding of Gaussian
matrices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Matrix

namespace Line

variable {n : ℕ}

/-- Gaussian integer to line (integer representatives modulo). -/
def wrapG (n : ℕ) : GaussianInt →+ Line n where
  toFun z := (z.re, z.im)
  map_zero' := by simp
  map_add' _ _ := Prod.ext (by simp) (by simp)

theorem wrapG_apply (z : GaussianInt) : wrapG n z = ((z.re : Bits n), (z.im : Bits n)) := rfl

theorem rd_toComplex (z : GaussianInt) :
    rd n (GaussianInt.toComplex z) = wrapG n z := by
  cases z; simp [rd, wrapG_apply]

theorem actG_wrapG (z w : GaussianInt) :
    actG z (wrapG n w) = wrapG n (z*w) := by
  simp [actG_apply, wrapG_apply]
  constructor <;> ring

def valueG (x : Line n) : GaussianInt := ⟨x.1.val, x.2.val⟩

theorem toComplex_valueG (x : Line n) : GaussianInt.toComplex (valueG x) = value x := by
  apply Complex.ext <;> simp [valueG, value]

@[simp] theorem wrapG_valueG (x : Line n) : wrapG n (valueG x) = x := by
  rw [← rd_toComplex, toComplex_valueG, rd_value]

theorem actG_neg (z : GaussianInt) (x : Line n) : actG (-z) x = -actG z x := by
  rw [eq_neg_iff_add_eq_zero, ← actG_add, neg_add_cancel, actG_zero]

end Line

theorem ComplexDigits.round_Gaussian {n : ℕ} {α β : Type} [Fintype β]
    (M : Matrix α β GaussianInt) (x : ComplexDigits n β) :
    round (M.map GaussianInt.toComplex) x = actG M x := by
  funext i
  simp only [round_apply, Matrix.map_apply, ← Line.toComplex_valueG, ← map_mul, ← map_sum]
  rw [Line.rd_toComplex, map_sum]
  simp only [← Line.actG_wrapG, Line.wrapG_valueG, actG_apply]

namespace Return

variable {n : ℕ} {α β : Type}

/-- Like `spin`, but just requiring finiteness. -/
def rotorAct (n : ℕ) (α : Type) [Finite α] :
    GaussianGL →* Equiv.Perm (ComplexDigits n (α ⊕ α)) := by
  classical
  letI := Fintype.ofFinite α
  exact spin n α

theorem rotorAct_eq [Fintype α] [DecidableEq α] :
    rotorAct n α = spin n α := by
  unfold rotorAct
  congr 1 <;> exact Subsingleton.elim _ _

variable [Finite α] [Finite β]

def rotorAdd (n : ℕ) (α : Type) [Finite α] (g : GaussianGL) :
    ComplexDigits n (α ⊕ α) ≃+ ComplexDigits n (α ⊕ α) where
  toEquiv := rotorAct n α g
  map_add' x y := by
    classical
    let := Fintype.ofFinite α
    change rotorAct n α g (x+y) = rotorAct n α g x + rotorAct n α g y
    rw [rotorAct_eq]
    simp only [spin_apply, map_add]

@[simp] theorem rotorAdd_apply (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) :
    rotorAdd n α g x = rotorAct n α g x := rfl

theorem rotorAdd_toEquiv (g : GaussianGL) :
    (rotorAdd n α g).toEquiv = rotorAct n α g := rfl

theorem rotorAct_inl (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) (i : α) :
    rotorAct n α g x (.inl i) =
    Line.actG (g.1 0 0) (x (.inl i)) + Line.actG (g.1 0 1) (x (.inr i)) := by
  classical
  let := Fintype.ofFinite α
  rw [rotorAct_eq, spin_inl]

theorem rotorAct_inr (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) (i : α) :
    rotorAct n α g x (.inr i) =
    Line.actG (g.1 1 0) (x (.inl i)) + Line.actG (g.1 1 1) (x (.inr i)) := by
  classical
  let := Fintype.ofFinite α
  rw [rotorAct_eq, spin_inr]

theorem rotorAct_map {m : ℕ} (f : Bits n →+ Bits m) (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) :
    (fun i => Prod.map f f (rotorAct n α g x i)) =
    rotorAct m α g (fun i => Prod.map f f (x i)) := by
  classical
  let := Fintype.ofFinite α
  rw [rotorAct_eq, rotorAct_eq, spin_map]

theorem rotorAct_precomp (g : GaussianGL) (f : β → α) (x : ComplexDigits n (α ⊕ α)) :
    rotorAct n α g x ∘ Sum.map f f = rotorAct n β g (x ∘ Sum.map f f) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [rotorAct_eq, rotorAct_eq, spin_precomp]

theorem rotorAct_reindex (g : GaussianGL) (e : α ≃ β) (x : ComplexDigits n (α ⊕ α)) :
    ComplexDigits.reindex n (e.sumCongr e) (rotorAct n α g x) =
      rotorAct n β g (ComplexDigits.reindex n (e.sumCongr e) x) :=
  rotorAct_precomp g e.symm x

namespace Twin

/-- Slot shuffle for pairing twins: reorder
`(α₀,α₁,β₀,β₁)` to `(α₀,β₀,α₁,β₁)`. -/
def shuffle (α β : Type) : (α ⊕ α) ⊕ β ⊕ β ≃ (α ⊕ β) ⊕ α ⊕ β :=
  Equiv.sumSumSumComm ..

/-- Paired twin labels. -/
def binary (n : ℕ) (α β : Type) :
    (ComplexDigits n (α ⊕ α) × ComplexDigits n (β ⊕ β)) ≃+ ComplexDigits n ((α ⊕ β) ⊕ α ⊕ β) :=
  (ComplexDigits.binary ..).symm.trans (ComplexDigits.reindex _ (shuffle ..))

omit [Finite α] [Finite β] in
theorem binary_symm_apply (x : ComplexDigits n ((α ⊕ β) ⊕ α ⊕ β)) :
    (binary n α β).symm x =
    (x ∘ Sum.map Sum.inl Sum.inl, x ∘ Sum.map Sum.inr Sum.inr) :=
  Prod.ext (funext fun | .inl _ => rfl | .inr _ => rfl)
    (funext fun | .inl _ => rfl | .inr _ => rfl)

theorem binary_rotor (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) (y : ComplexDigits n (β ⊕ β)) :
    binary n α β (rotorAct n α g x, rotorAct n β g y) =
      rotorAct n (α ⊕ β) g (binary n α β (x,y)) := by
  apply (binary ..).symm.injective
  rw [AddEquiv.symm_apply_apply, binary_symm_apply, rotorAct_precomp, rotorAct_precomp]
  have h := (binary n α β).symm_apply_apply (x,y)
  rw [binary_symm_apply, Prod.mk.injEq] at h
  rw [h.1, h.2]

/-- Horizontal label action on both parts of a twin. -/
def both {α : Type} (σ : Equiv.Perm (ComplexDigits n α)) : Equiv.Perm (ComplexDigits n (α ⊕ α)) :=
  (ComplexDigits.binary _ _ _).toEquiv.trans ((σ.prodCongr σ).trans (ComplexDigits.binary ..).symm.toEquiv)

omit [Finite α] in
theorem binary_both (σ : Equiv.Perm (ComplexDigits n α)) (x : ComplexDigits n (α ⊕ α)) :
    ComplexDigits.binary n α α (both σ x) =
      (σ (ComplexDigits.binary n α α x).1, σ (ComplexDigits.binary n α α x).2) :=
  (ComplexDigits.binary n α α).apply_symm_apply _

omit [Finite α] in
theorem both_permG [Fintype α] [DecidableEq α]
    (M : GL α GaussianInt) (x : ComplexDigits n (α ⊕ α)) :
    both (ComplexDigits.permG n α M) x = ComplexDigits.actG (fromBlocks M.1 0 0 M.1) x := by
  obtain ⟨⟨x,y⟩,rfl⟩ := (ComplexDigits.binary n α α).symm.surjective x
  apply (ComplexDigits.binary n α α).injective
  rw [binary_both, AddEquiv.apply_symm_apply, ComplexDigits.binary_symm_apply, ComplexDigits.actG_four,
    ComplexDigits.actG_zero, ComplexDigits.actG_zero, add_zero, zero_add]
  rfl

theorem rotor_both_permG {α : Type} [Fintype α] [DecidableEq α] (g : GaussianGL)
    (M : GL α GaussianInt) (x : ComplexDigits n (α ⊕ α)) :
    rotorAct n α g (both (ComplexDigits.permG n α M) x) =
      both (ComplexDigits.permG n α M) (rotorAct n α g x) := by
  rw [rotorAct_eq, both_permG, both_permG, spin_apply, spin_apply,
    ← ComplexDigits.actG_mul, ← ComplexDigits.actG_mul, mat_interchange]

theorem rotor_both (g h : GaussianGL) (x : ComplexDigits n ((α ⊕ α) ⊕ α ⊕ α)) :
    rotorAct n (α ⊕ α) g (both (rotorAct n α h) x) =
      both (rotorAct n α h) (rotorAct n (α ⊕ α) g x) := by
  classical
  let := Fintype.ofFinite α
  rw [rotorAct_eq (α := α)]
  exact rotor_both_permG g (Twin.gl α h) x

end Twin

/-- The Gaussian unit i. -/
def imag : GaussianIntˣ where
  val := ⟨0, 1⟩
  inv := ⟨0, -1⟩
  val_inv := by decide
  inv_val := by decide

def phase (u v : GaussianIntˣ) : GaussianGL where
  val := diagonal ![(u:GaussianInt), (v:GaussianInt)]
  inv := diagonal ![(↑u⁻¹:GaussianInt), (↑v⁻¹:GaussianInt)]
  val_inv := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp

end Return

namespace ComplexDigits
variable {n : ℕ} {α : Type}

def slotG (n : ℕ) (α : Type) : GaussianInt →+ (ComplexDigits n α →+ ComplexDigits n α) where
  toFun z :=
    { toFun := fun x i => Line.actG z (x i)
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
  map_zero' := AddMonoidHom.ext fun _ => funext fun _ => Line.actG_zero _
  map_add' := fun _ _ => AddMonoidHom.ext fun _ => funext fun _ => Line.actG_add ..

theorem slotG_apply (z : GaussianInt) (x : ComplexDigits n α) (i : α) :
    slotG n α z x i = Line.actG z (x i) := rfl

theorem actG_scalar_eq [Fintype α] [DecidableEq α] (z : GaussianInt) :
    actG (scalar α z) = slotG n α z :=
  AddMonoidHom.ext fun _ => funext fun _ => actG_scalar ..

theorem slotG_mul (z w : GaussianInt) (x : ComplexDigits n α) :
    slotG n α (z*w) x = slotG n α z (slotG n α w x) :=
  funext fun _ => Line.actG_mul ..

@[simp] theorem slotG_one (x : ComplexDigits n α) : slotG n α 1 x = x :=
  funext fun _ => Line.actG_one _

def slotPhase (n : ℕ) (α : Type) (u : GaussianIntˣ) : ComplexDigits n α ≃+ ComplexDigits n α where
  toFun := slotG n α u
  invFun := slotG n α ↑u⁻¹
  map_add' := map_add _
  left_inv x := by rw [← slotG_mul]; simp
  right_inv x := by rw [← slotG_mul]; simp

theorem slotPhase_apply (u : GaussianIntˣ) (x : ComplexDigits n α) :
    slotPhase n α u x = slotG n α u x := rfl

@[simp] theorem slotPhase_symm (u : GaussianIntˣ) :
    (slotPhase n α u).symm = slotPhase n α u⁻¹ :=
  AddEquiv.ext fun _ => rfl

@[simp] theorem slotPhase_one (x : ComplexDigits n α) : slotPhase n α 1 x = x := slotG_one x

theorem slotPhase_neg_one (x : ComplexDigits n α) : slotPhase n α (-1) x = -x := by
  simp [slotPhase_apply]

theorem slotG_imag (x : ComplexDigits n α) (i : α) :
    slotG n α Return.imag x i = (-(x i).2, (x i).1) := by
  simp [Return.imag, slotG_apply, Line.actG_apply]

end ComplexDigits

namespace Return
variable {n : ℕ} {α : Type} [Finite α]

theorem rotorAct_phase_inl (u v : GaussianIntˣ) (x : ComplexDigits n (α ⊕ α)) (i : α) :
    rotorAct n α (phase u v) x (.inl i) = Line.actG u (x (.inl i)) := by
  simp [rotorAct_inl, phase]

theorem rotorAct_phase_inr (u v : GaussianIntˣ) (x : ComplexDigits n (α ⊕ α)) (i : α) :
    rotorAct n α (phase u v) x (.inr i) = Line.actG v (x (.inr i)) := by
  simp [rotorAct_inr, phase]

theorem binary_phase (u v : GaussianIntˣ) (x : ComplexDigits n (α ⊕ α)) :
    ComplexDigits.binary n α α (rotorAct n α (phase u v) x)
    = Prod.map (ComplexDigits.slotPhase _ _ u) (ComplexDigits.slotPhase _ _ v) (ComplexDigits.binary n α α x) :=
  Prod.ext (funext (rotorAct_phase_inl u v x)) (funext (rotorAct_phase_inr u v x))

theorem rotorAdd_phase (u : GaussianIntˣ) :
    rotorAdd n α (phase u u) = ComplexDigits.slotPhase n (α ⊕ α) u :=
  AddEquiv.ext fun x => funext fun
    | .inl i => rotorAct_phase_inl u u x i
    | .inr i => rotorAct_phase_inr u u x i

theorem rotorAct_binary (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) :
    ComplexDigits.binary n α α (rotorAct n α g x) =
      let y := ComplexDigits.binary n α α x
      (ComplexDigits.slotG _ _ (g.1 0 0) y.1 + ComplexDigits.slotG _ _ (g.1 0 1) y.2,
       ComplexDigits.slotG _ _ (g.1 1 0) y.1 + ComplexDigits.slotG _ _ (g.1 1 1) y.2) :=
  Prod.ext (funext (rotorAct_inl g x)) (funext (rotorAct_inr g x))

end Return
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.Approximation
section

/-! # Approximation near the period lattice (§F11)

Problem: the meromorphic matrix gate, valued in a “room” with
W geometry, gives a holomorphic field on ℍ; how to compare it with
the classical reading? Each label carries an elliptic variable z.
On exiting towards a lattice point n, the boundary state lies near
the quantum knot: the frequencies (quantum ghost coordinates) get
phases labelled by n. The lattice transformation law reduces to
paying for the matrix just off zero. Towards that hole we use:

* residue peeled by a bounded number of layers, using that each
  diagonal costs one bit of temperature change plus logarithmic
  drift, between free constant rotations;
* final g(0), hot gate only, drift;
* final g(0)⁻¹g(z), analytic near identity, tiny analytic test.

This is uniform over arbitrary alphabets of frequencies, which
may be shifted in total by any c (again a cheap bit operation).
Thus the center state approximates the W-center of the knots.
We tolerate small failure branches and interpolation chords.

* Lens: abstraction to a few features of matrix gate action.
* chart_modular, Lens.baseDisk: field properties.
* Lens.rough, Lens.quantum: rough and precise comparison.
-/

section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist

open UpperHalfPlane Filter
open scoped Topology

open CAT MeasureTheory Metric
open scoped Matrix Matrix.Norms.Elementwise MatrixGroups

/-! Abstract action on anchors: matrix f(x,q) controls for label x a
block diagonal ghost gate. The label-only and ghost-only factors are
cheap (entropy of transferred bit / log drift, respectively).
`tiny` is the analytic estimate from §F3. -/

abbrev Controls (X Q : Type) := X → Q → Block

variable {X Q : Type} {Y : Type*}

def valid (f : Controls X Q) : Prop := ∀ x q, (f x q).det = 1

structure Lens [MetricSpace Y] [WSpace Y] (k C : ℝ) (play : Controls X Q → Y) : Prop where
  one_le : 1 ≤ k
  budget : 1 ≤ C
  left (a b : Controls X Q) : valid a → valid b →
    dist (play (a*b)) (play a) = dist (play b) (play 1)
  holo (f : ℂ → Controls X Q) :
    (∀ z ∈ closedBall (0 : ℂ) 1, valid (f z)) →
    (∀ x q a b, ContinuousOn (fun z => f z x q a b) (closedBall 0 1)) →
    (∀ x q a b, DifferentiableOn ℂ (fun z => f z x q a b) (ball 0 1)) →
    ∃ loop : C(Circle, Y), (∀ z : Circle, loop z = play (f z)) ∧ wCenter loop = play (f 0)
  global_bd (h : ℝ) (f : Controls X Q) : 0 ≤ h → valid f →
    (∀ x q, ‖f x q‖ ≤ Real.exp h) →
    dist (play f) (play 1) ≤ 100 * ((h+1)/k + √(width X))
  label (h : ℝ) (f : X → Block) : 0 ≤ h →
    (∀ x, (f x).det = 1) → (∀ x, ‖f x‖ ≤ Real.exp h) →
    dist (play (fun x _ => f x)) (play 1) ≤ 100 * (h/k + 1)
  ghost (h : ℝ) (f : Q → Block) : 0 ≤ h →
    (∀ q, (f q).det = 1) → (∀ q, ‖f q‖ ≤ Real.exp h) →
    dist (play (fun _ => f)) (play 1) ≤ 100 * (h/k + 1)
  free (f : Q → Block) :
    (∀ q, (f q).det = 1) → (∀ q, f q ∈ unitary Block) → play (fun _ => f) = play 1
  tiny (r : X → ℂ) (f : Q → ℂ → Block) :
    (∀ x, ‖r x‖ ≤ Real.exp (-k)) → (∀ q, f q 0 = 1) →
    (∀ q z, ‖z‖ ≤ 1 → (f q z).det = 1) →
    (∀ q z, ‖z‖ ≤ 1 → ‖f q z - 1‖ ≤ 1/100) →
    (∀ q z, ‖z‖ ≤ 1 → ∀ a b, DifferentiableAt ℂ (fun w => f q w a b) z) →
    dist (play (fun x q => f q (r x))) (play 1) ≤ C

def prismat (g : Gate) (τ : ℍ) (p : Q → Row) (z : X → ℂ) : Controls X Q :=
  fun x q => g.G τ (p q) (z x)

def knot (p : Q → Row) (n : X → IntRow) : Controls X Q :=
  fun x q => phased (n x) (p q)

def chart (g : Gate) (τ : ℍ) (p : Q → Row) (x : X → Row) : Controls X Q :=
  prismat g τ p (fun i => arg τ (x i))

def toll (g : Gate) (C : ℝ) := 10000 + 10000 * g.C + C

lemma toll_ge (g) {C} (hc : 1 ≤ C) : 1 ≤ toll g C := by
  unfold toll; linarith [g.pos]

lemma prismat_valid {τ} {z : X → ℂ} {p : Q → Row} (g)
    (hp : ∀ q, Valid (p q)) (hz : ∀ x, Away τ (z x)) :
    valid (prismat g τ p z) := fun x q => g.det _ _ _ (hp q) (hz x)

lemma chart_modular (g) (γ : SL(2, ℤ)) (τ)
    {p : Q → Row} {x : X → Row} (hp : ∀ q, Valid (p q)) (hx : ∀ i, Off (x i)) :
    chart g (γ • τ) (move γ ∘ p) (move γ ∘ x) = chart g τ p x := by
  funext i q
  exact g.transform _ _ _ _ (hp q) (hx i)

lemma phase_add (n) (p c) : phase n (p+c) = phase n p * phase n c := by
  unfold phase
  rw [← Complex.exp_add]; congr 1
  simp
  ring

lemma phased_add (n) (p c) : phased n (p+c) = phased n p * phased n c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phased, phase_add, mul_comm, Matrix.mul_apply, Fin.sum_univ_two]

lemma norm_phased (n) (p) : ‖phased n p‖ ≤ 1 := by
  have a (p) : ‖phase n p‖ = 1 := by simp [phase,Complex.norm_exp]
  apply (Matrix.norm_le_iff zero_le_one).mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp [phased,a]

lemma det_phased (n) (p) : (phased n p).det = 1 := by
  simp [phased, Matrix.det_fin_two, ← phase_add]
  simp [phase]

lemma knot_valid (p : Q → Row) (n : X → IntRow) : valid (knot p n) := fun _ _ => det_phased ..

lemma prismat_lattice (g) {τ} {p : Q → Row} {z : X → ℂ} (n : X → IntRow)
    (hp : ∀ q, Valid (p q)) (hz : ∀ x, Away τ (z x)) :
    prismat g τ p (fun x => z x + lat τ (n x)) = knot p n * prismat g τ p z := by
  funext x q
  exact g.lattice _ _ _ _ (hp q) (hz x)

open Matrix

lemma adjugate_bound (A : Block) : ‖A.adjugate‖ ≤ ‖A‖ := by
  rw [adjugate_fin_two]
  apply (Matrix.norm_le_iff (norm_nonneg _)).mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> exact norm_entry_le_entrywise_sup_norm _

lemma mul_bound (A B : Block) : ‖A * B‖ ≤ 2 * (‖A‖ * ‖B‖) := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two,two_mul]
  have h (k) : ‖A i k * B k j‖ ≤ ‖A‖ * ‖B‖ := by
    rw [norm_mul]
    gcongr <;> exact norm_entry_le_entrywise_sup_norm _
  exact (norm_add_le _ _).trans (add_le_add (h _) (h _))

namespace Peel
variable {f : ℂ → Block} {B : ℝ} (p : Peel f (Real.exp B))

def shrink (B) := Real.exp (-(2*B+2000))

lemma shrink_pos (B) : 0 < shrink B := Real.exp_pos _

lemma shrunk (bh : 0 ≤ B) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖shrink B * z‖ < 1/4 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (shrink_pos _).le]
  apply lt_of_le_of_lt (mul_le_of_le_one_right (shrink_pos _).le hz)
  rw [shrink, Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.add_one_le_exp (2*B+2000)])

def tail (z : ℂ) : Block := (p.g 0).adjugate * p.g (shrink B * z)

lemma tail_zero : p.tail 0 = 1 := by
  rw [tail,mul_zero,adjugate_mul,p.det _ (by norm_num),one_smul]

lemma tail_det (bh : 0 ≤ B) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (p.tail z).det = 1 := by
  rw [tail,det_mul,p.det _ (shrunk bh _ hz).le, det_adjugate,p.det _ (by norm_num)]
  simp

lemma tail_hol (bh : 0 ≤ B) (z : ℂ) (hz : ‖z‖ ≤ 1) (a b) :
    DifferentiableAt ℂ (fun w => p.tail w a b) z := by
  have c (i) := (p.hol _ (shrunk bh _ hz).le i b).comp z
    (differentiableAt_id.const_mul (shrink B : ℂ))
  simp only [tail,Matrix.mul_apply,Fin.sum_univ_two]
  exact ((c _).const_mul _).add ((c _).const_mul _)

lemma tail_tiny (bh : 0 ≤ B) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖p.tail z - 1‖ ≤ 1/100 := by
  let t := shrink B * z
  have ht : ‖t‖ < 1/4 := shrunk bh _ hz
  have diff : ‖p.g t - p.g 0‖ ≤ 2 * Real.exp B / (1/4) * ‖t‖ := by
    apply (Matrix.norm_le_iff (by positivity)).mpr
    intro i j
    rw [Matrix.sub_apply, ← dist_eq_norm, ← dist_zero_right t]
    have bd (x) (hx : ‖x‖ ≤ 1/4) : ‖p.g x i j‖ ≤ Real.exp B :=
      (norm_entry_le_entrywise_sup_norm _).trans (p.bound x hx)
    apply Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := fun w => p.g w i j)
    · intro x hx
      exact (p.hol x (le_of_lt (by simpa using hx)) i j).differentiableWithinAt
    · intro x hx
      rw [mem_closedBall,dist_eq_norm,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (bd _ (le_of_lt (by simpa using hx)))
        (bd _ (by norm_num)))
    · simpa using ht
  rw [← p.tail_zero,tail,tail,mul_zero, ← mul_sub]
  apply (mul_bound _ _).trans
  have tb : ‖t‖ ≤ shrink B := by
    dsimp only [t]
    rw [ norm_mul, Complex.norm_real, Real.norm_of_nonneg (shrink_pos _).le]
    exact mul_le_of_le_one_right (shrink_pos _).le hz
  calc
    _ ≤ 2 * (Real.exp B * (2 * Real.exp B / (1/4) * shrink B)) := by
      apply mul_le_mul_of_nonneg_left (mul_le_mul _ (diff.trans _) (norm_nonneg _) (Real.exp_pos _).le)
        (by norm_num)
      · exact (adjugate_bound _).trans (p.bound _ (by norm_num))
      · gcongr
    _ ≤ _ := by
      rw [shrink, Real.exp_neg, Real.exp_add, two_mul B,Real.exp_add]
      field_simp
      linarith [Real.add_one_le_exp 2000]

lemma tail_eq (w : ℂ) : p.g w = p.g 0 * p.tail (w / shrink B) := by
  rw [tail,mul_div_cancel₀ _ (by exact_mod_cast (shrink_pos _).ne'),
    ← mul_assoc,mul_adjugate,p.det 0 (by norm_num),one_smul,one_mul]

end Peel

open scoped Classical in
def root (z : ℂ) : ℂ := if z = 0 then 0 else Complex.exp (Complex.log z / 2)

lemma root_sq (z) : root z ^ 2 = z := by
  obtain rfl|h := eq_or_ne z 0
  · simp [root]
  rw [root,ite_eq_right h,sq, ← Complex.exp_add, add_halves, Complex.exp_log h]

lemma root_ne {z} (hz : z ≠ 0) : root z ≠ 0 := fun e =>
  hz (by rw [← root_sq z,e]; simp)

def sl (z : ℂ) : Block := (root z)⁻¹ • layer z

lemma sl_det {z} (hz : z ≠ 0) : (sl z).det = 1 := by
  rw [sl,det_smul]
  simp [layer,det_fin_two,root_sq,hz]

lemma sl_bd {z h} (hz : Real.exp (-h) ≤ ‖z‖) (z1 : ‖z‖ ≤ 1) :
    ‖sl z‖ ≤ Real.exp h := by
  have r : ‖root z‖ ^ 2 = ‖z‖ := by rw [← norm_pow,root_sq]
  have t : Real.exp (-h) ≤ ‖root z‖ := hz.trans (by nlinarith [norm_nonneg (root z)])
  have b : ‖layer z‖ ≤ 1 := by
    apply (Matrix.norm_le_iff zero_le_one).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> simp [layer,z1]
  rw [sl,norm_smul,norm_inv]
  apply (mul_le_of_le_one_right (by positivity) b).trans
  simpa [Real.exp_neg] using inv_anti₀ (Real.exp_pos _) t

lemma Peel.factor {f B} (p : Peel f (Real.exp B)) {z} (hz : z ≠ 0) (z1 : ‖z‖ ≤ 1/4) :
    f z = p.g 0 * p.tail (z / shrink B) *
      sl z * p.u 0 * sl z * p.u 1 * sl z * p.u 2 * sl z * p.u 3 := by
  rw [← p.tail_eq]
  simp only [sl,smul_mul_assoc,mul_smul_comm, ← p.eqn z hz z1, smul_smul]
  suffices (root z)⁻¹ * ((root z)⁻¹ * ((root z)⁻¹ * (root z)⁻¹)) * z^2 = 1 by
    rw [this,one_smul]
  field_simp [root_ne hz]
  rw [show (4:ℕ) = 2*2 by rfl, pow_mul,root_sq]

variable [MetricSpace Y]

def OK (play : Controls X Q → Y) (a : Controls X Q) (b : ℝ) : Prop :=
  valid a ∧ dist (play a) (play 1) ≤ b

namespace Lens
variable [WSpace Y] {play : Controls X Q → Y} {k C : ℝ} (l : Lens k C play)
include l

lemma mul {a b s t} (ha : OK play a s) (hb : OK play b t) :
    OK play (a*b) (s+t) := by
  refine ⟨fun x q => ?_, ?_⟩
  · simp [ha.1 x q,hb.1 x q]
  · apply (dist_triangle _ (play a) _).trans
    rw [l.left a b ha.1 hb.1, add_comm]
    exact add_le_add ha.2 hb.2

private lemma tail_control {f : Q → ℂ → Block} {B L : ℝ} (bh : 0 ≤ B)
    (big : k + (2*B+2000) + 2 ≤ L)
    (p : ∀ q, Peel (f q) (Real.exp B))
    {z : X → ℂ} (hi : ∀ x, ‖z x‖ ≤ 2 * Real.exp (-L)) :
    OK play (fun x q => (p q).tail (z x / Peel.shrink B)) C := by
  have h (x) : ‖z x / Peel.shrink B‖ ≤ Real.exp (-k) := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (Peel.shrink_pos _).le,
      div_le_iff₀ (Peel.shrink_pos _)]
    calc
      _ ≤ 2 * Real.exp (-L) := hi x
      _ ≤ Real.exp 1 * Real.exp (-L) := by gcongr; linarith [Real.add_one_le_exp 1]
      _ ≤ _ := by rw [Peel.shrink, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; linarith
  constructor
  · exact fun x q => (p q).tail_det bh _ ((h x).trans
      (Real.exp_le_one_iff.mpr (by linarith [l.one_le])))
  · exact l.tiny _ _ h (fun q => (p q).tail_zero) (fun q => (p q).tail_det bh)
      (fun q => (p q).tail_tiny bh) (fun q => (p q).tail_hol bh)

private lemma near_control {f : Q → ℂ → Block} {B L : ℝ} (bh : 0 ≤ B)
    (big : k + (2*B+2000) + 2 ≤ L)
    (p : ∀ q, Peel (f q) (Real.exp B))
    {z : X → ℂ} (lo : ∀ x, Real.exp (-L) ≤ ‖z x‖)
    (hi : ∀ x, ‖z x‖ ≤ 2 * Real.exp (-L)) :
    OK play (fun x q => f q (z x)) (C + 500 * (L/k+1)) := by
  have k1 := l.one_le
  have zn (x) : z x ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le (lo x))
  have z1 (x) : ‖z x‖ ≤ 1/4 := by
    apply (hi x).trans
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp L]
  have s : OK play (fun x _ => sl (z x)) (100 * (L/k+1)) :=
    ⟨fun x _ => sl_det (zn x), l.label L _ (by linarith) (fun x => sl_det (zn x))
      (fun x => sl_bd (lo x) ((z1 x).trans (by norm_num)))⟩
  have u (i) : OK play (fun _ q => (p q).u i) 0 := by
    refine ⟨fun _ q => (p q).special i, ?_⟩
    rw [l.free _ (fun q => (p q).special i) (fun q => (p q).unitary i),dist_self]
  have g : OK play (fun _ q => (p q).g 0) (100 * (L/k+1)) :=
    ⟨fun _ q => (p q).det _ (by norm_num), l.ghost L _ (by linarith)
      (fun q => (p q).det _ (by norm_num))
      (fun q => ((p q).bound _ (by norm_num)).trans (Real.exp_le_exp.mpr (by linarith)))⟩
  have h := l.mul g (l.tail_control bh big p hi)
  have h := l.mul (l.mul h s) (u 0)
  have h := l.mul (l.mul h s) (u 1)
  have h := l.mul (l.mul h s) (u 2)
  have h := l.mul (l.mul h s) (u 3)
  convert h using 1
  · funext x q
    exact (p q).factor (zn x) (z1 x)
  · ring

variable {τ : ℍ} {p : Q → Row} {h : ℝ}

theorem rough (g : Gate) (yt : 1/2 ≤ τ.im) (hn : 0 ≤ h)
    (hp : ∀ q, Guard τ h (arg τ (p q + p q)))
    {z : X → ℂ} (hz : ∀ x, Guard τ h (z x)) :
    dist (play (prismat g τ p z)) (play 1) ≤
      toll g C / 4 * ((τ.im + h)/k + √(width X)) := by
  have y : 1/2 ≤ τ.im + h := by linarith
  have k1 := l.one_le
  have c1 := l.budget
  have G := g.pos
  have kp : 0 < k := by linarith
  apply (l.global_bd (g.C * (τ.im + h)) _ (mul_nonneg G.le (by linarith))
    (prismat_valid g (fun q => (away_iff ..).mp (hp q).away) (fun x => (hz x).away))
    (fun x q => g.bound _ yt _ _ _ hn (hp q) (hz x))).trans
  unfold toll
  rw [mul_add,mul_add _ (_ / k)]
  apply add_le_add
  · rw [← mul_div_assoc, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ kp.le
    nlinarith
  · gcongr; linarith

lemma knot_shift (p : Q → Row) (n : X → IntRow) (c : Row) :
    dist (play (knot p n)) (play (knot (fun q => p q - c) n)) ≤ 100 := by
  have e : knot p n = knot (fun q => p q - c) n * knot (fun _ => c) n := by
    funext x q
    exact (congrArg (phased (n x)) (sub_add_cancel (p q) c)).symm.trans (phased_add ..)
  rw [e,l.left _ _ (knot_valid _ _) (knot_valid _ _)]
  unfold knot
  simpa using l.label 0 (fun x => phased (n x) c) le_rfl (fun x => det_phased ..)
    (fun x => by simpa using norm_phased (n x) c)

lemma hole (g : Gate) (yt : 1/2 ≤ τ.im) (hn : 0 ≤ h)
    (hp : ∀ q, Guard τ h (arg τ (p q + p q)))
    {L} (large : toll g C * (τ.im + h + k) ≤ L)
    {z : X → ℂ} (hz : ∀ x, Guard τ L (z x))
    {n : X → IntRow} (near : ∀ x, dist (z x) (lat τ (n x)) ≤ 2 * Real.exp (-L))
    (c : Row) :
    dist (play (prismat g τ p z)) (play (knot (fun q => p q - c) n)) ≤
      toll g C * (L/k) := by
  let w (x) := z x - lat τ (n x)
  have v (q) : Valid (p q) := (away_iff ..).mp (hp q).away
  have a (x) : Away τ (w x) := fun m e =>
    (hz x).away (m + n x) (by rw [lat_add, ← e]; exact (sub_add_cancel ..).symm)
  have e : prismat g τ p z = knot p n * prismat g τ p w := by
    simpa [w] using prismat_lattice g n v a
  apply (dist_triangle _ (play (knot p n)) _).trans
  rw [e, l.left _ _ (knot_valid _ _) (prismat_valid g v a)]
  have k1 := l.one_le
  have c1 := l.budget
  have G := g.pos
  have b : 0 ≤ g.C * (τ.im + h) := mul_nonneg G.le (by linarith)
  have big : k + (2 * (g.C * (τ.im + h)) + 2000) + 2 ≤ L := by
    apply le_trans _ large
    unfold toll
    nlinarith
  have ok := l.near_control b big (fun q => g.peel _ yt _ _ hn (hp q))
    (z := w) (fun x => by simpa [w,dist_eq_norm] using hz x (n x))
    (fun x => by simpa [w,dist_eq_norm] using near x)
  apply (add_le_add ok.2 (l.knot_shift p n c)).trans
  have r : 1 ≤ L/k := (le_div_iff₀ (by linarith : 0 < k)).mpr (by linarith)
  unfold toll
  nlinarith

lemma baseDisk (g : Gate) {x : X → Row} (hp : ∀ q, Valid (p q)) (hx : ∀ i, Off (x i))
    (t : ℂ → ℍ) (tc : ContinuousOn (fun z => (t z : ℂ)) (closedBall 0 1))
    (td : DifferentiableOn ℂ (fun z => (t z : ℂ)) (ball 0 1)) :
    ∃ loop : C(Circle, Y), (∀ z : Circle, loop z = play (chart g (t z) p x)) ∧
      wCenter loop = play (chart g (t 0) p x) := by
  apply l.holo (fun z => chart g (t z) p x)
  · exact fun z _ => prismat_valid g hp (fun i => (away_iff ..).mpr (hx i))
  · intro i q a b z hz
    have c := g.holBase _ _ (hp q) (hx i) (t z) a b
    have r := c.continuousAt.comp_continuousWithinAt (f := fun z => (t z : ℂ)) (tc z hz)
    simpa [Function.comp_def,chart,prismat,coord] using r
  · intro i q a b z hz
    have c := g.holBase _ _ (hp q) (hx i) (t z) a b
    have r := c.comp_differentiableWithinAt z (td z hz)
    simpa [Function.comp_def,chart,prismat,coord] using r

variable [Space Y]

omit l [WSpace Y] in
private lemma chord_bound (x : Y) (r : ℝ) : Geoconvex {y | dist x y ≤ r} := by
  intro a ha b hb t
  change dist x a ≤ r at ha
  change dist x b ≤ r at hb
  have h := dist_chord_le x x a b t
  rw [chord_same] at h
  exact h.trans (by nlinarith [t.property.1,t.property.2])

/-- DiskExit loop hits `knot` on success, identity on failure. -/
theorem quantum (g : Gate) (yt : 1/2 ≤ τ.im) (hn : 0 ≤ h)
    (hp : ∀ q, Guard τ h (arg τ (p q + p q)))
    {z : X → ℂ} (hz : ∀ x, Guard τ h (z x))
    {L} (large : toll g C * (τ.im + h + k) ≤ L)
    {B ε} (P : DiskExit.SimultaneousExit X τ (Real.exp (-L)) z B ε)
    (c : Row) :
    dist (play (prismat g τ p z))
        (wCenter (P.loop (fun n => play (knot (fun q => p q - c) n)) (play 1))) ≤
      toll g C * (L/k + √(width X) * ε) := by
  have t1 := toll_ge g l.budget
  have k1 := l.one_le
  have kp : 0 < k := by linarith
  have t0 : 0 ≤ toll g C := by linarith
  have yl : τ.im + h + k ≤ L :=
    (le_mul_of_one_le_left (by linarith) t1).trans large
  have hl : Real.exp (-L) ≤ Real.exp (-h) := Real.exp_le_exp.mpr (by linarith)
  have v (q) : Valid (p q) := (away_iff ..).mp (hp q).away
  have guard (u) (hu : u ∈ closedBall (0 : ℂ) 1) (x) : Guard τ L (P.d u x) :=
    fun n => (le_min le_rfl (hl.trans (hz x n))).trans (P.lower u hu x n)
  let f (u) := prismat g τ p (P.d u)
  have d (x q a b u) (hu : u ∈ closedBall (0 : ℂ) 1) :
      DifferentiableAt ℂ (fun t => f t x q a b) u :=
    (g.hol _ _ _ (v q) (guard u hu x).away a b).comp
      (g := fun w => (g.G τ (p q) w) a b) (f := fun w => P.d w x) u (P.hol x u hu).differentiableAt
  obtain ⟨loop,e,w⟩ := l.holo f
    (fun u hu => prismat_valid g v (fun x => (guard u hu x).away))
    (fun x q a b u hu => (d x q a b u hu).continuousAt.continuousWithinAt)
    (fun x q a b u hu => (d x q a b u (ball_subset_closedBall hu)).differentiableWithinAt)
  dsimp only [f] at w
  rw [P.zero] at w
  rw [← w]
  apply (dist_wCenter_le ..).trans
  let s (u : Circle) := toll g C * (L/k + √(width X) * P.q u)
  have sc : Continuous s :=
    continuous_const.mul (continuous_const.add (continuous_const.mul P.continuous_q))
  refine le_trans (integral_mono (loop_integrable
    (loop.continuous.dist (ContinuousMap.continuous _))) (loop_integrable sc) ?_) ?_
  · intro u
    dsimp only
    rw [e]
    have gu := guard u (sphere_subset_closedBall u.property)
    apply P.of_loop (R := fun y => dist (play (f u)) y ≤ s u) (chord_bound _ _)
    · intro good
      apply (l.hole g yt hn hp large gu (fun x => (P.near u good x).le) c).trans
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (Real.sqrt_nonneg _) (P.nonneg u))) t0
    · intro bad
      apply (l.rough g yt (by linarith : 0 ≤ L)
        (fun q n => hl.trans (hp q n)) gu).trans
      rw [div_mul_eq_mul_div, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ t0
      rw [add_div, div_right_comm (_ + _)]
      apply add_le_add
      · gcongr; linarith
      · rw [div_eq_mul_one_div]
        gcongr
  · unfold s
    rw [integral_const_mul, integral_add (integrable_const _)
      ((loop_integrable P.continuous_q).const_mul _), integral_const, integral_const_mul]
    simp
    gcongr
    exact P.small

end Lens
end OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Quadrilateral
section

/-!
# Quadrilaterals of elliptic return maps

The four tests compare a direct path with a path through a third point
and add an edge returning to the starting point. An initial state
compatible with each edge is fixed by the composite.
-/

section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

open Return Filter CAT
open scoped MatrixGroups Topology

/-- Shift a brush to rotor coordinates. -/
def rotorRotation (b : BoundaryRotation Deck) : BoundaryRotation GaussianGL where
  a := b.a
  g := fun z => cayley (b.g z)
  finite := (b.finite.image cayley).subset (by rintro _ ⟨z, rfl⟩; exact ⟨_, ⟨z, rfl⟩, rfl⟩)
  locally z h := (b.locally z h).mono fun _ => congrArg cayley

@[simp] lemma rotorRotation_a (b : BoundaryRotation Deck) : (rotorRotation b).a = b.a := rfl
@[simp] lemma rotorRotation_g (b : BoundaryRotation Deck) (z : Circle) :
    (rotorRotation b).g z = cayley (b.g z) := rfl

lemma rotorRotation_run {X : Type*} [MetricSpace X] [Space X] [WSpace X]
    (b : BoundaryRotation Deck) (act : GaussianGL → X → X) (x : X) :
    (rotorRotation b).run act x = b.run (fun g => act (cayley g)) x := rfl

variable {ι : Type*}

def arcTree (p : ι → BoundaryRotation Deck) : RotationTree ι GaussianGL :=
  .brush (fun i => rotorRotation (p i))

/-- Direct path, leg 1, leg 2, and back. -/
def quad (p q r t : ι → BoundaryRotation Deck) : RotationTree ι GaussianGL :=
  (arcTree t).comp ((arcTree p).mix ((arcTree r).comp (arcTree q)) (fun _ => halfTime))

/-- An internal family of tile returns between two points in the compact region. -/
def Arc (U : Ultrafilter ι) (S : Set SL(2, ℤ)) (H Y δ : ι → ℝ)
    (a b : ι → CompactRegion) (p : ι → BoundaryRotation Deck) : Prop :=
  ∀ᶠ i in U, Nonempty (TileReturn S (H i) (Y i) (δ i) (a i) (b i) (p i))

def FitsAt (U : Ultrafilter ι) (s : RotationTree ι GaussianGL → Prop)
    (S : Set SL(2, ℤ)) (H Y δ : ι → ℝ) : Prop :=
  ∀ (a b : ι → CompactRegion) (p q r t : ι → BoundaryRotation Deck),
    Arc U S H Y δ (fun _ => regionI) b p →
    Arc U S H Y δ (fun _ => regionI) a q →
    Arc U S H Y δ a b r →
    Arc U S H Y δ b (fun _ => regionI) t →
    s (quad p q r t)

def Fits (U : Ultrafilter ι) (s : RotationTree ι GaussianGL → Prop) : Prop :=
  ∀ (S : Set SL(2, ℤ)), S.Finite → 1 ∈ S →
  ∃ H Y : ι → ℝ, Tendsto H U atTop ∧ Tendsto (fun i => Y i / H i) U atTop ∧
    ∀ δ : ι → ℝ, (∀ i, 0 < δ i) → Tendsto δ U (𝓝 0) → FitsAt U s S H Y δ

variable {X : Type*} [MetricSpace X] [Space X] [WSpace X]

lemma arcTree_run (p : ι → BoundaryRotation Deck) (i : ι) (act : GaussianGL → X → X) (x : X) :
    (arcTree p).run i act x = (p i).run (fun g => act (cayley g)) x := by
  rw [arcTree, RotationTree.brush_run, rotorRotation_run]

lemma limited_arcTree (ok : (ι → GaussianGL) → Prop) (p : ι → BoundaryRotation Deck) :
    (arcTree p).Limited ok ↔ ∀ z : ι → Circle, ok (fun i => cayley ((p i).g (z i))) := by
  rw [arcTree, RotationTree.limited_brush]; rfl

lemma quad_run (p q r t : ι → BoundaryRotation Deck) (i : ι) (act : GaussianGL → X → X) (x : X) :
    (quad p q r t).run i act x =
    let f := fun g : Deck => act (cayley g)
    (t i).run f (chord ((p i).run f x) ((r i).run f ((q i).run f x)) halfTime) := by
  simp only [quad, RotationTree.comp_run, RotationTree.mix_run, arcTree_run]

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.Comparison
section

/-! # Metric comparison for elliptic returns

Label `i:X` has elliptic coordinate `x i`. Screen is the extra
dyadic grid pair. Temperatures labels 0, screen 1.

On ℍ we would like an arena-valued W-holomorphic function. Desired
value at τ: a center formed by lattice exits (portrait). We allow
any good modular chart γ (imaginary part Y≥1/2); run elliptic
coordinates there, reading screen plus nearest integer pair (back
in original coordinates, then mod grid side).
No choice needed: instead we state existence of a defect `D τ a`
with properties as if distance from a point in an extension.
`disk` is as if that point were W-holomorphic.
`exacting` says all those portraits have low defect (given exits
close enough), at cost from `tariff` plus failures.

`HasComparison` asserts the uniform statement for any MatrixAction; input x
off lattice, level d. This abstracts what we need from quantum
theta. DiskExit existence itself is separate. -/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist

open UpperHalfPlane Filter
open scoped Topology

open CAT MeasureTheory Metric
open scoped MatrixGroups unitInterval

abbrev Screen (n : ℕ) := Chip n (Fin 2)

def digit (n : ℕ) (i : IntRow) : Screen n := fun r => (i r : ℤ)

lemma digit_zero (n) : digit n 0 = 0 := by ext; simp [digit]

def tariff (τ : ℍ) (n d : ℕ) : ℝ := τ.im + (4 + n + Real.log d)

def reticle {X : Type} (n : ℕ) (γ : SL(2, ℤ)) (j : X → IntRow) (xa : X × Screen n) :
    Screen n := xa.2 + digit n (shift γ⁻¹ (j xa.1))

variable {X : Type} [Alphabet X]

def reading (A : StateSpace) (n : ℕ) (γ : SL(2, ℤ)) (j : X → IntRow) : A (X × Screen n) :=
  A.read (reticle n γ j) 1

lemma reading_zero (A : StateSpace) (n : ℕ) (γ : SL(2, ℤ)) :
    reading A n γ (0 : X → IntRow) = A.read Prod.snd 1 := by
  have h : reticle n γ (0 : X → IntRow) = Prod.snd := by
    funext
    simp [reticle, shift, digit_zero]
  rw [reading,h]

def portrait (A : StateSpace) (n : ℕ) (γ : SL(2, ℤ))
    {τ r z B ε} (P : DiskExit.SimultaneousExit X τ r z B ε) : A (X × Screen n) :=
  wCenter (P.loop (reading A n γ) (reading A n γ 0))

structure Proxy (A : StateSpace) (k K : ℝ) (n d : ℕ) (x : X → Row) where
  D : ℍ → A (X × Screen n) → ℝ
  nonneg (τ) (a) : 0 ≤ D τ a
  upper (τ) (a b) : D τ a ≤ D τ b + dist b a
  lower (τ) (a b) : dist a b ≤ D τ a + D τ b
  convex (τ) (a b) (t : I) :
    D τ (chord a b t) ≤ (1 - (t : ℝ)) * D τ a + t * D τ b
  disk (t : ℂ → ℍ) (tc : ContinuousOn (fun z => (t z : ℂ)) (closedBall 0 1))
    (td : DifferentiableOn ℂ (fun z => (t z : ℂ)) (ball 0 1))
    (u : C(Circle, A (X × Screen n))) :
    Continuous (fun z : Circle => D (t z) (u z)) ∧
      D (t 0) (wCenter u) ≤ ∫ z : Circle, D (t z) (u z) ∂circleMeasure
  rough (τ : ℍ) (γ : SL(2, ℤ)) (ht : 1/2 ≤ (γ • τ).im) :
    D τ (A.read Prod.snd 1) ≤ K * (tariff (γ • τ) n d / k + √(width X))
  exacting (τ : ℍ) (γ : SL(2, ℤ)) (ht : 1/2 ≤ (γ • τ).im)
    {L : ℝ} (large : K * (tariff (γ • τ) n d + k) ≤ L)
    {B ε : ℝ} (P : DiskExit.SimultaneousExit X (γ • τ) (Real.exp (-L))
      (fun i => arg (γ • τ) (move γ (x i))) B ε) :
    D τ (portrait A n γ P) ≤
      K * (L/k + √(width X) * ε)

def HasComparison : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 1 ≤ K ∧
    ∀ (A : StateSpace) (k : ℝ), MatrixAction A k C →
      ∀ (n d : ℕ) (X : Type) [Alphabet X] (x : X → Row),
        0 < d → (∀ i, Off (x i)) → (∀ i, Level d (x i)) →
          Nonempty (Proxy A k K n d x)

end OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.Fourier
section

/-! # Fourier comparison of phases and translations

Choose frequencies for the meromorphic gate given by symplectic
pairing with the dyadic screen (plus constant for nondegeneracy).
Up to cheap factors acting purely on the extra bit, and after Fourier
rotation, the knot phases for lattice exits are translations of the screen.
Mask identifies those translations exactly with classical reading
knots via a Link, also the resulting portraits.

Use classical StateSpace space and final quantum Room space (screen
plus one bit); glue along the mask Link (embedded via padding and
Fourier). Thus D is inter-space distance to the theta point;
it has W comparison by center coherence of this gluing. Its
cost to a portrait equals precisely the quantum-picture cost,
estimated by the quantum knot lemma (`Lens.quantum`).

Uses the reading law for second factor. Assumes availability of a
Lens for playing block gates in matrix actions. -/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist

open UpperHalfPlane Filter
open scoped Topology

namespace Reflection
open scoped Matrix MatrixGroups

/-! ## Knots after modular motion are characters -/

variable {n : ℕ}

def raw (q : Screen n) : Row := fun i => Bits.frac (q i)

/-- Tiny shift for nondegeneracy at half points. -/
def offset (n : ℕ) : Row := fun i => if i = 0 then 1 / (3 * 2^n) else 0

def freq (q : Screen n) : Row := raw q + offset n

lemma clearFreq (q : Screen n) :
    (3 * 2^n : ℕ) • (freq q + freq q) = inc ![6 * (q 0).val + 2, 6 * (q 1).val] := by
  ext i
  fin_cases i <;> simp [inc, freq, offset, raw, Bits.frac, nsmul_eq_mul] <;> field_simp <;> ring

lemma legal (q : Screen n) : Valid (freq q) := by
  intro m e
  have h := clearFreq q
  rw [e, ← inc_nsmul] at h
  have h' := congrFun h 0
  simp only [inc, Int.cast_inj, Matrix.cons_val_zero,
    Pi.smul_apply, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at h'
  rw [mul_assoc] at h'
  omega

def wedge (i : Screen n × Fin 2) (b : Screen n) : Bits n :=
  let w := i.1 0 * b 1 - i.1 1 * b 0
  if i.2 = 0 then -w else w

def χ (i : Screen n × Fin 2) (b : Screen n) : ℂ :=
  ZMod.stdAddChar (wedge i b)

lemma χ_zero (i : Screen n × Fin 2) : χ i 0 = 1 := by simp [χ,wedge]

lemma χ_add (i : Screen n × Fin 2) (a b : Screen n) :
    χ i (a + b) = χ i a * χ i b := by
  have w : wedge i (a+b) = wedge i a + wedge i b := by
    simp only [wedge,Pi.add_apply]
    split <;> ring
  rw [χ,w]
  exact ZMod.stdAddChar.map_add_eq_mul _ _

lemma χ_sep (u : Fin 2) (q r : Screen n)
    (h : ∀ b, χ (q,u) b = χ (r,u) b) : q = r := by
  have h' (b) := ZMod.injective_stdAddChar (h b)
  have c := h' ![0,1]
  have d := h' ![1,0]
  ext i
  by_cases e : u = 0 <;> simp [wedge,e] at c d <;> fin_cases i <;> assumption

lemma phase_move (γ : SL(2, ℤ)) (m) (v) :
    phase m (move γ v) = phase (shift γ⁻¹ m) v := by
  unfold phase
  congr 2
  simp [move, shift, Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.adjugate_fin_two]
  ring

lemma phased_move (γ : SL(2, ℤ)) (m) (v) :
    phased m (move γ v) = phased (shift γ⁻¹ m) v := by
  unfold phased
  rw [← move_neg, phase_move, phase_move]

lemma χ_phase (m) (q : Screen n) :
    phased m (raw q) =
      Matrix.diagonal (fun i => χ (q,i) (-(digit n m))) := by
  let z : ℤ := (q 0).val * m 1 - (q 1).val * m 0
  have w : wedge (q,0) (-(digit n m)) = z := by
    simp [wedge, digit, z]
    ring
  have w' : wedge (q,1) (-(digit n m)) = ((-z : ℤ) : Bits n) := by
    simp [wedge, digit, z]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phased,χ,w,w', -Int.cast_neg, ZMod.stdAddChar_coe]
  all_goals
    rw [phase]
    congr 1
    simp [raw,Bits.frac,z,-ZMod.natCast_val]
    ring

/-! ## Playing -/

open CAT Circuit ComplexGL Metric
variable {X Q : Type}

open scoped Classical in
def prism (a : Block) : ComplexGL (Fin 2) :=
  if h : a.det = 1 then Matrix.SpecialLinearGroup.toGL ⟨a,h⟩ else 1

lemma prism_val {a} (h : a.det = 1) : (prism a).val = a := by rw [prism,dite_eq_left h]; rfl

lemma prism_inv {a} (h : a.det = 1) : (prism a)⁻¹.val = a.adjugate := by
  rw [prism,dite_eq_left h]; rfl

def panel [Fintype Q] [DecidableEq Q] (a : Controls X Q) : X → ComplexGL (Q × Fin 2) :=
  fun i => block (fun q => prism (a i q))

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)

section
variable [Fintype Q] [DecidableEq Q]

lemma panel_one : panel (1 : Controls X Q) = 1 := by
  funext x
  have p : prism 1 = 1 := Units.ext (prism_val (Matrix.det_one))
  rw [panel, show (fun q => prism ((1 : Controls X Q) x q)) = 1 from funext (fun _ => p),
    map_one]
  rfl

variable [Alphabet X] [Alphabet Q]

def play (a : Controls X Q) : T.Room X (Q × Fin 2) :=
  T.turn (panel a) (T.screen _ (A.anchor X 0) 1)

lemma play_one : play T (1 : Controls X Q) = T.screen _ (A.anchor X 0) 1 := by
  rw [play,panel_one,T.turn_one]
end

/-! ## Fourier -/

def tones (n : ℕ) (γ : SL(2, ℤ)) (q : Screen n) : Row :=
  move γ (freq q) - move γ (offset n)

def code (n : ℕ) (γ : SL(2, ℤ)) (j : X → IntRow) : X → Screen n :=
  fun i => -digit n (shift γ⁻¹ (j i))

lemma χ_panel (n : ℕ) (γ : SL(2, ℤ)) (j : X → IntRow) (i : X) :
    (panel (knot (tones n γ) j) i).val =
      Matrix.diagonal (fun a => χ a (code n γ j i)) := by
  have e (q : Screen n) :
      phased (j i) (tones n γ q) =
        Matrix.diagonal (fun u => χ (q,u) (code n γ j i)) := by
    rw [tones, freq, move_add, add_sub_cancel_right, phased_move, χ_phase]
    rfl
  ext ⟨q,u⟩ ⟨r,v⟩
  rw [panel, block_apply, prism_val (knot_valid _ _ i _), knot, e]
  simp [Matrix.diagonal_apply,ite_and]

variable [Alphabet X]

def lift (U : ComplexGL (Screen n × Fin 2)) (a : T.Room X (Screen n)) :
    T.Room X (Screen n × Fin 2) :=
  T.turn (fun _ => U) (T.pad (Fin 2) a 1)

section Link
variable {R S H : Type*} [MetricSpace R] [MetricSpace S] [MetricSpace H]
  [Space R] [Space S] [Space H] [WSpace R] [WSpace S] [WSpace H]
  (L : MatrixAction.Link R S)

def forward {u : R → H} (hu : Isometry u) (wu : WMap u) : MatrixAction.Link H S where
  Rel h s := ∃ r, L.Rel r s ∧ u r = h
  dist_eq := by
    rintro _ _ _ _ ⟨_,l,rfl⟩ ⟨_,m,rfl⟩
    exact (hu.dist_eq ..).trans (L.dist_eq l m)
  chord := by
    rintro _ _ _ _ ⟨_,l,rfl⟩ ⟨_,m,rfl⟩ t
    exact ⟨_,L.chord l m t,hu.map_chord ..⟩
  center := by
    intro a b h
    choose r l hr using h
    have c : Continuous r := hu.isEmbedding.isInducing.continuous_iff.mpr
      ((show u ∘ r = a from funext hr).symm ▸ a.continuous)
    exact ⟨_,L.center (a := ⟨r,c⟩) l,wu.map _ _ hr⟩

structure Gap where
  d : R → S → ℝ
  cont : Continuous (Function.uncurry d)
  nonneg (a b) : 0 ≤ d a b
  upper (a b c) : d a b ≤ d a c + dist c b
  lower (a b c) : dist b c ≤ d a b + d a c
  tied (a : R) {r s} : L.Rel r s → d a s = dist a r
  convex (a b c) (t : unitInterval) :
    d a (chord b c t) ≤ (1 - (t : ℝ)) * d a b + t * d a c
  center (u : C(Circle,R)) (v : C(Circle,S)) :
    d (wCenter u) (wCenter v) ≤ ∫ z, d (u z) (v z) ∂circleMeasure

lemma gap_exists {r s} (hrs : L.Rel r s) : Nonempty (Gap L) := by
  let Z := {p : R × S // L.Rel p.1 p.2}
  have : Nonempty Z := ⟨⟨(r,s),hrs⟩⟩
  let f (p : Z) := p.val.1
  let g (p : Z) := p.val.2
  have hf : Isometry f := Isometry.of_dist_eq fun p q => by
    rw [Subtype.dist_eq, Prod.dist_eq, ← L.dist_eq p.property q.property, max_self]
  have hg : Isometry g := Isometry.of_dist_eq fun p q =>
    (L.dist_eq p.property q.property).symm.trans (hf.dist_eq p q)
  have : Space Z := Geoconvex.of_range (by
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ t
    exact ⟨⟨(_, _), L.chord p.property q.property t⟩,rfl⟩) hf
  exact ⟨{
    d := Glue.jump hf hg
    cont := Glue.continuous_jump hf hg
    nonneg := fun _ _ => dist_nonneg
    upper a b c := by
      rw [← (toGlueR_isometry hf hg).dist_eq c b]
      exact dist_triangle ..
    lower a b c := by
      rw [← (toGlueR_isometry hf hg).dist_eq b c]
      exact dist_triangle_left ..
    tied a _ _ p := Glue.jump_right hf hg a ⟨(_, _),p⟩
    convex a b c t := by simpa using Glue.jump_chord hf hg a a b c t
    center := Glue.jump_center hf hg (fun w =>
      ⟨⟨(_, _),L.center (fun z => (w z).property)⟩,rfl,rfl⟩)
  }⟩
end Link

lemma matchLink (n)
    (snd : A.read Prod.snd 1 = (Wiring.pack (A.anchor X 0) (A.anchor (Screen n) 1))) :
    ∃ L : MatrixAction.Link (T.Room X (Screen n × Fin 2)) (A (X × Screen n)),
      ∀ (γ : SL(2, ℤ)) (j : X → IntRow),
        L.Rel (play T (knot (tones n γ) j)) (reading A n γ j) := by
  obtain ⟨U,hu,W⟩ := ComplexGL.char_conj (χ (n := n)) χ_zero χ_add χ_sep
  obtain ⟨L,l⟩ := T.mask X (Screen n) zero_le_one
  have iso : Isometry (lift T (X := X) U) :=
    (T.isometry_turn (fun _ => U)).comp (T.isometry_pad X _ _ 1)
  have wm : WMap (lift T (X := X) U) :=
    (T.w_turn (fun _ => U)).comp (T.w_pad X _ _ 1)
  refine ⟨forward L iso wm, ?_⟩
  intro γ j
  let b := code n γ j
  have state :
      run (shear b).symm (show A (X × Screen n) from Wiring.pack (A.anchor X 0) (A.anchor (Screen n) 1)) = reading A n γ j := by
    rw [← snd, A.run_read _ _ zero_le_one, Equiv.symm_symm, reading]
    congr 2
    funext p
    simp [reticle, b, code]
  rw [← state]
  letI : Alphabet (GateSystem.pair X (Screen n)) := inferInstanceAs (Alphabet (X × Screen n))
  refine ⟨_,l _ _ (by erw [← A.anchor_prod, A.run_anchor]),?_⟩
  have pnl :
      panel (knot (tones n γ) j) =
        (fun _ => U) * (fun i => (perm (Equiv.addRight (b i))).kronecker 1) *
        (fun _ => U⁻¹) :=
    funext fun i => W _ _ (χ_panel n γ j i)
  rw [lift, T.pad_turn, T.pad_screen, play, pnl, T.turn_mul, T.turn_mul,
    T.turn_screen_const _ _ hu.inv]

omit [Alphabet X] in
lemma knot_zero (p : Q → Row) : knot p (0 : X → IntRow) = 1 := by
  funext i q
  simp [knot, phased, phase, Matrix.one_fin_two]

/-! ## Budgets in tall charts -/

def depth (n d : ℕ) := (4 : ℝ) + n + Real.log d

lemma depth_lower {d : ℕ} (hd : 0 < d) (n) :
    0 ≤ depth n d ∧
      2 * d ≤ Real.exp (depth n d) ∧
      2 * (3 * 2^n) ≤ Real.exp (depth n d) := by
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have n2 : 2^n ≤ Real.exp n := by
    simpa [← Real.exp_nat_mul] using
      pow_le_pow_left₀ (by norm_num) (show 2 ≤ Real.exp 1 by
        linarith [Real.add_one_le_exp 1]) n
  have six : 6 ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num,Real.exp_add]
    nlinarith [Real.add_one_le_exp 2]
  rw [depth, Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
  refine ⟨by linarith [Real.log_nonneg d1], ?_, ?_⟩
  · gcongr
    exact le_trans (by linarith) (le_mul_of_one_le_right (Real.exp_pos 4).le
      (Real.one_le_exp (by positivity)))
  · rw [show 2 * (3 * (2:ℝ)^n) = 6 * 2^n * 1 by ring]
    gcongr

omit [Alphabet X] in
lemma guarded (n : ℕ) {d : ℕ} {x : X → Row}
    (hd : 0 < d) (hx : ∀ i, Off (x i)) (lev : ∀ i, Level d (x i))
    (γ : SL(2, ℤ)) {τ : ℍ} (ht : 1/2 ≤ τ.im) :
    (∀ q : Screen n, Guard τ (depth n d)
      (arg τ (move γ (freq q) + move γ (freq q)))) ∧
    (∀ i : X, Guard τ (depth n d) (arg τ (move γ (x i)))) := by
  constructor
  · intro q
    rw [← move_add]
    have off : Off (freq q + freq q) := legal q
    have lvl : Level (3 * 2^n) (freq q + freq q) := ⟨_,clearFreq q⟩
    exact Off.guard ht (off.move' γ) (lvl.move' γ)
      (by positivity) (by push_cast; exact (depth_lower hd n).2.2)
  · exact fun i => Off.guard ht ((hx i).move' γ) ((lev i).move' γ)
      hd (depth_lower hd n).2.1

/-! ## Putting it together -/

theorem build (g : Gate) {C : ℝ} (n : ℕ)
    (l : Lens k C (play T (X := X) (Q := Screen n)))
    (snd : A.read Prod.snd 1 = (Wiring.pack (A.anchor X 0) (A.anchor (Screen n) 1)))
    {d} {x : X → Row} (hd : 0 < d)
    (hx : ∀ i, Off (x i)) (lev : ∀ i, Level d (x i)) :
    Nonempty (Proxy A k (toll g C) n d x) := by
  obtain ⟨L,kn⟩ := matchLink T n snd
  have tied := kn 1 0
  rw [reading_zero,knot_zero] at tied
  obtain ⟨M⟩ := gap_exists L tied
  let θ (τ : ℍ) := play T (chart g τ (@freq n) x)
  have mov (τ) (γ : SL(2, ℤ)) :
      θ τ = play T (chart g (γ • τ) (move γ ∘ freq) (move γ ∘ x)) := by
    rw [chart_modular g γ τ legal hx]
  refine ⟨{
    D := fun τ => M.d (θ τ)
    nonneg := fun _ => M.nonneg _
    upper := fun _ => M.upper _
    lower := fun _ => M.lower _
    convex := fun _ => M.convex _
    disk := ?_
    rough := ?_
    exacting := ?_
  }⟩
  · intro t tc td u
    obtain ⟨v,hv,w⟩ := l.baseDisk g legal hx t tc td
    dsimp only [θ]
    simp_rw [← hv, ← w]
    exact ⟨M.cont.comp (v.continuous.prodMk u.continuous), M.center v u⟩
  · intro τ γ ht
    obtain ⟨hp,hz⟩ := guarded n hd hx lev γ ht
    have H := (depth_lower hd n).1
    rw [mov τ γ,M.tied _ tied]
    apply (l.rough g ht H hp hz).trans
    exact mul_le_mul_of_nonneg_right (by linarith [toll_ge g l.budget])
      (add_nonneg (div_nonneg (by linarith) (by linarith [l.one_le])) (Real.sqrt_nonneg _))
  · intro τ γ ht R large B ε P
    obtain ⟨hp,hz⟩ := guarded n hd hx lev γ ht
    have rel :
        L.Rel (wCenter (P.loop (fun j => play T (knot (tones n γ) j)) (play T 1)))
          (portrait A n γ P) := by
      rw [portrait,reading_zero]
      apply L.center
      exact fun z => L.chord (kn γ (P.n z)) tied _
    rw [mov τ γ,M.tied _ rel]
    exact l.quantum g ht (depth_lower hd n).1 hp hz large P (move γ (offset n))

end Reflection
end OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.Blocks
section

/-! # Block matrix actions for the elliptic twist

Conclude classical proxy `EllipticTwist.HasComparison` from MatrixAction
rules and inputs. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist

open UpperHalfPlane Filter
open scoped Topology

namespace Reflection
open ComplexGL Metric CAT

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X Q : Type} [Fintype Q] [DecidableEq Q]

lemma prism_mul {a b : Block} (ha : a.det = 1) (hb : b.det = 1) :
    prism (a*b) = prism a * prism b := by
  apply Units.ext
  rw [prism_val (by rw [Matrix.det_mul,ha,hb,one_mul]), Units.val_mul, prism_val ha,prism_val hb]

lemma panel_mul {a b : Controls X Q} (ha : valid a) (hb : valid b) :
    panel (a*b) = panel a * panel b := by
  funext x
  rw [Pi.mul_apply,panel,panel,panel,← map_mul]
  exact congrArg ComplexGL.block (funext fun q => prism_mul (ha x q) (hb x q))

lemma block_val (g : Q → ComplexGL (Fin 2)) :
    (block g).val = Matrix.reindex (Equiv.prodComm ..) (Equiv.prodComm ..)
      (Matrix.blockDiagonal fun q => (g q).val) := rfl

lemma reel (f : ℂ → Controls X Q)
    (hf : ∀ z ∈ closedBall (0 : ℂ) 1, valid (f z))
    (hc : ∀ x q a b, ContinuousOn (fun z => f z x q a b) (closedBall 0 1))
    (hd : ∀ x q a b, DifferentiableOn ℂ (fun z => f z x q a b) (ball 0 1)) :
    HolomorphicDisk (fun z => panel (f z)) where
  continuousOn x i j := by
    simp only [panel,block_apply]
    by_cases e : i.1 = j.1
    · simp only [ite_eq_left e]
      exact (hc x i.1 i.2 j.2).congr (fun z hz => by rw [prism_val (hf z hz x i.1)])
    · simp [e]; exact continuousOn_const
  differentiableOn x i j := by
    simp only [panel,block_apply]
    by_cases e : i.1 = j.1
    · simp only [ite_eq_left e]
      exact (hd x i.1 i.2 j.2).congr
        (fun z hz => by rw [prism_val (hf z (ball_subset_closedBall hz) x i.1)])
    · simp [e]
  det z hz x := by
    rw [panel,block_val,Matrix.det_reindex_self,Matrix.det_blockDiagonal]
    exact Finset.prod_eq_one fun q _ =>
      (congrArg Matrix.det (prism_val (hf z hz x q))).trans (hf z hz x q)

open scoped Matrix.Norms.L2Operator in
def bounded (g : ComplexGL Q) (h : ℝ) : Prop :=
  ‖g.val‖ ≤ Real.exp h ∧ ‖g⁻¹.val‖ ≤ Real.exp h

open scoped Matrix.Norms.L2Operator in
lemma bounded_block (g : Q → ComplexGL (Fin 2)) {h : ℝ} (hg : ∀ q, bounded (g q) h) :
    bounded (block g) h := by
  unfold bounded
  rw [← map_inv, block_val, block_val, Matrix.l2_opNorm_reindex, Matrix.l2_opNorm_reindex,
    Matrix.l2_opNorm_blockDiagonal,Matrix.l2_opNorm_blockDiagonal]
  exact ⟨(pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr (fun q => (hg q).1),
    (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr (fun q => (hg q).2)⟩

open scoped Matrix.Norms.Elementwise

lemma bounded_prism {a : Block} {h : ℝ} (ha : a.det = 1) (hb : ‖a‖ ≤ Real.exp h) :
    bounded (prism a) (h+3) := by
  have four : (Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2) * Real.exp h ≤
      Real.exp (h + 3) := by
    rw [add_comm,Real.exp_add]
    gcongr
    simp
    linarith [Real.add_one_le_exp 3]
  rw [bounded,prism_val ha,prism_inv ha]
  have h₁ := (Matrix.norm_le_iff (Real.exp_pos _).le).mp hb
  have h₂ := (Matrix.norm_le_iff (Real.exp_pos _).le).mp ((adjugate_bound a).trans hb)
  exact ⟨(Matrix.l2_opNorm_le_of_entry a h₁).trans four,
    (Matrix.l2_opNorm_le_of_entry a.adjugate h₂).trans four⟩

variable [Alphabet X] [Alphabet Q]

lemma rate (t : ℝ) (g : X → ComplexGL Q) {b : ℝ} (hb : ∀ x, bounded (g x) b) :
    T.bill (A.anchor X t) t g ≤ 2 * b / k :=
  T.bill_anchor_bound t g b (fun x => (hb x).1) (fun x => (hb x).2)

lemma display (a : Controls X Q) :
    dist (play T a) (play T 1) = T.bill (A.anchor X 0) 1 (panel a) := by
  rw [play_one,play,T.bill_eq]

lemma labelCost (h : ℝ) (f : X → Block) (hn : 0 ≤ h)
    (hf : ∀ x, (f x).det = 1) (hb : ∀ x, ‖f x‖ ≤ Real.exp h) :
    dist (play T (Q := Q) (fun x _ => f x)) (play T 1) ≤ 100 * (h/k + 1) := by
  rw [display]
  unfold panel
  simp only [block_const]
  rw [T.bill_right]
  apply (T.bill_ghost_dist _ 1 0 _).trans
  have dist : 2 * |(1 : ℝ) - 0| * √(2 * width (Fin 2)) ≤ 4 := by
    simp [width, -Real.sqrt_mul]
    have : √(2 * Real.log 2) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      constructor
      · norm_num
      · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  apply (add_le_add (rate T 0 _ (fun i => bounded_prism (hf i) (hb i))) dist).trans
  have kp : 0 < k := by linarith [T.one_le_k]
  field_simp
  linarith [T.one_le_k]

lemma ghostCost (h : ℝ) (f : Q → Block) (hn : 0 ≤ h)
    (hf : ∀ q, (f q).det = 1) (hb : ∀ q, ‖f q‖ ≤ Real.exp h) :
    dist (play T (X := X) (fun _ => f)) (play T 1) ≤ 100 * (h/k + 1) := by
  rw [display]
  unfold panel
  rw [T.bill_const _ (A.anchor X 1)]
  apply (rate T 1 _ (fun _ => bounded_block _
    (fun q => bounded_prism (hf q) (hb q)))).trans
  have kp : 0 < k := by linarith [T.one_le_k]
  field_simp
  linarith [T.one_le_k]

lemma globalCost (h : ℝ) (f : Controls X Q) (hn : 0 ≤ h)
    (hf : valid f) (hb : ∀ x q, ‖f x q‖ ≤ Real.exp h) :
    dist (play T f) (play T 1) ≤ 100 * ((h+1)/k + √(width X)) := by
  rw [display]
  apply (T.bill_dist _ (A.anchor X 1) _ _).trans
  rw [A.dist_anchor]
  rw [mul_add (100 : ℝ)]
  apply add_le_add
  · apply (rate T 1 _ (fun x => bounded_block _
      (fun q => bounded_prism (hf x q) (hb x q)))).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith [T.one_le_k])
  · simp
    gcongr
    norm_num

open MatrixAction

private lemma anchor_switch :
    Switchable (A.anchor X 0) 0 id := by
  rw [← A.read_id X le_rfl]
  exact switchable_read _ le_rfl

lemma playback [LocalBound] : Lens k (max 1 (diskBound C₀)) (play T (X := X) (Q := Q)) where
  one_le := T.one_le_k
  budget := le_max_left ..
  left a b ha hb := by
    rw [play_one, play, panel_mul ha hb, T.turn_mul, play, play, (T.isometry_turn _).dist_eq]
  holo f hf hc hd := by
    obtain ⟨v,hv,hc⟩ := T.diskCenter 1 (reel f hf hc hd) (.const _ (A.anchor X 0))
      (fun _ => LocalBound.soft T (by norm_num) (by norm_num) anchor_switch)
    rw [wCenter_const] at hc
    exact ⟨v,hv,hc⟩
  global_bd := globalCost T
  label := labelCost T
  ghost := ghostCost T
  free f hf hu := by
    rw [play_one]
    apply T.turn_screen_const
    apply Uni.block
    intro q
    rw [Uni, prism_val (hf q)]
    exact hu q
  tiny r f hr _ hf hb hd := by
    let g (z : ℂ) (q : Q) := prism (f q z)
    have gv z (hz : z ∈ closedBall 0 1) q : (g z q).val = f q z :=
      prism_val (hf q z (mem_closedBall_zero_iff.mp hz))
    have gd q i j : DifferentiableOn ℂ (fun z => (g z q).val i j) (closedBall 0 1) := by
      apply DifferentiableOn.congr (f := fun z => f q z i j)
      · intro z hz
        exact (hd q z (mem_closedBall_zero_iff.mp hz) i j).differentiableWithinAt
      · intro z hz
        rw [gv z hz]
    have reel : HolomorphicDisk g := ⟨fun q i j => (gd q i j).continuousOn,
      fun q i j => (gd q i j).mono ball_subset_closedBall, fun z hz q => by
        rw [gv z hz, hf q z (mem_closedBall_zero_iff.mp hz)]⟩
    rw [display]
    apply le_trans _ (le_max_right ..)
    apply LocalBound.tiny_reel T (by norm_num) (by norm_num) anchor_switch reel _ hr
    intro z hz q i j
    rw [gv z hz]
    exact Matrix.norm_le_iff (by norm_num) |>.mp
      ((hb q z (mem_closedBall_zero_iff.mp hz)).trans (by norm_num)) i j

open Circuit in
private lemma snd {Y : Type} [Alphabet Y] :
    A.read Prod.snd 1 = (Wiring.pack (A.anchor X 0) (A.anchor Y 1)) := by
  change (A.readRay (fun p : X × Y => id p.2)) 1 = _
  rw [StateSpace.Proof.ray_right A (@id Y), Ray.pack_apply, StateSpace.Proof.ray_const,
    StateSpace.readRay_apply, A.read_id _ (by simp)]
  rfl

end Reflection

theorem HasComparison.of_estimates (g : HasTwist) [MatrixAction.LocalBound] : HasComparison := by
  obtain ⟨g⟩ := g
  intro C _
  refine ⟨toll g (max 1 (MatrixAction.diskBound C)), toll_ge _ (le_max_left ..), ?_⟩
  intro A k T n d X _ x hd hx lev
  exact Reflection.build T g n (Reflection.playback T) Reflection.snd hd hx lev

end OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist

end
end
end
