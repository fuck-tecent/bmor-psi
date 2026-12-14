import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.MetricSpace.IsometricSMul
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part005Row
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part032Specialization
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part051Amplification
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part079CauchyBound
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part089Path
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part101Comparison
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Arcs.Radius
section

/-! # Positive radius
The scale factor used for the radial coordinate in the expanding-arcs theorem. -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arcs

abbrev Radius := { x : ℝ // 0 < x }

instance Radius.topologicalGroup : IsTopologicalGroup Radius where
  continuous_mul := (continuous_fst.subtype_val.mul continuous_snd.subtype_val).subtype_mk _
  continuous_inv := (continuous_subtype_val.inv₀ fun x => x.2.ne').subtype_mk _

instance Radius.locallyCompactSpace : LocallyCompactSpace Radius :=
  (isOpen_Ioi (a := (0 : ℝ))).locallyCompactSpace

instance Radius.pathConnectedSpace : PathConnectedSpace Radius :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioi (𝕜 := ℝ) (0 : ℝ)).isPathConnected Set.nonempty_Ioi)

end OAI.NumberTheory.Transcendence.Arcs

end
end
end

-- OAI.NumberTheory.Transcendence.Arcs.OrbitSpace
section

/-! # Orbit space

Standard Mathlib orbit quotient with the quotient topology. We give it a wrapper
type to supply instances, in particular the Borel structure without needing to show
that the coinduced measurable space will agree.
Pre-existing auxiliary actions commuting with the given one induce actions on
`OrbitSpace`. As usual beware specializing the acting type to one like `PUnit`
with universal-action instances: this can give non-definitional diamonds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs

open Function Topology

/-- Wrapper around `MulAction.orbitRel.Quotient`. -/
structure OrbitSpace (Γ X : Type*) [Group Γ] [MulAction Γ X] where
  ofQuot ::
  toQuot : MulAction.orbitRel.Quotient Γ X

namespace OrbitSpace

variable {Γ X Y U V : Type*} [Group Γ] [MulAction Γ X]

def equivQuot : OrbitSpace Γ X ≃ MulAction.orbitRel.Quotient Γ X :=
  ⟨toQuot, ofQuot, fun _ => rfl, fun _ => rfl⟩

variable (Γ) in
/-- Projection onto the orbit space. -/
def mk (x : X) : OrbitSpace Γ X := ofQuot (Quotient.mk'' x)

lemma mk_eq_mk {x y : X} : mk Γ x = mk Γ y ↔ ∃ γ : Γ, γ • x = y := by
  rw [eq_comm, ← equivQuot.injective.eq_iff]
  exact Quotient.eq''

@[simp] lemma mk_smul (γ : Γ) (x : X) : mk Γ (γ • x) = mk Γ x :=
  (mk_eq_mk.mpr ⟨γ, rfl⟩).symm

lemma surjective_mk : Surjective (mk Γ : X → _) :=
  equivQuot.symm.surjective.comp Quotient.mk''_surjective

lemma inductionOn {P : OrbitSpace Γ X → Prop}
    (x : OrbitSpace Γ X) (h : ∀ y : X, P (mk Γ y)) : P x :=
  surjective_mk.forall.mpr h x

/-- Descend an invariant function. -/
def lift (f : X → Y) (hf : ∀ γ : Γ, ∀ x, f (γ • x) = f x) : OrbitSpace Γ X → Y :=
  Quotient.lift f (by rintro _ b ⟨g, rfl⟩; exact hf g b) ∘ toQuot

@[simp]
lemma lift_mk (f : X → Y) (hf : ∀ γ : Γ, ∀ x, f (γ • x) = f x) (x : X) :
    lift f hf (mk Γ x) = f x := rfl

section mul

variable [SMul U X] [SMulCommClass Γ U X]

instance : SMul U (OrbitSpace Γ X) where
  smul u := lift (fun x => mk Γ (u • x))
    (by intro γ x; rw [← smul_comm, mk_smul])

@[simp] lemma smul_mk (u : U) (x : X) : u • mk Γ x = mk Γ (u • x) := rfl

instance [SMul V X] [SMulCommClass Γ V X] [SMulCommClass U V X] :
    SMulCommClass U V (OrbitSpace Γ X) := by
  constructor
  intro u v z
  induction z using OrbitSpace.inductionOn with
  | h x => simp [smul_comm u v]

end mul

instance [Monoid U] [MulAction U X] [SMulCommClass Γ U X] :
    MulAction U (OrbitSpace Γ X) where
  one_smul := surjective_mk.forall.mpr fun x => by simp
  mul_smul u v := surjective_mk.forall.mpr fun x => by simp [mul_smul]

variable [TopologicalSpace X]

instance : TopologicalSpace (OrbitSpace Γ X) := .coinduced (mk Γ) inferInstance

instance : MeasurableSpace (OrbitSpace Γ X) := borel _

instance : BorelSpace (OrbitSpace Γ X) := ⟨rfl⟩

lemma isQuotientMap_mk : IsQuotientMap (mk Γ : X → _) := ⟨⟨rfl⟩, surjective_mk⟩

lemma continuous_mk : Continuous (mk Γ : X → _) := isQuotientMap_mk.continuous

lemma continuous_lift [TopologicalSpace Y] {f : X → Y} (h : Continuous f)
    (hf : ∀ γ : Γ, ∀ x, f (γ • x) = f x) : Continuous (lift f hf) :=
  isQuotientMap_mk.continuous_iff.mpr h

def homeoQuot : OrbitSpace Γ X ≃ₜ MulAction.orbitRel.Quotient Γ X :=
  equivQuot.toHomeomorph fun _ => Iff.rfl

variable [ContinuousConstSMul Γ X]

lemma isOpenQuotientMap_mk : IsOpenQuotientMap (mk Γ : X → _) :=
  homeoQuot.symm.isOpenQuotientMap.comp MulAction.isOpenQuotientMap_quotientMk

lemma isOpenMap_mk : IsOpenMap (mk Γ : X → _) := isOpenQuotientMap_mk.isOpenMap

instance [SecondCountableTopology X] : SecondCountableTopology (OrbitSpace Γ X) := by
  have : SecondCountableTopology (MulAction.orbitRel.Quotient Γ X) :=
    ContinuousConstSMul.secondCountableTopology
  exact homeoQuot.secondCountableTopology

instance [LocallyCompactSpace X] : LocallyCompactSpace (OrbitSpace Γ X) :=
  isOpenQuotientMap_mk.locallyCompactSpace

instance [LocallyCompactSpace X] [T2Space X] [ProperlyDiscontinuousSMul Γ X] :
    T2Space (OrbitSpace Γ X) := homeoQuot.symm.t2Space

instance [TopologicalSpace U] [SMul U X] [SMulCommClass Γ U X] [ContinuousSMul U X] :
    ContinuousSMul U (OrbitSpace Γ X) where
  continuous_smul :=
    (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk).isQuotientMap.continuous_iff.mpr
      (continuous_mk.comp continuous_smul)

end OrbitSpace

end OAI.NumberTheory.Transcendence.Arcs

end
end
end

-- OAI.NumberTheory.Transcendence.Arcs.OrbitSpaceMetric
section

/-! # Metric on an isometric-action orbit space

Distance is the infimum over pairs of representatives. It gives the quotient topology,
and is positive definite if that space is T₀.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.OrbitSpace

open Function Set Topology

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

section pseudo

variable [PseudoMetricSpace X]

instance [IsIsometricSMul Γ X] : Dist (OrbitSpace Γ X) where
  dist p q := sInf {r | ∃ x, mk Γ x = p ∧ ∃ y, mk Γ y = q ∧ dist x y = r}

variable [IsIsometricSMul Γ X]

lemma le_dist_iff {c : ℝ} {p q : OrbitSpace Γ X} :
    c ≤ dist p q ↔ ∀ x, mk Γ x = p → ∀ y, mk Γ y = q → c ≤ dist x y := by
  obtain ⟨x, rfl⟩ := surjective_mk p
  obtain ⟨y, rfl⟩ := surjective_mk q
  change c ≤ sInf _ ↔ _
  rw [le_csInf_iff]
  · constructor
    · intro h x hx y hy
      exact h _ ⟨x,hx,y,hy,rfl⟩
    · rintro h _ ⟨x,hx,y,hy,rfl⟩
      exact h x hx y hy
  · exact ⟨0, by rintro _ ⟨_,_,_,_,rfl⟩; exact dist_nonneg⟩
  · exact ⟨_, x, rfl, y, rfl, rfl⟩

variable (Γ) in
lemma dist_mk_le (x y : X) : dist (mk Γ x) (mk Γ y) ≤ dist x y :=
  le_dist_iff.mp le_rfl x rfl y rfl

lemma le_dist_mk_iff {c : ℝ} {x : X} {q : OrbitSpace Γ X} :
    c ≤ dist (mk Γ x) q ↔ ∀ y, mk Γ y = q → c ≤ dist x y := by
  rw [le_dist_iff]
  refine ⟨fun h => h x rfl, ?_⟩
  rintro h x' hx' y hy
  obtain ⟨γ, hγ⟩ := mk_eq_mk.mp hx'
  rw [← dist_smul γ, hγ]
  exact h _ ((mk_smul γ _).trans hy)

lemma dist_mk_lt_iff {c : ℝ} {x : X} {q : OrbitSpace Γ X} :
    dist (mk Γ x) q < c ↔ ∃ y, mk Γ y = q ∧ dist x y < c := by
  rw [← not_le, le_dist_mk_iff]
  simp

instance : PseudoMetricSpace (OrbitSpace Γ X) := by
  refine .ofDistTopology dist ?_ ?_ ?_ ?_
  · intro p
    obtain ⟨x,rfl⟩ := surjective_mk p
    apply le_antisymm ((dist_mk_le Γ x x).trans_eq (dist_self _))
    exact le_dist_iff.mpr fun _ _ _ _ => dist_nonneg
  · have symm (p q : OrbitSpace Γ X) : dist p q ≤ dist q p := by
      rw [le_dist_iff]
      rintro y rfl x rfl
      exact (dist_mk_le Γ x y).trans_eq (dist_comm ..)
    exact fun _ _ => le_antisymm (symm ..) (symm ..)
  · intro p q r
    obtain ⟨x,rfl⟩ := surjective_mk p
    rw [← sub_le_iff_le_add, le_dist_mk_iff]
    rintro y rfl
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_dist_mk_iff]
    rintro z rfl
    rw [sub_le_iff_le_add']
    exact (dist_mk_le Γ x z).trans (dist_triangle x y z)
  · intro s
    rw [← isQuotientMap_mk.isOpen_preimage, Metric.isOpen_iff]
    constructor
    · intro h p hp
      obtain ⟨x,rfl⟩ := surjective_mk p
      obtain ⟨ε,hε,hball⟩ := h x hp
      refine ⟨ε,hε,?_⟩
      intro q hq
      obtain ⟨y,rfl,h⟩ := dist_mk_lt_iff.mp hq
      exact hball (Metric.mem_ball'.mpr h)
    · intro h x hx
      obtain ⟨ε,hε,hball⟩ := h (mk Γ x) hx
      exact ⟨ε,hε,fun y hy =>
        hball _ ((dist_mk_le Γ x y).trans_lt (Metric.mem_ball'.mp hy))⟩

lemma lipschitzWith_mk : LipschitzWith 1 (mk Γ : X → _) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  exact dist_mk_le Γ x y

lemma lipschitzWith_iff {Y : Type*} [PseudoMetricSpace Y] {f : OrbitSpace Γ X → Y}
    {K : NNReal} : LipschitzWith K f ↔ LipschitzWith K (f ∘ mk Γ) := by
  refine ⟨fun h => by simpa using h.comp lipschitzWith_mk, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul, lipschitzWith_iff_dist_le_mul]
  simp only [comp_apply]
  intro h p q
  rcases K.coe_nonneg.eq_or_lt with hK | hK
  · rw [← hK, zero_mul]
    obtain ⟨x,rfl⟩ := surjective_mk p
    obtain ⟨y,rfl⟩ := surjective_mk q
    simpa only [← hK, zero_mul] using h x y
  rw [← div_le_iff₀' hK, le_dist_iff]
  rintro x rfl y rfl
  exact (div_le_iff₀' hK).mpr (h x y)

end pseudo

instance [MetricSpace X] [IsIsometricSMul Γ X] [LocallyCompactSpace X]
    [ProperlyDiscontinuousSMul Γ X] :
    MetricSpace (OrbitSpace Γ X) := .ofT0PseudoMetricSpace _

end OAI.NumberTheory.Transcendence.Arcs.OrbitSpace

end
end
end

-- OAI.NumberTheory.Transcendence.Arcs.Scene
section

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arcs

open OAI.NumberTheory.Transcendence.SL2 Matrix
open Filter Set Function Topology
open scoped Matrix.Norms.Elementwise

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]

/-- Setting for expanding-arcs dynamics (see module docstring). -/
structure Scene (ι I : Type) [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] where
  Marked : Type
  Γ : Type
  [metric : MetricSpace Marked]
  [meas : MeasurableSpace Marked]
  [borel : BorelSpace Marked]
  [second : SecondCountableTopology Marked]
  [group : Group Γ]
  [countable : Countable Γ]
  [deck : MulAction Γ Marked]
  [multi : MulAction (I → G) Marked]
  [radial : MulAction (I → Radius) Marked]
  [deck_iso : IsIsometricSMul Γ Marked]
  [deck_proper : ProperlyDiscontinuousSMul Γ Marked]
  [multi_cont : ContinuousSMul (I → G) Marked]
  [radial_cont : ContinuousSMul (I → Radius) Marked]
  [comm_deck_multi : SMulCommClass Γ (I → G) Marked]
  [comm_deck_radial : SMulCommClass Γ (I → Radius) Marked]
  [comm_multi_radial : SMulCommClass (I → G) (I → Radius) Marked]
  free (γ : Γ) (x : Marked) : γ • x = x → γ = 1

  ω : BlockPairing ι I
  V : Submodule ℂ (ι → ℂ)
  real_V : RealSubspace V
  split_V : ω.Splits V
  radical_V : ∀ u ∈ V, (∀ v ∈ V, ω.bilin u v = 0) → u ∈ ω.rad
  int_ω (j k) : ∃ n : ℤ, ω.mat j k = n

  p : Marked → ι → ℂ
  p_mem (x) : p x ∈ V
  local_p : IsLocalHomeomorph (fun x => (⟨p x, p_mem x⟩ : V))
  positive (x i) : 0 < ω.areas (p x) i

  ρ : Γ →* Matrix ι ι ℂ
  int_ρ (γ j k) : ∃ n : ℤ, ρ γ j k = n
  aligned_ρ (γ) : ω.Aligned (ρ γ)
  bilin_ρ (γ u v) : ω.bilin (ρ γ *ᵥ u) (ρ γ *ᵥ v) = ω.bilin u v
  fix_rad (γ) : ∀ u ∈ ω.rad, ρ γ *ᵥ u = u
  ρ_mem (γ) {u} : u ∈ V → ρ γ *ᵥ u ∈ V
  p_deck (γ : Γ) (x) : p (γ • x) = ρ γ *ᵥ p x
  p_multi (g : I → G) (x) : p (g • x) = ω.rows g (p x)
  p_radial (r : I → Radius) (x) :
    p (r • x) = ω.scale (fun i => ((r i : ℝ) : ℂ)) (p x)

  bilip (x : Marked) : ∃ U ∈ 𝓝 x, ∃ C : ℝ, 0 < C ∧ ∀ y ∈ U, ∀ z ∈ U,
    dist (p y) (p z) ≤ C * dist y z ∧ dist y z ≤ C * dist (p y) (p z)
  distortion' (g : G) (x y : Marked) :
    dist ((fun _ : I => g) • x) ((fun _ : I => g) • y) ≤ stretch g ^ 2 * dist x y
  displacement' : ∃ C : ℝ, 0 < C ∧ ∀ (g : G) (x : Marked),
    dist ((fun _ : I => g) • x) x ≤ C * dist g 1

  agy : Marked → Seminorm ℂ (ι → ℂ)
  agy_pos (x) {u} : u ≠ 0 → 0 < agy x u
  continuous_agy : Continuous (fun t : Marked × (ι → ℂ) => agy t.1 t.2)
  agy_deck (γ : Γ) (x u) : agy (γ • x) (ρ γ *ᵥ u) = agy x u
  agy_stretch' (g : G) (x u) : agy ((fun _ : I => g) • x) u ≤ stretch g * agy x u

namespace Scene

instance fieldsch19358p0 : OAI.schProjectionType (@metric) := @metric
instance fieldsch19358p1 : OAI.schProjectionType (@meas) := @meas
instance fieldsch19358p2 : OAI.schProjectionType (@borel) := @borel
instance fieldsch19358p3 : OAI.schProjectionType (@second) := @second
instance fieldsch19358p4 : OAI.schProjectionType (@group) := @group
instance fieldsch19358p5 : OAI.schProjectionType (@countable) := @countable
instance fieldsch19358p6 : OAI.schProjectionType (@deck) := @deck
instance fieldsch19358p7 : OAI.schProjectionType (@multi) := @multi
instance fieldsch19358p8 : OAI.schProjectionType (@radial) := @radial
instance fieldsch19358p9 : OAI.schProjectionType (@deck_iso) := @deck_iso
instance fieldsch19358p10 : OAI.schProjectionType (@deck_proper) := @deck_proper
instance fieldsch19358p11 : OAI.schProjectionType (@multi_cont) := @multi_cont
instance fieldsch19358p12 : OAI.schProjectionType (@radial_cont) := @radial_cont
instance fieldsch19358p13 : OAI.schProjectionType (@comm_deck_multi) := @comm_deck_multi
instance fieldsch19358p14 : OAI.schProjectionType (@comm_deck_radial) := @comm_deck_radial
instance fieldsch19358p15 : OAI.schProjectionType (@comm_multi_radial) := @comm_multi_radial

variable (S : Scene ι I)

/-! ### Diagonal actions -/

instance : MulAction G S.Marked :=
  MulAction.compHom _ (MonoidHom.pi (I := I) (fun _ => MonoidHom.id G))

instance : ContinuousSMul G S.Marked where
  continuous_smul := by
    change Continuous fun z : G × S.Marked => (fun _ : I => z.1) • z.2
    fun_prop

instance : MulAction Radius S.Marked :=
  MulAction.compHom _ (MonoidHom.pi (I := I) (fun _ => MonoidHom.id Radius))

instance : ContinuousSMul Radius S.Marked where
  continuous_smul := by
    change Continuous fun z : Radius × S.Marked => (fun _ : I => z.1) • z.2
    fun_prop

instance : SMulCommClass (I → G) S.Γ S.Marked := .symm ..
instance : SMulCommClass (I → Radius) S.Γ S.Marked := .symm ..
instance : SMulCommClass S.Γ G S.Marked :=
  ⟨fun a b => smul_comm a (fun _ : I => b)⟩
instance : SMulCommClass G S.Γ S.Marked := .symm ..
instance : SMulCommClass S.Γ Radius S.Marked :=
  ⟨fun a b => smul_comm a (fun _ : I => b)⟩
instance : SMulCommClass Radius S.Γ S.Marked := .symm ..
instance : SMulCommClass (I → Radius) (I → G) S.Marked := .symm ..
instance : SMulCommClass (I → G) Radius S.Marked :=
  ⟨fun a b => smul_comm a (fun _ : I => b)⟩
instance : SMulCommClass Radius (I → G) S.Marked := .symm ..
instance : SMulCommClass (I → Radius) G S.Marked :=
  ⟨fun a b => smul_comm a (fun _ : I => b)⟩
instance : SMulCommClass G (I → Radius) S.Marked := .symm ..
instance : SMulCommClass (I → Radius) Radius S.Marked :=
  ⟨fun a b => smul_comm a (fun _ : I => b)⟩
instance : SMulCommClass Radius (I → Radius) S.Marked := .symm ..
instance : SMulCommClass G Radius S.Marked :=
  ⟨fun a b => smul_comm (fun _ : I => a) (fun _ : I => b)⟩
instance : SMulCommClass Radius G S.Marked := .symm ..

@[simp] lemma p_smul (g : G) (x) : S.p (g • x) = rowAct g (S.p x) :=
  S.p_multi (fun _ => g) x

@[simp] lemma p_scale (r : Radius) (x) : S.p (r • x) = (r : ℝ) • S.p x := by
  change S.p ((fun _ : I => r) • x) = _
  rw [p_radial, Blocks.scale_const, Complex.coe_smul]

@[simp] alias projsch19358p10 := p_deck
@[simp] alias projsch19358p11 := p_multi
@[simp] alias projsch19358p12 := p_radial
@[simp] alias projsch19358p13 := agy_deck

lemma distortion (g : G) (x y : S.Marked) :
    dist (g • x) (g • y) ≤ stretch g ^ 2 * dist x y := S.distortion' ..

lemma displacement : ∃ C : ℝ, 0 < C ∧ ∀ (g : G) (x : S.Marked),
    dist (g • x) x ≤ C * dist g 1 := S.displacement'

lemma agy_stretch (g : G) (x u) : S.agy (g • x) u ≤ stretch g * S.agy x u :=
  S.agy_stretch' ..

/-! ### Periods -/

def pSub (x : S.Marked) : S.V := ⟨S.p x, S.p_mem x⟩

@[simp] lemma coe_pSub (x) : S.pSub x = (S.p x : ι → ℂ) := rfl

lemma local_pSub : IsLocalHomeomorph S.pSub := S.local_p
lemma continuous_pSub : Continuous S.pSub := S.local_pSub.continuous
lemma continuous_p : Continuous S.p := S.continuous_pSub.subtype_val

lemma lc_of_local {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space A] [LocallyCompactSpace B] {f : A → B} (h : IsLocalHomeomorph f) :
    LocallyCompactSpace A := by
  have : WeaklyLocallyCompactSpace A := by
    constructor; intro a
    obtain ⟨e, ha, _⟩ := h a
    have := e.open_target.locallyCompactSpace
    have := e.toHomeomorphSourceTarget.isOpenEmbedding.locallyCompactSpace
    obtain ⟨K, hK, haK⟩ := exists_compact_mem_nhds (⟨a, ha⟩ : e.source)
    exact ⟨_, hK.image continuous_subtype_val,
      e.open_source.isOpenMap_subtype_val.image_mem_nhds haK⟩
  infer_instance

instance : LocallyCompactSpace S.Marked := lc_of_local S.local_pSub

def X (x) := vx (S.p x)
def Y (x) := vy (S.p x)

lemma X_mem (x) : S.X x ∈ S.V := S.real_V.vx_mem (S.p_mem _)
lemma Y_mem (x) : S.Y x ∈ S.V := S.real_V.vy_mem (S.p_mem _)

lemma continuous_X : Continuous S.X :=
  vx.continuous_of_finiteDimensional.comp S.continuous_p
lemma continuous_Y : Continuous S.Y :=
  vy.continuous_of_finiteDimensional.comp S.continuous_p
@[simp] lemma star_X (x) : star (S.X x) = S.X x := star_vx _
@[simp] lemma star_Y (x) : star (S.Y x) = S.Y x := star_vy _

@[simp] lemma X_add_Y (x) : S.X x + Complex.I • S.Y x = S.p x := vx_add_vy _

@[simp] lemma real_ρ (γ) : barM (S.ρ γ) = S.ρ γ := by
  ext j k : 1
  obtain ⟨n, h⟩ := S.int_ρ γ j k
  simp [h]

@[simp] lemma parts_ρ (γ u v) :
    S.ω.parts (S.ρ γ *ᵥ u) (S.ρ γ *ᵥ v) = S.ω.parts u v := by
  funext
  simp only [BlockPairing.parts_apply, (S.aligned_ρ _).atBlock_mulVec, S.bilin_ρ]

@[simp] lemma X_deck (γ : S.Γ) (x) : S.X (γ • x) = S.ρ γ *ᵥ S.X x := by
  rw [X, p_deck, vx_mv (S.real_ρ _), X]
@[simp] lemma Y_deck (γ : S.Γ) (x) : S.Y (γ • x) = S.ρ γ *ᵥ S.Y x := by
  rw [Y, p_deck, vy_mv (S.real_ρ _), Y]

lemma X_smul (g : G) (x) :
    S.X (g • x) = (g 0 0 : ℂ) • S.X x + (g 0 1 : ℂ) • S.Y x := by
  rw [X, p_smul, vx_rowAct, X, Y]
lemma Y_smul (g : G) (x) :
    S.Y (g • x) = (g 1 0 : ℂ) • S.X x + (g 1 1 : ℂ) • S.Y x := by
  rw [Y, p_smul, vy_rowAct, X, Y]

/-! ### Area, radius -/

def area (x : S.Marked) : I → ℝ := S.ω.areas (S.p x)

lemma area_pos (x i) : 0 < S.area x i := S.positive _ _

lemma ofReal_area (x i) : (S.area x i : ℂ) = S.ω.parts (S.X x) (S.Y x) i :=
  S.ω.ofReal_areas ..

lemma continuous_area : Continuous S.area :=
  S.ω.continuous_areas.comp S.continuous_p

@[simp] lemma area_deck (γ : S.Γ) (x) : S.area (γ • x) = S.area x := by
  funext i
  exact Complex.ofReal_injective (by simp [ofReal_area])

@[simp] lemma area_multi (g : I → G) (x) : S.area (g • x) = S.area x := by
  funext i
  simp [area, BlockPairing.areas, Blocks.atBlock_rows]

@[simp] lemma area_smul (g : G) (x) : S.area (g • x) = S.area x :=
  S.area_multi (fun _ => g) x

@[simp] lemma area_radial (r : I → Radius) (x i) :
    S.area (r • x) i = (r i : ℝ)^2 * S.area x i := by
  unfold area
  rw [p_radial, BlockPairing.areas_scale_real]

def radius (x : S.Marked) (i : I) : Radius :=
  ⟨Real.sqrt (S.area x i), Real.sqrt_pos.2 (S.area_pos _ _)⟩

@[simp] lemma sq_radius (x i) : (S.radius x i : ℝ)^2 = S.area x i :=
  Real.sq_sqrt (S.area_pos _ _).le

lemma radius_one_iff (x) : S.radius x = 1 ↔ S.area x = 1 := by
  constructor
  · intro h
    funext i
    rw [← sq_radius, h]; simp
  · intro h
    ext; simp [radius, h]

lemma continuous_radius : Continuous S.radius := by
  have := S.continuous_area
  unfold radius; fun_prop

@[simp] lemma radius_deck (γ : S.Γ) (x) : S.radius (γ • x) = S.radius x := by
  ext; simp [radius]
@[simp] lemma radius_multi (g : I → G) (x) : S.radius (g • x) = S.radius x := by
  ext; simp [radius]
@[simp] lemma radius_smul (g : G) (x) : S.radius (g • x) = S.radius x := by
  ext; simp [radius]
@[simp] lemma radius_radial (r : I → Radius) (x) :
    S.radius (r • x) = r * S.radius x := by
  ext i; simp [radius, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (r i).2.le]

/-! ### Quotient -/

abbrev Cone := OrbitSpace S.Γ S.Marked

def π : S.Marked → S.Cone := OrbitSpace.mk _

lemma surjective_π : Surjective S.π := OrbitSpace.surjective_mk

lemma isOpenQuotientMap_π : IsOpenQuotientMap S.π := OrbitSpace.isOpenQuotientMap_mk
lemma continuous_π : Continuous S.π := OrbitSpace.continuous_mk
lemma isOpenMap_π : IsOpenMap S.π := OrbitSpace.isOpenMap_mk

lemma dist_π_le (x y) : dist (S.π x) (S.π y) ≤ dist x y := OrbitSpace.dist_mk_le ..
lemma dist_π_lt_iff {x z r} :
    dist (S.π x) z < r ↔ ∃ y, S.π y = z ∧ dist x y < r := OrbitSpace.dist_mk_lt_iff
lemma le_dist_π_iff {x z r} :
    r ≤ dist (S.π x) z ↔ ∀ y, S.π y = z → r ≤ dist x y := OrbitSpace.le_dist_mk_iff

lemma π_eq {x y} : S.π x = S.π y ↔ ∃ γ : S.Γ, γ • x = y := OrbitSpace.mk_eq_mk

@[simp] lemma π_deck (γ : S.Γ) (x) : S.π (γ • x) = S.π x := OrbitSpace.mk_smul ..
@[simp] lemma π_multi (g : I → G) (x) : S.π (g • x) = g • S.π x := rfl
@[simp] lemma π_smul (g : G) (x) : S.π (g • x) = g • S.π x := rfl
@[simp] lemma π_radial (r : I → Radius) (x) : S.π (r • x) = r • S.π x := rfl
@[simp] lemma π_scale (r : Radius) (x) : S.π (r • x) = r • S.π x := rfl

def radiusQ : S.Cone → I → Radius :=
  OrbitSpace.lift S.radius S.radius_deck

lemma continuous_radiusQ : Continuous S.radiusQ :=
  OrbitSpace.continuous_lift S.continuous_radius _

@[simp] lemma radiusQ_π (x) : S.radiusQ (S.π x) = S.radius x := rfl
@[simp] lemma radiusQ_multi (g : I → G) (x) : S.radiusQ (g • x) = S.radiusQ x := by
  obtain ⟨x,rfl⟩ := S.surjective_π x
  rw [← π_multi]; exact S.radius_multi ..
@[simp] lemma radiusQ_smul (g : G) (x) : S.radiusQ (g • x) = S.radiusQ x := by
  obtain ⟨x,rfl⟩ := S.surjective_π x
  rw [← π_smul]; exact S.radius_smul ..
@[simp] lemma radiusQ_radial (r : I → Radius) (x) :
    S.radiusQ (r • x) = r * S.radiusQ x := by
  obtain ⟨x,rfl⟩ := S.surjective_π x
  rw [← π_radial]; exact S.radius_radial ..

/-! ### Unit area -/

abbrev Marked1 := {x : S.Marked // S.radius x = 1}
abbrev Space := {x : S.Cone // S.radiusQ x = 1}

@[simp] lemma radius_marked1 (x : S.Marked1) : S.radius x = 1 := x.prop
@[simp] lemma area_marked1 (x : S.Marked1) : S.area x = 1 :=
  (S.radius_one_iff _).mp x.prop
@[simp] lemma radiusQ_space (x : S.Space) : S.radiusQ x = 1 := x.prop

def π1 (x : S.Marked1) : S.Space := ⟨S.π x, x.prop⟩

instance : LocallyCompactSpace S.Marked1 :=
  (isClosed_eq S.continuous_radius (continuous_const (y := 1))).locallyCompactSpace

instance : MulAction (I → G) S.Marked1 where
  smul g x := ⟨g • x.val, (S.radius_multi g x.val).trans x.prop⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

@[simp]
lemma marked1_multi_val (g : I → G) (x : S.Marked1) :
    ((g • x : S.Marked1) : S.Marked) = g • (x : S.Marked) := rfl

instance : ContinuousSMul (I → G) S.Marked1 where
  continuous_smul := (continuous_fst.smul continuous_snd.subtype_val).subtype_mk _

instance : MulAction G S.Marked1 where
  smul g x := ⟨g • x.val, (S.radius_smul g x.val).trans x.prop⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

@[simp]
lemma marked1_smul_val (g : G) (x : S.Marked1) :
    ((g • x : S.Marked1) : S.Marked) = g • (x : S.Marked) := rfl

instance : ContinuousSMul G S.Marked1 where
  continuous_smul := (continuous_fst.smul continuous_snd.subtype_val).subtype_mk _

instance : MulAction S.Γ S.Marked1 where
  smul g x := ⟨g • x.val, (S.radius_deck g x.val).trans x.prop⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

@[simp]
lemma marked1_deck_val (g : S.Γ) (x : S.Marked1) :
    ((g • x : S.Marked1) : S.Marked) = g • (x : S.Marked) := rfl

instance : LocallyCompactSpace S.Space :=
  (isClosed_eq S.continuous_radiusQ (continuous_const (y := 1))).locallyCompactSpace

instance : MulAction (I → G) S.Space where
  smul g x := ⟨g • x.val, (S.radiusQ_multi g x.val).trans x.prop⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

@[simp]
lemma space_multi_val (g : I → G) (x : S.Space) :
    ((g • x : S.Space) : S.Cone) = g • (x : S.Cone) := rfl

instance : ContinuousSMul (I → G) S.Space where
  continuous_smul := (continuous_fst.smul continuous_snd.subtype_val).subtype_mk _

instance : MulAction G S.Space where
  smul g x := ⟨g • x.val, (S.radiusQ_smul g x.val).trans x.prop⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

@[simp]
lemma space_smul_val (g : G) (x : S.Space) :
    ((g • x : S.Space) : S.Cone) = g • (x : S.Cone) := rfl

instance : ContinuousSMul G S.Space where
  continuous_smul := (continuous_fst.smul continuous_snd.subtype_val).subtype_mk _

instance : SMulCommClass S.Γ G S.Marked1 :=
  ⟨fun γ g x => Subtype.ext (smul_comm γ g x.val)⟩
instance : SMulCommClass S.Γ (I → G) S.Marked1 :=
  ⟨fun γ g x => Subtype.ext (smul_comm γ g x.val)⟩
instance : SMulCommClass G S.Γ S.Marked1 := .symm ..
instance : SMulCommClass (I → G) S.Γ S.Marked1 := .symm ..

instance : IsIsometricSMul S.Γ S.Marked1 where
  isometry_smul γ _ _ := isometry_smul S.Marked γ _ _

@[simp] lemma π1_val (x : S.Marked1) : (S.π1 x : S.Cone) = S.π x := rfl

@[simp] lemma π1_deck (γ : S.Γ) (x) : S.π1 (γ • x) = S.π1 x :=
  Subtype.ext (S.π_deck γ x)
@[simp] lemma π1_multi (g : I → G) (x) : S.π1 (g • x) = g • S.π1 x := rfl
@[simp] lemma π1_smul (g : G) (x) : S.π1 (g • x) = g • S.π1 x := rfl

lemma π1_eq {x y} : S.π1 x = S.π1 y ↔ ∃ γ : S.Γ, γ • x = y := by
  simp [Subtype.ext_iff, π_eq]

lemma surjective_π1 : Surjective S.π1 := by
  intro z
  obtain ⟨x, hx⟩ := S.surjective_π z.val
  exact ⟨⟨x, by rw [← radiusQ_π, hx, radiusQ_space]⟩, Subtype.ext hx⟩

lemma dist_π1_le (x y) : dist (S.π1 x) (S.π1 y) ≤ dist x y := S.dist_π_le x y

lemma continuous_π1 : Continuous S.π1 :=
  (S.continuous_π.comp continuous_subtype_val).subtype_mk _

lemma dist_π1_lt_iff {x z r} :
    dist (S.π1 x) z < r ↔ ∃ y, S.π1 y = z ∧ dist x y < r := by
  constructor
  · intro h
    obtain ⟨y,hy,hy'⟩ := (S.dist_π_lt_iff (x := x) (z := z)).mp h
    exact ⟨⟨y, by rw [← radiusQ_π, hy, radiusQ_space]⟩, Subtype.ext hy, hy'⟩
  · rintro ⟨y,rfl,h⟩
    exact (S.dist_π1_le x y).trans_lt h

lemma le_dist_π1_iff {x z r} :
    r ≤ dist (S.π1 x) z ↔ ∀ y, S.π1 y = z → r ≤ dist x y := by
  rw [← not_lt, dist_π1_lt_iff]
  simp

lemma isOpenMap_π1 : IsOpenMap S.π1 := by
  intro s hs
  refine Metric.isOpen_iff.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hs x hx
  refine ⟨r,hr,?_⟩
  intro z hz
  obtain ⟨y,rfl,hy⟩ := S.dist_π1_lt_iff.mp (Metric.mem_ball'.mp hz)
  exact ⟨y,hr' (Metric.mem_ball'.mpr hy),rfl⟩

lemma isOpenQuotientMap_π1 : IsOpenQuotientMap S.π1 :=
  ⟨S.surjective_π1,S.continuous_π1,S.isOpenMap_π1⟩

def unit (x : S.Marked) : S.Marked1 :=
  ⟨(S.radius x)⁻¹ • x, by simp⟩

lemma unit_val (x) : (S.unit x : S.Marked) = (S.radius x)⁻¹ • x := rfl

lemma continuous_unit : Continuous S.unit := by have := S.continuous_radius; unfold unit; fun_prop

@[simp]
lemma radius_unit (x) : S.radius x • (S.unit x : S.Marked) = x := smul_inv_smul ..

@[simp]
lemma unit_marked1 (x : S.Marked1) : S.unit x = x := by
  apply Subtype.ext
  simp [unit_val]

lemma surjective_unit : Surjective S.unit :=
  fun x => ⟨_,S.unit_marked1 x⟩

@[simp] lemma unit_radial (r : I → Radius) (x) : S.unit (r • x) = S.unit x := by
  apply Subtype.ext
  simp [unit_val,mul_smul]

@[simp] lemma unit_smul (g : G) (x) : S.unit (g • x) = g • S.unit x := by
  apply Subtype.ext
  simp [unit_val]
  exact smul_comm ..

@[simp] lemma unit_multi (g : I → G) (x) : S.unit (g • x) = g • S.unit x := by
  apply Subtype.ext
  simp [unit_val]
  exact smul_comm ..

@[simp] lemma unit_deck (g : S.Γ) (x) : S.unit (g • x) = g • S.unit x := by
  apply Subtype.ext
  simp [unit_val]
  exact smul_comm ..

def unitQ (x : S.Cone) : S.Space :=
  ⟨(S.radiusQ x)⁻¹ • x, by simp⟩

lemma unitQ_val (x) : (S.unitQ x : S.Cone) = (S.radiusQ x)⁻¹ • x := rfl

lemma continuous_unitQ : Continuous S.unitQ := by have := S.continuous_radiusQ; unfold unitQ; fun_prop

@[simp]
lemma radiusQ_unitQ (x) : S.radiusQ x • (S.unitQ x : S.Cone) = x := smul_inv_smul ..

@[simp]
lemma unitQ_space (x : S.Space) : S.unitQ x = x := by
  apply Subtype.ext
  simp [unitQ_val]

lemma surjective_unitQ : Surjective S.unitQ :=
  fun x => ⟨_,S.unitQ_space x⟩

@[simp] lemma unitQ_radial (r : I → Radius) (x) : S.unitQ (r • x) = S.unitQ x := by
  apply Subtype.ext
  simp [unitQ_val]
  rw [mul_smul (S.radiusQ x)⁻¹ r⁻¹ (r • x), inv_smul_smul]

@[simp] lemma unitQ_smul (g : G) (x) : S.unitQ (g • x) = g • S.unitQ x := by
  apply Subtype.ext
  simp [unitQ_val]
  exact smul_comm ..

@[simp] lemma unitQ_multi (g : I → G) (x) : S.unitQ (g • x) = g • S.unitQ x := by
  apply Subtype.ext
  simp [unitQ_val]
  exact smul_comm ..

@[simp]
lemma π1_unit (x) : S.π1 (S.unit x) = S.unitQ (S.π x) := rfl

lemma distortion_cone (g : G) (x y : S.Cone) :
    dist (g • x) (g • y) ≤ stretch g ^ 2 * dist x y := by
  apply (div_le_iff₀' (pow_pos (stretch_pos g) 2)).mp
  rw [OrbitSpace.le_dist_iff]
  rintro a rfl b rfl
  exact (div_le_iff₀' (pow_pos (stretch_pos g) 2)).mpr
    ((S.dist_π_le (g • a) (g • b)).trans (S.distortion g a b))

lemma distortion_space (g : G) (x y : S.Space) :
    dist (g • x) (g • y) ≤ stretch g ^ 2 * dist x y := S.distortion_cone g x y

lemma displacement_cone : ∃ C : ℝ, 0 < C ∧ ∀ (g : G) (x : S.Cone),
    dist (g • x) x ≤ C * dist g 1 := by
  obtain ⟨C,Cpos,hC⟩ := S.displacement
  refine ⟨C,Cpos,?_⟩
  intro g x
  obtain ⟨x,rfl⟩ := S.surjective_π x
  exact (S.dist_π_le (g • x) x).trans (hC g x)

lemma displacement_space : ∃ C : ℝ, 0 < C ∧ ∀ (g : G) (x : S.Space),
    dist (g • x) x ≤ C * dist g 1 := by
  obtain ⟨C,Cpos,hC⟩ := S.displacement_cone
  exact ⟨C,Cpos,fun g x => hC g x⟩

end Scene
end OAI.NumberTheory.Transcendence.Arcs

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Itinerary
section

/-!
# Construction of an itinerary

Choose waypoints continuously in the initial vertex, compatibly with Galois
action. Join them by travel steps and insert rank-one operations that realize
the desired permutation.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Holonomy Filter Topology

variable {P : Pole} {ι : Type} {d : ℕ}

section

abbrev Tip (P : Pole) := Dot P × ℂ

def Vertex.tip (X : Vertex P ι) (k : Coord ι) : Tip P :=
  (X.site k, X.slope k)

theorem Vertex.cont_tip (k : Coord ι) :
    Continuous (fun X : Vertex P ι => X.tip k) :=
  ((continuous_apply k).comp continuous_fst).prodMk
    ((continuous_apply k).comp continuous_snd)

/-- A Galois-compatible rule for selecting a tip. -/
structure Atom (P : Pole) (ι : Type) where
  showTip : Vertex P ι → Tip P
  cont : Continuous showTip
  gal {σ X Y} (h : Vertex.Rel σ X Y) (hi : σ Complex.I = Complex.I) :
    Dot.Rel σ (showTip X).1 (showTip Y).1 ∧ σ (showTip X).2 = (showTip Y).2
  bound : ∀ᶠ r in atTop, ∀ μ X, Vertex.HasHeight X μ r →
    μ.h (showTip X).1.z ≤ r ∧ μ.h (showTip X).2 ≤ r

noncomputable def Atom.slot (k : Coord ι) : Atom P ι where
  showTip X := X.tip k
  cont := Vertex.cont_tip k
  gal h _ := ⟨h.1 k, h.2 k⟩
  bound := Eventually.of_forall fun _ _ _ h => h k

noncomputable def Atom.wound (k : Coord ι) (g : Loop P) : Atom P ι where
  showTip X := ((X.site k).twist g, X.slope k)
  cont := ((Dot.continuous_twist _).comp (Vertex.cont_tip k).fst).prodMk
    (Vertex.cont_tip k).snd
  gal h _ := ⟨h.1 k, h.2 k⟩
  bound := Eventually.of_forall fun _ _ _ h => h k

/-- Waypoint: one rule for each target. -/
abbrev Port (P : Pole) (ι : Type) := ι → Atom P ι

namespace Port

noncomputable def read (m : Port P ι) : Coord ι → Atom P ι
  | (j,false) => .slot (j,false)
  | (j,true) => m j

noncomputable def post (m : Port P ι) (X : Vertex P ι) : Vertex P ι :=
  (fun k => ((m.read k).showTip X).1, fun k => ((m.read k).showTip X).2)

theorem tip_post (m : Port P ι) (X) (k) :
    (m.post X).tip k = (m.read k).showTip X := rfl

theorem cont (m : Port P ι) : Continuous m.post :=
  (continuous_pi fun k => (m.read k).cont.fst).prodMk
    (continuous_pi fun k => (m.read k).cont.snd)

theorem rel (m : Port P ι) {σ X Y} (h : Vertex.Rel σ X Y)
    (hi : σ Complex.I = Complex.I) :
    Vertex.Rel σ (m.post X) (m.post Y) :=
  ⟨fun k => ((m.read k).gal h hi).1, fun k => ((m.read k).gal h hi).2⟩

theorem height [Finite ι] (m : Port P ι) :
    ∀ᶠ r in atTop, ∀ μ X, Vertex.HasHeight X μ r → (m.post X).HasHeight μ r := by
  filter_upwards [eventually_all.mpr (fun k => (m.read k).bound)]
    with r hr μ X hx k using hr k μ X hx

noncomputable def origin : Port P ι := fun j => .slot (j,true)

theorem post_origin (X : Vertex P ι) : origin.post X = X := by
  apply Prod.ext <;> funext ⟨j,b⟩ <;> cases b <;> rfl

noncomputable def fold (g : ι → Loop P) : Port P ι :=
  fun j => .wound (j,false) (g j)⁻¹

theorem folds (g : ι → Loop P) (X) :
    ((fold g).post X).site.Folds g := fun _ => rfl

theorem folds_eval (g : ι → Loop P) {X s} (h : ((fold g).post X).Sees s) :
    (((fold g).post X).eval s).Folds g :=
  fun j => Dot.go_twist _ (h.atDot (j,false))

end Port

/-! ## Valid legs -/

/-- Shortness conditions. -/
structure Stitch (h : ℝ) (t u : Tip P) : Prop where
  src : Meromorphic.Core P.line h t.1.z
  dst : Meromorphic.Core P.line h u.1.z
  slope : ‖t.2‖ ≤ Real.exp h
  slope' : ‖u.2‖ ≤ Real.exp h
  gap : dist u.1.z t.1.z ≤ Real.exp (-1000*h)
  sees : t.1.Sees u.1.z
  go : t.1.go u.1.z = u.1

def Short (t u : Tip P) : Prop :=
  ∃ h : ℝ, 1 ≤ h ∧ ∀ᶠ a in 𝓝 (t,u), Stitch h a.1 a.2

/-- Validity of a travel at X. -/
structure Travel (X : Vertex P ι) (m n : Port P ι) (j : ι) : Prop where
  same k : k ≠ (j,true) → m.read k = n.read k
  short : Short ((m.post X).tip (j,true)) ((n.post X).tip (j,true))

theorem Travel.replace {X : Vertex P ι} {m n j} (T : Travel X m n j) (Y) :
    Replace j (m.post Y).site (n.post Y).site := by
  intro k hk
  change ((m.read k).showTip Y).1 = ((n.read k).showTip Y).1
  rw [T.same k hk]

theorem Travel.replace_eval {X : Vertex P ι} {m n j} (T : Travel X m n j) (Y s) :
    Replace j ((m.post Y).eval s) ((n.post Y).eval s) := by
  intro k hk
  exact congrArg (fun w : Atom P ι =>
    (w.showTip Y).1.go ((w.showTip Y).1.z + s * (w.showTip Y).2)) (T.same k hk)

def Leg.Valid [Fintype ι] [DecidableEq ι] (X : Vertex P ι) : Leg (Port P ι) d ι → Prop
  | travel m n j => Travel X m n j
  | pull m _ v => ∃ g, m = Port.fold g ∧ v = bettiTensor ℤ d g
  | reflect _ => True

end

/-! ## Rich supply of tips -/

namespace Itinerary

/-- Constants usable in atom rules. -/
def flat : Subfield ℂ := {
  carrier := {z | (∀ σ : Gal(ℂ/ℚ), σ Complex.I = Complex.I → σ z = z) ∧
    ∃ r : ℝ, ∀ μ : Places.Law, μ.h z ≤ r}
  zero_mem' := ⟨by simp, 0, by simp⟩
  one_mem' := ⟨by simp, 0, by simp⟩
  , add_mem' := by
    rintro x y ⟨hx,a,ha⟩ ⟨hy,b,hb⟩
    exact ⟨fun σ h => by rw [map_add,hx σ h,hy σ h],
      Real.log 2 + (a+b), fun μ =>
        (μ.h_add _ _).trans (by gcongr; exacts [ha μ, hb μ])⟩
  mul_mem' := by
    rintro x y ⟨hx,a,ha⟩ ⟨hy,b,hb⟩
    exact ⟨fun σ h => by rw [map_mul,hx σ h,hy σ h],
      a+b, fun μ => (μ.h_mul _ _).trans (add_le_add (ha μ) (hb μ))⟩
  neg_mem' := by
    rintro x ⟨hx,a,ha⟩
    exact ⟨fun σ h => by rw [map_neg,hx σ h],a,by simpa⟩
  inv_mem' := by
    rintro x ⟨hx,a,ha⟩
    exact ⟨fun σ h => by rw [map_inv₀,hx σ h],a,by simpa⟩ }

theorem dense_flat : Dense (flat : Set ℂ) := by
  have hi : Complex.I ∈ flat := by
    refine ⟨fun _ => id, 0, fun μ => ?_⟩
    have e := μ.h_pow Complex.I 2
    rw [Complex.I_sq, μ.h_neg, μ.h_one] at e
    push_cast at e
    linarith
  have hr (x : ℝ) : (x : ℂ) ∈ flat.topologicalClosure :=
    Rat.denseRange_cast.induction_on x
      (flat.isClosed_topologicalClosure.preimage Complex.continuous_ofReal)
      (fun _ => by simp)
  intro z
  change z ∈ flat.topologicalClosure
  rw [← Complex.re_add_im z]
  exact add_mem (hr _) (mul_mem (hr _) (subset_closure hi))

theorem rich (X : Vertex P ι) : DenseRange (fun a : Atom P ι => a.showTip X) := by
  refine ((dense_flat.preimage Dot.lh.isOpenMap) |>.prod dense_flat).mono ?_
  rintro ⟨x,y⟩ ⟨⟨gx,a,ha⟩,⟨gy,b,hb⟩⟩
  refine ⟨⟨fun _ => (x,y), continuous_const,
    fun _ h => ⟨gx _ h,gy _ h⟩, ?_⟩,rfl⟩
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop b]
    with _ u v μ _ _ using ⟨(ha μ).trans u,(hb μ).trans v⟩

theorem short_self (t : Tip P) : Short t t := by
  obtain ⟨s,ch,hs,sub⟩ := exists_compact_subset (Curves.isOpen_U _) (mem_base t.1)
  obtain ⟨h, ⟨hh,hc⟩,hn⟩ :=
    (((eventually_ge_atTop (1:ℝ)).and (EllipticReturn.into_core ch sub)).and
      (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop ‖t.2‖))).exists
  have cz : Continuous (fun a : Tip P => a.1.z) := Dot.continuous_z.comp continuous_fst
  have ht : ∀ᶠ a in 𝓝 t, Meromorphic.Core P.line h a.1.z ∧ ‖a.2‖ ≤ Real.exp h :=
    (cz.continuousAt.eventually (mem_of_superset (mem_interior_iff_mem_nhds.mp hs) hc)).and
      (continuous_snd.norm.continuousAt.eventually (ge_mem_nhds hn))
  obtain ⟨U,hU,htU,hi⟩ := Dot.lh.isLocallyInjective t.1
  have cg := (continuous_fst.fst.prodMk (cz.comp continuous_snd)).continuousAt (x := (t,t))
  refine ⟨h,hh,?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually ht, continuous_snd.continuousAt.eventually ht,
    ((cz.comp continuous_snd).dist (cz.comp continuous_fst)).continuousAt.eventually
      (ge_mem_nhds (show dist t.1.z t.1.z < Real.exp (-1000*h) by simp [Real.exp_pos])),
    cg.eventually (Dot.sees_open.eventually_mem t.1.sees_self),
    ((Dot.continuousAt_go t.1.sees_self).comp_of_eq cg rfl).eventually (hU.eventually_mem (by simpa)),
    continuous_snd.fst.continuousAt.eventually (hU.eventually_mem htU)] with a x y z w u v
  exact ⟨x.1,y.1,x.2,y.2,z,w,hi u v (Dot.z_go w)⟩

theorem locally_short (t : Tip P) :
    ∀ᶠ a in 𝓝 (t,t), Short a.1 a.2 :=
  let ⟨h,hh,hg⟩ := short_self t
  hg.eventually_nhds.mono fun _ k => ⟨h,hh,k⟩

theorem dense_induction {A T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {f : A → T} (hf : DenseRange f)
    (r : A → A → Prop) (tr : ∀ a b c, r a b → r b c → r a c)
    (near : ∀ x, ∃ s ∈ 𝓝 x, ∀ a b, f a ∈ s → f b ∈ s → r a b)
    (a b : A) : r a b := by
  let Q (x y : T) :=
    ∃ s ∈ 𝓝 x, ∃ t ∈ 𝓝 y, ∀ i j, f i ∈ s → f j ∈ t → r i j
  suffices Q (f a) (f b) from
    let ⟨_,h,_,k,u⟩ := this
    u _ _ (mem_of_mem_nhds h) (mem_of_mem_nhds k)
  apply PreconnectedSpace.induction₂' Q
  · intro x
    obtain ⟨s,hx,w⟩ := near x
    exact (eventually_eventually_nhds.mpr hx).mono fun y hy =>
      ⟨⟨s,hx,s,hy,w⟩,⟨s,hy,s,hx,w⟩⟩
  · constructor
    rintro x y z ⟨s,hx,t,hy,g⟩ ⟨t',hy',u,hz,h⟩
    obtain ⟨_,⟨ht,ht'⟩,k,rfl⟩ :=
      mem_closure_iff_nhds.mp (hf y) _ (inter_mem hy hy')
    exact ⟨s,hx,u,hz, fun i j hi hj => tr i k j (g _ _ hi ht) (h _ _ ht' hj)⟩

/-! ## Weaving -/

open Matrix
variable [Fintype ι] [DecidableEq ι] {X : Vertex P ι}

def Join (d : ℕ) (X : Vertex P ι) (m n : Port P ι) (M : Matrix (Ix d ι) (Ix d ι) ℤ) :=
  ∃ l : List (Leg (Port P ι) d ι), OAI.Combinatorics.IsDirectedWalk Leg.src Leg.dst l m n ∧
    (∀ j ∈ l, j.Valid X) ∧
    ∀ a L, (l.map (Leg.ideal a L)).prod = pinch a L M

theorem Join.refl (m) : Join d X m m 0 :=
  ⟨[], .nil, by simp, by simp [pinch_zero]⟩

theorem Join.add {m n o A B} (h : Join d X m n A) (g : Join d X n o B) :
    Join d X m o (A+B) := by
  obtain ⟨l,hl,vl,il⟩ := h
  obtain ⟨r,hr,vr,ir⟩ := g
  exact ⟨r ++ l, hr.append hl, fun j hj =>
    (List.mem_append.mp hj).elim (vr j) (vl j), fun a L => by
      rw [add_comm,List.map_append,List.prod_append,ir,il,pinch_add]⟩

theorem Join.trans {m n o} (h : Join d X m n 0) (g : Join d X n o 0) :
    Join d X m o 0 := by simpa using h.add g

open Function

theorem update_join (m : Port P ι) (j : ι) (a b) :
    Join d X (update m j a) (update m j b) 0 := by
  refine dense_induction (rich X)
    (fun a b => Join d X (update m j a) (update m j b) 0)
    (fun _ _ _ => Join.trans) (fun x => ?_) a b
  obtain ⟨s,hs,t,ht,h⟩ := mem_nhds_prod_iff.mp (locally_short x)
  refine ⟨s ∩ t, inter_mem hs ht, fun u v hu hv =>
    ⟨[.travel (update m j u) (update m j v) j], OAI.Combinatorics.IsDirectedWalk.single,
      ?_, by simp [Leg.ideal,pinch_zero]⟩⟩
  intro e he
  obtain rfl := List.mem_singleton.mp he
  refine ⟨?_,?_⟩
  · rintro ⟨k, _|_⟩ hk
    · rfl
    · have hne : k ≠ j := fun eq => hk (by rw [eq])
      simp [Port.read,hne]
  · simpa only [Port.tip_post, Port.read, update_self, Set.mem_ofPred_eq] using
      h (a := (u.showTip X,v.showTip X)) ⟨hu.1,hv.2⟩

theorem zero_join (m n : Port P ι) : Join d X m n 0 := by
  suffices ∀ (s : Finset ι) n, (∀ k ∉ s, m k = n k) → Join d X m n 0 from
    this .univ n (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro n h
    rw [show n = m from (funext fun k => h k (by simp)).symm]
    exact .refl m
  | @insert j s _ ih =>
    intro n h
    apply (ih (update n j (m j)) ?_).trans
    · simpa using update_join (X := X) (d := d) n j (m j) (n j)
    · intro k hk
      by_cases e : k = j
      · subst k; simp
      simpa [e] using h k (by simp [e,hk])

theorem matrix_join (m : Port P ι) (M : Matrix (Ix d ι) (Ix d ι) ℤ) :
    Join d X m m M := by
  let b := posMany ι ℤ d
  let u (w i) := b.repr (M i) w
  have e : ∑ w, vecMulVec (u w) (b w) = M := by
    ext i j
    simpa [Matrix.sum_apply, vecMulVec, u] using congrFun (b.sum_repr (M i)) j
  rw [← e]
  apply Finset.sum_induction _ (Join d X m m) (fun _ _ => Join.add) (.refl m)
  intro w _
  unfold b
  rw [posMany_eq ι P]
  generalize (fun i => P.basis.wordPath P.one P.one (w i).val) = g
  have h : Join d X (Port.fold g) (Port.fold g)
      (vecMulVec (u w) (bettiTensor ℤ d g)) := by
    refine ⟨[.pull (Port.fold g) (u w) (bettiTensor ℤ d g)], OAI.Combinatorics.IsDirectedWalk.single, ?_, ?_⟩
    · intro j hj
      obtain rfl := List.mem_singleton.mp hj
      exact ⟨g,rfl,rfl⟩
    · simp [Leg.ideal,cable]
  simpa using ((zero_join m _).add h).add (zero_join _ m)

end Itinerary

variable [Fintype ι] [DecidableEq ι]

structure Pattern (X : Vertex P ι) (l : List (Leg (Port P ι) d ι)) : Prop where
  walkValid : OAI.Combinatorics.IsDirectedWalk Leg.src Leg.dst l Port.origin Port.origin
  valid : ∀ j ∈ l, j.Valid X
  ideal a L : (l.map (Leg.ideal a L)).prod = feedback a L (Ix d ι)

/-- The planned itinerary. -/
theorem weave (d : ℕ) (X : Vertex P ι) : ∃ l, Pattern (d := d) X l := by
  obtain ⟨l,h,v,i⟩ := Itinerary.matrix_join (d := d) (X := X) Port.origin 1
  refine ⟨.reflect Port.origin :: l, OAI.Combinatorics.IsDirectedWalk.cons h, ?_, ?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | g
    · trivial
    · exact v j g
  · intro a L
    rw [List.map_cons,List.prod_cons,i,pinch_one]
    rfl

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Waypoints
section

/-!
# Waypoints and step matrices

Interpret a finite itinerary in the iterated limit and construct a polynomial matrix
for each step.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Holonomy Matrix Calibration Filter Topology Speed
open scoped Kronecker

section
variable {I J T : Type*} [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
  {l : Filter I} {u : Ultrafilter J} {x : T} {f : I → J → T}
  [Nonempty T]

theorem curry_limits (hx : Tendsto (Function.uncurry f) (l.curry u) (𝓝 x)) :
    Tendsto (fun i => limUnder u (f i)) l (𝓝 x) ∧
    ∀ᶠ i in l, Tendsto (f i) u (𝓝 (limUnder u (f i))) := by
  have aux (s : Set T) (c : IsCompact s) (h : s ∈ 𝓝 x) :
      ∀ᶠ i in l, limUnder u (f i) ∈ s ∧ Tendsto (f i) u (𝓝 (limUnder u (f i))) := by
    filter_upwards [mem_curry_iff.mp (hx h)] with i hi
    obtain ⟨y,hy,t⟩ := isCompact_iff_ultrafilter_le_nhds'.mp c (u.map (f i)) hi
    change Tendsto (f i) u (𝓝 y) at t
    rw [t.limUnder_eq]
    exact ⟨hy,t⟩
  constructor
  · apply (compact_basis_nhds x).tendsto_right_iff.mpr
    exact fun s hs => (aux s hs.2 hs.1).mono fun _ k => k.1
  · obtain ⟨s,c,h⟩ := exists_compact_mem_nhds x
    exact (aux s c h).mono fun _ k => k.2

end

variable {p : Plan}

/-- Settings for one program. -/
structure Job (f : SelectedScales p) (P : Pole) (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) where
  X : Vertex P ι
  w : Waist p
  B : ℕ → ℕ
  band : BandFits p B
  tw : Twists f d ι B
  Y : ℕ → Vertex P ι
  Z : f.I → p.P → ℕ → Vertex P ι
  seed : Propagates f d B X tw Y Z
  η : ℝ
  pos : 0 < η
  R : ℝ

variable {f : SelectedScales p} {P : Pole} {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- One inspection. -/
structure View (f : SelectedScales p) (P : Pole) (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ)
    extends Job f P ι d where
  s : p.P
  θ : f.I → Pairing.Phases

abbrev levels (f : SelectedScales p) : Filter (f.I × ℕ) := Filter.curry f.V cloud

namespace View

variable (v : View f P ι d)

noncomputable abbrev on (i b) := v.Z i v.s b
noncomputable abbrev sgm (i b) := f.σ i v.s b

noncomputable def center (i : f.I) : Vertex P ι := limUnder cloud (v.on i)

theorem tendsto_on : Tendsto (fun a => v.on a.1 a.2) (levels f) (𝓝 v.X) :=
  v.seed.tendsto v.s

theorem limits :
    Tendsto v.center f.V (𝓝 v.X) ∧
    ∀ᶠ i in f.V, Tendsto (v.on i) cloud (𝓝 (v.center i)) := by
  have : LocallyCompactSpace (Dot P) := Arcs.Scene.lc_of_local Dot.lh
  exact curry_limits v.tendsto_on

noncomputable abbrev z (i : f.I) (b) := Phase.z (v.w.S (f.n i)) (v.θ i b)
noncomputable abbrev zf (i : f.I) := Phase.z (v.w.S (f.n i)) (v.θ i).tip

theorem tendsto_z : Tendsto (fun a => v.z a.1 a.2) (levels f) (𝓝 0) :=
  tendsto_phase (f.tendsto.comp (tendsto_fst.mono_left curry_le_prod)) v.w _

theorem tendsto_zf : Tendsto v.zf f.V (𝓝 0) :=
  tendsto_phase f.tendsto v.w _

theorem tendsto_z_inner (i) : Tendsto (v.z i) cloud (𝓝 (v.zf i)) :=
  (Phase.continuous_z _).continuousAt.tendsto.comp (v.θ i).tendsto_tip

theorem tendsto_post (m : Port P ι) :
    Tendsto (fun a => m.post (v.on a.1 a.2)) (levels f) (𝓝 (m.post v.X)) :=
  (m.cont.tendsto _).comp v.tendsto_on

theorem sees (m : Port P ι) :
    ∀ᶠ a in levels f, (m.post (v.on a.1 a.2)).Sees (v.z a.1 a.2) :=
  ((v.tendsto_post m).prodMk_nhds v.tendsto_z).eventually
    (m.post v.X).sees_zero.nhds

theorem sees_center (m : Port P ι) :
    ∀ᶠ i in f.V, (m.post (v.center i)).Sees (v.zf i) :=
  (((m.cont.tendsto _).comp v.limits.1).prodMk_nhds v.tendsto_zf).eventually
    (m.post v.X).sees_zero.nhds

noncomputable def node (m : Port P ι) : Node f P ι where
  ref := (m.post v.X).site
  site i := (m.post (v.center i)).eval (v.zf i)
  actual i b := (m.post (v.on i b)).eval (v.z i b)
  tendsto := Vertex.tendsto_eval ((m.cont.tendsto _).comp v.limits.1) v.tendsto_zf
  inner := by
    filter_upwards [v.sees_center m, v.limits.2] with i hi ti
    exact hi.cont.tendsto.comp (((m.cont.tendsto _).comp ti).prodMk_nhds (v.tendsto_z_inner i))

theorem root : (v.node Port.origin).ref = v.X.site := by
  simp [node, Port.post_origin]

theorem fast (c : ℝ) (hc : 0 < c) :
    ∀ᶠ i in f.V,
      dist ((v.node Port.origin).site i).z (v.X.eval (v.zf i)).z ≤
        Real.exp (-c * p.K (f.n i)) := by
  simp only [node, Port.post_origin]
  filter_upwards [
    (v.limits.1.prodMk_nhds v.tendsto_zf).eventually v.X.sees_zero.nhds,
    ((tendsto_const_nhds (x := v.X)).prodMk_nhds v.tendsto_zf).eventually v.X.sees_zero.nhds,
    v.tendsto_zf.norm.eventually (ge_mem_nhds (by simp : ‖(0:ℂ)‖ < 1)),
    v.limits.2, v.seed.fast v.s (c+1) (by positivity)]
    with i hx hy hs t e
  have g : dist (v.center i).state v.X.state ≤ Real.exp (-(c+1) * p.K (f.n i)) :=
    le_of_tendsto (((Vertex.continuous_state.tendsto _).comp t).dist tendsto_const_nhds) e
  apply (Vertex.Sees.dist_eval hx hy hs).trans
  rw [show -c * p.K (f.n i) = p.K (f.n i) + -(c+1) * p.K (f.n i) by ring, Real.exp_add]
  exact mul_le_mul (by linarith [Real.add_one_le_exp (p.K (f.n i)), p.one_lt_K (f.n i)])
    g dist_nonneg (Real.exp_pos _).le

theorem allowed {e : Leg (Port P ι) d ι} (h : e.Valid v.X) :
    e.Allowed v.node := by
  cases e with
  | travel m n j =>
    exact Eventually.of_forall fun i => Travel.replace_eval h _ _
  | pull m u col =>
    obtain ⟨g,rfl,rfl⟩ := h
    filter_upwards [v.sees_center (Port.fold g)] with i hi
    unfold Green
    change _ *ᵥ (Int.castRingHom _ ∘ _) = _
    rw [map_bettiTensor]
    exact (Port.folds_eval g hi).cmp_unit d
  | reflect => trivial

end View

/-! ## Gate covariance -/

noncomputable def markedTip (d a : ℕ) (L : Type) (j : ι)
    (X : Vertex P ι) : Meromorphic.Vertex (cover P d a) (RegisterPair a L (Ix d ι)) :=
  ⟨mark d a L j (X.site (j,true)), X.slope (j,true)⟩

noncomputable def Leg.gate (Y : Vertex P ι) (a : ℕ) (L : Type)
    [Fintype L] [DecidableEq L] (D M : ℕ) :
    Leg (Port P ι) d ι → Matrix (Fin D × RegisterPair a L (Ix d ι)) (Fin D × RegisterPair a L (Ix d ι))
      (Polynomial ℂ)
  | travel m n j => Meromorphic.trip (markedTip d a L j (m.post Y))
      (markedTip d a L j (n.post Y)) D M
  | pull _ u v => 1 ⊗ₖ (cable a L u v).pmat _
  | reflect _ => 1 ⊗ₖ (mirror a L (Ix d ι)).pmat _

section
variable (a : ℕ) (L : Type) {σ : Places.Arch} {X Y Z : Vertex P ι}

omit [Fintype ι] in
theorem Replace.resets_eq {j : ι} {s s' : Holonomy.Site P ι} (h : Replace j s s') :
    resets j s = resets j s' := by
  funext k
  by_cases e : k = (j,true)
  · subst k; simp [resets]
  · simpa [resets,e] using h k e

variable [HasMarkedCover]

theorem tip_mirror (d : ℕ) (j : ι) (r : Vertex.Rel σ Y Z) :
    Meromorphic.Vertex.Mirror σ
      (galPair d a L σ (resets j Y.site) (resets j Z.site))
      (galPair d a L σ Y.site Z.site)
      (markedTip d a L j Y) (markedTip d a L j Z) :=
  ⟨r.1 _, r.2 _, fun _ _ hx => (sound_marker P d a).gal L j r.1 hx⟩

theorem Leg.Valid.covariant [Curves.ProGalois]
    (kit : Meromorphic.HeightEstimates.{0}) [Fintype L] [DecidableEq L]
    (D M : ℕ) (r : Vertex.Rel σ Y Z) (hi : σ Complex.I = Complex.I)
    {e : Leg (Port P ι) d ι} (h : e.Valid X) :
    Covariant σ
      (galPair d a L σ (e.dst.post Y).site (e.dst.post Z).site)
      (galPair d a L σ (e.src.post Y).site (e.src.post Z).site)
      (e.gate Y a L D M)
      (e.gate Z a L D M) := by
  cases e with
  | travel m n j =>
    apply kit.mirror (cover_deg_pos ..)
      (tip_mirror a L d j (m.rel r hi))
    rw [(Travel.replace h Y).resets_eq, (Travel.replace h Z).resets_eq]
    exact tip_mirror a L d j (n.rel r hi)
  | pull m u col =>
    obtain ⟨g,rfl,rfl⟩ := h
    exact Covariant.perm _ _ (cable_galPair d a L
      ((Port.fold g).rel r hi).1 (Port.folds g Y) (Port.folds g Z) u)
  | reflect m =>
    exact Covariant.perm _ _ ((mirror_innerPerm a L (Ix d ι) _).symm)

end

/-! ## The program -/

namespace Job
variable (j : Job f P ι d)

def D (n : ℕ) := (exists_modes p n j.pos).choose

theorem modes (n : ℕ) : Modes p n j.η (j.D n) :=
  (exists_modes p n j.pos).choose_spec

def precision := max j.R 1

theorem precise : 0 < j.precision := zero_lt_one.trans_le (le_max_right ..)

theorem degree_pos (n : ℕ) : 0 < 4 * j.precision / j.w.S n :=
  div_pos (mul_pos (by norm_num) j.precise) (j.w.S_pos n)

def M (n b : ℕ) : ℕ :=
  (exists_count p n (j.degree_pos n)).choose b

theorem degree_lim (n : ℕ) :
    Tendsto (fun b => p.t n b * (j.M n b : ℝ)) cloud
      (𝓝 (4 * j.precision / j.w.S n)) :=
  (exists_count p n (j.degree_pos n)).choose_spec

abbrev rack := wireRack d ι j.B j.D

noncomputable def op (e : Leg (Port P ι) d ι) : Raw j.rack := fun n b =>
  e.gate (j.Y n) (j.B n) (Calibration.Site b) (j.D n b) (j.M n b)

noncomputable def program (l : List (Leg (Port P ι) d ι)) :
    Pairing.Program (doubleRack d ι j.B j.D) :=
  fun n b => OAI.Analysis.BlockShear.blockDilation (l.map (fun e => j.op e n b)).prod

end Job

namespace View
variable (v : View f P ι d)

noncomputable def shadow (i : f.I) (e : Leg (Port P ι) d ι) :
    wireMats d ι v.B v.D (f.n i) := fun b =>
  (e.gate (v.on i b) (v.B (f.n i)) (Calibration.Site b) (v.D (f.n i) b)
    (v.M (f.n i) b)).map (Polynomial.eval (v.z i b))

noncomputable def whole (i : f.I) (l : List (Leg (Port P ι) d ι)) :
    wireMats d ι v.B v.D (f.n i) := fun b =>
  (l.map (fun e => v.shadow i e b)).prod

theorem run [Curves.ProGalois] [HasMarkedCover] (kit : Meromorphic.HeightEstimates.{0})
    {l : List (Leg (Port P ι) d ι)} (h : Pattern v.X l) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      MatrixHeight.run (v.sgm i b) (v.z i b) (v.program l (f.n i) b).val =
        (1 ⊗ₖ (twistPair v.tw i v.s b)⁻¹.pmat ℂ) *
          (OAI.Analysis.BlockShear.blockDilation (v.whole i l b)).val *
          (1 ⊗ₖ (twistPair v.tw i v.s b).pmat ℂ) := by
  filter_upwards [v.seed.matched v.s] with i hi
  filter_upwards [hi] with b hb
  let t (m : Port P ι) := galPair d (v.B (f.n i)) (Calibration.Site b) (v.sgm i b)
    (m.post (v.Y (f.n i))).site (m.post (v.on i b)).site
  have e : t Port.origin = twistPair v.tw i v.s b := by
    unfold t
    rw [Port.post_origin, Port.post_origin, galPair, galPerm, hb.2.2]
  rw [← e]
  exact run_blockDilation h.walkValid t (fun j => v.op j (f.n i) b)
    (fun j => j.gate (v.on i b) (v.B (f.n i)) (Calibration.Site b)
      (v.D (f.n i) b) (v.M (f.n i) b))
    (fun j hj => (h.valid j hj).covariant _ _ kit _ _ hb.2.1 hb.1) (v.z i b)

end View
end OAI.NumberTheory.Transcendence.Schanuel.PathTransport

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Cost
section

/-!
# Cost of a path approximation

The bounds on the mode counts absorb the squares of the heights and the logarithm
of the splitting bound for the cover.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Holonomy Calibration Filter Topology Speed
open scoped Kronecker

variable {p : Plan}

/-- Charging for height. -/
theorem cheap_height_sq (w : Waist p) {r : ℕ → ℕ → ℝ}
    (h : p.Bounded (fun n b => p.t n b * w.S n * r n b)) :
    p.Cheap (fun n b => r n b * p.h n ^ 2) := by
  obtain ⟨a,ha,h⟩ := h.witness
  refine ⟨a, h.mono fun n hn => hn.mono fun b hb => ?_⟩
  have hs := w.S_pos n
  have hh := p.h_pos n
  calc
    _ = (p.t n b * w.S n * r n b) * (p.h n ^ 2 / w.S n) := by field_simp
    _ ≤ a * (p.h n ^ 2 / w.S n) := by gcongr
    _ = a * p.h n ^ 3 / (w.S n * p.h n) := by field_simp
    _ ≤ _ := by
      have : 0 < a := zero_lt_one.trans_le ha
      gcongr
      · exact p.K_pos n
      · exact (w.K_lt n).le

theorem log_budget (p : Plan) (c : ℝ) :
    ∀ᶠ n in p.U, c * Real.log (p.K n) ≤ p.h n := by
  have t : Tendsto (fun n => Real.log (p.K n) / p.h n) p.U (𝓝 0) :=
    (isLittleO_log_rpow_atTop p.a_pos).tendsto_div_nhds_zero.comp p.K_grows
  have s := t.const_mul c
  rw [mul_zero] at s
  filter_upwards [s.eventually (ge_mem_nhds zero_lt_one)] with n hn
  exact (div_le_one (p.h_pos n)).mp (by rwa [mul_div_assoc])

theorem BandFits.log {B} (h : BandFits p B) (d : ℕ) :
    ∀ᶠ n in p.U, ∀ g : ℕ, g ≤ (2 ^ B n) ^ d → Real.log g ≤ p.h n := by
  obtain ⟨c,h⟩ := h
  filter_upwards [h, log_budget p (d * (c * Real.log 2))] with n hn tn
  intro g hg
  rcases g.eq_zero_or_pos with e | e
  · rw [e, Nat.cast_zero, Real.log_zero]
    exact (p.h_pos n).le
  apply (Real.log_le_log (by exact_mod_cast e)
    (show (g : ℝ) ≤ (2 ^ B n) ^ d by exact_mod_cast hg)).trans
  rw [Real.log_pow, Real.log_pow]
  apply le_trans _ tn
  rw [mul_assoc (d:ℝ), mul_right_comm c]
  gcongr

namespace Job

variable {f : SelectedScales p} {P : Pole} {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (j : Job f P ι d)

theorem countD :
    p.Bounded (fun n b => p.t n b * j.w.S n * (j.D n b : ℝ)) := by
  refine ⟨j.η + 1, ?_⟩
  filter_upwards [(H_ratio_grows p).eventually (eventually_ge_atTop 1)] with n hn
  filter_upwards [(j.modes n).eventually (ge_mem_nhds (lt_add_one j.η))] with b hb
  rw [mul_right_comm]
  apply le_trans _ hb
  have := p.t_pos n b
  gcongr
  exact (j.w.S_lt n).le.trans ((one_le_div (p.K_pos n)).mp hn)

theorem countM :
    p.Bounded (fun n b => p.t n b * j.w.S n * j.M n b) := by
  refine ⟨4 * j.precision + 1, .of_forall fun n => ?_⟩
  have t := (j.degree_lim n).mul_const (j.w.S n)
  rw [div_mul_cancel₀ _ (j.w.S_pos n).ne'] at t
  filter_upwards [t.eventually (ge_mem_nhds (lt_add_one _))] with b hb
  rwa [mul_right_comm]

def cost (c c' : ℝ) (n b : ℕ) :=
  (c' + c * ((j.D n b : ℝ) + j.M n b)) * p.h n ^ 2

theorem cheap_cost {c : ℝ} (hc : 0 ≤ c) (c' : ℕ → ℝ) :
    p.Cheap (fun n b => j.cost c (c' n) n b) := by
  simp only [cost, add_mul, mul_assoc c]
  refine (Plan.Cheap.constCloud _).add (Plan.Cheap.const_mul ?_ hc)
  exact (cheap_height_sq j.w j.countD).add (cheap_height_sq j.w j.countM)

theorem height (m : Port P ι) :
    ∀ᶠ n in p.U, (m.post (j.Y n)).HasHeight (p.μ n) (p.h n) := by
  filter_upwards [j.seed.height, p.h_grows.eventually m.height] with _ h g using g _ _ h

theorem afford_travel [HasMarkedCover] (kit : Meromorphic.HeightEstimates.{0}) (m o : Port P ι) (i : ι) :
    Affordable j.w j.rack (j.op (.travel m o i)) := by
  obtain ⟨c,hc,h⟩ := kit.height P.line
  choose c' hc' pay using fun n => h _ (cover_deg_pos P d (j.B n))
  refine ⟨j.M, _, j.countM, j.cheap_cost (zero_le_one.trans hc) c', ?_⟩
  filter_upwards [j.height m,j.height o,j.band.log (Nat.card (W d)^2),
    p.h_grows.eventually (eventually_ge_atTop 3)] with n hm ho G H
  obtain ⟨g,hg,g_le⟩ := (sound_marker P d (j.B n)).budget
  refine Eventually.of_forall fun b => ?_
  refine (pay n g hg _ _ _
    (markedTip d (j.B n) (Calibration.Site b) i (m.post (j.Y n)))
    (markedTip d (j.B n) (Calibration.Site b) i (o.post (j.Y n)))
    (hm _).1 (hm _).2 (ho _).1 (ho _).2 _ _).mono le_rfl ?_
  have : 0 < c := zero_lt_one.trans_le hc
  have := hc' n
  exact mul_le_mul_of_nonneg_left (by nlinarith only [H, G g g_le]) (by positivity)

open MatrixHeight

theorem free_perm {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (μ : Places.Law) (e : Equiv.Perm β) :
    MeanPolyBound μ 0 0 ((1 : Matrix α α (Polynomial ℂ)) ⊗ₖ e.pmat _) := by
  rw [← Equiv.pmat_refl, ← Equiv.pmat_prodCongr]
  exact MeanPolyBound.permMatrix _

variable [HasMarkedCover]

theorem afford (kit : Meromorphic.HeightEstimates.{0}) (e : Leg (Port P ι) d ι) :
    Affordable j.w j.rack (j.op e) := by
  cases e with
  | travel => exact j.afford_travel kit ..
  | pull => exact .free (fun _ _ => free_perm _ _)
  | reflect => exact .free (fun _ _ => free_perm _ _)

theorem usable (kit : Meromorphic.HeightEstimates.{0}) (l) :
    Pairing.Usable j.w (doubleRack d ι j.B j.D) (j.program l) :=
  Affordable.usable_blockDilation (Affordable.prod l fun e _ => j.afford kit e)

end Job
end OAI.NumberTheory.Transcendence.Schanuel.PathTransport

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Loops
section

/-!
# Construction of loop approximations

The error estimates for individual steps yield the required approximation to the
matrix product around the loop.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Holonomy Matrix Calibration Filter Topology Speed PathCalibration
open scoped Kronecker Matrix.Norms.L2Operator

variable {p : Plan} {f : SelectedScales p} {P : Pole} {d : ℕ} {ι : Type}
  [Fintype ι] [DecidableEq ι]

/-! ## Both ends of a travel, with and without arc evaluation -/

def tipEval (X : Vertex P ι) (s : ℂ) (k : Coord ι) : Tip P :=
  (X.eval s k, X.slope k)

omit [Fintype ι] [DecidableEq ι] in
theorem tendsto_tipEval {A : Type*} {l : Filter A}
    {X : A → Vertex P ι} {x} (hx : Tendsto X l (𝓝 x))
    {s} (hs : Tendsto s l (𝓝 0)) (k) :
    Tendsto (fun i => tipEval (X i) (s i) k) l (𝓝 (x.tip k)) :=
  (tendsto_pi_nhds.mp (Vertex.tendsto_eval hx hs) k).prodMk_nhds
    (tendsto_pi_nhds.mp hx.snd_nhds k)

namespace View

variable (v : View f P ι d)

theorem stitch {m n j} (t : Travel v.X m n j) :
    ∃ h : ℝ, 1 ≤ h ∧ ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      Stitch h ((m.post (v.on i b)).tip (j,true)) ((n.post (v.on i b)).tip (j,true)) ∧
      Stitch h (tipEval (m.post (v.on i b)) (v.z i b) (j,true))
        (tipEval (n.post (v.on i b)) (v.z i b) (j,true)) := by
  obtain ⟨h,hh,ht⟩ := t.short
  exact ⟨h, hh,
    (((Vertex.cont_tip _).continuousAt.tendsto.comp (v.tendsto_post m)).prodMk_nhds
      ((Vertex.cont_tip _).continuousAt.tendsto.comp (v.tendsto_post n)) |>.eventually ht).and
    (((tendsto_tipEval (v.tendsto_post m) v.tendsto_z _).prodMk_nhds
      (tendsto_tipEval (v.tendsto_post n) v.tendsto_z _)).eventually ht)⟩

noncomputable abbrev peg (m : Port P ι) (j : ι) (i b) :=
  mark d (v.B (f.n i)) (Calibration.Site b) j ((v.node m).actual i b (j,true))

noncomputable abbrev pegArc (m : Port P ι) (j : ι) (i b) :=
  markedTip d (v.B (f.n i)) (Calibration.Site b) j (m.post (v.on i b))

section
variable [HasMarkedCover]

theorem peg_arc (m : Port P ι) (j : ι) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      (v.pegArc m j i b).atZ (v.z i b) = v.peg m j i b :=
  (v.sees m).mono fun a hx =>
    (mark_go d (v.B (f.n a.1)) (Calibration.Site a.2) j (hx.atDot (j,true))).symm

theorem peg_move {m n : Port P ι} {j i b h}
    (t : Stitch h (tipEval (m.post (v.on i b)) (v.z i b) (j,true))
        (tipEval (n.post (v.on i b)) (v.z i b) (j,true))) :
    (v.peg m j i b).move (v.peg n j i b).z = v.peg n j i b :=
  (mark_go _ _ _ j t.sees).symm.trans (congrArg _ t.go)

end

/-! ## Arc budget -/

theorem room (h : ℝ) :
    ∀ᶠ n in p.U,
      10*h ≤ 4*v.w.S n / 5 ∧
      ∀ᶠ b in cloud,
        p.t n b * (1000*h*(v.D n b : ℝ) +
          (5*h-4*v.w.S n / 5) * ((v.M n b : ℝ)+1)) ≤ -v.precision := by
  have g : Tendsto (fun n => 1000*h*(v.η / H p n)) p.U (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := v.η)).div_atTop (H_grows p)).const_mul (1000*h)
  filter_upwards [v.w.S_grows.eventually (eventually_ge_atTop (20*h)),
    g.eventually (gt_mem_nhds v.precise)] with n hn kn
  have s := v.w.S_pos n
  refine ⟨by linarith, ?_⟩
  have g₂ := (((v.modes n).lim.const_mul (1000*h)).add
    (((v.degree_lim n).add (p.t_small n)).const_mul (5*h-4*v.w.S n / 5)))
  rw [add_zero] at g₂
  have gap : 1000*h*(v.η / H p n) + (5*h-4*v.w.S n / 5) *
      (4*v.precision / v.w.S n) < -v.precision := by
    calc
      _ < v.precision + (-v.w.S n / 2) * (4*v.precision / v.w.S n) := add_lt_add_of_lt_of_le kn (mul_le_mul_of_nonneg_right (by linarith) (v.degree_pos n).le)

      _ = _ := by field_simp; ring
  filter_upwards [g₂.eventually (ge_mem_nhds gap)] with b hb
  exact le_trans (by ring_nf; exact le_rfl) hb

/-! ## Travel estimates -/

variable [HasMarkedCover]

noncomputable abbrev exactOp (i : f.I) (e : Leg (Port P ι) d ι) :=
  e.matrix v.B v.D v.node i

theorem error_travel (kit : Meromorphic.TransportEstimates.{0}) {m n j} (t : Travel v.X m n j) :
    ∀ᶠ i in f.V, Leakage.Bound (p.sky (f.n i))
      (fun b => v.shadow i (.travel m n j) b - v.exactOp i (.travel m n j) b)
      (-v.precision) := by
  obtain ⟨h,hh,g⟩ := v.stitch t
  filter_upwards [g,f.eventually (v.room h),v.peg_arc m j,v.peg_arc n j]
    with i ti r e e'
  obtain ⟨B,_,k⟩ := kit.bounds (cover_deg_pos P d (v.B (f.n i))) h h hh
  refine Leakage.bound_exp_with_cost B _ ?_ r.2
  filter_upwards [ti,e,e'] with b t a a'
  have h := (k _).arc (v.pegArc m j i b) (v.pegArc n j i b)
    (v.D (f.n i) b) (v.M (f.n i) b) t.1.src t.1.dst t.1.slope t.1.slope'
    _ r.1 (v.z i b) (Phase.norm_z_le (v.w.S_pos _).le _)
  rw [a, a', add_assoc] at h
  exact h

theorem traces_travel (kit : Meromorphic.TransportEstimates.{0}) {m n j} (t : Travel v.X m n j) :
    ∀ᶠ i in f.V, ExpClose (p.sky (f.n i))
      (v.exactOp i (.travel m n j)) (fun _ => 1) := by
  obtain ⟨h,hh,g⟩ := v.stitch t
  filter_upwards [g] with i ti
  have a := (v.modes (f.n i)).tuned v.pos
  have b := a.short_bound (p := v.peg m j i) (q := v.peg n j i)
    kit (cover_deg_pos ..) hh (ti.mono fun _ k => k.2.src)
    (ti.mono fun _ k => k.2.gap) (ti.mono fun _ k => v.peg_move k.2)
  refine ExpClose.of_error ?_ (Leakage.bound_one _) b
  rw [neg_mul, neg_div]
  exact neg_lt_zero.mpr (div_pos (mul_pos (by linarith) a.1) a.2.1)

/-! ## Tracing the itinerary -/

noncomputable def wish (i : f.I) (e : Leg (Port P ι) d ι) :
    wireMats d ι v.B v.D (f.n i) :=
  fun b => 1 ⊗ₖ (e.ideal (v.B (f.n i)) (Calibration.Site b)).pmat ℂ

omit [HasMarkedCover] in
theorem wish_travel (i m n j) :
    v.wish i (.travel m n j) = (fun _ => 1) := by
  funext b
  simp only [wish, Leg.ideal, Equiv.pmat_one, one_kronecker_one]

structure Tested (i : f.I) (e : Leg (Port P ι) d ι) : Prop where
  track : ExpApprox (p.sky (f.n i)) (v.shadow i e) (v.exactOp i e) (-v.R)
  trace : ExpClose (p.sky (f.n i)) (v.shadow i e) (v.wish i e)

omit [HasMarkedCover] in
theorem Tested.perm (i e) (h : v.shadow i e = v.wish i e)
    (h' : v.exactOp i e = v.wish i e) :
    v.Tested i e := by
  have b : Leakage.Bound (p.sky (f.n i)) (v.wish i e) 0 :=
    bound_mode_pmat _ _ _
  constructor
  · rw [h,h']
    exact ExpApprox.refl b
  · rw [h]
    exact ExpClose.refl b

omit [HasMarkedCover] in
theorem eval_perm {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (g : Equiv.Perm β) (z : ℂ) :
    ((1 : Matrix α α (Polynomial ℂ)) ⊗ₖ g.pmat _).map (Polynomial.eval z) =
      1 ⊗ₖ g.pmat ℂ := by
  rw [← Equiv.pmat_refl, ← Equiv.pmat_prodCongr,
    show Polynomial.eval z = Polynomial.evalRingHom z by rfl,
    Equiv.pmat_map, Equiv.pmat_prodCongr, Equiv.pmat_refl]

theorem tested (kit : Meromorphic.TransportEstimates.{0}) {e : Leg (Port P ι) d ι}
    (h : e.Valid v.X) :
    ∀ᶠ i in f.V, v.Tested i e := by
  cases e with
  | travel m n j =>
    filter_upwards [v.error_travel kit h, v.traces_travel kit h]
      with i err tr
    have k := ExpApprox.of_error (neg_nonpos.mpr v.precise.le) tr.left err
    refine ⟨k.mono (neg_le_neg (le_max_left ..)), ?_⟩
    rw [wish_travel]
    exact (k.traces (neg_lt_zero.mpr v.precise)).trans tr
  | pull m u c =>
    exact Eventually.of_forall fun i =>
      Tested.perm v i _ (funext fun _ => eval_perm _ _) rfl
  | reflect m =>
    exact Eventually.of_forall fun i =>
      Tested.perm v i _ (funext fun _ => eval_perm _ _) rfl

theorem runs [Curves.ProGalois] (sheetTransport : Meromorphic.TransportEstimates.{0}) (height : Meromorphic.HeightEstimates.{0})
    {l : List (Leg (Port P ι) d ι)} (h : Pattern v.X l) :
    Runs f v.w d v.B v.D v.R v.X v.tw (v.program l) Port.origin l v.s v.θ v.node := by
  refine ⟨v.root, v.fast, fun e he => v.allowed (h.valid e he), ?_⟩
  have t : ∀ᶠ i in f.V, ∀ e ∈ l, v.Tested i e :=
    (eventually_all_finite l.finite_toSet).mpr fun e he => v.tested sheetTransport (h.valid e he)
  filter_upwards [t, v.run height h] with i t r
  refine ⟨v.whole i l, (fun e he => (t e he).track.right.moderate),
    expApprox_prod l (fun e he => (t e he).track), ?_, r⟩
  have g := expClose_prod_pmat (a := v.shadow i)
    (e := fun j b => j.ideal (v.B (f.n i)) (Calibration.Site b))
    l (fun e he => (t e he).trace)
  simp only [h.ideal] at g
  exact g

end View

theorem LoopApproximation.of_estimates [Curves.ProGalois] [HasMarkedCover]
    (sheetTransport : Meromorphic.TransportEstimates.{0}) (height : Meromorphic.HeightEstimates.{0}) : LoopApproximation where
  walk {p f P ι} _ _ {d B X tw} w band seed := by
    obtain ⟨Y,Z,g⟩ := seed
    obtain ⟨l,h⟩ := weave d X
    refine ⟨_, Port.origin, l, h.walkValid, fun η pos R => ?_⟩
    let j : Job f P ι d := ⟨X,w,B,band,tw,Y,Z,g,η,pos,R⟩
    refine ⟨j.D,j.program l,j.modes,j.usable height l,fun s θ => ?_⟩
    let v : View f P ι d := ⟨j,s,θ⟩
    exact ⟨v.node,v.runs sheetTransport height h⟩

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport

end
end
