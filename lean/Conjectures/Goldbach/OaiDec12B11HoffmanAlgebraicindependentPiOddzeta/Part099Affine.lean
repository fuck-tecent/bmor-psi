import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.LocalAtTarget
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part002SFT
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part012Arrow
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part020Fiber
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part021CohNat
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part030PullH
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part031Covering
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part040Analytic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part041Turn
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part051Units
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part058Perfect
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part096Riemann
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Curves.Paths.Pieces
section

/-!
# Transport of bipartite patches

Topological lemmas for splitting patches after pullback, unramified
or with one critical value.
-/

section
noncomputable section
open Set Topology Filter Function
open scoped unitInterval

namespace OAI.NumberTheory.Transcendence.Curves.Bipartite

variable {X Y A B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X}

namespace Parts

def single (ou : IsOpen U) (h : ContractibleSpace U) : Parts U Unit where
  part _ := U
  open_part _ := ou
  contractible _ := h
  unique _ _ := Subsingleton.elim ..
  union := Set.iUnion_const _

def reindex (P : Parts U A) (e : A ≃ B) : Parts U B where
  part j := P.part (e.symm j)
  open_part _ := P.open_part _
  contractible _ := P.contractible _
  unique h h' := e.symm.injective (P.unique h h')
  union := (e.symm.surjective.iUnion_comp P.part).trans P.union

def sigma {s : A → Set X} {β : A → Type} (P : ∀ i, Parts (s i) (β i))
    (u : ∀ {x i j}, x ∈ s i → x ∈ s j → i = j)
    (e : (⋃ i, s i) = U) : Parts U (Σ i, β i) where
  part a := (P a.1).part a.2
  open_part a := (P a.1).open_part a.2
  contractible a := (P a.1).contractible a.2
  unique := by
    rintro x ⟨i, a⟩ ⟨j, b⟩ hx hx'
    obtain rfl : i = j := u ((P i).sub _ hx) ((P j).sub _ hx')
    cases (P i).unique hx hx'
    rfl
  union := by rw [iUnion_sigma]; simp_rw [Parts.union]; exact e

def image (P : Parts U A) {f : X → Y} (h : IsOpenEmbedding f)
    {V : Set Y} (e : f '' U = V) : Parts V A where
  part i := f '' P.part i
  open_part i := h.isOpenMap _ (P.open_part i)
  contractible i :=
    have := P.contractible i
    (h.toIsEmbedding.homeomorphImage _).symm.contractibleSpace
  unique := by
    rintro x i j ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    cases h.injective e
    exact P.unique hz hw
  union := by rw [← image_iUnion, P.union, e]
def prod [ContractibleSpace X] [DiscreteTopology Y] : Parts (univ : Set (X × Y)) Y where
  part y := Prod.snd ⁻¹' {y}
  open_part _ := (isOpen_discrete _).preimage continuous_snd
  contractible y := Homeomorph.contractibleSpace (Y := X) {
    toFun p := p.val.1
    invFun x := ⟨(x, y), rfl⟩
    left_inv p := Subtype.ext (Prod.ext rfl p.property.symm)
    right_inv _ := rfl
    continuous_toFun := continuous_subtype_val.fst
    continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _
  }
  unique h h' := Eq.trans (Eq.symm h) h'
  union := eq_univ_of_forall fun p => mem_iUnion.mpr ⟨p.2, rfl⟩

lemma of_cover [LocallyPathConnectedSpace X] (ou : IsOpen U) (ct : ContractibleSpace U)
    {f : Y → X} (hc : Continuous f) (h : IsCoveringMapOn f U)
    {x} (hx : x ∈ U) :
    Nonempty (Parts (f ⁻¹' U) (Pfiber f x)) := by
  let x' : U := ⟨x, hx⟩
  have := ou.locallyPathConnectedSpace
  have c := h.isCoveringMap_restrictPreimage U
  have := (c x').discreteTopology_fiber
  obtain ⟨e, -⟩ := Covering.trivial_of_simplyConnected c x'
  let r : Pfiber (U.restrictPreimage f) x' ≃ Pfiber f x :=
    { toFun := fun y => ⟨y.val.val, congrArg Subtype.val y.property⟩
      invFun := fun y => ⟨⟨y.val, show f y.val ∈ U by rw [show f y.val = x from y.property]; exact hx⟩,
        Subtype.ext y.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  refine ⟨(prod.reindex r).image ((ou.preimage hc).isOpenEmbedding_subtypeVal.comp
    e.symm.isOpenEmbedding) ?_⟩
  rw [image_comp, image_univ, e.symm.surjective.range_eq, image_univ, Subtype.range_val]

lemma preimage [LocallyPathConnectedSpace X] [Finite A] (P : Parts U A)
    {f : Y → X} (hc : Continuous f) (h : IsCoveringMapOn f U)
    (hf : ∀ x ∈ U, Finite (Pfiber f x)) :
    ∃ B : Type, Finite B ∧ Nonempty (Parts (f ⁻¹' U) B) ∧
      ∀ d, (∀ x ∈ U, Nat.card (Pfiber f x) = d) → Nat.card B = Nat.card A * d := by
  choose x hx using fun a => (P.path a).nonempty
  let Q := fun a => Classical.choice (of_cover (P.open_part a) (P.contractible a) hc
    (h.mono (P.sub a)) (hx a))
  have : ∀ a, Finite (Pfiber f (x a)) := fun a => hf _ (P.sub a (hx a))
  refine ⟨Σ a, Pfiber f (x a), inferInstance,
    ⟨sigma Q (fun h₁ h₂ => P.unique h₁ h₂) (by rw [← preimage_iUnion, P.union])⟩,
    fun d hd => ?_⟩
  let := Fintype.ofFinite A
  rw [Nat.card_sigma]
  simp [hd _ (P.sub _ (hx _)), Nat.card_eq_fintype_card]

end Parts

/-- Contracting into a small piece. -/
lemma contractible_via (f : C(X, Y)) (g : C(Y, X)) [ContractibleSpace Y]
    (h : (ContinuousMap.id X).Homotopic (g.comp f)) : ContractibleSpace X := by
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨x, e⟩ := ((id_nullhomotopic Y).comp_left f).comp_right g
  exact ⟨x, h.trans e⟩

lemma Parts.of_basin (S : A → Set X)
    (ct : ∀ a, ContractibleSpace (S a))
    (uniq : ∀ {x a b}, x ∈ S a → x ∈ S b → a = b)
    (H : C(I × X, X)) (h0 : ∀ x, H (0, x) = x)
    (h1 : ∀ x, ∃ a, S a ∈ 𝓝 (H (1, x)))
    (stay : ∀ a, ∃ x ∈ S a, H (1, x) ∈ S a) :
    Nonempty (Parts (univ : Set X) A) := by
  choose k hk' using h1
  have hk x := mem_of_mem_nhds (hk' x)
  have endc : Continuous (fun x => H (1, x)) :=
    H.continuous.comp (continuous_const.prodMk continuous_id)
  have kl : IsLocallyConstant k := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [endc.continuousAt (hk' x)] with z hz
    exact uniq (hk z) hz
  let P a := {x | k x = a}
  refine ⟨⟨P, fun a => kl {a}, ?_, fun h h' => Eq.trans (Eq.symm h) h',
    eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨k x, rfl⟩)⟩⟩
  intro a
  obtain ⟨x, hx, hx'⟩ := stay a
  have := ct a
  have spa : S a ⊆ P a := fun _ hy =>
    ((kl.comp_continuous (show Continuous (Subtype.val : S a → X) from continuous_subtype_val)).apply_eq_of_preconnectedSpace
      ⟨_, hy⟩ ⟨x, hx⟩).trans (uniq (hk x) hx')
  have hit (x : P a) : H (1, x) ∈ S a := by have h := hk x.val; rwa [show k x.val = a from x.property] at h
  have maps (p : I × P a) : H (p.1, p.2) ∈ P a := by
    have hc : Continuous (fun t => H (t, p.2)) :=
      H.continuous.comp (continuous_id.prodMk continuous_const)
    exact ((kl.comp_continuous hc).apply_eq_of_preconnectedSpace p.1 1).trans
      (spa (hit p.2))
  let f : C(P a, S a) := ⟨_, (endc.comp continuous_subtype_val).subtype_mk hit⟩
  refine contractible_via f ⟨inclusion spa, continuous_inclusion _⟩ ⟨⟨⟨_,
    (H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk maps⟩,
      fun x => Subtype.ext (h0 x.val), fun x => rfl⟩⟩

/-- Homotopy lifting across a discriminant for homotopies
stationary near the discriminant. -/
lemma lift_stationary {f : X → Y} {s : Set Y} (hc : Continuous f)
    (hs : IsOpen s) (hf : IsCoveringMapOn f s)
    (h : C(I × X, Y)) (h0 : ∀ x, h (0, x) = f x)
    (hm : ∀ t x, f x ∈ s → h (t, x) ∈ s)
    (hid : ∀ x, f x ∉ s → ∀ᶠ z in 𝓝 x, ∀ t, h (t, z) = f z) :
    ∃ H : C(I × X, X), (∀ x, H (0, x) = x) ∧ (∀ t x, f (H (t, x)) = h (t, x)) ∧
      ∀ t x, f x ∉ s → H (t, x) = x := by
  classical
  let u := f ⁻¹' s
  have c := hf.isCoveringMap_restrictPreimage s
  let a : C(I × u, s) :=
    ⟨_, (h.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk
      (fun p => hm _ _ p.2.property)⟩
  let b : C(I × u, u) := c.liftHomotopy a (.id _) (fun x => Subtype.ext (h0 x))
  have b0 x : b (0, x) = x := c.liftHomotopy_zero ..
  have bl t x : f (b (t, x)) = h (t, x.val) :=
    congrArg Subtype.val (congrFun (c.liftHomotopy_lifts a (.id _) _) _)
  have fix t (x : u) (hx : ∀ t, h (t, x.val) = f x.val) : b (t, x) = x :=
    (c.const_of_comp (g := fun t => b (t, x))
      (b.continuous.comp (continuous_id.prodMk continuous_const))
      (fun _ _ => Subtype.ext (by simp only [restrictPreimage_coe, bl, hx])) t 0).trans (b0 x)
  let H (p : I × X) := if hp : f p.2 ∈ s then (b (p.1, ⟨p.2, hp⟩)).val else p.2
  have cont : Continuous H := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, x⟩
    by_cases hx : f x ∈ s
    · have e : H ∘ Prod.map id Subtype.val = Subtype.val ∘ b := by
        funext p; exact dite_eq_left p.2.property
      exact (IsOpenEmbedding.id.prodMap (hs.preimage hc).isOpenEmbedding_subtypeVal).continuousAt_iff.mp
        (show ContinuousAt (H ∘ Prod.map id Subtype.val) (t, (⟨x, hx⟩ : u)) from
          e.symm ▸ (continuous_subtype_val.comp b.continuous).continuousAt)
    · apply continuous_snd.continuousAt.congr
      filter_upwards [continuous_snd.continuousAt.eventually (hid x hx)] with p hp
      unfold H
      split
      · rw [fix _ _ hp]
      · rfl
  refine ⟨⟨H, cont⟩, ?_, ?_, fun t x hx => dite_eq_right hx⟩
  · intro x; simp [H, b0]
  · intro t x
    by_cases hx : f x ∈ s
    · exact (congrArg f (dite_eq_left hx)).trans (bl t _)
    · exact (congrArg f (dite_eq_right hx)).trans ((hid x hx).self_of_nhds t).symm

/-- Can shrink into any neighborhood of a, through maps stationary
near a and preserving its complement. -/
def ShrinksTo (a : Y) : Prop :=
  ∀ W ∈ 𝓝 a, ∃ h : C(I × Y, Y),
    (∀ y, h (0, y) = y) ∧ (∀ y, h (1, y) ∈ W) ∧
    (∀ᶠ y in 𝓝 a, ∀ t, h (t, y) = y) ∧
    (∀ y, y ≠ a → ∀ t, h (t, y) ≠ a)

lemma Parts.of_ramified [StronglyLocallyContractibleSpace X] [T2Space X] [T1Space Y]
    {a : Y} (ha : ShrinksTo a) {f : X → Y} (hc : Continuous f) (hf : IsClosedMap f)
    (fin : (f ⁻¹' {a}).Finite) (cv : IsCoveringMapOn f ({a}ᶜ)) :
    Nonempty (Parts (univ : Set X) (Pfiber f a)) := by
  obtain ⟨U, op, disj⟩ := fin.t2_separation
  choose S s using fun x : Pfiber f a =>
    (contractible_basis x.val).mem_iff.mp ((op x).2.mem_nhds (op x).1)
  let K := ⋃ x, interior (S x)
  have w : (f '' Kᶜ)ᶜ ∈ 𝓝 a := by
    refine (hf _ (isOpen_iUnion (fun _ => isOpen_interior)).isClosed_compl).isOpen_compl.mem_nhds ?_
    rintro ⟨x, hx, h⟩
    exact hx (mem_iUnion.mpr ⟨⟨x, h⟩, mem_interior_iff_mem_nhds.mpr (s ⟨x, h⟩).1.1⟩)
  obtain ⟨h, h0, h1, hid, hm⟩ := ha _ w
  obtain ⟨H, H0, l, id⟩ := lift_stationary hc (isClosed_singleton.isOpen_compl) cv
    ⟨_, h.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd))⟩
    (fun x => h0 _) (fun t x hx => hm _ hx t)
    (fun x hx => hc.continuousAt.eventually
      ((show f x = a from not_not.mp hx).symm ▸ hid))
  refine of_basin S (fun _ => (s _).1.2) ?_ H H0 ?_ ?_
  · intro x b c hb hc
    refine Subtype.ext (by_contra fun ne =>
      Set.disjoint_left.mp (disj b.property c.property ne) ((s b).2 hb) ((s c).2 hc))
  · intro x
    have : H (1, x) ∈ K := by
      by_contra hn
      exact h1 (f x) ⟨_, hn, l 1 x⟩
    obtain ⟨z, hz⟩ := mem_iUnion.mp this
    exact ⟨z, mem_interior_iff_mem_nhds.mp hz⟩
  · intro z
    have hz := mem_of_mem_nhds (s z).1.1
    exact ⟨z, hz, by rw [id 1 z (not_not.mpr z.property)]; exact hz⟩

lemma shrinks_convex {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} (hs : Convex ℝ s) (a : s) : ShrinksTo a := by
  intro W hW
  obtain ⟨ε, he, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hW
  let r (x : s) := ε / max ε (dist x a)
  have d x : 0 < max ε (dist x a) := he.trans_le (le_max_left ..)
  have rp x : 0 < r x := div_pos he (d x)
  have ru x : r x ≤ 1 := (div_le_one (d x)).mpr (le_max_left ..)
  let k (p : I × s) := 1 - p.1 * (1 - r p.2)
  have kp p : 0 < k p := by
    have q := mul_le_of_le_one_left (sub_nonneg.mpr (ru p.2)) p.1.property.2
    unfold k
    linarith [rp p.2]
  have ku p : k p ≤ 1 := sub_le_self _ (mul_nonneg p.1.property.1 (sub_nonneg.mpr (ru p.2)))
  let h : C(I × s, s) := by
    have rc : Continuous r := continuous_const.div
      (continuous_const.max (continuous_id.dist continuous_const)) (fun x => (d x).ne')
    have kc : Continuous k := by unfold k; fun_prop
    exact ⟨fun p => ⟨(1-k p) • a.val + k p • p.2.val,
      hs a.property p.2.property (sub_nonneg.mpr (ku p)) (kp p).le (sub_add_cancel ..)⟩,
      by fun_prop⟩
  have dist_eq t y : dist (h (t, y)) a = k (t, y) * dist y a := by
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have e : (h (t, y)).val - a.val = k (t, y) • (y.val - a.val) := by
      simp [h, sub_smul, smul_sub]
      abel
    rw [e, norm_smul, Real.norm_of_nonneg (kp _).le]
  refine ⟨h, fun y => Subtype.ext (by simp [h, k]), ?_, ?_, ?_⟩
  · intro y
    apply sub
    rw [Metric.mem_closedBall, dist_eq, show k (1, y) = r y by simp [k]]
    rw [show r y = ε / _ from rfl, div_mul_eq_mul_div, div_le_iff₀ (d y)]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) he.le
  · filter_upwards [Metric.closedBall_mem_nhds a he] with y hy t
    exact Subtype.ext (by simp [h, k, r, max_eq_left (Metric.mem_closedBall.mp hy), he.ne'])
  · intro y ne t
    rw [← dist_pos, dist_eq]
    exact mul_pos (kp _) (dist_pos.mpr ne)

lemma Parts.ramified_convex [StronglyLocallyContractibleSpace X] [T2Space X]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} (hs : Convex ℝ s) (op : IsOpen s) {a : V} (ha : a ∈ s)
    {f : X → V} (hc : Continuous f) (hf : IsClosedMap f)
    (fin : (f ⁻¹' {a}).Finite) (cv : IsCoveringMapOn f (s \ {a})) :
    ∃ B : Type, Finite B ∧ Nonempty (Parts (f ⁻¹' s) B) := by
  let x : s := ⟨a, ha⟩
  have hfin : ((s.restrictPreimage f) ⁻¹' {x}).Finite := by
    apply (fin.preimage Subtype.val_injective.injOn).subset
    intro y hy
    exact congrArg Subtype.val hy
  have := (op.preimage hc).stronglyLocallyContractibleSpace
  obtain ⟨P⟩ := of_ramified (shrinks_convex hs x)
    hc.restrictPreimage (hf.restrictPreimage s) hfin
    ((cv.restrictPreimage s).mono (fun y hy => ⟨y.property, fun h => hy (Subtype.ext h)⟩))
  exact ⟨_, hfin, ⟨P.image (op.preimage hc).isOpenEmbedding_subtypeVal (by rw [image_univ, Subtype.range_val])⟩⟩

end OAI.NumberTheory.Transcendence.Curves.Bipartite

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Paths.Cuts
section

/-!
# A slit partition of the punctured complex plane

Applied to finite étale covers of punctured lines and to finite projections of
smooth curves. The ramified variant uses whole vertical strips as the second
open of the bipartite splitting. Explicit positive generators in the base case.
-/

section
noncomputable section
open Function Set Topology

namespace OAI.NumberTheory.Transcendence.Curves.Bipartite

variable {α : Type}

/-- Multiplication by nonzero `c` yields coordinates in which the punctures are
`2d`-separated horizontally. -/
structure Cuts (p : α → ℂ) where
  c : ℂ
  c_ne : c ≠ 0
  d : ℝ
  pos : 0 < d
  sep : ∀ i j, i ≠ j → 2 * d ≤ dist (c*p i).re (c*p j).re

namespace Cuts

variable {p : α → ℂ}

lemma exists_cuts [Finite α] (h : Injective p) : Nonempty (Cuts p) := by
  let bad : α × α → ℝ := fun (i, j) => (p i - p j).re / (p i - p j).im
  obtain ⟨r, hr⟩ := (finite_range bad).exists_notMem
  let c : ℂ := ⟨1, r⟩
  have hc (i j : α) (ne : i ≠ j) : (c*p i).re ≠ (c*p j).re := by
    intro he
    have : (c*(p i - p j)).re = 0 := by rw [mul_sub, Complex.sub_re, he, sub_self]
    rw [Complex.mul_re, show c.re = 1 from rfl, show c.im = r from rfl, one_mul,
      sub_eq_zero] at this
    have hi : (p i - p j).im ≠ 0 := by
      intro e
      rw [e, mul_zero] at this
      exact ne (h (sub_eq_zero.mp (Complex.ext this e)))
    exact hr ⟨(i, j), (div_eq_iff hi).mpr this⟩
  have : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 2*d ≤ dist (c*p i).re (c*p j).re := by
    simp only [Filter.eventually_all]
    intro i j ne
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (half_pos (dist_pos.mpr (hc i j ne))))] with d hd
    linarith
  obtain ⟨d, hd, se⟩ := (Filter.Eventually.and (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0<d from self_mem_nhdsWithin) this).exists
  refine ⟨c, ?_, d, hd, se⟩
  exact fun e => one_ne_zero (show (1 : ℝ) = 0 from congrArg Complex.re e)

variable (C : Cuts p)

def X : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (C.c • ContinuousLinearMap.id ℝ ℂ)
def Y : ℂ →L[ℝ] ℝ := Complex.imCLM.comp (C.c • ContinuousLinearMap.id ℝ ℂ)

def xy (x y : ℝ) : ℂ := (x + y * Complex.I) / C.c

@[simp] lemma X_xy (x y) : C.X (C.xy x y) = x := by
  change (C.c * (_ / C.c)).re = _
  simp [mul_div_cancel₀ _ C.c_ne]
@[simp] lemma Y_xy (x y) : C.Y (C.xy x y) = y := by
  change (C.c * (_ / C.c)).im = _
  simp [mul_div_cancel₀ _ C.c_ne]

lemma continuous_xy {Z : Type} [TopologicalSpace Z] {x y : Z → ℝ}
    (hx : Continuous x) (hy : Continuous y) : Continuous (fun z => C.xy (x z) (y z)) := by
  unfold xy
  fun_prop

lemma ext {z w} (hx : C.X z = C.X w) (hy : C.Y z = C.Y w) : z = w :=
  mul_left_cancel₀ C.c_ne (Complex.ext hx hy)

def slit : Set ℂ := {z | ∀ i, C.X z = C.X (p i) → C.Y z < C.Y (p i)}

lemma slit_sub : C.slit ⊆ (range p)ᶜ := by
  rintro _ hz ⟨i, rfl⟩
  exact lt_irrefl _ (hz i rfl)

lemma open_slit [Finite α] : IsOpen C.slit := by
  simp only [slit, imp_iff_not_or, ofPred_forall, ofPred_or]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_ne.preimage C.X.continuous).union (isOpen_gt' _ |>.preimage C.Y.continuous)

open unitInterval in
lemma slit_vert [Finite α] {S : Set ℝ} [ContractibleSpace S] :
    ContractibleSpace ↥(C.slit ∩ (C.X ⁻¹' S)) := by
  obtain ⟨m, hm⟩ := (finite_range fun i => C.Y (p i)).bddBelow
  obtain ⟨y, hy⟩ := exists_lt m
  have hy' (i) : y < C.Y (p i) := hy.trans_le (hm ⟨i, rfl⟩)
  let D := C.slit ∩ C.X ⁻¹' S
  let f : C(D, S) := ⟨fun z => ⟨_, z.property.2⟩, by fun_prop⟩
  let g : C(S, D) := ⟨fun x => ⟨C.xy x y, fun i _ => by simpa using hy' i,
    show C.X _ ∈ S by rw [X_xy]; exact x.property⟩, by apply Continuous.subtype_mk; apply C.continuous_xy <;> fun_prop⟩
  let h : I × D → ℂ := fun q =>
    C.xy (C.X q.2) ((1-q.1.val) • C.Y q.2 + q.1.val • y)
  have hm' (q) : h q ∈ D := by
    constructor
    · intro i e
      simp only [h, X_xy] at e
      simp only [h, Y_xy]
      rw [← mem_Iio]
      exact convex_Iio _ (mem_Iio.mpr (q.2.property.1 i e)) (mem_Iio.mpr (hy' i)) (sub_nonneg.mpr q.1.2.2) q.1.2.1 (by ring)
    · simpa [h] using q.2.property.2
  refine contractible_via f g ⟨⟨⟨_, Continuous.subtype_mk (by unfold h; apply C.continuous_xy <;> fun_prop) hm'⟩, ?_, ?_⟩⟩
  · intro z
    apply Subtype.ext
    apply C.ext <;> simp [h]
  · intro z
    apply Subtype.ext
    simp [h, g, f]

def slitParts [Finite α] : Parts C.slit Unit :=
  Parts.single C.open_slit (by
    have := (convex_univ (𝕜:=ℝ)).contractibleSpace (univ_nonempty (α:=ℝ))
    have h := C.slit_vert (S:=univ)
    rwa [preimage_univ, inter_univ] at h)

def strip (i : α) := C.X ⁻¹' Metric.ball (C.X (p i)) C.d

lemma convex_strip (i) : Convex ℝ (C.strip i) :=
  (convex_ball ..).linear_preimage C.X.toLinearMap

lemma open_strip (i) : IsOpen (C.strip i) := Metric.isOpen_ball.preimage C.X.continuous

lemma mem_strip {z i} (hx : C.X z = C.X (p i)) : z ∈ C.strip i := by
  rw [strip, mem_preimage, hx]
  exact Metric.mem_ball_self C.pos

lemma strip_unique {z i j} (hi : z ∈ C.strip i) (hj : z ∈ C.strip j) : i = j := by
  by_contra ne
  have he : 2*C.d ≤ dist (C.X (p i)) (C.X (p j)) := C.sep i j ne
  rw [strip, mem_preimage, Metric.mem_ball] at hi hj
  rw [dist_comm] at hi
  linarith [dist_triangle (C.X (p i)) (C.X z) (C.X (p j))]

lemma strip_sub (i) : C.strip i \ {p i} ⊆ (range p)ᶜ := by
  rintro _ ⟨h, n⟩ ⟨j, rfl⟩
  cases C.strip_unique h (C.mem_strip rfl)
  exact n rfl

lemma strip_slit {z i} (hi : z ∈ C.strip i)
    (h : C.X z = C.X (p i) → C.Y z < C.Y (p i)) : z ∈ C.slit := by
  intro j hx
  cases C.strip_unique hi (C.mem_strip hx)
  exact h hx

lemma slit_or_strip (z) : z ∈ C.slit ∨ z ∈ ⋃ i, C.strip i :=
  or_iff_not_imp_right.mpr fun h i hx => (h (mem_iUnion.mpr ⟨i, C.mem_strip hx⟩)).elim

def stripParts [Finite α] : Parts (C.slit ∩ ⋃ i, C.strip i) α where
  part i := C.slit ∩ C.strip i
  open_part i := C.open_slit.inter (C.open_strip i)
  contractible i := by
    have := (convex_ball (C.X (p i)) C.d).contractibleSpace ⟨_, Metric.mem_ball_self C.pos⟩
    exact C.slit_vert
  unique hi hj := C.strip_unique hi.2 hj.2
  union := (inter_iUnion ..).symm

def spike (i) := C.strip i ∩ C.Y ⁻¹' Ioi (C.Y (p i))

lemma convex_spike (i) : Convex ℝ (C.spike i) :=
  (C.convex_strip i).inter ((convex_Ioi _).linear_preimage C.Y.toLinearMap)
lemma open_spike (i) : IsOpen (C.spike i) :=
  (C.open_strip i).inter (isOpen_Ioi.preimage C.Y.continuous)

def spikes := ⋃ i, C.spike i

lemma spikes_sub : C.spikes ⊆ (range p)ᶜ := by
  refine iUnion_subset fun i z hz => C.strip_sub i ⟨hz.1, ?_⟩
  rintro (rfl : z = p i)
  exact lt_irrefl (C.Y (p i)) hz.2

lemma slit_or_spikes {z} (hz : z ∈ (range p)ᶜ) : z ∈ C.slit ∨ z ∈ C.spikes := by
  refine or_iff_not_imp_right.mpr fun h i hx => lt_of_le_of_ne
    (not_lt.mp fun lt => h (mem_iUnion.mpr ⟨i, C.mem_strip hx, lt⟩))
    fun e => hz ⟨i, (C.ext hx e).symm⟩

def lip (i : α) (right : Bool) :=
  C.spike i ∩ C.X ⁻¹' ((if right then Ioi else Iio) (C.X (p i)))

lemma lip_nonempty (i b) : (C.lip i b).Nonempty := by
  refine ⟨C.xy (C.X (p i) + if b then C.d/2 else -C.d/2) (C.Y (p i)+1), ?_⟩
  cases b <;> simp [lip, spike, strip, Metric.mem_ball, abs_of_pos C.pos] <;>
    repeat' first | constructor | linarith [C.pos]

lemma convex_lip (i b) : Convex ℝ (C.lip i b) := by
  refine (C.convex_spike i).inter (Convex.linear_preimage ?_ C.X.toLinearMap)
  split
  · exact convex_Ioi _
  · exact convex_Iio _

lemma open_lip (i b) : IsOpen (C.lip i b) := by
  refine (C.open_spike i).inter (IsOpen.preimage C.X.continuous ?_)
  split
  · exact isOpen_Ioi
  · exact isOpen_Iio

def spikeParts : Parts C.spikes α where
  part := C.spike
  open_part := C.open_spike
  contractible i := (C.convex_spike i).contractibleSpace
    ((C.lip_nonempty i true).mono inter_subset_left)
  unique hi hj := C.strip_unique hi.1 hj.1
  union := rfl

def lipParts : Parts (C.slit ∩ C.spikes) (α × Bool) where
  part e := C.lip e.1 e.2
  open_part e := C.open_lip e.1 e.2
  contractible e := (C.convex_lip e.1 e.2).contractibleSpace (C.lip_nonempty ..)
  unique := by
    rintro z ⟨i, b⟩ ⟨j, c⟩ hi hj
    obtain rfl : i=j := C.strip_unique hi.1.1 hj.1.1
    cases b <;> cases c
    · rfl
    · exact (lt_asymm (a:=C.X z) (b:=C.X (p i)) hi.2 hj.2).elim
    · exact (lt_asymm (a:=C.X z) (b:=C.X (p i)) hj.2 hi.2).elim
    · rfl
  union := by
    apply Subset.antisymm
    · refine iUnion_subset ?_
      rintro ⟨i, b⟩ z ⟨h, hb⟩
      refine ⟨C.strip_slit h.1 (fun hx => ?_), mem_iUnion.mpr ⟨i, h⟩⟩
      cases b <;> simp [hx] at hb
    · rintro z ⟨h, k⟩
      obtain ⟨i, m⟩ := mem_iUnion.mp k
      rcases lt_trichotomy (C.X z) (C.X (p i)) with l|e|g
      · exact mem_iUnion.mpr ⟨(i, false), m, l⟩
      · exact (lt_asymm (h i e) m.2).elim
      · exact mem_iUnion.mpr ⟨(i, true), m, g⟩

end Cuts

def Parts.subtype {X : Type} [TopologicalSpace X] {s U : Set X}
    (P : Parts U α) (h : U ⊆ s) : Parts ((Subtype.val : s → X) ⁻¹' U) α where
  part i := Subtype.val ⁻¹' P.part i
  open_part i := (P.open_part i).preimage continuous_subtype_val
  contractible i := by
    have := P.contractible i
    exact Homeomorph.contractibleSpace (Y:=P.part i) {
      toFun z := ⟨z.val.val, z.property⟩
      invFun z := ⟨⟨z.val, h (P.sub i z.property)⟩, z.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop
    }
  unique hi hj := P.unique hi hj
  union := by rw [← preimage_iUnion, P.union]

namespace Cuts

variable {p : α → ℂ} (C : Cuts p)

def split [Finite α] :
    Split ((Subtype.val : ↥(range p)ᶜ → ℂ) ⁻¹' C.slit) (Subtype.val ⁻¹' C.spikes)
      Unit α (α × Bool) where
  left := C.slitParts.subtype C.slit_sub
  right := C.spikeParts.subtype C.spikes_sub
  band := C.lipParts.subtype (inter_subset_left.trans C.slit_sub)
  cover z := C.slit_or_spikes z.property

def treeSet : Set (α × Bool) := {e | e.2 = false}

def lab : ↥((treeSet (α:=α))ᶜ) ≃ α where
  toFun e := e.val.1
  invFun i := ⟨(i, true), show true ≠ false by decide⟩
  left_inv := by
    rintro ⟨⟨i, _|_⟩, h⟩
    · exact (h rfl).elim
    · rfl
  right_inv _ := rfl

lemma tree [Finite α] : Tree C.split.l C.split.r treeSet := by
  have el : C.split.l = fun _ => .inl () := rfl
  have er : C.split.r = fun e => .inr e.1 := by
    funext e
    rw [Split.r]
    apply congrArg
    apply C.split.right.unique (C.split.right.idx_mem _)
    exact (C.split.point e).property.1
  rw [el, er]
  constructor
  · intro P h
    have h' : ∀ a, P (.inl ()) ↔ P a
      | .inl _ => Iff.rfl
      | .inr i => h (i, false) rfl
    intro a _ b _
    exact ((h' a).symm.trans (h' b)).mp
  · intro G inst f
    obtain ⟨g⟩ := inst
    refine ⟨Sum.elim (fun _ => g) (fun i => f (i, false) g), ?_⟩
    rintro ⟨i, b⟩ (rfl : b = false)
    rfl

open unitInterval

private lemma upper_arc {x : ℝ} (hx : Real.pi/2<x) (hk : x<2*Real.pi+Real.pi/2)
    (h : Real.cos x = 0) : Real.sin x < 0 := by
  rcases lt_trichotomy x (Real.pi + Real.pi/2) with l|rfl|g
  · exact ((Real.cos_neg_of_pi_div_two_lt_of_lt hx l).ne h).elim
  · simp [Real.sin_add]
  · have : 0 < Real.cos (x-2*Real.pi) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    simp [h] at this

lemma circle (i : α) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℂ) (y : ↥(range p)ᶜ) (q : Path y y) (a : I),
      u ≠ 0 ∧ ‖u‖ < ε ∧
      (∀ t, (q t : ℂ) = p i + u * Complex.exp (2*Real.pi*Complex.I*(t : ℝ))) ∧
      (q 0 : ℂ) ∈ C.lip i true ∧ (q a : ℂ) ∈ C.lip i false ∧
      (∀ t ≤ a, (q t : ℂ) ∈ C.spikes) ∧
      (∀ t, a ≤ t → (q t : ℂ) ∈ C.slit) := by
  have hc := norm_pos_iff.mpr C.c_ne
  obtain ⟨r, hr, h⟩ := exists_between (lt_min C.pos (mul_pos hε hc))
  let θ (t : I) := Real.pi/4 + 2*Real.pi*t.val
  let e (x : ℝ) := Complex.exp (x * Complex.I)
  let u := (r/C.c : ℂ) * e (Real.pi/4)
  let z (t : I) := p i + u * Complex.exp (2*Real.pi*Complex.I*(t : ℝ))
  have zz (t) : C.c * z t = C.c * p i + r * e (θ t) := by
    unfold z u θ e
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    push_cast
    field_simp [C.c_ne]
  have x (t) : C.X (z t) = C.X (p i) + r*Real.cos (θ t) := by
    change (C.c * z t).re = (C.c * p i).re + _
    rw [zz]
    simp [e, Complex.exp_ofReal_mul_I_re]
  have y (t) : C.Y (z t) = C.Y (p i) + r*Real.sin (θ t) := by
    change (C.c * z t).im = (C.c * p i).im + _
    rw [zz]
    simp [e, Complex.exp_ofReal_mul_I_im]
  have hs (t) : z t ∈ C.strip i := by
    rw [strip, mem_preimage, Metric.mem_ball, x, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (Real.abs_cos_le_one _)).trans_lt (lt_min_iff.mp h).1
  let a : I := ⟨1/4, by constructor <;> norm_num⟩
  have ta : θ a = 3*Real.pi/4 := by simp [θ, a]; ring
  have t0 : θ 0 = Real.pi/4 := by simp [θ]
  have inc : Monotone θ := fun _ _ h => by unfold θ; gcongr
  have hp := Real.pi_pos
  have sp (t) (ht : t ≤ a) : z t ∈ C.spike i := by
    refine ⟨hs _, show _ < C.Y _ from ?_⟩
    change C.Y (p i) < C.Y (z t)
    rw [y, lt_add_iff_pos_right]
    exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi
      (by linarith [inc (show 0 ≤ t from nonneg t)]) (by linarith [inc ht]))
  have spikes (t) (ht : t ≤ a) : z t ∈ C.spikes := mem_iUnion.mpr ⟨_, sp t ht⟩
  have slit (t) (ht : a ≤ t) : z t ∈ C.slit := by
    refine C.strip_slit (hs _) ?_
    rw [x, y, add_eq_left, mul_eq_zero, or_iff_right hr.ne', add_lt_iff_neg_left]
    intro hx
    apply mul_neg_of_pos_of_neg hr
    refine upper_arc (by linarith [inc ht]) ((inc (show t ≤ 1 from le_one t)).trans_lt ?_) hx
    simp [θ]
    linarith
  have m (t) : z t ∈ (range p)ᶜ := (le_total t a).elim
    (fun ht => C.spikes_sub (spikes t ht)) (fun ht => C.slit_sub (slit t ht))
  have n : ‖u‖ = r / ‖C.c‖ := by
    unfold u e
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
    simp [abs_of_pos hr]
  refine ⟨u, ⟨_, m 0⟩,
    ⟨⟨fun t => ⟨_, m t⟩, by unfold z; fun_prop⟩, rfl, Subtype.ext (show z 1 = z 0 by simp [z])⟩,
    a, norm_pos_iff.mp (n.symm ▸ div_pos hr hc), ?_, fun _ => rfl,
    ⟨sp 0 (nonneg a), show C.X (p i) < C.X (z 0) from ?_⟩,
    ⟨sp a le_rfl, show C.X (z a) < C.X (p i) from ?_⟩,
    spikes, slit⟩
  · rw [n, div_lt_iff₀ hc]
    exact (lt_min_iff.mp h).2
  · rw [x, t0, lt_add_iff_pos_right]
    exact mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · rw [x, ta, add_lt_iff_neg_left]
    exact mul_neg_of_pos_of_neg hr (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))

open Path.Homotopic.Quotient

lemma subdivide {Z : Type} [TopologicalSpace Z] (b : PathBasis Z α)
    {x y : Z} (q : Path x y) (a : I) :
    b.equiv (.mk q) = b.equiv (.mk (q.subpath a 1)) * b.equiv (.mk (q.subpath 0 a)) := by
  rw [← b.equiv_trans, ← mk_trans,
    eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩, Path.subpath_zero_one]
  exact (b.equiv_cast ..).symm

include C in
lemma positive [Finite α] :
    ∃ b : PathBasis ↥(range p)ᶜ α, ∀ x i, PositiveAround (p i) (b.gen x i) := by
  obtain ⟨b, hb₁, hb₂⟩ := Split.tree_basis C.tree lab
  refine ⟨b, fun x i ε hε => ?_⟩
  obtain ⟨u, y, q, a, ne, lt, e, r, l, h, g⟩ := C.circle i hε
  refine ⟨u, y, b.refPath x y, q, ne, lt, e, b.equiv.injective ?_⟩
  rw [b.equiv_gen, b.equiv_trans, b.equiv_symm, b.equiv_trans, b.equiv_refPath,
    inv_one, one_mul, mul_one, subdivide b q a, hb₁, one_mul,
    hb₂ (e:=(i, true)) (e':=(i, false)) _ _ r l]
  · simp [Split.canonical, treeSet]
    rfl
  · rw [Path.range_subpath_of_le _ _ _ (nonneg a)]
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht.2
  · rw [Path.range_subpath_of_le _ _ _ (le_one a)]
    rintro _ ⟨t, ht, rfl⟩
    exact g t ht.1

end Cuts

variable {X : Type} [TopologicalSpace X] {f : X → ℂ}

theorem rank_cover [ConnectedSpace X] (s : Finset ℂ)
    (hc : Continuous f) (hm : ∀ x, f x ∉ s) (h : IsCoveringMapOn f (s:Set ℂ)ᶜ)
    (hf : ∀ z ∉ s, Finite (Pfiber f z))
    (d) (hd : ∀ z ∉ s, Nat.card (Pfiber f z) = d) :
    ∃ α : Type, Finite α ∧ Nonempty (PathBasis X α) ∧
      0 < d ∧ Nat.card α + d = 1 + d*s.card := by
  let p := (Subtype.val : s → ℂ)
  have e : range p = ↑s := Subtype.range_val
  obtain ⟨C⟩ := Cuts.exists_cuts (p:=p) Subtype.val_injective
  have pull {A : Type} [Finite A] {U : Set ℂ} (P : Parts U A) (sub : U ⊆ (range p)ᶜ) :
      ∃ B : Type, Finite B ∧ Nonempty (Parts (f ⁻¹' U) B) ∧
        Nat.card B = Nat.card A * d := by
    rw [e] at sub
    obtain ⟨B, h₁, h₂, g⟩ := P.preimage hc (h.mono sub) (fun z hz => hf z (sub hz))
    exact ⟨B, h₁, h₂, g d fun z hz => hd z (sub hz)⟩
  obtain ⟨_, _, ⟨L⟩, l⟩ := pull C.slitParts C.slit_sub
  obtain ⟨_, _, ⟨R⟩, r⟩ := pull C.spikeParts C.spikes_sub
  obtain ⟨_, _, ⟨M⟩, m⟩ := pull C.lipParts (inter_subset_left.trans C.slit_sub)
  obtain ⟨β, n, b, k⟩ := Split.rank {
    left:=L, right:=R, band:=M,
    cover:=fun x => by exact C.slit_or_spikes (by rw [e]; exact hm x)}
  refine ⟨β, n, b, ?_, ?_⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty X)
    rw [← hd _ (hm x)]
    exact Nat.card_pos_iff.mpr ⟨⟨x, rfl⟩, hf _ (hm x)⟩
  · rw [l, r, m] at k
    simp [Nat.card_eq_fintype_card] at k ⊢
    linarith

theorem split_ramified [T2Space X] [StronglyLocallyContractibleSpace X]
    (s : Finset ℂ) (hc : Continuous f) (hf : IsClosedMap f)
    (fin : ∀ z, (f ⁻¹' {z}).Finite) (h : IsCoveringMapOn f (s:Set ℂ)ᶜ) :
    ∃ (U V : Set X) (A B E : Type), Finite A ∧ Finite B ∧ Finite E ∧
      Nonempty (Split U V A B E) := by
  let p := (Subtype.val : s → ℂ)
  have e : range p = ↑s := Subtype.range_val
  rw [←e] at h
  obtain ⟨C⟩ := Cuts.exists_cuts (p:=p) Subtype.val_injective
  obtain ⟨A, m, ⟨L⟩, -⟩ := C.slitParts.preimage hc (h.mono C.slit_sub) (fun z _ => fin z)
  obtain ⟨E, n, ⟨M⟩, -⟩ := C.stripParts.preimage hc
    (h.mono (inter_subset_left.trans C.slit_sub)) (fun z _ => fin z)
  choose B g P using fun i => Parts.ramified_convex (C.convex_strip i) (C.open_strip i)
    (C.mem_strip rfl) hc hf (fin _) (h.mono (C.strip_sub i))
  exact ⟨_, _, A, Σ i, B i, E, m, inferInstance, n, ⟨{
    left := L
    right := Parts.sigma (fun i => Classical.choice (P i))
      (fun hi hj => C.strip_unique hi hj) (preimage_iUnion ..).symm
    band := M
    cover := fun x => C.slit_or_strip (f x)
  }⟩⟩

theorem assemblyStepFreeLine : FreeLine := by
  constructor
  intro α _ s p hs
  subst s
  obtain ⟨C⟩ := Cuts.exists_cuts p.injective
  exact C.positive

end OAI.NumberTheory.Transcendence.Curves.Bipartite

end
end
end

-- OAI.NumberTheory.Transcendence.Lefschetz.Space
section

/-! # Families of topological spaces

This file provides a lightweight wrapper `SpaceOver` for spaces over
a topological base and their total space (`forget`), restriction
(`onSet`), fibre (`fiber`), and pullback (`probe`). These are used to
express results like monodromy for families of diagrams. -/
section

open CategoryTheory Topology

namespace OAI.NumberTheory.Transcendence.Betti

/-- A space over the topological base `B`. -/
structure SpaceOver (B : Type) [TopologicalSpace B] where
  X : Type
  [inst : TopologicalSpace X]
  π : C(X, B)

namespace SpaceOver

instance fieldb587p0 : OAI.projectionType (@inst) := @inst

variable {B S T U : Type} [TopologicalSpace B] [TopologicalSpace S]
    [TopologicalSpace T] [TopologicalSpace U]
    {Y Z W : SpaceOver B}

structure Hom (Y Z : SpaceOver B) where
  hom : C(Y.X, Z.X)
  liesOver (y : Y.X) : Z.π (hom y) = Y.π y

@[simp] alias projb587p1 := Hom.liesOver

instance : Category (SpaceOver B) where
  Hom := Hom
  id Y := ⟨ContinuousMap.id Y.X, fun _ ↦ rfl⟩
  comp f g := ⟨g.hom.comp f.hom, fun _ ↦ (g.liesOver _).trans (f.liesOver _)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

lemma Hom.ext {f g : Y ⟶ Z} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

@[simp] lemma id_hom : (𝟙 Y : Y ⟶ Y).hom = ContinuousMap.id _ := rfl

@[simp] lemma comp_hom (f : Y ⟶ Z) (g : Z ⟶ W) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-! ## Functors -/

/-- Total space. -/
def forget (B : Type) [TopologicalSpace B] : SpaceOver B ⥤ TopCat where
  obj Y := .of Y.X
  map f := TopCat.ofHom f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

lemma forget_obj : (forget B).obj Y = TopCat.of Y.X := rfl

lemma forget_map (f : Y ⟶ Z) : (forget B).map f = TopCat.ofHom f.hom := rfl

instance : (forget B).Faithful where
  map_injective := fun h ↦ Hom.ext (congrArg TopCat.Hom.hom h)

/-- Restriction over a subset `u` of the base, as a space. -/
def onSet (u : Set B) : SpaceOver B ⥤ TopCat where
  obj Y := .of {y // Y.π y ∈ u}
  map f := TopCat.ofHom
    ⟨fun y ↦ ⟨f.hom y.val, (f.liesOver _).symm ▸ y.property⟩,
      (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma onSet_obj (u : Set B) : (onSet u).obj Y = TopCat.of {y // Y.π y ∈ u} := rfl

lemma onSet_map_val (u : Set B) (f : Y ⟶ Z) (y : (onSet u).obj Y) :
    ((onSet u).map f y).val = f.hom y.val := rfl

/-- Fibre over `b`. -/
def fiber (b : B) : SpaceOver B ⥤ TopCat := onSet {b}

lemma fiber_obj (b : B) : (fiber b).obj Y = TopCat.of {y // Y.π y = b} := rfl

lemma fiber_map_val (b : B) (f : Y ⟶ Z) (y : (fiber b).obj Y) :
    ((fiber b).map f y).val = f.hom y.val := rfl

/-- Total space pulled back to a probe `e`. -/
def probe (e : C(S, B)) : SpaceOver B ⥤ TopCat where
  obj Y := .of {p : Y.X × S // Y.π p.1 = e p.2}
  map f := TopCat.ofHom
    ⟨fun y ↦ ⟨(f.hom y.val.1, y.val.2), (f.liesOver _).trans y.property⟩,
      (((f.hom.continuous.comp continuous_fst).prodMk
            continuous_snd).comp continuous_subtype_val).subtype_mk _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma probe_obj (e : C(S, B)) :
    (probe e).obj Y = TopCat.of {p : Y.X × S // Y.π p.1 = e p.2} := rfl

lemma probe_map_val (e : C(S, B)) (f : Y ⟶ Z) (p : (probe e).obj Y) :
    ((probe e).map f p).val = (f.hom p.val.1, p.val.2) := rfl

/-! ## Transformations -/

variable {u v w : Set B}

def onSetVal (u : Set B) : onSet u ⟶ forget B where
  app _ := TopCat.ofHom ⟨_, continuous_subtype_val⟩
  naturality _ _ _ := rfl

def onSetMap (h : u ⊆ v) : onSet u ⟶ onSet v where
  app _ := TopCat.ofHom ⟨fun y ↦ ⟨y.val, h y.property⟩, continuous_subtype_val.subtype_mk _⟩
  naturality _ _ _ := rfl

@[simp] lemma onSetMap_val (h : u ⊆ v) : onSetMap h ≫ onSetVal v = onSetVal u := rfl

@[simp] lemma onSetMap_self : onSetMap (Set.Subset.refl u) = 𝟙 _ := rfl

@[simp] lemma onSetMap_trans (h : u ⊆ v) (k : v ⊆ w) :
    onSetMap h ≫ onSetMap k = onSetMap (h.trans k) := rfl

def fiberVal (b : B) : fiber b ⟶ forget B := onSetVal {b}

def fiberOnSet (b : B) (hb : b ∈ u) : fiber b ⟶ onSet u :=
  onSetMap (Set.singleton_subset_iff.mpr hb)

@[simp] lemma fiberOnSet_val (b : B) (hb : b ∈ u) :
    fiberOnSet b hb ≫ onSetVal u = fiberVal b := rfl

@[simp] lemma fiberOnSet_map (b : B) (hb : b ∈ u) (h : u ⊆ v) :
    fiberOnSet b hb ≫ onSetMap h = fiberOnSet b (h hb) := rfl

def probeFst (e : C(S, B)) : probe e ⟶ forget B where
  app _ := TopCat.ofHom ⟨_, continuous_subtype_val.fst⟩
  naturality _ _ _ := rfl

def probeMap (e : C(S, B)) (e' : C(T, B)) (f : C(S, T)) (hf : ∀ s, e' (f s) = e s) :
    probe e ⟶ probe e' where
  app _ := TopCat.ofHom
    ⟨fun p ↦ ⟨(p.val.1, f p.val.2), p.property.trans (hf _).symm⟩,
     (continuous_subtype_val.fst.prodMk
       (f.continuous.comp continuous_subtype_val.snd)).subtype_mk _⟩
  naturality _ _ _ := rfl

@[simp] lemma probeMap_id (e : C(S, B)) :
    probeMap e e (ContinuousMap.id S) (fun _ ↦ rfl) = 𝟙 _ := rfl

@[simp] lemma probeMap_fst (e : C(S, B)) (e' : C(T, B)) (f : C(S, T)) (hf) :
    probeMap e e' f hf ≫ probeFst e' = probeFst e := rfl

@[simp] lemma probeMap_trans (e : C(S, B)) (e' : C(T, B)) (e'' : C(U, B))
    (f : C(S, T)) (g : C(T, U)) (hf hg) :
    probeMap e e' f hf ≫ probeMap e' e'' g hg =
      probeMap e e'' (g.comp f) (fun s ↦ (hg (f s)).trans (hf s)) := rfl

/-- Inclusion of the fibre at a point in a probe. -/
def ev (e : C(S, B)) (s : S) {b : B} (h : e s = b) : fiber b ⟶ probe e where
  app Y := TopCat.ofHom
    ⟨fun y ↦ ⟨(y.val, s), (show Y.π y.val = b from y.property).trans h.symm⟩,
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
  naturality _ _ _ := rfl

@[simp] lemma ev_fst (e : C(S, B)) (s : S) {b : B} (h : e s = b) :
    ev e s h ≫ probeFst e = fiberVal b := rfl

@[simp] lemma ev_map (e : C(S, B)) (s : S) {b : B} (h : e s = b)
    (e' : C(T, B)) (f : C(S, T)) (hf) :
    ev e s h ≫ probeMap e e' f hf = ev e' (f s) ((hf s).trans h) := rfl

def probeOnSet (e : C(S, B)) (h : ∀ s, e s ∈ u) : probe e ⟶ onSet u where
  app _ := TopCat.ofHom
    ⟨fun p ↦ ⟨p.val.1, p.property.symm ▸ h _⟩, continuous_subtype_val.fst.subtype_mk _⟩
  naturality _ _ _ := rfl

@[simp] lemma ev_probeOnSet (e : C(S, B)) (s : S) {b : B} (h : e s = b) (hu : ∀ s, e s ∈ u) :
    ev e s h ≫ probeOnSet e hu = fiberOnSet b (h ▸ hu s) := rfl

/-! ## Change of base and constant family -/

def post (e : C(S, B)) : SpaceOver S ⥤ SpaceOver B where
  obj Y := ⟨Y.X, e.comp Y.π⟩
  map f := ⟨f.hom, fun _ ↦ congrArg e (f.liesOver _)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def baseChange (e : C(S, B)) : SpaceOver B ⥤ SpaceOver S where
  obj Y := ⟨(probe e).obj Y, ⟨_, continuous_subtype_val.snd⟩⟩
  map f := ⟨((probe e).map f).hom, fun _ ↦ rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def baseChangeFst (e : C(S, B)) : baseChange e ⋙ post e ⟶ 𝟭 _ where
  app Y := ⟨((probeFst e).app Y).hom, fun p ↦ p.property⟩
  naturality _ _ _ := rfl

def constant (B : Type) [TopologicalSpace B] : TopCat ⥤ SpaceOver B where
  obj X := ⟨X × B, ⟨_, continuous_snd⟩⟩
  map f := ⟨⟨_, (f.hom.continuous.comp continuous_fst).prodMk continuous_snd⟩, fun _ ↦ rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def constantFst (B : Type) [TopologicalSpace B] : constant B ⋙ forget B ⟶ 𝟭 _ where
  app _ := TopCat.ofHom ⟨_, continuous_fst⟩
  naturality _ _ _ := rfl

end SpaceOver
end OAI.NumberTheory.Transcendence.Betti

end
end

-- OAI.NumberTheory.Transcendence.Lefschetz.An
section

/-! # Complex points as spaces

For schemes over a base, we get spaces over the base's space of
complex points, and in particular a functor to topological spaces
(`SFT.anFunctor`) at each complex base point.
-/
section
noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence.Betti

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}}

/-- Space over the base's space of complex points. -/
def anOver (S : Scheme.{0}) : SFT S ⥤ SpaceOver (S.pt ℂ) where
  obj A := ⟨A.X.pt ℂ, ⟨_, A.π.continuous_pt⟩⟩
  map f := ⟨⟨_, f.hom.continuous_pt⟩, f.pt_over⟩
  map_id _ := SpaceOver.Hom.ext (ContinuousMap.ext Scheme.pt.pt_id)
  map_comp f g := SpaceOver.Hom.ext (ContinuousMap.ext (Scheme.pt.pt_comp f.hom g.hom))

/-- Space of complex points over a point. -/
abbrev anFunctor (s : S.pt ℂ) : SFT S ⥤ TopCat :=
  anOver S ⋙ SpaceOver.fiber s

lemma anFunctor_obj (s : S.pt ℂ) (A : SFT S) :
    (anFunctor s).obj A = TopCat.of (A.pt s) := rfl

lemma anFunctor_map_apply (s : S.pt ℂ) {A B : SFT S} (f : A ⟶ B) (x : A.pt s) :
    (anFunctor s).map f x = f.pt x := rfl

end AlgebraicGeometry.SFT

end
end
end

-- OAI.NumberTheory.Transcendence.Lefschetz.HB
section

/-! # Betti cohomology of a cell

Abbreviations for Betti cohomology of a cell of schemes at a complex point.
For module instances, also dependency the scalar-action API on Cell.
-/
section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell

variable {S : Scheme.{0}}

/-- Betti cochains of a cell. -/
abbrev CB (X : Cell (SFT S)) (s : S.pt ℂ) (A : Type) [AddCommGroup A] : Cx.{0} :=
  X.CS (SFT.anFunctor s) A

/-- Betti cohomology of a cell. -/
abbrev HB (X : Cell (SFT S)) (s : S.pt ℂ) (A : Type) [AddCommGroup A] (i : ℤ) :
    AddCommGrpCat.{0} :=
  X.HS (SFT.anFunctor s) A i

end OAI.NumberTheory.Transcendence.Cell

end
end
end

-- OAI.NumberTheory.Transcendence.Lefschetz.HS
section

/-! # Linear API for singular cohomology of cells

For cohomology with coefficients in (the left module of) a ring:
* `Cell.pullS`: pullback for cell morphisms.
* `Cell.natS`: pullback for natural transformations of diagrams.
* `Cell.mapS`: compatibility with `Cell.map`.
* `Cell.postS`: change of coefficients (also for arbitrary coefficients).

For `mapS` interaction with composites, consider:

(unblocks unification at instance transparency).
-/

section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cell

open Betti

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {X Y Z : Cell C} {F G H : C ⥤ TopCat.{0}}

section
variable (F) (R : Type) [Ring R] (i : ℤ)

/-- Pullback in singular cohomology for a cell morphism. -/
def pullS (f : X ⟶ Y) : Y.HS F R i →ₗ[R] X.HS F R i :=
  (pull _ f).HLinear (pull_linear _ _ f) i

lemma pullS_apply (f : X ⟶ Y) (x : Y.HS F R i) :
    pullS F R i f x = (pull (via F R) f).H i x := rfl

@[simp] lemma pullS_id : pullS F R i (𝟙 X) = LinearMap.id := by
  ext; simp [pullS_apply]

@[simp] lemma pullS_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullS F R i (f ≫ g) = pullS F R i f ∘ₗ pullS F R i g := by
  ext; simp [pullS_apply]

lemma pullS_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : Z.HS F R i) :
    pullS F R i (f ≫ g) x = pullS F R i f (pullS F R i g x) := by rw [pullS_comp]; rfl

@[simp] lemma pullS_zero : pullS F R i (0 : X ⟶ Y) = 0 := by ext; simp [pullS_apply]

@[simp] lemma pullS_add (f g : X ⟶ Y) :
    pullS F R i (f + g) = pullS F R i f + pullS F R i g := by ext; simp [pullS_apply]

def pullSAdd : (X ⟶ Y) →+ (Y.HS F R i →ₗ[R] X.HS F R i) where
  toFun := pullS F R i
  map_zero' := pullS_zero ..
  map_add' := pullS_add F R i

@[simp] lemma pullSAdd_apply (f : X ⟶ Y) :
    pullSAdd F R i f = pullS F R i f := rfl

@[simp] lemma pullS_neg (f : X ⟶ Y) : pullS F R i (-f) = -pullS F R i f :=
  map_neg (pullSAdd ..) _

@[simp] lemma pullS_sub (f g : X ⟶ Y) :
    pullS F R i (f - g) = pullS F R i f - pullS F R i g :=
  map_sub (pullSAdd ..) _ _

lemma pullS_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    pullS F R i (∑ k ∈ s, f k) = ∑ k ∈ s, pullS F R i (f k) :=
  map_sum (pullSAdd ..) _ _

def pullSIso (e : X ≅ Y) : Y.HS F R i ≃ₗ[R] X.HS F R i :=
  .ofLinearMap (pullS F R i e.hom) (pullS F R i e.inv)
    (by rw [← pullS_comp, e.hom_inv_id, pullS_id])
    (by rw [← pullS_comp, e.inv_hom_id, pullS_id])

@[simp] lemma pullSIso_apply (e : X ≅ Y) (y : Y.HS F R i) :
    pullSIso F R i e y = pullS F R i e.hom y := rfl

@[simp] lemma pullSIso_symm_apply (e : X ≅ Y) (x : X.HS F R i) :
    (pullSIso F R i e).symm x = pullS F R i e.inv x := rfl

lemma pullS_bijective_of_isIso (f : X ⟶ Y) [IsIso f] :
    Function.Bijective (pullS F R i f) :=
  (pullSIso F R i (asIso f)).bijective

end

section
variable (X) (R : Type) [Ring R] (i : ℤ)

/-- Pullback for a natural transformation of diagrams of spaces. -/
def natS (f : F ⟶ G) : X.HS G R i →ₗ[R] X.HS F R i :=
  (X.cohNat (viaPull R f)).HLinear (cohNat_linear (viaPull_linear _ f)) i

lemma natS_apply (f : F ⟶ G) (x : X.HS G R i) :
    X.natS R i f x = (X.cohNat (viaPull R f)).H i x := rfl

lemma natS_congr {f g : F ⟶ G} (h : ∀ k, f.app (X.X k) = g.app (X.X k)) :
    X.natS R i f = X.natS R i g := by
  have : X.cohNat (viaPull R f) = X.cohNat (viaPull R g) :=
    X.cohNat_congr fun k ↦ congrArg (fun m => Betti.pull R (TopCat.Hom.hom m)) (h k)
  ext x
  rw [natS_apply, natS_apply, this]

@[simp] lemma natS_id : X.natS R i (𝟙 F) = LinearMap.id := by
  ext x; simp only [natS_apply, viaPull_id, cohNat_id, Cx.Hom.id_H]; rfl

@[simp] lemma natS_comp (f : F ⟶ G) (g : G ⟶ H) :
    X.natS R i (f ≫ g) = X.natS R i f ∘ₗ X.natS R i g := by
  ext x
  rw [LinearMap.comp_apply, natS_apply, natS_apply, natS_apply,
    viaPull_comp, cohNat_comp, Cx.Hom.comp_H]; rfl

lemma natS_comp_apply (f : F ⟶ G) (g : G ⟶ H) (x : X.HS H R i) :
    X.natS R i (f ≫ g) x = X.natS R i f (X.natS R i g x) := by rw [natS_comp]; rfl

def natSIso (e : F ≅ G) : X.HS G R i ≃ₗ[R] X.HS F R i :=
  .ofLinearMap (X.natS R i e.hom) (X.natS R i e.inv)
    (by rw [← natS_comp, e.hom_inv_id, natS_id])
    (by rw [← natS_comp, e.inv_hom_id, natS_id])

@[simp] lemma natSIso_apply (e : F ≅ G) (x : X.HS G R i) :
    X.natSIso R i e x = X.natS R i e.hom x := rfl

@[simp] lemma natSIso_symm_apply (e : F ≅ G) (x : X.HS F R i) :
    (X.natSIso R i e).symm x = X.natS R i e.inv x := rfl

lemma natS_bijective_of_isIso (f : F ⟶ G) [IsIso f] :
    Function.Bijective (X.natS R i f) :=
  (X.natSIso R i (asIso f)).bijective

variable {X}

lemma pullS_natS (f : X ⟶ Y) (g : F ⟶ G) (x : Y.HS G R i) :
    pullS F R i f (Y.natS R i g x) = X.natS R i g (pullS G R i f x) := by
  rw [natS_apply, natS_apply, pullS_apply, pullS_apply,
    ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, ← Cx.Hom.comp_H, cohNat_naturality]

end

section
variable (X F) (i : ℤ) {A B B' : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup B']

/-- Change coefficients in singular cohomology. -/
def postS (a : A →+ B) : X.HS F A i →+ X.HS F B i :=
  (X.cohNat (viaPost F a)).H i

lemma postS_apply (a : A →+ B) (x : X.HS F A i) :
    X.postS F i a x = (X.cohNat (viaPost F a)).H i x := rfl

@[simp] lemma postS_id : X.postS F i (AddMonoidHom.id A) = AddMonoidHom.id _ := by
  rw [postS, viaPost_id, cohNat_id, Cx.Hom.id_H]

@[simp] lemma postS_comp (b : B →+ B') (a : A →+ B) :
    X.postS F i (b.comp a) = (X.postS F i b).comp (X.postS F i a) := by
  rw [postS, viaPost_comp, cohNat_comp, Cx.Hom.comp_H]; rfl

lemma postS_comp_apply (b : B →+ B') (a : A →+ B) (x) :
    X.postS F i (b.comp a) x = X.postS F i b (X.postS F i a x) := by rw [postS_comp]; rfl

@[simp] lemma postS_zero : X.postS F i (0 : A →+ B) = 0 := by
  rw [postS, viaPost_zero, cohNat_zero, Cx.Hom.zero_H]

@[simp] lemma postS_add (a b : A →+ B) :
    X.postS F i (a + b) = X.postS F i a + X.postS F i b := by
  rw [postS, viaPost_add, cohNat_add, Cx.Hom.add_H]; rfl

def postSAdd : (A →+ B) →+ (X.HS F A i →+ X.HS F B i) where
  toFun := X.postS F i
  map_zero' := postS_zero ..
  map_add' := postS_add _ _ _

@[simp] lemma postSAdd_apply (a : A →+ B) :
    X.postSAdd F i a = X.postS F i a := rfl

@[simp] lemma postS_neg (a : A →+ B) : X.postS F i (-a) = -X.postS F i a :=
  map_neg (postSAdd ..) _

@[simp] lemma postS_sub (a b : A →+ B) :
    X.postS F i (a - b) = X.postS F i a - X.postS F i b :=
  map_sub (postSAdd ..) _ _

variable {R S : Type*} [Ring R] [Ring S]

lemma postS_semilinear [Module R A] [Module S B]
    (a : A →+ B) (σ : R →+* S) (h : ∀ (r : R) x, a (r • x) = σ r • a x)
    (r : R) (x : X.HS F A i) :
    X.postS F i a (r • x) = σ r • X.postS F i a x :=
  (cohNat_semilinear (viaPost_semilinear F a σ h)).H_smul r x

lemma postS_linear [Module R A] [Module R B]
    (a : A →+ B) (h : ∀ (r : R) x, a (r • x) = r • a x)
    (r : R) (x : X.HS F A i) :
    X.postS F i a (r • x) = r • X.postS F i a x :=
  X.postS_semilinear F i a (.id _) h r x

@[simp] lemma postS_smulMap [Module R A] (r : R) (x : X.HS F A i) :
    X.postS F i (DistribSMul.toAddMonoidHom A r) x = r • x :=
  Cx.smulMap_H_apply (X := X.CS F A) r x

def postSLinear [Module R A] [Module S B] {σ : R →+* S}
    (a : A →ₛₗ[σ] B) : X.HS F A i →ₛₗ[σ] X.HS F B i where
  __ := X.postS F i a.toAddMonoidHom
  map_smul' := X.postS_semilinear F i _ σ (map_smulₛₗ a)

@[simp] lemma postSLinear_apply [Module R A] [Module S B] {σ : R →+* S}
    (a : A →ₛₗ[σ] B) (x : X.HS F A i) :
    X.postSLinear F i a x = X.postS F i a.toAddMonoidHom x := rfl

end

section
variable (X F) (i : ℤ) {R S : Type} [Ring R] [Ring S]

/-- Change coefficients along a ring hom. -/
def coeffS (σ : R →+* S) : X.HS F R i →ₛₗ[σ] X.HS F S i where
  __ := X.postS F i σ.toAddMonoidHom
  map_smul' := X.postS_semilinear F i _ σ (map_mul σ)

@[simp] lemma coeffS_apply (σ : R →+* S) (x : X.HS F R i) :
    X.coeffS F i σ x = X.postS F i σ.toAddMonoidHom x := rfl

variable {F}

lemma postS_natS (a : R →+ S) (f : F ⟶ G) (x : X.HS G R i) :
    X.postS F i a (X.natS R i f x) = X.natS S i f (X.postS G i a x) := by
  rw [postS_apply, postS_apply, natS_apply, natS_apply,
    ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, ← Cx.Hom.comp_H,
    ← cohNat_comp, ← cohNat_comp, viaPost_viaPull]

variable {X} (F)

lemma postS_pullS (a : R →+ S) (f : X ⟶ Y) (x : Y.HS F R i) :
    X.postS F i a (pullS F R i f x) = pullS F S i f (Y.postS F i a x) := by
  rw [postS_apply, postS_apply, pullS_apply, pullS_apply,
    ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, ← Cx.Hom.comp_H, cohNat_naturality]

end

section

variable (X) (K : C ⥤ D) (L : D ⥤ TopCat.{0}) (R : Type) [Ring R] (i : ℤ)

def ofCxIso {A B : Cx} [A.Scalar R] [B.Scalar R]
    (e : A ≅ B) (he : e.hom.Linear R) : A.H i ≃ₗ[R] B.H i where
  __ := e.hom.HLinear he i
  invFun := e.inv.H i
  left_inv x := by
    change e.inv.H i (e.hom.H i x) = x
    rw [← AddMonoidHom.comp_apply, ← Cx.comp_H, e.hom_inv_id, Cx.id_H]; rfl
  right_inv x := by
    change e.hom.H i (e.inv.H i x) = x
    rw [← AddMonoidHom.comp_apply, ← Cx.comp_H, e.inv_hom_id, Cx.id_H]; rfl

def mapS : (X.map K).HS L R i ≃ₗ[R] X.HS (K ⋙ L) R i :=
  ofCxIso R i (X.cohMapIso K (via L R)) (X.cohMapIso_linear K (via L R) R)

lemma mapS_apply (x) : X.mapS K L R i x = (X.cohMapIso K (via L R)).hom.H i x := rfl

lemma mapS_symm_apply (x) :
    (X.mapS K L R i).symm x = (X.cohMapIso K (via L R)).inv.H i x := rfl

variable {X}

lemma mapS_pullS (f : X ⟶ Y) (x) :
    X.mapS K L R i (pullS L R i (mapMap K f) x) =
      pullS (K ⋙ L) R i f (Y.mapS K L R i x) := by
  rw [mapS_apply, pullS_apply, ← AddMonoidHom.comp_apply,
    ← Cx.comp_H, cohMapIso_naturality, Cx.comp_H]; rfl

variable (X)

lemma mapS_postS (S : Type) [Ring S] (a : R →+ S) (x) :
    X.mapS K L S i ((X.map K).postS L i a x) =
      X.postS (K ⋙ L) i a (X.mapS K L R i x) := by
  rw [mapS_apply, postS_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, cohMapIso_nat, Cx.Hom.comp_H]; rfl

open CategoryTheory.Functor
variable {L}

lemma mapS_natS {L' : D ⥤ TopCat.{0}} (f : L ⟶ L') (x) :
    X.mapS K L R i ((X.map K).natS R i f x) =
      X.natS R i (whiskerLeft K f) (X.mapS K L' R i x) := by
  rw [mapS_apply, natS_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, cohMapIso_nat, Cx.Hom.comp_H]; rfl

variable {K} (L)

lemma mapS_pullS_mapTrans {K' : C ⥤ D} (τ : K ⟶ K') (x) :
    X.mapS K L R i (pullS L R i (X.mapTrans τ) x) =
      X.natS R i (whiskerRight τ L) (X.mapS K' L R i x) := by
  rw [mapS_apply, pullS_apply, ← AddMonoidHom.comp_apply,
    ← Cx.comp_H, cohMapIso_trans, Cx.comp_H]; rfl

lemma mapS_id (x) :
    X.mapS (𝟭 C) F R i x = pullS F R i X.mapIdIso.inv x := by
  have h : pull (via F R) X.mapIdIso.inv = (X.cohMapIso (𝟭 C) (via F R)).hom :=
    Cx.Hom.ext fun _ y ↦ coh_ext fun j q ↦ val_pull_mapIdIso_inv _ y j q
  rw [pullS_apply, h]; rfl

variable (K)

lemma mapS_comp (M : D ⥤ E) (N : E ⥤ TopCat.{0}) (x) :
    X.mapS (K ⋙ M) N R i (pullS N R i (X.mapCompIso K M).hom x) =
      X.mapS K (M ⋙ N) R i ((X.map K).mapS M N R i x) := by
  have h : pull (via N R) (X.mapCompIso K M).hom ≫ (X.cohMapIso (K ⋙ M) (via N R)).hom =
      ((X.map K).cohMapIso M (via N R)).hom ≫ (X.cohMapIso K (M.op ⋙ via N R)).hom :=
    Cx.Hom.ext fun _ y ↦ coh_ext fun j q ↦ val_pull_mapCompIso_hom _ _ _ y j q
  rw [mapS_apply, pullS_apply, ← AddMonoidHom.comp_apply, ← Cx.comp_H, h, Cx.comp_H]; rfl

end

end OAI.NumberTheory.Transcendence.Cell

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps
section

/-!
# Cohomology of cells: singleton, shift and cone

With our totalization conventions, shifting a cell by `s` simply
reindexes cochains (with sign on d, but **no** sign in the formula of
the isomorphism). The cochains on a cone are the fiber, again no
sign. On cohomology the boundary of `coneLES` is **minus** projection
pullback; this agrees with `Cx.fiber.δ`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite
universe v u w z

/-! ### Some iso API for Cx -/

namespace Cx
variable {X Y : Cx.{u}} {i : ℤ}

section
variable (e : X ≅ Y)

@[simp] lemma iso_hom_inv_H_apply (x : X.H i) :
    e.inv.H i (e.hom.H i x) = x := by
  rw [← AddMonoidHom.comp_apply, ← comp_H, e.hom_inv_id, id_H]; rfl

@[simp] lemma iso_inv_hom_H_apply (y : Y.H i) :
    e.hom.H i (e.inv.H i y) = y := iso_hom_inv_H_apply e.symm y

def isoHEquiv (i : ℤ) : X.H i ≃+ Y.H i where
  __ := e.hom.H i
  invFun := e.inv.H i
  left_inv := iso_hom_inv_H_apply e
  right_inv := iso_inv_hom_H_apply e

@[simp] lemma isoHEquiv_apply (x : X.H i) : isoHEquiv e i x = e.hom.H i x := rfl

@[simp] lemma isoHEquiv_symm_apply (y : Y.H i) :
    (isoHEquiv e i).symm y = e.inv.H i y := rfl
end

/-- An iso of complexes from degreewise equivalences; both maps
definitionally those of the given equivalences. -/

def isoOfEquiv (e : ∀ i, X.E i ≃+ Y.E i)
    (h : ∀ {i j} (w : i+1=j) x, Y.d w (e i x) = e j (X.d w x)) : X ≅ Y where
  hom := ⟨fun i => (e i).toAddMonoidHom, h⟩
  inv := ⟨fun i => (e i).symm.toAddMonoidHom, by
    intro i j w x
    change X.d w ((e i).symm x) = (e j).symm _
    apply (e j).injective
    rw [← h, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]⟩
  hom_inv_id := Hom.ext fun i _ => (e i).symm_apply_apply _
  inv_hom_id := Hom.ext fun i _ => (e i).apply_symm_apply _

section square
variable {A : Cx.{u}} {B : Cx.{v}} {C : Cx.{w}} {D : Cx.{z}}
  {f : (Cx.Hom (A) (C))} {g : (Cx.Hom (B) (D))} {a : (Cx.Hom (A) (B))} {b : (Cx.Hom (C) (D))}

lemma square_f (w : g.comp a = b.comp f) (i : ℤ) :
    (g.f i).comp (a.f i) = (b.f i).comp (f.f i) :=
  congrArg (fun x => x.f i) w

lemma square_f_apply (w : g.comp a = b.comp f) (x : A.E i) :
    g.f i (a.f i x) = b.f i (f.f i x) :=
  DFunLike.congr_fun (square_f w i) x

lemma square_H (w : g.comp a = b.comp f) (i : ℤ) :
    (g.H i).comp (a.H i) = (b.H i).comp (f.H i) := by
  rw [← Hom.comp_H, w, Hom.comp_H]

lemma square_H_apply (w : g.comp a = b.comp f) (x : A.H i) :
    g.H i (a.H i x) = b.H i (f.H i x) :=
  DFunLike.congr_fun (square_H w i) x
end square

section
variable {U V : Cx.{v}} {f : (Cx.Hom (X) (U))} {g : (Cx.Hom (Y) (V))} (a : X ≅ Y) (b : U ≅ V)

lemma square_inv (w : g.comp a.hom = b.hom.comp f) :
    f.comp a.inv = b.inv.comp g := by
  apply Cx.Hom.ext; intro i x
  apply (iso_bijective b i).1
  simp [← square_f_apply w]

def fiber.mapIso (w : g.comp a.hom = b.hom.comp f) : fiber f ≅ fiber g where
  hom := map a.hom b.hom w
  inv := map a.inv b.inv (square_inv a b w)
  hom_inv_id := by apply Cx.Hom.ext; intro i x; apply fiber.ext <;> simp
  inv_hom_id := by apply Cx.Hom.ext; intro i x; apply fiber.ext <;> simp

end

end Cx

namespace Cell
open ZArrow Cx

variable {C : Type u} [Category.{v} C] (P : Cᵒᵖ ⥤ Cx.{w}) {Q : Cᵒᵖ ⥤ Cx.{z}}
  {X Y : C} {A B : Cell C} {i j k : ℤ} (R : Type*) [Ring R]

lemma coh_ext' {x y : (A.coh P).E i}
    (h : ∀ a q, A.deg a + q = i → x.val a q = y.val a q) : x = y := by
  apply Cochain.ext; intro a q
  by_cases e : A.deg a + q = i
  · exact h a q e
  · rw [x.supp _ _ e, y.supp _ _ e]

@[simp] lemma val_reindex (e : i = j) (x : (A.coh P).E i) (a q) :
    ((A.coh P).reindex e x).val a q = x.val a q := by subst j; rfl

def cohEEquiv (A : Cell C) (P : Cᵒᵖ ⥤ Cx.{w}) (i : ℤ) :
    (A.coh P).E i ≃+ (∀ a, (P.obj (op (A.X a))).E (i - A.deg a)) where
  toFun x a := x.val a _
  map_add' _ _ := rfl
  invFun y := ⟨fun a q =>
    if h : i - A.deg a = q then (P.obj _).reindex h (y a) else 0,
    fun _ _ _ => dite_eq_right (by omega)⟩
  right_inv := by intro; funext; simp
  left_inv := by
    intro x
    apply coh_ext'
    intro a q e
    obtain rfl : q = i - A.deg a := by omega
    simp

@[simp] lemma cohEEquiv_apply (x : (A.coh P).E i) (a) :
    A.cohEEquiv P i x a = x.val a _ := rfl

@[simp] lemma val_cohEEquiv_symm (y : ∀ a, (P.obj (op (A.X a))).E (i - A.deg a)) (a) :
    ((A.cohEEquiv P i).symm y).val a (i - A.deg a) = y a :=
  congrFun ((A.cohEEquiv P i).apply_symm_apply y) a

/-! ### Singleton -/

def cohSingleHom (X : C) : (single X).coh P ⟶ P.obj (op X) where
  f i := (single X).ev P i () i
  comm h x := by rw [ev_apply, ev_apply]; simp [val_d' h x () h]

def cohSingleIso (X : C) : (single X).coh P ≅ P.obj (op X) :=
  Cx.Hom.toIso (cohSingleHom P X) (fun i => by
    change Function.Bijective (fun x : ((single X).coh P).E i => x.val () i)
    constructor
    · intro x y h
      apply coh_ext'
      rintro ⟨⟩ q e
      obtain rfl : q = i := by simpa using e
      exact h
    · intro y
      refine ⟨⟨fun _ q => if h : i = q then (P.obj _).reindex h y else 0, ?_⟩, by simp⟩
      intro _ q e
      simp only [single_deg, zero_add] at e
      exact dite_eq_right (Ne.symm e))

@[simp] lemma cohSingleIso_hom_apply (x : ((single X).coh P).E i) :
    (cohSingleIso P X).hom.f i x = x.val () i := rfl

@[simp] lemma cohSingleIso_inv_apply (x : (P.obj (op X)).E i) (a) :
    ((cohSingleIso P X).inv.f i x).val a i = x :=
  iso_inv_hom_apply (cohSingleIso P X) x

lemma cohSingleIso_linear [ScalarF R P] (X : C) :
    (cohSingleIso P X).hom.Linear R := fun _ _ _ => rfl

lemma cohSingleIso_naturality (f : X ⟶ Y) :
    pull P (singleMap f) ≫ (cohSingleIso P X).hom =
      (cohSingleIso P Y).hom ≫ P.map f.op := by
  apply Cx.Hom.ext; intro i x; simp [val_pull]

variable {D : Type*} [Category* D] (F : C ⥤ D) {S : Dᵒᵖ ⥤ Cx.{z}}

@[local simp] alias projb594p0 := functor_comp_obj
@[local simp] alias projb594p1 := functor_op_obj_op

lemma cohSingleIso_nat (α : NatX P Q) (X : C) :
    (cohSingleIso Q X).hom.comp ((single X).cohNat α) =
      (α.app (op X)).comp (cohSingleIso P X).hom := rfl

lemma cohSingleIso_along (α : NatX P (F.op ⋙ S)) (X : C) :
    (cohSingleIso S (F.obj X)).hom.comp
        ((pull S (mapSingleIso F X).inv).comp ((single X).cohAlong F α)) =
      (α.app (op X)).comp (cohSingleIso P X).hom := by
  apply Cx.Hom.ext; intro i x; simp [val_pull]

/-! ### Shift -/

section Shift
variable (s : ℤ)

def eShift (A : Cell C) (P : Cᵒᵖ ⥤ Cx) {s : ℤ} (h : s + j = i) :
    ((A.shift s).coh P).E i ≃+ (A.coh P).E j where
  toFun x := ⟨x.val, fun _ _ _ => x.supp _ _ (by simp only [shift_deg]; omega)⟩
  invFun x := ⟨x.val, fun _ _ _ => x.supp _ _ (by simp only [shift_deg] at *; omega)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] lemma eShift_val {s : ℤ} (h : s + j = i) (x : ((A.shift s).coh P).E i) :
    (A.eShift P h x).val = x.val := rfl

@[simp] lemma eShift_symm_val {s : ℤ} (h : s + j = i) (x : (A.coh P).E j) :
    ((A.eShift P h).symm x).val = x.val := rfl

lemma eShift_d {s i' j' : ℤ} (h : s + j = i) (h' : s + j' = i')
    (w : i+1=i') (x : ((A.shift s).coh P).E i) :
    A.eShift P h' (((A.shift s).coh P).d w x) =
      sign s • (A.coh P).d (by omega) (A.eShift P h x) := by
  apply Cochain.ext; intro _ _
  simp [val_d, sign_add, smul_add, Finset.smul_sum, ← mul_smul, mul_comm (sign s)]

def cohShiftIso (A : Cell C) (P : Cᵒᵖ ⥤ Cx.{w}) (s : ℤ) :
    (A.shift s).coh P ≅ (A.coh P).shift (-s) :=
  isoOfEquiv
    (fun i => A.eShift P (show s + (i + -s) = i by omega))
    (by
      intro i j w x
      change sign (-s) • (A.coh P).d _ (A.eShift P _ x) = A.eShift P _ _
      rw [sign_neg]; exact (eShift_d ..).symm)

@[simp] lemma cohShiftIso_hom_val (x : ((A.shift s).coh P).E i) (a q) :
    (shift.val ((A.cohShiftIso P s).hom.f i x)).val a q = x.val a q := rfl

@[simp] lemma cohShiftIso_inv_val (x : ((A.coh P).shift (-s)).E i) (a q) :
    ((A.cohShiftIso P s).inv.f i x).val a q = (shift.val x).val a q := rfl

lemma cohShiftIso_linear [ScalarF R P] :
    (A.cohShiftIso P s).hom.Linear R := fun _ _ _ => rfl

lemma cohShiftIso_naturality (f : A ⟶ B) :
    (A.cohShiftIso P s).hom.comp (pull P (shiftMap f s)) =
      ((pull P f).shift _).comp (B.cohShiftIso P s).hom := rfl

lemma cohShiftIso_nat (α : NatX P Q) :
    (A.cohShiftIso Q s).hom.comp ((A.shift s).cohNat α) =
      ((A.cohNat α).shift _).comp (A.cohShiftIso P s).hom := rfl

@[simp] lemma val_pull_mapShiftIso_hom (x : (((A.map F).shift s).coh S).E i) (a q) :
    ((pull S (A.mapShiftIso F s).hom).f i x).val a q = x.val a q := by
  simpa using (A.mapShiftIso_hom_spot F s a).toRow.val_pull x q

@[simp] lemma val_pull_mapShiftIso_inv (x : (((A.shift s).map F).coh S).E i) (a q) :
    ((pull S (A.mapShiftIso F s).inv).f i x).val a q = x.val a q := by
  simpa using (A.mapShiftIso_inv_spot F s a).toRow.val_pull x q

lemma cohShiftIso_along (α : NatX P (F.op ⋙ S)) :
    ((A.map F).cohShiftIso S s).hom.comp
        ((pull S (A.mapShiftIso F s).inv).comp ((A.shift s).cohAlong F α)) =
      ((A.cohAlong F α).shift _).comp (A.cohShiftIso P s).hom := by
  apply Cx.Hom.ext
  intro i x
  apply shift.ext
  apply Cochain.ext; intro _ _; simp

def HShift (A : Cell C) (P : Cᵒᵖ ⥤ Cx) {s : ℤ} (h : s + j = i) :
    ((A.shift s).coh P).H i ≃+ (A.coh P).H j :=
  (isoHEquiv (A.cohShiftIso P s) i).trans (shift.HEquiv _ (by omega))

variable {s} (h : s + j = i)

lemma HShift_apply (x : ((A.shift s).coh P).H i) :
    A.HShift P h x =
      shift.HEquiv _ (by omega) ((A.cohShiftIso P s).hom.H i x) := rfl

lemma eShift_cycle (x : ((A.shift s).coh P).E i) :
    (A.coh P).Cycle (A.eShift P h x) ↔ ((A.shift s).coh P).Cycle x := by
  rw [cycle_iff rfl, cycle_iff rfl,
    ← (A.eShift P (show s + (j+1) = i+1 by omega)).map_eq_zero_iff,
    eShift_d P h, sign_smul_eq_zero]

@[simp] lemma HShift_cl {x : ((A.shift s).coh P).E i}
    (hx : ((A.shift s).coh P).Cycle x) :
    A.HShift P h (((A.shift s).coh P).cl x) = (A.coh P).cl (A.eShift P h x) := by
  rw [HShift_apply, Cx.Hom.H_cl _ hx, shift.HEquiv_cl _ (hx.map _), reindexH_cl]
  congr 1
  apply Cochain.ext; intro _ _; simp

@[simp] lemma HShift_reindex (g : k = i) (x : ((A.shift s).coh P).H k) :
    A.HShift P h (((A.shift s).coh P).reindexH g x) = A.HShift P (by omega) x := by
  cases g; rfl

@[simp] lemma reindex_HShift (g : j = k) (x : ((A.shift s).coh P).H i) :
    (A.coh P).reindexH g (A.HShift P h x) = A.HShift P (by omega) x := by
  cases g; rfl

@[simp] lemma HShift_smul [ScalarF R P] (r : R) (x : ((A.shift s).coh P).H i) :
    A.HShift P h (r • x) = r • A.HShift P h x := by
  rw [HShift_apply, (cohShiftIso_linear P R s).H_smul, shift.HEquiv_smul, HShift_apply]

@[simp] lemma HShift_symm_smul [ScalarF R P] (r : R) (x : (A.coh P).H j) :
    (A.HShift P h).symm (r • x) = r • (A.HShift P h).symm x := by
  apply (A.HShift P h).injective; simp

def HShiftLinear (A : Cell C) (P : Cᵒᵖ ⥤ Cx) (R : Type*) [Ring R] [ScalarF R P]
    (h : s + j = i) :
    ((A.shift s).coh P).H i ≃ₗ[R] (A.coh P).H j :=
  { A.HShift P h with map_smul' := HShift_smul P R h }

@[simp] lemma HShiftLinear_apply [ScalarF R P] (x : ((A.shift s).coh P).H i) :
    A.HShiftLinear P R h x = A.HShift P h x := rfl

@[simp] lemma HShiftLinear_symm_apply [ScalarF R P] (x : (A.coh P).H j) :
    (A.HShiftLinear P R h).symm x = (A.HShift P h).symm x := rfl

lemma HShift_naturality (f : A ⟶ B) (x : ((B.shift s).coh P).H i) :
    A.HShift P h ((pull P (shiftMap f s)).H i x) =
      (pull P f).H j (B.HShift P h x) := by
  rw [HShift_apply, square_H_apply (cohShiftIso_naturality P s f),
    Cx.Hom.HEquiv_shift, HShift_apply]

lemma HShift_nat (α : NatX P Q) (x : ((A.shift s).coh P).H i) :
    A.HShift Q h (((A.shift s).cohNat α).H i x) =
      (A.cohNat α).H j (A.HShift P h x) := by
  rw [HShift_apply, square_H_apply (cohShiftIso_nat P s α), Cx.Hom.HEquiv_shift, HShift_apply]

lemma HShift_along (α : NatX P (F.op ⋙ S)) (x : ((A.shift s).coh P).H i) :
    (A.map F).HShift S h
        ((pull S (A.mapShiftIso F s).inv).H i (((A.shift s).cohAlong F α).H i x)) =
      (A.cohAlong F α).H j (A.HShift P h x) := by
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, HShift_apply,
    square_H_apply (cohShiftIso_along P F s α), Cx.Hom.HEquiv_shift, HShift_apply]

lemma HShift_zero (x : (A.coh P).H i) :
    A.HShift P (zero_add i) ((pull P A.shiftZeroIso.hom).H i x) = x := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  rw [Cx.Hom.H_cl _ hx, HShift_cl _ _ (hx.map _)]
  congr 1; apply Cochain.ext; intro _ _; simp [val_pull]

lemma HShift_add {s t : ℤ} (h : s + k = j) (g : t + j = i)
    (x : (((A.shift s).shift t).coh P).H i) :
    A.HShift P (by omega) ((pull P (A.shiftAddIso s t).hom).H i x) =
      A.HShift P h ((A.shift s).HShift P g x) := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  rw [Cx.Hom.H_cl _ hx, HShift_cl _ _ (hx.map _), HShift_cl _ _ hx,
    HShift_cl _ _ ((eShift_cycle ..).mpr hx)]
  congr 1; apply Cochain.ext; intro _ _; simp [val_pull]

end Shift

/-! ### Cone -/

section Cone
variable (f : A ⟶ B)

open Sum

def eCone (i : ℤ) :
    ((cone f).coh P).E i ≃+ (fiber (pull P f)).E i where
  toFun x := fiber.mk
    ⟨fun b => x.val (inr b), fun b => x.supp (inr b)⟩
    ⟨fun a => x.val (inl a), fun a _ _ => x.supp (inl a) _ (by simp only [cone_deg_inl]; omega)⟩
  invFun y :=
    { val := by
        rintro (a|b)
        · exact (fiber.snd y).val a
        · exact (fiber.fst y).val b
      supp := by
        rintro (a|b) q h
        · exact (fiber.snd y).supp a q (by simp only [cone_deg_inl] at h; omega)
        · exact (fiber.fst y).supp b q h }
  left_inv x := by apply Cochain.ext; intro a q; cases a <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] lemma val_fst_eCone (x : ((cone f).coh P).E i) (b q) :
    (fiber.fst (eCone P f i x)).val b q = x.val (inr b) q := rfl

@[simp] lemma val_snd_eCone (x : ((cone f).coh P).E i) (a q) :
    (fiber.snd (eCone P f i x)).val a q = x.val (inl a) q := rfl

def cohConeIso : (cone f).coh P ≅ fiber (pull P f) :=
  isoOfEquiv (eCone P f) (by
    intro i j h x
    apply fiber.ext
    · apply Cochain.ext; intro _ _
      simp [val_d, Fintype.sum_sum_type]
    · apply Cochain.ext; intro _ _
      simp [val_d, val_pull, Fintype.sum_sum_type]
      rw [sub_eq_add_neg, neg_add]; ac_rfl)

@[simp] lemma val_fst_cohConeIso (x : ((cone f).coh P).E i) (b q) :
    (fiber.fst ((cohConeIso P f).hom.f i x)).val b q = x.val (inr b) q := rfl
@[simp] lemma val_snd_cohConeIso (x : ((cone f).coh P).E i) (a q) :
    (fiber.snd ((cohConeIso P f).hom.f i x)).val a q = x.val (inl a) q := rfl

@[simp] lemma val_cohConeIso_inv_inl (y : (fiber (pull P f)).E i) (a q) :
    ((cohConeIso P f).inv.f i y).val ((@Sum.inl (no_index _) (no_index _)) a) q = (fiber.snd y).val a q := rfl
@[simp] lemma val_cohConeIso_inv_inr (y : (fiber (pull P f)).E i) (b q) :
    ((cohConeIso P f).inv.f i y).val ((@Sum.inr (no_index _) (no_index _)) b) q = (fiber.fst y).val b q := rfl

instance [ScalarF R P] : Fact ((pull P f).Linear R) := ⟨pull_linear P R f⟩

lemma cohConeIso_linear [ScalarF R P] :
    (cohConeIso P f).hom.Linear R := fun _ _ _ => rfl

@[simp] lemma val_pull_inCone (x : ((cone f).coh P).E i) (b q) :
    ((pull P (inCone f)).f i x).val b q = x.val (inr b) q := by
  simp [val_pull, Fintype.sum_sum_type]

@[simp] lemma val_pull_πCone_inl (x : ((A.shift 1).coh P).E i) (a q) :
    ((pull P (πCone f)).f i x).val ((@Sum.inl (no_index _) (no_index _)) a) q = x.val a q := by simp [val_pull]

@[simp] lemma val_pull_πCone_inr (x : ((A.shift 1).coh P).E i) (b q) :
    ((pull P (πCone f)).f i x).val ((@Sum.inr (no_index _) (no_index _)) b) q = 0 := by simp [val_pull]

lemma cohConeIso_π :
    (fiber.π _).comp (cohConeIso P f).hom = pull P (inCone f) := by apply Cx.Hom.ext; intro i x; apply Cochain.ext; intro _ _; simp

lemma cohConeIso_ι :
    (cohConeIso P f).hom.comp (pull P (πCone f)) =
      (fiber.ι _).comp (A.cohShiftIso P 1).hom := by
  apply Cx.Hom.ext; intro i x; apply fiber.ext <;> apply Cochain.ext <;> intro _ _ <;> simp

lemma cohConeIso_nat (α : NatX P Q) :
    (cohConeIso Q f).hom.comp ((cone f).cohNat α) =
      (fiber.map _ _ (cohNat_naturality α f)).comp (cohConeIso P f).hom := rfl

variable {A' B' : Cell C} (g : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B')
  (w : a ≫ g = f ≫ b)

lemma pull_square (w : a ≫ g = f ≫ b) :
    (pull P f).comp (pull P b) = (pull P a).comp (pull P g) := by
  change pull P b ≫ pull P f = pull P g ≫ pull P a
  rw [← pull_comp, ← pull_comp, w]

lemma cohConeIso_naturality :
    (cohConeIso P f).hom.comp (pull P (coneMap f g a b w)) =
      (fiber.map _ _ (pull_square P f g a b w)).comp (cohConeIso P g).hom := by
  apply Cx.Hom.ext; intro i x; apply fiber.ext <;> apply Cochain.ext <;> intro _ _ <;> simp [val_pull, Fintype.sum_sum_type]

@[simp] lemma val_pull_mapConeIso_hom_inl
    (x : ((cone (mapMap F f)).coh S).E i) (c q) :
    ((pull S (mapConeIso F f).hom).f i x).val ((@Sum.inl (no_index _) (no_index _)) c) q = x.val (inl c) q := by
  simpa using (mapConeIso_hom_spot_inl F f c).toRow.val_pull x q
@[simp] lemma val_pull_mapConeIso_hom_inr
    (x : ((cone (mapMap F f)).coh S).E i) (c q) :
    ((pull S (mapConeIso F f).hom).f i x).val ((@Sum.inr (no_index _) (no_index _)) c) q = x.val (inr c) q := by
  simpa using (mapConeIso_hom_spot_inr F f c).toRow.val_pull x q
@[simp] lemma val_pull_mapConeIso_inv_inl
    (x : (((cone f).map F).coh S).E i) (c q) :
    ((pull S (mapConeIso F f).inv).f i x).val ((@Sum.inl (no_index _) (no_index _)) c) q = x.val (inl c) q := by
  simpa using (mapConeIso_inv_spot_inl F f c).toRow.val_pull x q
@[simp] lemma val_pull_mapConeIso_inv_inr
    (x : (((cone f).map F).coh S).E i) (c q) :
    ((pull S (mapConeIso F f).inv).f i x).val ((@Sum.inr (no_index _) (no_index _)) c) q = x.val (inr c) q := by
  simpa using (mapConeIso_inv_spot_inr F f c).toRow.val_pull x q

lemma cohConeIso_along (α : NatX P (F.op ⋙ S)) :
    (cohConeIso S (mapMap F f)).hom.comp
        ((pull S (mapConeIso F f).inv).comp ((cone f).cohAlong F α)) =
      (fiber.map _ _ (cohAlong_naturality F α f)).comp (cohConeIso P f).hom := by
  apply Cx.Hom.ext; intro i x; apply fiber.ext <;> apply Cochain.ext <;> intro _ _ <;> simp

def coneδ ⦃i j : ℤ⦄ (h : i+1=j) :
    (A.coh P).H i →+ ((cone f).coh P).H j :=
  -((pull P (πCone f)).H j).comp (A.HShift P (by omega)).symm.toAddMonoidHom

lemma coneδ_apply (h : i+1=j) (x : (A.coh P).H i) :
    coneδ P f h x =
      - (pull P (πCone f)).H j ((A.HShift P (by omega)).symm x) := rfl

lemma coneδ_HShift (h : i+1=j) (x : ((A.shift 1).coh P).H j) :
    coneδ P f h (A.HShift P (by omega) x) = -(pull P (πCone f)).H j x := by
  rw [coneδ_apply, AddEquiv.symm_apply_apply]

@[simp] lemma coneδ_smul [ScalarF R P] (h : i+1=j) (r : R) (x : (A.coh P).H i) :
    coneδ P f h (r • x) = r • coneδ P f h x := by
  rw [coneδ_apply, HShift_symm_smul, (pull_linear P R _).H_smul, coneδ_apply, smul_neg]

lemma cohConeIso_coneδ (h : i+1=j) (x : (A.coh P).H i) :
    (cohConeIso P f).hom.H j (coneδ P f h x) = fiber.δ (pull P f) h x := by
  obtain ⟨x, rfl⟩ := (A.HShift P (show 1 + i = j by omega)).surjective x
  rw [coneδ_HShift, map_neg, square_H_apply (cohConeIso_ι ..), HShift_apply, fiber.δ_HEquiv]

lemma cohConeIso_π_H (x : ((cone f).coh P).H i) :
    (fiber.π _).H i ((cohConeIso P f).hom.H i x) = (pull P (inCone f)).H i x := by
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, cohConeIso_π]

lemma coneLES : LES (pull P (inCone f)).H (pull P f).H (coneδ P f) where
  left {_ _} h :=
    (AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective
      _ _ _ _ (.id _) ((cohConeIso P f).hom.H _) (.id _)
      (by exact DFunLike.ext _ _ (fun x => (cohConeIso_coneδ P f h x).symm))
      (by exact DFunLike.ext _ _ (cohConeIso_π_H P f))
      Function.surjective_id (iso_qiso _ _) Function.injective_id).mpr
        ((fiber.les (pull P f)).left h)
  mid _ :=
    (AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective
      _ _ _ _ ((cohConeIso P f).hom.H _) (.id _) (.id _)
      (by exact DFunLike.ext _ _ (cohConeIso_π_H P f)) (by rfl)
      (iso_qiso _ _).2 Function.bijective_id Function.injective_id).mpr
        ((fiber.les (pull P f)).mid _)
  right {_ _} h :=
    (AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective
      _ _ _ _ (.id _) (.id _) ((cohConeIso P f).hom.H _) (by rfl)
      (by exact DFunLike.ext _ _ (fun x => (cohConeIso_coneδ P f h x).symm))
      Function.surjective_id Function.bijective_id (iso_qiso _ _).1).mpr
        ((fiber.les (pull P f)).right h)

lemma qiso_pull_iff :
    (pull P f).Qiso ↔ ((cone f).coh P).Acyclic :=
  (coneLES P f).bijective_g_iff

/-- To compare long exact sequences, exhibit compatibility with the
map of fibers. -/
lemma coneLES_maps {U V : Cell D} (g : U ⟶ V)
    (u : (Cx.Hom (A.coh P) (U.coh S))) (v : (Cx.Hom (B.coh P) (V.coh S)))
    (t : (Cx.Hom ((cone f).coh P) ((cone g).coh S)))
    (h : (pull S g).comp v = u.comp (pull P f))
    (k : (cohConeIso S g).hom.comp t =
      (fiber.map v u h).comp (cohConeIso P f).hom) :
    (coneLES P f).Maps (coneLES S g) t.H v.H u.H where
  comm_g := square_H h
  comm_f := square_H (by
    rw [← cohConeIso_π, ← cohConeIso_π, Cx.Hom.comp_assoc, k,
      ← Cx.Hom.comp_assoc, fiber.π_map, Cx.Hom.comp_assoc])
  comm_δ i j e := by
    ext x
    apply (iso_qiso (cohConeIso S g) j).1
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, cohConeIso_coneδ,
      square_H_apply k, cohConeIso_coneδ]
    exact fiber.naturality v u h e x

lemma coneLES_nat (α : NatX P Q) :
    (coneLES P f).Maps (coneLES Q f)
      ((cone f).cohNat α).H (B.cohNat α).H (A.cohNat α).H :=
  coneLES_maps _ _ _ _ _ _ _ (cohConeIso_nat P f α)

lemma coneLES_naturality :
    (coneLES P g).Maps (coneLES P f)
      (pull P (coneMap f g a b w)).H (pull P b).H (pull P a).H :=
  coneLES_maps _ _ _ _ _ _ _ (cohConeIso_naturality P f g a b w)

lemma coneLES_along (α : NatX P (F.op ⋙ S)) :
    (coneLES P f).Maps (coneLES S (mapMap F f))
      ((pull S (mapConeIso F f).inv).comp ((cone f).cohAlong F α)).H
      (B.cohAlong F α).H (A.cohAlong F α).H :=
  coneLES_maps _ _ _ _ _ _ _ (cohConeIso_along P F f α)

lemma qiso_pull_coneMap (ha : (pull P a).Qiso) (hb : (pull P b).Qiso) :
    (pull P (coneMap f g a b w)).Qiso :=
  (coneLES_naturality P f g a b w).left hb ha

lemma coneShortExact : ShortExact (pull P (πCone f)) (pull P (inCone f)) where
  inj i := by
    intro x y h
    apply (iso_bijective (A.cohShiftIso P 1) i).1
    apply (fiber.shortExact (pull P f)).inj i
    rw [← square_f_apply (cohConeIso_ι ..),
      ← square_f_apply (cohConeIso_ι ..), h]
  surj i := by
    rw [← cohConeIso_π]
    exact ((fiber.shortExact (pull P f)).surj i).comp (iso_bijective (cohConeIso P f) i).2
  exact i :=
    (AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective _ _ _ _
      ((A.cohShiftIso P 1).hom.f i) ((cohConeIso P f).hom.f i) (.id _)
      (by exact square_f (cohConeIso_ι P f).symm _)
      (by exact congrArg (fun g => g.f i) (cohConeIso_π P f))
      (iso_bijective _ _).2 (iso_bijective _ _) Function.injective_id).mpr
        ((fiber.shortExact (pull P f)).exact i)

lemma coneShortExact_δ (h : i+1=j) (x : (B.coh P).H i) :
    A.HShift P (by omega) ((coneShortExact P f).δ h x) = (pull P f).H i x := by
  rw [HShift_apply, ← (coneShortExact P f).naturality (fiber.shortExact _)
    (A.cohShiftIso P 1).hom (cohConeIso P f).hom (.id _)
    (cohConeIso_ι P f).symm (cohConeIso_π P f), fiber.shortExact_δ, Cx.Hom.id_H]
  rfl

end Cone

/-! ### Pairs -/

section Pair
open Sum
variable (f : Y ⟶ X)

/-- Identify pair cohomology with the fiber on coefficients. -/
def cohPairIso : (pair f).coh P ≅ fiber (P.map f.op) :=
  cohConeIso P _ ≪≫ fiber.mapIso (cohSingleIso P X) (cohSingleIso P Y)
    (cohSingleIso_naturality P f).symm

@[simp] lemma fst_cohPairIso (x : ((pair f).coh P).E i) :
    fiber.fst ((cohPairIso P f).hom.f i x) = x.val (inr ()) i := rfl

@[simp] lemma snd_cohPairIso (x : ((pair f).coh P).E i) :
    fiber.snd ((cohPairIso P f).hom.f i x) = x.val (inl ()) (i-1) := rfl

@[simp] lemma cohPairIso_inv_inl (y : (fiber (P.map f.op)).E i) (a) :
    ((cohPairIso P f).inv.f i y).val (inl a) (i-1) = fiber.snd y := by
  change fiber.snd ((cohPairIso P f).hom.f i ((cohPairIso P f).inv.f i y)) = _
  rw [iso_inv_hom_apply]

@[simp] lemma cohPairIso_inv_inr (y : (fiber (P.map f.op)).E i) (a) :
    ((cohPairIso P f).inv.f i y).val (inr a) i = fiber.fst y := by
  change fiber.fst ((cohPairIso P f).hom.f i ((cohPairIso P f).inv.f i y)) = _
  rw [iso_inv_hom_apply]

lemma cohPairIso_linear [ScalarF R P] [Fact ((P.map f.op).Linear R)] :
    (cohPairIso P f).hom.Linear R := fun _ _ _ => rfl

lemma cohPairIso_nat (α : NatX P Q) :
    (cohPairIso Q f).hom.comp ((pair f).cohNat α) =
      (fiber.map (α.app _) (α.app _) (α.naturality _)).comp (cohPairIso P f).hom := rfl

lemma cohPairIso_π :
    (fiber.π _).comp (cohPairIso P f).hom =
      (cohSingleIso P X).hom.comp (pull P (inCone (singleMap f))) := by
  apply Cx.Hom.ext; intro i x; simp

lemma cohPairIso_coneδ (h : i+1=j) (x : ((single Y).coh P).H i) :
    (cohPairIso P f).hom.H j (coneδ P (singleMap f) h x) =
      fiber.δ (P.map f.op) h ((cohSingleIso P Y).hom.H i x) := by
  rw [cohPairIso, Iso.trans_hom, comp_H, AddMonoidHom.comp_apply, cohConeIso_coneδ]
  simp only [fiber.mapIso]; rw [← fiber.naturality]

lemma cohPairIso_naturality {X' Y' : C}
    (g : Y' ⟶ X') (a : Y ⟶ Y') (b : X ⟶ X') (w : a ≫ g = f ≫ b) :
    (cohPairIso P f).hom.comp (pull P (pairMap f g a b w)) =
      (fiber.map (P.map b.op) (P.map a.op)
        (by
          change P.map b.op ≫ P.map f.op = P.map g.op ≫ P.map a.op
          simpa using congrArg (fun z => P.map z.op) w.symm)).comp
        (cohPairIso P g).hom := by
  apply Cx.Hom.ext; intro i x; apply fiber.ext <;> simp [val_pull, pair, pairMap, Fintype.sum_sum_type]

lemma cohPairIso_along (α : NatX P (F.op ⋙ S)) :
    (cohPairIso S (F.map f)).hom.comp
        ((pull S (mapPairIso F f).inv).comp ((pair f).cohAlong F α)) =
      (fiber.map (α.app (op X)) (α.app (op Y)) (α.naturality f.op)).comp
        (cohPairIso P f).hom := by
  apply Cx.Hom.ext; intro i x; apply fiber.ext <;> simp [mapPairIso, coneIso, val_pull, pair, Fintype.sum_sum_type]

end Pair
end Cell
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Lefschetz.HSOps
section

/-! # Singular cohomology of cells: compatibility with operations

Linear wrappers `Cell.shiftS`, `Cell.singleS`, `Cell.pairS`, `Cell.δS`
(connecting map).
-/

section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cell

open Betti

variable {C D : Type*} [Category* C] [Category* D]
  {X Y : Cell C} {A B : C}
  (F : C ⥤ TopCat.{0}) {G : C ⥤ TopCat.{0}}
  (K : C ⥤ D) (L : D ⥤ TopCat.{0})
  (R : Type) [Ring R] {S : Type} [Ring S] {i j s : ℤ}

section Shift

variable (X)

def shiftS (h : s + j = i) : (X.shift s).HS F R i ≃ₗ[R] X.HS F R j :=
  X.HShiftLinear _ R h

variable (h : s + j = i)

lemma shiftS_apply (x) : X.shiftS F R h x = X.HShift (via F R) h x := rfl

lemma shiftS_symm_apply (x) :
    (X.shiftS F R h).symm x = (X.HShift (via F R) h).symm x := rfl

variable {X}

lemma shiftS_pullS (f : X ⟶ Y) (x) :
    X.shiftS F R h (pullS F R i (shiftMap f s) x) =
      pullS F R j f (Y.shiftS F R h x) :=
  HShift_naturality _ h f x

variable (X)

lemma shiftS_natS (τ : F ⟶ G) (x) :
    X.shiftS F R h ((X.shift s).natS R i τ x) =
      X.natS R j τ (X.shiftS G R h x) :=
  HShift_nat _ h (viaPull R τ) x

lemma shiftS_postS (a : R →+ S) (x) :
    X.shiftS F S h ((X.shift s).postS F i a x) =
      X.postS F j a (X.shiftS F R h x) :=
  HShift_nat _ h (viaPost F a) x

lemma shiftS_zero (x) :
    X.shiftS F R (zero_add i) (pullS F R i X.shiftZeroIso.hom x) = x :=
  HShift_zero _ x

lemma shiftS_mapS_symm (x : (X.shift s).HS (K ⋙ L) R i) :
    (X.map K).shiftS L R h (pullS L R i (X.mapShiftIso K s).inv
      (((X.shift s).mapS K L R i).symm x)) =
      (X.mapS K L R j).symm (X.shiftS (K ⋙ L) R h x) :=
  HShift_along _ K h (Cx.NatX.id (K.op ⋙ via L R)) x

lemma shiftS_add {t k : ℤ} (h' : t + i = k)
    (x : ((X.shift s).shift t).HS F R k) :
    X.shiftS F R (by omega) (pullS F R k (X.shiftAddIso s t).hom x) =
      X.shiftS F R h ((X.shift s).shiftS F R h' x) :=
  HShift_add (s := s) _ h h' x

end Shift

section Single

def singleS (i : ℤ) (A : C) :
    (single A).HS F R i ≃ₗ[R] cohom R (F.obj A) i :=
  ofCxIso R i (cohSingleIso (via F R) A) (cohSingleIso_linear _ R A)

lemma singleS_apply (x) :
    singleS F R i A x = (cohSingleIso (via F R) A).hom.H i x := rfl

lemma singleS_symm_apply (x) :
    (singleS F R i A).symm x = (cohSingleIso (via F R) A).inv.H i x := rfl

lemma singleS_pullS (f : A ⟶ B) (x) :
    singleS F R i A (pullS F R i (singleMap f) x) =
      pullH R (F.map f).hom i (singleS F R i B x) :=
  Cx.square_H_apply (cohSingleIso_naturality (via F R) f) x

lemma singleS_natS (τ : F ⟶ G) (x) :
    singleS F R i A ((single A).natS R i τ x) =
      pullH R (τ.app A).hom i (singleS G R i A x) :=
  Cx.square_H_apply (cohSingleIso_nat _ (viaPull R τ) A) x

lemma singleS_postS (a : R →+ S) (x) :
    singleS F S i A ((single A).postS F i a x) =
      (post (F.obj A) a).H i (singleS F R i A x) :=
  Cx.square_H_apply (cohSingleIso_nat _ (viaPost F a) A) x

lemma singleS_mapS_symm (x : (single A).HS (K ⋙ L) R i) :
    singleS L R i (K.obj A) (pullS L R i (mapSingleIso K A).inv
      (((single A).mapS K L R i).symm x)) = singleS (K ⋙ L) R i A x := by
  have h := Cx.square_H_apply
    (cohSingleIso_along _ K (Cx.NatX.id (K.op ⋙ via L R)) A) x
  rw [Cx.Hom.comp_H, Cx.NatX.id_app, Cx.Hom.id_H] at h
  exact h

end Single

section Cone

/-- Connecting homomorphism in the cone sequence. -/
def δS (f : X ⟶ Y) (h : i+1=j) : X.HS F R i →ₗ[R] (cone f).HS F R j where
  __ := coneδ (via F R) f h
  map_smul' := coneδ_smul _ R f h

lemma δS_apply (f : X ⟶ Y) (h : i+1=j) (x) :
    δS F R f h x = coneδ (via F R) f h x := rfl

lemma δS_eq (f : X ⟶ Y) (h : i+1=j) (x) :
    δS F R f h x = -pullS F R j (πCone f)
      ((X.shiftS F R ((add_comm 1 i).trans h)).symm x) := rfl

lemma exact_δS_pullS (f : X ⟶ Y) (h : i+1=j) :
    Function.Exact (δS F R f h) (pullS F R j (inCone f)) :=
  (coneLES (via F R) f).left h

lemma exact_pullS_pullS (f : X ⟶ Y) (i : ℤ) :
    Function.Exact (pullS F R i (inCone f)) (pullS F R i f) :=
  (coneLES (via F R) f).mid i

lemma exact_pullS_δS (f : X ⟶ Y) (h : i+1=j) :
    Function.Exact (pullS F R i f) (δS F R f h) :=
  (coneLES (via F R) f).right h

lemma δS_pullS {X' Y' : Cell C} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (a : X ⟶ X') (b : Y ⟶ Y') (w) (h : i+1=j) (x) :
    δS F R f h (pullS F R i a x) =
      pullS F R j (coneMap f f' a b w) (δS F R f' h x) :=
  DFunLike.congr_fun ((coneLES_naturality (via F R) f f' a b w).comm_δ h) x

lemma δS_natS (f : X ⟶ Y) (τ : F ⟶ G) (h : i+1=j) (x) :
    δS F R f h (X.natS R i τ x) =
      (cone f).natS R j τ (δS G R f h x) :=
  DFunLike.congr_fun ((coneLES_nat _ f (viaPull R τ)).comm_δ h) x

lemma δS_postS (f : X ⟶ Y) (a : R →+ S) (h : i+1=j) (x) :
    δS F S f h (X.postS F i a x) =
      (cone f).postS F j a (δS F R f h x) :=
  DFunLike.congr_fun ((coneLES_nat _ f (viaPost F a)).comm_δ h) x

lemma δS_mapS_symm (f : X ⟶ Y) (h : i+1=j) (x) :
    δS L R (mapMap K f) h ((X.mapS K L R i).symm x) =
      pullS L R j (mapConeIso K f).inv
        (((cone f).mapS K L R j).symm (δS (K ⋙ L) R f h x)) := by
  have g := (coneLES_along _ K f (Cx.NatX.id (K.op ⋙ via L R))).comm_δ h
  rw [Cx.Hom.comp_H] at g
  exact DFunLike.congr_fun g x

end Cone

section Pair

def pairS (i : ℤ) (f : B ⟶ A) :
    (pair f).HS F R i ≃ₗ[R] relCohom R (F.map f).hom i :=
  ofCxIso R i (cohPairIso (via F R) f) (fun _ _ _ ↦ rfl)

variable (f : B ⟶ A)

lemma pairS_apply (x) : pairS F R i f x = (cohPairIso (via F R) f).hom.H i x := rfl

lemma pairS_symm_apply (x) :
    (pairS F R i f).symm x = (cohPairIso (via F R) f).inv.H i x := rfl

lemma pairS_δS (h : i+1=j) (x) :
    pairS F R j f (δS F R (singleMap f) h x) =
      δH R (F.map f).hom h (singleS F R i B x) :=
  cohPairIso_coneδ (via F R) f h x

lemma πH_pairS (x) :
    πH R (F.map f).hom i (pairS F R i f x) =
      singleS F R i A (pullS F R i (inCone (singleMap f)) x) :=
  Cx.square_H_apply (cohPairIso_π (via F R) f) x

lemma pairS_pullS {A' B' : C} (f' : B' ⟶ A')
    (a : B ⟶ B') (b : A ⟶ A') (w : a ≫ f' = f ≫ b) (x) :
    pairS F R i f (pullS F R i (pairMap f f' a b w) x) =
      relPullH R _ _ (F.map b).hom (F.map a).hom
        (congrArg TopCat.Hom.hom
          (((F.map_comp ..).symm.trans (congrArg F.map w.symm)).trans (F.map_comp ..)))
        i (pairS F R i f' x) :=
  Cx.square_H_apply (cohPairIso_naturality (via F R) f f' a b w) x

lemma pairS_natS (τ : F ⟶ G) (x) :
    pairS F R i f ((pair f).natS R i τ x) =
      relPullH R _ _ (τ.app A).hom (τ.app B).hom (congrArg TopCat.Hom.hom (τ.naturality f))
        i (pairS G R i f x) :=
  Cx.square_H_apply (cohPairIso_nat _ f (viaPull R τ)) x

lemma pairS_postS (a : R →+ S) (x) :
    pairS F S i f ((pair f).postS F i a x) =
      (relPost (F.map f).hom a).H i (pairS F R i f x) :=
  Cx.square_H_apply (cohPairIso_nat _ f (viaPost F a)) x

lemma pairS_mapS_symm (x : (pair f).HS (K ⋙ L) R i) :
    pairS L R i (K.map f) (pullS L R i (mapPairIso K f).inv
      (((pair f).mapS K L R i).symm x)) = pairS (K ⋙ L) R i f x := by
  have h := Cx.square_H_apply
    (cohPairIso_along _ K f (Cx.NatX.id (K.op ⋙ via L R))) x
  simp only [Cx.Hom.comp_H, Cx.NatX.id_app, Cx.fiber.map_id, Cx.Hom.id_H] at h
  exact h

end Pair
end OAI.NumberTheory.Transcendence.Cell

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
section

/-! # Wrappers for Betti cohomology at a complex point -/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell

open Betti

variable {S : Scheme.{0}} (s : S.pt ℂ) (R : Type) [Ring R]
variable {X Y : Cell (SFT S)} {A B : SFT S}

abbrev pullB (i : ℤ) (f : X ⟶ Y) : Y.HB s R i →ₗ[R] X.HB s R i :=
  pullS (SFT.anFunctor s) R i f

abbrev pullBIso (i : ℤ) (e : X ≅ Y) : Y.HB s R i ≃ₗ[R] X.HB s R i :=
  pullSIso (SFT.anFunctor s) R i e

abbrev singleB (i : ℤ) (A : SFT S) : (single A).HB s R i ≃ₗ[R] cohom R (A.pt s) i :=
  singleS (SFT.anFunctor s) R i A

abbrev pairB (i : ℤ) (d : B ⟶ A) : (pair d).HB s R i ≃ₗ[R] relCohom R (d.an s) i :=
  pairS (SFT.anFunctor s) R i d

abbrev δB (f : X ⟶ Y) {i j : ℤ} (h : i + 1 = j) :
    X.HB s R i →ₗ[R] (cone f).HB s R j :=
  δS (SFT.anFunctor s) R f h

abbrev shiftB (X : Cell (SFT S)) (s : S.pt ℂ) (R : Type) [Ring R]
    {d i j : ℤ} (h : d + j = i) : (X.shift d).HB s R i ≃ₗ[R] X.HB s R j :=
  X.shiftS (SFT.anFunctor s) R h

/-- Betti unit. -/
def unitB : R ≃ₗ[R] (single (SFT.base S)).HB s R 0 :=
  have : Nonempty ((SFT.base S).pt s) := ⟨SFT.basePt s⟩
  constEquiv _ R R ≪≫ₗ (singleB s R _ _).symm

lemma singleB_unitB (a : R) :
    singleB s R 0 _ (unitB s R a) = constClass _ a := by
  unfold unitB
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

lemma singleB_pullB (i : ℤ) (f : A ⟶ B) (x) :
    singleB s R i A (pullB s R i (singleMap f) x) =
      pullH R (f.an s) i (singleB s R i B x) :=
  singleS_pullS (SFT.anFunctor s) R f x

variable {A' B' : SFT S}

lemma anSquare
    {f : B ⟶ A} {f' : B' ⟶ A'} {a : B ⟶ B'} {b : A ⟶ A'}
    (w : a ≫ f' = f ≫ b) :
    (b.an s).comp (f.an s) = (f'.an s).comp (a.an s) :=
  congrArg (fun t => t.an s) w.symm

lemma pairB_pullB (i : ℤ) (f : B ⟶ A) (f' : B' ⟶ A')
    (a : B ⟶ B') (b : A ⟶ A') (w : a ≫ f' = f ≫ b) (x) :
    pairB s R i f (pullB s R i (pairMap f f' a b w) x) =
      relPullH R _ _ _ _ (anSquare s w) i (pairB s R i f' x) :=
  pairS_pullS (SFT.anFunctor s) R f f' a b w x

lemma pairB_δB (f : B ⟶ A) {i j : ℤ} (h : i+1=j) (x) :
    pairB s R j f (δB s R (singleMap f) h x) =
      δH R (f.an s) h (singleB s R i B x) :=
  pairS_δS (SFT.anFunctor s) R f h x

lemma πH_pairB (f : B ⟶ A) (i : ℤ) (x) :
    πH R (f.an s) i (pairB s R i f x) =
      singleB s R i A (pullB s R i (inCone (singleMap f)) x) :=
  πH_pairS (SFT.anFunctor s) R f x

end OAI.NumberTheory.Transcendence.Cell

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Paths.VanishSpec
section

/-! # Vanishing of higher Betti cohomology of smooth affine curves (target) -/

section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Curves

open Betti Cell

class CurveVanish : Prop where
  cohom {k : Type} [Field k] (s : k →+* ℂ)
    (A : Type) [CommRing A] [Algebra k A] [SmoothCurve k A]
    (R : Type) [AddCommGroup R] {i : ℤ} (hi : 1 < i) :
    Subsingleton (Betti.cohom R (Sol s A) i)

namespace CurveVanish

variable [CurveVanish] {k : Type} [Field k] (s : k →+* ℂ)
    (A : Type) [CommRing A] [Algebra k A] [SmoothCurve k A]
    (R : Type)

lemma aff [AddCommGroup R] {i : ℤ} (hi : 1 < i) :
    Subsingleton (Betti.cohom R ((SFT.aff k A).pt (Sp.pt s)) i) := by
  let := cohom s A R hi
  exact (Betti.pull_qiso_equiv (A := R) (Sol.affPtHomeo s A).toHomotopyEquiv i).1.subsingleton

lemma single [Ring R] {i : ℤ} (hi : 1 < i) :
    Subsingleton ((Cell.single (SFT.aff k A)).HB (Sp.pt s) R i) :=
  letI := aff s A R hi
  (singleB ..).injective.subsingleton

end CurveVanish
end OAI.NumberTheory.Transcendence.Curves

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Paths.Affine
section

/-!
# Topology of smooth affine curves

Using shrinking and a slit partition, decompose complex points into a union of
two opens, each (like the intersection) a finite disjoint union of contractible
opens. Apply bipartite path calculation and Mayer–Vietoris for Betti cohomology.
-/

section
noncomputable section

open Set Function Topology

namespace OAI.NumberTheory.Transcendence.Curves
open Bipartite

theorem FreeCover.assemblyStep : FreeCover where
  basis_card {k} _ {L} A ι _ := by
    have m x := (A.proj ι x).property
    have op := (L.poles ι).finite_toSet.isClosed.isOpen_compl
    refine rank_cover (f:=A.z) _ ((A.isLocalHomeomorph_z ι).continuous) m
      (.of_isCoveringMap_subtype op m (A.isCoveringMap ι))
      (fun z _ => A.finite_fiber ι z) _ ?_
    intro z hz
    change Nat.card (A.Fiber ι z) = _
    rw [Nat.card_eq_fintype_card]
    exact A.card_fiber (mt (L.mem_poles ..).mpr hz)

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

theorem Projection.covering_over (P : Projection k A) (σ : k →+* ℂ) :
    IsCoveringMapOn (P.z (ι:=σ)) (U (P.L.poles σ)) := by
  let e := (Sol.isOpenEmbedding_restrict_away P.B P.s).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (P.range_restrict σ))
  have op : IsOpen (U (P.L.poles σ)) := (P.L.poles σ).finite_toSet.isClosed.isOpen_compl
  refine .of_isCoveringMap_restrictPreimage _ op (op.preimage (P.isProperMap σ).continuous)
    ((IsCoveringMap.comp_homeomorph_iff e).mp ?_)
  convert P.B.isCoveringMap σ using 1
  funext y
  exact Subtype.ext (P.z_restrict y)

open Analytic in
theorem Bipartite.smooth_split [SmoothCurve k A] [CurveTopo] [Shrinking] (σ : k →+* ℂ) :
    ∃ (U V : Set (Sol σ A)) (L R E : Type), Finite L ∧ Finite R ∧ Finite E ∧
      Nonempty (Split U V L R E) := by
  have : CManifold (Sol σ A) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨e, he⟩ := CurveTopo.chart x
    exact ⟨_, (e.hasDim_iff he).mp (hasDim_cdim _)⟩
  have := CManifold.slc (Sol σ A)
  have := σ.charZero
  obtain ⟨P, -⟩ := Shrinking.projection k A ∅
  have pr := P.isProperMap σ
  exact split_ramified (P.L.poles σ) pr.continuous pr.isClosedMap P.finite_fiber (P.covering_over σ)

theorem FreeCurve.assemblyStep [CurveTopo] [Shrinking] : FreeCurve where
  exists_basis A _ _ _ _ σ _ := by
    obtain ⟨_, _, _, _, _, _, _, _, ⟨D⟩⟩ := smooth_split (A:=A) σ
    obtain ⟨α, h, b, -⟩ := D.rank
    exact ⟨α, h, b⟩

namespace Bipartite

open Betti

variable {X L R E : Type} [TopologicalSpace X] [Finite L] [Finite R] [Finite E] {U V : Set X}

theorem Parts.smallMV (P : Parts U L) : SmallMV U 0 := by
  classical
  have h (s : Finset L) : SmallMV ↥(⋃ i ∈ s, P.part i) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⋃ i ∈ (∅ : Finset L), P.part i) = ∅ by simp]
      exact .empty
    | @insert a s ha ih =>
      have := P.contractible a
      rw [Finset.set_biUnion_insert]
      refine .union (P.open_part a)
        (isOpen_iUnion fun i => isOpen_iUnion fun _ => P.open_part i)
        .contractible ih ?_
      have : IsEmpty ↥(P.part a ∩ ⋃ i ∈ s, P.part i) := by
        refine ⟨?_⟩
        rintro ⟨x, hx, h⟩
        obtain ⟨i, hi, m⟩ := mem_iUnion₂.mp h
        exact ha (P.unique m hx ▸ hi)
      exact .empty
  let := Fintype.ofFinite L
  have := h Finset.univ
  rwa [show (⋃ i ∈ Finset.univ, P.part i) = U by simpa using P.union] at this

theorem Split.smallMV (D : Split U V L R E) : SmallMV X 1 :=
  .cover D.left.isOpen D.right.isOpen (eq_univ_of_forall D.cover)
    (D.left.smallMV.mono zero_le_one)
    (D.right.smallMV.mono zero_le_one)
    (D.band.smallMV.mono (by simp))

end Bipartite

theorem CurveVanish.assemblyStep [CurveTopo] [Shrinking] : CurveVanish where
  cohom s A _ _ _ R _ _ hi := by
    obtain ⟨_, _, _, _, _, _, _, _, ⟨D⟩⟩ := smooth_split (A:=A) s
    exact D.smallMV.vanishing R _ hi

end OAI.NumberTheory.Transcendence.Curves

end
end
end
