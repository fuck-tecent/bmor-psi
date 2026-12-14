import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part001IntegerHeight
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part003Lattice
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part042Height

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Quotient
section

/-! # Quotient filtration

Construction of a quotient test family, additive for determinant
cost, preserving coefficient fields. We choose pivots on the kernel
and adjust all rows modulo pivots.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function
namespace Tests

variable {K L V W X : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d : Type}

variable {A : Tests K L V} {E : IntermediateField K L}

/-- Coordinates of an E-valued form in an E-valued basis also lie in E. -/
lemma repr_mem [Fintype J] (b : Basis J L (V →ₗ[K] L))
    (hb : ∀ j x, b j x ∈ E) {ℓ : V →ₗ[K] L} (hℓ : ∀ x, ℓ x ∈ E) (j : J) :
    b.repr ℓ j ∈ E := by
  let inc := Algebra.linearMap E L
  have hinj : Injective inc := (algebraMap E L).injective
  obtain ⟨p,hp⟩ := inc.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let P := inc.comp p
  have hfix (x : L) (hx : x ∈ E) : P x = x :=
    congrArg inc (DFunLike.congr_fun hp (⟨x,hx⟩ : E))
  have hm (x y : L) (hy : y ∈ E) : P (x * y) = P x * y := by
    rw [mul_comm x, mul_comm (P x)]
    exact map_smul P (⟨y,hy⟩ : E) x
  let c := fun j => P (b.repr ℓ j)
  have hc : ∑ i, c i • b i = ℓ := by
    ext x
    have hx := congrArg P (DFunLike.congr_fun (b.sum_repr ℓ) x)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_sum, hfix _ (hℓ x)] at hx ⊢
    exact (Finset.sum_congr rfl (fun i _ => (hm _ _ (hb i x)).symm)).trans hx
  have := b.repr_sum_self c
  rw [hc] at this
  rw [congrFun this j]
  exact (p _).prop

lemma Pulls.spans {B : Tests K L W} {f : V →ₗ[K] W} (h : A.Pulls B f)
    (hB : B.Spans) (hf : Injective f) : A.Spans := by
  refine top_unique ((hB.comp hf).ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨j,rfl⟩
  have : A.flag (B.wt j) ≤ Submodule.span L (Set.range A.row) :=
    flag_le_iff.mpr fun i _ => Submodule.subset_span ⟨i,rfl⟩
  exact this (h j)

lemma pulls_left (A B : Tests K L V) : (A.append B).Pulls A LinearMap.id :=
  fun i => (A.append B).row_mem_flag (Sum.inl i)

lemma pulls_right (A B : Tests K L V) : (A.append B).Pulls B LinearMap.id :=
  fun i => (A.append B).row_mem_flag (Sum.inr i)

lemma Pulls.append {B C : Tests K L W} {f : V →ₗ[K] W} (h : A.Pulls B f) (k : A.Pulls C f) :
    A.Pulls (B.append C) f := by
  rintro (i|i)
  · exact h i
  · exact k i

variable [Fintype J] {f : V →ₗ[K] W} {r : J → A.ι}

private lemma residual [FiniteDimensional K V] (hA : A.Spans) (hE : A.DefinedOver E)
    (hf : Surjective f) (hr : (A.restrict (LinearMap.ker f)).Optimal r) :
    ∃ B : Tests K L W, B.Spans ∧ B.DefinedOver E ∧ A.Pulls B f ∧
      ((A.sub r).append (B.comp f)).Pulls A LinearMap.id := by
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let U := LinearMap.ker f
  let res := pre L U.subtype
  let b := hr.isBasis.basis
  let lift := b.constr L (A.row ∘ r)
  have hL (ℓ) : res (lift ℓ) = ℓ := by
    have : res.comp lift = LinearMap.id := by
      refine b.ext fun j => ?_
      rw [LinearMap.comp_apply, show lift (b j) = A.row (r j) from Basis.constr_basis _ _ _ _]
      exact (hr.isBasis.basis_apply j).symm
    exact DFunLike.congr_fun this ℓ
  let R := LinearMap.id - lift.comp res
  have hR (ℓ) : res (R ℓ) = 0 := by
    change res (ℓ - lift _) = 0
    rw [map_sub, hL, sub_self]
  let q := (pre L g).comp R
  have hq (ℓ) : (q ℓ).comp f = ℓ - lift (res ℓ) := by
    ext x
    have hm : g (f x) - x ∈ U := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, ← LinearMap.comp_apply, hg, LinearMap.id_apply, sub_self]
    have hm' : R ℓ (g (f x) - x) = 0 :=
      DFunLike.congr_fun (hR ℓ) ⟨_,hm⟩
    rw [map_sub, sub_eq_zero] at hm'
    exact hm'
  have hflag (j) : lift (res (A.row j)) ∈ (A.sub r).flag (A.wt j) := by
    unfold lift
    rw [Basis.constr_apply_fintype]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    by_cases hi : b.equivFun (res (A.row j)) i = 0
    · rw [hi, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (row_mem_flag_of_le (A := A.sub r) (i := i) (hr.wt_le hi))
  let B : Tests K L W :=
    { ι := A.ι
      row := q ∘ A.row
      wt := A.wt }
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · change Submodule.span L (Set.range (q ∘ A.row)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, hA, Submodule.map_top]
    apply LinearMap.range_eq_top.mpr
    intro ℓ
    refine ⟨ℓ.comp f, pre_injective L hf ?_⟩
    have hm : res (ℓ.comp f) = 0 := by
      ext x
      change ℓ (f x.val) = 0
      rw [LinearMap.mem_ker.mp x.prop, map_zero]
    rw [pre_apply, hq, hm, map_zero, sub_zero]
    rfl
  · intro j y
    change A.row j (g y) - lift (res (A.row j)) (g y) ∈ E
    apply E.sub_mem (hE _ _)
    unfold lift
    rw [Basis.constr_apply_fintype, LinearMap.sum_apply]
    have hb (i) (x) : b i x ∈ E := by
      rw [show b i = _ from hr.isBasis.basis_apply i]
      exact hE _ _
    refine E.sum_mem fun i _ => ?_
    exact E.mul_mem (repr_mem b hb (ℓ := res (A.row j)) (fun x => hE j x) i) (hE (r i) _)
  · intro j
    change (q (A.row j)).comp f ∈ A.flag (A.wt j)
    rw [hq]
    exact Submodule.sub_mem _ (A.row_mem_flag _) ((A.pulls_sub r).mem (hflag j))
  · intro j
    have he : A.row j = (q (A.row j)).comp f + lift (res (A.row j)) := by
      rw [hq, sub_add_cancel]
    change A.row j ∈ _
    rw [he]
    exact Submodule.add_mem _ (((A.sub r).append (B.comp f)).row_mem_flag (Sum.inr j))
      (((A.sub r).pulls_left (B.comp f)).mem (hflag j))

/-- A quotient with additive cost and over the same coefficients. -/
lemma exists_quotient [FiniteDimensional K V] [FiniteDimensional K W]
    (hA : A.Spans) (hE : A.DefinedOver E) (hf : Surjective f) :
    ∃ B : Tests K L W, B.Spans ∧ B.DefinedOver E ∧ A.Pulls B f ∧
      (A.restrict (LinearMap.ker f)).cost + B.cost = A.cost := by
  obtain ⟨r,hr⟩ := (hA.restrict (LinearMap.ker f)).exists_optimal
  obtain ⟨B,hB,hBE,hAB,hC⟩ := residual hA hE hf hr
  refine ⟨B,hB,hBE,hAB, le_antisymm (hAB.cost_surjective hA hB hf) ?_⟩
  obtain ⟨s,hs⟩ := hB.exists_optimal
  let T := (A.sub r).append ((B.sub s).comp f)
  have hp : T.Pulls A LinearMap.id := by
    have h1 : T.Pulls (A.sub r) LinearMap.id := pulls_left _ _
    have h2 : T.Pulls ((B.sub s).comp f) LinearMap.id := pulls_right _ _
    have h3 : T.Pulls (B.comp f) LinearMap.id := Pulls.of_comp
      ((h2.trans ((B.sub s).pulls_comp f)).trans hs.pulls)
    exact (h1.append h3).trans hC
  have hT := hp.spans hA injective_id
  apply le_trans (hp.cost_id hT hA)
  let e : Fin (finrank K f.ker) ⊕ Fin (finrank K W) ≃ T.ι := Equiv.refl _
  let : Fintype T.ι := inferInstanceAs (Fintype (Fin (finrank K f.ker) ⊕ Fin (finrank K W)))
  have hc : Fintype.card T.ι = finrank K V := (Fintype.card_congr e).symm.trans (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      ← f.finrank_range_add_finrank_ker, LinearMap.range_eq_top.mpr hf, finrank_top, add_comm])
  exact le_of_eq (calc
    T.cost = ∑ i, T.wt i := hT.cost_eq_sum hc
    _ = ∑ i, T.wt (e i) := (e.sum_comp T.wt).symm
    _ = (∑ i, A.wt (r i)) + ∑ i, B.wt (s i) :=
      Fintype.sum_sum_type (Sum.elim (A.wt ∘ r) (B.wt ∘ s))

    _ = _ := congrArg₂ (· + ·) hr.sum_eq hs.sum_eq)

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Cost
section

/-! # Global cost calculus

Cost comparisons under filtered linear maps, quotients and
restriction to a chart on a subspace.
Every test system admits a square replacement (a `BasisSystem`)
with identical filtration.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function Filter Arith
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K}
  {d e : Type}

namespace TestSystem

variable {A : TestSystem S d} {B : TestSystem S e}
  {E : LocalCoeff S}

def comp (B : TestSystem S e) (f : (d → K) →ₗ[K] (e → K)) (hf : Injective f) :
    TestSystem S d where
  test v := (B.test v).comp f
  spans v := (B.spans v).comp hf

lemma DefinedOver.comp (h : B.DefinedOver E) (f : (d → K) →ₗ[K] (e → K)) (hf : Injective f) :
    (B.comp f hf).DefinedOver E :=
  fun v => (h v).comp f

lemma Pulls.refl (A : TestSystem S d) : A.Pulls A LinearMap.id :=
  fun _ => .refl _

lemma Pulls.trans {d' : Type} {C : TestSystem S d'} {f g}
    (h : A.Pulls B f) (k : B.Pulls C g) : A.Pulls C (g.comp f) :=
  fun v => (h v).trans (k v)

lemma pulls_comp (B : TestSystem S e) (f : (d → K) →ₗ[K] (e → K)) (hf : Injective f) :
    (B.comp f hf).Pulls B f :=
  fun v => (B.test v).pulls_comp f

lemma cost_bot (A : TestSystem S d) : A.cost ⊥ = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  rw [(A.spans v).cost_bot,mul_zero]

section
variable [Finite d]

lemma cost_top (A : TestSystem S d) :
    A.cost ⊤ = ∑ v, v.val.weight * (A.test v).cost := by
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [(A.spans v).cost_top]

lemma cost_comp (B : TestSystem S e) (f : (d → K) →ₗ[K] (e → K))
    (hf : Injective f) (U : Submodule K (d → K)) :
    (B.comp f hf).cost U = B.cost (U.map f) := by
  refine Finset.sum_congr rfl fun v _ => ?_
  change _ * ((B.test v).comp (f.comp U.subtype)).cost = _
  rw [(B.spans v).cost_comp (f := f.comp U.subtype) (hf.comp U.subtype_injective),
    LinearMap.range_comp, Submodule.range_subtype]

lemma cost_comp_top (B : TestSystem S e) (f : (d → K) →ₗ[K] (e → K)) (hf : Injective f) :
    (B.comp f hf).cost ⊤ = B.cost (LinearMap.range f) := by
  rw [cost_comp, Submodule.map_top]

lemma Pulls.cost_ker_range {f} (h : A.Pulls B f) :
    A.cost (LinearMap.ker f) + B.cost (LinearMap.range f) ≤ A.cost ⊤ := by
  rw [cost_top]
  unfold cost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((h v).cost_ker_range (A.spans v) (B.spans v))
    v.val.weight_pos.le

/-- Filtered map defined on a subspace. -/
lemma cost_flag {U : Submodule K (d → K)} {f : U →ₗ[K] (e → K)}
    (h : ∀ v, ((A.test v).restrict U).Pulls (B.test v) f) :
    A.cost ((LinearMap.ker f).map U.subtype) + B.cost (LinearMap.range f) ≤ A.cost U := by
  unfold cost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.val.weight_pos.le
  have hi : Injective (U.subtype ∘ₗ (LinearMap.ker f).subtype) :=
    U.subtype_injective.comp (LinearMap.ker f).subtype_injective
  have hc := (A.spans v).cost_comp (V := LinearMap.ker f)
    (f := U.subtype ∘ₗ (LinearMap.ker f).subtype) hi
  rw [LinearMap.range_comp, Submodule.range_subtype] at hc
  rw [← hc]
  exact (h v).cost_ker_range ((A.spans v).restrict _) (B.spans v)

lemma Pulls.cost_map {f} (h : A.Pulls B f) (U : Submodule K (d → K)) :
    A.cost (U ⊓ LinearMap.ker f) + B.cost (U.map f) ≤ A.cost U := by
  have hp (v) := ((A.test v).pulls_restrict U).trans (h v)
  have hc := cost_flag (A := A) (B := B) hp
  rwa [LinearMap.ker_comp, Submodule.map_comap_eq, LinearMap.range_comp,
    Submodule.range_subtype] at hc

lemma Pulls.cost_id {T : TestSystem S d} (h : A.Pulls T LinearMap.id) (U) :
    T.cost U ≤ A.cost U := by
  simpa [cost_bot] using h.cost_map U

lemma Pulls.cost_eq {T : TestSystem S d} (h : A.Pulls T LinearMap.id)
    (k : T.Pulls A LinearMap.id) :
    A.cost = T.cost :=
  funext fun U => le_antisymm (k.cost_id U) (h.cost_id U)

lemma cost_le_diff {m : S → ℝ} (hm : ∀ v j, m v ≤ (A.test v).wt j)
    {U T : Submodule K (d → K)} (h : T ≤ U) :
    (∑ v, v.val.weight * m v) * (finrank K U - (finrank K T : ℝ)) ≤ A.cost U - A.cost T := by
  unfold cost
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_assoc, ← mul_sub]
  exact mul_le_mul_of_nonneg_left ((A.spans v).cost_le_diff h (hm v)) v.val.weight_pos.le

lemma finite_cost (A : TestSystem S d) : (Set.range A.cost).Finite := by
  have h := Set.Finite.pi' (fun v => (A.spans v).finite_cost)
  refine (h.image (fun x => ∑ v, v.val.weight * x v)).subset ?_
  rintro _ ⟨U,rfl⟩
  exact ⟨fun v => ((A.test v).restrict U).cost, fun _ => ⟨U,rfl⟩, rfl⟩

lemma exists_quotient [Finite e] (h : A.DefinedOver E)
    {f : (d → K) →ₗ[K] (e → K)} (hf : Surjective f) :
    ∃ B : TestSystem S e, B.DefinedOver E ∧ A.Pulls B f ∧
      A.cost (LinearMap.ker f) + B.cost ⊤ = A.cost ⊤ := by
  choose T ht he hp hc using fun v => Tests.exists_quotient (A.spans v) (h v) hf
  refine ⟨⟨T,ht⟩, he, hp, ?_⟩
  rw [cost_top, cost_top]
  unfold cost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_add, ← hc]

end

/-! ## Greedy square replacement -/

lemma exists_basis [Fintype d] (A : TestSystem S d) :
    ∃ B : BasisSystem S d, A.Pulls B.toTest LinearMap.id ∧ B.toTest.Pulls A LinearMap.id ∧
      (∀ E, A.DefinedOver E → B.toTest.DefinedOver E) := by
  choose r hr using fun v => (A.spans v).exists_optimal' (finrank_fintype_fun_eq_card K).symm
  let T := fun v => (A.test v).sub (r v)
  let B : BasisSystem S d := {
    matrix v := (T v).matrix
    wt v := (T v).wt
    li v := (T v).matrix_li_iff.mpr (hr v).isBasis.2 }
  have ht (v) : B.toTest.test v = T v := (T v).ofMatrix_matrix
  exact ⟨B,
    fun v => by rw [ht]; exact (A.test v).pulls_sub (r v),
    fun v => by rw [ht]; exact (hr v).pulls,
    fun _ h v => by rw [ht]; exact (h v).sub (r v)⟩

end TestSystem

/-! ## Square systems -/

namespace BasisSystem
variable [Fintype d] (B : BasisSystem S d) {E : LocalCoeff S}

lemma cost :
    B.toTest.cost ⊤ = ∑ v, v.val.weight * ∑ i, B.wt v i := by
  rw [B.toTest.cost_top]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact congrArg (_ * ·) (Tests.ofMatrix_cost K (B.li v) _)

lemma definedOver_iff :
    B.toTest.DefinedOver E ↔ ∀ v i j, B.matrix v i j ∈ E v :=
  forall_congr' fun _ => Tests.ofMatrix_definedOver _ _

variable {B}

lemma compound_definedOver (h : B.toTest.DefinedOver E) (k : ℕ) :
    (B.compound k).toTest.DefinedOver E := by
  rw [definedOver_iff] at h ⊢
  intro v I J
  rw [matrix_compound, Matrix.compound_apply, Matrix.det_apply']
  exact (E v).sum_mem fun _ _ => (E v).mul_mem (intCast_mem _ _)
    ((E v).prod_mem (fun _ _ => h v _ _))

end BasisSystem

/-- Number of k-subsets containing one given index (when n > 0). -/
def incidenceCard (n k : ℕ) : ℕ := n.choose k - (n-1).choose k

variable [Fintype d]

open Finset in
lemma sum_sum_powersetCard (k : ℕ) (f : d → ℝ) :
    (∑ I : Set.powersetCard d k, ∑ i ∈ I.val, f i) =
      incidenceCard (Fintype.card d) k * ∑ i, f i := by
  classical
  calc
    _ = ∑ I ∈ powersetCard k univ, ∑ i ∈ I, f i := by
      symm
      apply sum_subtype
      intro I
      simp
    _ = ∑ i, ∑ _I ∈ (powersetCard k univ).filter (i ∈ ·), f i :=
      sum_comm' (fun I i => by simp)
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hc := card_filter_add_card_filter_not (s := powersetCard k univ) (i ∈ ·)
      have he : (powersetCard k univ).filter (fun I => ¬i ∈ I) =
          powersetCard k (univ.erase i) := by ext; simp [subset_erase,and_comm]
      rw [he, card_powersetCard, card_powersetCard, card_erase_of_mem (mem_univ i),
        card_univ] at hc
      rw [sum_const, nsmul_eq_mul, incidenceCard, ← hc, Nat.add_sub_cancel]

lemma BasisSystem.cost_compound (B : BasisSystem S d) (k : ℕ) :
    (B.compound k).toTest.cost ⊤ =
      incidenceCard (Fintype.card d) k * B.toTest.cost ⊤ := by
  rw [cost, cost, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp_rw [wt_compound]
  rw [sum_sum_powersetCard, mul_left_comm]

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Minimum
section

/-! # Successive minima and their sum

For systems of tests as in Global. The sum estimate
is the Arith Minkowski result plus computation of gauge determinant cost,
which is linear in time plus bounded thanks to the greedy algorithm.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

open Gauge

variable [Fintype d] [Fintype e]

private lemma exists_of_center {F G : ℝ → ℝ} {a b c : ℝ}
    (h : ∀ t, 0 ≤ t → F t - (c + G t) ∈ Set.Icc a b) :
    ∃ C : ℝ, ∀ t, 0 ≤ t → |F t - G t| ≤ C := by
  refine ⟨max (-(a+c)) (b+c), fun t ht => ?_⟩
  obtain ⟨h1,h2⟩ := h t ht
  rw [abs_le]
  constructor
  · linarith [le_max_left (-(a+c)) (b+c)]
  · linarith [le_max_right (-(a+c)) (b+c)]

lemma Tests.Spans.logDet_cost [DecidableEq d]
    {v : Place K} {A : Tests K v.Completion (d → K)} (h : A.Spans) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      |logDet v (A.mag t) (Pi.basisFun K d) - A.cost * t| ≤ C := by
  obtain ⟨r,hr⟩ := h.exists_optimal' (finrank_fintype_fun_eq_card (η := d) K).symm
  let b := Pi.basisFun K d
  let f := A.row ∘ r
  have hd : (evalMatrix f b).det ≠ 0 := by
    have hli : LinearIndependent v.Completion (A.sub r).matrix.row :=
      (A.sub r).matrix_li_iff.mpr hr.isBasis.2
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_rows_iff_isUnit]
    exact hli
  obtain ⟨c,hc⟩ := hr.pulls.mag_bound
  have main (t) (ht : 0 ≤ t) :=
    (h.isGauge t).logDet_weighted b f hd (fun i => A.wt (r i) * t) c
      (fun x i => A.norm_le t (r i) x)
      (fun x u hu hx => (hc t ht x).trans (mul_le_mul_of_nonneg_left
        (Tests.mag_le hu.le (fun i => by
           rw [← le_inv_mul_iff₀ (exp_pos _), ← exp_neg]
           exact hx i)) (exp_pos _).le))
  simp_rw [← Finset.sum_mul, hr.sum_eq] at main
  exact exists_of_center main

namespace TestSystem

variable (A : TestSystem S d)

/-- The combinatorial cost is the linear coefficient in the gauge
determinant cost. -/
lemma gauge_cost :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → |Gauge.cost (A.mag t) - A.cost ⊤ * t| ≤ C := by
  choose c hc using fun v => (A.spans v).logDet_cost
  refine ⟨∑ v, v.val.weight * c v, fun t ht => ?_⟩
  let b := Pi.basisFun K d
  have hu (v : Place K) (hv : v ∉ S) : logDet v (A.mag t v) b = 0 := by
    have hn : ¬ IsArch v := fun h => hv (S.mem_of_isInf h)
    rw [A.mag_unmarked t hv]
    refine le_antisymm (logDet_sup_le_zero v) ?_
    have hl := le_logDet_sup (ι := d) v
    rw [arch_eq_zero hn, mul_zero, neg_zero] at hl
    exact hl
  rw [(A.good t).cost_eq b, S.mean_eq_sum hu, cost_top, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [mul_assoc, ← mul_sub, abs_mul, abs_of_pos v.val.weight_pos, mag_marked]
  exact mul_le_mul_of_nonneg_left (hc v t ht) v.val.weight_pos.le

/-- Shared rounding budget for all systems for S. -/
lemma rounds (S : Marks K) (d : Type) [Fintype d] :
    ∃ E, ∀ (A : TestSystem S d) t, Rounds (A.mag t) E := by
  obtain ⟨E,_,_,h⟩ := exists_roundBudget _ S.finite_set
  refine ⟨E, fun A t => h _ (A.mag_nonneg t) ?_⟩
  intro v hv _ x
  rw [A.mag_unmarked t hv]
  exact sup_mem_value v x

/-! ## The minimum functions -/

variable (t : ℝ)

omit [Fintype d] in
lemma low_eq : A.low t = lowSpan K Set.univ (A.ht t) := by
  funext r
  simp [low, lowSpan]

omit [Fintype d] in
lemma minimum_eq : A.minimum t = Arith.minimum K Set.univ (A.ht t) := by
  funext i
  rw [minimum, Arith.minimum, low_eq]

omit [Fintype d] in
lemma minHeight_eq : minHeight (A.mag t) = A.minimum t := (A.minimum_eq t).symm

variable [MinkowskiLaws.{0,0}]

lemma discrete : DiscreteCost K Set.univ (A.ht t) :=
  MinkowskiLaws.discrete (A.good t)

lemma minimum_le_iff {i : ℕ} (hi : i < Fintype.card d) {r : ℝ} :
    A.minimum t i ≤ r ↔ i < finrank K (A.low t r) := by
  rw [minimum_eq, low_eq]
  exact (A.discrete t).minimum_le_iff (by rwa [finrank_fintype_fun_eq_card])

lemma minimum_le {r i} (h : i < finrank K (A.low t r)) : A.minimum t i ≤ r := by
  rw [minimum_eq]
  rw [low_eq] at h
  exact (A.discrete t).minimum_le h

lemma lt_finrank {i : ℕ} (hi : i < Fintype.card d) :
    i < finrank K (A.low t (A.minimum t i)) :=
  (A.minimum_le_iff t hi).mp le_rfl

lemma attained (i) (hi : i < Fintype.card d) :
    IsLeast {r | i < finrank K (A.low t r)} (A.minimum t i) :=
  ⟨A.lt_finrank t hi, fun _ h => A.minimum_le t h⟩
lemma shortest {x} (hx : x ≠ 0) : A.minimum t 0 ≤ A.ht t x := by
  rw [minimum_eq]
  exact (A.discrete t).minimum_zero_le trivial hx

lemma exists_min_vector {i : ℕ} (hi : i < Fintype.card d) :
    ∃ x, x ≠ 0 ∧ A.ht t x = A.minimum t i := by
  rw [minimum_eq]
  obtain ⟨x,_,hx⟩ := (A.discrete t).exists_eq (i := i) (by rwa [finrank_fintype_fun_eq_card])
  exact ⟨x,hx⟩

lemma minimum_mono :
    MonotoneOn (A.minimum t) (Set.Iio (Fintype.card d)) :=
  fun _ _ _ hj hij => A.minimum_le t (hij.trans_lt (A.lt_finrank t hj))

lemma realizes : ∃ b, A.Realizes t b := by
  obtain ⟨b,_,hb⟩ := (A.discrete t).exists_basis (finrank_fintype_fun_eq_card K)
  refine ⟨b, fun i => ?_⟩
  rw [minimum_eq, hb]

lemma minimizing (e : d ≃ Fin (Fintype.card d)) : ∃ b, A.Minimizes t e b := by
  obtain ⟨b,hb⟩ := A.realizes t
  refine ⟨b.reindex e.symm, fun i => ?_⟩
  rw [Basis.reindex_apply, Equiv.symm_symm, hb]

/-- Dimension via count of slopes (instantaneous). -/
lemma low_dim (r) :
    finrank K (A.low t r) = numSlopesLE (Fintype.card d) (A.minimum t) r := by
  have h := (A.discrete t).range_filter r
  rw [finrank_fintype_fun_eq_card] at h
  rw [numSlopesLE, minimum_eq, h, Finset.card_range, low_eq]

lemma Realizes.low {A : TestSystem S d} {t b} (h : A.Realizes t b) (r) :
    A.low t r = Submodule.span K (b '' {i | A.minimum t i.val ≤ r}) := by
  rw [low_eq, minimum_eq]
  exact (A.discrete t).lowSpan_eq b (fun _ => trivial)
    (fun i => by rw [h, minimum_eq]) r

/-- Representative lemma with constant uniform even in the tests. -/
lemma uniform_representative (S : Marks K) (d : Type) [Fintype d] :
    ∃ C : ℝ, ∀ (A : TestSystem S d) (t : ℝ) (x : d → K),
      ∃ c : K, c ≠ 0 ∧ c • x ∈ ball (A.mag t) (A.ht t x + C) := by
  obtain ⟨E,hE⟩ := rounds S d
  refine ⟨fieldLoss K + mean E, fun A t x => ?_⟩
  rw [← add_assoc]
  exact MinkowskiLaws.represent (A.good t) (hE A t) x

lemma representative : ∃ C : ℝ, ∀ (t : ℝ) (x : d → K), x ≠ 0 →
    ∃ c : K, c ≠ 0 ∧
      (∀ v : Place K, v.IsInf → A.mag t v (c • x) ≤ exp (A.ht t x + C)) ∧
      (∀ v : Place K, ¬ v.IsInf → A.mag t v (c • x) ≤ 1) := by
  obtain ⟨C,hC⟩ := uniform_representative S d
  refine ⟨C, fun t x _ => ?_⟩
  obtain ⟨c,hc,h⟩ := hC A t x
  refine ⟨c,hc, fun v hv => ?_, fun v hv => ?_⟩ <;> simpa [arch, hv] using h v

/-- Sum of minima formula. -/
lemma minsum :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      |ordinate (A.minimum t) (Fintype.card d) - A.cost ⊤ * t| ≤ C := by
  obtain ⟨C,hC⟩ := A.gauge_cost
  obtain ⟨E,hE⟩ := rounds S d
  refine ⟨(Fintype.card d : ℝ) * loss (Fintype.card d) E + C, fun t ht =>
    (abs_sub_le _ (Gauge.cost (A.mag t)) _).trans (add_le_add ?_ (hC t ht))⟩
  have h := MinkowskiLaws.sum_minHeight (A.good t) (hE A t)
  rw [finrank_fintype_fun_eq_card, minHeight_eq] at h
  rw [ordinate, abs_of_nonneg h.1]
  exact h.2

/-! ## Comparison, restriction -/

lemma minimum_le_add {A B : TestSystem S d} {t u C}
    (h : ∀ x, x ≠ 0 → A.ht t x ≤ B.ht u x + C)
    {i} (hi : i < Fintype.card d) :
    A.minimum t i ≤ B.minimum u i + C := by
  rw [minimum_eq, minimum_eq]
  exact (A.discrete t).minimum_le_add (B.discrete u) (fun x _ => h x)
    (by rwa [finrank_fintype_fun_eq_card])

lemma minimum_lip : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t u i, i < Fintype.card d → |A.minimum t i - A.minimum u i| ≤ C * |t - u| := by
  obtain ⟨C,hC,h⟩ := A.ht_lip
  refine ⟨C,hC,fun t u i hi => ?_⟩
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  refine ⟨minimum_le_add (fun x _ => h t u x) hi, ?_⟩
  rw [abs_sub_comm]
  exact minimum_le_add (fun x _ => h u t x) hi

lemma minimum_linear : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, 1 ≤ t → ∀ i < Fintype.card d, |A.minimum t i| ≤ C * t := by
  obtain ⟨C,hC,h⟩ := A.minimum_lip
  obtain ⟨D,hD⟩ := (Set.finite_range
    fun i : Fin (Fintype.card d) => |A.minimum 0 i.val|).bddAbove
  refine ⟨C + |D|, add_nonneg hC (abs_nonneg _), fun t ht i hi => ?_⟩
  have hi0 : |A.minimum 0 i| ≤ D := hD ⟨⟨i,hi⟩,rfl⟩
  rw [add_mul]
  specialize h t 0 i hi
  rw [sub_zero, abs_of_nonneg (zero_le_one.trans ht)] at h
  exact (by simpa only [sub_add_cancel] using abs_add_le (A.minimum t i - A.minimum 0 i) (A.minimum 0 i) :
    |A.minimum t i| ≤ |A.minimum t i - A.minimum 0 i| + |A.minimum 0 i|).trans (add_le_add h
    ((hi0.trans (le_abs_self D)).trans (le_mul_of_one_le_right (abs_nonneg _) ht)))

lemma Pulls.minimum_le_add {A : TestSystem S d} {B : TestSystem S e} {f}
    (h : A.Pulls B f) (hf : Function.Injective f) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ i < Fintype.card d,
      B.minimum t i ≤ A.minimum t i + C := by
  obtain ⟨C,hC⟩ := h.ht_le
  refine ⟨C,fun t ht i hi => B.minimum_le t ((A.lt_finrank t hi).trans_le ?_)⟩
  rw [(Submodule.equivMapOfInjective f hf _).finrank_eq]
  refine Submodule.finrank_mono (low_map_le fun x hx hle =>
    mem_low ((hC t ht x hx).trans (add_le_add hle le_rfl)))

variable (U : Submodule K (d → K))

/-- Coordinates for a subspace. -/
def incl : (Fin (finrank K U) → K) →ₗ[K] (d → K) :=
  U.subtype.comp (finBasis K U).equivFun.symm.toLinearMap

section
omit [MinkowskiLaws.{0,0}]

lemma incl_injective : Function.Injective (incl U) :=
  U.subtype_injective.comp (finBasis K U).equivFun.symm.injective

lemma range_incl : LinearMap.range (incl U) = U := by
  rw [incl, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

def restrict : TestSystem S (Fin (finrank K U)) :=
  A.comp (incl U) (incl_injective U)

lemma cost_restrict : (A.restrict U).cost ⊤ = A.cost U := by
  rw [restrict, cost_comp_top, range_incl]

lemma DefinedOver.restrict {A : TestSystem S d} {E} (h : A.DefinedOver E)
    (U : Submodule K (d → K)) : (A.restrict U).DefinedOver E := h.comp _ _

lemma pulls_incl : (A.restrict U).Pulls A (incl U) := A.pulls_comp _ _

lemma restrict_ht_le :
    ∃ C : ℝ, ∀ t x, x ≠ 0 → (A.restrict U).ht t x ≤ A.ht t (incl U x) + C := by
  obtain ⟨g,hg⟩ := (incl U).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (incl_injective U))
  have hgi (x) : g (incl U x) = x := LinearMap.congr_fun hg x
  obtain ⟨C,hC⟩ := A.ht_map_le (A.restrict U) g
    (fun _ y => incl U (g y) = y) (fun v => ⟨0,fun t y hy => by
      rw [exp_zero, one_mul]
      change (A.test v).mag t (incl U (g y)) ≤ _
      rw [hy]⟩)
  refine ⟨C,fun t x hx => ?_⟩
  specialize hC t (incl U x)
  rw [hgi] at hC
  exact hC rfl hx

lemma low_le_map_restrict :
    ∃ C : ℝ, ∀ t r, A.low t r ≤ U →
      A.low t r ≤ ((A.restrict U).low t (r + C)).map (incl U) := by
  obtain ⟨C,hC⟩ := A.restrict_ht_le U
  refine ⟨C, fun t r h => low_le fun x hx hle => ?_⟩
  have hxU := h (mem_low hle)
  rw [← range_incl U] at hxU
  obtain ⟨y,rfl⟩ := hxU
  have hy : y ≠ 0 := by rintro rfl; exact hx (map_zero _)
  exact ⟨y, mem_low ((hC t y hy).trans (add_le_add hle le_rfl)), rfl⟩

end

/-- Low subspace full iff thresholds passed. -/
lemma low_top {r} (h : ∀ i < Fintype.card d, A.minimum t i ≤ r) :
    A.low t r = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
  rw [finrank_fintype_fun_eq_card]
  by_contra! hc
  exact lt_irrefl _ ((A.minimum_le_iff t hc).mp (h _ hc))

lemma minimum_le_restrict :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ i < finrank K U,
      A.minimum t i ≤ (A.restrict U).minimum t i + C := by
  simpa only [Fintype.card_fin] using (A.pulls_incl U).minimum_le_add (incl_injective U)

lemma restrict_minimum_le :
    ∃ C : ℝ, ∀ t i, i < Fintype.card d → A.low t (A.minimum t i) ≤ U →
      (A.restrict U).minimum t i ≤ A.minimum t i + C := by
  obtain ⟨C,hC⟩ := A.low_le_map_restrict U
  refine ⟨C,fun t i hi h => (A.restrict U).minimum_le t ?_⟩
  exact (A.lt_finrank t hi).trans_le ((Submodule.finrank_mono (hC _ _ h)).trans
    (Submodule.finrank_map_le ..))

end TestSystem
end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end
