import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RepresentationTheory.Character
import Mathlib.Tactic.LinearCombination

/-!
# C2: Compositum 的置换特征标差

对每个子群 H，在 ℂ^G 中取对 H 左不变的函数空间 U_H。
右平移保持 U_H，其特征标为平凡表示从 H 诱导到 G 的特征标。
商空间 U_(H₁∩H₂)/(U_H₁+U_H₂) 给出需要的表示。
两个子空间的交为 U_(H₁∨H₂)；对不变量取群平均可知商中没有不变量。

修改说明：合并并重命名 MIT 核查项目中的有限群表示引理，
删除与数域和解析延拓无关的外部模块依赖。
原证明：ArtinLSeries.RestrictMapQTheory.characterEqZero_3 等。
源项目：Alpöge–Anonymous–Claude formalization；Andrew V. Sutherland 核查。
来源版本：91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14。
源仓库：https://github.com/AndrewVSutherland/alpoge-anon-claude
Copyright 2026 Levent Alpöge (original formal source).
Copyright 2026 Andrew V. Sutherland (readable edition).
SPDX-License-Identifier: Apache-2.0
-/

namespace Goldbach.Compositum

noncomputable section

open scoped Classical in
/-- 诱导特征标的显式有限和，与原证明的 subtypeToMonoidHom 定义相同。 -/
private def inducedCharacterFormula {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (f : H → ℂ) (g : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then f ⟨x⁻¹ * g * x, h⟩ else 0

variable {G : Type*} [Group G]

private def rightTranslation : Representation ℂ G (G → ℂ) where
  toFun x := LinearMap.funLeft ℂ ℂ (· * x)
  map_one' := LinearMap.ext fun f => funext fun g => by simp [LinearMap.funLeft_apply]
  map_mul' x y := LinearMap.ext fun f => funext fun g => by
    simp [LinearMap.funLeft_apply, mul_assoc]

private def leftInvariantFunctions (H : Subgroup G) : Submodule ℂ (G → ℂ) :=
  { carrier := {f | ∀ h ∈ H, ∀ g, f (h * g) = f g}, add_mem' := by
      intro a b ha hb h hh g
      simp only [Pi.add_apply]
      rw [ha h hh g, hb h hh g]
    zero_mem' := fun _ _ _ => rfl
    smul_mem' := by
      intro c f hf h hh g
      simp only [Pi.smul_apply]
      rw [hf h hh g] }

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

open Classical in
private def stableTrace (U : Submodule ℂ X) (f : X →ₗ[ℂ] X) : ℂ :=
  if h : ∀ x ∈ U, f x ∈ U then LinearMap.trace ℂ U (f.restrict h) else 0

variable {G : Type*} [Group G]

private theorem leftInvariantFunctions_antitone {H H' : Subgroup G} (h : H ≤ H') : leftInvariantFunctions H' ≤ leftInvariantFunctions H :=
  fun _f hf x hx g => hf x (h hx) g

private theorem leftInvariantFunctions_sup (H₁ H₂ : Subgroup G) :
    leftInvariantFunctions H₁ ⊓ leftInvariantFunctions H₂ = leftInvariantFunctions (H₁ ⊔ H₂) := by
  ext f
  rw [Submodule.mem_inf]
  constructor
  · rintro ⟨h₁, h₂⟩ h hh g
    let S : Subgroup G :=
      { carrier := {h | ∀ g, f (h * g) = f g}
        mul_mem' := fun {a b} ha hb g => by rw [mul_assoc, ha, hb]
        one_mem' := fun g => by rw [one_mul]
        inv_mem' := fun {a} ha g => by rw [← ha (a⁻¹ * g), mul_inv_cancel_left] }
    have hS : H₁ ⊔ H₂ ≤ S := sup_le (fun x hx => h₁ x hx) (fun x hx => h₂ x hx)
    exact hS hh g
  · intro hf
    exact ⟨leftInvariantFunctions_antitone le_sup_left hf, leftInvariantFunctions_antitone le_sup_right hf⟩

private theorem rightTranslation_mem_leftInvariantFunctions (H : Subgroup G) (g : G) : ∀ f ∈ leftInvariantFunctions H, rightTranslation g f ∈ leftInvariantFunctions H := by
  intro f hf h hh x
  show f (h * x * g) = f (x * g)
  rw [mul_assoc]
  exact hf h hh _

private theorem mem_leftInvariantFunctions_of_right_invariant (H : Subgroup G) {f : G → ℂ} (hf : ∀ x, rightTranslation x f = f) :
    f ∈ leftInvariantFunctions H := by
  intro h _ g
  have h1 : f (g * (g⁻¹ * h * g)) = f g := congrFun (hf _) g
  simpa [mul_assoc] using h1

private theorem mem_leftInvariantFunctions_iff {G : Type*} [Group G] (H : Subgroup G) (f : G → ℂ) :
    f ∈ leftInvariantFunctions H ↔ ∀ h ∈ H, ∀ y, f (h * y) = f y :=
  Iff.rfl

private theorem trace_funLeft {Y : Type*} [Fintype Y] [DecidableEq Y] (σ : Y → Y) :
    LinearMap.trace ℂ (Y → ℂ) (LinearMap.funLeft ℂ ℂ σ) = ∑ y, if σ y = y then 1 else 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ Y), Matrix.trace]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    LinearMap.funLeft_apply, Pi.single_apply]

private theorem trace_restrict_eq_trace_comp_projection {X : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (U : Submodule ℂ X) (f p : X →ₗ[ℂ] X) (hf : ∀ x ∈ U, f x ∈ U)
    (hp : ∀ x, p x ∈ U) (hpU : ∀ x ∈ U, p x = x) :
    LinearMap.trace ℂ U (f.restrict hf) = LinearMap.trace ℂ X (f ∘ₗ p) := by
  have h1 : f.restrict hf = p.codRestrict U hp ∘ₗ f ∘ₗ U.subtype :=
    LinearMap.ext fun x => Subtype.ext (by simp [hpU _ (hf x x.2)])
  have h2 : f ∘ₗ p = (f ∘ₗ U.subtype) ∘ₗ p.codRestrict U hp :=
    LinearMap.ext fun x => by simp
  rw [h1, h2, LinearMap.trace_comp_comm']

private theorem sum_subgroup_delta {G : Type*} [Group G] [DecidableEq G] (H : Subgroup G)
    [Fintype H] [DecidablePred (· ∈ H)] (c : G) :
    (∑ h : H, if (h : G) = c then (1 : ℂ) else 0) = if c ∈ H then 1 else 0 := by
  split_ifs with hc
  · rw [Finset.sum_eq_single ⟨c, hc⟩ (fun b _ hb => ite_eq_right fun e => hb (Subtype.ext e))
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · exact Finset.sum_eq_zero fun h _ => ite_eq_right fun (e : (h : G) = c) => hc (e ▸ h.2)


/-- 左不变子空间的右平移迹等于平凡特征标的诱导。 -/
private theorem stableTrace_rightTranslation {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (g : G) :
    stableTrace (leftInvariantFunctions H) (rightTranslation g) = inducedCharacterFormula H (fun _ => 1) g := by
  classical
  have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hR : ∀ (u : G → ℂ) y, rightTranslation g u y = u (y * g) := fun _ _ => rfl
  let p : (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
    (Nat.card H : ℂ)⁻¹ • ∑ h : H, LinearMap.funLeft ℂ ℂ (fun x => (h : G) * x)
  have hCardIdentity_167 : ∀ (u : G → ℂ) y, p u y = (Nat.card H : ℂ)⁻¹ * ∑ h : H, u (h * y) := by
    intro u y
    simp [p, LinearMap.funLeft_apply, LinearMap.sum_apply, Finset.sum_apply]
  have hf : ∀ u ∈ leftInvariantFunctions H, rightTranslation g u ∈ leftInvariantFunctions H := by
    intro u hu
    rw [mem_leftInvariantFunctions_iff] at hu ⊢
    intro h hh y
    rw [hR, hR, mul_assoc]
    exact hu h hh _
  have hp : ∀ u, p u ∈ leftInvariantFunctions H := by
    intro u
    rw [mem_leftInvariantFunctions_iff]
    intro h' hh' y
    rw [hCardIdentity_167, hCardIdentity_167]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight (⟨h', hh'⟩ : H)) _ _ fun h => by simp [mul_assoc]
  have hpU : ∀ u ∈ leftInvariantFunctions H, p u = u := by
    intro u hu
    rw [mem_leftInvariantFunctions_iff] at hu
    funext y
    rw [hCardIdentity_167, Finset.sum_congr rfl fun (h : H) _ => hu h h.2 y, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card, inv_mul_cancel_left₀ hH]
  have hcomp : rightTranslation g ∘ₗ p =
      (Nat.card H : ℂ)⁻¹ • ∑ h : H, LinearMap.funLeft ℂ ℂ (fun x => (h : G) * (x * g)) := by
    refine LinearMap.ext fun u => funext fun y => ?_
    rw [LinearMap.comp_apply, hR, hCardIdentity_167]
    simp [LinearMap.funLeft_apply, LinearMap.sum_apply, Finset.sum_apply]
  unfold stableTrace
  rw [dite_eq_left hf, trace_restrict_eq_trace_comp_projection _ _ p hf hp hpU, hcomp, map_smul, map_sum, smul_eq_mul,
    inducedCharacterFormula]
  congr 1
  simp_rw [trace_funLeft]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun x => ?_
  have hc : ∀ h : H, ((h : G) * (x * g) = x) ↔ ((h : G) = x * (x * g)⁻¹) :=
    fun h => eq_mul_inv_iff_mul_eq.symm
  have hxc : x * (x * g)⁻¹ = (x * g * x⁻¹)⁻¹ := by simp [mul_inv_rev, mul_assoc]
  simp_rw [hc, sum_subgroup_delta, hxc, H.inv_mem_iff]
  simp

private theorem trace_add_restrict_quotient {X : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (f : X →ₗ[ℂ] X) (U : Submodule ℂ X) (hU : ∀ x ∈ U, f x ∈ U) :
    LinearMap.trace ℂ X f =
      LinearMap.trace ℂ U (f.restrict hU) + LinearMap.trace ℂ (X ⧸ U) (U.mapQ U f hU) := by
  classical
  let rootsInProof_2 := Module.Free.chooseBasis ℂ U
  let bQ := Module.Free.chooseBasis ℂ (X ⧸ U)
  let b := rootsInProof_2.sumQuot bQ
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ rootsInProof_2,
    LinearMap.trace_eq_matrix_trace ℂ bQ]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : f (rootsInProof_2 i : X) ∈ U := hU _ (rootsInProof_2 i).2
    simp only [LinearMap.toMatrix_apply, b, Module.Basis.sumQuot_inl]
    rw [Module.Basis.sumQuot_repr_inl_of_mem _ _ _ hi]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [LinearMap.toMatrix_apply, b, Module.Basis.sumQuot_repr_inr]
    rw [← Module.Basis.sumQuot_inr rootsInProof_2 bQ j, Submodule.mapQ_apply]
    rfl

namespace StableTraceAux

private theorem trace_eq_of_intertwiner {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
    (e : M ≃ₗ[ℂ] N) (g : M →ₗ[ℂ] M) (h : N →ₗ[ℂ] N) (he : ∀ x, e (g x) = h (e x)) :
    LinearMap.trace ℂ M g = LinearMap.trace ℂ N h := by
  have hc : h = e.conj g := by
    ext y
    rw [LinearEquiv.conj_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [he, LinearEquiv.apply_symm_apply]
  rw [hc, LinearMap.trace_conj']

private theorem stableTrace_eq_trace_restrict {X : Type*} [AddCommGroup X] [Module ℂ X] (f : X →ₗ[ℂ] X)
    (U : Submodule ℂ X) (hU : ∀ x ∈ U, f x ∈ U) :
    stableTrace U f = LinearMap.trace ℂ U (f.restrict hU) := by
  unfold stableTrace
  rw [dite_eq_left hU]

end StableTraceAux

open StableTraceAux in
private theorem stableTrace_sup_add_inf {X : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (f : X →ₗ[ℂ] X) (U V : Submodule ℂ X) (hU : ∀ x ∈ U, f x ∈ U) (hV : ∀ x ∈ V, f x ∈ V) :
    stableTrace (U ⊔ V) f + stableTrace (U ⊓ V) f = stableTrace U f + stableTrace V f := by
  rw [sup_comm U V, inf_comm U V]
  have hW : ∀ x ∈ V ⊔ U, f x ∈ V ⊔ U := by
    intro x hx
    obtain ⟨v, hvImpl, u, hu, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (hV v hvImpl) (hU u hu)
  have hI : ∀ x ∈ V ⊓ U, f x ∈ V ⊓ U := fun x hx =>
    Submodule.mem_inf.2 ⟨hV x (Submodule.mem_inf.1 hx).1, hU x (Submodule.mem_inf.1 hx).2⟩
  have hU₁ : ∀ x ∈ Submodule.comap (V ⊔ U).subtype U,
      f.restrict hW x ∈ Submodule.comap (V ⊔ U).subtype U := fun x hx => hU x.1 hx
  have hJImpl : ∀ x ∈ Submodule.comap V.subtype V ⊓ Submodule.comap V.subtype U,
      f.restrict hV x ∈ Submodule.comap V.subtype V ⊓ Submodule.comap V.subtype U :=
    fun x hx => Submodule.mem_inf.2
      ⟨hV x.1 (Submodule.mem_inf.1 hx).1, hU x.1 (Submodule.mem_inf.1 hx).2⟩
  have q1Impl := trace_add_restrict_quotient (f.restrict hW) _ hU₁
  have q2Impl := trace_add_restrict_quotient (f.restrict hV) _ hJImpl
  have t1 := trace_eq_of_intertwiner (Submodule.comapSubtypeEquivOfLe (le_sup_right : U ≤ V ⊔ U))
    ((f.restrict hW).restrict hU₁) (f.restrict hU) (fun x => Subtype.ext rfl)
  have t2 := trace_eq_of_intertwiner
    ((LinearEquiv.ofEq (Submodule.comap V.subtype V ⊓ Submodule.comap V.subtype U)
      (Submodule.comap V.subtype (V ⊓ U)) (Submodule.comap_inf V U V.subtype).symm).trans
      (Submodule.comapSubtypeEquivOfLe (inf_le_left : V ⊓ U ≤ V)))
    ((f.restrict hV).restrict hJImpl) (f.restrict hI) (fun x => Subtype.ext rfl)
  have t3Impl := trace_eq_of_intertwiner (LinearMap.quotientInfEquivSupQuotient V U)
    ((Submodule.comap V.subtype V ⊓ Submodule.comap V.subtype U).mapQ _ (f.restrict hV) hJImpl)
    ((Submodule.comap (V ⊔ U).subtype U).mapQ _ (f.restrict hW) hU₁) (by
      intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rfl)
  rw [stableTrace_eq_trace_restrict f _ hW, stableTrace_eq_trace_restrict f _ hI, stableTrace_eq_trace_restrict f _ hU, stableTrace_eq_trace_restrict f _ hV]
  linear_combination q1Impl - q2Impl + t1 - t2 - t3Impl

namespace QuotientRepAux

private def restrictRepresentation {G X : Type*} [Group G] [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ G X)
    (Y : Submodule ℂ X) (hY : ∀ g, ∀ x ∈ Y, ρ g x ∈ Y) : Representation ℂ G Y where
  toFun g := (ρ g).restrict (hY g)
  map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_mul' g h := LinearMap.ext fun x => Subtype.ext (by simp)

private def quotientRepresentation {G Y : Type*} [Group G] [AddCommGroup Y] [Module ℂ Y] (σ : Representation ℂ G Y)
    (U : Submodule ℂ Y) (hU : ∀ g, U ≤ U.comap (σ g)) : Representation ℂ G (Y ⧸ U) where
  toFun g := U.mapQ U (σ g) (hU g)
  map_one' := Submodule.linearMap_qext _ (LinearMap.ext fun x => by simp)
  map_mul' g h := Submodule.linearMap_qext _ (LinearMap.ext fun x => by
    simp)

end QuotientRepAux

open QuotientRepAux

/-- 稳定子空间上的商表示：迹相减，不变量由群平均提升。 -/
private theorem quotient_character_and_invariants {G : Type*} [Group G] [Fintype G] {X : Type} [AddCommGroup X]
    [Module ℂ X] [FiniteDimensional ℂ X] (ρ : Representation ℂ G X) (U Y : Submodule ℂ X)
    (hUY : U ≤ Y) (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) (hY : ∀ g, ∀ x ∈ Y, ρ g x ∈ Y)
    (hinv : ∀ y ∈ Y, (∀ g, ρ g y = y) → y ∈ U) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ' : Representation ℂ G W),
      (∀ g, ρ'.character g = stableTrace Y (ρ g) - stableTrace U (ρ g)) ∧
        Module.finrank ℂ ρ'.invariants = 0 := by
  classical
  set σ := restrictRepresentation ρ Y hY with hσ
  set U' : Submodule ℂ Y := U.comap Y.subtype with hU'
  have hLocEqU : ∀ g, U' ≤ U'.comap (σ g) := fun g x hx => hU g x.1 hx
  refine ⟨Y ⧸ U', inferInstance, inferInstance, inferInstance, quotientRepresentation σ U' hLocEqU, fun g => ?_, ?_⟩
  ·
    have htrImpl := trace_add_restrict_quotient (σ g) U' (hLocEqU g)
    have hLinearMapIdentity_13 : LinearMap.trace ℂ U ((ρ g).restrict (hU g)) =
        LinearMap.trace ℂ U' ((σ g).restrict (hLocEqU g)) := by
      rw [← LinearMap.trace_conj' ((σ g).restrict (hLocEqU g)) (Submodule.comapSubtypeEquivOfLe hUY)]
      congr 1
    rw [stableTrace, dite_eq_left (hY g), stableTrace, dite_eq_left (hU g), hLinearMapIdentity_13]
    have hLinearMapIdentity_6 : LinearMap.trace ℂ Y ((ρ g).restrict (hY g)) = LinearMap.trace ℂ Y (σ g) := rfl
    rw [hLinearMapIdentity_6, htrImpl]
    simp only [Representation.character]
    ring_nf
    rfl
  ·
    rw [Submodule.finrank_eq_zero, eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    have hw' : ∀ g, quotientRepresentation σ U' hLocEqU g w = w := ((quotientRepresentation σ U' hLocEqU).mem_invariants w).1 hw
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective U' w
    have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    set v : X := (Fintype.card G : ℂ)⁻¹ • ∑ g, ρ g (y : X) with hvImpl
    have hSmulMemIdentity : v ∈ Y := Y.smul_mem _ (Y.sum_mem fun g _ => hY g _ y.2)
    have hPowEqMapInv : ∀ h, ρ h v = v := fun h => by
      rw [hvImpl, map_smul, map_sum]
      congr 1
      simp only [← mul_apply_eq_comp, ← map_mul]
      exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g (y : X))
    have hvU : v ∈ U := hinv v hSmulMemIdentity hPowEqMapInv
    have hv0Impl : (Submodule.Quotient.mk (⟨v, hSmulMemIdentity⟩ : Y) : Y ⧸ U') = 0 :=
      (Submodule.Quotient.mk_eq_zero U').2 hvU
    have hLogHeightEqBy_13 : (⟨v, hSmulMemIdentity⟩ : Y) = (Fintype.card G : ℂ)⁻¹ • ∑ g, σ g y := by
      apply Subtype.ext
      simp [hvImpl, σ, restrictRepresentation]
    have hmkImpl : ∀ g, (Submodule.Quotient.mk (σ g y) : Y ⧸ U') = Submodule.Quotient.mk y :=
      fun g => hw' g
    rw [hLogHeightEqBy_13, ← Submodule.mkQ_apply, map_smul, map_sum] at hv0Impl
    simp only [Submodule.mkQ_apply, hmkImpl, Finset.sum_const, Finset.card_univ] at hv0Impl
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul] at hv0Impl
    exact hv0Impl

/-- C2：两个子群对应的置换特征标差是真表示的特征标，且没有不变量。 -/
private theorem compositumCharacterDifferenceAux {G : Type} [Group G] [Fintype G] (H₁ H₂ : Subgroup G) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ : Representation ℂ G W),
      (∀ g, ρ.character g = (inducedCharacterFormula (H₁ ⊓ H₂) (fun _ => 1) g + inducedCharacterFormula (H₁ ⊔ H₂) (fun _ => 1) g) -
        (inducedCharacterFormula H₁ (fun _ => 1) g + inducedCharacterFormula H₂ (fun _ => 1) g)) ∧
        Module.finrank ℂ ρ.invariants = 0 := by
  have hU : leftInvariantFunctions H₁ ⊔ leftInvariantFunctions H₂ ≤ leftInvariantFunctions (H₁ ⊓ H₂) :=
    sup_le (leftInvariantFunctions_antitone inf_le_left) (leftInvariantFunctions_antitone inf_le_right)
  have hm : ∀ g, ∀ x ∈ leftInvariantFunctions H₁ ⊔ leftInvariantFunctions H₂, rightTranslation g x ∈ leftInvariantFunctions H₁ ⊔ leftInvariantFunctions H₂ := by
    intro g x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (rightTranslation_mem_leftInvariantFunctions H₁ g a ha) (rightTranslation_mem_leftInvariantFunctions H₂ g b hb)
  obtain ⟨W, i1Impl, i2Impl, i3Impl, ρ, hχ, h0⟩ := quotient_character_and_invariants (rightTranslation (G := G))
    (leftInvariantFunctions H₁ ⊔ leftInvariantFunctions H₂) (leftInvariantFunctions (H₁ ⊓ H₂)) hU hm (fun g => rightTranslation_mem_leftInvariantFunctions _ g)
    (fun y _ hy => Submodule.mem_sup_left (mem_leftInvariantFunctions_of_right_invariant H₁ hy))
  refine ⟨W, i1Impl, i2Impl, i3Impl, ρ, fun g => ?_, h0⟩
  have hs := stableTrace_sup_add_inf (rightTranslation g) (leftInvariantFunctions H₁) (leftInvariantFunctions H₂) (rightTranslation_mem_leftInvariantFunctions H₁ g)
    (rightTranslation_mem_leftInvariantFunctions H₂ g)
  rw [leftInvariantFunctions_sup, stableTrace_rightTranslation, stableTrace_rightTranslation, stableTrace_rightTranslation] at hs
  rw [hχ g, stableTrace_rightTranslation]
  linear_combination (-1 : ℂ) * hs

/-- C2 的封闭接口：陈述只使用 Mathlib 中的对象和一个局部有限和。 -/
theorem compositumCharacterDifference {G : Type} [Group G] [Fintype G] (H₁ H₂ : Subgroup G) :
    (by
      classical
      exact
        let χ (H : Subgroup G) (f : H → ℂ) (g : G) : ℂ :=
          (Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then f ⟨x⁻¹ * g * x, h⟩ else 0
        ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
          (ρ : Representation ℂ G W),
          (∀ g, ρ.character g =
            (χ (H₁ ⊓ H₂) (fun _ => 1) g + χ (H₁ ⊔ H₂) (fun _ => 1) g) -
            (χ H₁ (fun _ => 1) g + χ H₂ (fun _ => 1) g)) ∧
          Module.finrank ℂ ρ.invariants = 0) :=
  compositumCharacterDifferenceAux H₁ H₂

end

end Goldbach.Compositum

open scoped BigOperators in
theorem Conjectures.Goldbach.AlreadZetaCompositumC2 : (by
  classical
  exact
    ∀ {G : Type} [Group G] [Fintype G] (H₁ H₂ : Subgroup G),
      let π : Subgroup G → G → ℂ := fun H g =>
        (Nat.card H : ℂ)⁻¹ * Finset.sum (Finset.univ : Finset G) (fun x => if x⁻¹ * g * x ∈ H then (1 : ℂ) else 0)
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
        (ρ : Representation ℂ G W),
        (∀ g, ρ.character g =
          (π (H₁ ⊓ H₂) g + π (H₁ ⊔ H₂) g) - (π H₁ g + π H₂ g)) ∧
        Module.finrank ℂ ρ.invariants = 0) :=
  @Goldbach.Compositum.compositumCharacterDifference
