import Conjectures.Cuts.Refute5023cbbf53653f336df83ccd.SawinPart3C

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Accepted proof by LRC07, receipt https://lefttosolve.com/r/15043.
Original source: lefttosolve2/open-math-agents, commit 8afb54f7fbd1707e55a938c10322e1ec0c97665f,
proofs/Erdos90.erdos_90.variants.sawin_explicit.lean.
Original SHA256: d4f3eb597ad278e7d8af07e022bf1c93f84b1cce8c3c16d922fbe7af57eeac36.
Mathematical source: Will Sawin, An explicit lower bound for the unit distance problem
(arXiv:2605.20579). Detailed upstream credits remain in the following source.
Local modifications: retargeted to prover release 4.36 with Mathlib-only compatibility types.
See LICENSE and NOTICE for the upstream third-party notices.
-/


section
/-! Construct the field of one square root in an algebraic closure.
The degree may be one. Stability of the square class implies normality. -/
namespace SawinTower
open NumberField Module Polynomial SawinGS
open scoped NumberField IntermediateField
variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
  [IsGalois E F]

theorem root_normal {A : Type} [Field A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Normal E A] (y : F) (b : Gal(F/E) → F) (sq : ∀ σ : Gal(F/E), σ y = (b σ)^2 * y)
    (z : A) (hz : z^2 = algebraMap F A y) : Normal E F⟮z⟯ := by
  apply IntermediateField.restrictScalars_normal.mp
  apply IntermediateField.normal_iff_forall_map_le'.mpr
  intro σ
  rintro _ ⟨x,hx,rfl⟩
  change σ x ∈ F⟮z⟯
  change x ∈ F⟮z⟯ at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem t ht =>
    rw [Set.mem_singleton_iff.mp ht]
    let w := algebraMap F A (b (σ.restrictNormal F)) * z
    have e : (σ z)^2 = w^2 := by
      unfold w
      rw [← map_pow,hz,← AlgEquiv.restrictNormal_commutes σ F,sq,map_mul,map_pow,mul_pow,hz]
    have hw : w ∈ F⟮z⟯ :=
      mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self F z)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
    · rwa [h]
    rw [h]
    exact neg_mem hw
  | algebraMap t =>
    rw [← AlgEquiv.restrictNormal_commutes σ F]
    exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx

theorem root_pgroup [IsGalois E L] (pg : IsPGroup 2 Gal(F/E))
    (deg : finrank F L ≤ 2) : IsPGroup 2 Gal(L/E) := by
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp pg
  rw [IsGalois.card_aut_eq_finrank] at hn
  apply IsPGroup.iff_card.mpr
  rw [IsGalois.card_aut_eq_finrank,← Module.finrank_mul_finrank E F L,hn]
  have hp : 0 < finrank F L := finrank_pos
  rcases (show finrank F L = 1 ∨ finrank F L = 2 by omega) with h|h
  · exact ⟨n,by rw [h,mul_one]⟩
  exact ⟨n+1,by rw [pow_succ,h]⟩

theorem root_different (e : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (f : differentIdeal (𝓞 F) (𝓞 L) = ⊤) : differentIdeal (𝓞 E) (𝓞 L) = ⊤ := by
  let : IsScalarTower (𝓞 E) (𝓞 F) (𝓞 L) := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply E F L (x:E))
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 E) (𝓞 F) (𝓞 L),e,f,Ideal.map_top,Ideal.top_mul]

def RootSupply : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    ∀ V : Submodule K (Gal(F/E) × Gal(F/E) → K), V ≤ twoCycles Gal(F/E) →
    hOne Gal(F/E) + 2 < finrank K (V.map (boundary Gal(F/E)).range.mkQ) →
    ∃ c ∈ V, c ∉ (boundary Gal(F/E)).range ∧
    ∃ (y : F) (b : Gal(F/E) → F), y ≠ 0 ∧ GoodRoot y ∧
      (∀ σ : Gal(F/E), σ y = (b σ)^2 * y) ∧
      ∀ σ τ : Gal(F/E), b σ * σ (b τ) = paritySign F (c (σ,τ)) * b (σ*τ)

set_option maxHeartbeats 1500000 in
theorem single_of_root (supply : RootSupply) : SingleLift := by
  intro E F _ _ _ _ _ _ _ _ base pg ur V sub big
  obtain ⟨c,hc,ne,y,b,nz,good,sq,cob⟩ := supply E F base pg ur V sub big
  let A := AlgebraicClosure F
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F A y) (by decide : 0 < 2)
  let L := F⟮z⟯
  have hi := Algebra.IsIntegral.isIntegral (R:=F) z
  let : FiniteDimensional F L := (IntermediateField.adjoin.powerBasis hi).finite
  let : NumberField L := NumberField.of_module_finite F L
  let : Normal E L := root_normal y b sq z hz
  let : IsGalois E L := IsGalois.mk
  let : IsGalois F L := IsGalois.tower_top_of_isGalois E F L
  let w := (IntermediateField.adjoin.powerBasis hi).gen
  have hw : w^2 = algebraMap F L y := by
    apply Subtype.ext
    exact hz
  have gen : Algebra.adjoin F {w} = ⊤ := (IntermediateField.adjoin.powerBasis hi).adjoin_gen_eq_top
  let : IsTotallyReal L := root_real good w hw gen
  have deg : finrank F L ≤ 2 := by
    let f : F[X] := X^2 - C y
    have van : aeval z f = 0 := by simp [f,hz]
    have mon : f.Monic := monic_X_pow_sub_C _ (by decide)
    rw [show finrank F L = _ from IntermediateField.adjoin.finrank hi]
    exact (natDegree_le_of_dvd (minpoly.dvd F z van) mon.ne_zero).trans
      (le_of_eq (natDegree_X_pow_sub_C (n := 2) _))
  exact ⟨c,hc,ne,L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,root_pgroup pg deg,root_different ur (root_unramified good w hw gen),
    kill_by_square_root c b y nz sq cob w hw⟩

theorem from_root (supply : RootSupply) :
    Erdos90.SawinExplicitStatement :=
  from_inflation (inflation_of_single (single_of_root supply))

end SawinTower
end

section
/-! A new square root from the ground field supplies a character that
cannot descend. In this branch the rank of H¹ increases. -/
noncomputable section
namespace SawinGS
open Module LinearMap
variable {G J U : Type} [Group G] [Group J] [Group U] (π : J →* G) (ρ : U →* J)

def pullChar : characters G →ₗ[K] characters J where
  toFun b := ⟨fun x => b.val (π x),fun g h => by dsimp only; rw [map_mul]; exact b.property _ _⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem pullChar_inj (sur : Function.Surjective π) : Function.Injective (pullChar π) := by
  intro b c h
  apply Subtype.ext
  ext x
  obtain ⟨y,rfl⟩ := sur x
  exact congrFun (congrArg Subtype.val h) y

theorem one_mono [Finite G] [Finite J] (sur : Function.Surjective π) :
    hOne G ≤ hOne J := finrank_le_finrank_of_injective (pullChar_inj π sur)

theorem inflation_mono [Finite J] [Finite U] : inflationRank (π.comp ρ) ≤ inflationRank π := by
  let f := (boundary U).range.mkQ.comp (pull ρ)
  have h : inflated (π.comp ρ) = (inflated π).map (pull ρ) := by
    rw [inflated,inflated,← Submodule.map_comp]
    rfl
  have le : inflated π ⊓ (boundary J).range ≤ inflated π ⊓ f.ker := by
    rintro x ⟨hx,bx⟩
    exact ⟨hx,(Submodule.Quotient.mk_eq_zero _).mpr (pull_boundary ρ x bx)⟩
  have d := Submodule.finrank_mono le
  have a := map_dim f (inflated π)
  have b := map_dim (boundary J).range.mkQ (inflated π)
  rw [Submodule.ker_mkQ] at b
  unfold inflationRank
  rw [h,← Submodule.map_comp]
  change finrank K ((inflated π).map f) ≤ _
  omega
end SawinGS

namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField
variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
  [IsGalois E F] [IsGalois E L]

theorem new_character (x : E) (missing : ∀ t : F, t^2 ≠ algebraMap E F x)
    (z : L) (hz : z^2 = algebraMap F L (algebraMap E F x)) :
    hOne Gal(F/E) < hOne Gal(L/E) := by
  let π := AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)
  have sur : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective L
  have nz : z ≠ 0 := by
    intro he
    apply missing 0
    apply (algebraMap F L).injective
    rw [map_pow,map_zero,← hz,he]
  rw [← IsScalarTower.algebraMap_apply] at hz
  have e (σ : Gal(L/E)) : ∃ t : K, σ z = paritySign L t * z := by
    apply sign_exists
    rw [← map_pow,hz,σ.commutes]
  choose a ha using e
  have ch : a ∈ characters Gal(L/E) := by
    intro σ τ
    have eq : paritySign L (a (σ*τ)) = paritySign L (a σ) * paritySign L (a τ) * paritySign L 0 := by
      apply mul_right_cancel₀ nz
      rw [← ha,AlgEquiv.mul_apply,ha τ,map_mul,
        show σ (paritySign L (a τ)) = _ from sign_map σ.toRingEquiv.toRingHom (a τ),ha σ,
        show paritySign L 0 = (1:L) by simp [paritySign]]
      ring
    have h := sign_equation _ _ _ _ eq
    linear_combination -h
  have proper : (LinearMap.range (pullChar π)) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro top
    obtain ⟨b,hb⟩ := (show (⟨a,ch⟩ : characters Gal(L/E)) ∈ LinearMap.range (pullChar π) by rw [top]; trivial)
    let : IsGalois F L := IsGalois.tower_top_of_isGalois E F L
    have hfix : ∀ τ : Gal(L/F), τ z = z := by
      intro τ
      have eπ : π (τ.restrictScalars E) = 1 := (restrict_iff (F:=F) _).mpr (fun y => τ.commutes y)
      have v : b.val (π (τ.restrictScalars E)) = a (τ.restrictScalars E) :=
        congrFun (congrArg Subtype.val hb) _
      have h0 := b.property 1 1
      rw [one_mul] at h0
      rw [eπ,show b.val 1 = 0 by linear_combination -h0] at v
      change (τ.restrictScalars E) z = z
      rw [ha,← v]; simp [paritySign]
    obtain ⟨t,ht⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=F) z).mpr hfix
    apply missing t
    apply (algebraMap F L).injective
    rw [map_pow,ht,hz,IsScalarTower.algebraMap_apply E F L]
  have dim := Submodule.finrank_lt_finrank_of_lt proper
  rw [finrank_top, LinearMap.finrank_range_of_inj (pullChar_inj π sur)] at dim
  exact dim

end SawinTower

end
end

section
/-! Minimize the excess of inflation rank over character rank. A new
ground-field quadratic character also strictly improves this invariant. -/
namespace SawinTower
open NumberField Module Polynomial SawinGS
open scoped NumberField IntermediateField

def OneImprovement : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    ∀ V : Submodule K (Gal(F/E) × Gal(F/E) → K), V ≤ twoCycles Gal(F/E) →
    hOne Gal(F/E) + 2 < finrank K (V.map (boundary Gal(F/E)).range.mkQ) →
    ∃ c ∈ V,
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra E L) (_ : Algebra F L) (_ : IsScalarTower E F L) (_ : IsGalois E L),
      IsPGroup 2 Gal(L/E) ∧ differentIdeal (𝓞 E) (𝓞 L) = ⊤ ∧
      (hOne Gal(F/E) < hOne Gal(L/E) ∨
      c ∉ (boundary Gal(F/E)).range ∧ pull (AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)) c ∈ (boundary Gal(L/E)).range)

theorem inflation_of_improvement (step : OneImprovement) : InflationBound := by
  intro E F _ _ _ _ _ _ _ _ base pg ur
  let attainable : ℕ → Prop := fun n =>
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra E L) (_ : Algebra F L) (_ : IsScalarTower E F L) (_ : IsGalois E L),
      IsPGroup 2 Gal(L/E) ∧ differentIdeal (𝓞 E) (𝓞 L) = ⊤ ∧
      inflationRank (AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)) - hOne Gal(L/E) = n
  classical
  have ex : ∃ n, attainable n := ⟨_,F,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,pg,ur,rfl⟩
  obtain ⟨L,fL,nL,rL,aL,bL,tL,gL,pL,uL,rank⟩ := Nat.find_spec ex
  refine ⟨L,fL,nL,rL,aL,bL,tL,gL,pL,uL,?_⟩
  let π := AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)
  by_contra! h
  obtain ⟨c,hc,U,fU,nU,rU,aU,bU,tU,gU,pU,uU,kill⟩ :=
    step E L base pL uL (inflated π) (inflated_cycles π) h
  let ρ := AlgEquiv.restrictNormalHom L (F:=E) (K₁:=U)
  let : Algebra F U := ((algebraMap L U).comp (algebraMap F L)).toAlgebra
  let : IsScalarTower F L U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower E F U := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply E L U, IsScalarTower.algebraMap_apply E F L]
    rfl
  have eq : AlgEquiv.restrictNormalHom F (F:=E) (K₁:=U) = π.comp ρ := by
    ext σ x
    apply (algebraMap F U).injective
    refine (AlgEquiv.restrictNormal_commutes σ F x).trans ?_
    rw [IsScalarTower.algebraMap_apply F L U,IsScalarTower.algebraMap_apply F L U]
    exact ((congrArg (algebraMap L U) (AlgEquiv.restrictNormal_commutes (ρ σ) F x)).trans
      (AlgEquiv.restrictNormal_commutes σ L (algebraMap F L x))).symm
  have m : attainable (inflationRank (π.comp ρ) - hOne Gal(U/E)) :=
    ⟨U,fU,nU,rU,aU,inferInstance,inferInstance,gU,pU,uU,by rw [eq]⟩
  have d := Nat.find_min' ex m
  change inflationRank π - hOne Gal(L/E) = _ at rank
  change hOne Gal(L/E) + 2 < inflationRank π at h
  rcases kill with more|⟨ne,eq0⟩
  · have := inflation_mono π ρ
    omega
  have := strict_drop π ρ c hc ne eq0
  have := one_mono ρ (AlgEquiv.restrictNormalHom_surjective U)
  omega

def SaturatedRoots : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    (∀ x : E, GoodRoot (algebraMap E F x) → ∃ t : F, t^2 = algebraMap E F x) →
    ∀ V : Submodule K (Gal(F/E) × Gal(F/E) → K), V ≤ twoCycles Gal(F/E) →
    hOne Gal(F/E) + 2 < finrank K (V.map (boundary Gal(F/E)).range.mkQ) →
    ∃ c ∈ V, c ∉ (boundary Gal(F/E)).range ∧
    ∃ (y : F) (b : Gal(F/E) → F), y ≠ 0 ∧ GoodRoot y ∧
      (∀ σ : Gal(F/E), σ y = (b σ)^2 * y) ∧
      ∀ σ τ : Gal(F/E), b σ * σ (b τ) = paritySign F (c (σ,τ)) * b (σ*τ)

set_option maxHeartbeats 1500000 in
theorem root_extension {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [IsTotallyReal F] [Algebra E F] [IsGalois E F] (pg : IsPGroup 2 Gal(F/E))
    (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (y : F) (b : Gal(F/E) → F) (good : GoodRoot y) (sq : ∀ σ : Gal(F/E), σ y = (b σ)^2 * y) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra E L) (_ : Algebra F L) (_ : IsScalarTower E F L) (_ : IsGalois E L),
      IsPGroup 2 Gal(L/E) ∧ differentIdeal (𝓞 E) (𝓞 L) = ⊤ ∧ ∃ w : L, w^2 = algebraMap F L y := by
  let A := AlgebraicClosure F
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F A y) (by decide : 0 < 2)
  let L := F⟮z⟯
  have hi := Algebra.IsIntegral.isIntegral (R:=F) z
  let : FiniteDimensional F L := (IntermediateField.adjoin.powerBasis hi).finite
  let : NumberField L := NumberField.of_module_finite F L
  let : Normal E L := root_normal y b sq z hz
  let : IsGalois E L := IsGalois.mk
  let : IsGalois F L := IsGalois.tower_top_of_isGalois E F L
  let w := (IntermediateField.adjoin.powerBasis hi).gen
  have hw : w^2 = algebraMap F L y := by
    apply Subtype.ext
    exact hz
  have gen : Algebra.adjoin F {w} = ⊤ := (IntermediateField.adjoin.powerBasis hi).adjoin_gen_eq_top
  let : IsTotallyReal L := root_real good w hw gen
  have deg : finrank F L ≤ 2 := by
    let f : F[X] := X^2 - C y
    have van : aeval z f = 0 := by simp [f,hz]
    have mon : f.Monic := monic_X_pow_sub_C _ (by decide)
    rw [show finrank F L = _ from IntermediateField.adjoin.finrank hi]
    exact (natDegree_le_of_dvd (minpoly.dvd F z van) mon.ne_zero).trans
      (le_of_eq (natDegree_X_pow_sub_C (n := 2) _))
  exact ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,root_pgroup pg deg,root_different ur (root_unramified good w hw gen),
    w,hw⟩

theorem improve_of_saturated (supply : SaturatedRoots) : OneImprovement := by
  intro E F _ _ _ _ _ _ _ _ base pg ur V sub big
  by_cases full : ∀ x : E, GoodRoot (algebraMap E F x) → ∃ t : F, t^2 = algebraMap E F x
  · obtain ⟨c,hc,ne,y,b,nz,good,sq,cob⟩ := supply E F base pg ur full V sub big
    obtain ⟨L,fL,nL,rL,aL,bL,tL,gL,pL,uL,w,hw⟩ := root_extension pg ur y b good sq
    exact ⟨c,hc,L,fL,nL,rL,aL,bL,tL,gL,pL,uL,Or.inr ⟨ne,kill_by_square_root c b y nz sq cob w hw⟩⟩
  push Not at full
  obtain ⟨x,good,missing⟩ := full
  obtain ⟨L,fL,nL,rL,aL,bL,tL,gL,pL,uL,w,hw⟩ :=
    root_extension pg ur (algebraMap E F x) (fun _ => 1) good (by intro σ; simp [σ.commutes])
  exact ⟨0,V.zero_mem,L,fL,nL,rL,aL,bL,tL,gL,pL,uL,Or.inl (new_character x missing w hw)⟩

theorem from_saturated (supply : SaturatedRoots) :
    Erdos90.SawinExplicitStatement :=
  from_inflation (inflation_of_improvement (improve_of_saturated supply))

end SawinTower
end

section
/-! The Brauer obstruction and the square-class counting obstruction
are separate. Only the first one mentions group cocycles. -/
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField

/-- The required special case of injectivity of localization in the Brauer group.
A sign cocycle on an everywhere unramified extension of totally real fields
has a multiplicative primitive. This comes from the given hypothesis. -/
def SignSplitting : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    ∀ c ∈ twoCycles Gal(F/E), ∃ b : Gal(F/E) → Fˣ,
      ∀ σ τ : Gal(F/E), (b σ : F) * σ (b τ : F) = paritySign F (c (σ,τ)) * (b (σ*τ) : F)

/-- Pigeonhole form of the arithmetic defect estimate. Only square classes,
the trace/discriminant condition, and real signs occur in this statement. -/
def DefectCount : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    (∀ x : E, GoodRoot (algebraMap E F x) → ∃ t : F, t^2 = algebraMap E F x) →
    ∀ (I : Type) [Finite I] (y : I → F), (∀ i, y i ≠ 0) →
    (∀ i (σ : Gal(F/E)), ∃ b : F, σ (y i) = b^2*y i) →
    2^(hOne Gal(F/E)+2) < Nat.card I →
    ∃ i j : I, i ≠ j ∧ ∃ a : E, a ≠ 0 ∧ GoodRoot (algebraMap E F a * (y i * y j))

variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

theorem sign_square (x : K) : (paritySign F x)^2 = 1 := by
  unfold paritySign
  split <;> simp

theorem sign_sub (x y : K) : paritySign F (x-y) = paritySign F x * paritySign F y := by
  have cases2 : ∀ a : K, a = 0 ∨ a = 1 := by decide
  rcases cases2 x with rfl|rfl <;> rcases cases2 y with rfl|rfl <;>
    simp [paritySign,show (0:K)-1 ≠ 0 by decide]

theorem hilbert_square (c : Gal(F/E) × Gal(F/E) → K) (b : Gal(F/E) → Fˣ)
    (eq : ∀ σ τ : Gal(F/E), (b σ : F) * σ (b τ : F) = paritySign F (c (σ,τ)) * (b (σ*τ) : F)) :
    ∃ y : F, y ≠ 0 ∧ ∀ σ : Gal(F/E), σ y = (b σ : F)^2 * y := by
  let f := fun σ => b σ ^ 2
  have hf : groupCohomology.IsMulCocycle₁ f := by
    intro σ τ
    apply Units.ext
    change (↑(b (σ*τ)^2) : F) = σ (↑(b τ^2) : F) * (↑(b σ^2) : F)
    rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,map_pow,
      mul_comm,← mul_pow,eq,mul_pow,sign_square,one_mul]
  obtain ⟨y,hy⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf
  refine ⟨y,y.ne_zero,fun σ => ?_⟩
  have he := congrArg Units.val (div_eq_iff_eq_mul.mp (hy σ))
  change σ (y:F) = (↑(b σ^2):F) * (y:F) at he
  simpa only [Units.val_pow_eq_pow_val] using he

end SawinTower
end

section
/-! Combine the two independent arithmetic inputs. A collision in the
defect classes yields a nonzero cohomology class that becomes a boundary. -/
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField

set_option maxHeartbeats 1500000 in
theorem roots_of_arithmetic (split : SignSplitting) (count : DefectCount) : SaturatedRoots := by
  classical
  intro E F _ _ _ _ _ _ _ _ base pg ur full V sub large
  let Q := (boundary Gal(F/E)).range.mkQ
  let W := V.map Q
  have big : 2^(hOne Gal(F/E)+2) < Nat.card W := by
    rw [Module.natCard_eq_pow_finrank (K:=K),Nat.card_eq_fintype_card,ZMod.card]
    exact Nat.pow_lt_pow_right (by decide) large
  let : Finite W := Nat.finite_of_card_ne_zero (Nat.ne_of_gt ((Nat.zero_le _).trans_lt big))
  have reps (i : W) : ∃ c ∈ V, Q c = i.val := i.property
  choose c mem hc using reps
  choose b hb using fun i => split E F base pg ur (c i) (sub (mem i))
  choose y nz sq using fun i => hilbert_square (c i) (b i) (hb i)
  obtain ⟨i,j,ne,a,na,good⟩ := count E F base pg ur full W y nz
    (fun i σ => ⟨_,sq i σ⟩) big
  refine ⟨c i - c j,V.sub_mem (mem i) (mem j),?_,_,
    fun σ => (b i σ : F) * (b j σ : F),?_,good,?_,?_⟩
  · intro h
    apply ne
    apply Subtype.ext
    rw [← hc,← hc,← sub_eq_zero,← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr h
  · exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap E F).injective).mpr na)
      (mul_ne_zero (nz i) (nz j))
  · intro σ
    rw [map_mul,σ.commutes,map_mul,sq,sq]
    ring
  intro σ τ
  rw [map_mul,Pi.sub_apply,sign_sub]
  change (b i σ : F) * (b j σ : F) * (σ (b i τ : F) * σ (b j τ : F)) = _
  rw [mul_mul_mul_comm,hb,hb,mul_mul_mul_comm]

theorem from_arithmetic (split : SignSplitting) (count : DefectCount) :
    Erdos90.SawinExplicitStatement :=
  from_saturated (roots_of_arithmetic split count)

end SawinTower
end

section
/-! The square classes of the ground field that become squares upstairs
are detected by ordinary quadratic characters. No reciprocity theorem is used. -/
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [IsGalois E F]

theorem good_remove_square [IsTotallyReal F] {y z : F} (nz : z ≠ 0) (h : GoodRoot (y*z^2)) : GoodRoot y := by
  constructor
  · intro f
    have real (x : F) (hr : IsTotallyReal F) : (f x).im = 0 :=
      Complex.conj_eq_iff_im.mp (RingHom.congr_fun
        (ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal f)) x)
    have h0 := h.1 f
    rw [map_mul,map_pow,sq,Complex.mul_re,Complex.mul_re,Complex.mul_im] at h0
    have im := real z inferInstance
    have re : (f z).re ≠ 0 := by
      intro he
      apply nz
      apply f.injective
      rw [map_zero]
      exact Complex.ext he im
    simp only [im,mul_zero,zero_mul,add_zero,sub_zero] at h0
    exact nonneg_of_mul_nonneg_left h0 (mul_self_pos.mpr re)
  intro P m
  obtain ⟨a,b,v,hv,good⟩ := h.2 P m
  exact ⟨a,b,v*z,by rw [← hv]; ring,good⟩

theorem root_char (x : E) (z : F) (nz : z ≠ 0) (hz : z^2 = algebraMap E F x) :
    ∃ χ : characters Gal(F/E), ∀ σ : Gal(F/E), σ z = paritySign F (χ.val σ) * z := by
  have e (σ : Gal(F/E)) : ∃ t : K, σ z = paritySign F t * z := by
    apply sign_exists
    rw [← map_pow,hz,σ.commutes]
  choose a ha using e
  refine ⟨⟨a,?_⟩,ha⟩
  intro σ τ
  have eq : paritySign F (a (σ*τ)) = paritySign F (a σ) * paritySign F (a τ) * paritySign F 0 := by
    apply mul_right_cancel₀ nz
    rw [← ha,AlgEquiv.mul_apply,ha τ,map_mul,
      show σ (paritySign F (a τ)) = _ from sign_map σ.toRingEquiv.toRingHom (a τ),ha σ,
      show paritySign F 0 = (1:F) by simp [paritySign]]
    ring
  have h := sign_equation _ _ _ _ eq
  linear_combination -h

theorem same_char {x y t : E} (nt : t ≠ 0) {z w : F}
    (hz : z^2 = algebraMap E F (x*t)) (hw : w^2 = algebraMap E F (y*t))
    (χ : characters Gal(F/E)) (az : ∀ σ : Gal(F/E), σ z = paritySign F (χ.val σ) * z)
    (aw : ∀ σ : Gal(F/E), σ w = paritySign F (χ.val σ) * w) :
    ∃ u : E, u^2 = x*y := by
  have fixed : ∀ σ : Gal(F/E), σ (z*w) = z*w := by
    intro σ
    rw [map_mul,az,aw,mul_mul_mul_comm,← sq,sign_square,one_mul]
  obtain ⟨v,hv⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=E) _).mpr fixed
  have h : v^2 = x*y*t^2 := by
    apply (algebraMap E F).injective
    rw [map_pow,hv,mul_pow,hz,hw,← map_mul]
    congr 1
    ring
  exact ⟨v/t, by rw [div_pow,h,mul_div_cancel_right₀ _ (pow_ne_zero _ nt)]⟩

theorem char_card (G : Type) [Group G] [Finite G] : Nat.card (characters G) = 2^hOne G := by
  rw [Module.natCard_eq_pow_finrank (K:=K),Nat.card_eq_fintype_card,ZMod.card]
  rfl

end SawinTower
end

section
/-! Bound the multiplicity in a local square-class count with auxiliary
ground-field twists. Every collision at the same index gives an ordinary
quadratic character. Distinct twists give distinct characters. -/
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField

variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Algebra E F] [IsGalois E F] [IsTotallyReal F]

theorem twist_bound {I T D : Type} [Finite I] [Finite T] [Finite D]
    (y : I → F) (ny : ∀ i, y i ≠ 0)
    (full : ∀ x : E, GoodRoot (algebraMap E F x) → ∃ t : F, t^2 = algebraMap E F x)
    (bad : ∀ i j : I, i ≠ j → ∀ a : E, a ≠ 0 → ¬ GoodRoot (algebraMap E F a * (y i * y j)))
    (a : I × T → E) (nz : ∀ x, a x ≠ 0)
    (sep : ∀ i t s, (∃ u : E, u^2 = a (i,t)*a (i,s)) → t = s)
    (code : I × T → D)
    (good : ∀ x z, code x = code z →
      GoodRoot (algebraMap E F (a x*a z) * (y x.1 * y z.1))) :
    Nat.card I * Nat.card T ≤ Nat.card D * 2^hOne Gal(F/E) := by
  classical
  have same (x z : I × T) (h : code x = code z) : x.1 = z.1 := by
    by_contra ne
    exact bad _ _ ne _ (mul_ne_zero (nz x) (nz z)) (good x z h)
  have ref (d : Set.range code) : ∃ x, code x = d.val := d.property
  choose r hr using ref
  let s := fun x => r ⟨code x,x,rfl⟩
  have eq (x : I × T) : code x = code (s x) := (hr ⟨code x,x,rfl⟩).symm
  have root (x : I × T) : ∃ z : F, z^2 = algebraMap E F (a x * a (s x)) := by
    apply full
    apply good_remove_square (ny x.1)
    have h := good x (s x) (eq x)
    rwa [← same x _ (eq x),← sq] at h
  choose z hz using root
  have nn (x : I × T) : z x ≠ 0 := by
    intro e
    have h := hz x
    rw [e,zero_pow (by decide)] at h
    exact (mul_ne_zero (nz x) (nz (s x))) ((map_eq_zero_iff _ (algebraMap E F).injective).mp h.symm)
  choose χ hχ using fun x => root_char _ _ (nn x) (hz x)
  let f : I × T → D × characters Gal(F/E) := fun x => (code x,χ x)
  have inj : Function.Injective f := by
    rintro ⟨i,t⟩ ⟨j,u⟩ e
    have c : code (i,t) = code (j,u) := congrArg Prod.fst e
    have h : i = j := same _ _ c
    subst j
    have d : χ (i,t) = χ (i,u) := congrArg Prod.snd e
    have rfls : s (i,t) = s (i,u) := congrArg r (Subtype.ext c : (⟨code (i,t),(i,t),rfl⟩ : Set.range code) =
      ⟨code (i,u),(i,u),rfl⟩)
    have ht := hz (i,t)
    rw [rfls] at ht
    have ch := hχ (i,t)
    rw [d] at ch
    exact Prod.ext rfl (sep i t u (same_char (nz _) ht (hz (i,u)) _ ch (hχ (i,u))))
  simpa only [Nat.card_prod,char_card] using Nat.card_le_card_of_injective f inj

end SawinTower
end

section
/-! Explicitly many unit square classes using Dirichlet's theorem.
The independent sign is detected by any real embedding. -/
noncomputable section
namespace SawinTower
open NumberField Module NumberField.Units NumberField.InfinitePlace
open scoped NumberField
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E]

theorem real_place_card : Fintype.card (InfinitePlace E) = finrank ℚ E := by
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces,← card_add_two_mul_card_eq_rank,
    IsTotallyReal.nrComplexPlaces_eq_zero]

abbrev UnitIndex := Bool × (Fin (NumberField.Units.rank E) → Bool)

theorem unit_index_size : Nat.card (UnitIndex E) = 2^finrank ℚ E := by
  have h : NumberField.Units.rank E + 1 = finrank ℚ E := by
    unfold NumberField.Units.rank
    rw [real_place_card]
    exact Nat.sub_add_cancel finrank_pos
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    ← pow_succ',h]

def signUnit (s : Bool) : (𝓞 E)ˣ := if s then -1 else 1

theorem sign_torsion (s : Bool) : signUnit E s ∈ torsion E := by
  cases s
  · exact (torsion E).one_mem
  change (-1 : (𝓞 E)ˣ) ∈ torsion E
  rw [torsion,CommGroup.mem_torsion,isOfFinOrder_iff_pow_eq_one]
  exact ⟨2,by decide,by simp⟩

def unitRep (x : UnitIndex E) : (𝓞 E)ˣ :=
  signUnit E x.1 * ∏ j, (fundSystem E j) ^ (x.2 j).toInt

theorem unitRep_distinct (x y : UnitIndex E) (u : (𝓞 E)ˣ)
    (eq : u^2 = unitRep E x * unitRep E y) : x = y := by
  obtain ⟨⟨ζ,f⟩,hu,_⟩ := exist_unique_eq_mul_prod E u
  let p : Fin (NumberField.Units.rank E) → ℤ := fun j => (x.2 j).toInt + (y.2 j).toInt
  have e₁ : u^2 = (signUnit E x.1 * signUnit E y.1) * ∏ j, (fundSystem E j) ^ (p j) := by
    rw [eq,unitRep,unitRep,mul_mul_mul_comm,← Finset.prod_mul_distrib]
    simp only [p,zpow_add]
  have e₂ : u^2 = ζ.val^2 * ∏ j, (fundSystem E j) ^ (f j + f j) := by
    rw [hu,mul_pow,sq (∏ _, _),← Finset.prod_mul_distrib]
    simp only [zpow_add]
  have ex := (fun_eq_repr E ((torsion E).mul_mem (sign_torsion E x.1) (sign_torsion E y.1)) e₁).trans
    (fun_eq_repr E ((torsion E).pow_mem ζ.property 2) e₂).symm
  have ef : x.2 = y.2 := by
    funext j
    have he : (x.2 j).toInt + (y.2 j).toInt = f j + f j := congrFun ex j
    cases hx : x.2 j <;> cases hy : y.2 j <;> simp [hx,hy] at he ⊢ <;> omega
  refine Prod.ext ?_ ef
  have es : signUnit E x.1 * signUnit E y.1 = ζ.val^2 := by
    rw [ex] at e₁
    exact mul_right_cancel (e₁.symm.trans e₂)
  have ne : ζ.val^2 ≠ -1 := by
    intro h
    let g := embedding_of_isReal (IsTotallyReal.isReal (Classical.arbitrary (InfinitePlace E)))
    have h' : ((ζ.val : E)^2) = (-1:E) := by
      rw [← NumberField.Units.coe_pow,h]; rfl
    have q := congrArg g h'
    rw [map_pow,map_neg,map_one] at q
    nlinarith [sq_nonneg (g (ζ.val:E))]
  cases hx : x.1 <;> cases hy : y.1 <;> simp [signUnit,hx,hy] at es ⊢ <;> exact (ne es.symm).elim

end SawinTower

end
end

section
/-! Combine 2-torsion in the ideal class group with the unit square classes.
The auxiliary factors are integral and generate squares of integral ideals. -/
noncomputable section
namespace SawinTower
open NumberField Module UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors

variable {E : Type} [Field E] [NumberField E]

theorem ideal_square_inj {I J : Ideal (𝓞 E)} (eq : I^2 = J^2) : I = J := by
  classical
  by_cases hi : I = 0
  · rw [hi,zero_pow (by decide)] at eq
    exact hi.trans (eq_zero_of_pow_eq_zero eq.symm).symm
  have hj : J ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at eq
    exact hi (eq_zero_of_pow_eq_zero eq)
  have e := congrArg normalizedFactors eq
  rw [normalizedFactors_pow,normalizedFactors_pow] at e
  have f : normalizedFactors I = normalizedFactors J := by
    ext p
    have d := congrArg (Multiset.count p) e
    simp only [Multiset.count_nsmul] at d
    omega
  exact (Ideal.prod_normalizedFactors_eq_self hi).symm.trans
    ((congrArg Multiset.prod f).trans (Ideal.prod_normalizedFactors_eq_self hj))

theorem principal_rep (I : (Ideal (𝓞 E))⁰) (h : ClassGroup.mk0 I = 1) :
    ∃ a : 𝓞 E, a ≠ 0 ∧ Ideal.span {a} = I.val := by
  let : I.val.IsPrincipal := (ClassGroup.mk0_eq_one_iff I.property).mp h
  obtain ⟨a,ha⟩ := Submodule.IsPrincipal.principal I.val
  refine ⟨a,?_,ha.symm⟩
  intro e
  exact nonZeroDivisors.ne_zero I.property (ha.trans (Ideal.span_singleton_eq_bot.mpr e))

def ClTwo (E : Type) [Field E] [NumberField E] :=
  (powMonoidHom 2 : ClassGroup (𝓞 E) →* ClassGroup (𝓞 E)).ker

theorem square_ideal_generators (E : Type) [Field E] [NumberField E] :
    ∃ (I : ClTwo E → (Ideal (𝓞 E))⁰) (a : ClTwo E → 𝓞 E),
    ∀ c, ClassGroup.mk0 (I c) = c.val ∧ a c ≠ 0 ∧ Ideal.span {a c} = (I c).val^2 := by
  choose I hI using fun c : ClTwo E => ClassGroup.mk0_surjective c.val
  have h (c : ClTwo E) : ClassGroup.mk0 ((I c)^2) = 1 := by rw [map_pow,hI]; exact c.property
  choose a na ea using fun c => principal_rep _ (h c)
  exact ⟨I,a,fun c => ⟨hI c,na c,ea c⟩⟩

theorem int_of_square {x : E} (u : 𝓞 E) (h : x^2 = (u:E)) :
    ∃ z : 𝓞 E, z^2 = u := by
  have hi : IsIntegral ℤ x := IsIntegral.of_pow (n:=2) (by decide) (by rw [h]; exact u.property)
  exact ⟨⟨x,hi⟩,Subtype.ext h⟩

theorem unit_of_square {x : E} (u : (𝓞 E)ˣ) (h : x^2 = (u:E)) :
    ∃ z : (𝓞 E)ˣ, z^2 = u := by
  obtain ⟨z,hz⟩ := int_of_square u.val h
  have unit : IsUnit z := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (hz.symm ▸ u.isUnit)
  exact ⟨unit.unit,Units.ext hz⟩

theorem equal_class {I J : (Ideal (𝓞 E))⁰} {a b : 𝓞 E}
    (ha : Ideal.span {a} = I.val^2) (hb : Ideal.span {b} = J.val^2)
    (u v : (𝓞 E)ˣ) (z : E) (h : z^2 = ((a * u.val * (b * v.val) : 𝓞 E) : E)) :
    ClassGroup.mk0 I * ClassGroup.mk0 J = 1 := by
  obtain ⟨t,ht⟩ := int_of_square _ h
  have eq : Ideal.span {t} = (I * J).val := by
    apply ideal_square_inj
    change Ideal.span {t} ^ 2 = (I.val * J.val)^2
    rw [Ideal.span_singleton_pow,ht,← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_top.mpr u.isUnit,Ideal.span_singleton_eq_top.mpr v.isUnit,
      Ideal.mul_top,Ideal.mul_top,ha,hb,mul_pow]
  rw [← map_mul]
  exact (ClassGroup.mk0_eq_one_iff (I*J).property).mpr ⟨⟨t,eq.symm⟩⟩

end SawinTower

end
end

section
/-! Families of everywhere-even twists. Their class-group factor cancels
the ideal obstruction before the dyadic and archimedean count. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField nonZeroDivisors
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E]

abbrev TwistIndex := ↥(ClTwo E) × UnitIndex E

theorem twist_index_size :
    Nat.card (TwistIndex E) = Nat.card (ClTwo E) * 2^finrank ℚ E := by
  rw [Nat.card_prod,unit_index_size]

theorem twist_family :
    ∃ a : TwistIndex E → 𝓞 E,
      (∀ t, a t ≠ 0) ∧ (∀ t, ∃ I : Ideal (𝓞 E), Ideal.span {a t} = I^2) ∧
      ∀ t s, (∃ z : E, z^2 = (a t:E) * (a s:E)) → t = s := by
  obtain ⟨I,b,h⟩ := square_ideal_generators E
  let a (t : TwistIndex E) := b t.1 * (unitRep E t.2).val
  refine ⟨a,fun t => mul_ne_zero (h t.1).2.1 (unitRep E t.2).ne_zero,?_,?_⟩
  · intro t
    refine ⟨(I t.1).val,?_⟩
    unfold a
    rw [← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_top.mpr (unitRep E t.2).isUnit,Ideal.mul_top,(h t.1).2.2]
  rintro ⟨c,x⟩ ⟨d,y⟩ ⟨z,hz⟩
  have e := equal_class (h c).2.2 (h d).2.2 (unitRep E x) (unitRep E y) z hz
  rw [(h c).1,(h d).1] at e
  have cd : c = d := by
    apply Subtype.ext
    apply mul_left_cancel (a := c.val)
    rw [e,← sq]
    exact c.property
  subst d
  have ne : (b c : E) ≠ 0 := fun he => (h c).2.1 (Subtype.ext he)
  have unit : (z/(b c:E))^2 = ((unitRep E x * unitRep E y : (𝓞 E)ˣ) : E) := by
    rw [div_pow,hz]
    change ((b c:E) * (unitRep E x:E) * ((b c:E) * (unitRep E y:E))) / (b c:E)^2 =
      (unitRep E x:E) * (unitRep E y:E)
    field_simp
  obtain ⟨u,hu⟩ := unit_of_square _ unit
  exact Prod.ext rfl (unitRep_distinct E x y u hu)

theorem class_cancel :
    Nat.card (ClassGroup (𝓞 E) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 E) →* ClassGroup (𝓞 E)).range) =
      Nat.card (ClTwo E) := by
  let f := (powMonoidHom 2 : ClassGroup (𝓞 E) →* ClassGroup (𝓞 E))
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv,mul_comm] at h
  have e := Subgroup.card_eq_card_quotient_mul_card_subgroup f.range
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (e.symm.trans h)

end SawinTower

end
end

section
/-! Ideal parity over an unramified extension. A product of primes
downstairs has exponent one at exactly the primes lying over the support. -/
noncomputable section
namespace SawinTower
open NumberField Module UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Pointwise
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

open Classical in
def ordI (P I : Ideal (𝓞 F)) := (normalizedFactors I).count P

theorem ordI_mul (P : Ideal (𝓞 F)) {I J : Ideal (𝓞 F)} (hi : I ≠ 0) (hj : J ≠ 0) :
    ordI P (I*J) = ordI P I + ordI P J := by
  unfold ordI
  rw [normalizedFactors_mul hi hj,Multiset.count_add]

theorem ordI_sq (P I : Ideal (𝓞 F)) : ordI P (I^2) = 2 * ordI P I := by
  unfold ordI
  rw [normalizedFactors_pow,Multiset.count_nsmul]

theorem ordI_mult {P I : Ideal (𝓞 F)} (pr : Prime P) (ne : I ≠ 0) :
    ordI P I = multiplicity P I := by
  classical
  rw [multiplicity_eq_count_normalizedFactors pr.irreducible,normalize_eq]
  rfl

open Classical in
theorem ordI_map_prime (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    {P : Ideal (𝓞 F)} (pr : Prime P) {p : Ideal (𝓞 E)} (hp : Prime p) :
    ordI P (p.map (algebraMap (𝓞 E) (𝓞 F))) = if P.under (𝓞 E) = p then 1 else 0 := by
  classical
  let : P.IsPrime := Ideal.isPrime_of_prime pr
  split
  · next he =>
    let : P.LiesOver p := ⟨he.symm⟩
    exact (Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p P
      (Ideal.map_ne_bot_of_ne_bot hp.ne_zero)).symm.trans (local_index_one ur P)
  · next he =>
    apply Multiset.count_eq_zero.mpr
    intro h
    have le := Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors h))
    exact he (((Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero).eq_of_le
      (inferInstance : (P.under (𝓞 E)).IsPrime).ne_top le).symm

open Classical in
theorem ordI_map_prod (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    {P : Ideal (𝓞 F)} (pr : Prime P) (S : Finset (Ideal (𝓞 E))) (hp : ∀ p ∈ S, Prime p) :
    ordI P ((∏ p ∈ S, p).map (algebraMap (𝓞 E) (𝓞 F))) =
      if P.under (𝓞 E) ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Ideal.one_eq_top, Ideal.map_top, ← Ideal.one_eq_top]; simp only [ordI, normalizedFactors_one, Multiset.count_zero, Finset.notMem_empty, if_false]
  | @insert p S hn ih =>
    have h := hp p (Finset.mem_insert_self _ _)
    have ps : ∀ q ∈ S, Prime q := fun q hq => hp _ (Finset.mem_insert_of_mem hq)
    have ns : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (ps q hq).ne_zero
    rw [Finset.prod_insert hn,Ideal.map_mul,ordI_mul _ (Ideal.map_ne_bot_of_ne_bot h.ne_zero)
      (Ideal.map_ne_bot_of_ne_bot ns),ordI_map_prime ur pr h,ih ps]
    by_cases he : P.under (𝓞 E) = p
    · simp [he,hn]
    simp [he]

end SawinTower

end
end

section
noncomputable section
namespace SawinTower
open NumberField Module UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Pointwise
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

theorem span_nz {a : 𝓞 F} (h : a ≠ 0) : Ideal.span {a} ≠ (0 : Ideal (𝓞 F)) :=
  mt Ideal.span_singleton_eq_bot.mp h

def InvSq (E : Type) [Field E] [Algebra E F] (x : F) :=
  ∀ σ : Gal(F/E), ∃ b : F, σ x = b^2*x

theorem ordI_conj [IsGalois E F] {x : 𝓞 F} (nx : x ≠ 0) (inv : InvSq E (x:F))
    {P Q : Ideal (𝓞 F)} (pr : Prime P) (qr : Prime Q)
    (eq : P.under (𝓞 E) = Q.under (𝓞 E)) :
    ordI P (Ideal.span {x}) % 2 = ordI Q (Ideal.span {x}) % 2 := by
  classical
  let : P.IsPrime := Ideal.isPrime_of_prime pr
  let : Q.IsPrime := Ideal.isPrime_of_prime qr
  let : Q.LiesOver (P.under (𝓞 E)) := ⟨eq⟩
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  let := IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  obtain ⟨σ,hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (P.under (𝓞 E)) P Q Gal(F/E)
  have ns : σ • x ≠ 0 := (smul_ne_zero_iff_ne σ).mpr nx
  have e : ordI P (Ideal.span {x}) = ordI Q (Ideal.span {σ • x}) := by
    rw [ordI_mult pr (span_nz nx), ordI_mult qr (span_nz ns),← hσ]
    have hs : Ideal.span {σ • x} = σ • Ideal.span {x} := by
      rw [Ideal.pointwise_smul_def,Ideal.map_span,Set.image_singleton]; rfl
    rw [hs]
    exact (multiplicity_map_eq (MulSemiringAction.toRingAut Gal(F/E) (Ideal (𝓞 F)) σ)
      (a:=P) (b:=Ideal.span {x})).symm
  obtain ⟨b,hb⟩ := inv σ
  obtain ⟨a,ha⟩ := int_of_square (σ • x * x) (x:=b*(x:F)) (by
    change _ = ((σ • x : 𝓞 F) : F) * (x:F)
    rw [show ((σ • x : 𝓞 F) : F) = σ (x:F) from algebraMap_galRestrict_apply (𝓞 E) σ x,hb]; ring)
  have m := ordI_mul Q (span_nz ns) (span_nz nx)
  rw [Ideal.span_singleton_mul_span_singleton,← ha,← Ideal.span_singleton_pow,ordI_sq] at m
  omega

theorem parity_support [IsGalois E F] (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    {x : 𝓞 F} (nx : x ≠ 0) (inv : InvSq E (x:F)) :
    ∃ J : (Ideal (𝓞 E))⁰, ∀ P : Ideal (𝓞 F), Prime P →
      ordI P (J.val.map (algebraMap (𝓞 E) (𝓞 F))) % 2 = ordI P (Ideal.span {x}) % 2 := by
  classical
  let I : Ideal (𝓞 F) := Ideal.span {x}
  let T := (normalizedFactors I).toFinset.filter fun P => ordI P I % 2 = 1
  let S := T.image (Ideal.under (𝓞 E))
  have tp : ∀ P ∈ T, Prime P := fun _ h =>
    prime_of_normalized_factor _ (Multiset.mem_toFinset.mp (Finset.mem_filter.mp h).1)
  have sp : ∀ p ∈ S, Prime p := by
    intro p hp
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hp
    let : P.IsPrime := Ideal.isPrime_of_prime (tp P hP)
    exact Ideal.prime_of_isPrime (Ideal.under_ne_bot (𝓞 E) (tp P hP).ne_zero) inferInstance
  have nz := Finset.prod_ne_zero_iff.mpr (fun p hp => (sp p hp).ne_zero)
  refine ⟨⟨∏ p ∈ S, p,mem_nonZeroDivisors_of_ne_zero nz⟩, fun P pr => ?_⟩
  change ordI P ((∏ p ∈ S, p).map _) % 2 = ordI P I % 2
  rw [ordI_map_prod ur pr S sp]
  split
  · next h =>
    obtain ⟨Q,hq,eq⟩ := Finset.mem_image.mp h
    exact ((Finset.mem_filter.mp hq).2.symm.trans (ordI_conj nx inv (tp Q hq) pr eq))
  · next h =>
    by_contra bad
    have odd : ordI P I % 2 = 1 := by omega
    apply h
    apply Finset.mem_image_of_mem
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
      (show 0 < ordI P I by omega)),odd⟩

end SawinTower

end
end

section
/-! Remove ideal parity using a representative of the ideal class modulo squares. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

abbrev ClassCode (E : Type) [Field E] [NumberField E] :=
  ClassGroup (𝓞 E) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 E) →* ClassGroup (𝓞 E)).range

def classCode (I : (Ideal (𝓞 E))⁰) : ClassCode E :=
  QuotientGroup.mk (ClassGroup.mk0 I)

theorem correct_class {I J : (Ideal (𝓞 E))⁰} (e : classCode I = classCode J) :
    ∃ (u : 𝓞 E) (B : (Ideal (𝓞 E))⁰), u ≠ 0 ∧ Ideal.span {u} = I.val * J.val * B.val^2 := by
  obtain ⟨c,hc⟩ := QuotientGroup.eq.mp e
  change c^2 = (ClassGroup.mk0 I)⁻¹ * ClassGroup.mk0 J at hc
  obtain ⟨B,hb⟩ := ClassGroup.mk0_surjective (c * (ClassGroup.mk0 J)⁻¹)
  have one : ClassGroup.mk0 (I*J*B^2) = 1 := by
    rw [map_mul,map_mul,map_pow,hb,mul_pow,hc]
    rw [mul_mul_mul_comm (ClassGroup.mk0 I) (ClassGroup.mk0 J),← mul_assoc,
      mul_inv_cancel_left,← sq,inv_pow,mul_inv_cancel]
  obtain ⟨u,nu,hu⟩ := principal_rep _ one
  exact ⟨u,B,nu,hu⟩

def EvenIdeal (x : 𝓞 F) := ∀ P : Ideal (𝓞 F), Prime P → ordI P (Ideal.span {x}) % 2 = 0

theorem corrected_even {x y : 𝓞 F} (nx : x ≠ 0) (ny : y ≠ 0)
    {I J : (Ideal (𝓞 E))⁰}
    (hx : ∀ P : Ideal (𝓞 F), Prime P →
      ordI P (I.val.map (algebraMap (𝓞 E) (𝓞 F))) % 2 = ordI P (Ideal.span {x}) % 2)
    (hy : ∀ P : Ideal (𝓞 F), Prime P →
      ordI P (J.val.map (algebraMap (𝓞 E) (𝓞 F))) % 2 = ordI P (Ideal.span {y}) % 2)
    (e : classCode I = classCode J) :
    ∃ u : 𝓞 E, u ≠ 0 ∧ EvenIdeal (x*y*algebraMap (𝓞 E) (𝓞 F) u) := by
  obtain ⟨u,B,nu,hu⟩ := correct_class e
  refine ⟨u,nu,fun P pr => ?_⟩
  let f := algebraMap (𝓞 E) (𝓞 F)
  have nz (A : (Ideal (𝓞 E))⁰) : A.val.map f ≠ 0 :=
    Ideal.map_ne_bot_of_ne_bot (nonZeroDivisors.ne_zero A.property)
  have m : Ideal.span {f u} = I.val.map f * J.val.map f * (B.val.map f)^2 := by
    rw [← Set.image_singleton,← Ideal.map_span,hu,Ideal.map_mul,Ideal.map_mul,Ideal.map_pow]
  have p := hx P pr
  have q := hy P pr
  rw [← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_mul_span_singleton,m,
    ordI_mul _ (mul_ne_zero (span_nz nx) (span_nz ny))
      (mul_ne_zero (mul_ne_zero (nz I) (nz J)) (pow_ne_zero _ (nz B))),
    ordI_mul _ (span_nz nx) (span_nz ny),ordI_mul _ (mul_ne_zero (nz I) (nz J)) (pow_ne_zero _ (nz B)),
    ordI_mul _ (nz I) (nz J),ordI_sq]
  unfold f
  omega

end SawinTower

end
end
