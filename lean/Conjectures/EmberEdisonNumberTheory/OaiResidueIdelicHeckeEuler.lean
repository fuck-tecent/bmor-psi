import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithCFT
import Conjectures.EmberEdisonNumberTheory.OaiHeckeIdealResidueCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiUnitIdelesResidueReduction

/- Uses the ideal and idelic character models from OpenAI/math at
0a7d702ba75db81ba09de7600adeefcd637588c1. SPDX-License-Identifier: Apache-2.0. -/

namespace OAI.SevenEighths.ResidueHecke

noncomputable section

open Filter IsDedekindDomain NumberField OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open scoped RestrictedProduct nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

private abbrev UnitIdeles (K : Type) [Field K] [NumberField K] :=
  ↥(Idele.level (K := K) (∅ : Set (Place K)))

private theorem integral_of_diagonal_mem (a : Kˣ)
    (ha : Idele.diag a ∈ Idele.level (∅ : Set (Place K))) : IsIntegral ℤ (a : K) := by
  exact (FinPlace.isIntegral_iff (a : K)).mpr fun v => by
    have hv := (Place.mem_subgroup_fin v _).mp (Idele.mem_level.mp ha (.fin v) (by simp))
    rw [Idele.diag_apply_val, Place.norm_algebraMap] at hv
    exact hv.le

private theorem diagonal_of_integral_unit (a : Kˣ)
    (ha : Idele.diag a ∈ Idele.level (∅ : Set (Place K))) :
    ∃ z : (𝓞 K)ˣ, ((z : 𝓞 K) : K) = a := by
  have hainv : Idele.diag a⁻¹ ∈ Idele.level (∅ : Set (Place K)) := by
    rw [map_inv]
    exact (Idele.level _).inv_mem ha
  let z : 𝓞 K := ⟨a.val, integral_of_diagonal_mem a ha⟩
  let w : 𝓞 K := ⟨(a⁻¹ : Kˣ).val, integral_of_diagonal_mem a⁻¹ hainv⟩
  have hzw : z * w = 1 := by
    apply Subtype.ext
    change (a : K) * (a⁻¹ : Kˣ).val = 1
    exact a.mul_inv
  exact ⟨Units.mkOfMulEqOne z w hzw, rfl⟩

private theorem quotient_eq_one {M : Ideal (𝓞 K)} {z : 𝓞 K}
    (hz : ∀ v : FinPlace K, ‖algebraMap K v.place.Completion (z : K) - 1‖ ≤
      v.radius (M : FracIdeal K)) : Ideal.Quotient.mk M z = 1 := by
  have hm : algebraMap (𝓞 K) K (z - 1) ∈ (M : FracIdeal K) := by
    apply FinPlace.mem_iff_le_radius.mpr
    intro v
    change v.place.abv (algebraMap (𝓞 K) K (z - 1)) ≤ _
    rw [← Place.norm_algebraMap (v := v.place), map_sub, map_sub, map_one, map_one]
    exact hz v
  obtain ⟨w, hw, hwz⟩ := (FractionalIdeal.mem_coeIdeal _).mp hm
  have he : w = z - 1 := Subtype.val_injective hwz
  have hz₀ := (Ideal.Quotient.eq_zero_iff_mem).mpr (he ▸ hw)
  exact sub_eq_zero.mp (by simpa only [map_sub, map_one] using hz₀)

private theorem prime_contains_of_radius_ne_one {M : Ideal (𝓞 K)} {v : FinPlace K}
    (hv : v.radius (M : FracIdeal K) ≠ 1) : M ≤ v.asIdeal := by
  intro z hz
  by_contra hnot
  have hlo : 1 ≤ v.radius (M : FracIdeal K) := by
    rw [← (v.abv_eq_one_iff z).mpr hnot]
    exact v.abv_le_radius (FractionalIdeal.mem_coeIdeal_of_mem _ hz)
  have hhi : v.radius (M : FracIdeal K) ≤ 1 := by
    have hM : (M : FracIdeal K) ≤ (⊤ : Ideal (𝓞 K)) :=
      (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr le_top
    simpa only [FractionalIdeal.coeIdeal_top, map_one] using v.radius_mono hM
  exact hv (hhi.antisymm hlo)

private theorem ideal_of_uniformizer (v : FinPlace K) (z : 𝓞 K) (hz : (z : K) ≠ 0)
    (hspan : Ideal.span {z} = v.asIdeal) :
    Idele.ideal (Idele.single (.fin v) v.uniformizer) =
      Idele.ideal (Idele.diag (Units.mk0 (z : K) hz)) := by
  rw [Idele.ideal_single, v.ord_uniformizer, zpow_one, Idele.ideal_diag]
  apply Units.ext
  rw [FractionalIdeal.coe_mk0, coe_toPrincipalIdeal]
  change (v.asIdeal : FracIdeal K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ (z : K)
  rw [← hspan, FractionalIdeal.coeIdeal_span_singleton]

theorem bridge [IsPrincipalIdealRing (𝓞 K)] (M : Ideal (𝓞 K)) (hM : M ≠ ⊥)
    (χ : MulChar (𝓞 K ⧸ M) ℂ) (hχ : ∀ u : (𝓞 K)ˣ, χ (Ideal.Quotient.mk M (u : 𝓞 K)) = 1) :
    ∃ (a : Ideal (𝓞 K) →*₀ ℂ) (ψ : CFT.Hecke K) (S : Finset (FinPlace K)),
      (∀ z : 𝓞 K, z ≠ 0 → a (Ideal.span {z}) = χ (Ideal.Quotient.mk M z)) ∧
      (∀ I : Ideal (𝓞 K), ‖a I‖ ≤ 1) ∧
      (∀ v ∈ S, a v.asIdeal = 0) ∧
      ∀ v ∉ S, (ψ.euler v : ℂ) = a v.asIdeal := by
  classical
  letI : Finite (𝓞 K ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient hM
  obtain ⟨a, ha, haNorm, haZero⟩ :=
    Conjectures.EmberEdisonNumberTheory.OaiHeckeIdealResidueCoefficients M χ hχ
  obtain ⟨r, hrOpen, hrRep, hrRes⟩ :=
    Conjectures.EmberEdisonNumberTheory.OaiUnitIdelesResidueReduction K M hM
  let χU : (𝓞 K ⧸ M)ˣ →* ℂ := (Units.coeHom ℂ).comp χ.toUnitHom
  have hAlg (u : (𝓞 K ⧸ M)ˣ) : χU u ∈ qbar := by
    have hpow : χU u ^ Nat.card (𝓞 K ⧸ M)ˣ = 1 := by
      rw [← map_pow, pow_card_eq_one', map_one]
    exact mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow Nat.card_pos
      (hpow.symm ▸ isAlgebraic_one))
  let f₀ : UnitIdeles K →* qbar :=
    (invMonoidHom : qbar →* qbar).comp ((χU.codRestrict qbar hAlg).comp r)
  let f : UnitIdeles K →* (↥qbar)ˣ := f₀.toHomUnits
  have hf (x : UnitIdeles K) : ((f x : qbar) : ℂ) = (χ (r x : 𝓞 K ⧸ M))⁻¹ := rfl
  have hfOpen : IsOpen (f.ker : Set (UnitIdeles K)) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    refine mem_of_superset (hrOpen.mem_nhds r.ker.one_mem) fun x hx => ?_
    change r x = 1 at hx
    apply Units.ext
    apply Subtype.ext
    change ((f x : qbar) : ℂ) = 1
    rw [hf, hx, Units.val_one, map_one, inv_one]
  have hfDiag (b : Kˣ) (hb : Idele.diag b ∈ Idele.level (∅ : Set (Place K))) :
      f ⟨Idele.diag b, hb⟩ = 1 := by
    obtain ⟨z, hz⟩ := diagonal_of_integral_unit b hb
    have hzR := hrRes (⟨Idele.diag b, hb⟩ : UnitIdeles K) (z : 𝓞 K) (by
      intro v
      rw [Idele.diag_apply_val, hz, sub_self, norm_zero]
      exact v.radius_nonneg (M : FracIdeal K))
    apply Units.ext
    apply Subtype.ext
    change ((f ⟨Idele.diag b, hb⟩ : qbar) : ℂ) = 1
    rw [hf, hzR, hχ z, inv_one]
  have hClass : classNumber K = 1 := classNumber_eq_one_iff.mpr inferInstance
  have hClear : Idele.clearsPow (∅ : Set (Place K)) 1 :=
    hClass ▸ Idele.clearsPow_classNumber (∅ : Set (Place K))
  let g := Idele.extend hClear f hfDiag
  let g₀ : Idele K →* qbar := (Units.coeHom _).comp g
  have hgKer : g₀.ker = g.ker := by
    ext x
    change (g x : qbar) = 1 ↔ g x = 1
    exact Units.val_eq_one
  let ψ : CFT.Hecke K := {
    toChar := ⟨g₀, hgKer.symm ▸ Idele.isOpen_ker_extend hClear f hfDiag hfOpen⟩
    principal b := by
      change (g (Idele.diag b) : qbar) = 1
      rw [show g (Idele.diag b) = 1 from Idele.extend_diag hClear f hfDiag b]
      rfl }
  have hEval (x : Idele K) (u : UnitIdeles K)
      (hu : Idele.represents (∅ : Set (Place K)) 1 x u) :
      (ψ x : ℂ) = (χ (r u : 𝓞 K ⧸ M))⁻¹ := by
    change ((g x : qbar) : ℂ) = _
    rw [show g x = f u from Idele.extendFun_eq hClear f hfDiag hu]
    exact hf u
  let support : Set (FinPlace K) := {v | v.radius (M : FracIdeal K) ≠ 1}
  have hsupport : support.Finite := eventually_cofinite.mp
    (FinPlace.eventually_radius (FractionalIdeal.coeIdeal_ne_zero.mpr hM))
  let S := hsupport.toFinset
  have hS (v : FinPlace K) : v ∈ S ↔ v.radius (M : FracIdeal K) ≠ 1 := hsupport.mem_toFinset
  refine ⟨a, ψ, S, ha, haNorm, ?_, ?_⟩
  · intro v hv
    apply haZero
    intro hc
    obtain ⟨p, hp, q, hq, hpq⟩ := Ideal.isCoprime_iff_exists.mp hc
    have hMv := prime_contains_of_radius_ne_one ((hS v).mp hv)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one v.asIdeal).mpr
      (hpq ▸ v.asIdeal.add_mem hp (hMv hq)))
  · intro v hv
    have hvR : v.radius (M : FracIdeal K) = 1 := not_ne_iff.mp (fun h => hv ((hS v).mpr h))
    have hunram : ψ.Unramified v := by
      intro y hy
      let x := Idele.single (.fin v) y
      have hx : x ∈ Idele.level (∅ : Set (Place K)) :=
        (Idele.single_mem_level y).mpr (fun _ => hy)
      let u : UnitIdeles K := ⟨x, hx⟩
      have hu : Idele.represents (∅ : Set (Place K)) 1 x u := by simp [Idele.represents, u]
      have hr := hrRes u 1 (by
        intro w
        change ‖algebraMap K w.place.Completion (1 : K) - ((x (.fin w)) : w.place.Completion)‖ ≤ _
        rw [map_one]
        by_cases hw : w = v
        · subst w
          rw [hvR, show x (.fin v) = y from Idele.single_same _ _]
          have hy' := (Place.mem_subgroup_fin v y).mp hy
          have hdist := IsUltrametricDist.norm_add_le_max (1 : v.place.Completion) (-y.val)
          rw [← sub_eq_add_neg, norm_one, norm_neg, hy', max_self] at hdist
          exact hdist
        · rw [show x (.fin w) = 1 from Idele.single_ne (mt Place.fin.inj hw) y]
          simpa using w.radius_nonneg (M : FracIdeal K))
      apply Subtype.ext
      change (ψ x : ℂ) = 1
      rw [hEval x u hu, hr, map_one, map_one, inv_one]
    rw [hunram.euler_eq, CFT.Hecke.component_apply]
    let z := Submodule.IsPrincipal.generator v.asIdeal
    have hspan : Ideal.span {z} = v.asIdeal := Ideal.span_singleton_generator _
    have hz : z ≠ 0 := fun hz => v.ne_bot (by simpa [hz] using hspan.symm)
    have hzK : (z : K) ≠ 0 := fun e => hz (Subtype.val_injective e)
    let p : Kˣ := Units.mk0 (z : K) hzK
    let x := Idele.single (.fin v) v.uniformizer
    have hi := ideal_of_uniformizer v z hzK hspan
    have huMem : x / Idele.diag p ∈ Idele.level (∅ : Set (Place K)) := by
      apply (Idele.ideal_eq_one _).mp
      rw [map_div, show Idele.ideal x = Idele.ideal (Idele.diag p) from hi, div_self']
    let u : UnitIdeles K := ⟨x / Idele.diag p, huMem⟩
    have hu : Idele.represents (∅ : Set (Place K)) 1 x u := by
      change x ^ (1 : ℕ) / (x / Idele.diag p) ∈ Idele.diag.range
      rw [pow_one, div_div_cancel]
      exact ⟨p, rfl⟩
    obtain ⟨b, hb⟩ := hrRep u
    have hbz : Ideal.Quotient.mk M (b * z) = 1 := by
      apply quotient_eq_one
      intro w
      let F := algebraMap K w.place.Completion
      have hz₁ : ‖F (z : K)‖ ≤ 1 := by
        rw [show F = algebraMap K w.place.Completion from rfl, Place.norm_algebraMap]
        exact w.abv_le_one z
      change ‖F (((b * z : 𝓞 K)) : K) - 1‖ ≤ _
      by_cases hw : w.radius (M : FracIdeal K) = 1
      · rw [hw, ← map_one F, ← map_sub, Place.norm_algebraMap]
        exact w.abv_le_one (b * z - 1)
      · have hwv : w ≠ v := fun e => hw (e ▸ hvR)
        have huMul : (u : Idele K) * Idele.diag p = x := by
          change (x / Idele.diag p) * Idele.diag p = x
          exact div_mul_cancel ..
        have hMul := congrArg (fun y : Idele K => (y (.fin w) : w.place.Completion)) huMul
        change ((u : Idele K) (.fin w)).val * (Idele.diag p (.fin w)).val = (x (.fin w)).val at hMul
        rw [Idele.diag_apply_val, show x (.fin w) = 1 from Idele.single_ne (mt Place.fin.inj hwv) _] at hMul
        have hunit : ((u : Idele K) (.fin w)).val * F (z : K) = 1 := hMul
        rw [show (((b * z : 𝓞 K)) : K) = (b : K) * (z : K) from rfl, map_mul, ← hunit, ← sub_mul, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hz₁).trans (hb w)
    have hχprod : χ (r u : 𝓞 K ⧸ M) * χ (Ideal.Quotient.mk M z) = 1 := by
      rw [hrRes u b hb, ← map_mul, ← map_mul, hbz, map_one]
    have hχu : χ (r u : 𝓞 K ⧸ M) ≠ 0 :=
      left_ne_zero_of_mul (hχprod.symm ▸ (one_ne_zero : (1 : ℂ) ≠ 0))
    rw [show Idele.single (.fin v) v.uniformizer = x from rfl, hEval x u hu, ← hspan, ha z hz]
    calc
      (χ (r u : 𝓞 K ⧸ M))⁻¹ = (χ (r u : 𝓞 K ⧸ M))⁻¹ * 1 := (mul_one _).symm
      _ = χ (Ideal.Quotient.mk M z) := by
        rw [← hχprod, ← mul_assoc, inv_mul_cancel₀ hχu, one_mul]

end

end OAI.SevenEighths.ResidueHecke

theorem Conjectures.EmberEdisonNumberTheory.OaiResidueIdelicHeckeEuler :
    ∀ (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (NumberField.RingOfIntegers K)],
      let O := NumberField.RingOfIntegers K
      ∀ (M : Ideal O), M ≠ ⊥ → ∀ (χ : MulChar (O ⧸ M) ℂ),
      (∀ u : Oˣ, χ (Ideal.Quotient.mk M (u : O)) = 1) →
      ∃ (a : Ideal O →*₀ ℂ) (ψ : OAI.NumberTheory.Transcendence.Arith.CFT.Hecke K)
        (S : Finset (OAI.NumberTheory.Transcendence.Arith.FinPlace K)),
        (∀ z : O, z ≠ 0 → a (Ideal.span {z}) = χ (Ideal.Quotient.mk M z)) ∧
        (∀ I : Ideal O, ‖a I‖ ≤ 1) ∧
        (∀ v ∈ S, a v.asIdeal = 0) ∧
        ∀ v ∉ S, (ψ.euler v : ℂ) = a v.asIdeal := by
  intro K _ _ _ O M hM χ hχ
  exact OAI.SevenEighths.ResidueHecke.bridge M hM χ hχ
