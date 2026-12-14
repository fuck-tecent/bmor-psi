import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book113GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- Catalan.Density.HLift
section
noncomputable section
namespace Catalan.A3

set_option maxHeartbeats 1000000 in
lemma exists_T_lift_H (p q : ℕ) [Fact q.Prime] (hq : Odd q)
    (tau : Hsub p q ≃ₐ[F p] Hsub p q) :
    ∃ sigma : T p q ≃ₐ[Bsub p q] T p q,
      ∀ x : Hsub p q,
        sigma (algebraMap (Hsub p q) (T p q) x) =
          algebraMap (Hsub p q) (T p q) (tau x) := by
  have hHle : Hsub p q ≤ Tsub p q := le_sup_left
  have hBle : Bsub p q ≤ Tsub p q :=
    (show Bsub p q ≤ Msub p q from le_sup_left).trans le_sup_right
  let HT : IntermediateField (F p) (T p q) := IntermediateField.restrict hHle
  let BT : IntermediateField (F p) (T p q) := IntermediateField.restrict hBle
  let eH : Hsub p q ≃ₐ[F p] HT := IntermediateField.restrictAlgEquiv hHle
  let eB : Bsub p q ≃ₐ[F p] BT := IntermediateField.restrictAlgEquiv hBle
  have hHmap (x : Hsub p q) : (eH x : T p q) = algebraMap (Hsub p q) (T p q) x := by
    apply Subtype.ext
    rw [algebraMap_Hsub_T_coe]
    rfl
  have hBmap (x : Bsub p q) : (eB x : T p q) = algebraMap (Bsub p q) (T p q) x := by
    apply Subtype.ext
    rw [algebraMap_Bsub_T_coe]
    rfl
  have instFiniteT : FiniteDimensional (F p) (T p q) := finiteDimensional_T_over_F p q hq
  have instFiniteHT : FiniteDimensional (F p) HT := inferInstance
  have instFiniteBT : FiniteDimensional BT (T p q) :=
    FiniteDimensional.right (F p) BT (T p q)
  have instGaloisH : IsGalois (F p) (Hsub p q) := isGalois_Hsub p q
  have instGaloisHT : IsGalois (F p) HT := IsGalois.of_algEquiv eH
  have instGaloisT : IsGalois (F p) (T p q) := isGalois_Tsub_over_F p q hq.pos
  have instGaloisBT : IsGalois BT (T p q) :=
    IsGalois.tower_top_of_isGalois (F p) BT (T p q)
  have hinf : HT ⊓ BT = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    have hHx : (x : Omega) ∈ Hsub p q := (IntermediateField.mem_restrict hHle x).mp hx.1
    have hBx : (x : Omega) ∈ Bsub p q := (IntermediateField.mem_restrict hBle x).mp hx.2
    have hx0 : (x : Omega) ∈ (⊥ : IntermediateField (F p) Omega) := by
      rw [← Hsub_inf_Bsub p q hq]
      exact ⟨hHx, hBx⟩
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hx0
    apply IntermediateField.mem_bot.mpr
    refine ⟨a, ?_⟩
    apply Subtype.ext
    exact ha
  let tauH : HT ≃ₐ[F p] HT := eH.symm.trans (tau.trans eH)
  obtain ⟨s, hs⟩ := IntermediateField.restrictRestrictAlgEquivMapHom_surjective HT BT hinf tauH
  have hfixB (b : Bsub p q) : s (algebraMap (Bsub p q) (T p q) b) =
      algebraMap (Bsub p q) (T p q) b := by
    rw [← hBmap]
    exact s.commutes (eB b)
  let sigma : T p q ≃ₐ[Bsub p q] T p q :=
    { toRingEquiv := s.toRingEquiv
      commutes' := hfixB }
  refine ⟨sigma, ?_⟩
  intro x
  change s (algebraMap (Hsub p q) (T p q) x) = algebraMap (Hsub p q) (T p q) (tau x)
  rw [← hHmap, ← hHmap]
  have hx := congrArg (fun u : HT ≃ₐ[F p] HT => ((u (eH x) : HT) : T p q)) hs
  rw [IntermediateField.restrictRestrictAlgEquivMapHom_apply] at hx
  simpa only [tauH, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] using hx

end Catalan.A3
end
end


-- Catalan.Density.DensityTheorem
section
open NumberField
noncomputable section
namespace Catalan.A3

lemma exists_arithmeticFrob_nonzero_power
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (q : ℕ) (hq : q.Prime) (σ : L ≃ₐ[ℚ] L) (hne : σ ≠ 1) (hpow : σ ^ q = 1)
    (hcentral : ∀ τ : L ≃ₐ[ℚ] L, τ * σ = σ * τ → τ ^ q = 1)
    (S : Finset ℕ) :
    ∃ ell : ℕ, ell.Prime ∧ ell ∉ S ∧
      ∃ (P : Ideal (𝓞 L)) (a : ℕ), 0 < a ∧ a < q ∧ IsArithmeticFrob ell P (σ ^ a) := by
  obtain ⟨ell, hell, havoid, P, hmax, hbot, hmem, hunram, hpres⟩ :=
    exists_unramified_preserved_prime L q hq σ hne hpow S
  obtain ⟨ρ, hρ⟩ := exists_arithmeticFrob_at_unramified_prime L ell hell P hmax hbot hmem hunram
  obtain ⟨a, ha0, haq, ha⟩ := arithmeticFrob_nonzero_power_of_prime_centralizer
    L q hq σ hne hpow hcentral ell hell P hpres ρ hρ
  exact ⟨ell, hell, havoid, P, a, ha0, haq, ha⟩

end Catalan.A3
namespace Catalan

lemma densityInput (p q : ℕ) : DensityInput p q := by
  intro hadm σ hσ
  have instNumberFieldT : NumberField (A3.T p q) :=
    A3.numberField_T p q (hadm.hq.odd_of_ne_two hadm.hq2)
  have instGaloisT : IsGalois ℚ (A3.T p q) := A3.isGalois_T_rat p q hadm.hp.pos hadm.hq.pos
  obtain ⟨ell, hell, havoid, P, a, ha0, haq, ha⟩ :=
    A3.exists_arithmeticFrob_nonzero_power (A3.T p q) q hadm.hq σ hσ.ne_one hσ.pow_eq_one
      hσ.centralizer_exponent {p, q}
  have hne : ell ≠ p ∧ ell ≠ q := by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using havoid
  exact ⟨ell, hell, hne.1, hne.2, P, a, ha0, haq, ha⟩

end Catalan
end
end


-- Catalan.Density.KummerResidue
section
open NumberField
noncomputable section
namespace Catalan.A3

lemma kummerFunctional_zero_of_residue_power
    (p q : ℕ) [Fact q.Prime] (hq : Odd q)
    (ell : ℕ) (hell : ell.Prime) (hqell : q ≠ ell)
    (P : Ideal (𝓞 (T p q))) (sigmaB : T p q ≃ₐ[Bsub p q] T p q)
    (hfrob : IsArithmeticFrob ell P (sigmaB.restrictScalars ℚ))
    (u : (𝓞 (F p))ˣ)
    (hres : ∃ v : (𝓞 (F p) ⧸ P.under (𝓞 (F p)))ˣ,
      v ^ q = Units.map (Ideal.Quotient.mk (P.under (𝓞 (F p)))).toMonoidHom u) :
    kummerFunctional p q (restrictTToM p q sigmaB) (UnitQuotient.powerClass q u) = 0 := by
  have instNumberFieldT : NumberField (T p q) := numberField_T p q hq
  have hqprime : q.Prime := Fact.out
  let uB : (𝓞 (Bsub p q))ˣ := Units.map
    (algebraMap (𝓞 (F p)) (𝓞 (Bsub p q))).toMonoidHom u
  let uT : (𝓞 (T p q))ˣ := Units.map
    (algebraMap (𝓞 (F p)) (𝓞 (T p q))).toMonoidHom u
  let r : T p q := algebraMap (Msub p q) (T p q) (unitRoot p q hqprime.pos u)
  have hr : r ^ q = ((uT : 𝓞 (T p q)) : T p q) := by
    change (algebraMap (Msub p q) (T p q) (unitRoot p q hqprime.pos u)) ^ q =
      algebraMap (F p) (T p q) ((u : 𝓞 (F p)) : F p)
    rw [← map_pow, unitRoot_pow]
    exact (IsScalarTower.algebraMap_apply (F p) (Msub p q) (T p q) _).symm
  obtain ⟨rO, hrOcoe, hrO⟩ := Kummer.exists_integralUnit_of_field_root
    (T p q) q hqprime.pos uT r hr
  obtain ⟨zetaO, hzetaOcoe, _⟩ := Kummer.exists_integralUnit_of_field_root
    (Bsub p q) q hqprime.pos 1 (kummerZeta p q)
    (by simpa using (kummerZeta_spec p q hqprime.pos).pow_eq_one)
  have hzetaF : IsPrimitiveRoot
      (algebraMap (𝓞 (Bsub p q)) (Bsub p q) (zetaO : 𝓞 (Bsub p q))) q := by
    change IsPrimitiveRoot (((zetaO : 𝓞 (Bsub p q)) : Bsub p q)) q
    rw [hzetaOcoe]
    exact kummerZeta_spec p q hqprime.pos
  have hzeta : IsPrimitiveRoot (zetaO : 𝓞 (Bsub p q)) q :=
    hzetaF.of_map_of_injective RingOfIntegers.coe_injective
  have hcard : Nat.card (𝓞 (Bsub p q) ⧸ P.under (𝓞 (Bsub p q))) = ell :=
    card_quotient_under_of_arithmeticFrob_fixes (Bsub p q) (T p q) ell hell P
      (sigmaB.restrictScalars ℚ) hfrob (fun x => sigmaB.commutes x)
  have hrB : rO ^ q = Units.map
      (algebraMap (𝓞 (Bsub p q)) (𝓞 (T p q))).toMonoidHom uB := by
    rw [hrO]
    apply Units.ext
    change algebraMap (𝓞 (F p)) (𝓞 (T p q)) (u : 𝓞 (F p)) =
      algebraMap (𝓞 (Bsub p q)) (𝓞 (T p q))
        (algebraMap (𝓞 (F p)) (𝓞 (Bsub p q)) (u : 𝓞 (F p)))
    exact IsScalarTower.algebraMap_apply _ _ _ _
  have hresB := Kummer.residue_power_map_tower
    (𝓞 (F p)) (𝓞 (Bsub p q)) (𝓞 (T p q)) q P u hres
  have hfix := Kummer.integral_root_fixed_of_residue_power (Bsub p q) (T p q)
    q ell hqprime hell hqell P hfrob.1 hfrob.2.2.1 hcard sigmaB
    (fun x => hfrob.2.2.2.2.2.2 x) zetaO hzeta uB rO hrB hresB
  have hfixT : sigmaB r = r := by
    have h := congrArg (fun x : 𝓞 (T p q) => (x : T p q)) hfix
    change sigmaB ((rO : 𝓞 (T p q)) : T p q) = ((rO : 𝓞 (T p q)) : T p q) at h
    simpa only [hrOcoe] using h
  apply (kummerFunctional_apply_eq_zero_iff p q (restrictTToM p q sigmaB) u).mpr
  apply (kummerValue_eq_one_iff p q (restrictTToM p q sigmaB) u).mpr
  apply (algebraMap (Msub p q) (T p q)).injective
  rw [restrictTToM_commutes]
  exact hfixT

end Catalan.A3
end
end


-- Catalan.Density.HRestriction
section
noncomputable section
namespace Catalan.A3
variable (p q : ℕ) [Fact q.Prime]
noncomputable local instance instanceHRestriction1TGalCommGroup :
    CatalanProofSupport.instanceType (@TGalCommGroup) := @TGalCommGroup

noncomputable local instance instanceHRestriction2TGalModule :
    CatalanProofSupport.instanceType (@TGalModule) := @TGalModule

noncomputable local instance instanceHRestriction3HGalCommGroup :
    CatalanProofSupport.instanceType (@HGalCommGroup) := @HGalCommGroup

noncomputable local instance instanceHRestriction4HGalModule :
    CatalanProofSupport.instanceType (@HGalModule) := @HGalModule


lemma TToHLinear_surjective (hq : Odd q) : Function.Surjective (TToHLinear p q) := by
  intro tau
  obtain ⟨sigma, hsigma⟩ := exists_T_lift_H p q hq (Additive.toMul tau)
  refine ⟨Additive.ofMul sigma, ?_⟩
  apply Additive.toMul.injective
  change restrictTToH p q sigma = Additive.toMul tau
  apply AlgEquiv.ext
  intro x
  apply (algebraMap (Hsub p q) (T p q)).injective
  rw [restrictTToH_commutes, hsigma]

end Catalan.A3
end
end


-- Catalan.Density.UnitResidueInjective
section
open NumberField
noncomputable section
namespace Catalan.A3
variable (p q : ℕ) [Fact q.Prime]
noncomputable local instance instanceUnitResidueInjective1KummerGalCommGroup :
    CatalanProofSupport.instanceType (@kummerGalCommGroup) := @kummerGalCommGroup

noncomputable local instance instanceUnitResidueInjective2KummerGalModule :
    CatalanProofSupport.instanceType (@kummerGalModule) := @kummerGalModule


private lemma functional_zero_of_nonzero_power
    (sigma : Msub p q ≃ₐ[Bsub p q] Msub p q)
    (z : UnitQuotient.PowerQuotient (𝓞 (F p))ˣ q)
    (a : ℕ) (ha0 : 0 < a) (haq : a < q)
    (hz : kummerFunctional p q (sigma ^ a) z = 0) :
    kummerFunctional p q sigma z = 0 := by
  have hm := congrArg (fun f : Module.Dual (ZMod q)
      (UnitQuotient.PowerQuotient (𝓞 (F p))ˣ q) => f z)
    ((kummerPairing p q).toAddMonoidHom.map_nsmul a (Additive.ofMul sigma))
  change kummerFunctional p q (sigma ^ a) z = a • kummerFunctional p q sigma z at hm
  have ha : (a : ZMod q) ≠ 0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt ha0 haq ((ZMod.natCast_eq_zero_iff a q).mp h)
  have hmzero : (a : ZMod q) * kummerFunctional p q sigma z = 0 := by
    simpa only [nsmul_eq_mul] using hm.symm.trans hz
  exact (mul_eq_zero.mp hmzero).resolve_left ha

lemma unit_qth_power_of_cyclic_prime_residues
    (hp : 0 < p) (hq : Odd q) (gamma : G p (F p))
    (tau : Msub p q ≃ₐ[Bsub p q] Msub p q)
    (hcyc : Function.Surjective
      (LinearMap.toSpanSingleton (Polynomial (ZMod q))
        (Module.AEval' ((UnitModule.unitRepresentation p (F p) q).dual gamma))
        (Module.AEval'.of ((UnitModule.unitRepresentation p (F p) q).dual gamma)
          (kummerFunctional p q tau))))
    (sigmaB : T p q ≃ₐ[Bsub p q] T p q) (rho : Msub p q ≃ₐ[ℚ] Msub p q)
    (hM : restrictTToM p q sigmaB = conjugateKummer p q hp rho tau)
    (ell : ℕ) (hell : ell.Prime) (hqell : q ≠ ell)
    (P : Ideal (𝓞 (T p q))) (a : ℕ) (ha0 : 0 < a) (haq : a < q)
    (hfrob : IsArithmeticFrob ell P ((sigmaB.restrictScalars ℚ) ^ a))
    (u : (𝓞 (F p))ˣ)
    (hres : ∀ g : G p (F p), ∃ v : (𝓞 (F p) ⧸ P.under (𝓞 (F p)))ˣ,
      v ^ q = Units.map (Ideal.Quotient.mk (P.under (𝓞 (F p)))).toMonoidHom
        (Circular.unitAction p (F p) g u)) :
    ∃ v : (𝓞 (F p))ˣ, v ^ q = u := by
  have hfrob' : IsArithmeticFrob ell P ((sigmaB ^ a).restrictScalars ℚ) := by
    have heq : (sigmaB ^ a).restrictScalars ℚ = (sigmaB.restrictScalars ℚ) ^ a :=
      (AlgEquiv.restrictScalarsHom ℚ).map_pow sigmaB a
    rw [heq]
    exact hfrob
  have hz : UnitQuotient.powerClass q u = 0 := by
    apply unit_class_eq_zero_of_conjugate_cyclic_functional p q hp gamma tau hcyc rho
    intro g
    change kummerFunctional p q (conjugateKummer p q hp rho tau)
      (UnitQuotient.powerMap q (Circular.unitAction p (F p) g) (UnitQuotient.powerClass q u)) = 0
    rw [UnitQuotient.powerMap_apply]
    have hg := kummerFunctional_zero_of_residue_power p q hq ell hell hqell P
      (sigmaB ^ a) hfrob' (Circular.unitAction p (F p) g u) (hres g)
    rw [map_pow] at hg
    have hg' := functional_zero_of_nonzero_power p q (restrictTToM p q sigmaB)
      (UnitQuotient.powerClass q (Circular.unitAction p (F p) g u)) a ha0 haq hg
    simpa only [hM] using hg'
  change (QuotientGroup.mk u : (𝓞 (F p))ˣ ⧸ UnitQuotient.qPowers (𝓞 (F p))ˣ q) = 1 at hz
  exact (QuotientGroup.eq_one_iff u).mp hz

end Catalan.A3
end
end

