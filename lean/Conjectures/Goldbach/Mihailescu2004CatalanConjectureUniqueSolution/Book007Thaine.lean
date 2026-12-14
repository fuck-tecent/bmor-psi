import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book006Runge

-- Catalan.CaseOne.CircularStability
section
open NumberField
noncomputable section
namespace Catalan.Circular
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma circularUnits_stable (τ : G p K) (u : (𝓞 K)ˣ)
    (hu : u ∈ circularUnits p K) : unitAction p K τ u ∈ circularUnits p K := by
  have hle : circularUnits p K ≤ (circularUnits p K).comap (unitAction p K τ) := by
    apply (Subgroup.closure_le _).mpr
    intro v hv
    change unitAction p K τ v ∈ circularUnits p K
    apply Subgroup.subset_closure
    rcases hv with hv | ⟨a, b, hv⟩
    · left
      change IsOfFinOrder (unitAction p K τ v)
      obtain ⟨n, hn, hvn⟩ := isOfFinOrder_iff_pow_eq_one.mp (show IsOfFinOrder v from hv)
      apply isOfFinOrder_iff_pow_eq_one.mpr
      refine ⟨n, hn, ?_⟩
      rw [← map_pow, hvn, map_one]
    · obtain ⟨g, rfl⟩ := (σ_bijective p K).surjective τ
      refine Or.inr ⟨g * a, g * b, ?_⟩
      have hindex (c : (ZMod p)ˣ) :
          σ p K g (ζ p K ^ (c : ZMod p).val) = ζ p K ^ ((g * c : (ZMod p)ˣ) : ZMod p).val := by
        rw [← σ_apply_ζ p K c, ← σ_apply_ζ p K (g * c), σ_mul]
        rfl
      rw [unitAction_coe, hv, map_div₀, map_sub, map_one, map_sub, map_one,
        hindex, hindex]
  exact hle hu

lemma primaryCircularUnits_stable (q : ℕ) (hq : 0 < q) (τ : G p K) (u : (𝓞 K)ˣ)
    (hu : u ∈ primaryCircularUnits p K q) :
    unitAction p K τ u ∈ primaryCircularUnits p K q := by
  refine ⟨circularUnits_stable p K τ u hu.1, ?_⟩
  exact UnitQuotient.primaryUnits_map (𝓞 K) (𝓞 K) q hq
    (RingOfIntegers.mapRingHom τ.toRingEquiv.toRingHom) u hu.2

end Catalan.Circular
end
end


-- Catalan.CaseOne.PowerImage
section
noncomputable section
namespace Catalan.UnitQuotient
variable (B : Type*) [CommGroup B] (q : ℕ)

noncomputable def powerImage (C : Subgroup B) : Submodule (ZMod q) (PowerQuotient B q) :=
  LinearMap.range (powerMap q C.subtype)

lemma mem_powerImage_iff (C : Subgroup B) (v : PowerQuotient B q) :
    v ∈ powerImage B q C ↔ ∃ c : B, c ∈ C ∧ powerClass q c = v := by
  constructor
  · intro hv
    obtain ⟨w, hw⟩ := (LinearMap.mem_range.mp hv)
    induction w using QuotientGroup.induction_on with
    | _ c =>
      refine ⟨(c : B), c.property, ?_⟩
      exact (powerMap_apply q C.subtype c).symm.trans hw
  · rintro ⟨c, hc, rfl⟩
    change powerClass q c ∈ LinearMap.range (powerMap q C.subtype)
    refine ⟨powerClass q ⟨c, hc⟩, ?_⟩
    rw [powerMap_apply]
    rfl

lemma powerImage_inf_eq_iff (C H : Subgroup B) (hpow : qPowers B q ≤ H) :
    powerImage B q (C ⊓ H) = powerImage B q C ↔ C ≤ H := by
  constructor
  · intro himage c hc
    have hcimage : powerClass q c ∈ powerImage B q C :=
      (mem_powerImage_iff B q C (powerClass q c)).mpr ⟨c, hc, rfl⟩
    rw [← himage] at hcimage
    obtain ⟨d, hd, hclass⟩ :=
      (mem_powerImage_iff B q (C ⊓ H) (powerClass q c)).mp hcimage
    have hquot : QuotientGroup.mk d = QuotientGroup.mk c :=
      congrArg Additive.toMul hclass
    have hrel : QuotientGroup.mk (c * d⁻¹) = (1 : B ⧸ qPowers B q) := by
      calc
        QuotientGroup.mk (c * d⁻¹) = QuotientGroup.mk c * (QuotientGroup.mk d)⁻¹ := by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        _ = QuotientGroup.mk d * (QuotientGroup.mk d)⁻¹ := by rw [hquot]
        _ = 1 := by simp
    have hrel' : c * d⁻¹ ∈ qPowers B q :=
      (QuotientGroup.eq_one_iff (c * d⁻¹)).mp hrel
    have hcH : c * d⁻¹ ∈ H := hpow hrel'
    have hdH : d ∈ H := (Subgroup.mem_inf.mp hd).2
    simpa [inv_mul_cancel] using H.mul_mem hcH hdH
  · intro hCH
    rw [inf_eq_left.mpr hCH]

end Catalan.UnitQuotient
end
end


-- Catalan.CaseOne.CircularModule
section
open NumberField
noncomputable section
namespace Catalan.UnitModule
open UnitQuotient
variable (p : ℕ) (K : Type*) [Field K] [NumberField K] (q : ℕ)

def stableUnitImage (S : Subgroup (𝓞 K)ˣ)
    (hS : ∀ τ : G p K, ∀ u ∈ S, Circular.unitAction p K τ u ∈ S) :
    Submodule (MonoidAlgebra (ZMod q) (G p K)) (UnitPowerModule p K q) :=
  Subrepresentation.asSubmodule
    { toSubmodule := powerImage (𝓞 K)ˣ q S
      apply_mem_toSubmodule := by
        intro τ v hv
        obtain ⟨u, hu, rfl⟩ := (mem_powerImage_iff (𝓞 K)ˣ q S v).mp hv
        apply (mem_powerImage_iff (𝓞 K)ˣ q S _).mpr
        exact ⟨Circular.unitAction p K τ u, hS τ u hu,
          (powerMap_apply q (Circular.unitAction p K τ) u).symm⟩ }

lemma mem_stableUnitImage_iff (S : Subgroup (𝓞 K)ˣ)
    (hS : ∀ τ : G p K, ∀ u ∈ S, Circular.unitAction p K τ u ∈ S)
    (v : UnitPowerModule p K q) :
    v ∈ stableUnitImage p K q S hS ↔ ∃ u : (𝓞 K)ˣ, u ∈ S ∧ unitClass p K q u = v := by
  exact mem_powerImage_iff (𝓞 K)ˣ q S v

variable [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]

def circularImage : Submodule (MonoidAlgebra (ZMod q) (G p K)) (UnitPowerModule p K q) :=
  stableUnitImage p K q (Circular.circularUnits p K) (Circular.circularUnits_stable p K)

def primaryCircularImage (hq : 0 < q) :
    Submodule (MonoidAlgebra (ZMod q) (G p K)) (UnitPowerModule p K q) :=
  stableUnitImage p K q (Circular.primaryCircularUnits p K q)
    (Circular.primaryCircularUnits_stable p K q hq)

lemma primaryCircularImage_le (hq : 0 < q) :
    primaryCircularImage p K q hq ≤ circularImage p K q := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := (mem_stableUnitImage_iff p K q _ _ v).mp hv
  exact (mem_stableUnitImage_iff p K q _ _ _).mpr ⟨u, hu.1, rfl⟩

lemma primaryCircularImage_ne (hq : q.Prime) (hqp : q < p) :
    primaryCircularImage p K q hq.pos ≠ circularImage p K q := by
  intro heq
  have himage : powerImage (𝓞 K)ˣ q
      (Circular.circularUnits p K ⊓ primaryUnits (𝓞 K) q) =
      powerImage (𝓞 K)ˣ q (Circular.circularUnits p K) := by
    apply Submodule.ext
    intro v
    exact SetLike.ext_iff.mp heq v
  have hle := (powerImage_inf_eq_iff (𝓞 K)ˣ q (Circular.circularUnits p K)
    (primaryUnits (𝓞 K) q) (qPowers_le_primaryUnits (𝓞 K) q)).mp himage
  apply Circular.primaryCircularUnits_ne p K q hq hqp
  exact inf_eq_left.mpr hle

lemma primaryCircularImage_lt (hq : q.Prime) (hqp : q < p) :
    primaryCircularImage p K q hq.pos < circularImage p K q :=
  lt_of_le_of_ne (primaryCircularImage_le p K q hq.pos)
    (primaryCircularImage_ne p K q hq hqp)

end Catalan.UnitModule
end
end


-- Catalan.CaseOne.ProductAnn
section
noncomputable section
namespace Catalan.UnitReduction

lemma annihilator_sup_eq_top_of_cyclic_prod
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (hcyc : ∃ v : M × N, Function.Surjective (LinearMap.toSpanSingleton R (M × N) v)) :
    Module.annihilator R M ⊔ Module.annihilator R N = ⊤ := by
  obtain ⟨v, hsurj⟩ := hcyc
  rcases v with ⟨vM, vN⟩
  obtain ⟨a, ha⟩ := hsurj (vM, 0)
  obtain ⟨b, hb⟩ := hsurj (0, vN)
  change a • (vM, vN) = (vM, 0) at ha
  change b • (vM, vN) = (0, vN) at hb
  have haM : a • vM = vM := congrArg Prod.fst ha
  have haN : a • vN = 0 := congrArg Prod.snd ha
  have hbM : b • vM = 0 := congrArg Prod.fst hb
  have hbN : b • vN = vN := congrArg Prod.snd hb
  have hleft : (1 - a : R) ∈ Module.annihilator R M := by
    apply Module.mem_annihilator.mpr
    intro m
    obtain ⟨c, hc⟩ := hsurj (m, 0)
    change c • (vM, vN) = (m, 0) at hc
    have hcm : c • vM = m := congrArg Prod.fst hc
    have hzero : (1 - a : R) • vM = 0 := by
      rw [sub_smul, one_smul, haM, sub_self]
    rw [← hcm, smul_smul, mul_comm, ← smul_smul, hzero, smul_zero]
  have hright : a ∈ Module.annihilator R N := by
    apply Module.mem_annihilator.mpr
    intro n
    obtain ⟨c, hc⟩ := hsurj (0, n)
    change c • (vM, vN) = (0, n) at hc
    have hcn : c • vN = n := congrArg Prod.snd hc
    have hzero : a • vN = 0 := haN
    rw [← hcn, smul_smul, mul_comm, ← smul_smul, hzero, smul_zero]
  apply (Ideal.eq_top_iff_one _).mpr
  have h1 : (1 - a : R) ∈ Module.annihilator R M ⊔ Module.annihilator R N :=
    Submodule.mem_sup_left hleft
  have h2 : a ∈ Module.annihilator R M ⊔ Module.annihilator R N :=
    Submodule.mem_sup_right (show a ∈ Module.annihilator R N from hright)
  convert Submodule.add_mem _ h1 h2 using 1 <;> ring

lemma annihilator_prod_eq_mul_of_cyclic_prod
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (hcyc : ∃ v : M × N, Function.Surjective (LinearMap.toSpanSingleton R (M × N) v)) :
    Module.annihilator R (M × N) = Module.annihilator R M * Module.annihilator R N := by
  have hsup : Module.annihilator R M ⊔ Module.annihilator R N = ⊤ :=
    annihilator_sup_eq_top_of_cyclic_prod hcyc
  rw [Module.annihilator_prod]
  exact (Ideal.mul_eq_inf_of_coprime hsup).symm

end Catalan.UnitReduction
end
end


-- Catalan.CaseOne.Filtration
section
noncomputable section
namespace Catalan.UnitReduction
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [IsSemisimpleModule R M]

lemma submodule_cyclic_of_semisimple
    (hcyc : ∃ v : M, Function.Surjective (LinearMap.toSpanSingleton R M v))
    (P : Submodule R M) :
    ∃ v : P, Function.Surjective (LinearMap.toSpanSingleton R P v) := by
  obtain ⟨v, hv⟩ := hcyc
  obtain ⟨Q, hPQ⟩ := exists_isCompl P
  let proj : M →ₗ[R] P := P.projectionOnto Q hPQ
  let w : P := proj v
  refine ⟨w, ?_⟩
  have hproj : Function.Surjective proj := P.projectionOnto_surjective hPQ
  intro x
  obtain ⟨m, hm⟩ := hproj x
  obtain ⟨r, hr⟩ := hv m
  refine ⟨r, ?_⟩
  change r • proj v = x
  change r • v = m at hr
  rw [← proj.map_smul, hr, hm]

lemma annihilator_quotient_sup_of_cyclic_semisimple
    (hcyc : ∃ v : M, Function.Surjective (LinearMap.toSpanSingleton R M v))
    (P : Submodule R M) :
    Module.annihilator R (M ⧸ P) ⊔ Module.annihilator R P = ⊤ := by
  obtain ⟨v, hv⟩ := hcyc
  obtain ⟨Q, hPQ⟩ := exists_isCompl P
  let qeq : (M ⧸ P) ≃ₗ[R] Q := P.quotientEquivOfIsCompl Q hPQ
  let e : ((M ⧸ P) × P) ≃ₗ[R] M :=
    (qeq.prodCongr (LinearEquiv.refl R P)).trans
      ((LinearEquiv.prodComm R Q P).trans (P.prodEquivOfIsCompl Q hPQ))
  have hprod : ∃ w : (M ⧸ P) × P,
      Function.Surjective (LinearMap.toSpanSingleton R ((M ⧸ P) × P) w) := by
    refine ⟨e.symm v, ?_⟩
    intro x
    obtain ⟨r, hr⟩ := hv (e x)
    refine ⟨r, ?_⟩
    change r • e.symm v = x
    change r • v = e x at hr
    rw [← e.symm.map_smul, hr, e.symm_apply_apply]
  exact annihilator_sup_eq_top_of_cyclic_prod hprod

lemma annihilator_eq_mul_quotient_of_cyclic_semisimple
    (hcyc : ∃ v : M, Function.Surjective (LinearMap.toSpanSingleton R M v))
    (P : Submodule R M) :
    Module.annihilator R M = Module.annihilator R (M ⧸ P) * Module.annihilator R P := by
  obtain ⟨v, hv⟩ := hcyc
  obtain ⟨Q, hPQ⟩ := exists_isCompl P
  let qeq : (M ⧸ P) ≃ₗ[R] Q := P.quotientEquivOfIsCompl Q hPQ
  let e : ((M ⧸ P) × P) ≃ₗ[R] M :=
    (qeq.prodCongr (LinearEquiv.refl R P)).trans
      ((LinearEquiv.prodComm R Q P).trans (P.prodEquivOfIsCompl Q hPQ))
  have hprod : ∃ w : (M ⧸ P) × P,
      Function.Surjective (LinearMap.toSpanSingleton R ((M ⧸ P) × P) w) := by
    refine ⟨e.symm v, ?_⟩
    intro x
    obtain ⟨r, hr⟩ := hv (e x)
    refine ⟨r, ?_⟩
    change r • e.symm v = x
    change r • v = e x at hr
    rw [← e.symm.map_smul, hr, e.symm_apply_apply]
  rw [← e.annihilator_eq]
  exact annihilator_prod_eq_mul_of_cyclic_prod hprod

end Catalan.UnitReduction
end
end


-- Catalan.CaseOne.ThreeStep
section
noncomputable section
namespace Catalan.UnitReduction
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [IsSemisimpleModule R M]

lemma three_step_annihilator_pairwise
    (hcyc : ∃ v : M, Function.Surjective (LinearMap.toSpanSingleton R M v))
    (P W : Submodule R M) (hPW : P ≤ W) :
    (Module.annihilator R (M ⧸ W) ⊔ Module.annihilator R (W ⧸ P.comap W.subtype) = ⊤) ∧
    (Module.annihilator R (M ⧸ W) ⊔ Module.annihilator R P = ⊤) ∧
    (Module.annihilator R (W ⧸ P.comap W.subtype) ⊔ Module.annihilator R P = ⊤) := by
  have hWcyc := submodule_cyclic_of_semisimple hcyc W
  have hPann : Module.annihilator R (P.comap W.subtype) = Module.annihilator R P :=
    (Submodule.comapSubtypeEquivOfLe hPW).annihilator_eq
  have hinner := annihilator_eq_mul_quotient_of_cyclic_semisimple hWcyc (P.comap W.subtype)
  rw [hPann] at hinner
  have houter := annihilator_quotient_sup_of_cyclic_semisimple hcyc W
  rw [hinner] at houter
  refine ⟨?_, ?_, ?_⟩
  · exact top_unique (houter.symm.trans_le (sup_le_sup_left Ideal.mul_le_left _))
  · exact top_unique (houter.symm.trans_le (sup_le_sup_left Ideal.mul_le_right _))
  · simpa only [hPann] using
      annihilator_quotient_sup_of_cyclic_semisimple hWcyc (P.comap W.subtype)

lemma three_step_annihilator_product
    (hcyc : ∃ v : M, Function.Surjective (LinearMap.toSpanSingleton R M v))
    (P W : Submodule R M) (hPW : P ≤ W) :
    Module.annihilator R M =
      Module.annihilator R (M ⧸ W) * Module.annihilator R (W ⧸ P.comap W.subtype) *
        Module.annihilator R P := by
  have hWcyc := submodule_cyclic_of_semisimple hcyc W
  have hPann : Module.annihilator R (P.comap W.subtype) = Module.annihilator R P :=
    (Submodule.comapSubtypeEquivOfLe hPW).annihilator_eq
  rw [annihilator_eq_mul_quotient_of_cyclic_semisimple hcyc W,
    annihilator_eq_mul_quotient_of_cyclic_semisimple hWcyc (P.comap W.subtype),
    hPann, mul_assoc]

end Catalan.UnitReduction
end
end


-- Catalan.CaseOne.RepresentationCyclic
section
noncomputable section
namespace Catalan.UnitReduction

lemma representation_cyclic_of_polynomial_cyclic
    {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (g : G)
    (h : ∃ v : Module.AEval' (ρ g), Function.Surjective
      (LinearMap.toSpanSingleton (Polynomial k) (Module.AEval' (ρ g)) v)) :
    ∃ v : ρ.asModule, Function.Surjective
      (LinearMap.toSpanSingleton (MonoidAlgebra k G) ρ.asModule v) := by
  obtain ⟨v, hv⟩ := h
  let e := Module.AEval'.of (ρ g)
  refine ⟨ρ.asModuleEquiv.symm (e.symm v), ?_⟩
  intro w
  obtain ⟨P, hP⟩ := hv (e (ρ.asModuleEquiv w))
  refine ⟨Polynomial.aeval (MonoidAlgebra.single g (1 : k)) P, ?_⟩
  have hEval : ρ.asAlgebraHom (Polynomial.aeval (MonoidAlgebra.single g (1 : k)) P) =
      Polynomial.aeval (ρ g) P := by
    simpa only [Representation.asAlgebraHom_single_one] using
      (Polynomial.aeval_algHom_apply ρ.asAlgebraHom (MonoidAlgebra.single g (1 : k)) P).symm
  apply ρ.asModuleEquiv.injective
  rw [LinearMap.toSpanSingleton_apply, Representation.asModuleEquiv_map_smul,
    LinearEquiv.apply_symm_apply, hEval]
  rw [LinearMap.toSpanSingleton_apply] at hP
  have hback := congrArg e.symm hP
  simpa only [e, Module.AEval.of_symm_smul, LinearEquiv.symm_apply_apply, Module.End.smul_def]
    using hback

end Catalan.UnitReduction
end
end


-- Catalan.CaseOne.UnitCyclic
section
open NumberField
noncomputable section
namespace Catalan.UnitModule
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma unit_module_cyclic (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) (hq2 : q ≠ 2)
    (hqn : ¬ q ∣ Fintype.card (InfinitePlace K)) :
    ∃ v : UnitPowerModule p K q, Function.Surjective
      (LinearMap.toSpanSingleton (MonoidAlgebra (ZMod q) (G p K)) (UnitPowerModule p K q) v) := by
  obtain ⟨τ, hτ⟩ := exists_cyclotomic_generator p K
  apply UnitReduction.representation_cyclic_of_polynomial_cyclic (unitRepresentation p K q) τ
  exact UnitReduction.exists_cyclic_vector_of_squarefree_charpoly (unitRepresentation p K q τ)
    (unit_generator_charpoly_squarefree p K q hpq hq2 τ hτ hqn)

lemma unit_module_cyclic_of_solution (q : ℕ) [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) :
    ∃ v : UnitPowerModule p K q, Function.Surjective
      (LinearMap.toSpanSingleton (MonoidAlgebra (ZMod q) (G p K)) (UnitPowerModule p K q) v) := by
  obtain ⟨τ, hτ⟩ := exists_cyclotomic_generator p K
  apply UnitReduction.representation_cyclic_of_polynomial_cyclic (unitRepresentation p K q) τ
  exact UnitReduction.exists_cyclic_vector_of_squarefree_charpoly (unitRepresentation p K q τ)
    (unit_generator_charpoly_squarefree_of_solution p K q hp2 hq2 x y hx hy h τ hτ)

end Catalan.UnitModule
end
end


-- Catalan.CaseOne.UnitFiltration
section
open NumberField
noncomputable section
namespace Catalan.UnitModule
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
local instance filtrationGalComm : CommGroup (G p K) := cyclotomicGalCommGroup p K

def topUnitAnn (q : ℕ) : Ideal (MonoidAlgebra (ZMod q) (G p K)) :=
  Module.annihilator (MonoidAlgebra (ZMod q) (G p K))
    ((UnitPowerModule p K q) ⧸ circularImage p K q)

def middleUnitAnn (q : ℕ) (hq : 0 < q) : Ideal (MonoidAlgebra (ZMod q) (G p K)) :=
  Module.annihilator (MonoidAlgebra (ZMod q) (G p K))
    ((circularImage p K q) ⧸ (primaryCircularImage p K q hq).comap (circularImage p K q).subtype)

def bottomUnitAnn (q : ℕ) (hq : 0 < q) : Ideal (MonoidAlgebra (ZMod q) (G p K)) :=
  Module.annihilator (MonoidAlgebra (ZMod q) (G p K)) (primaryCircularImage p K q hq)

lemma unit_filtration_pairwise_of_solution (q : ℕ) [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) :
    (topUnitAnn p K q ⊔ middleUnitAnn p K q (Fact.out : q.Prime).pos = ⊤) ∧
    (topUnitAnn p K q ⊔ bottomUnitAnn p K q (Fact.out : q.Prime).pos = ⊤) ∧
    (middleUnitAnn p K q (Fact.out : q.Prime).pos ⊔ bottomUnitAnn p K q (Fact.out : q.Prime).pos = ⊤) := by
  have instSemi : IsSemisimpleModule (MonoidAlgebra (ZMod q) (G p K)) (UnitPowerModule p K q) :=
    unitPower_semisimple p K q (not_dvd_gal_card_of_solution p K q hp2 hq2 x y hx hy h)
  exact UnitReduction.three_step_annihilator_pairwise
    (unit_module_cyclic_of_solution p K q hp2 hq2 x y hx hy h)
    (primaryCircularImage p K q (Fact.out : q.Prime).pos) (circularImage p K q)
    (primaryCircularImage_le p K q (Fact.out : q.Prime).pos)

lemma unit_filtration_product_of_solution (q : ℕ) [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) :
    topUnitAnn p K q * middleUnitAnn p K q (Fact.out : q.Prime).pos *
      bottomUnitAnn p K q (Fact.out : q.Prime).pos = normPlusIdeal p K q := by
  have instSemi : IsSemisimpleModule (MonoidAlgebra (ZMod q) (G p K)) (UnitPowerModule p K q) :=
    unitPower_semisimple p K q (not_dvd_gal_card_of_solution p K q hp2 hq2 x y hx hy h)
  rw [← unit_annihilator_eq_normPlus_of_solution p K q hp2 hq2 x y hx hy h]
  exact (UnitReduction.three_step_annihilator_product
    (unit_module_cyclic_of_solution p K q hp2 hq2 x y hx hy h)
    (primaryCircularImage p K q (Fact.out : q.Prime).pos) (circularImage p K q)
    (primaryCircularImage_le p K q (Fact.out : q.Prime).pos)).symm

lemma middleUnitAnn_ne_top (q : ℕ) [Fact q.Prime] (hqp : q < p) :
    middleUnitAnn p K q (Fact.out : q.Prime).pos ≠ ⊤ := by
  intro htop
  have hsub : Subsingleton ((circularImage p K q) ⧸
      (primaryCircularImage p K q (Fact.out : q.Prime).pos).comap (circularImage p K q).subtype) :=
    (Module.annihilator_eq_top_iff).mp htop
  have hle : circularImage p K q ≤ primaryCircularImage p K q (Fact.out : q.Prime).pos := by
    intro v hv
    have hz : (Submodule.Quotient.mk (⟨v, hv⟩ : circularImage p K q) :
        (circularImage p K q) ⧸ (primaryCircularImage p K q (Fact.out : q.Prime).pos).comap
          (circularImage p K q).subtype) = 0 := Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero
      ((primaryCircularImage p K q (Fact.out : q.Prime).pos).comap (circularImage p K q).subtype)).mp hz
  exact (primaryCircularImage_lt p K q Fact.out hqp).not_ge hle

end Catalan.UnitModule
end
end


-- Catalan.Thaine.IntegralUnitPow
section
open NumberField
noncomputable section
namespace Catalan.UnitModule
open UnitQuotient
variable (p : ℕ) (K : Type*) [Field K] [NumberField K]

def integralUnitPow (u : (𝓞 K)ˣ) (Theta : R p K) : (𝓞 K)ˣ :=
  Theta.coeff.prod fun g m => (Circular.unitAction p K g u) ^ m

lemma map_integralUnitPow (u : (𝓞 K)ˣ) (Theta : R p K) :
    Units.map (algebraMap (𝓞 K) K).toMonoidHom (integralUnitPow p K u Theta) =
      upow p K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) Theta := by
  simp only [integralUnitPow, upow, map_finsuppProd, map_zpow]
  congr 1

lemma integralUnitPow_zero (u : (𝓞 K)ˣ) : integralUnitPow p K u 0 = 1 := by
  simp only [integralUnitPow, MonoidAlgebra.coeff_zero, Finsupp.prod_zero_index]

lemma integralUnitPow_add (u : (𝓞 K)ˣ) (Theta Psi : R p K) :
    integralUnitPow p K u (Theta + Psi) =
      integralUnitPow p K u Theta * integralUnitPow p K u Psi := by
  unfold integralUnitPow
  rw [MonoidAlgebra.coeff_add]
  exact Finsupp.prod_add_index' (fun _ => zpow_zero _)
    (fun _ _ _ => zpow_add _ _ _)

lemma integralUnitPow_single (u : (𝓞 K)ˣ) (g : G p K) (m : ℤ) :
    integralUnitPow p K u (MonoidAlgebra.single g m) =
      (Circular.unitAction p K g u) ^ m := by
  exact Finsupp.prod_single_index (zpow_zero _)

private lemma powerClass_mul {B : Type*} [CommGroup B] (q : ℕ) (u v : B) :
    powerClass q (u * v) = powerClass q u + powerClass q v :=
  (QuotientGroup.mk' (qPowers B q)).toAdditive.map_add
    (Additive.ofMul u) (Additive.ofMul v)

private lemma powerClass_zpow {B : Type*} [CommGroup B] (q : ℕ) (u : B) (m : ℤ) :
    powerClass q (u ^ m) = (m : ZMod q) • powerClass q u := by
  rw [Int.cast_smul_eq_zsmul]
  exact (QuotientGroup.mk' (qPowers B q)).toAdditive.map_zsmul m (Additive.ofMul u)

lemma powerClass_integralUnitPow (q : ℕ) (u : (𝓞 K)ˣ) (Theta : R p K) :
    powerClass q (integralUnitPow p K u Theta) =
      (unitRepresentation p K q).asAlgebraHom (Runge.reduceFull p K q Theta)
        (powerClass q u) := by
  refine MonoidAlgebra.induction_linear Theta ?_ ?_ ?_
  · rw [integralUnitPow_zero, map_zero, map_zero, LinearMap.zero_apply]
    rfl
  · intro A B hA hB
    rw [integralUnitPow_add, powerClass_mul, map_add, map_add, LinearMap.add_apply, hA, hB]
  · intro g m
    rw [integralUnitPow_single, powerClass_zpow]
    simp only [Runge.reduceFull, MonoidAlgebra.mapRingHom_single, Int.coe_castRingHom,
      Representation.asAlgebraHom_single, LinearMap.smul_apply]
    congr 1

end Catalan.UnitModule
end
end


-- Catalan.Density.Definitions
section
open NumberField
open Filter Topology

noncomputable section

namespace Catalan
namespace A3

abbrev Omega := AlgebraicClosure ℚ

def primitiveRoot (n : ℕ) : Omega :=
  Classical.epsilon (fun z : Omega => IsPrimitiveRoot z n)

def Fsub (p : ℕ) : IntermediateField ℚ Omega :=
  IntermediateField.adjoin ℚ
    ({primitiveRoot p + (primitiveRoot p)⁻¹} : Set Omega)

abbrev F (p : ℕ) := ↥(Fsub p)

def Bsub (p q : ℕ) : IntermediateField (F p) Omega :=
  IntermediateField.adjoin (F p) ({primitiveRoot q} : Set Omega)

def unitRadicals (p q : ℕ) : Set Omega :=
  {r | ∃ u : (𝓞 (F p))ˣ,
    r ^ q = algebraMap (F p) Omega (((u : 𝓞 (F p)) : F p))}

def Msub (p q : ℕ) : IntermediateField (F p) Omega :=
  Bsub p q ⊔ IntermediateField.adjoin (F p) (unitRadicals p q)

def integralAut {k L : Type*} [Field k] [Field L] [Algebra k L]
    (σ : L ≃ₐ[k] L) : 𝓞 L ≃+* 𝓞 L :=
  NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv

def PreservesPrime {k L : Type*} [Field k] [Field L] [Algebra k L]
    (σ : L ≃ₐ[k] L) (P : Ideal (𝓞 L)) : Prop :=
  ∀ x : 𝓞 L, integralAut σ x ∈ P ↔ x ∈ P

def InertiaTrivial (k L : Type*) [Field k] [Field L] [Algebra k L]
    (P : Ideal (𝓞 L)) : Prop :=
  ∀ σ : L ≃ₐ[k] L, PreservesPrime σ P →
    (∀ x : 𝓞 L, integralAut σ x - x ∈ P) → σ = 1

def UnramifiedAbelianQ (p q : ℕ)
    (J : IntermediateField (F p) Omega) : Prop :=
  FiniteDimensional (F p) J ∧
  IsGalois (F p) J ∧
  (∀ σ τ : J ≃ₐ[F p] J, σ * τ = τ * σ) ∧
  (∀ σ : J ≃ₐ[F p] J, σ ^ q = 1) ∧
  ∀ P : Ideal (𝓞 J), P.IsMaximal → P ≠ ⊥ →
    InertiaTrivial (F p) J P

def Hsub (p q : ℕ) : IntermediateField (F p) Omega :=
  sSup {J | UnramifiedAbelianQ p q J}

def Tsub (p q : ℕ) : IntermediateField (F p) Omega :=
  Hsub p q ⊔ Msub p q

abbrev T (p q : ℕ) := ↥(Tsub p q)

def IsArithmeticFrob {L : Type*} [Field L] [CharZero L]
    (ell : ℕ) (P : Ideal (𝓞 L)) (σ : L ≃ₐ[ℚ] L) : Prop :=
  P.IsMaximal ∧ P ≠ ⊥ ∧ (ell : 𝓞 L) ∈ P ∧
  Finite (𝓞 L ⧸ P) ∧
  InertiaTrivial ℚ L P ∧ PreservesPrime σ P ∧
  ∀ x : 𝓞 L, integralAut σ x - x ^ ell ∈ P

structure Admissible (p q : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hp2 : p ≠ 2
  hq2 : q ≠ 2
  hpq : p ≠ q
  hdegree : ¬ q ∣ (p - 1) / 2

structure Selector (p q : ℕ) (σ : T p q ≃ₐ[ℚ] T p q) : Prop where
  fixesBase : ∀ x : T p q, (x : Omega) ∈ Bsub p q → σ x = x
  ne_one : σ ≠ 1
  pow_eq_one : σ ^ q = 1
  centralizer_exponent :
    ∀ τ : T p q ≃ₐ[ℚ] T p q, τ * σ = σ * τ → τ ^ q = 1

end A3

def DensityInput (p q : ℕ) : Prop :=
  A3.Admissible p q →
  ∀ σ : A3.T p q ≃ₐ[ℚ] A3.T p q, A3.Selector p q σ →
    ∃ ell : ℕ, ell.Prime ∧ ell ≠ p ∧ ell ≠ q ∧
      ∃ P : Ideal (𝓞 (A3.T p q)), ∃ a : ℕ,
        0 < a ∧ a < q ∧ A3.IsArithmeticFrob ell P (σ ^ a)

namespace A3

theorem primitiveRoot_spec_of_exists (n : ℕ)
    (h : ∃ z : Omega, IsPrimitiveRoot z n) :
    IsPrimitiveRoot (primitiveRoot n) n := by
  exact Classical.epsilon_spec h

theorem primitiveRoot_spec (n : ℕ) (hn : 0 < n) :
    IsPrimitiveRoot (primitiveRoot n) n := by
  apply primitiveRoot_spec_of_exists n
  haveI : NeZero (n : ℚ) := ⟨by exact_mod_cast (Nat.ne_of_gt hn)⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot Omega n

theorem zeta_residue_pos (K : Type*) [Field K] [NumberField K] :
    0 < NumberField.dedekindZeta_residue K := by
  exact NumberField.dedekindZeta_residue_pos K

theorem zeta_right_pole (K : Type*) [Field K] [NumberField K] :
    Filter.Tendsto
      (fun s : ℝ => ((s : ℂ) - 1) * NumberField.dedekindZeta K (s : ℂ))
      (nhdsWithin 1 (Set.Ioi 1))
      (nhds (NumberField.dedekindZeta_residue K : ℂ)) := by
  exact NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K

end A3

end Catalan
end
end


-- Catalan.Density.BaseFields
section
noncomputable section
namespace Catalan.A3

local instance instAlgebraicOmega : Algebra.IsAlgebraic ℚ Omega :=
  AlgebraicClosure.isAlgebraic ℚ

instance instFiniteDimensionalF (p : ℕ) : FiniteDimensional ℚ (F p) := by
  unfold F Fsub
  apply IntermediateField.finiteDimensional_adjoin
  intro x _
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral

instance instNumberFieldF (p : ℕ) : NumberField (F p) := {}

instance instFiniteDimensionalB (p q : ℕ) : FiniteDimensional (F p) (Bsub p q) := by
  unfold Bsub
  apply IntermediateField.finiteDimensional_adjoin
  intro x _
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral.tower_top

instance instNumberFieldB (p q : ℕ) : NumberField (Bsub p q) := by
  have instFiniteRatB : FiniteDimensional ℚ (Bsub p q) :=
    FiniteDimensional.trans ℚ (F p) (Bsub p q)
  exact {}

end Catalan.A3
end
end


-- Catalan.Density.RealF
section
noncomputable section
namespace Catalan.A3

local instance instRealFAlgebraicOmega : Algebra.IsAlgebraic ℚ Omega :=
  AlgebraicClosure.isAlgebraic ℚ

lemma isTotallyReal_F (p : ℕ) (hp : 0 < p) : NumberField.IsTotallyReal (F p) := by
  apply (NumberField.isTotallyReal_iff_le_maximalRealSubfield
    (E := (Fsub p).toSubfield)).mpr
  let E : IntermediateField ℚ Omega :=
    (NumberField.maximalRealSubfield Omega).toIntermediateField (fun r => by simp)
  change Fsub p ≤ E
  rw [Fsub, IntermediateField.adjoin_le_iff]
  intro x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  change ∀ φ : Omega →+* ℂ,
    star (φ (primitiveRoot p + (primitiveRoot p)⁻¹)) =
      φ (primitiveRoot p + (primitiveRoot p)⁻¹)
  intro φ
  have hpow : (φ (primitiveRoot p)) ^ p = 1 := by
    rw [← map_pow, (primitiveRoot_spec p hp).pow_eq_one, map_one]
  have hnorm : ‖φ (primitiveRoot p)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hpow (Nat.ne_of_gt hp)
  have hstar : star (φ (primitiveRoot p)) = (φ (primitiveRoot p))⁻¹ :=
    (Complex.inv_eq_conj hnorm).symm
  simp only [map_add, map_inv₀, star_add, star_inv₀, hstar, inv_inv, add_comm]

end Catalan.A3
end
end


-- Catalan.Density.FStructure
section
noncomputable section
namespace Catalan.A3

private def fullField (p : ℕ) : IntermediateField ℚ Omega :=
  IntermediateField.adjoin ℚ {primitiveRoot p}

private lemma real_le_full (p : ℕ) : Fsub p ≤ fullField p := by
  rw [Fsub, IntermediateField.adjoin_le_iff]
  rintro x (rfl : x = _)
  have hz : primitiveRoot p ∈ fullField p := IntermediateField.subset_adjoin ℚ _ (by simp)
  exact (fullField p).add_mem hz ((fullField p).inv_mem hz)

private lemma cyclotomic_full (p : ℕ) (hp : 0 < p) :
    IsCyclotomicExtension {p} ℚ (fullField p) := by
  have instNonzeroP : NeZero p := ⟨hp.ne'⟩
  have instAlgebraicOmega : Algebra.IsAlgebraic ℚ Omega := AlgebraicClosure.isAlgebraic ℚ
  exact (primitiveRoot_spec p hp).intermediateField_adjoin_isCyclotomicExtension ℚ

private instance finite_full (p : ℕ) : FiniteDimensional ℚ (fullField p) := by
  have instAlgebraicOmega : Algebra.IsAlgebraic ℚ Omega := AlgebraicClosure.isAlgebraic ℚ
  apply IntermediateField.finiteDimensional_adjoin
  intro z _
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) z).isIntegral

private instance numberField_full (p : ℕ) : NumberField (fullField p) := {}

lemma isAbelianGalois_F (p : ℕ) (hp : 0 < p) : IsAbelianGalois ℚ (F p) := by
  have instCyclotomicFull : IsCyclotomicExtension {p} ℚ (fullField p) := cyclotomic_full p hp
  have instAbelianFull : IsAbelianGalois ℚ (fullField p) :=
    IsCyclotomicExtension.isAbelianGalois {p} ℚ (fullField p)
  let f : F p →ₐ[ℚ] fullField p := IntermediateField.inclusion (real_le_full p)
  exact IsAbelianGalois.of_algHom f

private lemma primitiveRoot_not_mem_real (p : ℕ) (hp : 2 < p) :
    primitiveRoot p ∉ Fsub p := by
  intro hz
  have instTotallyRealF : NumberField.IsTotallyReal (F p) := isTotallyReal_F p (by omega)
  let z : F p := ⟨primitiveRoot p, hz⟩
  have hzprim : IsPrimitiveRoot z p := by
    apply (IsPrimitiveRoot.coe_submonoidClass_iff).mp
    exact primitiveRoot_spec p (by omega)
  have hzero := NumberField.InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hp hzprim
  have hpos := (Module.finrank_pos : 0 < Module.finrank ℚ (F p))
  rw [NumberField.IsTotallyReal.finrank, hzero] at hpos
  omega

lemma finrank_F (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    Module.finrank ℚ (F p) = (p - 1) / 2 := by
  have instNonzeroP : NeZero p := ⟨hp.ne_zero⟩
  have instAlgebraicOmega : Algebra.IsAlgebraic ℚ Omega := AlgebraicClosure.isAlgebraic ℚ
  let E : IntermediateField (F p) Omega := IntermediateField.adjoin (F p) {primitiveRoot p}
  have hzint : IsIntegral (F p) (primitiveRoot p) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (primitiveRoot p)).isIntegral.tower_top
  have instFiniteE : FiniteDimensional (F p) E := IntermediateField.adjoin.finiteDimensional hzint
  let t : F p := ⟨primitiveRoot p + (primitiveRoot p)⁻¹,
    IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let P : Polynomial (F p) := Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + 1
  have hP2 : P.coeff 2 = 1 := by norm_num [P, Polynomial.coeff_one]
  have hPne : P ≠ 0 := by intro h; rw [h, Polynomial.coeff_zero] at hP2; exact zero_ne_one hP2
  have hPdeg : P.natDegree ≤ 2 := by
    dsimp [P]
    compute_degree
  have hPzero : Polynomial.aeval (primitiveRoot p) P = 0 := by
    have hz0 : primitiveRoot p ≠ 0 := (primitiveRoot_spec p hp.pos).ne_zero hp.ne_zero
    simp only [P, map_add, map_sub, map_pow, map_mul, map_one, Polynomial.aeval_X,
      Polynomial.aeval_C]
    change primitiveRoot p ^ 2 - (primitiveRoot p + (primitiveRoot p)⁻¹) * primitiveRoot p + 1 = 0
    field_simp
    ring
  have hle : Module.finrank (F p) E ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hzint]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd (F p) (primitiveRoot p) hPzero) hPne).trans hPdeg
  have hne : Module.finrank (F p) E ≠ 1 := by
    intro h1
    have hzbot := IntermediateField.finrank_adjoin_simple_eq_one_iff.mp h1
    obtain ⟨z, hz⟩ := IntermediateField.mem_bot.mp hzbot
    apply primitiveRoot_not_mem_real p (by have := hp.two_le; omega)
    rw [← hz]
    exact z.property
  have htwo : Module.finrank (F p) E = 2 := by
    have hpos := (Module.finrank_pos : 0 < Module.finrank (F p) E)
    omega
  have hE : E.restrictScalars ℚ = fullField p := by
    calc
      E.restrictScalars ℚ = Fsub p ⊔ fullField p :=
        IntermediateField.restrictScalars_adjoin_eq_sup ℚ (Fsub p) {primitiveRoot p}
      _ = fullField p := sup_eq_right.mpr (real_le_full p)
  have hdegree : Module.finrank ℚ E = p - 1 := by
    change Module.finrank ℚ (E.restrictScalars ℚ) = p - 1
    rw [hE]
    have instCyclotomicFull : IsCyclotomicExtension {p} ℚ (fullField p) := cyclotomic_full p hp.pos
    rw [IsCyclotomicExtension.Rat.finrank p, Nat.totient_prime hp]
  have hmul := Module.finrank_mul_finrank ℚ (F p) E
  rw [htwo, hdegree] at hmul
  omega

lemma gal_F_cyclic (p : ℕ) (hp : p.Prime) : IsCyclic (F p ≃ₐ[ℚ] F p) := by
  have instPrimeP : Fact p.Prime := ⟨hp⟩
  have instNonzeroP : NeZero p := ⟨hp.ne_zero⟩
  have instCyclotomicFull : IsCyclotomicExtension {p} ℚ (fullField p) := cyclotomic_full p hp.pos
  have instAbelianFull : IsAbelianGalois ℚ (fullField p) :=
    IsCyclotomicExtension.isAbelianGalois {p} ℚ (fullField p)
  have instAbelianF : IsAbelianGalois ℚ (F p) := isAbelianGalois_F p hp.pos
  let f : F p →ₐ[ℚ] fullField p := IntermediateField.inclusion (real_le_full p)
  let instAlgebraFfull : Algebra (F p) (fullField p) := f.toRingHom.toAlgebra
  have instTowerFfull : IsScalarTower ℚ (F p) (fullField p) :=
    IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have instCyclicFull : IsCyclic (fullField p ≃ₐ[ℚ] fullField p) :=
    (IsCyclotomicExtension.Rat.galEquivZMod p (fullField p)).isCyclic.mpr inferInstance
  exact isCyclic_of_surjective (AlgEquiv.restrictNormalHom (F p) :
    (fullField p ≃ₐ[ℚ] fullField p) →* (F p ≃ₐ[ℚ] F p))
    (AlgEquiv.restrictNormalHom_surjective (fullField p))

lemma card_gal_F (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card (F p ≃ₐ[ℚ] F p) = (p - 1) / 2 := by
  have instAbelianF : IsAbelianGalois ℚ (F p) := isAbelianGalois_F p hp.pos
  rw [IsGalois.card_aut_eq_finrank, finrank_F p hp hp2]

end Catalan.A3
end
end


-- Catalan.Density.NormalM
section
noncomputable section
namespace Catalan.A3

local instance instNormalMAlgebraicOmega : Algebra.IsAlgebraic ℚ Omega :=
  AlgebraicClosure.isAlgebraic ℚ

local instance instAlgebraicFOmega (p : ℕ) : Algebra.IsAlgebraic (F p) Omega :=
  Algebra.IsAlgebraic.tower_top (K := ℚ) (F p)

local instance instAlgClosureFOmega (p : ℕ) : IsAlgClosure (F p) Omega :=
  ⟨inferInstance, inferInstance⟩

lemma isCyclotomicExtension_Bsub (p q : ℕ) (hq : 0 < q) :
    IsCyclotomicExtension {q} (F p) (Bsub p q) := by
  let instNeZeroQ : NeZero q := ⟨Nat.ne_of_gt hq⟩
  exact (primitiveRoot_spec q hq).intermediateField_adjoin_isCyclotomicExtension (F p)

lemma isGalois_Bsub (p q : ℕ) (hq : 0 < q) :
    IsGalois (F p) (Bsub p q) := by
  let instCyclotomicB : IsCyclotomicExtension {q} (F p) (Bsub p q) :=
    isCyclotomicExtension_Bsub p q hq
  exact IsCyclotomicExtension.isGalois {q} (F p) (Bsub p q)

lemma isGalois_Msub (p q : ℕ) (hq : 0 < q) :
    IsGalois (F p) (Msub p q) := by
  let instGaloisB : IsGalois (F p) (Bsub p q) := isGalois_Bsub p q hq
  let instNormalRadicals :
      Normal (F p) (IntermediateField.adjoin (F p) (unitRadicals p q)) := by
    rw [IntermediateField.normal_iff_forall_map_le]
    intro σ
    rw [IntermediateField.adjoin_map]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨a, ⟨u, hu⟩, rfl⟩
    apply IntermediateField.subset_adjoin
    refine ⟨u, ?_⟩
    rw [← map_pow, hu, σ.commutes]
  let instNormalM : Normal (F p) (Msub p q) := by
    unfold Msub
    infer_instance
  exact isGalois_iff.mpr ⟨inferInstance, instNormalM⟩

end Catalan.A3
end
end


-- Catalan.Thaine.AuxiliaryGenerator
section
noncomputable section
namespace Catalan.Thaine

def auxiliaryRoot (p ell : ℕ) : A3.Bsub p ell :=
  ⟨A3.primitiveRoot ell, IntermediateField.subset_adjoin (A3.F p) _ (by simp)⟩

private lemma exists_ambient_auxiliary_action
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hpe : p ≠ ell)
    (s : (ZMod ell)ˣ) :
    ∃ sigma : A3.Omega ≃ₐ[ℚ] A3.Omega,
      sigma (A3.primitiveRoot p) = A3.primitiveRoot p ∧
      sigma (A3.primitiveRoot ell) = A3.primitiveRoot ell ^ (s : ZMod ell).val := by
  have instAuxAmbientNeP : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have instAuxAmbientNeEll : NeZero ell := ⟨(Fact.out : ell.Prime).ne_zero⟩
  have instAuxAmbientNeMul : NeZero (p * ell) := ⟨mul_ne_zero (NeZero.ne p) (NeZero.ne ell)⟩
  have instAuxAmbientAlgebraic : Algebra.IsAlgebraic ℚ A3.Omega := AlgebraicClosure.isAlgebraic ℚ
  have instAuxAmbientAlgClosure : IsAlgClosure ℚ A3.Omega := ⟨inferInstance, instAuxAmbientAlgebraic⟩
  have instAuxAmbientNormal : Normal ℚ A3.Omega := IsAlgClosure.normal ℚ A3.Omega
  let Cp : IntermediateField ℚ A3.Omega := IntermediateField.adjoin ℚ {A3.primitiveRoot p}
  let Ce : IntermediateField ℚ A3.Omega := IntermediateField.adjoin ℚ {A3.primitiveRoot ell}
  let M : IntermediateField ℚ A3.Omega := Cp ⊔ Ce
  have hcop : p.Coprime ell := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : ell.Prime)).mpr hpe
  have instAuxAmbientCycloM : IsCyclotomicExtension {p * ell} ℚ M := by
    let instAuxAmbientAlgebraCp : Algebra ℚ Cp := IntermediateField.algebra' Cp
    let instAuxAmbientAlgebraCe : Algebra ℚ Ce := IntermediateField.algebra' Ce
    let instAuxAmbientAlgebraM : Algebra ℚ M := IntermediateField.algebra' M
    have instAuxAmbientCycloP : IsCyclotomicExtension {p} ℚ Cp :=
      (A3.primitiveRoot_spec p (Fact.out : p.Prime).pos).intermediateField_adjoin_isCyclotomicExtension ℚ
    have instAuxAmbientCycloEll : IsCyclotomicExtension {ell} ℚ Ce :=
      (A3.primitiveRoot_spec ell (Fact.out : ell.Prime).pos).intermediateField_adjoin_isCyclotomicExtension ℚ
    have h := IntermediateField.isCyclotomicExtension_lcm_sup ℚ A3.Omega p ell Cp Ce
    rw [hcop.lcm_eq_mul] at h
    convert h using 1
  have instAuxAmbientNumberM : NumberField M := IsCyclotomicExtension.numberField {p * ell} ℚ M
  have hpM : A3.primitiveRoot p ∈ M :=
    (show Cp ≤ M from le_sup_left) (IntermediateField.subset_adjoin ℚ _ (by simp))
  have heM : A3.primitiveRoot ell ∈ M :=
    (show Ce ≤ M from le_sup_right) (IntermediateField.subset_adjoin ℚ _ (by simp))
  let b := Nat.chineseRemainder hcop 1 (s : ZMod ell).val
  have hbp : b.val.Coprime p := by
    rw [← ZMod.coprime_mod_iff_coprime, b.prop.1, ZMod.coprime_mod_iff_coprime]
    exact Nat.coprime_one_left p
  have hbe : b.val.Coprime ell := by
    rw [← ZMod.coprime_mod_iff_coprime, b.prop.2, ZMod.coprime_mod_iff_coprime]
    exact ZMod.val_coe_unit_coprime s
  let t : (ZMod (p * ell))ˣ := ZMod.unitOfCoprime b.val (hbp.mul_right hbe)
  let sigmaM := (IsCyclotomicExtension.Rat.galEquivZMod (p * ell) M).symm t
  have hsigmaM (x : M) (hx : x ^ (p * ell) = 1) : sigmaM x = x ^ b.val := by
    have h := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq (p * ell) M sigmaM hx
    simp only [sigmaM, MulEquiv.apply_symm_apply, t, ZMod.coe_unitOfCoprime,
      ZMod.val_natCast] at h
    exact h.trans (pow_eq_pow_mod b.val hx).symm
  let sigma := sigmaM.liftNormal A3.Omega
  have hlift (x : A3.Omega) (hx : x ∈ M) (hxN : x ^ (p * ell) = 1) :
      sigma x = x ^ b.val := by
    let y : M := ⟨x, hx⟩
    have hy : y ^ (p * ell) = 1 := Subtype.ext hxN
    calc
      sigma x = algebraMap M A3.Omega (sigmaM y) := sigmaM.liftNormal_commutes A3.Omega y
      _ = x ^ b.val := by rw [hsigmaM y hy, map_pow]; rfl
  refine ⟨sigma, ?_, ?_⟩
  · have hpz := (A3.primitiveRoot_spec p (Fact.out : p.Prime).pos).pow_eq_one
    rw [hlift _ hpM (by rw [pow_mul, hpz, one_pow]), pow_eq_pow_mod b.val hpz,
      b.prop.1, ← pow_eq_pow_mod 1 hpz, pow_one]
  · have hez := (A3.primitiveRoot_spec ell (Fact.out : ell.Prime).pos).pow_eq_one
    rw [hlift _ heM (by rw [mul_comm p ell, pow_mul, hez, one_pow]),
      pow_eq_pow_mod b.val hez, b.prop.2, ← pow_eq_pow_mod (s : ZMod ell).val hez]

lemma auxiliary_cyclic_generator
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hpe : p ≠ ell)
    (s : (ZMod ell)ˣ) (hs : ∀ x : (ZMod ell)ˣ, x ∈ Subgroup.zpowers s) :
    Module.finrank (A3.F p) (A3.Bsub p ell) = ell - 1 ∧
    ∃ tau : A3.Bsub p ell ≃ₐ[A3.F p] A3.Bsub p ell,
      tau (auxiliaryRoot p ell) = auxiliaryRoot p ell ^ (s : ZMod ell).val ∧
      orderOf tau = ell - 1 ∧
      ∀ sigma : A3.Bsub p ell ≃ₐ[A3.F p] A3.Bsub p ell,
        sigma ∈ Subgroup.zpowers tau := by
  have instAuxNeEll : NeZero ell := ⟨(Fact.out : ell.Prime).ne_zero⟩
  have instAuxCycloB : IsCyclotomicExtension {ell} (A3.F p) (A3.Bsub p ell) :=
    A3.isCyclotomicExtension_Bsub p ell (Fact.out : ell.Prime).pos
  have instAuxGaloisB : IsGalois (A3.F p) (A3.Bsub p ell) :=
    A3.isGalois_Bsub p ell (Fact.out : ell.Prime).pos
  obtain ⟨sigma, hsigp, hsige⟩ := exists_ambient_auxiliary_action p ell hpe s
  have hfix (x : A3.F p) : sigma (x : A3.Omega) = (x : A3.Omega) := by
    have heq : sigma.toAlgHom.comp (A3.Fsub p).val = (A3.Fsub p).val := by
      apply IntermediateField.adjoin_algHom_ext
      intro y hy
      obtain rfl : y = A3.primitiveRoot p + (A3.primitiveRoot p)⁻¹ := by simpa using hy
      change sigma (A3.primitiveRoot p + (A3.primitiveRoot p)⁻¹) =
        A3.primitiveRoot p + (A3.primitiveRoot p)⁻¹
      rw [map_add, map_inv₀, hsigp]
    exact DFunLike.congr_fun heq x
  let sigmaF : A3.Omega ≃ₐ[A3.F p] A3.Omega :=
    AlgEquiv.ofRingEquiv (f := sigma.toRingEquiv) hfix
  let tau : A3.Bsub p ell ≃ₐ[A3.F p] A3.Bsub p ell :=
    sigmaF.restrictNormal (A3.Bsub p ell)
  have htau : tau (auxiliaryRoot p ell) = auxiliaryRoot p ell ^ (s : ZMod ell).val := by
    apply Subtype.ext
    have h := sigmaF.restrictNormal_commutes (A3.Bsub p ell) (auxiliaryRoot p ell)
    change ((tau (auxiliaryRoot p ell) : A3.Bsub p ell) : A3.Omega) =
      sigma (A3.primitiveRoot ell) at h
    exact h.trans hsige
  have hroot : IsPrimitiveRoot (auxiliaryRoot p ell) ell := by
    apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
    exact A3.primitiveRoot_spec ell (Fact.out : ell.Prime).pos
  let phi := hroot.autToPow (A3.F p)
  have hphi : Function.Injective phi := hroot.autToPow_injective (A3.F p)
  have hphitau : phi tau = s := by
    apply Units.ext
    apply ZMod.val_injective
    apply hroot.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    exact (hroot.autToPow_spec (A3.F p) tau).trans htau
  have hgen : ∀ rho : A3.Bsub p ell ≃ₐ[A3.F p] A3.Bsub p ell,
      rho ∈ Subgroup.zpowers tau := by
    intro rho
    obtain ⟨k, hk⟩ := (Subgroup.mem_zpowers_iff).mp (hs (phi rho))
    apply Subgroup.mem_zpowers_iff.mpr
    refine ⟨k, hphi ?_⟩
    rw [map_zpow, hphitau]
    exact hk
  have horder : orderOf tau = ell - 1 := by
    rw [← orderOf_injective phi hphi tau, hphitau,
      orderOf_eq_card_of_forall_mem_zpowers hs, Nat.card_eq_fintype_card,
      Fintype.card_units, ZMod.card]
  refine ⟨?_, tau, htau, horder, hgen⟩
  rw [← IsGalois.card_aut_eq_finrank, ← orderOf_eq_card_of_forall_mem_zpowers hgen, horder]

end Catalan.Thaine
end
end


-- Catalan.Thaine.RealUnramified
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.Thaine

lemma isCyclotomicExtension_Bsub_self_rat (p : ℕ) (hp : 0 < p) :
    IsCyclotomicExtension {p} ℚ (A3.Bsub p p) := by
  have realUnramifiedNeZeroP : NeZero p := ⟨hp.ne'⟩
  have realUnramifiedOmegaAlgebraic : Algebra.IsAlgebraic ℚ A3.Omega :=
    AlgebraicClosure.isAlgebraic ℚ
  let C : IntermediateField ℚ A3.Omega := IntermediateField.adjoin ℚ {A3.primitiveRoot p}
  have hFC : A3.Fsub p ≤ C := by
    rw [A3.Fsub, IntermediateField.adjoin_le_iff]
    rintro x (rfl : x = _)
    have hz : A3.primitiveRoot p ∈ C := IntermediateField.subset_adjoin ℚ _ (by simp)
    exact C.add_mem hz (C.inv_mem hz)
  have hBC : (A3.Bsub p p).restrictScalars ℚ = C := by
    calc
      (A3.Bsub p p).restrictScalars ℚ = A3.Fsub p ⊔ C :=
        IntermediateField.restrictScalars_adjoin_eq_sup ℚ (A3.Fsub p) {A3.primitiveRoot p}
      _ = C := sup_eq_right.mpr hFC
  have hC : IsCyclotomicExtension {p} ℚ C :=
    (A3.primitiveRoot_spec p hp).intermediateField_adjoin_isCyclotomicExtension ℚ
  change IsCyclotomicExtension {p} ℚ ((A3.Bsub p p).restrictScalars ℚ)
  rw [hBC]
  exact hC

lemma real_prime_ramification_one
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hpe : p ≠ ell)
    (v : HeightOneSpectrum (𝓞 (A3.F p))) (hellv : (ell : 𝓞 (A3.F p)) ∈ v.asIdeal) :
    v.asIdeal.ramificationIdx ℤ = 1 := by
  have hp : p.Prime := Fact.out
  have hell : ell.Prime := Fact.out
  have realPrimeUnramifiedNeZeroP : NeZero p := ⟨hp.ne_zero⟩
  have realPrimeUnramifiedCycloB : IsCyclotomicExtension {p} ℚ (A3.Bsub p p) :=
    isCyclotomicExtension_Bsub_self_rat p hp.pos
  obtain ⟨P, hP, hPv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 (A3.Bsub p p)) v.asIdeal
  have realPrimeUnramifiedMaxP : P.IsMaximal := hP
  have realPrimeUnramifiedOverV : P.LiesOver v.asIdeal := hPv
  have hellP : (ell : 𝓞 (A3.Bsub p p)) ∈ P := by
    simpa only [map_natCast] using (Ideal.mem_of_liesOver P v.asIdeal _).mp hellv
  have realPrimeUnramifiedOverEll : P.LiesOver (Ideal.span {(ell : ℤ)}) := by
    apply (Ideal.liesOver_span_iff hP.ne_top (Nat.prime_iff_prime_int.mp hell)).mpr
    simpa only [map_natCast] using hellP
  have hnot : ¬ ell ∣ p := by
    intro hdiv
    exact hpe ((Nat.prime_dvd_prime_iff_eq hell hp).mp hdiv).symm
  have hPindex : P.ramificationIdx ℤ = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd ell (A3.Bsub p p) P hnot
  have hdiv : v.asIdeal.ramificationIdx ℤ ∣ P.ramificationIdx ℤ :=
    Ideal.ramificationIdx_below_dvd (R := ℤ) v.asIdeal P
  rw [hPindex] at hdiv
  exact Nat.dvd_one.mp hdiv

end Catalan.Thaine
end
end


-- Catalan.Thaine.LiteralMaps
section
open NumberField
noncomputable section
namespace Catalan.Thaine

local instance literalFullCyclotomic (p : ℕ) [Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (A3.Bsub p p) :=
  isCyclotomicExtension_Bsub_self_rat p (Fact.out : p.Prime).pos

local instance literalRealAbelian (p : ℕ) [Fact p.Prime] : IsAbelianGalois ℚ (A3.F p) :=
  A3.isAbelianGalois_F p (Fact.out : p.Prime).pos

def literalRealUnitMap (p : ℕ) : (𝓞 (A3.F p))ˣ →* (𝓞 (A3.Bsub p p))ˣ :=
  Units.map (algebraMap (𝓞 (A3.F p)) (𝓞 (A3.Bsub p p))).toMonoidHom

def literalRealPowerMap (p q : ℕ) :
    UnitQuotient.PowerQuotient (𝓞 (A3.F p))ˣ q →ₗ[ZMod q]
      UnitQuotient.PowerQuotient (𝓞 (A3.Bsub p p))ˣ q :=
  UnitQuotient.powerMap q (literalRealUnitMap p)

def literalFullCircularUnits (p : ℕ) [Fact p.Prime] : Subgroup (𝓞 (A3.Bsub p p))ˣ :=
  Circular.circularUnits p (A3.Bsub p p)

lemma literalFullCircularUnits_eq
    (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p} ℚ (A3.Bsub p p)] :
    literalFullCircularUnits p = Circular.circularUnits p (A3.Bsub p p) := rfl

def literalRestriction (p : ℕ) [Fact p.Prime] :
    (A3.Bsub p p ≃ₐ[ℚ] A3.Bsub p p) →* (A3.F p ≃ₐ[ℚ] A3.F p) :=
  AlgEquiv.restrictNormalHom (A3.F p)

lemma literalRestriction_commutes
    (p : ℕ) [Fact p.Prime] (g : A3.Bsub p p ≃ₐ[ℚ] A3.Bsub p p) (x : A3.F p) :
    algebraMap (A3.F p) (A3.Bsub p p) (literalRestriction p g x) =
      g (algebraMap (A3.F p) (A3.Bsub p p) x) :=
  AlgEquiv.restrictNormal_commutes g (A3.F p) x

def literalRestrictionRing (p : ℕ) [Fact p.Prime] :
    R p (A3.Bsub p p) →+* R p (A3.F p) :=
  MonoidAlgebra.mapDomainRingHom ℤ (literalRestriction p)

end Catalan.Thaine
end
end


-- Catalan.Thaine.LiteralFullAnnihilator
section
open NumberField
noncomputable section
namespace Catalan.Thaine

local instance fullAnnihilatorCyclotomic (p : ℕ) [Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (A3.Bsub p p) := literalFullCyclotomic p

def literalFullUnitAnnihilator (p q : ℕ) [Fact p.Prime]
    (Theta : R p (A3.Bsub p p)) : Prop :=
  ∀ u : (𝓞 (A3.Bsub p p))ˣ,
    UnitQuotient.powerClass q (UnitModule.integralUnitPow p (A3.Bsub p p) u Theta) ∈
      UnitQuotient.powerImage ((𝓞 (A3.Bsub p p))ˣ) q (literalFullCircularUnits p)

lemma unitClass_integralUnitPow
    (p : ℕ) (K : Type*) [Field K] [NumberField K] (q : ℕ)
    (u : (𝓞 K)ˣ) (Theta : R p K) :
    UnitModule.unitClass p K q (UnitModule.integralUnitPow p K u Theta) =
      (Runge.reduceFull p K q Theta) • UnitModule.unitClass p K q u := by
  apply (UnitModule.unitRepresentation p K q).asModuleEquiv.injective
  rw [Representation.asModuleEquiv_map_smul]
  simp only [UnitModule.unitClass, LinearEquiv.apply_symm_apply]
  exact UnitModule.powerClass_integralUnitPow p K q u Theta

lemma literalFullUnitAnnihilator_iff_module_annihilator
    (p q : ℕ) [Fact p.Prime] (Theta : R p (A3.Bsub p p)) :
    literalFullUnitAnnihilator p q Theta ↔
      Runge.reduceFull p (A3.Bsub p p) q Theta ∈
        Module.annihilator (MonoidAlgebra (ZMod q) (G p (A3.Bsub p p)))
          ((UnitModule.UnitPowerModule p (A3.Bsub p p) q) ⧸
            UnitModule.circularImage p (A3.Bsub p p) q) := by
  let W := UnitModule.circularImage p (A3.Bsub p p) q
  let r := Runge.reduceFull p (A3.Bsub p p) q Theta
  have hunit (u : (𝓞 (A3.Bsub p p))ˣ) :
      r • UnitModule.unitClass p (A3.Bsub p p) q u ∈ W ↔
        UnitQuotient.powerClass q (UnitModule.integralUnitPow p (A3.Bsub p p) u Theta) ∈
          UnitQuotient.powerImage ((𝓞 (A3.Bsub p p))ˣ) q (literalFullCircularUnits p) := by
    rw [← unitClass_integralUnitPow]
    rfl
  constructor
  · intro h
    apply Module.mem_annihilator.mpr
    intro z
    obtain ⟨v, rfl⟩ := LinearMap.range_eq_top.mp W.range_mkQ z
    obtain ⟨u, rfl⟩ := UnitModule.unitClass_surjective p (A3.Bsub p p) q v
    rw [← map_smul]
    have hmem := (hunit u).mpr (h u)
    have hker : r • UnitModule.unitClass p (A3.Bsub p p) q u ∈ LinearMap.ker W.mkQ := by
      rwa [W.ker_mkQ]
    exact hker
  · intro h u
    apply (hunit u).mp
    have hz := Module.mem_annihilator.mp h (W.mkQ (UnitModule.unitClass p (A3.Bsub p p) q u))
    have hker : r • UnitModule.unitClass p (A3.Bsub p p) q u ∈ LinearMap.ker W.mkQ := by
      change W.mkQ (r • UnitModule.unitClass p (A3.Bsub p p) q u) = 0
      rw [map_smul]
      exact hz
    rwa [W.ker_mkQ] at hker

end Catalan.Thaine
end
end


-- Catalan.Thaine.CircularizePowers
section
open NumberField
noncomputable section
namespace Catalan.Thaine

local instance circularizeGalComm
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] : CommGroup (G p K) := UnitModule.cyclotomicGalCommGroup p K

lemma topUnitAnn_integralUnitPow
    (p q : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K]
    (Theta : R p K) (hTheta : Runge.reduceFull p K q Theta ∈ UnitModule.topUnitAnn p K q)
    (u : (𝓞 K)ˣ) :
    ∃ c : (𝓞 K)ˣ, c ∈ Circular.circularUnits p K ∧ ∃ v : (𝓞 K)ˣ,
      UnitModule.integralUnitPow p K u Theta = c * v ^ q := by
  let W := UnitModule.circularImage p K q
  have hmem : UnitModule.unitClass p K q (UnitModule.integralUnitPow p K u Theta) ∈ W := by
    rw [← W.ker_mkQ]
    change W.mkQ (UnitModule.unitClass p K q (UnitModule.integralUnitPow p K u Theta)) = 0
    rw [unitClass_integralUnitPow, map_smul]
    exact Module.mem_annihilator.mp hTheta (W.mkQ (UnitModule.unitClass p K q u))
  obtain ⟨c, hc, heq⟩ := (UnitModule.mem_stableUnitImage_iff p K q
    (Circular.circularUnits p K) (Circular.circularUnits_stable p K) _).mp hmem
  have hquot :
      (QuotientGroup.mk (UnitModule.integralUnitPow p K u Theta) :
        (𝓞 K)ˣ ⧸ UnitQuotient.qPowers (𝓞 K)ˣ q) = QuotientGroup.mk c := by
    have h := congrArg (UnitModule.unitRepresentation p K q).asModuleEquiv heq.symm
    exact congrArg Additive.toMul h
  obtain ⟨v, hv⟩ := QuotientGroup.eq_iff_div_mem.mp hquot
  refine ⟨c, hc, v, ?_⟩
  rw [hv]
  exact (mul_div_cancel c (UnitModule.integralUnitPow p K u Theta)).symm

lemma circularize_unit_powers
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (hcard : ¬ q ∣ Nat.card (G p K)) (a : Kˣ)
    (hunit : ∀ Psi : R p K,
      Runge.reduceFull p K q Psi ∈ UnitModule.topUnitAnn p K q →
      ∃ u : (𝓞 K)ˣ, ∃ b : Kˣ,
        upow p K a Psi = Units.map (algebraMap (𝓞 K) K).toMonoidHom u * b ^ q)
    (Theta : R p K) (hTheta : Runge.reduceFull p K q Theta ∈ UnitModule.topUnitAnn p K q) :
    ∃ c : (𝓞 K)ˣ, c ∈ Circular.circularUnits p K ∧ ∃ b : Kˣ,
      upow p K a Theta = Units.map (algebraMap (𝓞 K) K).toMonoidHom c * b ^ q := by
  have hcard0 : (Nat.card (G p K) : ZMod q) ≠ 0 := by
    intro hz
    exact hcard ((ZMod.natCast_eq_zero_iff (Nat.card (G p K)) q).mp hz)
  have circularizeCardNeZero : NeZero (Nat.card (G p K) : ZMod q) := ⟨hcard0⟩
  obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (UnitModule.topUnitAnn p K q)
  have heI : e ∈ UnitModule.topUnitAnn p K q := by
    rw [hI]
    exact Ideal.mem_span_singleton_self e
  obtain ⟨E, hE⟩ := Runge.reduceFull_surjective p K q e
  have hEmem : Runge.reduceFull p K q E ∈ UnitModule.topUnitAnn p K q := by
    rw [hE]
    exact heI
  obtain ⟨u, b, hu⟩ := hunit E hEmem
  obtain ⟨c, hc, v, hv⟩ := topUnitAnn_integralUnitPow p q K Theta hTheta u
  have habs : Runge.reduceFull p K q Theta * e = Runge.reduceFull p K q Theta := by
    have hThetaSpan := hTheta
    rw [hI] at hThetaSpan
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hThetaSpan
    calc
      _ = (e * t) * e := by rw [ht]
      _ = (e * e) * t := by ring
      _ = e * t := by rw [he.eq]
      _ = _ := ht.symm
  have hred : Runge.reduceFull p K q (Theta * E) = Runge.reduceFull p K q Theta := by
    rw [map_mul, hE, habs]
  obtain ⟨U, hU⟩ := (Runge.reduceFull_eq_iff_exists_nsmul p K q (Theta * E) Theta).mp hred
  let j := Units.map (algebraMap (𝓞 K) K).toMonoidHom
  have hproduct : upow p K a (Theta * E) = j c * (j v * upow p K b Theta) ^ q := by
    rw [upow_mul, hu, upow_base_mul, upow_pow, ← UnitModule.map_integralUnitPow, hv]
    change j (c * v ^ q) * upow p K b Theta ^ q = _
    rw [map_mul, map_pow, mul_assoc, ← mul_pow]
  refine ⟨c, hc, j v * upow p K b Theta / upow p K a U, ?_⟩
  calc
    upow p K a Theta = upow p K a (Theta * E) / upow p K a U ^ q := by
      rw [hU, upow_add, Runge.upow_nsmul, mul_div_cancel_right]
    _ = j c * (j v * upow p K b Theta / upow p K a U) ^ q := by
      rw [hproduct, div_pow, mul_div_assoc]

end Catalan.Thaine
end
end


-- Catalan.Thaine.BottomPower
section
open NumberField
noncomputable section
namespace Catalan.Thaine

local instance bottomPowerGalComm
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] : CommGroup (G p K) := UnitModule.cyclotomicGalCommGroup p K

lemma bottomUnitAnn_integralUnitPow
    (p q : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (hq : 0 < q)
    (Theta : R p K)
    (hTheta : Runge.reduceFull p K q Theta ∈ UnitModule.bottomUnitAnn p K q hq)
    (u : (𝓞 K)ˣ) (hu : u ∈ Circular.primaryCircularUnits p K q) :
    ∃ v : (𝓞 K)ˣ, UnitModule.integralUnitPow p K u Theta = v ^ q := by
  let W := UnitModule.primaryCircularImage p K q hq
  have huW : UnitModule.unitClass p K q u ∈ W :=
    (UnitModule.mem_stableUnitImage_iff p K q (Circular.primaryCircularUnits p K q)
      (Circular.primaryCircularUnits_stable p K q hq) _).mpr ⟨u, hu, rfl⟩
  have hsub := Module.mem_annihilator.mp hTheta
    (⟨UnitModule.unitClass p K q u, huW⟩ : W)
  have hz : UnitModule.unitClass p K q (UnitModule.integralUnitPow p K u Theta) = 0 := by
    rw [unitClass_integralUnitPow]
    exact congrArg (fun x : W => (x : UnitModule.UnitPowerModule p K q)) hsub
  have hpower : UnitQuotient.powerClass q (UnitModule.integralUnitPow p K u Theta) = 0 := by
    simpa only [UnitModule.unitClass, LinearEquiv.apply_symm_apply, map_zero] using
      congrArg (UnitModule.unitRepresentation p K q).asModuleEquiv hz
  have hquot :
      (QuotientGroup.mk (UnitModule.integralUnitPow p K u Theta) :
        (𝓞 K)ˣ ⧸ UnitQuotient.qPowers (𝓞 K)ˣ q) = 1 :=
    congrArg Additive.toMul hpower
  obtain ⟨v, hv⟩ := (QuotientGroup.eq_one_iff _).mp hquot
  exact ⟨v, hv.symm⟩

lemma pure_power_of_primary_powers
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (hcard : ¬ q ∣ Nat.card (G p K)) (a : Kˣ)
    (I : Ideal (MonoidAlgebra (ZMod q) (G p K)))
    (hprimary : ∀ Psi : R p K, Runge.reduceFull p K q Psi ∈ I →
      ∃ c : (𝓞 K)ˣ, c ∈ Circular.primaryCircularUnits p K q ∧ ∃ b : Kˣ,
        upow p K a Psi = Units.map (algebraMap (𝓞 K) K).toMonoidHom c * b ^ q)
    (Theta : R p K)
    (hTheta : Runge.reduceFull p K q Theta ∈
      I * UnitModule.bottomUnitAnn p K q (Fact.out : q.Prime).pos) :
    ∃ b : Kˣ, upow p K a Theta = b ^ q := by
  have hcard0 : (Nat.card (G p K) : ZMod q) ≠ 0 := by
    intro hz
    exact hcard ((ZMod.natCast_eq_zero_iff (Nat.card (G p K)) q).mp hz)
  have bottomPowerCardNeZero : NeZero (Nat.card (G p K) : ZMod q) := ⟨hcard0⟩
  have hThetaI : Runge.reduceFull p K q Theta ∈ I := (Ideal.mul_le_inf hTheta).1
  have hThetaB : Runge.reduceFull p K q Theta ∈
      UnitModule.bottomUnitAnn p K q (Fact.out : q.Prime).pos := (Ideal.mul_le_inf hTheta).2
  obtain ⟨e, he, hB⟩ := IsSemisimpleRing.ideal_eq_span_idempotent
    (UnitModule.bottomUnitAnn p K q (Fact.out : q.Prime).pos)
  have heB : e ∈ UnitModule.bottomUnitAnn p K q (Fact.out : q.Prime).pos := by
    rw [hB]
    exact Ideal.mem_span_singleton_self e
  obtain ⟨E, hE⟩ := Runge.reduceFull_surjective p K q e
  have hEmem : Runge.reduceFull p K q E ∈
      UnitModule.bottomUnitAnn p K q (Fact.out : q.Prime).pos := by
    rw [hE]
    exact heB
  obtain ⟨c, hc, b, hfactor⟩ := hprimary Theta hThetaI
  obtain ⟨v, hv⟩ := bottomUnitAnn_integralUnitPow p q K (Fact.out : q.Prime).pos E hEmem c hc
  have habs : e * Runge.reduceFull p K q Theta = Runge.reduceFull p K q Theta := by
    have hThetaSpan := hThetaB
    rw [hB] at hThetaSpan
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hThetaSpan
    calc
      _ = e * (e * t) := by rw [ht]
      _ = (e * e) * t := (mul_assoc e e t).symm
      _ = e * t := by rw [he.eq]
      _ = _ := ht.symm
  have hred : Runge.reduceFull p K q (E * Theta) = Runge.reduceFull p K q Theta := by
    rw [map_mul, hE, habs]
  obtain ⟨U, hU⟩ := (Runge.reduceFull_eq_iff_exists_nsmul p K q (E * Theta) Theta).mp hred
  let j := Units.map (algebraMap (𝓞 K) K).toMonoidHom
  have hpure : upow p K a (E * Theta) = (j v * upow p K b E) ^ q := by
    rw [upow_mul, hfactor, upow_base_mul, upow_pow, ← UnitModule.map_integralUnitPow, hv]
    change j (v ^ q) * upow p K b E ^ q = _
    rw [map_pow, mul_pow]
  refine ⟨(j v * upow p K b E) / upow p K a U, ?_⟩
  calc
    upow p K a Theta = upow p K a (E * Theta) / upow p K a U ^ q := by
      rw [hU, upow_add, Runge.upow_nsmul, mul_div_cancel_right]
    _ = ((j v * upow p K b E) / upow p K a U) ^ q := by
      rw [hpure, div_pow]

end Catalan.Thaine
end
end


-- Catalan.Thaine.CircularPowerTransport
section
open NumberField
noncomputable section
namespace Catalan.Thaine

lemma circular_power_of_reduceFull_eq
    (p q : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (a : Kˣ) (Theta Psi : R p K)
    (heq : Runge.reduceFull p K q Theta = Runge.reduceFull p K q Psi)
    (hPsi : ∃ c : (𝓞 K)ˣ, c ∈ Circular.circularUnits p K ∧ ∃ b : Kˣ,
      upow p K a Psi = Units.map (algebraMap (𝓞 K) K).toMonoidHom c * b ^ q) :
    ∃ c : (𝓞 K)ˣ, c ∈ Circular.circularUnits p K ∧ ∃ b : Kˣ,
      upow p K a Theta = Units.map (algebraMap (𝓞 K) K).toMonoidHom c * b ^ q := by
  obtain ⟨U, hU⟩ := (Runge.reduceFull_eq_iff_exists_nsmul p K q Theta Psi).mp heq
  obtain ⟨c, hc, b, hb⟩ := hPsi
  refine ⟨c, hc, b * upow p K a U, ?_⟩
  rw [hU, upow_add, Runge.upow_nsmul, hb, mul_pow, mul_assoc]

end Catalan.Thaine
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Basic
section
open scoped NumberField RestrictedProduct
open NumberField IsDedekindDomain

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

abbrev FiniteIdeleGroupOf
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F] :=
  Πʳ v : HeightOneSpectrum R,
    [(v.adicCompletion F)ˣ, (v.adicCompletionIntegers F).units]

abbrev FiniteIdeleGroup :=
  FiniteIdeleGroupOf (𝓞 K) K

abbrev InfiniteIdeleGroup :=
  (NumberField.InfiniteAdeleRing K)ˣ

abbrev IdeleGroup :=
  InfiniteIdeleGroup K × FiniteIdeleGroup K

namespace FiniteIdeleGroup

variable {K}

def component (v : HeightOneSpectrum (𝓞 K)) :
    FiniteIdeleGroup K →* (v.adicCompletion K)ˣ where
  toFun a := a v
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem component_apply (a : FiniteIdeleGroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    component v a = a v :=
  rfl

theorem eventually_mem_localUnits (a : FiniteIdeleGroup K) :
    ∀ᶠ v in Filter.cofinite,
      a v ∈ (v.adicCompletionIntegers K).units :=
  a.2

end FiniteIdeleGroup

namespace InfiniteIdeleGroup

variable {K}

def component (v : InfinitePlace K) :
    InfiniteIdeleGroup K →* v.Completionˣ :=
  (Pi.evalMonoidHom (fun w : InfinitePlace K ↦ w.Completionˣ) v).comp
    ContinuousMulEquiv.piUnits.toMonoidHom

omit [NumberField K] in
@[simp]
theorem component_apply (a : InfiniteIdeleGroup K) (v : InfinitePlace K) :
    component v a = ContinuousMulEquiv.piUnits a v :=
  rfl

end InfiniteIdeleGroup

namespace IdeleGroup

variable {K}

def finiteEquivFiniteAdeleUnitsOf
  (R : Type*) [CommRing R] [IsDedekindDomain R]
    (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F] :
    FiniteIdeleGroupOf R F ≃*
    (IsDedekindDomain.FiniteAdeleRing R F)ˣ :=
  (RestrictedProduct.unitsEquiv
    (ι := HeightOneSpectrum R)
    (S := fun v : HeightOneSpectrum R ↦ ValuationSubring (v.adicCompletion F))
    (B := fun v : HeightOneSpectrum R ↦ v.adicCompletionIntegers F)
    (𝓕 := Filter.cofinite)
    (fun v : HeightOneSpectrum R ↦ v.adicCompletion F)).symm

def infiniteComponent (v : InfinitePlace K) :
    IdeleGroup K →* v.Completionˣ :=
  (InfiniteIdeleGroup.component v).comp (MonoidHom.fst _ _)

def finiteComponent (v : HeightOneSpectrum (𝓞 K)) :
    IdeleGroup K →* (v.adicCompletion K)ˣ :=
  (FiniteIdeleGroup.component v).comp (MonoidHom.snd _ _)

@[simp]
theorem infiniteComponent_apply (a : IdeleGroup K) (v : InfinitePlace K) :
    infiniteComponent v a = ContinuousMulEquiv.piUnits a.1 v :=
  rfl

@[simp]
theorem finiteComponent_apply (a : IdeleGroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    finiteComponent v a = a.2 v :=
  rfl

def finiteEquivFiniteAdeleUnits :
    FiniteIdeleGroup K ≃*
      (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)ˣ :=
  finiteEquivFiniteAdeleUnitsOf (𝓞 K) K

def equivAdeleRingUnits :
    IdeleGroup K ≃* (NumberField.AdeleRing (𝓞 K) K)ˣ :=
  ((MulEquiv.refl (InfiniteIdeleGroup K)).prodCongr
      (finiteEquivFiniteAdeleUnits (K := K))).trans
    MulEquiv.prodUnits.symm

@[simp]
theorem equivAdeleRingUnits_fst (a : IdeleGroup K) :
    (MulEquiv.prodUnits (equivAdeleRingUnits a)).1 = a.1 := by
  rfl

@[simp]
theorem equivAdeleRingUnits_snd (a : IdeleGroup K) :
    (MulEquiv.prodUnits (equivAdeleRingUnits a)).2 =
      finiteEquivFiniteAdeleUnits (K := K) a.2 := by
  rfl

end IdeleGroup
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.IdealMap
section
open scoped NumberField RestrictedProduct WithZero
open NumberField IsDedekindDomain

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

namespace FiniteIdeleGroup

def localOrder (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ →* Multiplicative ℤ :=
  MonoidHom.mk'
    (fun x => Multiplicative.ofAdd (-WithZero.log (Valued.v (x : v.adicCompletion K))))
    fun x y => by
      apply Multiplicative.ext
      simp [WithZero.log_mul, add_comm]

@[simp]
theorem localOrder_apply (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    (localOrder v x).toAdd =
      -WithZero.log (Valued.v (x : v.adicCompletion K)) :=
  rfl

@[simp]
theorem localOrder_eq_zero_iff (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    (localOrder v x).toAdd = 0 ↔
      x ∈ (v.adicCompletionIntegers K).units := by
  rw [localOrder_apply]
  rw [HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
  change -WithZero.log (Valued.v (x : v.adicCompletion K)) = 0 ↔
    Valued.v (x : v.adicCompletion K) = 1
  rw [neg_eq_zero]
  let z : ℤᵐ⁰ := Valued.v (x : v.adicCompletion K)
  have hz : z ≠ 0 := by
    dsimp [z]
    simp
  constructor
  · intro h
    have h' :
        WithZero.logEquiv (Units.mk0 z hz) =
          WithZero.logEquiv (1 : (ℤᵐ⁰)ˣ) := by
      simpa [WithZero.logEquiv_apply] using h
    have hu := (WithZero.logEquiv (G := ℤ)).injective h'
    simpa [z] using congrArg Units.val hu
  · intro h
    rw [h]
    rfl

theorem finite_nonLocalUnits (a : FiniteIdeleGroup K) :
    {v : HeightOneSpectrum (𝓞 K) |
      a v ∉ (v.adicCompletionIntegers K).units}.Finite :=
  Filter.eventually_cofinite.mp a.2

def valuationVectorAdd (a : FiniteIdeleGroup K) :
    HeightOneSpectrum (𝓞 K) →₀ ℤ :=
  Finsupp.onFinset (finite_nonLocalUnits a).toFinset
    (fun v => (localOrder v (a v)).toAdd) (fun v hv => by
      rw [Set.Finite.mem_toFinset]
      intro hmem
      exact hv ((localOrder_eq_zero_iff v (a v)).2 hmem))

@[simp]
theorem valuationVectorAdd_apply (a : FiniteIdeleGroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    valuationVectorAdd a v = (localOrder v (a v)).toAdd :=
  rfl

def valuationVector :
    FiniteIdeleGroup K →* Multiplicative
      (HeightOneSpectrum (𝓞 K) →₀ ℤ) :=
  MonoidHom.mk' (fun a => Multiplicative.ofAdd (valuationVectorAdd a))
    fun a b => by
      apply Multiplicative.ext
      ext v
      exact congrArg Multiplicative.toAdd
        (map_mul (localOrder v) (a v) (b v))

@[simp]
theorem valuationVector_apply (a : FiniteIdeleGroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    (valuationVector a).toAdd v =
      (localOrder v (a v)).toAdd :=
  rfl

def chosenLocalOrderSection (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    (v.adicCompletion K)ˣ :=
  let x := Classical.choose
    (HeightOneSpectrum.valuedAdicCompletion_surjective K v
      (WithZero.exp (-n)))
  Units.mk0 x (by
    intro hx
    have hval := Classical.choose_spec
      (HeightOneSpectrum.valuedAdicCompletion_surjective K v
        (WithZero.exp (-n)))
    change Valued.v x = WithZero.exp (-n) at hval
    rw [hx, map_zero] at hval
    exact WithZero.exp_ne_zero hval.symm)

@[simp]
theorem localOrder_chosenLocalOrderSection
    (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    (localOrder v (chosenLocalOrderSection v n)).toAdd = n := by
  rw [localOrder_apply]
  change -WithZero.log
    (Valued.v (Classical.choose
      (HeightOneSpectrum.valuedAdicCompletion_surjective K v
        (WithZero.exp (-n))))) = n
  rw [Classical.choose_spec
    (HeightOneSpectrum.valuedAdicCompletion_surjective K v
      (WithZero.exp (-n)))]
  simp

def valuationVectorSection
    (e : HeightOneSpectrum (𝓞 K) →₀ ℤ) :
    FiniteIdeleGroup K :=
  ⟨fun v => chosenLocalOrderSection v (e v), by
    filter_upwards [e.support.eventually_cofinite_notMem] with v hv
    apply (localOrder_eq_zero_iff v _).1
    rw [localOrder_chosenLocalOrderSection, Finsupp.notMem_support_iff.mp hv]⟩

@[simp]
theorem valuationVector_valuationVectorSection
    (e : HeightOneSpectrum (𝓞 K) →₀ ℤ) :
    valuationVector (valuationVectorSection e) =
      Multiplicative.ofAdd e := by
  apply Multiplicative.ext
  ext v
  rw [valuationVector_apply]
  change (localOrder v (chosenLocalOrderSection v (e v))).toAdd = e v
  rw [localOrder_chosenLocalOrderSection]

theorem valuationVector_surjective :
    Function.Surjective (valuationVector (K := K)) := by
  intro e
  refine ⟨valuationVectorSection e.toAdd, ?_⟩
  exact valuationVector_valuationVectorSection e.toAdd

end FiniteIdeleGroup

abbrev FractionalIdealGroup (K : Type*) [Field K] [NumberField K] :=
  (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ

namespace FractionalIdealGroup

def prime (v : HeightOneSpectrum (𝓞 K)) :
    FractionalIdealGroup K :=
  Units.mk0 (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)

def primePowerHom (v : HeightOneSpectrum (𝓞 K)) :
    Multiplicative ℤ →* FractionalIdealGroup K :=
  MonoidHom.mk' (fun n => prime v ^ n.toAdd) fun m n => by
    simp [zpow_add]

def factorization :
    Multiplicative (HeightOneSpectrum (𝓞 K) →₀ ℤ) →*
      FractionalIdealGroup K :=
  MonoidHom.mk' (fun exps =>
      exps.toAdd.prod fun v n => primePowerHom v (Multiplicative.ofAdd n))
    fun a b => by
      exact Finsupp.prod_hom_add_index (fun v => primePowerHom v)

@[simp]
theorem factorization_val (exps :
    Multiplicative (HeightOneSpectrum (𝓞 K) →₀ ℤ)) :
    ((factorization exps : FractionalIdealGroup K) :
      FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      exps.toAdd.prod fun v n =>
        (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ n := by
  classical
  simp [factorization, primePowerHom, prime, Finsupp.prod]

theorem finite_count_support (I : FractionalIdealGroup K) :
    {v : HeightOneSpectrum (𝓞 K) |
      FractionalIdeal.count K v
        (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0}.Finite :=
  Filter.eventually_cofinite.mp
    (FractionalIdeal.finite_factors
      (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))

def countVector (I : FractionalIdealGroup K) :
    HeightOneSpectrum (𝓞 K) →₀ ℤ :=
  Finsupp.onFinset (finite_count_support I).toFinset
    (fun v => FractionalIdeal.count K v
      (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))
    (fun v hv => by
      rw [Set.Finite.mem_toFinset]
      exact hv)

@[simp]
theorem countVector_apply (I : FractionalIdealGroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    countVector I v =
      FractionalIdeal.count K v
        (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
  rfl

@[simp]
theorem count_factorization (exps :
    Multiplicative (HeightOneSpectrum (𝓞 K) →₀ ℤ))
    (v : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K v
      ((factorization exps : FractionalIdealGroup K) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      exps.toAdd v := by
  rw [factorization_val]
  exact FractionalIdeal.count_finsuppProd K v exps.toAdd

theorem ext_count {I J : FractionalIdealGroup K}
    (h : ∀ v : HeightOneSpectrum (𝓞 K),
      FractionalIdeal.count K v
        (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      FractionalIdeal.count K v
        (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) :
    I = J := by
  apply Units.ext
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization'
      K (Units.ne_zero I),
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization'
      K (Units.ne_zero J)]
  exact finprod_congr fun v => congrArg
    (fun n : ℤ =>
      (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ n) (h v)

theorem factorization_injective :
    Function.Injective (factorization (K := K)) := by
  intro a b hab
  apply Multiplicative.ext
  ext v
  rw [← count_factorization a v, ← count_factorization b v, hab]

theorem factorization_surjective :
    Function.Surjective (factorization (K := K)) := by
  intro I
  refine ⟨Multiplicative.ofAdd (countVector I), ?_⟩
  apply ext_count
  intro v
  rw [count_factorization]
  change countVector I v =
    FractionalIdeal.count K v
      (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
  exact countVector_apply I v

def factorizationEquiv :
    Multiplicative (HeightOneSpectrum (𝓞 K) →₀ ℤ) ≃*
      FractionalIdealGroup K :=
  MulEquiv.ofBijective (factorization (K := K))
    ⟨factorization_injective, factorization_surjective⟩

end FractionalIdealGroup

namespace FiniteIdeleGroup

def fractionalIdeal :
    FiniteIdeleGroup K →* FractionalIdealGroup K :=
  (FractionalIdealGroup.factorizationEquiv (K := K)).toMonoidHom.comp
    (valuationVector (K := K))

theorem fractionalIdeal_surjective :
    Function.Surjective (fractionalIdeal (K := K)) :=
  (FractionalIdealGroup.factorizationEquiv (K := K)).surjective.comp
    valuationVector_surjective

def integralSubgroup : Subgroup (FiniteIdeleGroup K) where
  carrier := {a | ∀ v : HeightOneSpectrum (𝓞 K),
    a v ∈ (v.adicCompletionIntegers K).units}
  one_mem' v := (v.adicCompletionIntegers K).units.one_mem
  mul_mem' ha hb v :=
    (v.adicCompletionIntegers K).units.mul_mem (ha v) (hb v)
  inv_mem' ha v :=
    (v.adicCompletionIntegers K).units.inv_mem (ha v)

@[simp]
theorem mem_integralSubgroup_iff (a : FiniteIdeleGroup K) :
    a ∈ integralSubgroup ↔
      ∀ v : HeightOneSpectrum (𝓞 K),
        a v ∈ (v.adicCompletionIntegers K).units :=
  Iff.rfl

theorem fractionalIdeal_ker :
    (fractionalIdeal (K := K)).ker = integralSubgroup := by
  ext a
  constructor
  · intro ha v
    have hv :
        valuationVector a =
          (1 : Multiplicative
            (HeightOneSpectrum (𝓞 K) →₀ ℤ)) := by
      apply (FractionalIdealGroup.factorizationEquiv
        (K := K)).injective
      simpa [fractionalIdeal] using ha
    apply (localOrder_eq_zero_iff v (a v)).1
    rw [← valuationVector_apply a v, hv]
    rfl
  · intro ha
    have hv :
        valuationVector a =
          (1 : Multiplicative
            (HeightOneSpectrum (𝓞 K) →₀ ℤ)) := by
      apply Multiplicative.ext
      ext v
      rw [valuationVector_apply]
      exact (localOrder_eq_zero_iff v (a v)).2 (ha v)
    simp [fractionalIdeal, hv]

def quotientIntegralEquiv :
    FiniteIdeleGroup K ⧸ integralSubgroup ≃*
      FractionalIdealGroup K := by
  rw [← fractionalIdeal_ker]
  exact QuotientGroup.quotientKerEquivOfSurjective
    fractionalIdeal fractionalIdeal_surjective

end FiniteIdeleGroup

namespace IdeleGroup

def fractionalIdeal :
    IdeleGroup K →* FractionalIdealGroup K :=
  (FiniteIdeleGroup.fractionalIdeal (K := K)).comp
    (MonoidHom.snd _ _)

theorem fractionalIdeal_surjective :
    Function.Surjective (fractionalIdeal (K := K)) := by
  intro I
  obtain ⟨a, rfl⟩ :=
    FiniteIdeleGroup.fractionalIdeal_surjective (K := K) I
  exact ⟨(1, a), rfl⟩

def integralAtFinitePlaces : Subgroup (IdeleGroup K) :=
  Subgroup.comap (MonoidHom.snd _ _)
    (FiniteIdeleGroup.integralSubgroup (K := K))

theorem fractionalIdeal_ker :
    (fractionalIdeal (K := K)).ker = integralAtFinitePlaces := by
  ext a
  change FiniteIdeleGroup.fractionalIdeal a.2 = 1 ↔
    a.2 ∈ FiniteIdeleGroup.integralSubgroup
  rw [← MonoidHom.mem_ker,
    FiniteIdeleGroup.fractionalIdeal_ker]

def quotientIntegralEquiv :
    IdeleGroup K ⧸ integralAtFinitePlaces ≃*
      FractionalIdealGroup K := by
  rw [← fractionalIdeal_ker]
  exact QuotientGroup.quotientKerEquivOfSurjective
    fractionalIdeal fractionalIdeal_surjective

def idealClass :
    IdeleGroup K →* ClassGroup (𝓞 K) :=
  (ClassGroup.mk K).comp (fractionalIdeal (K := K))

theorem idealClass_surjective :
    Function.Surjective (idealClass (K := K)) := by
  intro c
  induction c using ClassGroup.induction (R := 𝓞 K) K with
  | h I =>
      obtain ⟨a, ha⟩ := fractionalIdeal_surjective (K := K) I
      exact ⟨a, by simp [idealClass, ha]⟩

def quotientIdealClassKernelEquiv :
    IdeleGroup K ⧸ (idealClass (K := K)).ker ≃*
      ClassGroup (𝓞 K) :=
  QuotientGroup.quotientKerEquivOfSurjective
    idealClass idealClass_surjective

end IdeleGroup
end
end


-- Catalan.Thaine.ConjugateResidue
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.Thaine

lemma residue_map_conjugate
    (F k : Type*) [Field F] [NumberField F] [CommRing k]
    (v : HeightOneSpectrum (𝓞 F)) (g : F ≃ₐ[ℚ] F)
    (red : 𝓞 F →+* k) (hsurj : Function.Surjective red)
    (hker : RingHom.ker red = v.asIdeal) :
    Function.Surjective (red.comp (A3.integralAut g⁻¹).toRingHom) ∧
      RingHom.ker (red.comp (A3.integralAut g⁻¹).toRingHom) =
        (HeightOneSpectrum.equivOfRingEquiv (A3.integralAut g) v).asIdeal := by
  let e : (𝓞 F) ≃+* (𝓞 F) := A3.integralAut g
  have hinv : A3.integralAut g⁻¹ = e.symm := by
    ext x
    simp [e, A3.integralAut, NumberField.RingOfIntegers.mapRingEquiv_apply,
      NumberField.RingOfIntegers.mapRingEquiv_symm_apply]
  constructor
  · intro y
    obtain ⟨x, hx⟩ := hsurj y
    refine ⟨e x, ?_⟩
    change red (A3.integralAut g⁻¹ (e x)) = y
    rw [hinv]
    simpa only [RingEquiv.symm_apply_apply] using hx
  · rw [← RingHom.comap_ker, hker, hinv]
    rfl

lemma conjugate_prime_eq_idealAct
    (F : Type*) [Field F] [NumberField F]
    (g : F ≃ₐ[ℚ] F) (v : HeightOneSpectrum (𝓞 F)) :
    FractionalIdealGroup.prime
        (HeightOneSpectrum.equivOfRingEquiv (A3.integralAut g) v) =
      idealAct F g (FractionalIdealGroup.prime v) := by
  let e : (𝓞 F) ≃+* (𝓞 F) := A3.integralAut g
  have hmap : Ideal.map e.toRingHom v.asIdeal =
      (HeightOneSpectrum.equivOfRingEquiv e v).asIdeal := by
    rw [HeightOneSpectrum.equivOfRingEquiv_apply]
    exact Ideal.map_comap_of_equiv (I := v.asIdeal) e
  have hprime : FractionalIdealGroup.prime v =
      Catalan.idealUnit F v.asIdeal v.ne_bot := by
    apply Units.ext
    rfl
  apply Units.ext
  change ((HeightOneSpectrum.equivOfRingEquiv e v).asIdeal :
      FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
    (idealAct F g (FractionalIdealGroup.prime v) :
      FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
  calc
    ((HeightOneSpectrum.equivOfRingEquiv e v).asIdeal :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      ((Ideal.map e.toRingHom v.asIdeal : Ideal (𝓞 F)) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
        rw [hmap]
    _ = (idealAct F g (Catalan.idealUnit F v.asIdeal v.ne_bot) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :=
      (Catalan.idealAct_idealUnit F g v.asIdeal v.ne_bot).symm
    _ = (idealAct F g (FractionalIdealGroup.prime v) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by rw [hprime]

end Catalan.Thaine
end
end


-- Catalan.Thaine.OrdinaryClassAction
section
open NumberField
noncomputable section
namespace Catalan.Thaine

private lemma ordinary_idealAct_one
    (F : Type*) [Field F] [NumberField F] (I : FracIdealUnit F) :
    idealAct F (1 : F ≃ₐ[ℚ] F) I = I := by
  apply Units.ext
  apply FractionalIdeal.coeToSubmodule_injective
  change ((I : FracIdeal F).extended F
      (integerAut_preserves_nonZeroDivisors F (1 : F ≃ₐ[ℚ] F)) : Submodule (𝓞 F) F) =
    (I : FracIdeal F)
  rw [FractionalIdeal.coe_extended_eq_span, localization_map_integerAut]
  change Submodule.span (𝓞 F) (id '' ((I : FracIdeal F) : Set F)) = (I : FracIdeal F)
  rw [Set.image_id]
  exact Submodule.span_eq _

lemma exists_ordinary_class_action
    (F : Type*) [Field F] [NumberField F] :
    ∃ act : (F ≃ₐ[ℚ] F) →* Monoid.End (ClassGroup (𝓞 F)),
      ∀ (g : F ≃ₐ[ℚ] F) (I : FracIdealUnit F),
        act g (ClassGroup.mk F I) = ClassGroup.mk F (idealAct F g I) := by
  let S : Subgroup (FracIdealUnit F) := (principalIdeal F).range
  let e : ClassGroup (𝓞 F) ≃* FracIdealUnit F ⧸ S := ClassGroup.equiv F
  have he (I : FracIdealUnit F) : e (ClassGroup.mk F I) = QuotientGroup.mk' S I := by
    change ClassGroup.equiv F (ClassGroup.mk F I) = QuotientGroup.mk' S I
    rw [ClassGroup.equiv_mk, FractionalIdeal.canonicalEquiv_self]
    apply congrArg (QuotientGroup.mk' S)
    apply Units.ext
    rfl
  have hS (g : F ≃ₐ[ℚ] F) : S ≤ S.comap (idealAct F g) := by
    rintro I ⟨u, rfl⟩
    exact ⟨elementAct F g u, (idealAct_principalIdeal F g u).symm⟩
  let f (g : F ≃ₐ[ℚ] F) : Monoid.End (ClassGroup (𝓞 F)) :=
    e.symm.toMonoidHom.comp
      ((QuotientGroup.map S S (idealAct F g) (hS g)).comp e.toMonoidHom)
  have hf (g : F ≃ₐ[ℚ] F) (I : FracIdealUnit F) :
      f g (ClassGroup.mk F I) = ClassGroup.mk F (idealAct F g I) := by
    apply e.injective
    change e (e.symm (QuotientGroup.map S S (idealAct F g) (hS g)
      (e (ClassGroup.mk F I)))) = e (ClassGroup.mk F (idealAct F g I))
    rw [e.apply_symm_apply, he, QuotientGroup.map_mk', he]
    rfl
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_ }, hf⟩
  · ext c
    refine ClassGroup.induction (K := F) (fun I => ?_) c
    change f 1 (ClassGroup.mk F I) = ClassGroup.mk F I
    rw [hf, ordinary_idealAct_one]
  · intro g h
    ext c
    refine ClassGroup.induction (K := F) (fun I => ?_) c
    change f (g * h) (ClassGroup.mk F I) = f g (f h (ClassGroup.mk F I))
    rw [hf, hf, hf, idealAct_comp]

end Catalan.Thaine
end
end


-- Catalan.Thaine.ClassRepresentation
section
open NumberField
noncomputable section
namespace Catalan.Thaine

def ordinaryClassAction (F : Type*) [Field F] [NumberField F] :
    (F ≃ₐ[ℚ] F) →* Monoid.End (ClassGroup (𝓞 F)) :=
  Classical.choose (exists_ordinary_class_action F)

lemma ordinaryClassAction_mk
    (F : Type*) [Field F] [NumberField F]
    (g : F ≃ₐ[ℚ] F) (I : FracIdealUnit F) :
    ordinaryClassAction F g (ClassGroup.mk F I) = ClassGroup.mk F (idealAct F g I) :=
  Classical.choose_spec (exists_ordinary_class_action F) g I

def classRepresentation (F : Type*) [Field F] [NumberField F] (q : ℕ) :
    Representation (ZMod q) (F ≃ₐ[ℚ] F)
      (UnitQuotient.PowerQuotient (ClassGroup (𝓞 F)) q) where
  toFun g := UnitQuotient.powerMap q (ordinaryClassAction F g)
  map_one' := by
    apply LinearMap.ext
    intro v
    induction v using QuotientGroup.induction_on with
    | _ c =>
      change UnitQuotient.powerMap q (ordinaryClassAction F 1)
        (UnitQuotient.powerClass q c) = UnitQuotient.powerClass q c
      change UnitQuotient.powerClass q (ordinaryClassAction F 1 c) = UnitQuotient.powerClass q c
      exact congrArg (UnitQuotient.powerClass q)
        (DFunLike.congr_fun (ordinaryClassAction F).map_one c)
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro v
    induction v using QuotientGroup.induction_on with
    | _ c =>
      change UnitQuotient.powerMap q (ordinaryClassAction F (g * h))
        (UnitQuotient.powerClass q c) =
          UnitQuotient.powerMap q (ordinaryClassAction F g)
            (UnitQuotient.powerMap q (ordinaryClassAction F h) (UnitQuotient.powerClass q c))
      change UnitQuotient.powerClass q (ordinaryClassAction F (g * h) c) =
        UnitQuotient.powerClass q (ordinaryClassAction F g (ordinaryClassAction F h c))
      exact congrArg (UnitQuotient.powerClass q)
        (DFunLike.congr_fun ((ordinaryClassAction F).map_mul g h) c)

lemma classRepresentation_powerClass
    (F : Type*) [Field F] [NumberField F] (q : ℕ)
    (g : F ≃ₐ[ℚ] F) (c : ClassGroup (𝓞 F)) :
    classRepresentation F q g (UnitQuotient.powerClass q c) =
      UnitQuotient.powerClass q (ordinaryClassAction F g c) :=
  UnitQuotient.powerMap_apply q (ordinaryClassAction F g) c

lemma classRepresentation_prime
    (F : Type*) [Field F] [NumberField F] (q : ℕ)
    (g : F ≃ₐ[ℚ] F) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    classRepresentation F q g
        (UnitQuotient.powerClass q (ClassGroup.mk F (FractionalIdealGroup.prime v))) =
      UnitQuotient.powerClass q (ClassGroup.mk F (FractionalIdealGroup.prime
        (IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv (A3.integralAut g) v))) := by
  rw [classRepresentation_powerClass, ordinaryClassAction_mk, ← conjugate_prime_eq_idealAct]

end Catalan.Thaine
end
end


-- Catalan.Thaine.IntegralClassAction
section
open NumberField
noncomputable section
namespace Catalan.Thaine

def integralClassRepresentation (F : Type*) [Field F] [NumberField F] :
    Representation ℤ (F ≃ₐ[ℚ] F) (Additive (ClassGroup (𝓞 F))) where
  toFun g := (ordinaryClassAction F g).toAdditive.toIntLinearMap
  map_one' := by
    apply LinearMap.ext
    intro a
    change Additive.ofMul (ordinaryClassAction F 1 (Additive.toMul a)) =
      Additive.ofMul (Additive.toMul a)
    exact congrArg Additive.ofMul (DFunLike.congr_fun (ordinaryClassAction F).map_one (Additive.toMul a))
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro a
    change Additive.ofMul (ordinaryClassAction F (g * h) (Additive.toMul a)) =
      Additive.ofMul (ordinaryClassAction F g (ordinaryClassAction F h (Additive.toMul a)))
    exact congrArg Additive.ofMul
      (DFunLike.congr_fun ((ordinaryClassAction F).map_mul g h) (Additive.toMul a))

lemma integralClassRepresentation_apply
    (F : Type*) [Field F] [NumberField F]
    (g : F ≃ₐ[ℚ] F) (c : ClassGroup (𝓞 F)) :
    integralClassRepresentation F g (Additive.ofMul c) =
      Additive.ofMul (ordinaryClassAction F g c) := rfl

lemma powerClass_integralClassRepresentation
    (p q : ℕ) (F : Type*) [Field F] [NumberField F]
    (Theta : R p F) (a : Additive (ClassGroup (𝓞 F))) :
    UnitQuotient.powerClass q
        (Additive.toMul ((integralClassRepresentation F).asAlgebraHom Theta a)) =
      (classRepresentation F q).asAlgebraHom (Runge.reduceFull p F q Theta)
        (UnitQuotient.powerClass q (Additive.toMul a)) := by
  let pi : Additive (ClassGroup (𝓞 F)) →+
      UnitQuotient.PowerQuotient (ClassGroup (𝓞 F)) q :=
    (QuotientGroup.mk' (UnitQuotient.qPowers (ClassGroup (𝓞 F)) q)).toAdditive
  change pi ((integralClassRepresentation F).asAlgebraHom Theta a) =
    (classRepresentation F q).asAlgebraHom (Runge.reduceFull p F q Theta) (pi a)
  refine MonoidAlgebra.induction_linear Theta ?_ ?_ ?_
  · simp only [map_zero, LinearMap.zero_apply]
  · intro A B hA hB
    simp only [map_add, LinearMap.add_apply, hA, hB]
  · intro g m
    simp only [Runge.reduceFull, MonoidAlgebra.mapRingHom_single, Int.coe_castRingHom,
      Representation.asAlgebraHom_single, LinearMap.smul_apply]
    rw [map_zsmul, Int.cast_smul_eq_zsmul]
    congr 1

lemma integralClassRepresentation_image_nsmul
    (p q : ℕ) (F : Type*) [Field F] [NumberField F] (Theta : R p F)
    (hTheta : ∀ z : UnitQuotient.PowerQuotient (ClassGroup (𝓞 F)) q,
      (classRepresentation F q).asAlgebraHom (Runge.reduceFull p F q Theta) z = 0) :
    ∀ a : Additive (ClassGroup (𝓞 F)), ∃ b : Additive (ClassGroup (𝓞 F)),
      (integralClassRepresentation F).asAlgebraHom Theta a = q • b := by
  intro a
  have hz : UnitQuotient.powerClass q
      (Additive.toMul ((integralClassRepresentation F).asAlgebraHom Theta a)) = 0 :=
    (powerClass_integralClassRepresentation p q F Theta a).trans (hTheta _)
  change (QuotientGroup.mk (Additive.toMul ((integralClassRepresentation F).asAlgebraHom Theta a)) :
    ClassGroup (𝓞 F) ⧸ UnitQuotient.qPowers (ClassGroup (𝓞 F)) q) = 1 at hz
  obtain ⟨b, hb⟩ := (QuotientGroup.eq_one_iff _).mp hz
  refine ⟨Additive.ofMul b, ?_⟩
  exact congrArg Additive.ofMul hb.symm

end Catalan.Thaine
end
end


-- Catalan.Thaine.IdealClassPower
section
open NumberField
noncomputable section
namespace Catalan.Thaine

lemma integralClassRepresentation_mk_ipow
    (p : ℕ) (F : Type*) [Field F] [NumberField F]
    (J : FracIdealUnit F) (Psi : R p F) :
    Additive.ofMul (ClassGroup.mk F (ipow p F J Psi)) =
      (integralClassRepresentation F).asAlgebraHom Psi
        (Additive.ofMul (ClassGroup.mk F J)) := by
  refine MonoidAlgebra.induction_linear Psi ?_ ?_ ?_
  · simp only [ipow_zero, map_one, ofMul_one, map_zero, LinearMap.zero_apply]
  · intro A B hA hB
    simp only [ipow_add, map_mul, ofMul_mul, map_add, LinearMap.add_apply, hA, hB]
  · intro g m
    simp only [ipow_single, map_zpow, ofMul_zpow,
      Representation.asAlgebraHom_single, LinearMap.smul_apply]
    rw [integralClassRepresentation_apply, ordinaryClassAction_mk]

lemma upow_eq_unit_mul_pow_of_class_annihilation
    (p q : ℕ) (F : Type*) [Field F] [NumberField F]
    (lam : Fˣ) (J : FracIdealUnit F) (Psi : R p F)
    (hideal : principalIdeal F lam = J ^ q)
    (hkill : (integralClassRepresentation F).asAlgebraHom Psi
      (Additive.ofMul (ClassGroup.mk F J)) = 0) :
    ∃ u : (𝓞 F)ˣ, ∃ b : Fˣ,
      upow p F lam Psi = Units.map (algebraMap (𝓞 F) F).toMonoidHom u * b ^ q := by
  have hclass : ClassGroup.mk F (ipow p F J Psi) = 1 := by
    have hzero := (integralClassRepresentation_mk_ipow p F J Psi).trans hkill
    exact congrArg Additive.toMul hzero
  obtain ⟨b, hb⟩ := principalIdeal_of_class_eq_one F (ipow p F J Psi) hclass
  have heq : principalIdeal F (upow p F lam Psi) = principalIdeal F (b ^ q) := by
    have hcompat : ipow p F (principalIdeal F lam) Psi =
        principalIdeal F (upow p F lam Psi) := ipow_principalIdeal p F lam Psi
    rw [← hcompat, hideal, ← zpow_natCast J q, ipow_zpow, hb]
    simp only [zpow_natCast, map_pow]
  obtain ⟨u, hu⟩ := A1e.exists_unit_mul_of_principalIdeal_eq F _ _ heq
  exact ⟨u, b, hu⟩

end Catalan.Thaine
end
end


-- Catalan.Thaine.GroupRingStructure
section
noncomputable section
namespace Catalan.Thaine

local instance primaryGroupRingFinite
    (G : Type*) [Group G] [Finite G] (q : ℕ) [Fact q.Prime] :
    Finite (MonoidAlgebra (ZMod q) G) := by
  classical
  let instFiniteG : Fintype G := Fintype.ofFinite G
  exact Finite.of_injective (fun x : MonoidAlgebra (ZMod q) G => x.coeff)
    MonoidAlgebra.coeff_injective

local instance primaryGroupRingCharP
    (G : Type*) [Group G] (q : ℕ) [Fact q.Prime] :
    CharP (MonoidAlgebra (ZMod q) G) q :=
  charP_of_injective_algebraMap
    (algebraMap (ZMod q) (MonoidAlgebra (ZMod q) G)).injective q

lemma groupRing_isReduced
    (G : Type*) [CommGroup G] [Finite G] (q : ℕ) [Fact q.Prime]
    (hcard : ¬ q ∣ Nat.card G) : IsReduced (MonoidAlgebra (ZMod q) G) := by
  have hc : (Nat.card G : ZMod q) ≠ 0 := by
    intro hz
    exact hcard ((ZMod.natCast_eq_zero_iff (Nat.card G) q).mp hz)
  let instCard : NeZero (Nat.card G : ZMod q) := ⟨hc⟩
  infer_instance

end Catalan.Thaine
end
end


-- Catalan.Thaine.MixedDescent
section
noncomputable section
namespace Catalan.Thaine

def mixedExtension (p ell : ℕ) : IntermediateField (A3.Bsub p ell) A3.Omega :=
  IntermediateField.adjoin (A3.Bsub p ell) {A3.primitiveRoot p}

def mixedPRoot (p ell : ℕ) : mixedExtension p ell :=
  ⟨A3.primitiveRoot p, IntermediateField.subset_adjoin (A3.Bsub p ell) _ (by simp)⟩

def mixedEllRoot (p ell : ℕ) : mixedExtension p ell :=
  algebraMap (A3.Bsub p ell) (mixedExtension p ell) (auxiliaryRoot p ell)

noncomputable instance mixedExtensionFiniteDimensional (p ell : ℕ) :
    FiniteDimensional (A3.Bsub p ell) (mixedExtension p ell) := by
  have instMixedFiniteAlgebraic : Algebra.IsAlgebraic ℚ A3.Omega := AlgebraicClosure.isAlgebraic ℚ
  exact IntermediateField.adjoin.finiteDimensional
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (A3.primitiveRoot p)).isIntegral.tower_top)

noncomputable instance mixedExtensionNumberField (p ell : ℕ) :
    NumberField (mixedExtension p ell) := NumberField.of_module_finite (A3.Bsub p ell) (mixedExtension p ell)

lemma mixedExtension_isCyclotomic (p ell : ℕ) (hp : 0 < p) :
    IsCyclotomicExtension {p} (A3.Bsub p ell) (mixedExtension p ell) := by
  have instMixedCycloNeP : NeZero p := ⟨hp.ne'⟩
  have instMixedCycloAlgebraicRat : Algebra.IsAlgebraic ℚ A3.Omega := AlgebraicClosure.isAlgebraic ℚ
  have instMixedCycloAlgebraicB : Algebra.IsAlgebraic (A3.Bsub p ell) A3.Omega :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) (A3.Bsub p ell)
  exact (A3.primitiveRoot_spec p hp).intermediateField_adjoin_isCyclotomicExtension (A3.Bsub p ell)

private lemma mixed_ambient_action
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hpe : p ≠ ell)
    (s : (ZMod ell)ˣ) :
    ∃ sigma : A3.Omega ≃ₐ[ℚ] A3.Omega,
      sigma (A3.primitiveRoot p) = A3.primitiveRoot p ∧
      sigma (A3.primitiveRoot ell) = A3.primitiveRoot ell ^ (s : ZMod ell).val := by
  have instMixedAmbientNeP : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have instMixedAmbientNeEll : NeZero ell := ⟨(Fact.out : ell.Prime).ne_zero⟩
  have instMixedAmbientNeMul : NeZero (p * ell) := ⟨mul_ne_zero (NeZero.ne p) (NeZero.ne ell)⟩
  have instMixedAmbientAlgebraic : Algebra.IsAlgebraic ℚ A3.Omega := AlgebraicClosure.isAlgebraic ℚ
  have instMixedAmbientAlgClosure : IsAlgClosure ℚ A3.Omega := ⟨inferInstance, instMixedAmbientAlgebraic⟩
  have instMixedAmbientNormal : Normal ℚ A3.Omega := IsAlgClosure.normal ℚ A3.Omega
  let Cp : IntermediateField ℚ A3.Omega := IntermediateField.adjoin ℚ {A3.primitiveRoot p}
  let Ce : IntermediateField ℚ A3.Omega := IntermediateField.adjoin ℚ {A3.primitiveRoot ell}
  let M : IntermediateField ℚ A3.Omega := Cp ⊔ Ce
  have hcop : p.Coprime ell := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : ell.Prime)).mpr hpe
  have instMixedAmbientCycloM : IsCyclotomicExtension {p * ell} ℚ M := by
    let instMixedAmbientAlgebraCp : Algebra ℚ Cp := IntermediateField.algebra' Cp
    let instMixedAmbientAlgebraCe : Algebra ℚ Ce := IntermediateField.algebra' Ce
    let instMixedAmbientAlgebraM : Algebra ℚ M := IntermediateField.algebra' M
    have instMixedAmbientCycloP : IsCyclotomicExtension {p} ℚ Cp :=
      (A3.primitiveRoot_spec p (Fact.out : p.Prime).pos).intermediateField_adjoin_isCyclotomicExtension ℚ
    have instMixedAmbientCycloEll : IsCyclotomicExtension {ell} ℚ Ce :=
      (A3.primitiveRoot_spec ell (Fact.out : ell.Prime).pos).intermediateField_adjoin_isCyclotomicExtension ℚ
    have h := IntermediateField.isCyclotomicExtension_lcm_sup ℚ A3.Omega p ell Cp Ce
    rw [hcop.lcm_eq_mul] at h
    convert h using 1
  have instMixedAmbientNumberM : NumberField M := IsCyclotomicExtension.numberField {p * ell} ℚ M
  have hpM : A3.primitiveRoot p ∈ M :=
    (show Cp ≤ M from le_sup_left) (IntermediateField.subset_adjoin ℚ _ (by simp))
  have heM : A3.primitiveRoot ell ∈ M :=
    (show Ce ≤ M from le_sup_right) (IntermediateField.subset_adjoin ℚ _ (by simp))
  let b := Nat.chineseRemainder hcop 1 (s : ZMod ell).val
  have hbp : b.val.Coprime p := by
    rw [← ZMod.coprime_mod_iff_coprime, b.prop.1, ZMod.coprime_mod_iff_coprime]
    exact Nat.coprime_one_left p
  have hbe : b.val.Coprime ell := by
    rw [← ZMod.coprime_mod_iff_coprime, b.prop.2, ZMod.coprime_mod_iff_coprime]
    exact ZMod.val_coe_unit_coprime s
  let t : (ZMod (p * ell))ˣ := ZMod.unitOfCoprime b.val (hbp.mul_right hbe)
  let sigmaM := (IsCyclotomicExtension.Rat.galEquivZMod (p * ell) M).symm t
  have hsigmaM (x : M) (hx : x ^ (p * ell) = 1) : sigmaM x = x ^ b.val := by
    have h := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq (p * ell) M sigmaM hx
    simp only [sigmaM, MulEquiv.apply_symm_apply, t, ZMod.coe_unitOfCoprime,
      ZMod.val_natCast] at h
    exact h.trans (pow_eq_pow_mod b.val hx).symm
  let sigma := sigmaM.liftNormal A3.Omega
  have hlift (x : A3.Omega) (hx : x ∈ M) (hxN : x ^ (p * ell) = 1) :
      sigma x = x ^ b.val := by
    let y : M := ⟨x, hx⟩
    have hy : y ^ (p * ell) = 1 := Subtype.ext hxN
    calc
      sigma x = algebraMap M A3.Omega (sigmaM y) := sigmaM.liftNormal_commutes A3.Omega y
      _ = x ^ b.val := by rw [hsigmaM y hy, map_pow]; rfl
  refine ⟨sigma, ?_, ?_⟩
  · have hpz := (A3.primitiveRoot_spec p (Fact.out : p.Prime).pos).pow_eq_one
    rw [hlift _ hpM (by rw [pow_mul, hpz, one_pow]), pow_eq_pow_mod b.val hpz,
      b.prop.1, ← pow_eq_pow_mod 1 hpz, pow_one]
  · have hez := (A3.primitiveRoot_spec ell (Fact.out : ell.Prime).pos).pow_eq_one
    rw [hlift _ heM (by rw [mul_comm p ell, pow_mul, hez, one_pow]),
      pow_eq_pow_mod b.val hez, b.prop.2, ← pow_eq_pow_mod (s : ZMod ell).val hez]

private lemma mixed_primitive (p ell : ℕ) (hp : 0 < p) :
    IsPrimitiveRoot (mixedPRoot p ell) p := by
  apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
  exact A3.primitiveRoot_spec p hp

private lemma mixed_root_ne_inv
    (p ell : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    mixedPRoot p ell ≠ (mixedPRoot p ell)⁻¹ := by
  intro h
  have hp := (Fact.out : p.Prime)
  have hr := mixed_primitive p ell hp.pos
  have hpow : mixedPRoot p ell ^ 2 = 1 := by
    rw [pow_two]
    nth_rw 1 [h]
    exact inv_mul_cancel₀ (hr.ne_zero hp.ne_zero)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) (hr.dvd_of_pow_eq_one 2 hpow)
  exact hp2 (Nat.le_antisymm hle hp.two_le)

private lemma exists_mixed_reversing
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hpe : p ≠ ell) :
    ∃ tau : mixedExtension p ell ≃ₐ[A3.Bsub p ell] mixedExtension p ell,
      tau (mixedPRoot p ell) = (mixedPRoot p ell)⁻¹ := by
  have hp := (Fact.out : p.Prime)
  have instMixedReverseNeP : NeZero p := ⟨hp.ne_zero⟩
  have instMixedReverseCyclo : IsCyclotomicExtension {p} (A3.Bsub p ell) (mixedExtension p ell) :=
    mixedExtension_isCyclotomic p ell hp.pos
  have instMixedReverseGalois : IsGalois (A3.Bsub p ell) (mixedExtension p ell) :=
    IsCyclotomicExtension.isGalois {p} (A3.Bsub p ell) (mixedExtension p ell)
  obtain ⟨sigma, hsige, hsigp⟩ := mixed_ambient_action ell p hpe.symm (-1)
  have hval : (((-1 : (ZMod p)ˣ) : ZMod p)).val = p - 1 := by
    simp only [Units.val_neg, Units.val_one, ZMod.val_neg_of_ne_zero, ZMod.val_one]
  have hpinv : sigma (A3.primitiveRoot p) = (A3.primitiveRoot p)⁻¹ := by
    rw [hsigp, hval]
    have hr := A3.primitiveRoot_spec p hp.pos
    calc
      A3.primitiveRoot p ^ (p - 1) =
          A3.primitiveRoot p ^ (p - 1) *
            (A3.primitiveRoot p * (A3.primitiveRoot p)⁻¹) := by
        rw [mul_inv_cancel₀ (hr.ne_zero hp.ne_zero), mul_one]
      _ = (A3.primitiveRoot p)⁻¹ := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.one_le, hr.pow_eq_one, one_mul]
  have hfixF (x : A3.F p) : sigma (x : A3.Omega) = (x : A3.Omega) := by
    have heq : sigma.toAlgHom.comp (A3.Fsub p).val = (A3.Fsub p).val := by
      apply IntermediateField.adjoin_algHom_ext
      intro y hy
      obtain rfl : y = A3.primitiveRoot p + (A3.primitiveRoot p)⁻¹ := by simpa using hy
      change sigma (A3.primitiveRoot p + (A3.primitiveRoot p)⁻¹) =
        A3.primitiveRoot p + (A3.primitiveRoot p)⁻¹
      rw [map_add, map_inv₀, hpinv, inv_inv, add_comm]
    exact DFunLike.congr_fun heq x
  let sigmaF : A3.Omega ≃ₐ[A3.F p] A3.Omega :=
    AlgEquiv.ofRingEquiv (f := sigma.toRingEquiv) hfixF
  have hfixB (x : A3.Bsub p ell) : sigma (x : A3.Omega) = (x : A3.Omega) := by
    have heq : sigmaF.toAlgHom.comp (A3.Bsub p ell).val = (A3.Bsub p ell).val := by
      apply IntermediateField.adjoin_algHom_ext
      intro y hy
      obtain rfl : y = A3.primitiveRoot ell := by simpa using hy
      exact hsige
    exact DFunLike.congr_fun heq x
  let sigmaB : A3.Omega ≃ₐ[A3.Bsub p ell] A3.Omega :=
    AlgEquiv.ofRingEquiv (f := sigma.toRingEquiv) hfixB
  let tau := sigmaB.restrictNormal (mixedExtension p ell)
  refine ⟨tau, ?_⟩
  apply Subtype.ext
  have h := sigmaB.restrictNormal_commutes (mixedExtension p ell) (mixedPRoot p ell)
  change ((tau (mixedPRoot p ell) : mixedExtension p ell) : A3.Omega) =
    sigma (A3.primitiveRoot p) at h
  exact h.trans hpinv

lemma mixedExtension_finrank
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hp2 : p ≠ 2) (hpe : p ≠ ell) :
    Module.finrank (A3.Bsub p ell) (mixedExtension p ell) = 2 := by
  have hp := (Fact.out : p.Prime)
  let t : A3.Bsub p ell := algebraMap (A3.F p) (A3.Bsub p ell)
    ⟨A3.primitiveRoot p + (A3.primitiveRoot p)⁻¹,
      IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let P : Polynomial (A3.Bsub p ell) := Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + 1
  have hP2 : P.coeff 2 = 1 := by norm_num [P, Polynomial.coeff_one]
  have hPne : P ≠ 0 := by intro h; rw [h, Polynomial.coeff_zero] at hP2; exact zero_ne_one hP2
  have hPdeg : P.natDegree ≤ 2 := by dsimp [P]; compute_degree
  have hPzero : Polynomial.aeval (A3.primitiveRoot p) P = 0 := by
    have hz0 : A3.primitiveRoot p ≠ 0 := (A3.primitiveRoot_spec p hp.pos).ne_zero hp.ne_zero
    simp only [P, map_add, map_sub, map_pow, map_mul, map_one, Polynomial.aeval_X,
      Polynomial.aeval_C]
    change A3.primitiveRoot p ^ 2 -
      (A3.primitiveRoot p + (A3.primitiveRoot p)⁻¹) * A3.primitiveRoot p + 1 = 0
    field_simp
    ring
  have hzint : IsIntegral (A3.Bsub p ell) (A3.primitiveRoot p) :=
    ((A3.primitiveRoot_spec p hp.pos).isIntegral hp.pos).tower_top
  have hle : Module.finrank (A3.Bsub p ell) (mixedExtension p ell) ≤ 2 := by
    rw [mixedExtension, IntermediateField.adjoin.finrank hzint]
    exact (Polynomial.natDegree_le_of_dvd
      (minpoly.dvd (A3.Bsub p ell) (A3.primitiveRoot p) hPzero) hPne).trans hPdeg
  have hne : Module.finrank (A3.Bsub p ell) (mixedExtension p ell) ≠ 1 := by
    intro h1
    change Module.finrank (A3.Bsub p ell)
      (IntermediateField.adjoin (A3.Bsub p ell) {A3.primitiveRoot p}) = 1 at h1
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp
      (IntermediateField.finrank_adjoin_simple_eq_one_iff.mp h1)
    have hroot : algebraMap (A3.Bsub p ell) (mixedExtension p ell) y = mixedPRoot p ell :=
      Subtype.ext hy
    obtain ⟨tau, htau⟩ := exists_mixed_reversing p ell hpe
    have hfixed : tau (mixedPRoot p ell) = mixedPRoot p ell := by
      rw [← hroot, tau.commutes]
    exact mixed_root_ne_inv p ell hp2 (hfixed.symm.trans htau)
  have hpos := (Module.finrank_pos : 0 < Module.finrank (A3.Bsub p ell) (mixedExtension p ell))
  omega

lemma exists_mixed_involution
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hp2 : p ≠ 2) (hpe : p ≠ ell) :
    ∃ tau : mixedExtension p ell ≃ₐ[A3.Bsub p ell] mixedExtension p ell,
      tau (mixedPRoot p ell) = (mixedPRoot p ell)⁻¹ ∧
      (∀ x : mixedExtension p ell, tau (tau x) = x) ∧
      ∀ x : mixedExtension p ell, tau x = x ↔
        ∃ y : A3.Bsub p ell, algebraMap (A3.Bsub p ell) (mixedExtension p ell) y = x := by
  have hp := (Fact.out : p.Prime)
  have instMixedInvolutionCyclo : IsCyclotomicExtension {p} (A3.Bsub p ell) (mixedExtension p ell) :=
    mixedExtension_isCyclotomic p ell hp.pos
  have instMixedInvolutionGalois : IsGalois (A3.Bsub p ell) (mixedExtension p ell) :=
    IsCyclotomicExtension.isGalois {p} (A3.Bsub p ell) (mixedExtension p ell)
  obtain ⟨tau, htau⟩ := exists_mixed_reversing p ell hpe
  have htau_ne : tau ≠ 1 := by
    intro h
    apply mixed_root_ne_inv p ell hp2
    simpa only [h, AlgEquiv.one_apply] using htau
  have hcard : Nat.card (mixedExtension p ell ≃ₐ[A3.Bsub p ell] mixedExtension p ell) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, mixedExtension_finrank p ell hp2 hpe]
  obtain ⟨rho, hrho, huniq⟩ := (Nat.card_eq_two_iff' (1 :
    mixedExtension p ell ≃ₐ[A3.Bsub p ell] mixedExtension p ell)).mp hcard
  have hcases (f : mixedExtension p ell ≃ₐ[A3.Bsub p ell] mixedExtension p ell) :
      f = 1 ∨ f = tau := by
    by_cases hf : f = 1
    · exact Or.inl hf
    · exact Or.inr ((huniq f hf).trans (huniq tau htau_ne).symm)
  have htau_sq : tau * tau = 1 := by
    have hinv : tau⁻¹ = tau := ((hcases tau⁻¹).resolve_left (inv_ne_one.mpr htau_ne))
    nth_rw 1 [← hinv]
    exact inv_mul_cancel tau
  refine ⟨tau, htau, ?_, ?_⟩
  · intro x
    exact congrArg (fun f : mixedExtension p ell ≃ₐ[A3.Bsub p ell] mixedExtension p ell => f x) htau_sq
  · intro x
    constructor
    · intro hx
      apply (IsGalois.mem_range_algebraMap_iff_fixed (F := A3.Bsub p ell) x).mpr
      intro f
      rcases hcases f with rfl | rfl
      · rfl
      · exact hx
    · rintro ⟨y, rfl⟩
      exact tau.commutes y

end Catalan.Thaine
end
end


-- Catalan.Thaine.MixedNormBase
section
noncomputable section
namespace Catalan.Thaine

def mixedPrimeField (p ell : ℕ) : IntermediateField (A3.F p) (mixedExtension p ell) :=
  IntermediateField.adjoin (A3.F p) {mixedPRoot p ell}

def mixedPrimeGenerator (p ell : ℕ) : mixedPrimeField p ell :=
  ⟨mixedPRoot p ell, IntermediateField.subset_adjoin (A3.F p) _ (by simp)⟩

local instance mixedNormCachedFieldF (p : ℕ) : Field (A3.F p) := inferInstance
local instance mixedNormCachedFieldB (p ell : ℕ) : Field (A3.Bsub p ell) := inferInstance
local instance mixedNormCachedFieldE (p ell : ℕ) : Field (mixedExtension p ell) := inferInstance
local instance mixedNormCachedAlgebraFB (p ell : ℕ) : Algebra (A3.F p) (A3.Bsub p ell) := inferInstance
local instance mixedNormCachedAlgebraBE (p ell : ℕ) : Algebra (A3.Bsub p ell) (mixedExtension p ell) := inferInstance
local instance mixedNormCachedAlgebraFE (p ell : ℕ) : Algebra (A3.F p) (mixedExtension p ell) := inferInstance
local instance mixedNormCachedFieldK (p ell : ℕ) : Field (mixedPrimeField p ell) := inferInstance
local instance mixedNormCachedAlgebraFK (p ell : ℕ) : Algebra (A3.F p) (mixedPrimeField p ell) :=
  IntermediateField.algebra' (mixedPrimeField p ell)
local instance mixedNormCachedAlgebraKE (p ell : ℕ) : Algebra (mixedPrimeField p ell) (mixedExtension p ell) := inferInstance

local instance mixedNormCachedModuleFB (p ell : ℕ) : Module (A3.F p) (A3.Bsub p ell) := Algebra.toModule
local instance mixedNormCachedFreeFB (p ell : ℕ) : Module.Free (A3.F p) (A3.Bsub p ell) := Module.Free.of_divisionRing (A3.F p) (A3.Bsub p ell)
local instance mixedNormCachedModuleBE (p ell : ℕ) : Module (A3.Bsub p ell) (mixedExtension p ell) := Algebra.toModule
local instance mixedNormCachedFreeBE (p ell : ℕ) : Module.Free (A3.Bsub p ell) (mixedExtension p ell) := Module.Free.of_divisionRing (A3.Bsub p ell) (mixedExtension p ell)
local instance mixedNormCachedModuleFE (p ell : ℕ) : Module (A3.F p) (mixedExtension p ell) := Algebra.toModule
local instance mixedNormCachedModuleFK (p ell : ℕ) : Module (A3.F p) (mixedPrimeField p ell) := Algebra.toModule

lemma mixedFiniteOverF (p ell : ℕ) :
    FiniteDimensional (A3.F p) (mixedExtension p ell) :=
  FiniteDimensional.trans (A3.F p) (A3.Bsub p ell) (mixedExtension p ell)

def mixedBaseRange (p ell : ℕ) : IntermediateField (A3.F p) (mixedExtension p ell) :=
  (IsScalarTower.toAlgHom (A3.F p) (A3.Bsub p ell) (mixedExtension p ell)).fieldRange

local instance mixedNormCachedFieldRange (p ell : ℕ) : Field (mixedBaseRange p ell) := inferInstance
local instance mixedNormCachedAlgebraFRange (p ell : ℕ) : Algebra (A3.F p) (mixedBaseRange p ell) :=
  IntermediateField.algebra' (mixedBaseRange p ell)

local instance mixedNormCachedModuleFRange (p ell : ℕ) : Module (A3.F p) (mixedBaseRange p ell) := Algebra.toModule

lemma mixedBaseRange_finrank (p ell : ℕ) :
    Module.finrank (A3.F p) (mixedBaseRange p ell) =
      Module.finrank (A3.F p) (A3.Bsub p ell) := by
  let f := IsScalarTower.toAlgHom (A3.F p) (A3.Bsub p ell) (mixedExtension p ell)
  let instMixedRangeLocalAlgebra : Algebra (A3.F p) f.fieldRange := IntermediateField.algebra' f.fieldRange
  let instMixedRangeLocalModule : Module (A3.F p) f.fieldRange := Algebra.toModule
  exact f.equivFieldRange.toLinearEquiv.finrank_eq.symm

lemma mixedPrime_sup_base (p ell : ℕ) (hp : 0 < p) :
    mixedPrimeField p ell ⊔ mixedBaseRange p ell = ⊤ := by
  have instMixedSupNeP : NeZero p := ⟨hp.ne'⟩
  have instMixedSupCyclo : IsCyclotomicExtension {p} (A3.Bsub p ell) (mixedExtension p ell) :=
    mixedExtension_isCyclotomic p ell hp
  have hr : IsPrimitiveRoot (mixedPRoot p ell) p :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp (A3.primitiveRoot_spec p hp)
  have hgen : IntermediateField.adjoin (A3.Bsub p ell) {mixedPRoot p ell} = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra (A3.Bsub p ell) _
      (IsCyclotomicExtension.adjoin_primitive_root_eq_top hr)
  let S := mixedPrimeField p ell ⊔ mixedBaseRange p ell
  change S = ⊤
  apply top_unique
  intro x hx
  have hxgen : x ∈ IntermediateField.adjoin (A3.Bsub p ell) {mixedPRoot p ell} := by
    rw [hgen]
    trivial
  clear hx
  induction hxgen using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain rfl : y = mixedPRoot p ell := by simpa using hy
    exact (show mixedPrimeField p ell ≤ S from le_sup_left)
      (IntermediateField.subset_adjoin (A3.F p) _ (by simp))
  | algebraMap y =>
    exact (show mixedBaseRange p ell ≤ S from le_sup_right) ⟨y, rfl⟩
  | add a b ha hb hsa hsb => exact S.add_mem hsa hsb
  | inv a ha hsa => exact S.inv_mem hsa
  | mul a b ha hb hsa hsb => exact S.mul_mem hsa hsb

lemma mixedPrimeField_finrank
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hp2 : p ≠ 2) (hpe : p ≠ ell) :
    Module.finrank (A3.F p) (mixedPrimeField p ell) = 2 := by
  have hp := (Fact.out : p.Prime)
  have instMixedPrimeFinite : FiniteDimensional (A3.F p) (mixedExtension p ell) := mixedFiniteOverF p ell
  have hr : IsPrimitiveRoot (mixedPRoot p ell) p :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp (A3.primitiveRoot_spec p hp.pos)
  let t : A3.F p := ⟨A3.primitiveRoot p + (A3.primitiveRoot p)⁻¹,
    IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let P : Polynomial (A3.F p) := Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + 1
  have htrace : algebraMap (A3.F p) (mixedExtension p ell) t =
      mixedPRoot p ell + (mixedPRoot p ell)⁻¹ := by
    apply Subtype.ext
    rfl
  have hP2 : P.coeff 2 = 1 := by norm_num [P, Polynomial.coeff_one]
  have hPne : P ≠ 0 := by intro h; rw [h, Polynomial.coeff_zero] at hP2; exact zero_ne_one hP2
  have hPdeg : P.natDegree ≤ 2 := by dsimp [P]; compute_degree
  have hPzero : Polynomial.aeval (mixedPRoot p ell) P = 0 := by
    simp only [P, map_add, map_sub, map_pow, map_mul, map_one, Polynomial.aeval_X,
      Polynomial.aeval_C, htrace]
    field_simp [hr.ne_zero hp.ne_zero]
    ring
  have hzint : IsIntegral (A3.F p) (mixedPRoot p ell) := IsIntegral.of_finite _ _
  have hle : Module.finrank (A3.F p) (mixedPrimeField p ell) ≤ 2 := by
    have hdim : Module.finrank (A3.F p) (mixedPrimeField p ell) =
        (minpoly (A3.F p) (mixedPRoot p ell)).natDegree := IntermediateField.adjoin.finrank hzint
    rw [hdim]
    exact (Polynomial.natDegree_le_of_dvd
      (minpoly.dvd (A3.F p) (mixedPRoot p ell) hPzero) hPne).trans hPdeg
  have hne : Module.finrank (A3.F p) (mixedPrimeField p ell) ≠ 1 := by
    intro h1
    have hbot : mixedPRoot p ell ∈ (⊥ : IntermediateField (A3.F p) (mixedExtension p ell)) :=
      IntermediateField.finrank_adjoin_simple_eq_one_iff.mp h1
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hbot
    obtain ⟨tau, htau, _, _⟩ := exists_mixed_involution p ell hp2 hpe
    have hfix : tau (mixedPRoot p ell) = mixedPRoot p ell := by
      rw [← hy]
      exact (tau.restrictScalars (A3.F p)).commutes y
    have hinv : mixedPRoot p ell = (mixedPRoot p ell)⁻¹ := hfix.symm.trans htau
    have hpow : mixedPRoot p ell ^ 2 = 1 := by
      rw [pow_two]
      nth_rw 1 [hinv]
      exact inv_mul_cancel₀ (hr.ne_zero hp.ne_zero)
    exact hp2 (Nat.le_antisymm
      (Nat.le_of_dvd (by decide : 0 < 2) (hr.dvd_of_pow_eq_one 2 hpow)) hp.two_le)
  have hpos := (Module.finrank_pos : 0 < Module.finrank (A3.F p) (mixedPrimeField p ell))
  omega

lemma mixedExtension_overPrime_isCyclotomic
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hp2 : p ≠ 2) (hpe : p ≠ ell) :
    IsCyclotomicExtension {ell} (mixedPrimeField p ell) (mixedExtension p ell) := by
  have instMixedOverPrimeNeEll : NeZero ell := ⟨(Fact.out : ell.Prime).ne_zero⟩
  have instMixedOverPrimeFinite : FiniteDimensional (A3.F p) (mixedExtension p ell) := mixedFiniteOverF p ell
  have instMixedOverPrimeFiniteBaseK : FiniteDimensional (A3.F p) (mixedPrimeField p ell) :=
    FiniteDimensional.of_finrank_pos (by rw [mixedPrimeField_finrank p ell hp2 hpe]; decide)
  have instMixedOverPrimeFiniteK : FiniteDimensional (mixedPrimeField p ell) (mixedExtension p ell) :=
    FiniteDimensional.right (A3.F p) (mixedPrimeField p ell) (mixedExtension p ell)
  have instMixedOverPrimeCycloB : IsCyclotomicExtension {ell} (A3.F p) (A3.Bsub p ell) :=
    A3.isCyclotomicExtension_Bsub p ell (Fact.out : ell.Prime).pos
  have hbroot : IsPrimitiveRoot (auxiliaryRoot p ell) ell :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp (A3.primitiveRoot_spec ell (Fact.out : ell.Prime).pos)
  have hw : IsPrimitiveRoot (mixedEllRoot p ell) ell :=
    hbroot.map_of_injective (algebraMap (A3.Bsub p ell) (mixedExtension p ell)).injective
  have hBgen : IntermediateField.adjoin (A3.F p) {auxiliaryRoot p ell} = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra (A3.F p) _
      (IsCyclotomicExtension.adjoin_primitive_root_eq_top hbroot)
  have hBrange : mixedBaseRange p ell = IntermediateField.adjoin (A3.F p) {mixedEllRoot p ell} := by
    rw [mixedBaseRange, AlgHom.fieldRange_eq_map, ← hBgen, IntermediateField.adjoin_map]
    simp only [Set.image_singleton]
    rfl
  have hKgen : IntermediateField.adjoin (mixedPrimeField p ell) {mixedEllRoot p ell} = ⊤ := by
    apply IntermediateField.restrictScalars_injective (A3.F p)
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, ← hBrange,
      mixedPrime_sup_base p ell (Fact.out : p.Prime).pos]
    rfl
  have instMixedOverPrimeCycloAdjoin : IsCyclotomicExtension {ell} (mixedPrimeField p ell)
      (IntermediateField.adjoin (mixedPrimeField p ell) {mixedEllRoot p ell}) :=
    hw.intermediateField_adjoin_isCyclotomicExtension (mixedPrimeField p ell)
  exact IsCyclotomicExtension.equiv {ell} (mixedPrimeField p ell) _
    ((IntermediateField.equivOfEq hKgen).trans IntermediateField.topEquiv)

lemma mixedPrime_linearDisjoint
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hp2 : p ≠ 2) (hpe : p ≠ ell) :
    (mixedPrimeField p ell).LinearDisjoint (mixedBaseRange p ell) := by
  have instMixedLinearFinite : FiniteDimensional (A3.F p) (mixedExtension p ell) := mixedFiniteOverF p ell
  apply IntermediateField.LinearDisjoint.of_finrank_sup
  rw [mixedPrime_sup_base p ell (Fact.out : p.Prime).pos, IntermediateField.finrank_top',
    mixedPrimeField_finrank p ell hp2 hpe, mixedBaseRange_finrank]
  have h := Module.finrank_mul_finrank (A3.F p) (A3.Bsub p ell) (mixedExtension p ell)
  rw [mixedExtension_finrank p ell hp2 hpe] at h
  exact h.symm.trans (mul_comm _ _)

lemma mixedExtension_overPrime_finrank
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hp2 : p ≠ 2) (hpe : p ≠ ell) :
    Module.finrank (mixedPrimeField p ell) (mixedExtension p ell) = ell - 1 := by
  have instMixedDegreeFinite : FiniteDimensional (A3.F p) (mixedExtension p ell) := mixedFiniteOverF p ell
  obtain ⟨s, hs⟩ := IsCyclic.exists_generator (α := (ZMod ell)ˣ)
  calc
    Module.finrank (mixedPrimeField p ell) (mixedExtension p ell) =
        Module.finrank (A3.F p) (mixedBaseRange p ell) :=
      (mixedPrime_linearDisjoint p ell hp2 hpe).finrank_left_eq_finrank
        (mixedPrime_sup_base p ell (Fact.out : p.Prime).pos)
    _ = Module.finrank (A3.F p) (A3.Bsub p ell) := mixedBaseRange_finrank p ell
    _ = ell - 1 := (auxiliary_cyclic_generator p ell hpe s hs).1

lemma mixedPrime_norm_compat
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hp2 : p ≠ 2) (hpe : p ≠ ell)
    (x : A3.Bsub p ell) :
    Algebra.norm (mixedPrimeField p ell)
        (algebraMap (A3.Bsub p ell) (mixedExtension p ell) x) =
      algebraMap (A3.F p) (mixedPrimeField p ell) (Algebra.norm (A3.F p) x) := by
  have instMixedNormFinite : FiniteDimensional (A3.F p) (mixedExtension p ell) := mixedFiniteOverF p ell
  let e : A3.Bsub p ell ≃ₐ[A3.F p] mixedBaseRange p ell :=
    (IsScalarTower.toAlgHom (A3.F p) (A3.Bsub p ell) (mixedExtension p ell)).equivFieldRange
  have h := (mixedPrime_linearDisjoint p ell hp2 hpe).norm_algebraMap
    (mixedPrime_sup_base p ell (Fact.out : p.Prime).pos) (e x)
  rw [Algebra.norm_eq_of_algEquiv e] at h
  exact h

end Catalan.Thaine
end
end


-- Catalan.Thaine.CyclotomicNorm
section
noncomputable section
namespace Catalan.Thaine

lemma norm_cyclotomic_sub
    (F L : Type*) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    (ell : ℕ) [Fact ell.Prime] [IsCyclotomicExtension {ell} F L]
    (hdegree : Module.finrank F L = ell - 1)
    (w : L) (hw : IsPrimitiveRoot w ell) (x : F) :
    Algebra.norm F (algebraMap F L x - w) =
      Polynomial.eval x (Polynomial.cyclotomic ell F) := by
  classical
  have hell : ell.Prime := Fact.out
  let normCyclotomicNeZeroEll : NeZero ell := ⟨hell.ne_zero⟩
  let pb := hw.powerBasis F
  have hgen : pb.gen = w := hw.powerBasis_gen F
  have hint : IsIntegral F w := hgen ▸ pb.isIntegral_gen
  have hdim : (minpoly F w).natDegree = ell - 1 := by
    rw [← hgen, pb.natDegree_minpoly, ← pb.finrank, hdegree]
  have hmin : Polynomial.cyclotomic ell F = minpoly F w := by
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (Polynomial.cyclotomic.monic ell F)
    · apply minpoly.dvd F w
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact hw.isRoot_cyclotomic hell.pos
    · rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hell, hdim]
  rw [hmin, ← hgen, ← charpoly_leftMulMatrix pb, Matrix.eval_charpoly,
    Algebra.norm_eq_matrix_det pb.basis, map_sub, AlgHom.commutes]
  rfl

lemma norm_mixed_epsilon
    (F L : Type*) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    (ell : ℕ) [Fact ell.Prime] [IsCyclotomicExtension {ell} F L]
    (hdegree : Module.finrank F L = ell - 1)
    (w : L) (hw : IsPrimitiveRoot w ell) (z : F) (a : ℕ) (m : ℤ) :
    Algebra.norm F ((algebraMap F L z) ^ m *
      ((algebraMap F L z) ^ a - w) / (algebraMap F L z - w)) =
      (z ^ m) ^ (ell - 1) *
        Polynomial.eval (z ^ a) (Polynomial.cyclotomic ell F) /
          Polynomial.eval z (Polynomial.cyclotomic ell F) := by
  simp only [div_eq_mul_inv, map_mul, Algebra.norm_inv]
  rw [← map_zpow₀, Algebra.norm_algebraMap, hdegree,
    ← map_pow, norm_cyclotomic_sub F L ell hdegree w hw (z ^ a),
    norm_cyclotomic_sub F L ell hdegree w hw z]

end Catalan.Thaine
end
end


-- Catalan.Thaine.NormFactor
section
noncomputable section
namespace Catalan.Thaine

private lemma eval_cyclotomic_mul_sub_one
    {K : Type*} [Field K] (ell : ℕ) [Fact ell.Prime] (t : K) :
    Polynomial.eval t (Polynomial.cyclotomic ell K) * (t - 1) = t ^ ell - 1 := by
  simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_pow] using
    congrArg (Polynomial.eval t) (Polynomial.cyclotomic_prime_mul_X_sub_one K ell)

private lemma eval_cyclotomic_of_pow_self
    {K : Type*} [Field K] (ell : ℕ) [Fact ell.Prime] (t : K)
    (ht : t ≠ 1) (hpow : t ^ ell = t) :
    Polynomial.eval t (Polynomial.cyclotomic ell K) = 1 := by
  apply (mul_left_inj' (sub_ne_zero.mpr ht)).mp
  simpa only [hpow, one_mul] using eval_cyclotomic_mul_sub_one ell t

private lemma eval_cyclotomic_of_pow_inv
    {K : Type*} [Field K] (ell : ℕ) [Fact ell.Prime] (t : K)
    (ht0 : t ≠ 0) (ht : t ≠ 1) (hpow : t ^ ell = t⁻¹) :
    Polynomial.eval t (Polynomial.cyclotomic ell K) = -t⁻¹ := by
  apply (mul_left_inj' (sub_ne_zero.mpr ht)).mp
  rw [eval_cyclotomic_mul_sub_one, hpow]
  field_simp
  ring

lemma epsilon_norm_factor_eq_one
    (K : Type*) [Field K] (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime]
    (z : K) (hz : IsPrimitiveRoot z p) (a : (ZMod p)ˣ) (m : ℤ)
    (hm : z ^ (2 * m + ((a : ZMod p).val : ℤ) - 1) = 1)
    (hell : (ell ≡ 1 [MOD p]) ∨ (ell + 1 ≡ 0 [MOD p])) :
    (z ^ m) ^ (ell - 1) *
      Polynomial.eval (z ^ (a : ZMod p).val) (Polynomial.cyclotomic ell K) /
        Polynomial.eval z (Polynomial.cyclotomic ell K) = 1 := by
  have hp : p.Prime := Fact.out
  have hellprime : ell.Prime := Fact.out
  have hz0 : z ≠ 0 := hz.ne_zero hp.ne_zero
  have hz1 : z ≠ 1 := hz.ne_one hp.one_lt
  have hza : IsPrimitiveRoot (z ^ (a : ZMod p).val) p :=
    hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime a)
  have hza0 : z ^ (a : ZMod p).val ≠ 0 := pow_ne_zero _ hz0
  have hza1 : z ^ (a : ZMod p).val ≠ 1 := hza.ne_one hp.one_lt
  rcases hell with hplus | hminus
  · have hpowz : z ^ ell = z := by
      simpa only [pow_one] using pow_eq_pow_of_modEq hplus hz.pow_eq_one
    have hpowza : (z ^ (a : ZMod p).val) ^ ell = z ^ (a : ZMod p).val := by
      simpa only [pow_one] using pow_eq_pow_of_modEq hplus hza.pow_eq_one
    rw [eval_cyclotomic_of_pow_self ell z hz1 hpowz,
      eval_cyclotomic_of_pow_self ell _ hza1 hpowza, mul_one, div_one]
    rw [← zpow_natCast, ← zpow_mul]
    apply (hz.zpow_eq_one_iff_dvd _).mpr
    apply dvd_mul_of_dvd_right
    exact_mod_cast hplus.symm.dvd'
  · have hperiod : z ^ (ell + 1) = 1 := by
      simpa only [pow_zero] using pow_eq_pow_of_modEq hminus hz.pow_eq_one
    have hpowz : z ^ ell = z⁻¹ := by
      calc
        z ^ ell = (z ^ ell * z) * z⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hz0, mul_one]
        _ = z⁻¹ := by rw [← pow_succ, hperiod, one_mul]
    have hpowza : (z ^ (a : ZMod p).val) ^ ell = (z ^ (a : ZMod p).val)⁻¹ := by
      rw [← pow_mul, Nat.mul_comm _ ell, pow_mul, hpowz, inv_pow]
    rw [eval_cyclotomic_of_pow_inv ell z hz0 hz1 hpowz,
      eval_cyclotomic_of_pow_inv ell _ hza0 hza1 hpowza]
    have hdperiod : (p : ℤ) ∣ (ell : ℤ) + 1 := by
      exact_mod_cast Nat.modEq_zero_iff_dvd.mp hminus
    have hdm : (p : ℤ) ∣ 2 * m + ((a : ZMod p).val : ℤ) - 1 :=
      (hz.zpow_eq_one_iff_dvd _).mp hm
    have hfinal : z ^ (m * ((ell : ℤ) - 1) + 1 - ((a : ZMod p).val : ℤ)) = 1 := by
      apply (hz.zpow_eq_one_iff_dvd _).mpr
      have heq : m * ((ell : ℤ) - 1) + 1 - ((a : ZMod p).val : ℤ) =
          m * ((ell : ℤ) + 1) - (2 * m + ((a : ZMod p).val : ℤ) - 1) := by ring
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_right hdperiod m) hdm
    have hcast : ((ell - 1 : ℕ) : ℤ) = (ell : ℤ) - 1 := by
      have hellpos := hellprime.one_le
      omega
    calc
      (z ^ m) ^ (ell - 1) * -(z ^ (a : ZMod p).val)⁻¹ / -z⁻¹ =
          z ^ (m * ((ell : ℤ) - 1) + 1 - ((a : ZMod p).val : ℤ)) := by
        rw [zpow_sub₀ hz0, zpow_add₀ hz0, zpow_one,
          ← hcast, zpow_mul, zpow_natCast, zpow_natCast]
        field_simp
      _ = 1 := hfinal

end Catalan.Thaine
end
end


-- Catalan.Thaine.EpsilonInversion
section
noncomputable section
namespace Catalan.Thaine

lemma epsilon_inverse_root {K : Type*} [Field K]
    (z w : K) (hz : z ≠ 0) (hw : w ≠ 0) (a : ℕ) (m : ℤ)
    (hm : z ^ (2 * m + (a : ℤ) - 1) = 1) :
    (z⁻¹) ^ m * ((z⁻¹) ^ a - w) / (z⁻¹ - w) =
      z ^ m * (z ^ a - w⁻¹) / (z - w⁻¹) := by
  by_cases hzw : z * w = 1
  · have hwz : w = z⁻¹ := by
      exact eq_inv_of_mul_eq_one_right hzw
    simp [hwz]
  · have hden1 : z⁻¹ - w ≠ 0 := by
      intro h
      apply hzw
      have h' := congrArg (fun x : K => z * x) h
      have h'' : 1 - z * w = 0 := by simpa [mul_sub, hz] using h'
      exact (sub_eq_zero.mp h'').symm
    have hden2 : z - w⁻¹ ≠ 0 := by
      intro h
      apply hzw
      have h' := congrArg (fun x : K => x * w) h
      have h'' : z * w - 1 = 0 := by simpa [sub_mul, hw] using h'
      exact sub_eq_zero.mp h''
    have hzw1 : 1 - w * z ≠ 0 := by
      intro h
      apply hzw
      have := sub_eq_zero.mp h
      simpa [mul_comm] using this.symm
    have hzw2 : -1 + w * z ≠ 0 := by
      intro h
      apply hzw
      have := add_eq_zero_iff_eq_neg.mp h
      simpa [mul_comm] using this.symm
    have hzexp : z ^ ((1 : ℤ) - (a : ℤ) - 2 * m) = 1 := by
      have he : (1 : ℤ) - (a : ℤ) - 2 * m =
          -(2 * m + (a : ℤ) - 1) := by ring
      rw [he, zpow_neg, hm, inv_one]
    have hzm : (z⁻¹) ^ m = z ^ (-m) := by simp
    have hza : (z⁻¹) ^ a = z ^ (-(a : ℤ)) := by simp [zpow_natCast]
    have hcancel : z ^ (-(a : ℤ)) * z ^ a = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hz]
      simp
    have hkey : z * z ^ (-m) * z ^ (-(a : ℤ)) = z ^ m := by
      have hcomb : z * z ^ (-m) * z ^ (-(a : ℤ)) = z ^ (1 - m - (a : ℤ)) := by
        calc
          z * z ^ (-m) * z ^ (-(a : ℤ)) =
              z ^ (1 : ℤ) * z ^ (-m) * z ^ (-(a : ℤ)) := by simp
          _ = z ^ (1 + -m) * z ^ (-(a : ℤ)) := by
            rw [← zpow_add₀ hz 1 (-m)]
          _ = z ^ ((1 + -m) + -(a : ℤ)) := by
            rw [← zpow_add₀ hz (1 + -m) (-(a : ℤ))]
          _ = z ^ (1 - m - (a : ℤ)) := by congr 1
      have hrewrite : (1 : ℤ) - m - (a : ℤ) =
          m + (1 - (a : ℤ) - 2 * m) := by ring
      rw [hcomb, hrewrite, zpow_add₀ hz, hzexp, mul_one]
    have hkey' : z ^ (-m) * z ^ (-(a : ℤ)) * z = z ^ m := by
      calc
        z ^ (-m) * z ^ (-(a : ℤ)) * z = z * z ^ (-m) * z ^ (-(a : ℤ)) := by ring
        _ = z ^ m := hkey
    have hrelm : z ^ (-m) * z = z ^ a * z ^ m := by
      calc
        z ^ (-m) * z = (z ^ (-m) * z) * 1 := by rw [mul_one]
        _ = (z ^ (-m) * z) * (z ^ (-(a : ℤ)) * z ^ a) := by rw [hcancel]
        _ = (z * z ^ (-m) * z ^ (-(a : ℤ))) * z ^ a := by ring
        _ = z ^ m * z ^ a := by rw [hkey]
        _ = z ^ a * z ^ m := by ring
    rw [hzm, hza]
    apply (div_eq_div_iff hden1 hden2).2
    field_simp [hz, hw]
    linear_combination (w * z - 1) * hkey' + (w - w ^ 2 * z) * hrelm

lemma epsilon_pair_inverse_root {K : Type*} [Field K]
    (z w : K) (hz : z ≠ 0) (hw : w ≠ 0) (a : ℕ) (m : ℤ)
    (hm : z ^ (2 * m + (a : ℤ) - 1) = 1) :
    ((z⁻¹) ^ m * ((z⁻¹) ^ a - w) / (z⁻¹ - w)) *
        ((z⁻¹) ^ m * ((z⁻¹) ^ a - w⁻¹) / (z⁻¹ - w⁻¹)) =
      (z ^ m * (z ^ a - w) / (z - w)) *
        (z ^ m * (z ^ a - w⁻¹) / (z - w⁻¹)) := by
  rw [epsilon_inverse_root z w hz hw a m hm]
  rw [epsilon_inverse_root z w⁻¹ hz (inv_ne_zero hw) a m hm]
  simp only [inv_inv]
  ring

end Catalan.Thaine
end
end


-- Catalan.Density.InfiniteUnramified
section
open NumberField
noncomputable section
namespace Catalan.A3

lemma isUnramifiedAtInfinitePlaces_of_odd_exponent
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (q : ℕ) (hq : Odd q)
    (hpow : ∀ σ : L ≃ₐ[K] L, σ ^ q = 1) :
    IsUnramifiedAtInfinitePlaces K L := by
  apply IsUnramifiedAtInfinitePlaces_of_odd_card_aut
  apply Nat.not_even_iff_odd.mp
  intro hcard
  let instPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card'
    (G := L ≃ₐ[K] L) 2 hcard.two_dvd
  have hdvd : 2 ∣ q := hσ ▸ orderOf_dvd_of_pow_eq_one (hpow σ)
  exact (Nat.not_even_iff_odd.mpr hq) (even_iff_two_dvd.mpr hdvd)

end Catalan.A3
end
end

