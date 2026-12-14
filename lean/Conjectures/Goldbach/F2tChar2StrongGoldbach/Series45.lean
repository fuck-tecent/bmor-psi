import Conjectures.Goldbach.F2tChar2StrongGoldbach.FiniteBound
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series10
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series15
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series41
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series44
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Tauto

-- Adapted for this bundle from SuperPolyChar2.Part63HayesTameDictionary. See entry for licenses and changes.
section Part63HayesTameDictionary
namespace SuperPolyChar2.Part63
open Polynomial hiding map_prod
open Finset Part53HayesUnits
open scoped Classical
noncomputable section

section Jets

variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
def tameJet (c : K) (k : ℕ) : K[X] →+* Trunc K k :=
  (AdjoinRoot.mk (powerMod k)).comp (taylorAlgHom c).toRingHom

set_option maxHeartbeats 4000000 in
theorem tameJet_apply (c : K) (k : ℕ) (P : K[X]) :
    tameJet c k P = AdjoinRoot.mk (powerMod k) (taylor c P) := rfl

set_option maxHeartbeats 4000000 in
theorem tameJet_constant (c : K) (k : ℕ) (P : K[X]) :
    constant k (tameJet c k P) = P.eval c := by
  rw [tameJet_apply, constant_mk, taylor_coeff_zero]

set_option maxHeartbeats 4000000 in
theorem tameJet_eq_zero_iff (c : K) (k : ℕ) (P : K[X]) :
    tameJet c k P = 0 ↔ (X - C c) ^ (k+1) ∣ P := by
  rw [tameJet_apply, AdjoinRoot.mk_eq_zero]
  constructor
  · intro h
    have h' := map_dvd (taylorAlgHom (-c)).toRingHom h
    change taylor (-c) ((X : K[X]) ^ (k+1)) ∣ taylor (-c) (taylor c P) at h'
    simpa only [taylor_taylor, neg_add_cancel, taylor_zero, taylor_X_pow,
      map_neg, sub_eq_add_neg] using h'
  · intro h
    have h' := map_dvd (taylorAlgHom c).toRingHom h
    change taylor c ((X - C c) ^ (k+1)) ∣ taylor c P at h'
    rwa [taylor_pow, taylor_X_sub_C] at h'

set_option maxHeartbeats 4000000 in
theorem tameJet_isUnit_iff (c : K) (k : ℕ) (P : K[X]) :
    IsUnit (tameJet c k P) ↔ P.eval c ≠ 0 := by
  constructor
  · intro h
    simpa only [tameJet_constant] using (h.map (constant k)).ne_zero
  · intro h
    have hc : (C (P.eval c)⁻¹ * taylor c P).coeff 0 = 1 := by
      rw [coeff_C_mul, taylor_coeff_zero, inv_mul_cancel₀ h]
    have hu := mk_isUnit k hc
    rw [map_mul, IsUnit.mul_iff] at hu
    exact hu.2

variable {ι : Type*} [Fintype ι] {M : K[X]} (γ : ι → K) (m : ι → ℕ)

set_option maxHeartbeats 4000000 in
def tameResidueHom (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) :
    AdjoinRoot M →+* ((i : ι) → Trunc K (m i)) :=
  RingHom.pi (f := fun i => Trunc K (m i)) fun i =>
    Ideal.Quotient.lift (Ideal.span {M}) (tameJet (γ i) (m i)) (by
      intro P hP
      apply (tameJet_eq_zero_iff (γ i) (m i) P).2
      have hd : M ∣ P := Ideal.mem_span_singleton.mp hP
      rw [hM] at hd
      exact (dvd_prod_of_mem (fun j => (X - C (γ j)) ^ (m j+1)) (mem_univ i)).trans hd)

set_option maxHeartbeats 4000000 in
theorem tameResidueHom_mk (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1))
    (P : K[X]) (i : ι) :
    tameResidueHom γ m hM (AdjoinRoot.mk M P) i = tameJet (γ i) (m i) P := rfl

set_option maxHeartbeats 4000000 in
theorem tameResidueHom_bijective (hγ : Function.Injective γ)
    (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) :
    Function.Bijective (tameResidueHom γ m hM) := by
  let D := fun i => (X - C (γ i)) ^ (m i+1)
  have hc : Pairwise (Function.onFun IsCoprime D) :=
    fun _ _ hij => (pairwise_coprime_X_sub_C hγ hij).pow
  constructor
  · intro x y h
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [AdjoinRoot.mk_eq_mk, hM]
    apply Fintype.prod_dvd_of_coprime hc
    intro i
    apply (tameJet_eq_zero_iff (γ i) (m i) (P-Q)).1
    rw [map_sub, sub_eq_zero]
    exact congrFun h i
  · intro y
    choose U hU using fun i => AdjoinRoot.mk_surjective (y i)
    let I := fun i => (Ideal.span {D i} : Ideal K[X])
    have hcI : Pairwise (Function.onFun IsCoprime I) :=
      fun i j hij => (Ideal.isCoprime_span_singleton_iff (D i) (D j)).2 (hc hij)
    obtain ⟨z, hz⟩ := Ideal.quotientInfToPiQuotient_surj hcI
      (fun i => Ideal.Quotient.mk (I i) (taylor (-γ i) (U i)))
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨AdjoinRoot.mk M P, ?_⟩
    funext i
    have he : AdjoinRoot.mk (D i) P = AdjoinRoot.mk (D i) (taylor (-γ i) (U i)) :=
      congrFun hz i
    have h := (tameJet_eq_zero_iff (γ i) (m i) _).2 (AdjoinRoot.mk_eq_mk.mp he)
    rw [map_sub, sub_eq_zero] at h
    rw [tameResidueHom_mk, h, tameJet_apply, taylor_taylor, add_neg_cancel,
      taylor_zero, hU]

set_option maxHeartbeats 4000000 in
def tameResidueEquiv (hγ : Function.Injective γ)
    (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) :
    AdjoinRoot M ≃+* ((i : ι) → Trunc K (m i)) :=
  RingEquiv.ofBijective (tameResidueHom γ m hM) (tameResidueHom_bijective γ m hγ hM)

set_option maxHeartbeats 4000000 in
def tameUnitsEquiv (hγ : Function.Injective γ)
    (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) :
    (AdjoinRoot M)ˣ ≃* ((i : ι) → (Trunc K (m i))ˣ) :=
  (Units.mapEquiv (tameResidueEquiv γ m hγ hM).toMulEquiv).trans MulEquiv.piUnits

set_option maxHeartbeats 4000000 in
theorem tameUnitsEquiv_val (hγ : Function.Injective γ)
    (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) (u : (AdjoinRoot M)ˣ) (i : ι) :
    (tameUnitsEquiv γ m hγ hM u i).val = tameResidueHom γ m hM u.val i := rfl

set_option maxHeartbeats 4000000 in
def tameRayEquiv (hγ : Function.Injective γ)
    (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) (k : ℕ) :
    Part53RaySeries.Ray M k ≃* SplitFiberBox K m k :=
  (tameUnitsEquiv γ m hγ hM).prodCongr (MulEquiv.refl _)

set_option maxHeartbeats 4000000 in
theorem tameSplitPresentation (hM : M.Monic) (hs : M.Splits) :
    M = ∏ z : M.roots.toFinset, (X - C (z : K)) ^ ((rootMultiplicity z.val M - 1)+1) := by
  calc
    M = ∏ z : M.roots.toFinset, (X - C (z : K)) ^ rootMultiplicity z.val M := by
      rw [prod_coe_sort M.roots.toFinset (fun x => (X - C x) ^ rootMultiplicity x M),
        ← prod_multiset_root_eq_finset_root]
      exact hs.eq_prod_roots_of_monic hM
    _ = _ := by
      apply prod_congr rfl
      intro z _
      have hz := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp z.property)
      rw [count_roots] at hz
      rw [Nat.sub_add_cancel hz]

end Jets

section Relative

variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Finite E]
  [Algebra F E]

omit [Fintype F] [Finite E] in
set_option maxHeartbeats 4000000 in
theorem tameJet_incl (c : F) (k : ℕ) (P : F[X]) :
    truncFiberIncl F E k (tameJet c k P) =
      tameJet (algebraMap F E c) k (P.map (algebraMap F E)) := by
  rw [tameJet_apply, truncFiberIncl_mk, Polynomial.map_taylor, tameJet_apply]

set_option maxHeartbeats 4000000 in
def tameLinear (c : F) (k : ℕ) (x : E) (hx : algebraMap F E c ≠ x) : (Trunc E k)ˣ :=
  ((tameJet_isUnit_iff (algebraMap F E c) k (X-C x)).2 (by
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr hx)).unit

omit [Fintype F] [Finite E] in
set_option maxHeartbeats 4000000 in
theorem tameLinear_val (c : F) (k : ℕ) (x : E) (hx : algebraMap F E c ≠ x) :
    (tameLinear F c k x hx).val = tameJet (algebraMap F E c) k (X-C x) :=
  IsUnit.unit_spec _

omit [Fintype F] [Finite E] in
set_option maxHeartbeats 4000000 in
theorem tameJet_linear (c : F) (k : ℕ) (x : E) :
    tameJet (algebraMap F E c) k (X-C x) = AdjoinRoot.root (powerMod k) +
      AdjoinRoot.of (powerMod k) (algebraMap F E c) - AdjoinRoot.of (powerMod k) x := by
  rw [tameJet_apply, map_sub, taylor_X, taylor_C, map_sub, map_add]
  rfl

set_option maxHeartbeats 4000000 in
theorem tameLinear_iterate (c : F) (k : ℕ) (x : E) (hx : algebraMap F E c ≠ x) (i : ℕ) :
    ((Units.map (truncFiberFrob F E k).toMonoidHom)^[i] (tameLinear F c k x hx)).val =
      tameJet (algebraMap F E c) k
        (X - C ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i) x)) := by
  induction i with
  | zero => exact tameLinear_val F c k x hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    change truncFiberFrob F E k
      (((Units.map (truncFiberFrob F E k).toMonoidHom)^[i] (tameLinear F c k x hx)).val) = _
    rw [ih, pow_succ', tameJet_linear, tameJet_linear, map_sub, map_add,
      truncFiberFrob_of, truncFiberFrob_of, AlgEquiv.commutes]
    simp [truncFiberFrob]

set_option maxHeartbeats 4000000 in
theorem tameLinear_norm (c : F) (k : ℕ) (x : E) (hx : algebraMap F E c ≠ x) :
    (normFiberPrefix (truncFiberFrob F E k) (tameLinear F c k x hx)
      (Module.finrank F E)).val =
    tameJet (algebraMap F E c) k (∏ i ∈ range (Module.finrank F E),
      (X - C ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i) x))) := by
  unfold normFiberPrefix
  rw [Units.coe_prod, map_prod]
  apply prod_congr rfl
  intro i _
  exact tameLinear_iterate F c k x hx i

set_option maxHeartbeats 4000000 in
theorem tameFrobenius_product (x : E) :
    (∏ i ∈ range (Module.finrank F E),
      (X - C ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i) x))) =
    ((minpoly F x) ^ (Module.finrank F E / (minpoly F x).natDegree)).map
      (algebraMap F E) := by
  let : Fintype E := Fintype.ofFinite E
  let G := Gal(E/F)
  let O := MulAction.orbit G x
  let H := MulAction.stabilizer G x
  let p := minpoly F x
  let P := p.map (algebraMap F E)
  have hi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hp : p.Monic := minpoly.monic hi
  have hP : P.Monic := hp.map _
  have hs : P.Splits := Normal.splits inferInstance x
  have hn : P.roots.Nodup := nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable F x))
  let S : Finset E := ⟨P.roots, hn⟩
  have horb : (S : Set E) = O := by
    ext y
    change y ∈ P.roots ↔ y ∈ MulAction.orbit Gal(E/F) x
    rw [mem_roots hP.ne_zero, IsRoot.def, ← Normal.minpoly_eq_iff_mem_orbit,
      eq_comm (a := minpoly F y), minpoly.eq_iff_aeval_eq_zero (minpoly.irreducible hi) hp]
    exact iff_of_eq (congrArg (· = 0) (eval_map_algebraMap p y))
  have ho : (∏ z : O, (X - C (z : E))) = P := by
    calc
      _ = ∏ z ∈ S, (X - C z) :=
        (prod_subtype S (p := fun y => y ∈ O) (Set.ext_iff.mp horb) (fun y => X - C y)).symm
      _ = P := (hs.eq_prod_roots_of_monic hP).symm
  have hpow : (∏ i ∈ range (Module.finrank F E),
      (X - C ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i) x))) =
      P ^ Fintype.card H := by
    calc
      _ = ∏ σ : Gal(E/F), (X - C (σ x)) := by
        rw [prod_range]
        exact Fintype.prod_bijective _
          (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E) _ _ (fun _ => rfl)
      _ = ∏ z : O × H, (X - C (z.1 : E)) :=
        Fintype.prod_equiv (MulAction.orbitProdStabilizerEquivGroup G x).symm _ _ (fun _ => rfl)
      _ = P ^ Fintype.card H := by
        rw [Fintype.prod_prod_type]
        simp only [prod_const, card_univ, Finset.prod_pow, ho]
  have hdeg := congrArg natDegree hpow
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _), natDegree_pow,
    show P.natDegree = p.natDegree from hp.natDegree_map _] at hdeg
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one] at hdeg
  have he : Module.finrank F E / (minpoly F x).natDegree = Fintype.card H := by
    rw [hdeg]
    exact Nat.mul_div_cancel _ (minpoly.natDegree_pos hi)
  rw [hpow, he, Polynomial.map_pow]

omit [Fintype F] in

set_option maxHeartbeats 4000000 in
theorem tameNormUnit (M : F[X]) (x : E) (hx : aeval x M ≠ 0) :
    IsUnit (AdjoinRoot.mk M ((minpoly F x) ^
      (Module.finrank F E / (minpoly F x).natDegree))) := by
  rw [map_pow]
  apply IsUnit.pow
  apply (Part46l4.unit_mk_iff _ _).2
  apply (minpoly.irreducible (Algebra.IsIntegral.isIntegral x :
    IsIntegral F x)).coprime_iff_not_dvd.2
  rintro ⟨P, rfl⟩
  exact hx (by rw [map_mul, minpoly.aeval, zero_mul])

variable {ι : Type*} [Fintype ι] {M : F[X]} (γ : ι → F) (m : ι → ℕ)

omit [Fintype F] [Finite E] in
set_option maxHeartbeats 4000000 in
theorem tameGood_iff (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) (x : E) :
    aeval x M ≠ 0 ↔ ∀ i, algebraMap F E (γ i) ≠ x := by
  rw [hM, map_prod, prod_ne_zero_iff]
  simp only [map_pow, map_sub, aeval_X, aeval_C, mem_univ, forall_true_left,
    pow_ne_zero_iff (Nat.succ_ne_zero _), sub_ne_zero]
  exact forall_congr' fun _ => ne_comm

set_option maxHeartbeats 4000000 in
theorem tameNorm_finite_coordinate (hγ : Function.Injective γ)
    (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) (x : E) (hx : aeval x M ≠ 0) (i : ι) :
    Units.map (truncFiberIncl F E (m i)).toMonoidHom
      (tameUnitsEquiv γ m hγ hM (tameNormUnit F M x hx).unit i) =
    normFiberPrefix (truncFiberFrob F E (m i))
      (tameLinear F (γ i) (m i) x ((tameGood_iff F γ m hM x).mp hx i))
      (Module.finrank F E) := by
  apply Units.ext
  change truncFiberIncl F E (m i)
    (tameUnitsEquiv γ m hγ hM (tameNormUnit F M x hx).unit i).val = _
  rw [tameUnitsEquiv_val, IsUnit.unit_spec, tameResidueHom_mk, tameJet_incl,
    tameLinear_norm, tameFrobenius_product]

set_option maxHeartbeats 4000000 in
def tameNormRay (M : F[X]) (k : ℕ) (x : E) (hx : aeval x M ≠ 0) :
    Part53RaySeries.Ray M k :=
  ((tameNormUnit F M x hx).unit, reverseUnit k
    ((minpoly.monic (Algebra.IsIntegral.isIntegral x : IsIntegral F x)).pow
      (Module.finrank F E / (minpoly F x).natDegree)))

set_option maxHeartbeats 4000000 in
theorem tameNormRay_finite (hγ : Function.Injective γ)
    (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) (k : ℕ)
    (x : E) (hx : aeval x M ≠ 0) (i : ι) :
    Units.map (truncFiberIncl F E (m i)).toMonoidHom
      ((tameRayEquiv γ m hγ hM k (tameNormRay F M k x hx)).1 i) =
    normFiberPrefix (truncFiberFrob F E (m i))
      (tameLinear F (γ i) (m i) x ((tameGood_iff F γ m hM x).mp hx i))
      (Module.finrank F E) :=
  tameNorm_finite_coordinate F γ m hγ hM x hx i

omit [Fintype F] in

set_option maxHeartbeats 4000000 in
theorem tameNormUnit_iff (M : F[X]) (x : E) :
    IsUnit (AdjoinRoot.mk M ((minpoly F x) ^
      (Module.finrank F E / (minpoly F x).natDegree))) ↔ aeval x M ≠ 0 := by
  refine ⟨fun hu h => ?_, tameNormUnit F M x⟩
  have hi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have he : 0 < Module.finrank F E / (minpoly F x).natDegree :=
    Nat.div_pos (minpoly.natDegree_le x) (minpoly.natDegree_pos hi)
  rw [map_pow, isUnit_pow_iff he.ne', Part46l4.unit_mk_iff,
    (minpoly.irreducible hi).coprime_iff_not_dvd] at hu
  exact hu (minpoly.dvd F x h)

omit [Fintype F] in
set_option maxHeartbeats 4000000 in
private theorem tameValue_pow (v : Part53RayEuler.MonicWeight F)
    {P : F[X]} (hp : P.Monic) (e : ℕ) :
    v.value (P^e) (hp.pow e) = v.value P hp ^ e := by
  induction e with
  | zero => simpa using v.one
  | succ e ih =>
    have h := congrArg (fun z : {Q : F[X] // Q.Monic} => v.value z.val z.property)
      (Subtype.ext (pow_succ P e) :
        (⟨P^(e+1), hp.pow (e+1)⟩ : {Q : F[X] // Q.Monic}) =
          ⟨P^e * P, (hp.pow e).mul hp⟩)
    rw [pow_succ (v.value P hp) e]
    exact h.trans ((v.mul (hp.pow e) hp).trans (by rw [ih]))

omit [Fintype F] in

set_option maxHeartbeats 4000000 in
theorem tameNormRay_summand (M : F[X]) (k : ℕ) (χ : Part53RaySeries.Ray M k →* ℂ)
    (x : E) :
    (if hp : (minpoly F x).Monic then
        (Part53RayEuler.rayWeight M k χ).value (minpoly F x) hp else 0) ^
        (Module.finrank F E / (minpoly F x).natDegree) =
    if hx : aeval x M ≠ 0 then χ (tameNormRay F M k x hx) else 0 := by
  have hp := minpoly.monic (Algebra.IsIntegral.isIntegral x : IsIntegral F x)
  rw [dite_eq_left hp, ← tameValue_pow]
  change Part53RayPolynomial.rayValue M k χ ((minpoly F x) ^
    (Module.finrank F E / (minpoly F x).natDegree)) (hp.pow _) = _
  unfold Part53RayPolynomial.rayValue Part53RaySeries.point
  by_cases hx : aeval x M ≠ 0
  · rw [dite_eq_left hx, dite_eq_left (tameNormUnit F M x hx)]
    rfl
  · rw [dite_eq_right hx, dite_eq_right ((tameNormUnit_iff F M x).not.mpr hx)]
    rfl

end Relative

section Descent

variable (K : Type*) [Field K] {F : Type*} [Field F] [Finite F] [Algebra K F]

set_option maxHeartbeats 4000000 in
theorem tamePolyNorm_exists (P : F[X]) :
    ∃ A : K[X], A.map (algebraMap K F) = ∏ σ : Gal(F/K), P.map σ.toRingHom := by
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  intro n
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).2
  intro τ
  have he : (∏ σ : Gal(F/K), P.map σ.toRingHom).map τ.toRingHom =
      (∏ σ : Gal(F/K), P.map σ.toRingHom) := by
    rw [Polynomial.map_prod]
    apply Fintype.prod_equiv (Equiv.mulLeft τ)
    intro σ
    rw [Polynomial.map_map]
    rfl
  have hc := congrArg (fun Q : F[X] => Q.coeff n) he
  rw [coeff_map] at hc
  exact hc

set_option maxHeartbeats 4000000 in
def tamePolyNorm (P : F[X]) : K[X] := (tamePolyNorm_exists K P).choose

set_option maxHeartbeats 4000000 in
theorem tamePolyNorm_map (P : F[X]) :
    (tamePolyNorm K P).map (algebraMap K F) = ∏ σ : Gal(F/K), P.map σ.toRingHom :=
  (tamePolyNorm_exists K P).choose_spec

set_option maxHeartbeats 4000000 in
theorem tamePolyNorm_monic {P : F[X]} (hp : P.Monic) : (tamePolyNorm K P).Monic := by
  apply (Polynomial.monic_map_iff (f := algebraMap K F)).1
  rw [tamePolyNorm_map]
  exact monic_prod_of_monic _ _ fun σ _ => hp.map σ.toRingHom

set_option maxHeartbeats 4000000 in
theorem tamePolyNorm_one :
    tamePolyNorm K (1 : F[X]) = 1 := by
  apply Polynomial.map_injective (algebraMap K F) (algebraMap K F).injective
  simp [tamePolyNorm_map]

set_option maxHeartbeats 4000000 in
theorem tamePolyNorm_mul (P Q : F[X]) :
    tamePolyNorm K (P * Q) = tamePolyNorm K P * tamePolyNorm K Q := by
  apply Polynomial.map_injective (algebraMap K F) (algebraMap K F).injective
  simp only [tamePolyNorm_map, Polynomial.map_mul, prod_mul_distrib]

set_option maxHeartbeats 4000000 in
theorem tamePolyNorm_congr (M : K[X]) {P Q : F[X]}
    (h : AdjoinRoot.mk (M.map (algebraMap K F)) P =
      AdjoinRoot.mk (M.map (algebraMap K F)) Q) :
    AdjoinRoot.mk M (tamePolyNorm K P) = AdjoinRoot.mk M (tamePolyNorm K Q) := by
  rw [AdjoinRoot.mk_eq_mk, ← Polynomial.map_dvd_map' (algebraMap K F),
    Polynomial.map_sub, tamePolyNorm_map, tamePolyNorm_map, ← AdjoinRoot.mk_eq_mk,
    map_prod, map_prod]
  apply prod_congr rfl
  intro σ _
  rw [AdjoinRoot.mk_eq_mk, ← Polynomial.map_sub]
  have hc : σ.toRingHom.comp (algebraMap K F) = algebraMap K F := by
    ext a
    exact σ.commutes a
  have hd := map_dvd (Polynomial.mapRingHom σ.toRingHom) (AdjoinRoot.mk_eq_mk.mp h)
  simpa only [coe_mapRingHom, Polynomial.map_map, hc] using hd

variable (F)

set_option maxHeartbeats 4000000 in
def tameResidueNorm (M : K[X]) :
    AdjoinRoot (M.map (algebraMap K F)) →* AdjoinRoot M := by
  let R := AdjoinRoot (M.map (algebraMap K F))
  let lift := fun z : R => (AdjoinRoot.mk_surjective z).choose
  have hl (z : R) : AdjoinRoot.mk (M.map (algebraMap K F)) (lift z) = z :=
    (AdjoinRoot.mk_surjective z).choose_spec
  refine { toFun := fun z => AdjoinRoot.mk M (tamePolyNorm K (lift z))
           map_one' := ?_
           map_mul' := ?_ }
  · have h := tamePolyNorm_congr K M (P := lift 1) (Q := (1 : F[X]))
      (by rw [hl, map_one])
    rwa [tamePolyNorm_one, map_one] at h
  · intro z w
    have h := tamePolyNorm_congr K M (P := lift (z*w)) (Q := lift z * lift w)
      (by rw [hl, map_mul, hl, hl])
    rwa [tamePolyNorm_mul, map_mul] at h

set_option maxHeartbeats 4000000 in
theorem tameResidueNorm_mk (M : K[X]) (P : F[X]) :
    tameResidueNorm K F M (AdjoinRoot.mk (M.map (algebraMap K F)) P) =
      AdjoinRoot.mk M (tamePolyNorm K P) :=
  tamePolyNorm_congr K M (AdjoinRoot.mk_surjective
    (AdjoinRoot.mk (M.map (algebraMap K F)) P)).choose_spec

end Descent

section Tower

variable (K F : Type*) [Field K] [Fintype K] [Field F] [Fintype F] [Algebra K F]
  {E : Type*} [Field E] [Finite E] [Algebra F E] [Algebra K E] [IsScalarTower K F E]

set_option maxHeartbeats 4000000 in
theorem tamePolyNorm_map_frob (P : F[X]) :
    (tamePolyNorm K P).map (algebraMap K F) =
    ∏ i ∈ range (Module.finrank K F),
      P.map (FiniteField.frobeniusAlgEquivOfAlgebraic K F ^ i).toRingHom := by
  rw [tamePolyNorm_map, prod_range]
  exact (Fintype.prod_bijective _
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K F)
    _ (fun σ => P.map σ.toRingHom) (fun _ => rfl)).symm

omit [IsScalarTower K F E] in
set_option maxHeartbeats 4000000 in
theorem tameFrob_map_lift (P : F[X]) (i : ℕ) :
    (P.map (FiniteField.frobeniusAlgEquivOfAlgebraic K F ^ i).toRingHom).map
      (algebraMap F E) =
    (P.map (algebraMap F E)).map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ i).toRingHom := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext a
  change algebraMap F E ((FiniteField.frobeniusAlgEquivOfAlgebraic K F ^ i) a) =
    (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ i) (algebraMap F E a)
  rw [AlgEquiv.coe_pow, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, map_pow]

omit [IsScalarTower K F E] in
set_option maxHeartbeats 4000000 in
theorem tameFrob_tower (x : E) (i j : ℕ) :
    (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ i)
      ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ j) x) =
    (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ (Module.finrank K F * j + i)) x := by
  simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  rw [Module.card_eq_pow_finrank (K := K) (V := F), pow_add, pow_mul, pow_mul]

set_option maxHeartbeats 4000000 in
private theorem tameRange_prod {R : Type*} [CommMonoid R] (g : ℕ → R) (s r : ℕ) :
    (∏ i ∈ range s, ∏ j ∈ range r, g (s * j + i)) = ∏ u ∈ range (s * r), g u := by
  rw [prod_comm]
  induction r with
  | zero => simp
  | succ r ih => rw [prod_range_succ, ih, Nat.mul_succ, prod_range_add]

set_option maxHeartbeats 4000000 in
theorem tamePolyNorm_minpoly_tower (x : E) :
    tamePolyNorm K ((minpoly F x) ^ (Module.finrank F E / (minpoly F x).natDegree)) =
    (minpoly K x) ^ (Module.finrank K E / (minpoly K x).natDegree) := by
  apply Polynomial.map_injective (algebraMap K F) (algebraMap K F).injective
  apply Polynomial.map_injective (algebraMap F E) (algebraMap F E).injective
  have hc : (algebraMap F E).comp (algebraMap K F) = algebraMap K E :=
    (IsScalarTower.algebraMap_eq K F E).symm
  rw [tamePolyNorm_map_frob, Polynomial.map_map, hc, ← tameFrobenius_product K x,
    ← Module.finrank_mul_finrank K F E, ← tameRange_prod, Polynomial.map_prod]
  apply prod_congr rfl
  intro i _
  rw [tameFrob_map_lift, ← tameFrobenius_product F x, Polynomial.map_prod]
  apply prod_congr rfl
  intro j _
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  exact congrArg (fun a : E => X - C a) (tameFrob_tower K F x i j)

omit [Fintype K] [Fintype F] [Finite E] in

set_option maxHeartbeats 4000000 in
theorem tameGood_tower (M : K[X]) (x : E) :
    aeval x (M.map (algebraMap K F)) = aeval x M := by
  rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq, aeval_def]

set_option maxHeartbeats 4000000 in
theorem tameNormRay_tower_fst (M : K[X]) (k : ℕ) (x : E) (hx : aeval x M ≠ 0) :
    Units.map (tameResidueNorm K F M)
      (tameNormRay F (M.map (algebraMap K F)) k x (by rwa [tameGood_tower])).1 =
    (tameNormRay K M k x hx).1 := by
  apply Units.ext
  change tameResidueNorm K F M
    (tameNormUnit F (M.map (algebraMap K F)) x (by rwa [tameGood_tower])).unit.val = (tameNormUnit K M x hx).unit.val
  rw [IsUnit.unit_spec, IsUnit.unit_spec, tameResidueNorm_mk, tamePolyNorm_minpoly_tower]

end Tower

section Census

variable (K E : Type*) [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]

set_option maxHeartbeats 4000000 in
theorem tameNormRay_trace (M : K[X]) (k : ℕ) (χ : Part53RaySeries.Ray M k →* ℂ) :
    (Part53RayEuler.rayWeight M k χ).trace (Module.finrank K E) =
    ∑ x : {x : E // aeval x M ≠ 0}, χ (tameNormRay K M k x.val x.property) := by
  rw [hayes_euler_trace_eq_minpoly_power_sum (E := E) _ Module.finrank_pos.ne'
    (Module.natCard_eq_pow_finrank (K := K) (V := E))]
  simp_rw [tameNormRay_summand K M k χ]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x : E => aeval x M ≠ 0)]
  have hn (x : {x : E // ¬ aeval x M ≠ 0}) :
      (if hx : aeval x.val M ≠ 0 then χ (tameNormRay K M k x.val hx) else 0) = 0 :=
    dite_eq_right x.property
  simp_rw [hn]
  rw [sum_const_zero, add_zero]
  exact sum_congr rfl fun x _ => dite_eq_left x.property

omit [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem tameGood_card_lower {M : K[X]} (hm : M.Monic) :
    Fintype.card E - M.natDegree ≤ Fintype.card {x : E // aeval x M ≠ 0} := by
  have hc := M.ncard_rootSet_le E
  have hset : M.rootSet E = {x : E | aeval x M = 0} := by
    ext x
    exact mem_rootSet_of_ne hm.ne_zero
  rw [hset, Set.ncard_ofPred, Nat.card_eq_fintype_card] at hc
  rw [Fintype.card_subtype_compl (fun x : E => aeval x M = 0)]
  exact Nat.sub_le_sub_left hc _

end Census

section Stride

variable {K : Type*} [Field K] [Finite K]

set_option maxHeartbeats 4000000 in
theorem tameEvenSplitStride (M : K[X]) (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ s : ℕ, 0 < s ∧ Even s ∧ ∀ _ : NeZero s,
      (M.map (algebraMap K (FiniteField.Extension K p s))).Splits := by
  let d := Module.finrank K M.SplittingField
  have hd : 0 < d := Module.finrank_pos
  refine ⟨d + d, Nat.add_pos_left hd _, ⟨d, rfl⟩, ?_⟩
  intro hs
  let F := FiniteField.Extension K p (d+d)
  have h : Module.finrank K M.SplittingField ∣ Module.finrank K F := by
    rw [show Module.finrank K F = d+d from FiniteField.finrank_extension K p (d+d)]
    exact dvd_add dvd_rfl dvd_rfl
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd h
  exact (SplittingField.splits M).of_algHom f

end Stride

end
end SuperPolyChar2.Part63

end Part63HayesTameDictionary

-- Adapted for this bundle from SuperPolyChar2.Part63HayesSplitPull. See entry for licenses and changes.
section Part63HayesSplitPull
namespace SuperPolyChar2.Part63

open Polynomial Finset Part53HayesUnits Part53RaySeries
open scoped Classical
noncomputable section

section Relative

variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Finite E]
  [Algebra F E] {ι : Type*} [Fintype ι] {M : F[X]}
  (γ : ι → F) (m : ι → ℕ)

set_option maxHeartbeats 4000000 in
def splitPointBox (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) (k : ℕ) (x : E)
    (hx : aeval x M ≠ 0) : SplitFiberBox E m k :=
  (fun i => tameLinear F (γ i) (m i) x ((tameGood_iff F γ m hM x).mp hx i),
    reverseUnit k (monic_X_sub_C x))

omit [Fintype F] [Finite E] in
set_option maxHeartbeats 4000000 in
theorem splitPointBox_top (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) (k : ℕ)
    (x : E) (hx : aeval x M ≠ 0) :
    ((splitPointBox F γ m hM k x hx).2.val).val =
      AdjoinRoot.mk (powerMod k) (1 - C x * X) :=
  wild_linear_label k x

set_option maxHeartbeats 4000000 in
theorem splitPointBox_norm_eq_ray
    (hγ : Function.Injective γ) (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) (k : ℕ)
    (x : E) (hx : aeval x M ≠ 0) :
    splitBoxNormBase F E m k (splitPointBox F γ m hM k x hx) =
      tameRayEquiv γ m hγ hM k (tameNormRay F M k x hx) := by
  apply Prod.ext
  · funext i
    apply Units.map_injective (f := (truncFiberIncl F E (m i)).toMonoidHom)
      (truncFiberIncl_injective F (m i))
    exact (wildUnitNormBase_spec F _).trans
      (tameNormRay_finite F γ m hγ hM k x hx i).symm
  · exact wildTopNormBase_linear F k x
      ((minpoly.monic (Algebra.IsIntegral.isIntegral x : IsIntegral F x)).pow _)
      (tameFrobenius_product F x).symm

end Relative

section Top

variable (K F : Type*) [Field K] [Field F] [Fintype K] [Fintype F]
  [Algebra K F] {E : Type*} [Field E] [Finite E] [Algebra F E]
  [Algebra K E] [IsScalarTower K F E]

set_option maxHeartbeats 4000000 in
theorem tameNormRay_tower_snd (M : K[X]) (k : ℕ) (x : E)
    (hx : aeval x M ≠ 0)
    (hy : aeval x (M.map (algebraMap K F)) ≠ 0) :
    wildTopNormBase K F k (tameNormRay F (M.map (algebraMap K F)) k x hy).2 =
      (tameNormRay K M k x hx).2 := by
  let u := reverseUnit k (monic_X_sub_C x)
  have hF : wildTopNormBase F E k u = (tameNormRay F _ k x hy).2 :=
    wildTopNormBase_linear F k x
      ((minpoly.monic (Algebra.IsIntegral.isIntegral x : IsIntegral F x)).pow _)
      (tameFrobenius_product F x).symm
  have hK : wildTopNormBase K E k u = (tameNormRay K _ k x hx).2 :=
    wildTopNormBase_linear K k x
      ((minpoly.monic (Algebra.IsIntegral.isIntegral x : IsIntegral K x)).pow _)
      (tameFrobenius_product K x).symm
  rw [← hF, wildTopNormBase_tower, hK]

set_option maxHeartbeats 4000000 in
theorem splitPointBox_abs_top {ι : Type*} [Fintype ι]
    {M : K[X]} (γ : ι → F) (m : ι → ℕ)
    (hMF : M.map (algebraMap K F) = ∏ i, (X - C (γ i)) ^ (m i+1)) (k : ℕ) (x : E)
    (hx : aeval x M ≠ 0) (hy : aeval x (M.map (algebraMap K F)) ≠ 0) :
    wildTopNormBase K F k
        (splitBoxNormBase F E m k (splitPointBox F γ m hMF k x hy)).2 =
      (tameNormRay K M k x hx).2 := by
  change wildTopNormBase K F k
      (wildTopNormBase F E k (reverseUnit k (monic_X_sub_C x))) = _
  rw [wildTopNormBase_tower]
  exact wildTopNormBase_linear K k x
    ((minpoly.monic (Algebra.IsIntegral.isIntegral x : IsIntegral K x)).pow _)
    (tameFrobenius_product K x).symm

end Top

section Absolute

variable (K F : Type*) [Field K] [Field F] [Fintype K] [Fintype F] [Algebra K F]

set_option maxHeartbeats 4000000 in
def absoluteHayesRayNorm (M : K[X]) (k : ℕ) :
    Ray (M.map (algebraMap K F)) k →* Ray M k :=
  (Units.map (tameResidueNorm K F M)).prodMap (wildTopNormBase K F k)

variable {E : Type*} [Field E] [Finite E] [Algebra F E] [Algebra K E] [IsScalarTower K F E]

set_option maxHeartbeats 4000000 in
theorem absoluteHayesRayNorm_apply (M : K[X]) (k : ℕ) (x : E) (hx : aeval x M ≠ 0) :
    absoluteHayesRayNorm K F M k
        (tameNormRay F (M.map (algebraMap K F)) k x (by rwa [tameGood_tower])) =
      tameNormRay K M k x hx := by
  apply Prod.ext
  · exact tameNormRay_tower_fst K F M k x hx
  · exact tameNormRay_tower_snd K F M k x hx (by rwa [tameGood_tower])

variable {ι : Type*} [Fintype ι] {M : K[X]} (γ : ι → F) (m : ι → ℕ)

set_option maxHeartbeats 4000000 in
def splitHayesPull (hγ : Function.Injective γ)
    (hMF : M.map (algebraMap K F) = ∏ i, (X - C (γ i)) ^ (m i+1)) (k : ℕ) :
    SplitFiberBox F m k →* Ray M k :=
  (absoluteHayesRayNorm K F M k).comp (tameRayEquiv γ m hγ hMF k).symm.toMonoidHom

set_option maxHeartbeats 4000000 in
theorem splitHayesPull_splitPointBox (hγ : Function.Injective γ)
    (hMF : M.map (algebraMap K F) = ∏ i, (X - C (γ i)) ^ (m i+1)) (k : ℕ) (x : E)
    (hx : aeval x M ≠ 0) :
    splitHayesPull K F γ m hγ hMF k
      (splitBoxNormBase F E m k
        (splitPointBox F γ m hMF k x (by rwa [tameGood_tower K F]))) =
      tameNormRay K M k x hx := by
  rw [splitPointBox_norm_eq_ray F γ m hγ hMF]
  change absoluteHayesRayNorm K F M k
    ((tameRayEquiv γ m hγ hMF k).symm (tameRayEquiv γ m hγ hMF k (tameNormRay F _ k x _))) = _
  rw [MulEquiv.symm_apply_apply]
  exact absoluteHayesRayNorm_apply K F M k x hx

end Absolute

section Count

variable {A ι : Type*} (F : Type*) [Field F] [Fintype F]
  {E : Type*} [Field E] [Finite E] [Algebra F E] {m : ι → ℕ} {k : ℕ}
  [Fintype (SplitFiberBox F m k)] [Fintype (SplitFiberBox E m k)]

open GoldbachF2tExp2CorrAux.Part27a1 Part53RayPolynomial Part53RayEuler

set_option maxHeartbeats 4000000 in
theorem splitHayes_count_of_lang (S : Finset A) (f : A → SplitFiberBox E m k)
    {B : ℝ} (hB : 0 ≤ B)
    (hcount : ∀ z ∈ S, (∑ x ∈ S, (univ.filter (fun y =>
      splitFiberSolution F (f x) (f z) y)).card : ℕ) ≤ B) :
    ∀ g, labelledFiberCard S (splitBoxNormBase F E m k ∘ f) g ≤
      B / (Fintype.card (SplitFiberBox F m k) : ℝ) := by
  intro g
  let H := S.filter (fun x => splitBoxNormBase F E m k (f x) = g)
  have hlabel : labelledFiberCard S (splitBoxNormBase F E m k ∘ f) g = (H.card : ℝ) := by
    unfold labelledFiberCard H
    apply congrArg (fun T : Finset A => (T.card : ℝ))
    ext x
    simp only [mem_filter, Function.comp_apply]
  rw [hlabel]
  have hJ : (0 : ℝ) < (Fintype.card (SplitFiberBox F m k) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := SplitFiberBox F m k))
  by_cases he : H.Nonempty
  · obtain ⟨z,hz⟩ := he
    obtain ⟨hz,hzg⟩ := mem_filter.mp hz
    apply (le_div_iff₀ hJ).mpr
    have hN := splitFiber_twist_exact F S f (f z)
    simp only [← splitBoxNormBase_eq_iff F, hzg] at hN
    change (H.card : ℝ) * (Fintype.card (SplitFiberBox F m k) : ℝ) ≤ B
    rw [mul_comm]
    exact (show (Fintype.card (SplitFiberBox F m k) : ℝ) * (H.card : ℝ) =
      ((∑ x ∈ S, (univ.filter (fun y =>
        splitFiberSolution F (f x) (f z) y)).card : ℕ) : ℝ) by exact_mod_cast hN).le.trans
      (hcount z hz)
  · have hz := Finset.not_nonempty_iff_eq_empty.mp he
    change (H.card : ℝ) ≤ _
    rw [hz, card_empty, Nat.cast_zero]
    exact div_nonneg hB hJ.le

end Count

section PointBridge

variable (K F : Type*) [Field K] [Field F] [Fintype K] [Fintype F] [Algebra K F]
  {E : Type*} [Field E] [Finite E] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
  {ι : Type*} [Fintype ι] {M : K[X]} (γ : ι → F) (m : ι → ℕ) {k : ℕ}
  [Fintype (SplitFiberBox F m k)] [Fintype (SplitFiberBox E m k)]

open GoldbachF2tExp2CorrAux.Part27a1 Part53RayPolynomial Part53RayEuler

set_option maxHeartbeats 4000000 in
theorem splitHayesData_of_lang (hγ : Function.Injective γ)
    (hMF : M.map (algebraMap K F) = ∏ i, (X - C (γ i)) ^ (m i+1))
    (χ : Ray M k →* ℂ) (j : ℕ) (S : Finset {x : E // aeval x M ≠ 0})
    (N err D : ℝ) (hB : 0 ≤ N+err)
    (f : {x : E // aeval x M ≠ 0} → SplitFiberBox E m k)
    (hf : ∀ x, f x = splitPointBox F γ m hMF k x.val (by
      rw [tameGood_tower K F]; exact x.property))
    (hcount : ∀ z ∈ S, ((∑ x ∈ S, (univ.filter (fun y =>
      splitFiberSolution F (f x) (f z) y)).card : ℕ) : ℝ) ≤ N+err)
    (htotal : N-D ≤ (S.card:ℝ))
    (htrace : ((rayWeight M k χ).trace j).re =
      ∑ x ∈ S, (χ (tameNormRay K M k x.val x.property)).re) :
    Nonempty (SplitFiberData (-((rayWeight M k χ).trace j).re) N err D) := by
  apply splitFiberData_of_split_ray_pullback χ j (splitHayesPull K F γ m hγ hMF k)
    S (splitBoxNormBase F E m k ∘ f) N err D
  · exact splitHayes_count_of_lang F S f hB hcount
  · exact htotal
  · convert htrace using 1
    refine sum_congr rfl fun x _ => ?_
    rw [Function.comp_apply, hf, splitHayesPull_splitPointBox K F γ m hγ hMF k x.val x.property]

end PointBridge

section FullSample

variable (K F E : Type*) [Field K] [Field F] [Field E]
  [Fintype K] [Fintype F] [Fintype E] [Algebra K F] [Algebra F E]
  [Algebra K E] [IsScalarTower K F E]
  {ι : Type*} [Fintype ι] {M : K[X]} (γ : ι → F) (m : ι → ℕ)
  {k : ℕ} [Fintype (SplitFiberBox E m k)] [Fintype (SplitFiberBox F m k)]

open Part53RayPolynomial Part53RayEuler

set_option maxHeartbeats 4000000 in
theorem splitHayesGoodLang_data
    (hm : M.Monic) (hγ : Function.Injective γ)
    (hMF : M.map (algebraMap K F) = ∏ i, (X - C (γ i)) ^ (m i+1))
    (χ : Ray M k →* ℂ) {err : ℝ} (her : 0 ≤ err)
    (hcount :
      let f := fun x : {x : E // aeval x M ≠ 0} =>
        splitPointBox F γ m hMF k x.val (by rw [tameGood_tower K F]; exact x.property)
      ∀ z : {x : E // aeval x M ≠ 0}, ((∑ x : {x : E // aeval x M ≠ 0},
        (univ.filter (fun y => splitFiberSolution F (f x) (f z) y)).card : ℕ) : ℝ) ≤
          (Fintype.card E : ℝ)+err) :
    Nonempty (SplitFiberData
      (-((rayWeight M k χ).trace (Module.finrank K E)).re)
      (Fintype.card E) err M.natDegree) := by
  let f := fun x : {x : E // aeval x M ≠ 0} =>
    splitPointBox F γ m hMF k x.val (by rw [tameGood_tower K F]; exact x.property)
  refine splitHayesData_of_lang K F γ m hγ hMF χ (Module.finrank K E) univ
    (Fintype.card E) err M.natDegree (add_nonneg (Nat.cast_nonneg _) her) f
    (fun x => rfl) (fun z _ => hcount z) ?_ ?_
  · rw [card_univ, sub_le_iff_le_add]
    exact_mod_cast Nat.sub_le_iff_le_add.mp (tameGood_card_lower K E hm)
  · rw [tameNormRay_trace K E M k χ, Complex.re_sum]

end FullSample

end
end SuperPolyChar2.Part63

end Part63HayesSplitPull

-- Adapted for this bundle from TowerPort.NativeBridge. See entry for licenses and changes.
section NativeBridge
open Polynomial Finset SuperPolyChar2.Part63 SuperPolyChar2.Part53HayesUnits
  HayesCharacters.MomentBounds HayesCharacters.LangFiberCorrespondence

namespace TowerPort

noncomputable section
open Classical
universe u

variable {F E : Type u} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]

set_option maxHeartbeats 4000000 in
theorem baseField_frob_eq (p f : ℕ) [Fact p.Prime] [CharP E p]
    (hF : Fintype.card F = p ^ f) (m : ℕ) (z : Trunc E m) :
    frobTruncRing E p f m z = truncFiberFrob F E m z := by
  have h : frobPowHom E p f 1 =
      (FiniteField.frobeniusAlgEquivOfAlgebraic F E).toRingHom := by
    apply DFunLike.ext
    intro a
    rw [frobPowHom_apply, pow_one]
    change a ^ (p ^ f) = a ^ Fintype.card F
    rw [hF]
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [wild_frob_mk]
  change AdjoinRoot.mk (powerMod m) (P.map (frobPowHom E p f 1)) = _
  rw [h]

set_option maxHeartbeats 4000000 in
theorem baseField_frob_units_eq (p f : ℕ) [Fact p.Prime] [CharP E p]
    (hF : Fintype.card F = p ^ f) (m : ℕ) (z : (Trunc E m)ˣ) :
    frobTruncUnits E p f m z = Units.map (truncFiberFrob F E m).toMonoidHom z :=
  Units.ext (baseField_frob_eq p f hF m z.val)

set_option maxHeartbeats 4000000 in
def finiteLabel {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ)
    (x : {x : E // ∀ i : Fin n, x ≠ γ i}) : SplitFiberBox E m 0 :=
  (fun i => truncLinUnit (m i) (x.property i), 1)

set_option maxHeartbeats 4000000 in
theorem finiteLabel_apply {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ)
    (x : {x : E // ∀ i : Fin n, x ≠ γ i}) (i : Fin n) :
    ((finiteLabel γ m x).1 i).val =
      AdjoinRoot.mk (powerMod (m i)) (X + C (γ i - x.val)) := by
  unfold finiteLabel truncLinUnit
  exact IsUnit.unit_spec _

set_option maxHeartbeats 4000000 in
theorem baseField_finite_solvable (p f : ℕ) [Fact p.Prime] [CharP E p]
    (hF : Fintype.card F = p ^ f) {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ)
    (x : {x : E // ∀ i : Fin n, x ≠ γ i}) (c : SplitFiberBox E m 0)
    (he : splitBoxNormBase F E m 0 (finiteLabel γ m x) = splitBoxNormBase F E m 0 c) :
    finiteSolvable p f γ m c.1 x := by
  have hn := (splitBoxNormBase_eq_iff F (finiteLabel γ m x) c).mp he
  obtain ⟨⟨y,hy⟩⟩ := (splitSolution_nonempty_iff F (finiteLabel γ m x) c).mpr hn
  refine ⟨y.1, fun i => ?_⟩
  rw [baseField_frob_units_eq p f hF]
  change Units.map (truncFiberFrob F E (m i)).toMonoidHom (y.1 i) * (y.1 i)⁻¹ =
    (finiteLabel γ m x).1 i * (c.1 i)⁻¹
  rw [hy.1 i, mul_inv_cancel_right]

set_option maxHeartbeats 4000000 in
theorem baseField_finite_fiber_card_le (p f : ℕ) [Fact p.Prime] [CharP E p]
    (hF : Fintype.card F = p ^ f) {n : ℕ} (γ : Fin n → E) (hγ : Function.Injective γ)
    (m : Fin n → ℕ) (g : SplitFiberBox F m 0)
    (S : ℕ) (hE : Fintype.card E = S ^ 2) (hS : ∃ e, S = p ^ e)
    (hD : D (p ^ f) 0 m ^ 2 + 6 * D (p ^ f) 0 m + 5 ≤ S) :
    Nat.card (SplitFiberBox F m 0) *
      (univ.filter fun x => splitBoxNormBase F E m 0 (finiteLabel γ m x) = g).card ≤
        S ^ 2 + (2 * D (p ^ f) 0 m + 4) * S + 2 * J (p ^ f) 0 m := by
  let B := univ.filter fun x => splitBoxNormBase F E m 0 (finiteLabel γ m x) = g
  rw [splitFiberBox_card, hF]
  by_cases hb : B.Nonempty
  · obtain ⟨x₀,h₀⟩ := hb
    have hh : B ⊆ univ.filter (finiteSolvable p f γ m (finiteLabel γ m x₀).1) := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _, baseField_finite_solvable p f hF γ m x (finiteLabel γ m x₀) ?_⟩
      exact (mem_filter.mp hx).2.trans (mem_filter.mp h₀).2.symm
    exact (Nat.mul_le_mul_left (J (p ^ f) 0 m) (Finset.card_le_card hh)).trans
      (finiteSolvable_card_le p f (algebraMap F E) hF γ hγ m (finiteLabel γ m x₀).1 S hE hS hD)
  · have hzero : B.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hb)
    change _ * B.card ≤ _
    rw [hzero, mul_zero]
    exact Nat.zero_le _

set_option maxHeartbeats 4000000 in
theorem baseField_finite_labelled_le (p f : ℕ) [Fact p.Prime] [CharP E p]
    (hF : Fintype.card F = p ^ f) {n : ℕ} (γ : Fin n → E) (hγ : Function.Injective γ)
    (m : Fin n → ℕ) [Fintype (SplitFiberBox F m 0)] (g : SplitFiberBox F m 0)
    (S : ℕ) (hE : Fintype.card E = S ^ 2) (hS : ∃ e, S = p ^ e)
    (hD : D (p ^ f) 0 m ^ 2 + 6 * D (p ^ f) 0 m + 5 ≤ S) :
    labelledFiberCard univ (fun x => splitBoxNormBase F E m 0 (finiteLabel γ m x)) g ≤
      ((S : ℝ) ^ 2 + (2 * (D (p ^ f) 0 m : ℝ) + 4) * S + 2 * J (p ^ f) 0 m) /
        (Fintype.card (SplitFiberBox F m 0) : ℝ) := by
  have h := baseField_finite_fiber_card_le p f hF γ hγ m g S hE hS hD
  rw [Nat.card_eq_fintype_card] at h
  apply (le_div_iff₀ (by exact_mod_cast (Fintype.card_pos :
    0 < Fintype.card (SplitFiberBox F m 0)))).mpr
  rw [mul_comm]
  unfold labelledFiberCard
  have hcast := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hcast
  refine le_trans (le_of_eq ?_) hcast
  apply congrArg (fun A : Finset {x : E // ∀ i : Fin n, x ≠ γ i} =>
    (Fintype.card (SplitFiberBox F m 0) : ℝ) * (A.card : ℝ))
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ]

end
end TowerPort

end NativeBridge

-- Adapted for this bundle from TowerPort.JointBridge. See entry for licenses and changes.
section JointBridge
open Polynomial Finset SuperPolyChar2.Part63 SuperPolyChar2.Part53HayesUnits
  HayesCharacters.MomentBounds HayesCharacters.LangFiberCorrespondence HayesCharacters.TowerPoints

namespace TowerPort

noncomputable section
open Classical
universe u

variable {F E : Type u} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]

set_option maxHeartbeats 4000000 in
theorem baseField_constant_eq (E : Type u) [Field E] [Fintype E] (k : ℕ) :
    HayesCharacters.MomentBounds.constant E k =
      SuperPolyChar2.Part53HayesUnits.constant (K := E) k := by
  apply DFunLike.ext
  intro z
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective z
  exact (HayesCharacters.MomentBounds.constant_mk E k P).trans
    (SuperPolyChar2.Part53HayesUnits.constant_mk k P).symm

set_option maxHeartbeats 4000000 in
def topEquiv (E : Type u) [Field E] [Fintype E] (k : ℕ) :
    oneUnits (K := E) k ≃ Top E k where
  toFun z := ⟨z.val, by
    change Units.map (HayesCharacters.MomentBounds.constant E k).toMonoidHom z.val = 1
    rw [baseField_constant_eq]
    exact z.property⟩
  invFun z := ⟨z.val, by
    change Units.map (SuperPolyChar2.Part53HayesUnits.constant (K := E) k).toMonoidHom z.val = 1
    rw [← baseField_constant_eq]
    exact z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxHeartbeats 4000000 in
theorem topClass_val (k : ℕ) (P : E[X]) (hP : P.Monic) :
    (topClass E k P hP).val = (reverseUnit k hP).val := by
  apply Units.ext
  unfold topClass
  rw [topOfConstOne_val]
  exact (reverseUnit_coe k hP).symm

set_option maxHeartbeats 4000000 in
def jointLabel {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ) (k : ℕ)
    (x : {x : E // ∀ i : Fin n, x ≠ γ i}) : SplitFiberBox E m k :=
  (fun i => truncLinUnit (m i) (x.property i), reverseUnit k (monic_X_sub_C x.val))

set_option maxHeartbeats 4000000 in
def jointTransport {n : ℕ} (m : Fin n → ℕ) (k : ℕ) :
    SplitFiberBox E m k ≃ ((∀ i : Fin n, (Truncated E (m i))ˣ) × Top E k) :=
  Equiv.prodCongr (Equiv.refl _) (topEquiv E k)

set_option maxHeartbeats 4000000 in
theorem joint_twist_le (p f : ℕ) [Fact p.Prime] [CharP E p]
    (hF : Fintype.card F = p ^ f) {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ) (k : ℕ)
    (c : SplitFiberBox E m k) (x : {x : E // ∀ i : Fin n, x ≠ γ i})
    [Fintype (SplitFiberBox E m k)] [∀ i : Fin n, Fintype (Truncated E (m i))ˣ]
    [Fintype (Top E k)] :
    (univ.filter fun y => splitFiberSolution F (jointLabel γ m k x) c y).card ≤
      splitLangCount p f γ m k (jointTransport m k c) x.val x.property := by
  unfold splitLangCount
  refine Finset.card_le_card_of_injOn (jointTransport m k) ?_ (jointTransport m k).injective.injOn
  intro y h
  have hy := (mem_filter.mp h).2
  refine mem_filter.mpr ⟨mem_univ _, fun i => ?_, ?_⟩
  · change frobTruncUnits E p f (m i) (y.1 i) *
      (show (Truncated E (m i))ˣ from y.1 i)⁻¹ =
      truncLinUnit (m i) (x.property i) * (show (Truncated E (m i))ˣ from c.1 i)⁻¹
    rw [baseField_frob_units_eq p f hF]
    change Units.map (truncFiberFrob F E (m i)).toMonoidHom (y.1 i) * (y.1 i)⁻¹ =
      (jointLabel γ m k x).1 i * (c.1 i)⁻¹
    rw [hy.1 i, mul_inv_cancel_right]
  · apply Subtype.ext
    change frobTruncUnits E p f k y.2.val * (show (Truncated E k)ˣ from y.2.val)⁻¹ =
      (topClass E k (X - C x.val) (monic_X_sub_C x.val)).val *
        (show (Truncated E k)ˣ from c.2.val)⁻¹
    rw [baseField_frob_units_eq p f hF, topClass_val]
    change Units.map (truncFiberFrob F E k).toMonoidHom y.2.val * y.2.val⁻¹ =
      (jointLabel γ m k x).2.val * c.2.val⁻¹
    rw [hy.2, mul_inv_cancel_right]

set_option maxHeartbeats 4000000 in
theorem baseField_joint_fiber_card_le (p f : ℕ) [Fact p.Prime] [CharP E p]
    (hF : Fintype.card F = p ^ f) {n : ℕ} (γ : Fin n → E) (hγ : Function.Injective γ)
    (m : Fin n → ℕ) (k : ℕ) (g : SplitFiberBox F m k)
    (S : ℕ) (hE : Fintype.card E = S ^ 2) (hS : ∃ e, S = p ^ e)
    (hD : D (p ^ f) k m ^ 2 + 6 * D (p ^ f) k m + 5 ≤ S) :
    Nat.card (SplitFiberBox F m k) *
      (univ.filter fun x => splitBoxNormBase F E m k (jointLabel γ m k x) = g).card ≤
        S ^ 2 + (2 * D (p ^ f) k m + 4) * S + 2 * J (p ^ f) k m := by
  let : Fintype (SplitFiberBox E m k) := splitBoxFintype E m k
  let : ∀ i : Fin n, Fintype (Truncated E (m i))ˣ :=
    fun i => Fintype.ofEquiv _ (wildUnitEquiv E (m i)).symm
  let : Fintype (Top E k) :=
    Fintype.ofEquiv _ ((wildTopEquiv E k).symm.trans (topEquiv E k))
  let B := univ.filter fun x => splitBoxNormBase F E m k (jointLabel γ m k x) = g
  by_cases hb : B.Nonempty
  · obtain ⟨x₀,h₀⟩ := hb
    let c := jointLabel γ m k x₀
    have hg : splitBoxNormBase F E m k c = g := (mem_filter.mp h₀).2
    rw [← hg, splitFiberBox_card, splitBoxNormBase_count F univ (jointLabel γ m k) c]
    exact (Finset.sum_le_sum (fun x _ => joint_twist_le p f hF γ m k c x)).trans
      (sum_splitLang_le p f (algebraMap F E) hF γ hγ m k (jointTransport m k c) S hE hS hD)
  · have hzero : B.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hb)
    change _ * B.card ≤ _
    rw [hzero, mul_zero]
    exact Nat.zero_le _

set_option maxHeartbeats 4000000 in
theorem baseField_joint_labelled_le (p f : ℕ) [Fact p.Prime] [CharP E p]
    (hF : Fintype.card F = p ^ f) {n : ℕ} (γ : Fin n → E) (hγ : Function.Injective γ)
    (m : Fin n → ℕ) (k : ℕ) [Fintype (SplitFiberBox F m k)] (g : SplitFiberBox F m k)
    (S : ℕ) (hE : Fintype.card E = S ^ 2) (hS : ∃ e, S = p ^ e)
    (hD : D (p ^ f) k m ^ 2 + 6 * D (p ^ f) k m + 5 ≤ S) :
    labelledFiberCard univ (fun x => splitBoxNormBase F E m k (jointLabel γ m k x)) g ≤
      ((S : ℝ) ^ 2 + (2 * (D (p ^ f) k m : ℝ) + 4) * S + 2 * J (p ^ f) k m) /
        (Fintype.card (SplitFiberBox F m k) : ℝ) := by
  have h := baseField_joint_fiber_card_le p f hF γ hγ m k g S hE hS hD
  rw [Nat.card_eq_fintype_card] at h
  apply (le_div_iff₀ (by exact_mod_cast (Fintype.card_pos :
    0 < Fintype.card (SplitFiberBox F m k)))).mpr
  rw [mul_comm]
  unfold labelledFiberCard
  have hcast := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hcast
  refine le_trans (le_of_eq ?_) hcast
  apply congrArg (fun A : Finset {x : E // ∀ i : Fin n, x ≠ γ i} =>
    (Fintype.card (SplitFiberBox F m k) : ℝ) * (A.card : ℝ))
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ]

end
end TowerPort

end JointBridge

-- Adapted for this bundle from TowerPort.JointCount. See entry for licenses and changes.
section JointCount
open Finset SuperPolyChar2.Part63

namespace TowerPort

noncomputable section
open Classical
universe u v

variable {F E : Type u} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] [CharP F 2] [CharP E 2]

set_option maxHeartbeats 4000000 in
theorem joint_count_le {n : ℕ} (γ : Fin n → E) (hγ : Function.Injective γ)
    (m : Fin n → ℕ) (k : ℕ) [Fintype (SplitFiberBox E m k)]
    {A : Type v} [Fintype A]
    (equi : A ≃ {x : E // ∀ i : Fin n, x ≠ γ i}) (a : A → SplitFiberBox E m k)
    (ha : ∀ x, a x = jointLabel γ m k (equi x))
    (S : ℕ) (hE : Fintype.card E = S ^ 2) (hS : ∃ e, S = 2 ^ e)
    (hD : D (Fintype.card F) k m ^ 2 + 6 * D (Fintype.card F) k m + 5 ≤ S) (z : A) :
    ((∑ x : A, (univ.filter fun y => splitFiberSolution F (a x) (a z) y).card : ℕ) : ℝ) ≤
      Fintype.card E + ((2 * (D (Fintype.card F) k m : ℝ) + 4) * S + 2 * J (Fintype.card F) k m) := by
  obtain ⟨f, _, hF⟩ := FiniteField.card F 2
  have hD' := hD
  rw [hF] at hD'
  let g := splitBoxNormBase F E m k (a z)
  have hb := baseField_joint_fiber_card_le 2 (f : ℕ) hF γ hγ m k g S hE hS hD'
  rw [← hF, splitFiberBox_card, ← hE, Nat.add_assoc] at hb
  have hc :
      (univ.filter fun x => splitBoxNormBase F E m k (a x) = g).card =
      (univ.filter fun x => splitBoxNormBase F E m k (jointLabel γ m k x) = g).card := by
    refine Finset.card_bij (fun x _ => equi x) ?_ (fun _ _ _ _ h => equi.injective h) ?_
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, by rw [← ha]; exact (mem_filter.mp hx).2⟩
    · intro x hx
      refine ⟨equi.symm x, mem_filter.mpr ⟨mem_univ _, ?_⟩, equi.apply_symm_apply x⟩
      rw [ha, equi.apply_symm_apply]
      exact (mem_filter.mp hx).2
  rw [← hc] at hb
  change _ * (univ.filter fun x => splitBoxNormBase F E m k (a x) =
    splitBoxNormBase F E m k (a z)).card ≤ _ at hb
  rw [splitBoxNormBase_count F univ a (a z)] at hb
  have hcast := Nat.cast_le (α := ℝ) |>.mpr hb
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
  exact hcast

set_option maxHeartbeats 4000000 in
theorem joint_labelled_le {n : ℕ} (γ : Fin n → E) (hγ : Function.Injective γ)
    (m : Fin n → ℕ) (k : ℕ) [Fintype (SplitFiberBox F m k)]
    (S : ℕ) (hE : Fintype.card E = S ^ 2) (hS : ∃ e, S = 2 ^ e)
    (hD : D (Fintype.card F) k m ^ 2 + 6 * D (Fintype.card F) k m + 5 ≤ S)
    (g : SplitFiberBox F m k) :
    labelledFiberCard univ (fun x => splitBoxNormBase F E m k (jointLabel γ m k x)) g ≤
      ((S : ℝ) ^ 2 + (2 * (D (Fintype.card F) k m : ℝ) + 4) * S + 2 * J (Fintype.card F) k m) /
        (Fintype.card (SplitFiberBox F m k) : ℝ) := by
  obtain ⟨f, _, hF⟩ := FiniteField.card F 2
  rw [hF] at hD ⊢
  exact baseField_joint_labelled_le 2 (f : ℕ) hF γ hγ m k g S hE hS hD

end
end TowerPort

end JointCount

-- Adapted for this bundle from SuperPolyChar2.Part63HayesTowerBridge. See entry for licenses and changes.
section Part63HayesTowerBridge
namespace SuperPolyChar2.Part63

open Polynomial Finset Part53HayesUnits
open HayesCharacters.MomentBounds HayesCharacters.LangFiberCorrespondence
open scoped Classical
noncomputable section

variable (K F E : Type*) [Field K] [Field F] [Field E] [Fintype E]
  [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
  {n : ℕ} {M : K[X]} (γ : Fin n → F) (m : Fin n → ℕ)

set_option maxHeartbeats 4000000 in
def splitGoodPointEquiv (hMF : M.map (algebraMap K F) = ∏ i, (X - C (γ i)) ^ (m i+1)) :
    {x : E // aeval x M ≠ 0} ≃ {x : E // ∀ i, x ≠ algebraMap F E (γ i)} := by
  have h (x : E) : aeval x M ≠ 0 ↔ ∀ i, x ≠ algebraMap F E (γ i) :=
    (show aeval x M ≠ 0 ↔ aeval x (M.map (algebraMap K F)) ≠ 0 by
      rw [tameGood_tower K F]).trans ((tameGood_iff F γ m hMF x).trans
        (forall_congr' fun _ => ne_comm))
  exact { toFun := fun x => ⟨x.val, (h x.val).mp x.property⟩
          invFun := fun x => ⟨x.val, (h x.val).mpr x.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

omit [Fintype E] in
set_option maxHeartbeats 4000000 in
theorem splitGoodPointEquiv_val (hMF : M.map (algebraMap K F) = ∏ i, (X - C (γ i)) ^ (m i+1))
    (x : {x : E // aeval x M ≠ 0}) :
    (splitGoodPointEquiv K F E γ m hMF x).val = x.val := rfl

set_option maxHeartbeats 4000000 in
theorem splitPointBox_jointLabel
    (hMF : M.map (algebraMap K F) = ∏ i, (X - C (γ i)) ^ (m i+1)) (k : ℕ)
    (x : {x : E // aeval x M ≠ 0}) :
    splitPointBox F γ m hMF k x.val (by rw [tameGood_tower K F]; exact x.property) =
      TowerPort.jointLabel (fun i => algebraMap F E (γ i)) m k
        (splitGoodPointEquiv K F E γ m hMF x) := by
  apply Prod.ext
  · funext i
    apply Units.ext
    let z := splitGoodPointEquiv K F E γ m hMF x
    have ht : aeval x.val (M.map (algebraMap K F)) ≠ 0 := by
      rw [tameGood_tower K F]
      exact x.property
    have hn : algebraMap F E (γ i) ≠ x.val := (tameGood_iff F γ m hMF x.val).mp ht i
    change (tameLinear F (γ i) (m i) x.val hn).val =
      (truncLinUnit (m i) (z.property i)).val
    have hz : z.val = x.val := splitGoodPointEquiv_val K F E γ m hMF x
    calc
      _ = tameJet (algebraMap F E (γ i)) (m i) (X-C x.val) :=
        tameLinear_val F (γ i) (m i) x.val hn
      _ = AdjoinRoot.root (powerMod (m i)) +
          AdjoinRoot.of (powerMod (m i)) (algebraMap F E (γ i)) -
          AdjoinRoot.of (powerMod (m i)) x.val := tameJet_linear F (γ i) (m i) x.val
      _ = AdjoinRoot.mk (powerMod (m i)) (X + C (algebraMap F E (γ i) - z.val)) := by
        rw [hz, map_add, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
        change _ = _ + AdjoinRoot.of (powerMod (m i)) (_ - _)
        rw [map_sub]
        ring
      _ = _ := (IsUnit.unit_spec _).symm
  · rfl

end
end SuperPolyChar2.Part63

namespace SuperPolyChar2.Part63

open Polynomial Finset Part53RaySeries Part53RayEuler
open scoped Classical
noncomputable section

universe u
variable (K : Type*) (F E : Type u) [Field K] [Field F] [Field E]
  [Fintype K] [Fintype F] [Fintype E] [Algebra K F] [Algebra F E]
  [Algebra K E] [IsScalarTower K F E] [CharP F 2] [CharP E 2]
  {n k : ℕ} {M : K[X]} (γ : Fin n → F) (m : Fin n → ℕ)

set_option maxHeartbeats 4000000 in
theorem splitHayesGoodLang_data_of_tower (hm : M.Monic) (hγ : Function.Injective γ)
    (hMF : M.map (algebraMap K F) = ∏ i, (X - C (γ i)) ^ (m i+1))
    (χ : Ray M k →* ℂ) (S : ℕ)
    (hE : Fintype.card E = S ^ 2) (hS : ∃ e, S = 2 ^ e)
    (hD : TowerPort.D (Fintype.card F) k m ^ 2 +
      6 * TowerPort.D (Fintype.card F) k m + 5 ≤ S) :
    Nonempty (SplitFiberData (-((rayWeight M k χ).trace (Module.finrank K E)).re)
      (Fintype.card E)
      ((2 * (TowerPort.D (Fintype.card F) k m : ℝ) + 4) * S + 2 * TowerPort.J (Fintype.card F) k m)
      M.natDegree) := by
  let : Fintype (SplitFiberBox F m k) := splitBoxFintype F m k
  let : Fintype (SplitFiberBox E m k) := splitBoxFintype E m k
  refine splitHayesGoodLang_data K F E γ m hm hγ hMF χ (by positivity) ?_
  dsimp only
  intro z
  exact TowerPort.joint_count_le (F := F) (fun i => algebraMap F E (γ i))
    ((algebraMap F E).injective.comp hγ) m k (splitGoodPointEquiv K F E γ m hMF)
    (fun x => splitPointBox F γ m hMF k x.val (by rw [tameGood_tower K F]; exact x.property))
    (splitPointBox_jointLabel K F E γ m hMF k) S hE hS hD z

end
end SuperPolyChar2.Part63

end Part63HayesTowerBridge

-- Adapted for this bundle from SuperPolyChar2.Part63HayesCharTwo. See entry for licenses and changes.
section Part63HayesCharTwo
namespace SuperPolyChar2.Part63
open Polynomial Finset Part53RaySeries Part53RayEuler GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
theorem tameFinSplit {F : Type*} [Field F] {P : F[X]}
    (hm : P.Monic) (hs : P.Splits) :
    ∃ (r : ℕ) (γ : Fin r → F) (m : Fin r → ℕ), Function.Injective γ ∧
      P = ∏ i : Fin r, (X - C (γ i)) ^ (m i + 1) := by
  let e := (Fintype.equivFin ↥P.roots.toFinset).symm
  refine ⟨_, fun i => (e i).val, fun i => rootMultiplicity (e i).val P - 1,
    fun i j hij => e.injective (Subtype.ext hij), ?_⟩
  exact (tameSplitPresentation hm hs).trans
    (e.prod_comp (fun z => (X - C z.val) ^ ((rootMultiplicity z.val P - 1)+1))).symm

set_option maxHeartbeats 4000000 in
theorem tameMoment_absorb {t : ℝ} {D J S : ℕ} {d : ℕ} (hS : 1 ≤ S)
    {Q : ℕ} (data : SplitFiberData t Q ((2*(D:ℝ)+4)*S + 2*J) d) :
    t ≤ (2*(D:ℝ)+4 + 2*J + d) * S := by
  have h : (1:ℝ) ≤ S := by exact_mod_cast hS
  refine (data.trace_le (by positivity)).trans ?_
  have hl : 2*(J:ℝ) + d ≤ (2*(J:ℝ) + d)*S :=
    le_mul_of_one_le_right (by positivity) h
  linarith only [hl]

set_option maxHeartbeats 4000000 in
theorem tameSquareScale (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {s : ℕ} (hs : 0 < s) (he : Even s) (n : ℕ) :
    ∃ S : ℕ, n < S ∧ (∃ e : ℕ, S = 2^e) ∧ (qK K)^(s*n) = S^2 ∧
      (Real.sqrt (qK K))^(s*n) = (S:ℝ) := by
  obtain ⟨u, hu⟩ := he
  let e := rankK K * u * n
  have he' : n ≤ e := Nat.le_mul_of_pos_left n
    (Nat.mul_pos (one_le_rankK (K := K)) (by omega : 0 < u))
  have hp : (qK K)^(s*n) = (2^e)^2 := by
    rw [qK_eq_two_pow_rankK, ← pow_mul, ← pow_mul, hu]
    congr 1
    dsimp [e]
    ring
  refine ⟨2^e, lt_of_le_of_lt he' Nat.lt_two_pow_self, ⟨e,rfl⟩, hp, ?_⟩
  have hsq : ((Real.sqrt (qK K))^(s*n))^2 = ((↑(2^e : ℕ)) : ℝ)^2 := by
    rw [← pow_mul, mul_comm (s*n) 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast hp
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h

set_option maxHeartbeats 4000000 in
theorem hayesOneSidedMoments_charTwo (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    HayesOneSidedMoments K := by
  constructor
  intro M hm k χ _
  obtain ⟨s, hs, he, hsp⟩ := tameEvenSplitStride M 2
  let hns : NeZero s := ⟨hs.ne'⟩
  let F := FiniteField.Extension K 2 s
  let : Fintype F := Fintype.ofFinite F
  let : CharP F 2 := charP_of_injective_algebraMap (algebraMap K F).injective 2
  have hsF : Module.finrank K F = s := FiniteField.finrank_extension K 2 s
  have hsplit : (M.map (algebraMap K F)).Splits := hsp hns
  obtain ⟨r, γ, m, hγ, hMF⟩ := tameFinSplit (hm.map _) hsplit
  let D := TowerPort.D (Fintype.card F) k m
  let J := TowerPort.J (Fintype.card F) k m
  refine ⟨s, hs, 2*(D:ℝ)+4 + 2*J + M.natDegree, by positivity,
    D^2+6*D+5, ?_⟩
  intro n hN hn
  let : NeZero n := ⟨hn.ne'⟩
  let E := FiniteField.Extension F 2 n
  let : Fintype E := Fintype.ofFinite E
  let : CharP E 2 := charP_of_injective_algebraMap (algebraMap F E).injective 2
  let : Algebra K E := ((algebraMap F E).comp (algebraMap K F)).toAlgebra
  let : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq' rfl
  have hdeg : Module.finrank K E = s*n := by
    rw [← Module.finrank_mul_finrank K F E, hsF, show Module.finrank F E = n from
      FiniteField.finrank_extension F 2 n]
  obtain ⟨S, hnS, hS, hsq, hsqrt⟩ := tameSquareScale K hs he n
  have hE : Fintype.card E = S^2 := by
    rw [Module.card_eq_pow_finrank (K := K) (V := E), hdeg]
    exact hsq
  have hD : D^2+6*D+5 ≤ S := hN.trans hnS.le
  obtain ⟨data⟩ := splitHayesGoodLang_data_of_tower K F E γ m hm hγ hMF χ S hE hS hD
  rw [hsqrt, ← hdeg]
  exact tameMoment_absorb (by omega : 1 ≤ S) data

set_option maxHeartbeats 4000000 in
theorem hayesSqrtRoots_charTwo (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    HayesSqrtRoots K :=
  (hayesOneSidedMoments_charTwo K).toSqrtRoots

set_option maxHeartbeats 4000000 in
theorem weil1948Inputs_charTwo (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    Part47c.Weil1948Inputs K :=
  (hayesSqrtRoots_charTwo K).toWeil1948Inputs

end
end SuperPolyChar2.Part63

end Part63HayesCharTwo

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisDelta. See entry for licenses and changes.
section Part63CompactAxisDelta
namespace SuperPolyChar2.Part63

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical
noncomputable section
noncomputable local instance localFinite45x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite45x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


variable {K : Type*} [Field K] [Fintype K] {J v k L : ℕ}
  {s Q Δ c : K[X]} {ρ : Fin J → ℕ}

omit [Fintype K] in

set_option maxHeartbeats 4000000 in
private theorem axis_delta_mask {P : K[X]} (hp : Prime P) :
    ¬ P ∣ s*Q*Δ ↔ ¬ P ∣ s^2*Q ∧ ¬ P ∣ Δ := by
  rw [hp.dvd_mul,hp.dvd_mul,hp.dvd_mul, sq, hp.dvd_mul]
  tauto

set_option maxHeartbeats 4000000 in
private theorem axis_delta_sub (ρ : Fin J → ℕ) (s Q Δ : K[X]) :
    axisTuples ρ (s*Q*Δ) ⊆ axisTuples ρ (s^2*Q) := by
  intro p hp
  apply Fintype.mem_piFinset.mpr
  intro i
  obtain ⟨h,hd⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hp i)
  exact mem_filter.mpr ⟨h,
    ((axis_delta_mask (mem_monicIrredFinsetK.mp h).2.2.prime).mp hd).1⟩

set_option maxHeartbeats 4000000 in
private theorem axis_delta_mass {B : ℕ} {F : K[X]} (hF : IsMonicOfDegree F L)
    (hρ : ∀ i, 0 < ρ i) (hB : ∀ i, L / ρ i ≤ B) (s Q Δ : K[X]) :
    ‖axisDivisorCount ρ (s^2*Q) F - axisDivisorCount ρ (s*Q*Δ) F‖ ≤ (B:ℝ)^J := by
  let f := fun p : Fin J → K[X] => (∏ i, p i) ∣ F
  let S := (axisTuples ρ (s^2*Q)).filter f
  let T := (axisTuples ρ (s*Q*Δ)).filter f
  have hST : T ⊆ S := filter_subset_filter f (axis_delta_sub ρ s Q Δ)
  let A := fun i => (monicIrredFinsetK K (ρ i)).filter fun P => P ∣ F
  have hSA : S ⊆ Fintype.piFinset A := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_filter.mpr ⟨(mem_filter.mp (Fintype.mem_piFinset.mp h1 i)).1,
      (dvd_prod_of_mem p (mem_univ i)).trans h2⟩
  have hA (i : Fin J) : (A i).card ≤ B := by
    refine (Part33a.card_irred_dvd_le hF.monic.ne_zero (hρ i)).trans ?_
    rw [hF.natDegree_eq]
    exact hB i
  have hSTL : (S \ T).card ≤ B^J := by
    refine (card_le_card ((sdiff_subset : S \ T ⊆ S).trans hSA)).trans ?_
    rw [Fintype.card_piFinset]
    simpa using (Finset.prod_le_prod (s := univ) (f := fun i => (A i).card)
      (g := fun _ => B) (fun i _ => hA i))
  rw [axisDivisorCount, axisDivisorCount, sum_boole, sum_boole]
  change ‖(S.card : ℂ) - T.card‖ ≤ _
  rw [← Nat.cast_sub (card_le_card hST), ← card_sdiff_of_subset hST, Complex.norm_natCast]
  exact_mod_cast hSTL

set_option maxHeartbeats 4000000 in
private def axisDeltaBad (ρ : Fin J → ℕ) (s Q Δ : K[X]) : Finset K[X] :=
  (univ.biUnion fun i => monicIrredFinsetK K (ρ i)).filter fun P => ¬ P ∣ s*Q ∧ P ∣ Δ

set_option maxHeartbeats 4000000 in
private theorem axis_delta_bad_facts {P : K[X]} (hP : P ∈ axisDeltaBad ρ s Q Δ) :
    P.Monic ∧ Irreducible P ∧ (∃ i, P.natDegree = ρ i) ∧ ¬ P ∣ s*Q ∧ P ∣ Δ := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hP
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
  obtain ⟨hm,hd,hp⟩ := mem_monicIrredFinsetK.mp hi
  exact ⟨hm,hp,⟨i,hd⟩,hb⟩

set_option maxHeartbeats 4000000 in
private theorem axis_delta_bad_count (ρ : Fin J → ℕ) (s Q : K[X]) (hΔ : Δ ≠ 0) :
    (axisDeltaBad ρ s Q Δ).card ≤ Δ.natDegree := by
  let B := axisDeltaBad ρ s Q Δ
  have hm : ∀ P ∈ B, P.Monic := fun _ hp => (axis_delta_bad_facts hp).1
  have hp : ∀ P ∈ B, Prime P := fun _ hx => (axis_delta_bad_facts hx).2.1.prime
  have hd : (∏ P ∈ B, P) ∣ Δ :=
    (prod_monic_primes_dvd_iff_K hm hp Δ).mpr fun _ hx =>
      (axis_delta_bad_facts hx).2.2.2.2
  calc
    B.card = ∑ _P ∈ B, (1:ℕ) := by simp
    _ ≤ ∑ P ∈ B, P.natDegree := sum_le_sum fun P hP =>
      (hm P hP).natDegree_pos.mpr (hp P hP).ne_one
    _ = (∏ P ∈ B, P).natDegree := (natDegree_prod_of_monic _ _ hm).symm
    _ ≤ Δ.natDegree := natDegree_le_of_dvd hd hΔ

set_option maxHeartbeats 4000000 in
private theorem axis_delta_no_loss {F : K[X]}
    (h : ∀ P ∈ axisDeltaBad ρ s Q Δ, ¬ P ∣ F) :
    axisDivisorCount ρ (s^2*Q) F = axisDivisorCount ρ (s*Q*Δ) F := by
  rw [axisDivisorCount, axisDivisorCount, sum_boole, sum_boole]
  apply congrArg (fun S : Finset (Fin J → K[X]) => (S.card : ℂ))
  refine Subset.antisymm ?_ (filter_subset_filter _ (axis_delta_sub ρ s Q Δ))
  intro p hp
  obtain ⟨hT,hF⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,hF⟩
  intro i
  obtain ⟨ha,hb⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hT i)
  have hpi := (mem_monicIrredFinsetK.mp ha).2.2.prime
  refine mem_filter.mpr ⟨ha,(axis_delta_mask hpi).mpr ⟨hb,fun hd => ?_⟩⟩
  have hsQ : ¬ p i ∣ s*Q := fun h' => hb (h'.trans (mul_dvd_mul (dvd_pow_self _ (by decide)) (dvd_refl Q)))
  exact h (p i) (mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,ha⟩,hsQ,hd⟩)
    ((dvd_prod_of_mem p (mem_univ i)).trans hF)

set_option maxHeartbeats 4000000 in
private theorem axis_delta_pointwise {B : ℕ} {F : K[X]} (hF : IsMonicOfDegree F L)
    (hρ : ∀ i, 0 < ρ i) (hB : ∀ i, L / ρ i ≤ B) (s Q Δ : K[X]) :
    ‖axisDivisorCount ρ (s^2*Q) F - axisDivisorCount ρ (s*Q*Δ) F‖^2 ≤
      ∑ P ∈ axisDeltaBad ρ s Q Δ, if P ∣ F then (B:ℝ)^(2*J) else 0 := by
  have hnn (P : K[X]) (_ : P ∈ axisDeltaBad ρ s Q Δ) :
      (0:ℝ) ≤ if P ∣ F then (B:ℝ)^(2*J) else 0 := by split <;> positivity
  by_cases h : ∀ P ∈ axisDeltaBad ρ s Q Δ, ¬ P ∣ F
  · rw [axis_delta_no_loss h, sub_self, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sum_nonneg hnn
  push Not at h
  obtain ⟨P,hP,hd⟩ := h
  refine le_trans ?_ (single_le_sum hnn hP)
  rw [ite_eq_left hd, mul_comm 2 J, pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (axis_delta_mass hF hρ hB s Q Δ) _

set_option maxHeartbeats 4000000 in
private theorem axis_delta_ap {P : K[X]}
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k)
    (hP : P ∈ axisDeltaBad ρ s Q Δ) (c : K[X]) (B : ℕ) :
    (∑ U : MonicDegK K k, if P ∣ s*Q*U.val+c then (B:ℝ)^(2*J) else 0) ≤
      (qK K : ℝ)^k * (B:ℝ)^(2*J) / (qK K : ℝ)^v := by
  obtain ⟨hm,hp,⟨i,hi⟩,hne,_⟩ := axis_delta_bad_facts hP
  have hk : P.natDegree ≤ k := hi.le.trans (hρ i).2.2
  have hv : v ≤ P.natDegree := (hρ i).2.1.trans hi.ge
  have hq : (1:ℝ) ≤ qK K := by exact_mod_cast (show 1 ≤ qK K from Fintype.card_pos)
  rw [← sum_filter, sum_const, nsmul_eq_mul,
    Part33a.card_monicDegK_ap_dvd hm (hp.coprime_iff_not_dvd.mpr hne).symm hk,
    Nat.cast_pow, le_div_iff₀ (pow_pos (zero_lt_one.trans_le hq) _),
    mul_right_comm, ← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (by omega)) (by positivity)

set_option maxHeartbeats 4000000 in
theorem compact_axis_delta_second_restricted {B : ℕ}
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k) (hΔ : Δ ≠ 0)
    (hU : ∀ U : MonicDegK K k, IsMonicOfDegree (s*Q*U.val+c) L)
    (hB : ∀ i, L / ρ i ≤ B) :
    (∑ U : MonicDegK K k, ‖axisDivisorCount ρ (s^2*Q) (s*Q*U.val+c) -
      axisDivisorCount ρ (s*Q*Δ) (s*Q*U.val+c)‖^2) ≤
      (qK K:ℝ)^k * (B:ℝ)^(2*J) * Δ.natDegree / (qK K:ℝ)^v := by
  refine (sum_le_sum (s := univ) (fun U _ =>
    axis_delta_pointwise (hU U) (fun i => (hρ i).1) hB s Q Δ)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (s := axisDeltaBad ρ s Q Δ)
    (fun _ hp => axis_delta_ap hρ hp c B)).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_comm, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (axis_delta_bad_count ρ s Q hΔ))
      (by positivity)) (by positivity)

set_option maxHeartbeats 4000000 in
theorem compact_axis_delta_second
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k) (hΔ : Δ ≠ 0)
    (hU : ∀ U : MonicDegK K k, IsMonicOfDegree (s*Q*U.val+c) L) :
    (∑ U : MonicDegK K k, ‖axisDivisorCount ρ (s^2*Q) (s*Q*U.val+c) -
      axisDivisorCount ρ (s*Q*Δ) (s*Q*U.val+c)‖^2) ≤
      (qK K:ℝ)^k * (L:ℝ)^(2*J) * Δ.natDegree / (qK K:ℝ)^v :=
  compact_axis_delta_second_restricted hρ hΔ hU (fun _ => Nat.div_le_self _ _)

set_option maxHeartbeats 4000000 in
private theorem axis_delta_layer (s Q : K[X]) (hΔ : Δ ≠ 0)
    {d : ℕ} (hd : 0 < d) (hv : v ≤ d) :
    let a := (((monicIrredFinsetK K d).filter fun P => ¬ P ∣ s^2*Q).card : ℝ) /
      (qK K : ℝ)^d
    let b := (((monicIrredFinsetK K d).filter fun P => ¬ P ∣ s*Q*Δ).card : ℝ) /
      (qK K : ℝ)^d
    0 ≤ b ∧ b ≤ a ∧ a ≤ 1 ∧ a - b ≤ (Δ.natDegree:ℝ)/(qK K : ℝ)^v := by
  let A := (monicIrredFinsetK K d).filter fun P => ¬ P ∣ s^2*Q
  let B := (monicIrredFinsetK K d).filter fun P => ¬ P ∣ s*Q*Δ
  have hBA : B ⊆ A := by
    intro P h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨ha,
      ((axis_delta_mask (mem_monicIrredFinsetK.mp ha).2.2.prime).mp hb).1⟩
  have ha : A.card ≤ qK K ^ d := by
    refine (card_filter_le _ _).trans ?_
    unfold monicIrredFinsetK
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    rw [card_univ, card_monicDegK]
  have hdif : A \ B ⊆ (monicIrredFinsetK K d).filter fun P => P ∣ Δ := by
    intro P h
    obtain ⟨hA,hB⟩ := mem_sdiff.mp h
    obtain ⟨hp,hp'⟩ := mem_filter.mp hA
    refine mem_filter.mpr ⟨hp,?_⟩
    by_contra hne
    exact hB (mem_filter.mpr ⟨hp,
      (axis_delta_mask (mem_monicIrredFinsetK.mp hp).2.2.prime).mpr ⟨hp',hne⟩⟩)
  have hdiff : (A \ B).card ≤ Δ.natDegree :=
    (card_le_card hdif).trans ((Part33a.card_irred_dvd_le hΔ hd).trans (Nat.div_le_self _ _))
  have hq : (1:ℝ) ≤ qK K := by exact_mod_cast (show 1 ≤ qK K from Fintype.card_pos)
  dsimp only
  refine ⟨by positivity, div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card hBA)) (by positivity),
    (div_le_one (pow_pos (zero_lt_one.trans_le hq) d)).mpr (by exact_mod_cast ha), ?_⟩
  rw [← sub_div, ← Nat.cast_sub (card_le_card hBA), ← card_sdiff_of_subset hBA]
  exact div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hdiff)
    (pow_pos (zero_lt_one.trans_le hq) _) (pow_le_pow_right₀ hq hv)

set_option maxHeartbeats 4000000 in
private theorem axis_delta_prod {f g : Fin J → ℝ} {E : ℝ}
    (h : ∀ i, 0 ≤ g i ∧ g i ≤ f i ∧ f i ≤ 1 ∧ f i - g i ≤ E)
    (S : Finset (Fin J)) :
    0 ≤ ∏ i ∈ S, g i ∧ (∏ i ∈ S, g i) ≤ (∏ i ∈ S, f i) ∧
      (∏ i ∈ S, f i) ≤ 1 ∧
      (∏ i ∈ S, f i) - (∏ i ∈ S, g i) ≤ (S.card : ℝ) * E := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    obtain ⟨hg,hgf,hf,hd⟩ := h i
    obtain ⟨ha,hb,hc,he⟩ := ih
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    refine ⟨mul_nonneg hg ha, mul_le_mul hgf hb ha (hg.trans hgf),
      (mul_le_of_le_one_right (hg.trans hgf) hc).trans hf, ?_⟩
    have h1 := (mul_le_of_le_one_right (sub_nonneg.mpr hgf) hc).trans hd
    have h2 := (mul_le_of_le_one_left (sub_nonneg.mpr hb) (hgf.trans hf)).trans he
    linarith only [h1,h2]

set_option maxHeartbeats 4000000 in
theorem compact_axis_delta_density (s Q : K[X])
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i) (hΔ : Δ ≠ 0) :
    |compactWitnessDensity ρ (s^2*Q) - compactWitnessDensity ρ (s*Q*Δ)| ≤
      (J:ℝ) * Δ.natDegree / (qK K : ℝ)^v := by
  rw [compactWitnessDensity_eq, compactWitnessDensity_eq]
  have hb := axis_delta_prod
    (f := fun i => (((monicIrredFinsetK K (ρ i)).filter fun P => ¬ P ∣ s^2*Q).card : ℝ) /
      (qK K : ℝ)^(ρ i))
    (g := fun i => (((monicIrredFinsetK K (ρ i)).filter fun P => ¬ P ∣ s*Q*Δ).card : ℝ) /
      (qK K : ℝ)^(ρ i))
    (E := (Δ.natDegree:ℝ)/(qK K : ℝ)^v)
    (fun i => axis_delta_layer s Q hΔ (hρ i).1 (hρ i).2) univ
  rw [abs_of_nonneg (sub_nonneg.mpr hb.2.1), mul_div_assoc]
  simpa only [card_univ,Fintype.card_fin] using hb.2.2.2

set_option maxHeartbeats 4000000 in
theorem compact_axis_row_jensen {I : Type*} [Fintype I] {m : ℕ}
    (row : I × degreeLT K m ≃ MonicDegK K k) (f : MonicDegK K k → ℂ) :
    (∑ i : I, ‖(∑ z : degreeLT K m, f (row (i,z))) / (qK K : ℂ)^m‖^2) ≤
      (∑ U : MonicDegK K k, ‖f U‖^2) / (qK K : ℝ)^m := by
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos (α := K))
  have ht (i : I) : (∑ z : degreeLT K m, ‖f (row (i,z))‖)^2 ≤
      (∑ _z : degreeLT K m, (1:ℝ)) * ∑ z : degreeLT K m, ‖f (row (i,z))‖^2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun _ _ => by positivity)
      (fun _ _ => by positivity) (fun _ _ => by rw [one_mul])
  rw [← row.sum_comp (fun U => ‖f U‖^2), Fintype.sum_prod_type, sum_div]
  refine sum_le_sum fun i _ => ?_
  have hi := ht i
  rw [sum_const, card_univ, card_degreeLTK, nsmul_eq_mul, mul_one, Nat.cast_pow] at hi
  rw [norm_div, norm_pow, Complex.norm_natCast, div_pow, sq ((qK K : ℝ)^m),
    div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hi

end
end SuperPolyChar2.Part63

end Part63CompactAxisDelta

