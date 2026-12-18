import Conjectures.QuantumProblems.SicAllDimensions.P006
import Conjectures.QuantumProblems.SicAllDimensions.P043
import Conjectures.QuantumProblems.SicAllDimensions.P068
import Conjectures.QuantumProblems.SicAllDimensions.P069

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open IsDedekindDomain NumberField
open scoped NNReal
namespace SIC
variable {K : Type*} [Field K] [NumberField K]
theorem exists_rayPrime_exclusion {M : ℕ} (hM0 : 0 < M)
    {H : Type*} [Field H] [NumberField H] [Algebra K H] :
    ∃ S : Finset (HeightOneSpectrum (𝓞 H)),
      ∀ P : HeightOneSpectrum (𝓞 H), P ∉ S → (Ideal.absNorm P.asIdeal).Prime →
        Ideal.absNorm P.asIdeal ≠ 2 ∧
          ¬ ((Ideal.absNorm P.asIdeal : ℕ) : ℤ) ∣ NumberField.discr K ∧
            IsCoprime (FinitePlace.below (K := K) P).asIdeal (Ideal.span {(M : 𝓞 K)}) := by
  classical
  let N : ℕ := 2 * M * (NumberField.discr K).natAbs
  have hN : N ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) hM0.ne')
    (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
  let S := (finite_primes_containing (R := 𝓞 H) (Nat.cast_ne_zero.mpr hN)).toFinset
  refine ⟨S, ?_⟩
  intro P hPS hp
  let p := Ideal.absNorm P.asIdeal
  have hNnot : (N : 𝓞 H) ∉ P.asIdeal := by
    intro hmem
    exact hPS (by simpa only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hmem)
  have hcopN : p.Coprime N :=
    (absNorm_coprime_iff_natCast_notMem P).mpr hNnot
  have hcop2M : p.Coprime (2 * M) := (Nat.coprime_mul_iff_right.mp hcopN).1
  have hcop2 : p.Coprime 2 := (Nat.coprime_mul_iff_right.mp hcop2M).1
  have hcopM : p.Coprime M := (Nat.coprime_mul_iff_right.mp hcop2M).2
  have hcopD : p.Coprime (NumberField.discr K).natAbs :=
    (Nat.coprime_mul_iff_right.mp hcopN).2
  have hp2 : p ≠ 2 := by
    intro heq
    have hbad : (2 : ℕ).Coprime 2 := by simpa only [← heq] using hcop2
    norm_num at hbad
  have hdisc : ¬ (p : ℤ) ∣ NumberField.discr K := by
    intro hdiv
    exact (hp.coprime_iff_not_dvd.mp hcopD) (Int.natCast_dvd.mp hdiv)
  have hnormK : Ideal.absNorm (FinitePlace.below (K := K) P).asIdeal = p :=
    FinitePlace.absNorm_below_eq_of_prime P hp
  have hMnot : (M : 𝓞 K) ∉ (FinitePlace.below (K := K) P).asIdeal :=
    (absNorm_coprime_iff_natCast_notMem _).mp (by rw [hnormK]; exact hcopM)
  have : (FinitePlace.below (K := K) P).asIdeal.IsMaximal :=
    (FinitePlace.below (K := K) P).isMaximal
  exact ⟨hp2, hdisc, isCoprime_span_singleton_of_notMem _ hMnot⟩
variable [NumberField.IsTotallyReal K]
variable {F : RealQuadraticFieldData K} {B : PseudolatticeBasis F} {ε : K}
theorem pseudolatticeDilog_sq_isIntegral (h : B.IsPeriod ε)
    {x : K} (hx : (ε - 1) * x ∈ B.submodule)
    {L : Type*} [Field L] [NumberField L] (ι : L →+* ℂ) {z : L}
    (hz : ι z = (pseudolatticeDilog h x / pseudolatticeDilog h 0) ^ 2) :
    IsIntegral ℤ z := by
  apply isIntegral_of_forall_valuation_le_one ι
  intro v p hp hvp
  let _ : Fact p.Prime := ⟨hp⟩
  have hvx := pseudolatticeDilog_valuation_eq_one v hvp h hx
  have hv0 : v (pseudolatticeDilog h 0) = 1 :=
    pseudolatticeDilog_valuation_eq_one v hvp h (by simp)
  have hvu : v (pseudolatticeDilog h x / pseudolatticeDilog h 0) = 1 := by
    rw [v.map_div, hvx, hv0]
    simp
  rw [hz, v.map_pow, hvu]
  norm_num
private theorem pseudolatticeDilog_sq_pow_sub_mem (h : B.IsPeriod ε)
    {M : ℕ} (hM : ∀ a : 𝓞 K, ∀ x : K, (ε - 1) * x ∈ B.submodule →
      (M : K) * (a : K) * x ∈ B.submodule)
    {H : Type*} [Field H] [NumberField H] [Algebra K H] [IsAbelianGalois K H]
    (hU : (IdeleClassGroup.norm (K := K) (L := H)).range =
      IdeleClassGroup.raySubgroup Set.univ (Ideal.span {(M : 𝓞 K)}))
    {L : Type*} [Field L] [NumberField L] [Algebra H L] (ι : L →+* ℂ)
    (zO : 𝓞 L) {x : K} (hx : (ε - 1) * x ∈ B.submodule)
    (hzO : ι (zO : L) = (pseudolatticeDilog h x / pseudolatticeDilog h 0) ^ 2)
    (w : HeightOneSpectrum (𝓞 L))
    (hwprime : (Ideal.absNorm (FinitePlace.below (K := H) w).asIdeal).Prime)
    (hgood : Ideal.absNorm (FinitePlace.below (K := H) w).asIdeal ≠ 2 ∧
      ¬ ((Ideal.absNorm (FinitePlace.below (K := H) w).asIdeal : ℕ) : ℤ) ∣ NumberField.discr K ∧
        IsCoprime (FinitePlace.below (K := K) (FinitePlace.below (K := H) w)).asIdeal
          (Ideal.span {(M : 𝓞 K)})) :
    zO ^ Ideal.absNorm (FinitePlace.below (K := H) w).asIdeal - zO ∈ w.asIdeal := by
  obtain ⟨hp2, hdisc, hcop⟩ := hgood
  let P : HeightOneSpectrum (𝓞 H) := FinitePlace.below (K := H) w
  let 𝔭 : HeightOneSpectrum (𝓞 K) := FinitePlace.below (K := K) P
  let p : ℕ := Ideal.absNorm P.asIdeal
  let _ : Fact p.Prime := ⟨hwprime⟩
  have hnormK : Ideal.absNorm 𝔭.asIdeal = p :=
    FinitePlace.absNorm_below_eq_of_prime P hwprime
  let _ : P.asIdeal.LiesOver 𝔭.asIdeal := FinitePlace.liesOver_below P
  have hgen : HasSignedRayGenerator (Ideal.span {(M : 𝓞 K)}) 1 𝔭.asIdeal :=
    (isFrobeniusAt_one_iff_hasSignedRayGenerator hU hcop P).mp
      (isFrobeniusAt_one_of_absNorm_prime P hwprime)
  have hpMemW : (p : 𝓞 L) ∈ w.asIdeal := by
    have hp' : (p : 𝓞 H) ∈ w.asIdeal.under (𝓞 H) := Ideal.absNorm_mem P.asIdeal
    rw [Ideal.mem_under] at hp'
    simpa only [map_natCast] using hp'
  exact pseudolatticeDilog_sq_signed_mem h hM ι hx zO zO
    (s := 1) hzO (by simpa using hzO) hp2 hdisc hnormK w hpMemW hgen
theorem pseudolatticeDilog_sq_mem_rayField (h : B.IsPeriod ε) {M : ℕ} (hM0 : 0 < M)
    (hM : ∀ a : 𝓞 K, ∀ x : K, (ε - 1) * x ∈ B.submodule →
      (M : K) * (a : K) * x ∈ B.submodule)
    {H : Type*} [Field H] [NumberField H] [Algebra K H] [IsAbelianGalois K H]
    (hU : (IdeleClassGroup.norm (K := K) (L := H)).range =
      IdeleClassGroup.raySubgroup Set.univ (Ideal.span {(M : 𝓞 K)}))
    (ψ : H →+* ℂ) {x : K} (hx : (ε - 1) * x ∈ B.submodule) :
    (pseudolatticeDilog h x / pseudolatticeDilog h 0) ^ 2 ∈ ψ.fieldRange := by
  classical
  let u : ℂ := pseudolatticeDilog h x / pseudolatticeDilog h 0
  have hu_alg : IsAlgebraic ℚ u := by
    dsimp [u]
    exact (pseudolatticeDilog_isAlgebraic h hx).mul
      (pseudolatticeDilog_isAlgebraic h (by simp)).inv
  obtain ⟨L, hFL, hNFL, hAHL, hGHL, ι, hιψ, z, hz⟩ :=
    exists_isGalois_ringHom_complex ψ (hu_alg.pow 2)
  let _ : Field L := hFL
  let _ : NumberField L := hNFL
  let _ : Algebra H L := hAHL
  let _ : IsGalois H L := hGHL
  have hz_int : IsIntegral ℤ z :=
    pseudolatticeDilog_sq_isIntegral h hx ι (by simpa only [u] using hz)
  obtain ⟨zO, hzO⟩ :=
    (IsIntegralClosure.isIntegral_iff (A := 𝓞 L) (R := ℤ) (B := L)).mp hz_int
  have hιzO : ι (zO : L) = u ^ 2 := by
    change ι ((algebraMap (𝓞 L) L) zO) = u ^ 2
    rw [hzO, hz]
  obtain ⟨S, hS⟩ := exists_rayPrime_exclusion (K := K) (H := H) hM0
  have hz_range : (zO : L) ∈ (algebraMap H L).range := by
    apply mem_range_of_pow_absNorm_sub_mem S zO
    intro w hwS hwprime
    exact pseudolatticeDilog_sq_pow_sub_mem h hM hU ι zO hx
      (by simpa only [u] using hιzO) w hwprime (hS _ hwS hwprime)
  obtain ⟨a, ha⟩ := hz_range
  apply RingHom.mem_fieldRange.mpr
  refine ⟨a, ?_⟩
  calc
    ψ a = ι ((algebraMap H L) a) := by rw [← hιψ]; rfl
    _ = u ^ 2 := by
      rw [ha]
      change ι ((algebraMap (𝓞 L) L) zO) = u ^ 2
      rw [hzO, hz]
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped NNReal
namespace SIC
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F : RealQuadraticFieldData K} {B : PseudolatticeBasis F} {ε : K}
private theorem pseudolatticeDilog_artin_signClass_integral (h : B.IsPeriod ε)
    {M : ℕ} (hM0 : 0 < M)
    (hM : ∀ a : 𝓞 K, ∀ x : K, (ε - 1) * x ∈ B.submodule →
      (M : K) * (a : K) * x ∈ B.submodule)
    {H : Type*} [Field H] [NumberField H] [Algebra K H] [IsAbelianGalois K H]
    (hU : (IdeleClassGroup.norm (K := K) (L := H)).range =
      IdeleClassGroup.raySubgroup Set.univ (Ideal.span {(M : 𝓞 K)}))
    (ψ : H →+* ℂ) {x : K} (hx : (ε - 1) * x ∈ B.submodule)
    (aO bO : 𝓞 H)
    (ha : ψ (aO : H) = (pseudolatticeDilog h x / pseudolatticeDilog h 0) ^ 2)
    (hb : ψ (bO : H) = (pseudolatticeDilog h (-x) / pseudolatticeDilog h 0) ^ 2) :
    globalArtin H (signIdeleClass (K := K) fun _ => -1) (aO : H) = (bO : H) := by
  classical
  let σ := globalArtin H (signIdeleClass (K := K) fun _ => -1)
  by_contra hne
  let c : 𝓞 H := RingOfIntegers.mapRingEquiv σ.toRingEquiv aO - bO
  have hc : c ≠ 0 := by
    intro hc0
    apply hne
    have heq := congrArg (fun z : 𝓞 H => (z : H)) hc0
    apply sub_eq_zero.mp
    simpa only [c, map_sub, map_zero, RingOfIntegers.mapRingEquiv_apply,
      AlgEquiv.coe_ringEquiv] using heq
  let T := (FinitePlace.finite_below_primes_containing (K := K) hc).toFinset
  obtain ⟨S₀, hS₀⟩ := exists_rayPrime_exclusion (K := K) (H := K) hM0
  have hm : Ideal.span {(M : 𝓞 K)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast hM0.ne'
  obtain ⟨v, hvS, hp, hgen⟩ :=
    exists_degreeOne_hasSignedRayGenerator F hm (fun _ => -1) (S₀ ∪ T)
  have hvS₀ : v ∉ S₀ := fun hv => hvS (Finset.mem_union_left _ hv)
  have hvT : v ∉ T := fun hv => hvS (Finset.mem_union_right _ hv)
  obtain ⟨hp2, hdisc, hcop⟩ := hS₀ v hvS₀ hp
  let p := Ideal.absNorm v.asIdeal
  let _ : Fact p.Prime := ⟨hp⟩
  let P₀ : FinitePlace.PrimeAbove (L := H) v := Classical.choice inferInstance
  let P := FinitePlace.PrimeAbove.place v P₀
  let _ : P.asIdeal.LiesOver v.asIdeal := FinitePlace.PrimeAbove.place_liesOver v P₀
  have hFrob : IsFrobeniusAt K H σ v.asIdeal P.asIdeal :=
    (isFrobeniusAt_globalArtin_signIdeleClass_iff hU (fun _ => -1)
      (by simpa only [FinitePlace.below_self] using hcop) P).mpr hgen
  have hpP : (p : 𝓞 H) ∈ P.asIdeal := by
    simpa only [map_natCast] using
      (Ideal.mem_of_liesOver P.asIdeal v.asIdeal (p : 𝓞 K)).mp
        (by change (Ideal.absNorm v.asIdeal : 𝓞 K) ∈ v.asIdeal
            exact Ideal.absNorm_mem v.asIdeal)
  have hpow : aO ^ p - bO ∈ P.asIdeal :=
    pseudolatticeDilog_sq_signed_mem h hM ψ hx aO bO
      (s := -1) ha (by simpa using hb) hp2 hdisc rfl P hpP hgen
  have hcP : c ∈ P.asIdeal := by
    have hc_eq : c =
        (RingOfIntegers.mapRingEquiv σ.toRingEquiv aO - aO ^ p) + (aO ^ p - bO) := by
      dsimp [c]
      ring
    rw [hc_eq]
    exact P.asIdeal.add_mem (hFrob.sub_mem aO) hpow
  apply hvT
  rw [← FinitePlace.below_eq_of_liesOver v P]
  simp only [T, Set.Finite.mem_toFinset, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨P, hcP, rfl⟩
theorem pseudolatticeDilog_artin_signClass (h : B.IsPeriod ε) {M : ℕ} (hM0 : 0 < M)
    (hM : ∀ a : 𝓞 K, ∀ x : K, (ε - 1) * x ∈ B.submodule →
      (M : K) * (a : K) * x ∈ B.submodule)
    {H : Type*} [Field H] [NumberField H] [Algebra K H] [IsAbelianGalois K H]
    (hU : (IdeleClassGroup.norm (K := K) (L := H)).range =
      IdeleClassGroup.raySubgroup Set.univ (Ideal.span {(M : 𝓞 K)}))
    (ψ : H →+* ℂ) {x : K} (hx : (ε - 1) * x ∈ B.submodule) {a b : H}
    (ha : ψ a = (pseudolatticeDilog h x / pseudolatticeDilog h 0) ^ 2)
    (hb : ψ b = (pseudolatticeDilog h (-x) / pseudolatticeDilog h 0) ^ 2) :
    globalArtin H (signIdeleClass (K := K) fun _ => -1) a = b := by
  have hxneg : (ε - 1) * (-x) ∈ B.submodule := by
    simpa only [mul_neg] using B.submodule.neg_mem hx
  have ha_int : IsIntegral ℤ a := pseudolatticeDilog_sq_isIntegral h hx ψ ha
  have hb_int : IsIntegral ℤ b := pseudolatticeDilog_sq_isIntegral h hxneg ψ hb
  obtain ⟨aO, haO⟩ :=
    (IsIntegralClosure.isIntegral_iff (A := 𝓞 H) (R := ℤ) (B := H)).mp ha_int
  obtain ⟨bO, hbO⟩ :=
    (IsIntegralClosure.isIntegral_iff (A := 𝓞 H) (R := ℤ) (B := H)).mp hb_int
  have heq := pseudolatticeDilog_artin_signClass_integral h hM0 hM hU ψ hx aO bO
    (by change ψ ((algebraMap (𝓞 H) H) aO) = _; rw [haO]; exact ha)
    (by change ψ ((algebraMap (𝓞 H) H) bO) = _; rw [hbO]; exact hb)
  change globalArtin H (signIdeleClass (K := K) fun _ => -1)
    ((algebraMap (𝓞 H) H) aO) = (algebraMap (𝓞 H) H) bO at heq
  rw [haO, hbO] at heq
  exact heq
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
namespace SIC
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F : RealQuadraticFieldData K} {B : PseudolatticeBasis F} {ε : K}
private def dilogSq (h : B.IsPeriod ε) (x : K) : ℂ :=
  (pseudolatticeDilog h x / pseudolatticeDilog h 0) ^ 2
private theorem dilog_conj_neg (h : B.IsPeriod ε) {x : K}
    (hx : (ε - 1) * x ∈ B.submodule) (hx0 : x ∉ B.submodule) :
    starRingEnd ℂ (pseudolatticeDilog h (-x)) = (pseudolatticeDilog h x)⁻¹ := by
  have hxneg : (ε - 1) * (-x) ∈ B.submodule := by
    simpa only [mul_neg] using B.submodule.neg_mem hx
  have hA : h.matrix ∈ gammaSubgroup (B.characteristic x) :=
    (h.mem_gammaSubgroup_characteristic_iff x).mpr hx
  have hgauss : pseudolatticeGaussian h (-x) = pseudolatticeGaussian h x := by
    simp only [pseudolatticeGaussian, B.characteristic_neg, thetaCharacter_neg h.matrix hA]
  have hG : pseudolatticeGaussian h x ≠ 0 := thetaCharacter_ne_zero _ _
  have hE : pseudolatticeDilog h x ≠ 0 := pseudolatticeDilog_ne_zero h hx
  have hrefl := pseudolatticeDilog_mul_neg h hx hx0
  rw [pseudolatticeDilog_conj h hxneg, hgauss]
  field_simp [hG] at hrefl
  field_simp [hE]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hrefl
private theorem dilogSq_conj_neg (h : B.IsPeriod ε) {x : K}
    (hx : (ε - 1) * x ∈ B.submodule) (hx0 : x ∉ B.submodule) :
    starRingEnd ℂ (dilogSq h (-x)) =
      (pseudolatticeDilog h x * pseudolatticeDilog h 0)⁻¹ ^ 2 := by
  rw [dilogSq, map_pow, map_div₀, dilog_conj_neg h hx hx0]
  rw [pseudolatticeDilog_of_mem h B.submodule.zero_mem]
  simp only [Complex.conj_ofReal, div_eq_mul_inv, mul_inv_rev]
  ring
private theorem norm_map_dilogSq (h : B.IsPeriod ε) (τ : ComplexGaloisAutomorphism)
    (x : K) :
    ‖τ (dilogSq h x)‖ =
      (‖τ (pseudolatticeDilog h x)‖ / ‖τ (pseudolatticeDilog h 0)‖) ^ 2 := by
  simp only [dilogSq, map_pow, map_div₀, norm_pow, norm_div]
private theorem norm_map_dilog_mul_neg (h : B.IsPeriod ε)
    (τ : ComplexGaloisAutomorphism) {x : K}
    (hx : (ε - 1) * x ∈ B.submodule) (hx0 : x ∉ B.submodule) :
    ‖τ (pseudolatticeDilog h x)‖ * ‖τ (pseudolatticeDilog h (-x))‖ = 1 := by
  have hG : ‖τ (pseudolatticeGaussian h x)‖ = 1 :=
    norm_map_thetaCharacter τ (B.characteristic x) h.matrix
  have hrefl := congrArg (fun z : ℂ => ‖τ z‖) (pseudolatticeDilog_mul_neg h hx hx0)
  simpa only [map_mul, map_inv₀, norm_mul, norm_inv, hG, inv_one] using hrefl
private theorem norm_map_eq_one_of_equal_sq_norm (h : B.IsPeriod ε)
    (τ : ComplexGaloisAutomorphism) {x : K}
    (hx : (ε - 1) * x ∈ B.submodule) (hx0 : x ∉ B.submodule)
    (hz : ‖τ (dilogSq h x)‖ = ‖τ (dilogSq h (-x))‖) :
    ‖τ (pseudolatticeDilog h x)‖ = 1 := by
  have hzero : ‖τ (pseudolatticeDilog h 0)‖ ≠ 0 := by
    exact norm_ne_zero_iff.mpr
      ((map_ne_zero τ).mpr (pseudolatticeDilog_ne_zero h (by simp)))
  have heq : ‖τ (pseudolatticeDilog h x)‖ =
      ‖τ (pseudolatticeDilog h (-x))‖ := by
    rw [norm_map_dilogSq, norm_map_dilogSq] at hz
    have hdiv := (sq_eq_sq₀
      (div_nonneg (norm_nonneg _) (norm_nonneg _))
      (div_nonneg (norm_nonneg _) (norm_nonneg _))).mp hz
    exact (div_left_inj' hzero).mp hdiv
  have hprod := norm_map_dilog_mul_neg h τ hx hx0
  rw [← heq] at hprod
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa [pow_two] using hprod)
private theorem norm_map_eq_one_of_conj_sq_neg (h : B.IsPeriod ε)
    (τ : ComplexGaloisAutomorphism) {x : K}
    (hx : (ε - 1) * x ∈ B.submodule) (hx0 : x ∉ B.submodule)
    (hz : starRingEnd ℂ (τ (dilogSq h x)) =
      τ (starRingEnd ℂ (dilogSq h (-x)))) :
    ‖τ (pseudolatticeDilog h x)‖ = 1 := by
  let a := ‖τ (pseudolatticeDilog h x)‖
  let b := ‖τ (pseudolatticeDilog h 0)‖
  have ha : a ≠ 0 := norm_ne_zero_iff.mpr
    ((map_ne_zero τ).mpr (pseudolatticeDilog_ne_zero h hx))
  have hb : b ≠ 0 := norm_ne_zero_iff.mpr
    ((map_ne_zero τ).mpr (pseudolatticeDilog_ne_zero h (by simp)))
  have heq : (a / b) ^ 2 = (a * b)⁻¹ ^ 2 := by
    have hn : ‖τ (dilogSq h x)‖ =
        ‖τ ((pseudolatticeDilog h x * pseudolatticeDilog h 0)⁻¹ ^ 2)‖ := by
      calc
        _ = ‖starRingEnd ℂ (τ (dilogSq h x))‖ := (Complex.norm_conj _).symm
        _ = _ := by rw [hz, dilogSq_conj_neg h hx hx0]
    simpa only [norm_map_dilogSq, map_pow, map_inv₀, map_mul, norm_pow, norm_inv,
      norm_mul, a, b] using hn
  have ha4 : a ^ 4 = 1 := by
    field_simp [ha, hb] at heq
    nlinarith [heq]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (4 : ℕ) ≠ 0)).mp ha4
private theorem norm_eq_one_of_degenerate_sq (h : B.IsPeriod ε) {x : K}
    (hx : (ε - 1) * x ∈ B.submodule) (hx0 : x ∉ B.submodule)
    (hz : dilogSq h (-x) = dilogSq h x ∨
      dilogSq h (-x) = starRingEnd ℂ (dilogSq h x)) :
    ‖pseudolatticeDilog h x‖ = 1 := by
  have hn : ‖(1 : ComplexGaloisAutomorphism) (dilogSq h x)‖ =
      ‖(1 : ComplexGaloisAutomorphism) (dilogSq h (-x))‖ := by
    rcases hz with hz | hz
    · simp only [AlgEquiv.one_apply, hz]
    · simp only [AlgEquiv.one_apply, hz, Complex.norm_conj]
  simpa only [AlgEquiv.one_apply] using
    norm_map_eq_one_of_equal_sq_norm h 1 hx hx0 hn
private noncomputable def firstSign (F : RealQuadraticFieldData K) :
    InfinitePlace K → ℤˣ := by
  classical exact fun w => if w = F.place then -1 else 1
private noncomputable def secondSign (F : RealQuadraticFieldData K) :
    InfinitePlace K → ℤˣ := by
  classical exact fun w => if w = F.otherPlace then -1 else 1
private theorem signs_mul (F : RealQuadraticFieldData K) :
    firstSign F * secondSign F = fun _ => -1 := by
  classical
  funext w
  rcases F.eq_place_or_eq_otherPlace w with rfl | rfl
  · simp [firstSign, secondSign, Ne.symm F.otherPlace_ne_place]
  · simp [firstSign, secondSign, F.otherPlace_ne_place]
private theorem signArtin_mul {H : Type*} [Field H] [NumberField H]
    [Algebra K H] [IsAbelianGalois K H] (F : RealQuadraticFieldData K) :
    globalArtin H (signIdeleClass (K := K) fun _ => -1) =
      globalArtin H (signIdeleClass (firstSign F)) *
        globalArtin H (signIdeleClass (secondSign F)) := by
  rw [← signs_mul F, signIdeleClass_mul, map_mul]
private theorem second_sign_ne_one (h : B.IsPeriod ε)
    (hN : 25 ≤ finiteDilogOrder h.matrix) {M : ℕ} (hM0 : 0 < M)
    (hM : ∀ a : 𝓞 K, ∀ x : K, (ε - 1) * x ∈ B.submodule →
      (M : K) * (a : K) * x ∈ B.submodule)
    {H : Type*} [Field H] [NumberField H] [Algebra K H] [IsAbelianGalois K H]
    (hU : (IdeleClassGroup.norm (K := K) (L := H)).range =
      IdeleClassGroup.raySubgroup Set.univ (Ideal.span {(M : 𝓞 K)}))
    (ψ : H →+* ℂ)
    (hP : globalArtin H (signIdeleClass (firstSign F)) = 1 ∨
      ComplexEmbedding.IsConj ψ (globalArtin H (signIdeleClass (firstSign F)))) :
    globalArtin H (signIdeleClass (secondSign F)) ≠ 1 := by
  intro hQ
  obtain ⟨x, hx, hx0, hne⟩ := pseudolatticeDilog_exists_norm_ne_one h hN
  obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.mp
    (pseudolatticeDilog_sq_mem_rayField h hM0 hM hU ψ hx)
  have hxneg : (ε - 1) * (-x) ∈ B.submodule := by
    simpa only [mul_neg] using B.submodule.neg_mem hx
  obtain ⟨b, hb⟩ := RingHom.mem_fieldRange.mp
    (pseudolatticeDilog_sq_mem_rayField h hM0 hM hU ψ hxneg)
  have hAB := pseudolatticeDilog_artin_signClass h hM0 hM hU ψ hx ha hb
  rw [signArtin_mul F, hQ, mul_one] at hAB
  have hz : dilogSq h (-x) = dilogSq h x ∨
      dilogSq h (-x) = starRingEnd ℂ (dilogSq h x) := by
    rcases hP with hP | hP
    · left
      calc
        dilogSq h (-x) = ψ b := hb.symm
        _ = ψ (globalArtin H (signIdeleClass (firstSign F)) a) := congrArg ψ hAB.symm
        _ = ψ a := by rw [hP]; rfl
        _ = dilogSq h x := ha
    · right
      calc
        dilogSq h (-x) = ψ b := hb.symm
        _ = ψ (globalArtin H (signIdeleClass (firstSign F)) a) := congrArg ψ hAB.symm
        _ = starRingEnd ℂ (dilogSq h x) := by
          simp only [hP.eq, ha, dilogSq, starRingEnd_apply]
  exact hne (norm_eq_one_of_degenerate_sq h hx hx0 hz)
private theorem sign_artin_actions (h : B.IsPeriod ε)
    (hN : 25 ≤ finiteDilogOrder h.matrix) {M : ℕ} (hM0 : 0 < M)
    (hM : ∀ a : 𝓞 K, ∀ x : K, (ε - 1) * x ∈ B.submodule → (M : K) * (a : K) * x ∈ B.submodule)
    {H : Type*} [Field H] [NumberField H] [Algebra K H] [IsAbelianGalois K H]
    (hU : (IdeleClassGroup.norm (K := K) (L := H)).range = IdeleClassGroup.raySubgroup
      Set.univ (Ideal.span {(M : 𝓞 K)})) (ψ : H →+* ℂ)
    (hψ : ∀ a : K, ψ (algebraMap K H a) = (realEmbeddingAt K F.place a : ℂ))
    (τ : ComplexGaloisAutomorphism)
    (hτ : ∃ a : K, τ (realEmbeddingAt K F.place a : ℂ) ≠ (realEmbeddingAt K F.place a : ℂ)) :
    (globalArtin H (signIdeleClass (firstSign F)) = 1 ∨
      ComplexEmbedding.IsConj ψ (globalArtin H (signIdeleClass (firstSign F)))) ∧
      ComplexEmbedding.IsConj (τ.toRingEquiv.toRingHom.comp ψ)
        (globalArtin H (signIdeleClass (secondSign F))) := by
  let _ : (InfinitePlace.mk ψ).LiesOver F.place :=
    liesOver_realEmbeddingAt ψ F.place hψ
  have hs₁ : ∀ w : InfinitePlace K, w ≠ F.place → firstSign F w = 1 := by
    intro w hw
    simp [firstSign, hw]
  have hP := globalArtin_signIdeleClass_eq_one_or_isConj hs₁ ψ
  have hQne := second_sign_ne_one h hN hM0 hM hU ψ hP
  let ψτ : H →+* ℂ := τ.toRingEquiv.toRingHom.comp ψ
  let _ : (InfinitePlace.mk ψτ).LiesOver F.otherPlace :=
    mapped_liesOver_otherPlace F τ hτ ψ hψ
  have hs₂ : ∀ w : InfinitePlace K, w ≠ F.otherPlace → secondSign F w = 1 := by
    intro w hw
    simp [secondSign, hw]
  have hQ := (globalArtin_signIdeleClass_eq_one_or_isConj hs₂ ψτ).resolve_left hQne
  exact ⟨hP, hQ⟩
omit [NumberField K] [NumberField.IsTotallyReal K] in
private theorem sign_action_conj_dichotomy
    {H : Type*} [Field H] [Algebra K H]
    (ψ : H →+* ℂ) (τ : ComplexGaloisAutomorphism) (P Q : H ≃ₐ[K] H)
    (hP : P = 1 ∨ ComplexEmbedding.IsConj ψ P)
    (hQ : ComplexEmbedding.IsConj (τ.toRingEquiv.toRingHom.comp ψ) Q)
    {a b : H} (hAB : (P * Q) a = b) :
    starRingEnd ℂ (τ (ψ a)) = τ (ψ b) ∨
      starRingEnd ℂ (τ (ψ a)) = τ (starRingEnd ℂ (ψ b)) := by
  have hQeq : starRingEnd ℂ (τ (ψ a)) = τ (ψ (Q a)) := by
    have hq := (hQ.eq a).symm
    change star (τ (ψ a)) = τ (ψ (Q a)) at hq
    simpa only [starRingEnd_apply] using hq
  rcases hP with hP | hP
  · left
    have hQa : Q a = b := by simpa only [hP, one_mul] using hAB
    rw [hQeq, hQa]
  · right
    have hψb : ψ b = starRingEnd ℂ (ψ (Q a)) := by
      rw [← hAB, AlgEquiv.mul_apply]
      exact hP.eq (Q a)
    rw [hQeq]
    congr 1
    rw [hψb]
    simp
private theorem norm_map_eq_one_of_artin_action (h : B.IsPeriod ε)
    (τ : ComplexGaloisAutomorphism) {x : K}
    (hx : (ε - 1) * x ∈ B.submodule) (hx0 : x ∉ B.submodule)
    {H : Type*} [Field H] [Algebra K H] (ψ : H →+* ℂ)
    (P Q : H ≃ₐ[K] H)
    (hP : P = 1 ∨ ComplexEmbedding.IsConj ψ P)
    (hQ : ComplexEmbedding.IsConj (τ.toRingEquiv.toRingHom.comp ψ) Q)
    {a b : H} (ha : ψ a = dilogSq h x) (hb : ψ b = dilogSq h (-x))
    (hAB : (P * Q) a = b) : ‖τ (pseudolatticeDilog h x)‖ = 1 := by
  have hcase := sign_action_conj_dichotomy ψ τ P Q hP hQ hAB
  rw [ha, hb] at hcase
  rcases hcase with hcase | hcase
  · have hn : ‖τ (dilogSq h x)‖ = ‖τ (dilogSq h (-x))‖ := by
      calc
        _ = ‖starRingEnd ℂ (τ (dilogSq h x))‖ := (Complex.norm_conj _).symm
        _ = _ := by rw [hcase]
    exact norm_map_eq_one_of_equal_sq_norm h τ hx hx0 hn
  · exact norm_map_eq_one_of_conj_sq_neg h τ hx hx0 hcase
private theorem norm_map_eq_one_large_order (h : B.IsPeriod ε)
    (hN : 25 ≤ finiteDilogOrder h.matrix) (τ : ComplexGaloisAutomorphism)
    (hτ : ∃ a : K, τ (realEmbeddingAt K F.place a : ℂ) ≠
      (realEmbeddingAt K F.place a : ℂ))
    {x : K} (hx : (ε - 1) * x ∈ B.submodule) (hx0 : x ∉ B.submodule) :
    ‖τ (pseudolatticeDilog h x)‖ = 1 := by
  obtain ⟨M, hM0, hM⟩ := h.exists_modulus_mul_mem
  have hm : Ideal.span {(M : 𝓞 K)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hM0.ne'
  obtain ⟨H, hNF, hAb, hU⟩ := exists_narrowRayClassField F hm
  let _ : NumberField H := hNF
  let _ : IsAbelianGalois K H := hAb
  let ρ := Complex.ofRealHom.comp (realEmbeddingAt K F.place)
  let ψ : H →+* ℂ := ComplexEmbedding.lift H ρ
  have hψ (a : K) : ψ (algebraMap K H a) =
      (realEmbeddingAt K F.place a : ℂ) :=
    ComplexEmbedding.lift_algebraMap_apply H ρ a
  obtain ⟨hP, hQ⟩ := sign_artin_actions h hN hM0 hM hU ψ hψ τ hτ
  obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.mp
    (pseudolatticeDilog_sq_mem_rayField h hM0 hM hU ψ hx)
  have hxneg : (ε - 1) * (-x) ∈ B.submodule := by
    simpa only [mul_neg] using B.submodule.neg_mem hx
  obtain ⟨b, hb⟩ := RingHom.mem_fieldRange.mp
    (pseudolatticeDilog_sq_mem_rayField h hM0 hM hU ψ hxneg)
  have hAB := pseudolatticeDilog_artin_signClass h hM0 hM hU ψ hx ha hb
  rw [signArtin_mul F] at hAB
  change ψ a = dilogSq h x at ha
  change ψ b = dilogSq h (-x) at hb
  exact norm_map_eq_one_of_artin_action h τ hx hx0 ψ _ _ hP hQ ha hb hAB
private theorem finiteDilogOrder_fourth_power_ge (h : B.IsPeriod ε) :
    45 ≤ finiteDilogOrder (h.pow (by decide : 0 < 4)).matrix := by
  let e := realEmbeddingAt K F.place ε
  let h4 : B.IsPeriod (ε ^ 4) := h.pow (by decide)
  have hN : (1 : ℝ) ≤ finiteDilogOrder h.matrix := by
    exact_mod_cast finiteDilogOrder_pos h.isAttractiveFixedPoint
  have htrace : (finiteDilogOrder h.matrix : ℝ) = e + e⁻¹ - 2 := by
    simpa only [h.fltDenominator_matrix, e] using
      cast_finiteDilogOrder_eq h.isAttractiveFixedPoint
  have ht : 3 ≤ e + e⁻¹ := by linarith
  have he : e ≠ 0 := ne_of_gt (zero_lt_one.trans h.one_lt)
  have ht2 : (e + e⁻¹) ^ 2 = e ^ 2 + e⁻¹ ^ 2 + 2 := by field_simp [he]; ring
  have hs : 7 ≤ e ^ 2 + e⁻¹ ^ 2 := by nlinarith
  have hs2 : (e ^ 2 + e⁻¹ ^ 2) ^ 2 = e ^ 4 + (e ^ 4)⁻¹ + 2 := by
    field_simp [he]
    ring
  have h4trace : (finiteDilogOrder h4.matrix : ℝ) = e ^ 4 + (e ^ 4)⁻¹ - 2 := by
    simpa only [h4.fltDenominator_matrix, map_pow, e] using
      cast_finiteDilogOrder_eq h4.isAttractiveFixedPoint
  have hbound : (45 : ℝ) ≤ finiteDilogOrder h4.matrix := by nlinarith
  exact_mod_cast hbound
theorem pseudolatticeDilog_norm_map_eq_one (h : B.IsPeriod ε) (τ : ComplexGaloisAutomorphism)
    (hτ : ∃ a : K, τ (realEmbeddingAt K F.place a : ℂ) ≠ (realEmbeddingAt K F.place a : ℂ))
    {x : K} (hx : (ε - 1) * x ∈ B.submodule) (hx0 : x ∉ B.submodule) :
    ‖τ (pseudolatticeDilog h x)‖ = 1 := by
  let h4 : B.IsPeriod (ε ^ 4) := h.pow (by decide)
  have hN4 : 25 ≤ finiteDilogOrder h4.matrix :=
    (by decide : 25 ≤ 45).trans (finiteDilogOrder_fourth_power_ge h)
  have hx4 : (ε ^ 4 - 1) * x ∈ B.submodule := h.pow_sub_one_mul_mem hx 4
  have hn := norm_map_eq_one_large_order h4 hN4 τ hτ hx4 hx0
  rw [pseudolatticeDilog_pow_period h (by decide : 0 < 4) hx, map_pow] at hn
  exact norm_eq_one_of_norm_pow_eq_one (by decide : (4 : ℕ) ≠ 0) hn
end SIC
end
end
