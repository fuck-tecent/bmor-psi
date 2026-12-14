import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.LocalDensity
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.MaximalOrderBox

namespace MaynardEulerLocal
open Polynomial Finset UniqueFactorizationMonoid MaynardLocalDensity MaynardLocalFactors
open scoped Polynomial Classical

noncomputable def monicFactors {K : Type*} [Field K] (f : K[X]) : Finset K[X] :=
  (normalizedFactors f).toFinset

private theorem factors_pairwise {K : Type*} [Field K] {f : K[X]} (hf : f ≠ 0) :
    (monicFactors f : Set K[X]).Pairwise IsCoprime := by
  classical
  intro a ha b hb hab
  obtain ⟨haI, haM, _⟩ := (Polynomial.mem_normalizedFactors_iff hf).mp (Multiset.mem_toFinset.mp ha)
  obtain ⟨hbI, hbM, _⟩ := (Polynomial.mem_normalizedFactors_iff hf).mp (Multiset.mem_toFinset.mp hb)
  by_contra hc
  exact hab (eq_of_monic_of_associated haM hbM (haI.associated_of_dvd hbI
    (haI.dvd_iff_not_isCoprime.mpr hc)))

private noncomputable def multiples {K : Type*} [Field K] [Fintype K] (m : ℕ) (h : K[X]) : Finset (Fin m → K) :=
  univ.filter (fun a => h ∣ coeffPoly a)

private theorem good_eq_inf_compl {K : Type*} [Field K] [Fintype K] {f : K[X]} (hf : f ≠ 0) (m : ℕ) :
    (badVectors m f)ᶜ = (monicFactors f).inf (fun h => (multiples m h)ᶜ) := by
  classical
  ext a
  simp only [mem_compl, badVectors, multiples, mem_filter, mem_univ, true_and, mem_inf]
  constructor
  · intro hno h hh hdiv
    obtain ⟨hI, _, hF⟩ := (Polynomial.mem_normalizedFactors_iff hf).mp (Multiset.mem_toFinset.mp hh)
    exact hno ⟨h,hI,hF,hdiv⟩
  · rintro hno ⟨u,huI,huf,hug⟩
    obtain ⟨h,hh,hassoc⟩ := exists_mem_normalizedFactors_of_dvd hf huI huf
    exact hno h (Multiset.mem_toFinset.mpr hh) (hassoc.symm.dvd.trans hug)

private theorem subset_density {K : Type*} [Field K] [Fintype K] {f : K[X]} (hf : f ≠ 0)
    (T : Finset K[X]) (hT : T ⊆ monicFactors f) :
    ((T.inf (multiples f.natDegree)).card : ℝ) / (Fintype.card K : ℝ)^f.natDegree =
      ∏ h ∈ T, (1 / (Fintype.card K : ℝ)^h.natDegree) := by
  classical
  let H : K[X] := ∏ h ∈ T, h
  have hM (u : K[X]) (hu : u ∈ T) : u.Monic ∧ u ∣ f :=
    ((Polynomial.mem_normalizedFactors_iff hf).mp (Multiset.mem_toFinset.mp (hT hu))).2
  have hpair : (T : Set K[X]).Pairwise IsCoprime := (factors_pairwise hf).mono hT
  have hprod : H ∣ f := Finset.prod_dvd_of_coprime hpair (fun u hu => (hM u hu).2)
  have hdeg : H.natDegree ≤ f.natDegree := natDegree_le_of_dvd hprod hf
  have h0 : H ≠ 0 := ne_zero_of_dvd_ne_zero hf hprod
  have hs : H.natDegree = ∑ u ∈ T, u.natDegree := natDegree_prod_of_monic (s := T) (f := id) fun u hu => (hM u hu).1
  have hset : T.inf (multiples f.natDegree) = multiples f.natDegree H := by
    ext a
    simp only [mem_inf, multiples, mem_filter, mem_univ, true_and]
    exact ⟨fun ha => Finset.prod_dvd_of_coprime hpair ha, fun h u hu => (Finset.dvd_prod_of_mem id hu).trans h⟩
  rw [hset]
  change (((univ : Finset (Fin f.natDegree → K)).filter (fun a => H ∣ coeffPoly a)).card : ℝ) / _ = _
  rw [card_divisible_vectors f.natDegree H h0, Nat.cast_pow, Finset.prod_div_distrib,
    Finset.prod_const_one, Finset.prod_pow_eq_pow_sum, ← hs]
  have hp : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card K ≠ 0)
  apply (div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp)).mpr
  rw [← pow_add, Nat.sub_add_cancel hdeg, one_mul]

theorem full_good_density {K : Type*} [Field K] [Fintype K] {f : K[X]} (hf : f ≠ 0) :
    ((badVectors f.natDegree f)ᶜ.card : ℝ) / (Fintype.card K : ℝ)^f.natDegree =
      ∏ h ∈ monicFactors f, (1 - 1 / (Fintype.card K : ℝ)^h.natDegree) := by
  classical
  let n := f.natDegree
  let H := monicFactors f
  let A := multiples (K := K) n
  have hie : ((badVectors n f)ᶜ.card : ℝ) =
      ∑ T ∈ H.powerset, (-1 : ℝ)^T.card * ((T.inf A).card : ℝ) := by
    rw [good_eq_inf_compl hf n]
    exact_mod_cast Finset.inclusion_exclusion_card_inf_compl H A
  change ((badVectors n f)ᶜ.card : ℝ) / (Fintype.card K : ℝ)^n = ∏ h ∈ H, _
  rw [hie, Finset.sum_div, Finset.prod_sub (fun _ : K[X] => (1 : ℝ))
    (fun h : K[X] => 1 / (Fintype.card K : ℝ)^h.natDegree) H]
  refine sum_congr rfl fun T hT => ?_
  rw [Finset.prod_const_one, mul_one, mul_div_assoc]
  exact congrArg ((-1 : ℝ)^T.card * ·) (subset_density hf T (Finset.mem_powerset.mp hT))

theorem full_good_density_mod_p (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) (hf : f.Monic) :
    ((badVectors f.natDegree f)ᶜ.card : ℝ) / (p : ℝ)^f.natDegree =
      ∏ h ∈ monicFactors f, (1 - 1 / (p : ℝ)^h.natDegree) := by
  have h := full_good_density (K := ZMod p) hf.ne_zero
  simp only [Finset.card_compl, Fintype.card_fun, Fintype.card_fin, ZMod.card] at h ⊢
  exact h

end MaynardEulerLocal

namespace MaynardFullLocalIdeals
open NumberField Polynomial Finset MaynardEulerLocal MaynardLocalDensity
open scoped Polynomial Classical

private theorem mem_monicFactors_iff {L : Type*} [Field L] {f u : L[X]} (hf : f ≠ 0) :
    u ∈ monicFactors f ↔ Irreducible u ∧ u.Monic ∧ u ∣ f := by
  classical
  exact Multiset.mem_toFinset.trans (Polynomial.mem_normalizedFactors_iff hf)

section NumberField
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {θ : 𝓞 K}

noncomputable def reducedMinpoly (θ : 𝓞 K) (p : ℕ) : (ZMod p)[X] :=
  (minpoly ℤ θ).map (Int.castRingHom (ZMod p))

omit [NumberField K] in
private theorem monicFactors_eq (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] :
    monicFactors (reducedMinpoly θ p) = NumberField.RingOfIntegers.monicFactorsMod θ p := by
  classical
  ext u
  exact (mem_monicFactors_iff (f := reducedMinpoly θ p) (map_monic_ne_zero (minpoly.monic θ.isIntegral))).trans
    NumberField.RingOfIntegers.mem_monicFactorsMod_iff.symm

theorem absNorm_eq_pow_factor_degree (hp : ¬p ∣ NumberField.RingOfIntegers.exponent θ)
    (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    Ideal.absNorm (P : Ideal (𝓞 K)) = p ^
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp P : (ZMod p)[X]).natDegree := by
  rw [← Ideal.pow_inertiaDeg p (P : Ideal (𝓞 K)), NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply hp P]

theorem full_density_ideal_product (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ) :
    ((badVectors (minpoly ℤ θ).natDegree (reducedMinpoly θ p))ᶜ.card : ℝ) /
      (p : ℝ) ^ (minpoly ℤ θ).natDegree =
      ∏ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), (1 - 1 / (Ideal.absNorm (P : Ideal (𝓞 K)) : ℝ)) := by
  classical
  have hm := minpoly.monic θ.isIntegral
  have heq : (reducedMinpoly θ p).natDegree = (minpoly ℤ θ).natDegree := hm.natDegree_map _
  let U := NumberField.RingOfIntegers.monicFactorsMod θ p
  let w := fun u : (ZMod p)[X] => 1 - 1 / (p : ℝ)^u.natDegree
  have H := full_good_density_mod_p p (reducedMinpoly θ p) (hm.map _)
  rw [heq, monicFactors_eq] at H
  calc
    _ = ∏ u ∈ U, w u := H
    _ = ∏ u : U, w u := (prod_coe_sort U w).symm
    _ = _ := by
      let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp
      symm
      apply Fintype.prod_equiv e _ (fun u : U => w u)
      intro P
      rw [absNorm_eq_pow_factor_degree hp P, Nat.cast_pow]

end NumberField

section Pure
open MaynardMaximal MaynardPureNorm
variable {K : Type*} [Field K] [NumberField K] {n θ : ℕ}

noncomputable def rootInteger (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K) : 𝓞 K :=
  orderToIntegers hn e (AdjoinRoot.root (purePolynomial n (θ : ℤ)))

theorem rootInteger_pow (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K) :
    rootInteger hn e ^ n = (θ : 𝓞 K) := by
  unfold rootInteger
  rw [← map_pow, root_pow]
  simp

theorem pure_root_minpoly (hn : 0 < n) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p^2 ∣ θ)
    (e : RationalOrder n θ ≃ₐ[ℚ] K) :
    minpoly ℤ (rootInteger hn e) = (X : ℤ[X])^n - C (θ : ℤ) := by
  let γ := rootInteger hn e
  have hI : IsIntegral ℤ γ := γ.isIntegral
  have hz : aeval γ ((X : ℤ[X])^n - C (θ : ℤ)) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [show γ ^ n = (θ : 𝓞 K) from rootInteger_pow hn e]
    simp
  have hdiv := minpoly.isIntegrallyClosed_dvd hI hz
  exact eq_of_monic_of_associated (minpoly.monic hI) (monic_X_pow_sub_C (θ : ℤ) hn.ne')
    ((minpoly.irreducible hI).associated_of_dvd (pure_irreducible_int hn hθ) hdiv)

theorem pure_full_density_ideal_product (hn : 0 < n) (hθ : ∃ l : ℕ, l.Prime ∧ l ∣ θ ∧ ¬ l^2 ∣ θ)
    (e : RationalOrder n θ ≃ₐ[ℚ] K) (p : ℕ) [Fact p.Prime]
    (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent (rootInteger hn e)) :
    ((badVectors n ((X : (ZMod p)[X])^n - C (θ : ZMod p)))ᶜ.card : ℝ) / (p : ℝ)^n =
      ∏ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), (1 - 1 / (Ideal.absNorm (P : Ideal (𝓞 K)) : ℝ)) := by
  have H := full_density_ideal_product hp
  have hm := pure_root_minpoly hn hθ e
  have hd : (minpoly ℤ (rootInteger hn e)).natDegree = n := by rw [hm, natDegree_X_pow_sub_C]
  rw [hd, reducedMinpoly, hm, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] at H
  simpa using H

end Pure
end MaynardFullLocalIdeals

namespace MaynardConductor

open Algebra NumberField Polynomial MaynardFullLocalIdeals MaynardPureNorm MaynardMaximal

variable {K : Type*} [Field K] [NumberField K]

theorem discriminant_num_in_conductor (B : PowerBasis ℚ K) (γ : 𝓞 K) (hB : B.gen = (γ : K)) :
    ((Algebra.discr ℚ B.basis).num : 𝓞 K) ∈ conductor ℤ γ := by
  classical
  let d := Algebra.discr ℚ B.basis
  let ι : 𝓞 K →ₐ[ℤ] K := (algebraMap (𝓞 K) K).toIntAlgHom
  have hInt : IsIntegral ℤ B.gen := hB ▸ γ.isIntegral_coe
  have hnum : algebraMap ℚ K d * (d.den : K) = (d.num : K) := by
    simpa only [map_mul, map_natCast, map_intCast] using congrArg (algebraMap ℚ K) d.mul_den_eq_num
  apply mem_conductor_iff.mpr
  intro x
  have hx : d • (x : K) ∈ Algebra.adjoin ℤ ({B.gen} : Set K) :=
    Algebra.discr_mul_isIntegral_mem_adjoin ℚ hInt x.isIntegral_coe
  have hden := (Algebra.adjoin ℤ ({B.gen} : Set K)).smul_mem hx (d.den : ℤ)
  have hscale : (d.den : ℤ) • (d • (x : K)) = (d.num : K) * (x : K) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_natCast, ← hnum]
    ring
  rw [hscale] at hden
  have hmem : ι ((d.num : 𝓞 K)*x) ∈ (Algebra.adjoin ℤ ({γ} : Set (𝓞 K))).map ι := by
    rw [AlgHom.map_adjoin_singleton, map_mul, map_intCast]
    change (d.num : K) * (x : K) ∈ Algebra.adjoin ℤ ({(γ : K)} : Set K)
    rwa [← hB]
  obtain ⟨y,hy,hey⟩ := Subalgebra.mem_map.mp hmem
  exact (RingOfIntegers.ext hey) ▸ hy

theorem exponent_dvd_discriminant_num (B : PowerBasis ℚ K) (γ : 𝓞 K) (hB : B.gen = (γ : K)) :
    NumberField.RingOfIntegers.exponent γ ∣ (Algebra.discr ℚ B.basis).num.natAbs := by
  let z := (Algebra.discr ℚ B.basis).num
  let I := Ideal.under ℤ (conductor ℤ γ)
  have hz : z ∈ I := by
    apply (Ideal.mem_under ℤ (conductor ℤ γ)).mpr
    simpa only [algebraMap_int_eq, Int.coe_castRingHom] using discriminant_num_in_conductor B γ hB
  rw [← Int.ideal_span_absNorm_eq_self I, Ideal.mem_span_singleton] at hz
  have hd := Int.natAbs_dvd_natAbs.mpr hz
  change Ideal.absNorm I ∣ z.natAbs
  simpa only [Int.natAbs_natCast] using hd

theorem exponent_pos_of_powerBasis (B : PowerBasis ℚ K) (γ : 𝓞 K) (hB : B.gen = (γ : K)) :
    0 < NumberField.RingOfIntegers.exponent γ := by
  apply Nat.pos_of_dvd_of_pos (exponent_dvd_discriminant_num B γ hB)
  exact Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (Algebra.discr_isUnit_of_basis ℚ B.basis).ne_zero)

noncomputable def pureBasis {n θ : ℕ} (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K) :
    PowerBasis ℚ K :=
  (AdjoinRoot.powerBasis' (g := purePolynomial n (θ:ℚ)) (monic_X_pow_sub_C (θ:ℚ) hn.ne')).map e

theorem pureBasis_generator {n θ : ℕ} (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K) :
    (pureBasis hn e).gen = ((rootInteger hn e : 𝓞 K) : K) := by
  change e (AdjoinRoot.root (purePolynomial n (θ:ℚ))) = _
  rw [rootInteger, coe_orderToIntegers, toRational_root]

theorem root_exponent_pos {n θ : ℕ} (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K) :
    0 < NumberField.RingOfIntegers.exponent (rootInteger hn e) :=
  exponent_pos_of_powerBasis _ _ (pureBasis_generator hn e)

theorem finite_bad_primes {n θ : ℕ} (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K) :
    {p : ℕ | p.Prime ∧ p ∣ NumberField.RingOfIntegers.exponent (rootInteger hn e)}.Finite := by
  let E := NumberField.RingOfIntegers.exponent (rootInteger hn e)
  have hE : 0 < E := root_exponent_pos hn e
  apply E.primeFactors.finite_toSet.subset
  intro p hp
  exact Nat.mem_primeFactors.mpr ⟨hp.1,hp.2,hE.ne'⟩

theorem frozen_finite_exception {n θ : ℕ} (hn : 0 < n)
    (hθ : ∃ l : ℕ, l.Prime ∧ l ∣ θ ∧ ¬ l^2 ∣ θ) :
    letI := radicalField hn hθ
    letI := radical_number_field hn hθ
    let e : RationalOrder n θ ≃ₐ[ℚ] RadicalAlgebra n θ := AlgEquiv.refl
    let γ := rootInteger hn e
    0 < NumberField.RingOfIntegers.exponent γ ∧ {p : ℕ | p.Prime ∧ p ∣ NumberField.RingOfIntegers.exponent γ}.Finite := by
  let := radicalField hn hθ
  let := radical_number_field hn hθ
  let e : RationalOrder n θ ≃ₐ[ℚ] RadicalAlgebra n θ := AlgEquiv.refl
  exact ⟨root_exponent_pos hn e, finite_bad_primes hn e⟩

end MaynardConductor

namespace MaynardConductor

open NumberField Polynomial MaynardFullLocalIdeals MaynardPureNorm MaynardMaximal

variable {K : Type*} [Field K] [NumberField K] {n θ : ℕ}

theorem pure_discriminant_num_natAbs (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K) :
    (Algebra.discr ℚ (pureBasis hn e).basis).num.natAbs = n^n * θ^(n-1) := by
  let B := pureBasis hn e
  have hm : minpoly ℚ B.gen = (X : ℚ[X])^n - C (θ:ℚ) := by
    change minpoly ℚ (e (AdjoinRoot.root (purePolynomial n (θ:ℚ)))) = _
    rw [minpoly.algEquiv_eq]
    exact AdjoinRoot.minpoly_powerBasis_gen_of_monic (monic_X_pow_sub_C (θ:ℚ) hn.ne')
  have hdim : B.dim = n := by rw [← B.natDegree_minpoly, hm, natDegree_X_pow_sub_C]
  have hfin : Module.finrank ℚ K = n := B.finrank.trans hdim
  have hnorm : Algebra.norm ℚ B.gen = (-1 : ℚ)^n * (-(θ : ℚ)) := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm, hdim,
      coeff_sub, coeff_X_pow, coeff_C_zero]
    simp [Ne.symm hn.ne']
  have hderiv : aeval B.gen (minpoly ℚ B.gen).derivative = (n : K) * B.gen^(n-1) := by
    rw [hm, derivative_sub, derivative_C, sub_zero, derivative_X_pow, map_mul,
      aeval_C, map_pow, aeval_X, map_natCast]
  let z := (-1 : ℤ)^(n*(n-1)/2) * ((n:ℤ)^n * (((-1:ℤ)^n) * (-(θ:ℤ)))^(n-1))
  have hz : Algebra.discr ℚ B.basis = (z : ℚ) := by
    rw [Algebra.discr_powerBasis_eq_norm, hderiv, map_mul, map_pow, Algebra.norm_natCast, hfin, hnorm]
    dsimp [z]
    push_cast
    rfl
  change (Algebra.discr ℚ B.basis).num.natAbs = _
  rw [hz, Rat.num_intCast]
  simp [z, Int.natAbs_mul, Int.natAbs_pow]

theorem root_exponent_dvd_explicit (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K) :
    NumberField.RingOfIntegers.exponent (rootInteger hn e) ∣ n^n * θ^(n-1) := by
  rw [← pure_discriminant_num_natAbs hn e]
  exact exponent_dvd_discriminant_num (pureBasis hn e) _ (pureBasis_generator hn e)

theorem prime_not_dvd_exponent_of_not_dvd_rad (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    {p : ℕ} (hp : p.Prime) (hnθ : ¬ p ∣ n * θ) :
    ¬ p ∣ NumberField.RingOfIntegers.exponent (rootInteger hn e) := by
  intro hd
  rcases hp.dvd_mul.mp (hd.trans (root_exponent_dvd_explicit hn e)) with h | h
  · exact hnθ (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow h) θ)
  · exact hnθ (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h) n)

theorem pure_full_density_away (hn : 0 < n)
    (hθ : ∃ l : ℕ, l.Prime ∧ l ∣ θ ∧ ¬ l^2 ∣ θ)
    (e : RationalOrder n θ ≃ₐ[ℚ] K) (p : ℕ) [hp : Fact p.Prime] (hgood : ¬ p ∣ n*θ) :
    ((MaynardLocalDensity.badVectors n ((X : (ZMod p)[X])^n - C (θ : ZMod p)))ᶜ.card : ℝ) /
      (p : ℝ)^n =
        ∏ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
          (1 - 1 / (Ideal.absNorm (P : Ideal (𝓞 K)) : ℝ)) :=
  pure_full_density_ideal_product hn hθ e p (prime_not_dvd_exponent_of_not_dvd_rad hn e hp.out hgood)

end MaynardConductor
