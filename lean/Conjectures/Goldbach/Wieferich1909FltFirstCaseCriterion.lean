import Mathlib
import Conjectures.Goldbach.Wieferich1909FltFirstCaseCriterion.Basic
import Conjectures.Goldbach.Wieferich1909FltFirstCaseCriterion.Stickelberger

open Ideal NumberField NumberField.RingOfIntegers

namespace Wieferich1909

/-! ### Section 4: Eisenstein Reciprocity for 2 and Wieferich's 1909 Criterion -/

section EisensteinReciprocity

variable {p : ℕ} [hp : Fact (Nat.Prime p)]
variable {K : Type*} [Field K] [NumberField K] [hK : IsCyclotomicExtension {p} ℚ K]

/-- Multiplicative extension of `-PhiPrime` to nonzero ideals coprime to `2` and `p`. -/
noncomputable def PhiIdeal (I : Ideal (𝓞 K)) : 𝓞 K :=
  ((UniqueFactorizationMonoid.normalizedFactors I).map (fun P => -PhiPrime (p := p) P)).prod

private lemma stickelbergerIdeal_mul (I J : Ideal (𝓞 K)) :
    stickelbergerIdeal (p := p) (K := K) (I * J) =
      stickelbergerIdeal (p := p) (K := K) I * stickelbergerIdeal (p := p) (K := K) J := by
  unfold stickelbergerIdeal
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  rw [Ideal.map_mul, mul_pow]

private lemma stickelbergerIdeal_top :
    stickelbergerIdeal (p := p) (K := K) ⊤ = ⊤ := by
  unfold stickelbergerIdeal
  rw [← Ideal.one_eq_top]
  apply Finset.prod_eq_one
  intro t _
  rw [Ideal.one_eq_top, Ideal.map_top, ← Ideal.one_eq_top, one_pow]

private lemma mem_nf_not_two {I : Ideal (𝓞 K)} (hI2 : IsCoprime I (span {(2 : 𝓞 K)}))
    {P : Ideal (𝓞 K)} (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I) :
    (2 : 𝓞 K) ∉ P :=
  notMem_of_coprime_mem_nf hI2 hP

private lemma span_PhiIdeal_eq_stickelbergerIdeal (hp5 : 5 ≤ p) (hp_odd : Odd p)
    {I : Ideal (𝓞 K)} (hI0 : I ≠ ⊥)
    (hIp : IsCoprime I (span {(p : 𝓞 K)})) (hI2 : IsCoprime I (span {(2 : 𝓞 K)})) :
    span {PhiIdeal (p := p) I} = stickelbergerIdeal (p := p) (K := K) I := by
  have hprod_I := associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI0)
  have hmem : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I,
      span {-PhiPrime (p := p) P} = stickelbergerIdeal (p := p) (K := K) P := by
    intro P hP
    obtain ⟨hP_pr, hP0, hPp⟩ := mem_nf_props hIp hP
    have hP2 := mem_nf_not_two hI2 hP
    rw [Ideal.span_singleton_neg]
    exact span_PhiPrime_eq_stickelbergerIdeal hp5 hp_odd hP_pr hP0 hPp hP2
  unfold PhiIdeal
  conv_rhs => rw [← hprod_I]
  set s := UniqueFactorizationMonoid.normalizedFactors I
  clear_value s
  clear hprod_I hI0 hIp hI2
  revert hmem
  induction s using Multiset.induction_on with
  | empty =>
    intro _
    simp only [Multiset.map_zero, Multiset.prod_zero, Ideal.span_singleton_one, Ideal.one_eq_top]
    exact stickelbergerIdeal_top.symm
  | cons P s ih =>
    intro hmem
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      ← Ideal.span_singleton_mul_span_singleton, stickelbergerIdeal_mul,
      hmem P (Multiset.mem_cons_self P s),
      ih (fun Q hQ => hmem Q (Multiset.mem_cons_of_mem hQ))]

private lemma lamO_sq_dvd_PhiIdeal_sub_one (hp5 : 5 ≤ p) (hp_odd : Odd p)
    {I : Ideal (𝓞 K)}
    (hIp : IsCoprime I (span {(p : 𝓞 K)})) (hI2 : IsCoprime I (span {(2 : 𝓞 K)})) :
    lamO p K ^ 2 ∣ PhiIdeal (p := p) I - 1 := by
  have hmem : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I,
      lamO p K ^ 2 ∣ (-PhiPrime (p := p) P) - 1 := by
    intro P hP
    obtain ⟨hP_pr, hP0, hPp⟩ := mem_nf_props hIp hP
    have hP2 := mem_nf_not_two hI2 hP
    have h1 := lamO_sq_dvd_PhiPrime_add_one hp5 hp_odd hP_pr hP0 hPp hP2
    have hneg : (-PhiPrime (p := p) P) - 1 = -(PhiPrime (p := p) P + 1) := by ring
    rw [hneg]
    exact dvd_neg.mpr h1
  unfold PhiIdeal
  set s := UniqueFactorizationMonoid.normalizedFactors I
  clear_value s
  clear hIp hI2
  revert hmem
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons P s ih =>
    intro hmem
    rw [Multiset.map_cons, Multiset.prod_cons]
    have h1 := hmem P (Multiset.mem_cons_self P s)
    have h2 := ih (fun Q hQ => hmem Q (Multiset.mem_cons_of_mem hQ))
    set A := -PhiPrime (p := p) P
    set B := (s.map (fun Q => -PhiPrime (p := p) Q)).prod
    have hdecomp : A * B - 1 = (A - 1) * B + (B - 1) := by ring
    rw [hdecomp]
    exact dvd_add (dvd_mul_of_dvd_left h1 B) h2

private lemma norm_embed_PhiIdeal_sq (hp5 : 5 ≤ p)
    {I : Ideal (𝓞 K)} (hI0 : I ≠ ⊥)
    (hIp : IsCoprime I (span {(p : 𝓞 K)})) (hI2 : IsCoprime I (span {(2 : 𝓞 K)})) (φ : K →+* ℂ) :
    ‖φ (algebraMap (𝓞 K) K (PhiIdeal (p := p) I))‖ ^ 2 = (Ideal.absNorm I : ℝ) ^ p := by
  have hprod_I := associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI0)
  have hmem : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I,
      ‖φ (algebraMap (𝓞 K) K (-PhiPrime (p := p) P))‖ ^ 2 = (Ideal.absNorm P : ℝ) ^ p := by
    intro P hP
    obtain ⟨hP_pr, hP0, hPp⟩ := mem_nf_props hIp hP
    have hP2 := mem_nf_not_two hI2 hP
    rw [map_neg, map_neg, norm_neg]
    exact norm_embed_PhiPrime_sq hp5 hP_pr hP0 hPp hP2 φ
  unfold PhiIdeal
  conv_rhs => rw [← hprod_I]
  set s := UniqueFactorizationMonoid.normalizedFactors I
  clear_value s
  clear hprod_I hI0 hIp hI2
  revert hmem
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons P s ih =>
    intro hmem
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, map_mul, map_mul, norm_mul,
      mul_pow, map_mul, Nat.cast_mul, mul_pow,
      hmem P (Multiset.mem_cons_self P s),
      ih (fun Q hQ => hmem Q (Multiset.mem_cons_of_mem hQ))]

private lemma PhiIdeal_coprime_two_and_powerRes (hp_odd : Odd p)
    {I : Ideal (𝓞 K)} (hIp : IsCoprime I (span {(p : 𝓞 K)}))
    (hI2 : IsCoprime I (span {(2 : 𝓞 K)})) :
    IsCoprime (span {PhiIdeal (p := p) I}) (span {(2 : 𝓞 K)}) ∧
      powerRes (p := p) (span {(2 : 𝓞 K)}) (PhiIdeal (p := p) I) = powerRes (p := p) I 2 := by
  have hcop_2p := isCoprime_span_two_span_p (K := K) hp_odd
  have hmem : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I,
      IsCoprime (span {-PhiPrime (p := p) P}) (span {(2 : 𝓞 K)}) ∧
        powerRes (p := p) (span {(2 : 𝓞 K)}) (-PhiPrime (p := p) P) = powerResPrime (p := p) P 2 := by
    intro P hP
    obtain ⟨hP_pr, hP0, hPp⟩ := mem_nf_props hIp hP
    have hP2 := mem_nf_not_two hI2 hP
    obtain ⟨hcopP, hresP⟩ := PhiPrime_notMem_and_powerRes_two hp_odd hP_pr hP0 hPp hP2
    have hcop_neg : IsCoprime (span {-PhiPrime (p := p) P}) (span {(2 : 𝓞 K)}) := by
      rwa [Ideal.span_singleton_neg]
    refine ⟨hcop_neg, ?_⟩
    have hneg_eq : -PhiPrime (p := p) P = (-1 : 𝓞 K) * PhiPrime (p := p) P := by ring
    have hcop_neg1 : IsCoprime (span {(2 : 𝓞 K)}) (span {(-1 : 𝓞 K)}) := by
      rw [Ideal.span_singleton_neg, Ideal.span_singleton_one, ← Ideal.one_eq_top]
      exact isCoprime_one_right
    rw [hneg_eq, powerRes_mul_arg hcop_2p hcop_neg1 hcopP.symm,
      powerRes_neg_one hp_odd hcop_2p, one_mul, hresP]
  unfold PhiIdeal
  conv_rhs => rhs; unfold powerRes
  set s := UniqueFactorizationMonoid.normalizedFactors I
  clear_value s
  clear hIp hI2
  revert hmem
  induction s using Multiset.induction_on with
  | empty =>
    intro _
    simp only [Multiset.map_zero, Multiset.prod_zero, Ideal.span_singleton_one]
    refine ⟨by rw [← Ideal.one_eq_top]; exact isCoprime_one_left, ?_⟩
    have h1 : powerRes (p := p) (span {(2 : 𝓞 K)}) 1 = 1 := by
      simpa using powerRes_prod_arg (∅ : Finset ℕ) hcop_2p (fun _ => 1) (by simp)
    exact h1
  | cons P s ih =>
    intro hmem
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    obtain ⟨hcopP, hresP⟩ := hmem P (Multiset.mem_cons_self P s)
    obtain ⟨hcopS, hresS⟩ := ih (fun Q hQ => hmem Q (Multiset.mem_cons_of_mem hQ))
    refine ⟨?_, ?_⟩
    · rw [← Ideal.span_singleton_mul_span_singleton]
      exact hcopP.mul_left hcopS
    · rw [powerRes_mul_arg hcop_2p hcopP.symm hcopS.symm, hresP, hresS]

/-- Complex conjugation on `K` via `φ : K →+* ℂ` coincides with `galOfNat (p - 1)`. -/
private lemma conj_embed_eq_gal_neg_one (φ : K →+* ℂ) (x : 𝓞 K) :
    star (φ (algebraMap (𝓞 K) K x)) =
      φ (algebraMap (𝓞 K) K ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) (p - 1))) x)) := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  have hcop : (p - 1).Coprime p := by
    have hp1 : 1 ≤ p := hp.out.one_le
    rw [Nat.coprime_comm]
    exact (Nat.coprime_self_sub_right hp1).mpr (Nat.coprime_one_right p)
  set σ := galOfNat (p := p) (K := K) (p - 1)
  have halg_eq : (starRingEnd ℂ).comp φ.toRatAlgHom.toRingHom =
      φ.comp σ.toRingHom := by
    -- Both are ℚ-algebra homomorphisms K →+* ℂ agreeing on generator zetaK p K
    have h1 : RingHom.toRatAlgHom ((starRingEnd ℂ).comp φ) =
        RingHom.toRatAlgHom (φ.comp σ.toRingHom) := by
      let pb := (zetaK_spec p K).powerBasis ℚ
      apply pb.algHom_ext
      have hpb_gen : pb.gen = zetaK p K := (zetaK_spec p K).powerBasis_gen ℚ
      rw [hpb_gen]
      change starRingEnd ℂ (φ (zetaK p K)) = φ (σ (zetaK p K))
      have hσζ : σ (zetaK p K) = zetaK p K ^ (p - 1) := by
        have h := congrArg (algebraMap (𝓞 K) K) (galOfNat_apply_zeta (p := p) (K := K) hcop)
        rw [algebraMap_galRestrict_apply, map_pow, coe_zetaO] at h
        exact h
      rw [hσζ, map_pow]
      set z : ℂ := φ (zetaK p K)
      have hz_pow : z ^ p = 1 := by
        rw [← map_pow, (zetaK_spec p K).pow_eq_one, map_one]
      have hz_norm : ‖z‖ = 1 := by
        have hnp : ‖z‖ ^ p = 1 := by rw [← norm_pow, hz_pow, norm_one]
        have hnn : 0 ≤ ‖z‖ := norm_nonneg z
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ‖z‖ ^ p < 1 ^ p := pow_lt_pow_left₀ hlt hnn hp.out.ne_zero
          rw [one_pow] at this; linarith
        · have : 1 ^ p < ‖z‖ ^ p := pow_lt_pow_left₀ hgt (by norm_num) hp.out.ne_zero
          rw [one_pow] at this; linarith
      have hmul : z * starRingEnd ℂ z = 1 := by
        rw [Complex.mul_conj', hz_norm]; norm_num
      have hz_ne0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
      apply mul_left_cancel₀ hz_ne0
      rw [hmul, ← pow_succ', Nat.sub_add_cancel hp.out.one_le, hz_pow]
    exact congrArg AlgHom.toRingHom h1
  have happ := congrArg (fun f : K →+* ℂ => f (algebraMap (𝓞 K) K x)) halg_eq
  simpa [algebraMap_galRestrict_apply] using happ

/-- Every root of unity in the odd-prime cyclotomic field `K = ℚ(ζ_p)` has the form `± ζ^r`. -/
private lemma root_of_unity_eq_pm_zeta_pow (hp_odd : Odd p) {u : 𝓞 K}
    (hroot : ∃ n : ℕ, 0 < n ∧ (algebraMap (𝓞 K) K u) ^ n = 1) :
    ∃ r : Fin p, u = zetaO p K ^ r.val ∨ u = -(zetaO p K ^ r.val) := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  obtain ⟨m, hm_pos, hm_pow⟩ := hroot
  set uK : K := algebraMap (𝓞 K) K u
  set n : ℕ := orderOf uK
  have hn_pos : 0 < n := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm_pos, hm_pow⟩)
  have hu_prim : IsPrimitiveRoot uK n := IsPrimitiveRoot.orderOf uK
  -- Show n ∣ 2 * p by ruling out: (1) odd primes q ≠ p dividing n, (2) 4 ∣ n, (3) p^2 ∣ n
  have hno_prime : ∀ q : ℕ, Nat.Prime q → q ≠ 2 → q ≠ p → ¬ q ∣ n := by
    intro q hq hq2 hqp hqn
    have : Fact (Nat.Prime q) := ⟨hq⟩
    set v : K := uK ^ (n / q)
    have hv : IsPrimitiveRoot v q :=
      hu_prim.pow hn_pos (Nat.div_mul_cancel hqn).symm
    let F := IntermediateField.adjoin ℚ ({v} : Set K)
    have : IsCyclotomicExtension {q} ℚ F :=
      (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin q ℚ K F hv).mpr rfl
    have : IsGalois ℚ F := IsCyclotomicExtension.isGalois {q} ℚ F
    have : IsGalois F K := IsGalois.tower_top_of_isGalois ℚ F K
    obtain ⟨PF, hPF_max, hPF_over⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (span {(q : ℤ)}) (S := 𝓞 F)
    have : PF.IsPrime := hPF_max.isPrime
    have : PF.LiesOver (span {(q : ℤ)}) := hPF_over
    have hram_F : (span {(q : ℤ)}).ramificationIdxIn (𝓞 F) = q - 1 :=
      IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_prime q F
    have hq_ndvd_p : ¬ q ∣ p := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp.out).mp h)
    have hram_K : (span {(q : ℤ)}).ramificationIdxIn (𝓞 K) = 1 :=
      IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd q K hq_ndvd_p
    have hmul := Ideal.ramificationIdxIn_mul_ramificationIdxIn (p := span {(q : ℤ)})
      PF Gal(F/ℚ) (𝓞 K) Gal(K/ℚ) Gal(K/F)
    rw [hram_F, hram_K] at hmul
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have : q - 1 ∣ 1 := ⟨PF.ramificationIdxIn (𝓞 K), hmul.symm⟩
    have := Nat.eq_one_of_dvd_one this
    omega
  have hno_four : ¬ 4 ∣ n := by
    intro h4n
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    set v : K := uK ^ (n / 4)
    have hv : IsPrimitiveRoot v (2 ^ (1 + 1)) :=
      hu_prim.pow hn_pos (by simpa using (Nat.div_mul_cancel h4n).symm)
    let F := IntermediateField.adjoin ℚ ({v} : Set K)
    have : IsCyclotomicExtension {2 ^ (1 + 1)} ℚ F :=
      (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin (2 ^ (1 + 1)) ℚ K F hv).mpr rfl
    have : IsGalois ℚ F := IsCyclotomicExtension.isGalois {2 ^ (1 + 1)} ℚ F
    have : IsGalois F K := IsGalois.tower_top_of_isGalois ℚ F K
    have : (span {((2 : ℕ) : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible
        (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_two : Nat.Prime (Int.natAbs ((2 : ℕ) : ℤ)))).irreducible
    obtain ⟨PF, hPF_max, hPF_over⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (span {((2 : ℕ) : ℤ)}) (S := 𝓞 F)
    have : PF.IsPrime := hPF_max.isPrime
    have : PF.LiesOver (span {((2 : ℕ) : ℤ)}) := hPF_over
    have hram_F : (span {((2 : ℕ) : ℤ)}).ramificationIdxIn (𝓞 F) = 2 := by
      have h := IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_prime_pow 2 1 F
      norm_num at h
      exact h
    have h2_ndvd_p : ¬ 2 ∣ p := by intro h; obtain ⟨k, hk⟩ := hp_odd; omega
    have hram_K : (span {((2 : ℕ) : ℤ)}).ramificationIdxIn (𝓞 K) = 1 :=
      IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd 2 K h2_ndvd_p
    have hmul := Ideal.ramificationIdxIn_mul_ramificationIdxIn (p := span {((2 : ℕ) : ℤ)})
      PF Gal(F/ℚ) (𝓞 K) Gal(K/ℚ) Gal(K/F)
    rw [hram_F, hram_K] at hmul
    have : 2 ∣ 1 := ⟨PF.ramificationIdxIn (𝓞 K), hmul.symm⟩
    omega
  have hno_p2 : ¬ p ^ 2 ∣ n := by
    intro hp2n
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
    set v : K := uK ^ (n / p ^ 2)
    have hv : IsPrimitiveRoot v (p ^ 2) :=
      hu_prim.pow hn_pos (Nat.div_mul_cancel hp2n).symm
    let F := IntermediateField.adjoin ℚ ({v} : Set K)
    have : IsCyclotomicExtension {p ^ 2} ℚ F :=
      (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin (p ^ 2) ℚ K F hv).mpr rfl
    have hfin_F : Module.finrank ℚ F = p * (p - 1) := by
      have h := IsCyclotomicExtension.Rat.finrank (p ^ 2) F
      rw [Nat.totient_prime_pow hp.out (by norm_num : 0 < 2)] at h
      simpa using h
    have hfin_K : Module.finrank ℚ K = p - 1 := by
      rw [IsCyclotomicExtension.Rat.finrank p K, Nat.totient_prime hp.out]
    have hle : Module.finrank ℚ F ≤ Module.finrank ℚ K := by
      have hmul := Module.finrank_mul_finrank ℚ F K
      have hpos : 0 < Module.finrank F K := Module.finrank_pos
      calc Module.finrank ℚ F = Module.finrank ℚ F * 1 := (mul_one _).symm
        _ ≤ Module.finrank ℚ F * Module.finrank F K := Nat.mul_le_mul_left _ hpos
        _ = Module.finrank ℚ K := hmul
    rw [hfin_F, hfin_K] at hle
    have hp2 : 2 ≤ p := hp.out.two_le
    have : 2 * (p - 1) ≤ p * (p - 1) := Nat.mul_le_mul_right (p - 1) hp2
    omega
  have hn_dvd : n ∣ 2 * p := by
    -- Every prime power dividing n divides 2 * p
    rw [← Nat.factorization_le_iff_dvd hn_pos.ne' (mul_ne_zero two_ne_zero hp.out.ne_zero)]
    intro q
    by_cases hq_pr : Nat.Prime q
    · by_cases hq2 : q = 2
      · rw [hq2]
        have hlt2 : n.factorization 2 < 2 := by
          by_contra hge
          push Not at hge
          exact hno_four (dvd_trans (pow_dvd_pow 2 hge) (Nat.ordProj_dvd n 2))
        have h2p : (2 * p).factorization 2 = 1 := by
          rw [Nat.factorization_mul (by norm_num) hp.out.ne_zero, Finsupp.add_apply,
            Nat.Prime.factorization_self Nat.prime_two]
          have hne : p ≠ 2 := by obtain ⟨k, hk⟩ := hp_odd; omega
          rw [Nat.factorization_eq_zero_of_not_dvd (fun h => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h).symm)]
        omega
      · by_cases hqp : q = p
        · rw [hqp]
          have hlt2 : n.factorization p < 2 := by
            by_contra hge
            push Not at hge
            exact hno_p2 (dvd_trans (pow_dvd_pow p hge) (Nat.ordProj_dvd n p))
          have h2p : (2 * p).factorization p = 1 := by
            rw [Nat.factorization_mul (by norm_num) hp.out.ne_zero, Finsupp.add_apply,
              Nat.Prime.factorization_self hp.out]
            have hne : p ≠ 2 := by obtain ⟨k, hk⟩ := hp_odd; omega
            rw [Nat.factorization_eq_zero_of_not_dvd (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h))]
          omega
        · have h0 : n.factorization q = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (hno_prime q hq_pr hq2 hqp)
          omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq_pr]
  have hu_2p : u ^ (2 * p) = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_pow, map_one]
    obtain ⟨c, hc⟩ := hn_dvd
    rw [hc, pow_mul, pow_orderOf_eq_one, one_pow]
  have hsq : (u ^ p) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; exact hu_2p
  rcases sq_eq_one_iff.mp hsq with hup1 | hup_neg1
  · obtain ⟨r, hr_lt, hr_eq⟩ := (zetaO_spec p K).eq_pow_of_pow_eq_one hup1
    exact ⟨⟨r, hr_lt⟩, Or.inl hr_eq.symm⟩
  · have hneg_p : (-u) ^ p = 1 := by rw [hp_odd.neg_pow, hup_neg1, neg_neg]
    obtain ⟨r, hr_lt, hr_eq⟩ := (zetaO_spec p K).eq_pow_of_pow_eq_one hneg_p
    refine ⟨⟨r, hr_lt⟩, Or.inr ?_⟩
    linear_combination -hr_eq.symm

/-- **Eisenstein Reciprocity for `q = 2`**: for primary `α ∈ 𝓞 K` coprime to `2p`,
`(2 / α)_p = (α / 2)_p`. -/
theorem eisenstein_reciprocity_two (hp5 : 5 ≤ p) (hp_odd : Odd p)
    {α : 𝓞 K} {c : ℤ}
    (hprim : lamO p K ^ 2 ∣ α - (c : 𝓞 K))
    (hcop_p : IsCoprime (span {α}) (span {(p : 𝓞 K)}))
    (hcop_2 : IsCoprime (span {α}) (span {(2 : 𝓞 K)})) :
    powerRes (p := p) (span {α}) 2 = powerRes (p := p) (span {(2 : 𝓞 K)}) α := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  have hα_ne0 : α ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_zero, Ideal.isCoprime_iff_sup_eq, bot_sup_eq] at hcop_p
    have hpu : IsUnit (p : 𝓞 K) := Ideal.span_singleton_eq_top.mp hcop_p
    exact (IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one' p (zetaK_spec p K)).ne_top
      (Ideal.eq_top_of_isUnit_mem _
        (by
          have hass := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p (zetaK_spec p K)
          exact Ideal.mem_span_singleton.mpr (dvd_trans (dvd_pow_self _ (by omega)) hass.dvd)) hpu)
  have hα_span0 : span {α} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  let β : 𝓞 K := ∏ t ∈ Finset.Ico 1 p,
    ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) α) ^ (p - t)
  have hspan_β : span {β} = stickelbergerIdeal (p := p) (K := K) (span {α}) := by
    unfold stickelbergerIdeal
    simp only [β, ← Ideal.prod_span_singleton, ← Ideal.span_singleton_pow]
    apply Finset.prod_congr rfl
    intro t _
    congr 1
    rw [Ideal.map_span, Set.image_singleton]
  have hspan_eq : span {PhiIdeal (p := p) (span {α})} = span {β} :=
    (span_PhiIdeal_eq_stickelbergerIdeal hp5 hp_odd hα_span0 hcop_p hcop_2).trans hspan_β.symm
  obtain ⟨u, hu⟩ : ∃ u : (𝓞 K)ˣ, PhiIdeal (p := p) (span {α}) = (u : 𝓞 K) * β := by
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_eq.symm
    exact ⟨u, by rw [← hu, mul_comm]⟩
  -- Step 1: Show ‖φ (u : K)‖ = 1 for all φ : K →+* ℂ
  have hnorm_β : ∀ φ : K →+* ℂ,
      ‖φ (algebraMap (𝓞 K) K β)‖ ^ 2 = (Ideal.absNorm (span {α}) : ℝ) ^ p := by
    intro φ
    have hpair : ∀ t ∈ Finset.Ico 1 p,
        ‖φ (algebraMap (𝓞 K) K ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) (p - t))⁻¹) α))‖ =
          ‖φ (algebraMap (𝓞 K) K ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) α))‖ := by
      intro t ht
      rw [Finset.mem_Ico] at ht
      have hcop_t : t.Coprime p :=
        (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) ht.2)).symm
      have hcop_pt : (p - t).Coprime p :=
        (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
      have hcop_pm1 : (p - 1).Coprime p :=
        (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
      have hgal_rel : (galOfNat (p := p) (K := K) (p - t))⁻¹ =
          galOfNat (p := p) (K := K) (p - 1) * (galOfNat (p := p) (K := K) t)⁻¹ := by
        apply (IsCyclotomicExtension.Rat.galEquivZMod p K).injective
        rw [map_inv, map_mul, map_inv, galEquivZMod_galOfNat hcop_pt, galEquivZMod_galOfNat hcop_pm1,
          galEquivZMod_galOfNat hcop_t]
        have hprod : ZMod.unitOfCoprime (p - t) hcop_pt =
            ZMod.unitOfCoprime (p - 1) hcop_pm1 * ZMod.unitOfCoprime t hcop_t := by
          apply Units.ext
          simp only [Units.val_mul, ZMod.coe_unitOfCoprime, Nat.cast_sub ht.2.le,
            Nat.cast_sub hp.out.one_le, ZMod.natCast_self, zero_sub, Nat.cast_one]
          ring
        have hpm1_sq : ZMod.unitOfCoprime (p - 1) hcop_pm1 * ZMod.unitOfCoprime (p - 1) hcop_pm1 = 1 := by
          apply Units.ext
          simp only [Units.val_mul, Units.val_one, ZMod.coe_unitOfCoprime,
            Nat.cast_sub hp.out.one_le, ZMod.natCast_self, zero_sub, Nat.cast_one]
          ring
        rw [hprod, mul_inv_rev, mul_comm (ZMod.unitOfCoprime t hcop_t)⁻¹,
          inv_eq_of_mul_eq_one_right hpm1_sq]
      have hconj := conj_embed_eq_gal_neg_one (p := p) φ
        ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) α)
      have hcomp_eq : (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) (p - 1)))
          ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) α) =
          (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) (p - t))⁻¹) α := by
        rw [← AlgEquiv.mul_apply, ← map_mul, ← hgal_rel]
      rw [hcomp_eq] at hconj
      rw [← hconj, norm_star]
    have hnorm_eq : ‖φ (algebraMap (𝓞 K) K β)‖ =
        ∏ t ∈ Finset.Ico 1 p,
          ‖φ (algebraMap (𝓞 K) K ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) α))‖ ^ (p - t) := by
      simp only [β, map_prod, map_pow, norm_prod, norm_pow]
    have hnorm_rev : ‖φ (algebraMap (𝓞 K) K β)‖ =
        ∏ t ∈ Finset.Ico 1 p,
          ‖φ (algebraMap (𝓞 K) K ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) α))‖ ^ t := by
      rw [hnorm_eq]
      refine Finset.prod_bij (fun t _ => p - t) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Ico] at ht ⊢; omega
      · intro t₁ ht₁ t₂ ht₂ heq; rw [Finset.mem_Ico] at ht₁ ht₂; omega
      · intro s hs; rw [Finset.mem_Ico] at hs; exact ⟨p - s, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro t ht
        rw [hpair t ht]
    have hsq_prod : ‖φ (algebraMap (𝓞 K) K β)‖ ^ 2 =
        (∏ t ∈ Finset.Ico 1 p,
          ‖φ (algebraMap (𝓞 K) K ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) α))‖) ^ p := by
      rw [pow_two]
      conv_lhs => arg 1; rw [hnorm_eq]
      conv_lhs => arg 2; rw [hnorm_rev]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro t ht
      rw [Finset.mem_Ico] at ht
      rw [← pow_add, Nat.sub_add_cancel ht.2.le]
    -- Show ∏_{t=1}^{p-1} ‖φ(σ_t⁻¹ α)‖ = Ideal.absNorm (span {α})
    have hprod_gal : ∏ t ∈ Finset.Ico 1 p,
          ‖φ (algebraMap (𝓞 K) K ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) α))‖ =
        (Ideal.absNorm (span {α}) : ℝ) := by
      have hbij_gal : ∏ t ∈ Finset.Ico 1 p,
            ‖φ (algebraMap (𝓞 K) K ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) α))‖ =
          ∏ ψ : K →+* ℂ, ‖ψ (algebraMap (𝓞 K) K α)‖ := by
        refine Finset.prod_bij (fun t _ => φ.comp (galOfNat (p := p) (K := K) t)⁻¹.toRingHom) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro t₁ ht₁ t₂ ht₂ heq
          rw [Finset.mem_Ico] at ht₁ ht₂
          have hcop1 : t₁.Coprime p :=
            (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) ht₁.2)).symm
          have hcop2 : t₂.Coprime p :=
            (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) ht₂.2)).symm
          have hgal_eq : (galOfNat (p := p) (K := K) t₁)⁻¹ = (galOfNat (p := p) (K := K) t₂)⁻¹ := by
            ext x
            apply φ.injective
            exact congrArg (fun f : K →+* ℂ => f x) heq
          have hgal_eq' : galOfNat (p := p) (K := K) t₁ = galOfNat (p := p) (K := K) t₂ :=
            inv_injective hgal_eq
          have hz := congrArg (fun σ => (IsCyclotomicExtension.Rat.galEquivZMod p K σ).val) hgal_eq'
          rw [galEquivZMod_galOfNat hcop1, galEquivZMod_galOfNat hcop2,
            ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime] at hz
          have hmod : t₁ % p = t₂ % p := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
          exact Eq.trans (Nat.mod_eq_of_lt ht₁.2).symm (Eq.trans hmod (Nat.mod_eq_of_lt ht₂.2))
        · intro ψ _
          -- Since K/ℚ is Galois, ψ = φ ∘ σ for some σ ∈ Gal(K/ℚ)
          have halg_ψ : ∃ σ : Gal(K/ℚ), φ.comp σ.toRingHom = ψ := by
            have hψζ_pow : ψ (zetaK p K) ^ p = 1 := by
              rw [← map_pow, (zetaK_spec p K).pow_eq_one, map_one]
            have hφζ_prim : IsPrimitiveRoot (φ (zetaK p K)) p :=
              (zetaK_spec p K).map_of_injective φ.injective
            obtain ⟨k, hk_lt, hk_eq⟩ := hφζ_prim.eq_pow_of_pow_eq_one hψζ_pow
            have hk_pos : 1 ≤ k := by
              by_contra h0
              have hk0 : k = 0 := by omega
              rw [hk0, pow_zero] at hk_eq
              exact (zetaK_spec p K).ne_one hp.out.one_lt (ψ.injective (by simpa using hk_eq.symm))
            have hcop_k : k.Coprime p :=
              (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hk_lt)).symm
            refine ⟨galOfNat (p := p) (K := K) k, ?_⟩
            have hrat : RingHom.toRatAlgHom (φ.comp (galOfNat (p := p) (K := K) k).toRingHom) =
                RingHom.toRatAlgHom ψ := by
              let pb := (zetaK_spec p K).powerBasis ℚ
              apply pb.algHom_ext
              have hpb_gen : pb.gen = zetaK p K := (zetaK_spec p K).powerBasis_gen ℚ
              rw [hpb_gen]
              change φ (galOfNat (p := p) (K := K) k (zetaK p K)) = ψ (zetaK p K)
              have hσζ : galOfNat (p := p) (K := K) k (zetaK p K) = zetaK p K ^ k := by
                have h := congrArg (algebraMap (𝓞 K) K) (galOfNat_apply_zeta (p := p) (K := K) hcop_k)
                rw [algebraMap_galRestrict_apply, map_pow, coe_zetaO] at h
                exact h
              rw [hσζ, map_pow]
              exact hk_eq
            exact congrArg AlgHom.toRingHom hrat
          obtain ⟨σ, hσ⟩ := halg_ψ
          set t : ℕ := (IsCyclotomicExtension.Rat.galEquivZMod p K σ⁻¹).val.val
          have ht_lt : t < p := ZMod.val_lt _
          have ht_pos : 1 ≤ t := by
            by_contra h0
            have ht0 : t = 0 := by omega
            have hu0 : ((IsCyclotomicExtension.Rat.galEquivZMod p K σ⁻¹).val : ZMod p) = 0 := by
              rw [← ZMod.natCast_zmod_val (IsCyclotomicExtension.Rat.galEquivZMod p K σ⁻¹).val]
              exact (congrArg Nat.cast ht0).trans Nat.cast_zero
            exact (IsCyclotomicExtension.Rat.galEquivZMod p K σ⁻¹).ne_zero hu0
          have hcop_t : t.Coprime p :=
            (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) ht_lt)).symm
          refine ⟨t, Finset.mem_Ico.mpr ⟨ht_pos, ht_lt⟩, ?_⟩
          have hgal_t : (galOfNat (p := p) (K := K) t)⁻¹ = σ := by
            apply (IsCyclotomicExtension.Rat.galEquivZMod p K).injective
            rw [map_inv, galEquivZMod_galOfNat hcop_t]
            have h1 : ZMod.unitOfCoprime t hcop_t = IsCyclotomicExtension.Rat.galEquivZMod p K σ⁻¹ := by
              apply Units.ext
              simp only [ZMod.coe_unitOfCoprime, t, ZMod.natCast_zmod_val]
            rw [h1, map_inv, inv_inv]
          rw [hgal_t, hσ]
        · intro t _
          simp only [RingHom.comp_apply, algebraMap_galRestrict_apply]
          rfl
      rw [hbij_gal, Ideal.absNorm_span_singleton]
      have hnorm_emb : (Algebra.norm ℤ α : ℂ) = ∏ ψ : K →+* ℂ, ψ (algebraMap (𝓞 K) K α) := by
        have h1 : (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ (algebraMap (𝓞 K) K α) :=
          Algebra.coe_norm_int (K := K) α
        have h2 : (Algebra.norm ℤ α : ℂ) =
            algebraMap ℚ ℂ (Algebra.norm ℚ (algebraMap (𝓞 K) K α)) := by
          rw [← h1]; simp
        rw [h2, Algebra.norm_eq_prod_embeddings ℚ ℂ (algebraMap (𝓞 K) K α)]
        exact Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ).symm _ _ (fun _ => rfl)
      have habs : ((Algebra.norm ℤ α).natAbs : ℝ) = ‖(Algebra.norm ℤ α : ℂ)‖ := by
        rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
      rw [habs, hnorm_emb, norm_prod]
    rw [hsq_prod, hprod_gal]
  have hu_norm : ∀ φ : K →+* ℂ, ‖φ (algebraMap (𝓞 K) K (u : 𝓞 K))‖ = 1 := by
    intro φ
    have h1 := norm_embed_PhiIdeal_sq hp5 hα_span0 hcop_p hcop_2 φ
    rw [hu, map_mul, map_mul, norm_mul, mul_pow, hnorm_β φ] at h1
    have hpos : (0 : ℝ) < (Ideal.absNorm (span {α}) : ℝ) ^ p := by
      have : 0 < Ideal.absNorm (span {α}) := Nat.pos_of_ne_zero (by
        rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hα_span0)
      positivity
    have hsq1 : ‖φ (algebraMap (𝓞 K) K (u : 𝓞 K))‖ ^ 2 = 1 := by
      nlinarith
    nlinarith [norm_nonneg (φ (algebraMap (𝓞 K) K (u : 𝓞 K)))]
  -- Step 2: By Kronecker's theorem + root_of_unity_eq_pm_zeta_pow, u = ± ζ^r
  have hu_root := NumberField.Embeddings.pow_eq_one_of_norm_eq_one K ℂ
    (u : 𝓞 K).2 hu_norm
  obtain ⟨r, hr_eq⟩ := root_of_unity_eq_pm_zeta_pow hp_odd
    (let ⟨n, hn, hpow⟩ := hu_root; ⟨n, hn, hpow⟩)
  -- Step 3: Use congruence mod lamO^2 to force r = 0 (hence u = ±1)
  have hlam2_p : lamO p K ^ 2 ∣ (p : 𝓞 K) := by
    have hass := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p (zetaK_spec p K)
    exact dvd_trans (pow_dvd_pow (lamO p K) (by omega : 2 ≤ p - 1))
      (by simpa only [lamO, zetaO] using hass.dvd)
  have hβ_mod_lam2 : ∃ m : ℤ, lamO p K ^ 2 ∣ β - (m : 𝓞 K) := by
    -- Each σ_t⁻¹(α) ≡ c (mod lamO^2), so β ≡ c ^ (p*(p-1)/2) (mod lamO^2)
    have hgal_lam : ∀ t ∈ Finset.Ico 1 p,
        lamO p K ^ 2 ∣ (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) α - (c : 𝓞 K) := by
      intro t ht
      rw [Finset.mem_Ico] at ht
      set e := galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹
      obtain ⟨w, hw⟩ := hprim
      have happ := congrArg e hw
      rw [map_sub, map_intCast, map_mul, map_pow] at happ
      have hass : Associated (lamO p K) (e (lamO p K)) :=
        (zetaO_spec p K).associated_sub_one_map_sub_one e
      rw [happ]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hass.dvd 2) _
    -- Product of powers congruent to c mod lamO^2 is congruent to c^(sum) mod lamO^2
    have hpow_mod : ∀ (x : 𝓞 K) (n : ℕ), lamO p K ^ 2 ∣ x - (c : 𝓞 K) →
        lamO p K ^ 2 ∣ x ^ n - ((c ^ n : ℤ) : 𝓞 K) := by
      intro x n hx
      induction n with
      | zero => simp
      | succ n ih =>
        have hx_pow : x ^ (n + 1) = x ^ n * x := pow_succ x n
        have hc_pow : ((c ^ (n + 1) : ℤ) : 𝓞 K) = ((c ^ n : ℤ) : 𝓞 K) * (c : 𝓞 K) := by
          rw [pow_succ, Int.cast_mul]
        rw [hx_pow, hc_pow]
        have hdecomp : x ^ n * x - ((c ^ n : ℤ) : 𝓞 K) * (c : 𝓞 K) =
            (x ^ n - ((c ^ n : ℤ) : 𝓞 K)) * x + ((c ^ n : ℤ) : 𝓞 K) * (x - (c : 𝓞 K)) := by ring
        rw [hdecomp]
        exact dvd_add (dvd_mul_of_dvd_left ih x) (dvd_mul_of_dvd_right hx _)
    have hprod_mod : ∀ (s : Finset ℕ) (f : ℕ → 𝓞 K) (g : ℕ → ℤ),
        (∀ i ∈ s, lamO p K ^ 2 ∣ f i - (g i : 𝓞 K)) →
        lamO p K ^ 2 ∣ (∏ i ∈ s, f i) - ((∏ i ∈ s, g i : ℤ) : 𝓞 K) := by
      intro s f g hfg
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.cast_mul]
        have h1 := hfg a (Finset.mem_insert_self a s)
        have h2 := ih (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
        have hdecomp : f a * ∏ i ∈ s, f i - (g a : 𝓞 K) * ((∏ i ∈ s, g i : ℤ) : 𝓞 K) =
            (f a - (g a : 𝓞 K)) * ∏ i ∈ s, f i +
              (g a : 𝓞 K) * ((∏ i ∈ s, f i) - ((∏ i ∈ s, g i : ℤ) : 𝓞 K)) := by ring
        rw [hdecomp]
        exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
    refine ⟨∏ t ∈ Finset.Ico 1 p, c ^ (p - t), ?_⟩
    exact hprod_mod (Finset.Ico 1 p)
      (fun t => ((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) α) ^ (p - t))
      (fun t => c ^ (p - t))
      (fun t ht => hpow_mod _ _ (hgal_lam t ht))
  obtain ⟨m, hm_mod⟩ := hβ_mod_lam2
  have hPhi_mod : lamO p K ^ 2 ∣ PhiIdeal (p := p) (span {α}) - 1 :=
    lamO_sq_dvd_PhiIdeal_sub_one hp5 hp_odd hcop_p hcop_2
  have hzeta_pow_mod : lamO p K ^ 2 ∣ zetaO p K ^ r.val - (1 + (r.val : 𝓞 K) * lamO p K) := by
    clear hr_eq hu_norm hu_root hnorm_β
    induction r.val with
    | zero => simp
    | succ n ih =>
      have hstep : zetaO p K ^ (n + 1) - (1 + ((n + 1 : ℕ) : 𝓞 K) * lamO p K) =
          zetaO p K * (zetaO p K ^ n - (1 + (n : 𝓞 K) * lamO p K)) +
            (n : 𝓞 K) * lamO p K ^ 2 := by
        push_cast [lamO]; ring
      rw [hstep]
      exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_left _ _)
  have hu_pm1 : (u : 𝓞 K) = 1 ∨ (u : 𝓞 K) = -1 := by
    have hsign_case : ∀ s : ℤ, s = 1 ∨ s = -1 → (u : 𝓞 K) = (s : 𝓞 K) * zetaO p K ^ r.val →
        r.val = 0 := by
      intro s hs hu_eq
      -- (s * m) * zeta^r ≡ 1 (mod lamO^2)
      have h1 : lamO p K ^ 2 ∣ (s : 𝓞 K) * (m : 𝓞 K) * zetaO p K ^ r.val - 1 := by
        have hdecomp : (s : 𝓞 K) * (m : 𝓞 K) * zetaO p K ^ r.val - 1 =
            (PhiIdeal (p := p) (span {α}) - 1) - (u : 𝓞 K) * (β - (m : 𝓞 K)) := by
          rw [hu, hu_eq]; ring
        rw [hdecomp]
        exact dvd_sub hPhi_mod (dvd_mul_of_dvd_right hm_mod _)
      -- Reduce mod lamO: s * m ≡ 1 (mod lamO), hence p ∣ s * m - 1, hence lamO^2 ∣ s * m - 1
      have hsm_mod_lam : lamO p K ∣ ((s * m - 1 : ℤ) : 𝓞 K) := by
        have h1' : lamO p K ∣ (s : 𝓞 K) * (m : 𝓞 K) * zetaO p K ^ r.val - 1 :=
          dvd_trans (dvd_pow_self _ (by norm_num)) h1
        have hζ_mod1 : lamO p K ∣ zetaO p K ^ r.val - 1 := by
          simpa only [lamO] using sub_one_dvd_pow_sub_one (zetaO p K) r.val
        have hdecomp : ((s * m - 1 : ℤ) : 𝓞 K) =
            ((s : 𝓞 K) * (m : 𝓞 K) * zetaO p K ^ r.val - 1) -
              (s : 𝓞 K) * (m : 𝓞 K) * (zetaO p K ^ r.val - 1) := by
          push_cast; ring
        rw [hdecomp]
        exact dvd_sub h1' (dvd_mul_of_dvd_right hζ_mod1 _)
      have hp_dvd_sm : (p : ℤ) ∣ s * m - 1 :=
        (IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' p (zetaK_spec p K)).mp
          (by simpa only [lamO, zetaO] using hsm_mod_lam)
      have hlam2_sm : lamO p K ^ 2 ∣ ((s * m - 1 : ℤ) : 𝓞 K) := by
        obtain ⟨q, hq⟩ := hp_dvd_sm
        rw [hq, Int.cast_mul, Int.cast_natCast]
        exact dvd_mul_of_dvd_left hlam2_p _
      -- Therefore lamO^2 ∣ zeta^r - 1, hence lamO^2 ∣ r * lamO, hence lamO ∣ r, hence p ∣ r
      have hlam2_ζr : lamO p K ^ 2 ∣ zetaO p K ^ r.val - 1 := by
        have hdecomp : zetaO p K ^ r.val - 1 =
            ((s : 𝓞 K) * (m : 𝓞 K) * zetaO p K ^ r.val - 1) -
              ((s * m - 1 : ℤ) : 𝓞 K) * zetaO p K ^ r.val := by
          push_cast; ring
        rw [hdecomp]
        exact dvd_sub h1 (dvd_mul_of_dvd_left hlam2_sm _)
      have hlam2_r : lamO p K ^ 2 ∣ (r.val : 𝓞 K) * lamO p K := by
        have hdecomp : (r.val : 𝓞 K) * lamO p K =
            (zetaO p K ^ r.val - 1) - (zetaO p K ^ r.val - (1 + (r.val : 𝓞 K) * lamO p K)) := by
          ring
        rw [hdecomp]
        exact dvd_sub hlam2_ζr hzeta_pow_mod
      have hlam_ne0 : lamO p K ≠ 0 := by
        simpa only [lamO, zetaO] using Prime.ne_zero (zetaK_spec p K).zeta_sub_one_prime'
      have hlam_r : lamO p K ∣ ((r.val : ℤ) : 𝓞 K) := by
        rw [pow_two] at hlam2_r
        obtain ⟨w, hw⟩ := hlam2_r
        refine ⟨w, ?_⟩
        apply mul_right_cancel₀ hlam_ne0
        have hw' : (r.val : 𝓞 K) * lamO p K = (lamO p K * w) * lamO p K := by
          linear_combination hw
        simpa using hw'
      have hp_dvd_r : (p : ℤ) ∣ (r.val : ℤ) :=
        (IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' p (zetaK_spec p K)).mp
          (by simpa only [lamO, zetaO] using hlam_r)
      have hp_dvd_r_nat : p ∣ r.val := Int.natCast_dvd_natCast.mp hp_dvd_r
      by_contra hr0
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hr0) r.isLt hp_dvd_r_nat
    rcases hr_eq with hpos | hneg
    · have hr0 := hsign_case 1 (Or.inl rfl) (by simpa using hpos)
      rw [hr0, pow_zero] at hpos
      exact Or.inl hpos
    · have hr0 := hsign_case (-1) (Or.inr rfl) (by simpa using hneg)
      rw [hr0, pow_zero] at hneg
      exact Or.inr hneg
  -- Step 4: Apply powerRes (span {2}) to PhiIdeal (span {α}) = ± β
  have hcop_2p := isCoprime_span_two_span_p (K := K) hp_odd
  have h2_ne0 : span {(2 : 𝓞 K)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; norm_num
  have hPhi_res := (PhiIdeal_coprime_two_and_powerRes hp_odd hcop_p hcop_2).2
  have hcop_u : IsCoprime (span {(2 : 𝓞 K)}) (span {(u : 𝓞 K)}) := by
    rw [Ideal.span_singleton_eq_top.mpr u.isUnit, ← Ideal.one_eq_top]
    exact isCoprime_one_right
  have hcop_gal_α : ∀ t ∈ Finset.Ico 1 p,
      IsCoprime (span {(2 : 𝓞 K)})
        (span {(galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) α}) := by
    intro t _
    set e := galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹
    rw [Ideal.isCoprime_span_singleton_iff]
    have hcop2' : IsCoprime (2 : 𝓞 K) α := by
      rw [← Ideal.isCoprime_span_singleton_iff]
      exact hcop_2.symm
    obtain ⟨a₁, a₂, ha⟩ := hcop2'
    refine ⟨e a₁, e a₂, ?_⟩
    have := congrArg e ha
    simpa [map_add, map_mul, map_ofNat, map_one] using this
  have hcop_β : IsCoprime (span {(2 : 𝓞 K)}) (span {β}) := by
    simp only [β, ← Ideal.prod_span_singleton]
    refine IsCoprime.prod_right fun t ht => ?_
    rw [← Ideal.span_singleton_pow]
    exact (hcop_gal_α t ht).pow_right
  have hu_res : powerRes (p := p) (span {(2 : 𝓞 K)}) (u : 𝓞 K) = 1 := by
    rcases hu_pm1 with h1 | hm1
    · rw [h1]
      simpa using powerRes_prod_arg (∅ : Finset ℕ) hcop_2p (fun _ => 1) (by simp)
    · rw [hm1]; exact powerRes_neg_one hp_odd hcop_2p
  set w : 𝓞 K := powerRes (p := p) (span {(2 : 𝓞 K)}) α
  have hwp : w ^ p = 1 := powerRes_pow_p (p := p) (span {(2 : 𝓞 K)}) α
  have hterm_res : ∀ t ∈ Finset.Ico 1 p,
      powerRes (p := p) (span {(2 : 𝓞 K)})
        (((galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) α) ^ (p - t)) =
      w ^ (p - 1) := by
    intro t ht
    have ht' := Finset.mem_Ico.mp ht
    have hcop_t : t.Coprime p :=
      (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) ht'.2)).symm
    rw [powerRes_pow_arg hcop_2p (hcop_gal_α t ht)]
    have hgal := powerRes_gal h2_ne0 hcop_2p hcop_2.symm (galOfNat (p := p) (K := K) t)⁻¹
    have hmap2 : Ideal.map (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹)
        (span {(2 : 𝓞 K)}) = span {(2 : 𝓞 K)} := by
      rw [Ideal.map_span, Set.image_singleton, map_ofNat]
    rw [hmap2] at hgal
    rw [← hgal]
    set z := (galRestrict ℤ ℚ K (𝓞 K) (galOfNat (p := p) (K := K) t)⁻¹) w
    have hzp : z ^ p = 1 := by rw [← map_pow, hwp, map_one]
    have hzt : z ^ t = w := by
      obtain ⟨r₀, hr₀⟩ := powerRes_exists_pow (p := p) (span {(2 : 𝓞 K)}) α
      simp only [z, w, hr₀]
      exact galOfNat_inv_apply_zeta hcop_t r₀.val
    have hmul_eq : z ^ (p - t) * w = 1 := by
      rw [← hzt, ← pow_add, Nat.sub_add_cancel ht'.2.le, hzp]
    have hmul_w : w ^ (p - 1) * w = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le, hwp]
    have hw_ne0 : w ≠ 0 := by
      intro h0; rw [h0, zero_pow hp.out.ne_zero] at hwp; exact zero_ne_one hwp
    exact mul_right_cancel₀ hw_ne0 (hmul_eq.trans hmul_w.symm)
  have hβ_res : powerRes (p := p) (span {(2 : 𝓞 K)}) β = w := by
    simp only [β]
    rw [powerRes_prod_arg (Finset.Ico 1 p) hcop_2p _
      (fun t ht => by rw [← Ideal.span_singleton_pow]; exact (hcop_gal_α t ht).pow_right)]
    rw [Finset.prod_congr rfl hterm_res, Finset.prod_const, Nat.card_Ico, ← pow_mul]
    have hexp : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
      have hp2 : 2 ≤ p := hp.out.two_le
      zify [hp.out.one_le, hp2]; ring
    rw [hexp, pow_succ, pow_mul, hwp, one_pow, one_mul]
  calc powerRes (p := p) (span {α}) 2
      = powerRes (p := p) (span {(2 : 𝓞 K)}) (PhiIdeal (p := p) (span {α})) := hPhi_res.symm
    _ = powerRes (p := p) (span {(2 : 𝓞 K)}) ((u : 𝓞 K) * β) := by rw [hu]
    _ = powerRes (p := p) (span {(2 : 𝓞 K)}) (u : 𝓞 K) *
          powerRes (p := p) (span {(2 : 𝓞 K)}) β := powerRes_mul_arg hcop_2p hcop_u hcop_β
    _ = 1 * w := by rw [hu_res, hβ_res]
    _ = w := one_mul w

end EisensteinReciprocity

end Wieferich1909

theorem Conjectures.Goldbach.Wieferich1909FltFirstCaseCriterion : (letI := Classical.propDecidable;
∀ (p : ℕ), Nat.Prime p → Odd p →
  (∃ x y z : ℤ, ¬ ((p : ℤ) ∣ x * y * z) ∧ x ^ p + y ^ p = z ^ p) →
  p ^ 2 ∣ 2 ^ (p - 1) - 1) := by
  intro p hp hp_odd hsol
  by_cases hp3 : p = 3
  · subst hp3
    obtain ⟨x, y, z, hndvd, heq⟩ := hsol
    have hnot3 : ∀ a : ℤ, ¬ ((3 : ℤ) ∣ a) → (3 : ZMod 9) * (a : ZMod 9) ≠ 0 := by
      intro a ha h0
      have hcast : ((3 * a : ℤ) : ZMod 9) = 0 := by push_cast; exact h0
      have hdvd9 : (9 : ℤ) ∣ 3 * a := (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * a) 9).mp hcast
      obtain ⟨k, hk⟩ := hdvd9
      exact ha ⟨3 * k, by omega⟩
    have hx3 : ¬ ((3 : ℤ) ∣ x) := fun h => hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h y) z)
    have hy3 : ¬ ((3 : ℤ) ∣ y) := fun h => hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h x) z)
    have hz3 : ¬ ((3 : ℤ) ∣ z) := fun h => hndvd (dvd_mul_of_dvd_right h (x * y))
    have hmod9 : (x : ZMod 9) ^ 3 + (y : ZMod 9) ^ 3 = (z : ZMod 9) ^ 3 := by
      have h := congrArg (Int.cast (R := ZMod 9)) heq
      push_cast at h
      exact h
    have himp : ∀ a b c : ZMod 9, 3 * a ≠ 0 → 3 * b ≠ 0 → 3 * c ≠ 0 → a ^ 3 + b ^ 3 ≠ c ^ 3 := by
      decide
    exact absurd hmod9 (himp (x : ZMod 9) (y : ZMod 9) (z : ZMod 9)
      (hnot3 x hx3) (hnot3 y hy3) (hnot3 z hz3))
  have hp5 : 5 ≤ p := by
    have hp2 := hp.two_le
    obtain ⟨m, hm⟩ := hp_odd
    omega
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  obtain ⟨a, b, c, hsum, hnd_a, _, hnd_c, hnd_ab, hcop_ab, _, _, h2a, h2b⟩ :=
    Wieferich1909.exists_normalized_flt_triple hp hp_odd hsol
  obtain ⟨α, 𝔞, k, hspan_α, _, hprim, hmod2, hk1_ndvd, hcop_p, hcop_2⟩ :=
    Wieferich1909.exists_primary_alpha (K := CyclotomicField p ℚ) hp5 hp_odd hsum
      hnd_a hnd_c hnd_ab hcop_ab h2a h2b
  -- Apply Eisenstein Reciprocity for 2 and α
  have heis := Wieferich1909.eisenstein_reciprocity_two (K := CyclotomicField p ℚ)
    hp5 hp_odd hprim hcop_p hcop_2
  have hlhs_1 : Wieferich1909.powerRes (p := p) (K := CyclotomicField p ℚ) (span {α}) 2 = 1 := by
    rw [hspan_α]
    exact Wieferich1909.powerRes_pow_p_ideal (p := p) (K := CyclotomicField p ℚ) 𝔞 2
  have hα_res1 : Wieferich1909.powerRes (p := p) (K := CyclotomicField p ℚ)
      (span {(2 : 𝓞 (CyclotomicField p ℚ))}) α = 1 :=
    heis.symm.trans hlhs_1
  -- Evaluate powerRes (span {2}) α using α ≡ ζ^(k+1) * b (mod 2)
  have hcop_2p := Wieferich1909.isCoprime_span_two_span_p (p := p) (K := CyclotomicField p ℚ) hp_odd
  have hcongr := Wieferich1909.powerRes_congr (p := p) (K := CyclotomicField p ℚ)
    hcop_2p hcop_2.symm (Ideal.mem_span_singleton.mpr hmod2)
  have hcop_2ζ : IsCoprime (span {(2 : 𝓞 (CyclotomicField p ℚ))})
      (span {Wieferich1909.zetaO p (CyclotomicField p ℚ)}) := by
    rw [Ideal.span_singleton_eq_top.mpr ((Wieferich1909.zetaO_spec p (CyclotomicField p ℚ)).isUnit hp.ne_zero),
      ← Ideal.one_eq_top]
    exact isCoprime_one_right
  have hcop_2b : IsCoprime (span {(2 : 𝓞 (CyclotomicField p ℚ))})
      (span {(b : 𝓞 (CyclotomicField p ℚ))}) := by
    rw [Ideal.isCoprime_span_singleton_iff]
    obtain ⟨r, s, hrs⟩ := Int.prime_two.coprime_iff_not_dvd.mpr h2b
    exact ⟨r, s, by exact_mod_cast hrs⟩
  have hζ_pow_eq1 : Wieferich1909.zetaO p (CyclotomicField p ℚ) ^
      (((2 ^ (p - 1) - 1) / p) * (k + 1)) = 1 := by
    calc Wieferich1909.zetaO p (CyclotomicField p ℚ) ^ (((2 ^ (p - 1) - 1) / p) * (k + 1))
        = (Wieferich1909.zetaO p (CyclotomicField p ℚ) ^ ((2 ^ (p - 1) - 1) / p)) ^ (k + 1) :=
          pow_mul _ _ _
      _ = Wieferich1909.powerRes (p := p) (span {(2 : 𝓞 (CyclotomicField p ℚ))})
            (Wieferich1909.zetaO p (CyclotomicField p ℚ)) ^ (k + 1) := by
          rw [Wieferich1909.powerRes_two_zeta (p := p) (K := CyclotomicField p ℚ) hp_odd]
      _ = Wieferich1909.powerRes (p := p) (span {(2 : 𝓞 (CyclotomicField p ℚ))})
            (Wieferich1909.zetaO p (CyclotomicField p ℚ) ^ (k + 1)) :=
          (Wieferich1909.powerRes_pow_arg hcop_2p hcop_2ζ (k + 1)).symm
      _ = Wieferich1909.powerRes (p := p) (span {(2 : 𝓞 (CyclotomicField p ℚ))})
            (Wieferich1909.zetaO p (CyclotomicField p ℚ) ^ (k + 1)) *
          Wieferich1909.powerRes (p := p) (span {(2 : 𝓞 (CyclotomicField p ℚ))})
            (b : 𝓞 (CyclotomicField p ℚ)) := by
          rw [Wieferich1909.powerRes_two_int (p := p) (K := CyclotomicField p ℚ) hp_odd h2b, mul_one]
      _ = Wieferich1909.powerRes (p := p) (span {(2 : 𝓞 (CyclotomicField p ℚ))})
            (Wieferich1909.zetaO p (CyclotomicField p ℚ) ^ (k + 1) * (b : 𝓞 (CyclotomicField p ℚ))) :=
          (Wieferich1909.powerRes_mul_arg hcop_2p
            (by rw [← Ideal.span_singleton_pow]; exact hcop_2ζ.pow_right) hcop_2b).symm
      _ = Wieferich1909.powerRes (p := p) (span {(2 : 𝓞 (CyclotomicField p ℚ))}) α := hcongr.symm
      _ = 1 := hα_res1
  have hp_dvd_prod : p ∣ ((2 ^ (p - 1) - 1) / p) * (k + 1) :=
    (Wieferich1909.zetaO_spec p (CyclotomicField p ℚ)).dvd_of_pow_eq_one _ hζ_pow_eq1
  have hp_dvd_div : p ∣ (2 ^ (p - 1) - 1) / p :=
    (hp.dvd_mul.mp hp_dvd_prod).resolve_right hk1_ndvd
  have hp_dvd_flt : p ∣ 2 ^ (p - 1) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h1le : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ 2 (by norm_num)
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h2ne0 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    rw [ZMod.pow_card_sub_one_eq_one h2ne0, sub_self]
  obtain ⟨q, hq⟩ := hp_dvd_div
  refine ⟨q, ?_⟩
  have h1 := Nat.mul_div_cancel' hp_dvd_flt
  rw [hq] at h1
  calc 2 ^ (p - 1) - 1 = p * (p * q) := h1.symm
    _ = p ^ 2 * q := by ring
