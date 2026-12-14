import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ProductLatticeIndex
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.BoxPreSieve
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.ExceptionalModuli
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.TypeIIReduction
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.TruncatedSupport
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealDivisors

namespace MaynardProductLattice
open NumberField Polynomial Finset IncompleteNormTypeI MaynardMaximal MaynardFullLocalIdeals
open MaynardConductor MaynardCoefficientMinima MaynardIdealTypeI MaynardPrimeLattice
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {n m θ p : ℕ} [hp : Fact p.Prime]

private theorem good_separable (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hgood : ¬p ∣ n*θ) :
    ((minpoly ℤ (rootInteger hn E)).map (Int.castRingHom (ZMod p))).Separable := by
  let ω := rootInteger hn E
  have hdiv : minpoly ℤ ω ∣ (X:ℤ[X])^n - C (θ:ℤ) := by
    apply minpoly.isIntegrallyClosed_dvd ω.isIntegral
    simp [ω,rootInteger_pow]
  have h := Polynomial.map_dvd (Int.castRingHom (ZMod p)) hdiv
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,map_C,
    Int.coe_castRingHom,Int.cast_natCast] at h
  have hn' : (n : ZMod p) ≠ 0 := fun h0 =>
    hgood (dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff n p).mp h0) θ)
  have hθ' : (θ : ZMod p) ≠ 0 := fun h0 =>
    hgood (dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff θ p).mp h0) n)
  exact (separable_X_pow_sub_C (θ : ZMod p) hn' hθ').of_dvd h

private theorem prime_above (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) : Prime P.val :=
  Ideal.prime_of_isPrime (Ideal.ne_bot_of_mem_primesOver
    (Ideal.span_singleton_eq_bot.not.mpr (Int.natCast_ne_zero.mpr hp.out.ne_zero)) P.property)
    P.property.1

omit hp in
private theorem above_dvd (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) (x : ℕ) :
    P.val ∣ Ideal.span {(x:𝓞 K)} ↔ p ∣ x := by
  rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
  have h := Ideal.mem_of_liesOver P.val (Ideal.span {(p:ℤ)}) (x:ℤ)
  simpa only [Ideal.mem_span_singleton,Int.natCast_dvd_natCast,map_natCast] using h.symm

theorem good_square_not_dvd (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hgood : ¬p ∣ n*θ) (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) :
    ¬ P.val^2 ∣ Ideal.span {(p:𝓞 K)} := by
  let J := Ideal.span {(p:ℤ)}
  let A := J.map (algebraMap ℤ (𝓞 K))
  have heq : A = Ideal.span {(p:𝓞 K)} := by simp [A,J,Ideal.map_span]
  have hnz : A ≠ ⊥ := heq.symm ▸
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hω := prime_not_dvd_exponent_of_not_dvd_rad hn E hp.out hgood
  let Q := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hω P
  have hQ := NumberField.RingOfIntegers.irreducible_monicFactorsMod Q
  rw [← heq]
  apply (FiniteMultiplicity.of_prime_left (prime_above P) hnz).not_pow_dvd_of_multiplicity_lt
  rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity J P.val hnz,
    NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_apply hω P]
  by_contra! h
  exact hQ.not_isUnit ((good_separable hn E hgood).squarefree Q.val
    (by simpa only [sq] using pow_dvd_of_le_multiplicity h))

theorem prime_power_dvd_scalar (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hgood : ¬p ∣ n*θ) (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) (a x : ℕ) :
    P.val^a ∣ Ideal.span {(x:𝓞 K)} → p^a ∣ x := by
  have hP := prime_above P
  obtain ⟨J,hJ⟩ := (above_dvd P p).mpr (dvd_refl _)
  have hJ' : ¬ P.val ∣ J := by
    intro hd
    apply good_square_not_dvd hn E hgood P
    rw [hJ,sq]
    exact mul_dvd_mul_left _ hd
  induction a generalizing x with
  | zero => simp
  | succ a ih =>
    intro h
    have hpx := (above_dvd P x).mp ((dvd_pow_self _ (Nat.succ_ne_zero a)).trans h)
    obtain ⟨y,rfl⟩ := hpx
    rw [pow_succ',Nat.cast_mul,← Ideal.span_singleton_mul_span_singleton,hJ,mul_assoc] at h
    have hd := (mul_dvd_mul_iff_left hP.ne_zero).mp h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih y (hP.pow_dvd_of_dvd_mul_left a hJ' hd))

variable (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)

theorem coefficient_index_prime_power_dvd (hm0 : 0 < m) (hgood : ¬p ∣ n*θ)
    (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) (a : ℕ) :
    p^a ∣ (coefficientLattice hn hm E (P.val^a)).toAddSubgroup.index := by
  let I := P.val^a
  let ω := rootInteger hn E
  change p^a ∣ (modMap hn hm E I).ker.index
  rw [modMap_eq_idealResidues]
  apply prime_power_dvd_scalar hn E hgood P
  rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem,← Ideal.Quotient.eq_zero_iff_mem,
    map_natCast]
  exact (ringChar.spec _ _).mpr (char_dvd_index hm0 ω I)

theorem coefficient_index_prime_power_eq (hm0 : 0 < m) (hgood : ¬p ∣ n*θ)
    (P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) (hP : P.val.absNorm = p) (a : ℕ) :
    (coefficientLattice hn hm E (P.val^a)).toAddSubgroup.index = p^a := by
  apply Nat.dvd_antisymm _ (coefficient_index_prime_power_dvd hn hm E hm0 hgood P a)
  simpa only [map_pow,hP] using coefficient_index_dvd_norm hn hm E (P.val^a)

theorem coefficient_index_ge_sq_of_norm (hm2 : 2 ≤ m) (hgood : ¬p ∣ n*θ)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (hsq : p^2 ∣ I.absNorm) :
    p^2 ≤ (coefficientLattice hn hm E I).toAddSubgroup.index := by
  obtain ⟨P,hP,hpP,J,rfl⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp.out I
    ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq)
  let P' : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K) := ⟨P,hP.isPrime,⟨hpP.symm⟩⟩
  by_cases hNp : P.absNorm = p
  · rw [map_mul,hNp,sq] at hsq
    obtain ⟨Q,hQ,hpQ,hdiv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp.out J
      (Nat.dvd_of_mul_dvd_mul_left hp.out.pos hsq)
    let Q' : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K) := ⟨Q,hQ.isPrime,⟨hpQ.symm⟩⟩
    by_cases hNq : Q.absNorm = p
    · have he : (coefficientLattice hn hm E (P*Q)).toAddSubgroup.index = p^2 := by
        by_cases heq : P = Q
        · rw [← heq,← sq]
          exact coefficient_index_prime_power_eq hn hm E (by omega) hgood P' hNp 2
        exact coefficient_index_distinct_pair hn hm E hm2 hgood P Q heq hNp hNq
      exact he.ge.trans (coefficient_index_mono hn hm E (mul_dvd_mul_left P hdiv) hI)
    exact (coefficient_index_sq_away hn hm E hm2 hgood Q' hNq).trans
      (coefficient_index_mono hn hm E (hdiv.trans (dvd_mul_left ..)) hI)
  exact (coefficient_index_sq_away hn hm E hm2 hgood P' hNp).trans
    (coefficient_index_mono hn hm E (dvd_mul_right ..) hI)

include hm in
theorem rho_quotient_le_sq (hm2 : 2 ≤ m) (hgood : ¬p ∣ n*θ)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (hsq : p^2 ∣ I.absNorm) :
    rho m (rootInteger hn E) I hI / (I.absNorm:ℝ) ≤ 1/(p:ℝ)^2 := by
  have h := coefficient_index_ge_sq_of_norm hn hm E hm2 hgood I hI hsq
  change p^2 ≤ (modMap hn hm E I).ker.index at h
  rw [modMap_eq_idealResidues] at h
  rw [rho_div_norm (by omega)]
  have hpr : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)

theorem rho_eq_one (hm0 : 0 < m) (ω : 𝓞 K) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (hsq : Squarefree I.absNorm) : rho m ω I hI = 1 := by
  have h := rho_div_norm hm0 ω I hI
  rw [index_squarefree hm0 ω I hsq] at h
  exact (div_left_inj₀ (Nat.cast_ne_zero.mpr hsq.ne_zero)).mp h

theorem rho_mul (hm0 : 0 < m) (ω : 𝓞 K) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hcop : I.absNorm.Coprime J.absNorm) :
    rho m ω (I*J) (mul_ne_zero hI hJ) = rho m ω I hI * rho m ω J hJ := by
  have hi : (I.absNorm:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  have hj : (J.absNorm:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hJ)
  apply (div_left_inj₀ (mul_ne_zero hi hj)).mp
  rw [← div_mul_div_comm,rho_div_norm hm0,rho_div_norm hm0,←Nat.cast_mul,←map_mul,
    rho_div_norm hm0,index_mul m ω hI hJ hcop,Nat.cast_mul,one_div,one_div,one_div,mul_inv]

end MaynardProductLattice

namespace MaynardQuantitativeBrun

open NumberField Filter Finset MaynardBoxPreSieve MaynardTypeILevel MaynardProductLattice
open MaynardIdealDivisors MaynardMaximal MaynardCoefficientMinima MaynardFullLocalIdeals
open MaynardBrunSandwich MaynardSquarefree MaynardSelbergUpper
open scoped Classical Topology

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {m n θ H : ℕ} {κ C σ : ℝ}

def order (C : ℝ) (H : ℕ) : ℕ := ⌈C * Real.log (Real.log H)⌉₊

def cutoff (κ C : ℝ) (H : ℕ) : ℕ := ⌊(H:ℝ)^(κ/(order C H:ℝ))⌋₊

private theorem divisors_power (q n : ℕ) : (q^n).divisors.card ≤ q.divisors.card^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (CaiExceptionalModuli.divisors_card_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

variable (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)

def idx (I : Ideal (𝓞 K)) : ℕ := (coefficientLattice hn hm E I).toAddSubgroup.index

theorem index_contains (hm0 : 0 < m) (I : Ideal (𝓞 K)) :
    I ∣ Ideal.span {(idx hn hm E I : 𝓞 K)} := by
  rw [Ideal.dvd_span_singleton,← Ideal.Quotient.eq_zero_iff_mem,map_natCast,ringChar.spec]
  change ringChar (𝓞 K ⧸ I) ∣ (modMap hn hm E I).ker.index
  rw [MaynardIdealTypeI.modMap_eq_idealResidues]
  exact char_dvd_index hm0 (rootInteger hn E) I

private theorem index_divisor_count (hm0 : 0 < m) (q : ℕ) (hq : 1 ≤ q)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ I ∈ S, idx hn hm E I = q) :
    S.card ≤ q.divisors.card^(n*n) ∧
      ∀ I ∈ S, Nat.card {J : Ideal (𝓞 K) // J ∣ I} ≤ q.divisors.card^(n*n) := by
  classical
  let R : Ideal (𝓞 K) := Ideal.span {(q:𝓞 K)}
  have hR : R ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hd : Module.finrank ℚ K = n := E.toLinearEquiv.finrank_eq.symm.trans (MaynardPureNorm.radical_finrank hn θ)
  have hdiv (I) (hI : I∈S) : I ∣ R := by
    have h := index_contains hn hm E hm0 I
    rw [hS I hI] at h
    exact h
  let : Finite {J : Ideal (𝓞 K) // J ∣ R} := ideal_divisors_finite K R hR
  have hc : Nat.card {J : Ideal (𝓞 K) // J ∣ R} ≤ q.divisors.card^(n*n) := by
    apply (ideal_divisors_bound K R hR).trans
    rw [show R = Ideal.span {(q:𝓞 K)} from rfl,Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank,hd,
      pow_mul]
    exact Nat.pow_le_pow_left (divisors_power q n) _
  constructor
  · let code := fun I : ↥S => (⟨I.val,hdiv _ I.property⟩ : {J : Ideal (𝓞 K) // J ∣ R})
    have hi : Function.Injective code := by
      intro x y he
      exact Subtype.ext (congrArg (fun I : {J : Ideal (𝓞 K) // J ∣ R} => I.val) he)
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
      (Nat.card_le_card_of_injective code hi).trans hc
  · intro I hI
    let code := fun J : {J : Ideal (𝓞 K) // J ∣ I} =>
      (⟨J.val,J.property.trans (hdiv _ hI)⟩ : {J : Ideal (𝓞 K) // J ∣ R})
    have hi : Function.Injective code := by
      intro x y he
      exact Subtype.ext (congrArg (fun I : {J : Ideal (𝓞 K) // J ∣ R} => I.val) he)
    exact (Nat.card_le_card_of_injective code hi).trans hc

def momentDegree (n B : ℕ) := 2^(n*n*(B+1))

theorem weighted_index_mass (hm0 : 0 < m) (B : ℕ) (N : ℕ) (hN : 1 ≤ N)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ I ∈ S, I ≠ ⊥ ∧ I.absNorm ≤ N) :
    (∑ I ∈ S, idealWeight B I / (idx hn hm E I:ℝ)) ≤ (1+Real.log N)^(momentDegree n B) := by
  let q := idx hn hm E
  have hmap (I) (hI : I ∈ S) : q I ∈ Icc 1 N := by
    obtain ⟨h0,hb⟩ := hS I hI
    have hp := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h0)
    exact mem_Icc.mpr ⟨coefficient_index_pos hn hm E h0,
      (Nat.le_of_dvd hp (coefficient_index_dvd_norm hn hm E I)).trans hb⟩
  rw [←sum_fiberwise_of_maps_to hmap]
  apply le_trans _ (CaiExceptionalModuli.sum_divisors_pow_div_le (n*n*(B+1)) N hN)
  apply sum_le_sum
  intro r hr
  let T := S.filter fun I => q I = r
  obtain ⟨hcard,hw⟩ := index_divisor_count hn hm E hm0 r (mem_Icc.mp hr).1 T
    (fun I hI => (mem_filter.mp hI).2)
  let M := (r.divisors.card:ℝ)^(n*n)
  have hM : 0 ≤ M := by unfold M; positivity
  calc
    _ ≤ ∑ _I ∈ T, M^B / (r:ℝ) := by
      apply sum_le_sum
      intro I hI
      rw [show idx hn hm E I = r from (mem_filter.mp hI).2]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by unfold M; exact_mod_cast hw I hI : _ ≤ M) _
    _ = (T.card:ℝ) * (M^B/r) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ M * (M^B/r) := mul_le_mul_of_nonneg_right (by unfold M; exact_mod_cast hcard : _ ≤ M) (by positivity)
    _ = _ := by rw [← mul_div_assoc,←pow_succ',pow_mul]

include hn hm in
private theorem euler_le (hm0 : 0 < m) (z : ℕ) :
    euler (density n m θ) z ≤ 1 := by
  have h (p) (hp : p ∈ Nat.primesLE z) :
      0 ≤ density n m θ p ∧ density n m θ p ≤ 1 :=
    ⟨(primeDensity_bounds (θ:=θ) hn hm0 hm (Nat.prime_of_mem_primesLE hp)).1.le,
      (primeDensity_bounds (θ:=θ) hn hm0 hm (Nat.prime_of_mem_primesLE hp)).2.le⟩
  exact prod_le_one₀ (fun p hp => sub_nonneg.mpr (h p hp).2)
    (fun p hp => sub_le_self _ (h p hp).1)

theorem weighted_main_bound (hm0 : 0 < m) (hσ : 0 < σ) (B : ℕ)
    (hH : 1 ≤ H) (z : ℕ) (S : Finset (Ideal (𝓞 K)))
    (hS : S ⊆ levelIdeals K m σ H (primorial z)) :
    (∑ I ∈ S, idealWeight B I * mainTerm hn hm E H z I) ≤
      (H:ℝ)^m * (1+(m:ℝ)*Real.log H)^(momentDegree n B) := by
  have hx : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hnorm (I) (hI : I ∈ S) : I ≠ ⊥ ∧ I.absNorm ≤ H^m := by
    obtain ⟨h0,_,hN⟩ := (mem_levelIdeals K).mp (hS hI)
    refine ⟨h0,?_⟩
    have hh := hN.trans (Real.rpow_le_rpow_of_exponent_le hx (sub_le_self (m:ℝ) hσ.le))
    rw [Real.rpow_natCast] at hh
    exact_mod_cast hh
  have hmass := weighted_index_mass hn hm E hm0 B (H^m) (Nat.one_le_pow _ _ hH) S hnorm
  rw [Nat.cast_pow,Real.log_pow] at hmass
  apply le_trans _ (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ (H:ℝ)^m))
  rw [mul_sum]
  apply sum_le_sum
  intro I _
  have hv : 0 ≤ idealWeight B I * base hn hm E H I := by unfold idealWeight base; positivity
  rw [mainTerm,← mul_assoc]
  apply (mul_le_of_le_one_right hv (euler_le (θ:=θ) hn hm hm0 z)).trans_eq
  unfold base idx
  ring


private theorem log_tendsto : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem order_tendsto (hC : 0 < C) : Tendsto (order C) atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((Real.tendsto_log_atTop.comp log_tendsto).const_mul_atTop hC)

theorem order_div_log (hC : 0 < C) :
    Tendsto (fun H : ℕ => (order C H:ℝ) / Real.log H) atTop (𝓝 0) := by
  have ht : Tendsto (fun H : ℕ => Real.log (Real.log H) / Real.log H) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_tendsto
  have hb := (ht.const_mul C).add (log_tendsto.const_div_atTop 1)
  rw [mul_zero,add_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · filter_upwards [log_tendsto.eventually_ge_atTop 0] with H h
    exact div_nonneg (Nat.cast_nonneg _) h
  filter_upwards [log_tendsto.eventually_ge_atTop 1] with H h
  change (order C H:ℝ) / Real.log H ≤ C * (Real.log (Real.log H) / Real.log H) + 1 / Real.log H
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right
    (Nat.ceil_lt_add_one (mul_nonneg hC.le (Real.log_nonneg h))).le (zero_le_one.trans h)

theorem cutoff_tendsto (hκ : 0 < κ) (hC : 0 < C) : Tendsto (cutoff κ C) atTop atTop := by
  apply tendsto_nat_floor_atTop.comp
    (f := fun H : ℕ => (H:ℝ)^(κ/(order C H:ℝ)))
  apply tendsto_atTop.mpr
  intro N
  let D := max 1 (Real.log N)
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [(order_div_log hC).eventually_le_const (show 0 < κ/D by positivity),
    (order_tendsto hC).eventually_gt_atTop 0, log_tendsto.eventually_gt_atTop 0,
    eventually_gt_atTop 0] with H hr hu hlog hH
  have hu' : 0 < (order C H:ℝ) := by exact_mod_cast hu
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  have hde : D ≤ Real.log H * (κ/(order C H:ℝ)) := by
    rw [← mul_div_assoc,le_div_iff₀ hu',mul_comm,mul_comm (Real.log H)]
    exact (div_le_div_iff₀ hlog hD).mp hr
  rw [Real.rpow_def_of_pos hH']
  by_cases hN : 0 < N
  · exact (Real.exp_log hN).symm.le.trans
      (Real.exp_le_exp.mpr ((le_max_right _ _).trans hde))
  · exact (le_of_not_gt hN).trans (Real.exp_pos _).le



def threshold (L : ℝ) (d : ℕ) : ℝ := (L + 2*(d:ℝ) + 1) / Real.log 2

theorem threshold_pos {L : ℝ} (hL : 0 < L) (d : ℕ) : 0 < threshold L d := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold threshold
  positivity

theorem brun_factor {L : ℝ} {d : ℕ} (hC : threshold L d ≤ C)
    (hx : 40 ≤ Real.log H) (hmx : (m:ℝ)+1 ≤ Real.log H) :
    20 * (1/2:ℝ)^(order C H) * (1+(m:ℝ)*Real.log H)^d ≤ (1/2:ℝ)/(Real.log H)^L := by
  let x := Real.log H
  let P := L + 2*(d:ℝ) + 1
  have hx0 : 0 < x := by unfold x; linarith
  have hx1 : 1 ≤ x := by unfold x; linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCP : P ≤ C * Real.log 2 := (div_le_iff₀ hlog).mp hC
  have hhalf : (1/2:ℝ)^(order C H) ≤ (x^P)⁻¹ := by
    rw [one_div,inv_pow]
    apply inv_anti₀ (by positivity)
    have he : (2:ℝ)^(order C H) = Real.exp ((order C H:ℝ)*Real.log 2) := by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
    rw [he,Real.rpow_def_of_pos hx0,Real.exp_le_exp]
    calc
      _ ≤ Real.log x * (C * Real.log 2) :=
        mul_le_mul_of_nonneg_left hCP (Real.log_nonneg hx1)
      _ = C * Real.log x * Real.log 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hlog.le
  have hs : 1+(m:ℝ)*x ≤ x^2 := by
    change (m:ℝ)+1 ≤ x at hmx
    nlinarith [mul_le_mul_of_nonneg_right hmx hx0.le]
  have he : x^P = x^L * (x^2)^d * x := by
    unfold P
    rw [Real.rpow_add hx0,Real.rpow_one,Real.rpow_add hx0,Real.rpow_mul_natCast hx0.le]
    norm_num
  calc
    _ ≤ 20 * (x^P)⁻¹ * (x^2)^d :=
      mul_le_mul (mul_le_mul_of_nonneg_left hhalf (by norm_num))
        (pow_le_pow_left₀ (by positivity) hs d) (by positivity) (by positivity)
    _ = (20/x)/x^L := by rw [he]; field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [div_le_iff₀ hx0]
      unfold x
      linarith

private theorem power_error {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) (m : ℕ) (L : ℝ) :
    ∀ᶠ H : ℕ in atTop, D*(H:ℝ)^((m:ℝ)-δ) ≤ (1/2:ℝ)*((H:ℝ)^m/(Real.log H)^L) := by
  have ht := (isLittleO_log_rpow_rpow_atTop L hδ).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_le_const (show 0 < 1/(2*D) by positivity),
    log_tendsto.eventually_gt_atTop 0,eventually_gt_atTop 0] with H h hlog hH
  have hx : 0 < (H:ℝ) := by exact_mod_cast hH
  change (Real.log H)^L / (H:ℝ)^δ ≤ 1/(2*D) at h
  rw [Real.rpow_sub hx,Real.rpow_natCast]
  calc
    _ = (H:ℝ)^m / (Real.log H)^L * (D * ((Real.log H)^L / (H:ℝ)^δ)) := by field_simp
    _ ≤ (H:ℝ)^m / (Real.log H)^L * (D * (1/(2*D))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hD.le) (by positivity)
    _ = _ := by field_simp


theorem weighted_box_log_saving (hm2 : 2 ≤ m) (σ : ℝ) (hσ : 0 < σ) (hσm : σ < m)
    (B : ℕ) (L : ℝ) (hL : 0 < L) :
    ∃ κ₀ C₀ : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop, ∀ (b : Fin m → ℤ) (S : Finset (Ideal (𝓞 K))),
        S ⊆ levelIdeals K m σ H (primorial (cutoff κ C H)) →
        (∑ I ∈ S, idealWeight B I *
          |((W (rootInteger hn E) b H (cutoff κ C H) I).card:ℝ) -
            mainTerm hn hm E H (cutoff κ C H) I|) ≤ (H:ℝ)^m/(Real.log H)^L := by
  obtain ⟨A,z₀,D,hA,hD,hbrun⟩ := weighted_box_presieve hn hm E hm2 σ hσ hσm B
  have hm0 : 0 < m := by omega
  let ρ := σ/(16*(m:ℝ)*(m+1))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hδ : 0 < σ/(16*(m:ℝ)) := by positivity
  let d := momentDegree n B
  refine ⟨ρ/A,threshold L d,by positivity,threshold_pos hL d,fun κ C hκ hκ₀ hC₀ => ?_⟩
  have hC := (threshold_pos hL d).trans_le hC₀
  filter_upwards [(order_tendsto hC).eventually_ge_atTop 3,
    (cutoff_tendsto hκ hC).eventually_ge_atTop z₀, eventually_ge_atTop 1,
    log_tendsto.eventually_ge_atTop 40,log_tendsto.eventually_ge_atTop ((m:ℝ)+1),
    power_error hD hδ m L] with H hu hz hH hlog hmH hpow
  intro b S hS
  have hu' : 0 < (order C H:ℝ) := by exact_mod_cast (by omega : 0 < order C H)
  have hsupp : cutoff κ C H ^ (A*order C H) ≤ ⌊(H:ℝ)^ρ⌋₊ := by
    apply power_support hH
    rw [Nat.cast_mul]
    calc
      _ = κ * A := by field_simp
      _ ≤ ρ := (le_div_iff₀ (by positivity : 0 < (A:ℝ))).mp hκ₀
  apply (hbrun _ hu _ hz ρ le_rfl H hH hsupp b S hS).trans
  have hmB := weighted_main_bound hn hm E hm0 hσ B hH (cutoff κ C H) S hS
  calc
    _ ≤ 20*(1/2:ℝ)^(order C H) * ((H:ℝ)^m * (1+(m:ℝ)*Real.log H)^d) +
          (1/2:ℝ)*((H:ℝ)^m/(Real.log H)^L) :=
      by exact add_le_add (mul_le_mul_of_nonneg_left hmB (by positivity)) hpow
    _ = 20*(1/2:ℝ)^(order C H) * (1+(m:ℝ)*Real.log H)^d * (H:ℝ)^m +
          (1/2:ℝ)*((H:ℝ)^m/(Real.log H)^L) := by ring
    _ ≤ (1/2:ℝ)/(Real.log H)^L * (H:ℝ)^m + (1/2:ℝ)*((H:ℝ)^m/(Real.log H)^L) :=
      by exact add_le_add (mul_le_mul_of_nonneg_right (brun_factor hC₀ hlog hmH) (by positivity)) le_rfl
    _ = _ := by ring

theorem box_log_saving (hm2 : 2 ≤ m) (σ : ℝ) (hσ : 0 < σ) (hσm : σ < m)
    (L : ℝ) (hL : 0 < L) :
    ∃ κ₀ C₀ : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop, ∀ (b : Fin m → ℤ) (S : Finset (Ideal (𝓞 K))),
        S ⊆ levelIdeals K m σ H (primorial (cutoff κ C H)) →
        (∑ I ∈ S, |((W (rootInteger hn E) b H (cutoff κ C H) I).card:ℝ) -
          mainTerm hn hm E H (cutoff κ C H) I|) ≤ (H:ℝ)^m/(Real.log H)^L := by
  simpa only [idealWeight,pow_zero,one_mul] using
    weighted_box_log_saving hn hm E hm2 σ hσ hσm 0 L hL

end

end MaynardQuantitativeBrun

namespace MaynardQuantitativeBrun

open NumberField CMGold Filter Finset MaynardTruncated MaynardIdealSifting MaynardIdealPreSieve
open MaynardPrimeUpper MaynardBoxPreSieve
open scoped Classical

noncomputable section

variable (K : Type) [Field K] [NumberField K]

theorem idealProduct_le_one (z : ℕ) : idealProduct K z ≤ 1 :=
  prod_le_one₀ (fun _ hp => (ideal_factor_bounds K (Nat.mem_primesLE.mp hp).2).1.le)
    (fun _ hp => (ideal_factor_bounds K (Nat.mem_primesLE.mp hp).2).2)

private theorem window_zero (Y : ℝ) : MaynardComparison.window K 0 0 Y 1 = idealBall K ⌊Y⌋₊ := by
  have hzero : idealBall K 0 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro I hI
    obtain ⟨hI,h⟩ := mem_idealBall.mp hI
    exact hI (Ideal.absNorm_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h))
  simp only [MaynardComparison.window,pow_zero,mul_one,Nat.floor_zero,hzero,sdiff_empty]

theorem ideal_ball_presieve :
    ∃ A z₀ : ℕ, ∃ D E : ℝ, 0 < A ∧ 0 < D ∧ 0 < E ∧
      ∀ u : ℕ, 3 ≤ u → ∀ z : ℕ, z₀ ≤ z → ∀ T : ℕ, 1 ≤ T → z^(A*u) ≤ T →
      ∀ Y : ℝ, 1 ≤ Y →
        |(((idealBall K ⌊Y⌋₊).filter (fun I => (primorial z).Coprime I.absNorm)).card : ℝ) -
          dedekindZeta_residue K * Y * idealProduct K z| ≤
        20*(1/2:ℝ)^u * (D*Y) +
          E*(T:ℝ)^(Module.finrank ℚ K+1)*Y^(1-saving K) := by
  obtain ⟨A,z₀,C,hA,hC,hs⟩ := window_presieve K
  obtain ⟨B,hB,hcount⟩ := ball_count_real K
  have hr := dedekindZeta_residue_pos K
  refine ⟨A,z₀,dedekindZeta_residue K+B,C+B,hA,by positivity,by positivity,
    fun u hu z hz T hT hbudget Y hY => ?_⟩
  have hy := zero_le_one.trans hY
  have hrow := hs u hu z hz T hbudget 0 0 Y le_rfl hy 1 1
    (show (1:Ideal (𝓞 K)) ≠ ⊥ from one_ne_zero) (by simp)
  simp only [window_zero,MaynardIdealPreSieve.mainTerm,preSift,one_dvd,and_true,map_one,
    Nat.cast_one,div_one,pow_zero,mul_one] at hrow
  let M := ((idealBall K ⌊Y⌋₊).card:ℝ) * idealProduct K z
  have hm : M ≤ (dedekindZeta_residue K+B)*Y := by
    apply (mul_le_of_le_one_right (Nat.cast_nonneg _) (idealProduct_le_one K z)).trans
    have h := (abs_le.mp (hcount Y hy)).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_self_of_one_le hY (sub_le_self _ (saving_pos K).le)) hB.le)
    linarith
  have he : |M - dedekindZeta_residue K * Y * idealProduct K z| ≤
      B*(T:ℝ)^(Module.finrank ℚ K+1)*Y^(1-saving K) := by
    unfold M
    rw [← sub_mul,abs_mul,abs_of_pos (idealProduct_pos K z)]
    apply (mul_le_of_le_one_right (abs_nonneg _) (idealProduct_le_one K z)).trans
    apply (hcount Y hy).trans
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hB.le (one_le_pow₀ (by exact_mod_cast hT))) (by positivity)
  apply (abs_sub_le _ M _).trans
  apply (add_le_add hrow he).trans
  calc
    _ = 20*(1/2:ℝ)^u * M + (C+B)*(T:ℝ)^(Module.finrank ℚ K+1)*Y^(1-saving K) :=
      by unfold M idealProduct; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) le_rfl


theorem truncation_term {d H T : ℕ} {Y a ρ δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hH : 1 ≤ (H:ℝ)) (hT : (T:ℝ) ≤ (H:ℝ)^ρ) (hY : (H:ℝ)^a ≤ Y)
    (hρ : ρ*(d:ℝ) = a*δ/2) :
    (T:ℝ)^d*Y^(1-δ) ≤ Y/(H:ℝ)^(a*δ/2) := by
  have hx := zero_lt_one.trans_le hH
  have hY' := (Real.one_le_rpow hH ha.le).trans hY
  have hy := zero_lt_one.trans_le hY'
  have h₂ : (H:ℝ)^(a*δ/2) * (H:ℝ)^(a*δ/2) ≤ Y^δ := by
    rw [← Real.rpow_add hx,add_halves,Real.rpow_mul hx.le]
    exact Real.rpow_le_rpow (by positivity) hY hδ.le
  have ht : (T:ℝ)^d ≤ (H:ℝ)^(a*δ/2) := by
    rw [← hρ,Real.rpow_mul_natCast hx.le]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hT d
  rw [Real.rpow_sub hy,Real.rpow_one]
  calc
    _ ≤ (H:ℝ)^(a*δ/2) * (Y/((H:ℝ)^(a*δ/2)*(H:ℝ)^(a*δ/2))) :=
      mul_le_mul ht (div_le_div_of_nonneg_left hy.le (by positivity) h₂) (by positivity) (by positivity)
    _ = _ := by field_simp

theorem error_ratio {E δ : ℝ} (hE : 0 < E) (hδ : 0 < δ) (L : ℝ) :
    ∀ᶠ H : ℕ in atTop, E/(H:ℝ)^δ ≤ (1/2:ℝ)/(Real.log H)^L := by
  have ht := (isLittleO_log_rpow_rpow_atTop L hδ).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_le_const (show 0 < 1/(2*E) by positivity),
    hl.eventually_gt_atTop 0,eventually_gt_atTop 0] with H h hlog hH
  have hx : 0 < (H:ℝ) := by exact_mod_cast hH
  change (Real.log H)^L / (H:ℝ)^δ ≤ 1/(2*E) at h
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h ⊢
  nlinarith only [h]


theorem ideal_ball_log_saving (a : ℝ) (ha : 0 < a) (L : ℝ) (hL : 0 < L) :
    ∃ κ₀ C₀ : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop, ∀ Y : ℝ, (H:ℝ)^a ≤ Y →
        |(((idealBall K ⌊Y⌋₊).filter (fun I => (primorial (cutoff κ C H)).Coprime I.absNorm)).card : ℝ) -
          dedekindZeta_residue K * Y * idealProduct K (cutoff κ C H)| ≤ Y/(Real.log H)^L := by
  obtain ⟨A,z₀,D,E,hA,hD,hE,hbrun⟩ := ideal_ball_presieve K
  let d := Module.finrank ℚ K + 1
  have hd : 0 < (d:ℝ) := by unfold d; positivity
  have hs := saving_pos K
  let ρ := a * saving K / 2 / d
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρd : ρ*(d:ℝ) = a * saving K / 2 := div_mul_cancel₀ _ hd.ne'
  refine ⟨ρ/A,threshold L 1,by positivity,threshold_pos hL 1,fun κ C hκ hκ₀ hC₀ => ?_⟩
  have hC := (threshold_pos hL 1).trans_le hC₀
  have hl : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(order_tendsto hC).eventually_ge_atTop 3,
    (cutoff_tendsto hκ hC).eventually_ge_atTop z₀,eventually_ge_atTop 1,
    hl.eventually_ge_atTop 40,hl.eventually_ge_atTop D,
    error_ratio hE (show 0 < a * saving K / 2 by positivity) L] with H hu hz hH hlog hDlog herr
  intro Y hY
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hY' := (Real.one_le_rpow hH' ha.le).trans hY
  have hy := zero_lt_one.trans_le hY'
  let T := ⌊(H:ℝ)^ρ⌋₊
  have hT : 1 ≤ T := Nat.floor_pos.mpr (Real.one_le_rpow hH' hρ.le)
  have hu' : 0 < (order C H:ℝ) := by exact_mod_cast (by omega : 0 < order C H)
  have hsupp : cutoff κ C H ^ (A*order C H) ≤ T := by
    apply power_support hH
    rw [Nat.cast_mul]
    calc
      _ = κ * A := by field_simp
      _ ≤ ρ := (le_div_iff₀ (by positivity : 0 < (A:ℝ))).mp hκ₀
  have hmain : 20*(1/2:ℝ)^(order C H) * D ≤ (1/2:ℝ)/(Real.log H)^L := by
    apply le_trans _ (brun_factor (m:=1) hC₀ hlog (by norm_num; linarith))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pow_one,Nat.cast_one,one_mul]
    linarith
  have hrem : E*(T:ℝ)^d * Y^(1-saving K) ≤ (1/2:ℝ)/(Real.log H)^L * Y := by
    rw [mul_assoc]
    calc
      _ ≤ E*(Y/(H:ℝ)^(a*saving K/2)) := mul_le_mul_of_nonneg_left
        (truncation_term ha hs hH' (Nat.floor_le (by positivity)) hY hρd) hE.le
      _ = E/(H:ℝ)^(a*saving K/2)*Y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right herr hy.le
  apply (hbrun _ hu _ hz T hT hsupp Y hY').trans
  rw [← mul_assoc]
  apply (add_le_add (mul_le_mul_of_nonneg_right hmain hy.le) hrem).trans_eq
  ring

end

end MaynardQuantitativeBrun

namespace MaynardTruncated

open NumberField Finset Filter MaynardCoefficientMinima MaynardMaximal
open MaynardProductLattice MaynardPrimeLattice MaynardIdealDivisors MaynardEdgeMass
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n m θ p H : ℕ} {τ b : ℝ}

private theorem primary_square (hp : p.Prime) {J : Ideal (𝓞 K)} (hsq : p^2 ∣ J.absNorm) :
    ∃ D : Ideal (𝓞 K), D ∣ J ∧ ∃ e : ℕ, 2 ≤ e ∧ D.absNorm = p^e := by
  obtain ⟨P,hP,ho,A,rfl⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp J
    ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq)
  let _ : P.LiesOver (Ideal.span {(p:ℤ)}) := ⟨ho.symm⟩
  have he := (Ideal.pow_inertiaDeg p P).symm
  by_cases h2 : 2 ≤ P.inertiaDeg ℤ
  · exact ⟨P,dvd_mul_right ..,_,h2,he⟩
  have hf : P.inertiaDeg ℤ = 1 := by have := P.inertiaDeg_pos ℤ; omega
  rw [hf,pow_one] at he
  rw [map_mul,he,sq] at hsq
  obtain ⟨Q,hQ,hoQ,hdiv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp A
    (Nat.dvd_of_mul_dvd_mul_left hp.pos hsq)
  let _ : Q.LiesOver (Ideal.span {(p:ℤ)}) := ⟨hoQ.symm⟩
  refine ⟨P*Q,mul_dvd_mul_left P hdiv,Q.inertiaDeg ℤ + 1,by have := Q.inertiaDeg_pos ℤ; omega,?_⟩
  rw [map_mul,he,pow_succ',Ideal.pow_inertiaDeg p Q]

section Local

variable (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)

theorem prime_dvd_index {J : Ideal (𝓞 K)} (hm0 : 0 < m) (hp : p.Prime) (hg : ¬p ∣ n*θ)
    (hd : p ∣ J.absNorm) :
    p ∣ (coefficientLattice hn hm E J).toAddSubgroup.index := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,hP,ho,hdiv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp J hd
  let P' : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K) := ⟨P,hP.isPrime,⟨ho.symm⟩⟩
  apply dvd_trans _ (coefficient_index_dvd_of_dvd hn hm E hdiv)
  rw [coefficient_index_away hn hm E hg P']
  exact dvd_pow_self _ (lt_min hm0 (P.inertiaDeg_pos ℤ)).ne'

theorem prime_sq_dvd_index {J : Ideal (𝓞 K)} (hm2 : 2 ≤ m) (hp : p.Prime) (hg : ¬p ∣ n*θ)
    (hJ : J ≠ ⊥) (hsq : p^2 ∣ J.absNorm) :
    p^2 ∣ (coefficientLattice hn hm E J).toAddSubgroup.index := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨D,hdiv,e,he,hN⟩ := primary_square hp hsq
  have hd : D ≠ 0 := ne_zero_of_dvd_ne_zero hJ hdiv
  have hlow := coefficient_index_ge_sq_of_norm hn hm E hm2 hg D hd
    (hN.symm ▸ pow_dvd_pow p he)
  have hhi := coefficient_index_dvd_norm hn hm E D
  rw [hN] at hhi
  obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow hp).mp hhi
  rw [hr] at hlow
  apply dvd_trans _ (coefficient_index_dvd_of_dvd hn hm E hdiv)
  rw [hr]
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.one_lt).mp hlow)

theorem extra_prime_index (hm2 : 2 ≤ m) {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥)
    (hg : ∀ p ∈ J.absNorm.primeFactors, ¬p ∣ n*θ) (hbad : ¬ Squarefree J.absNorm) :
    ∃ p ∈ J.absNorm.primeFactors,
      p * (∏ q ∈ J.absNorm.primeFactors, q) ∣ (coefficientLattice hn hm E J).toAddSubgroup.index := by
  rw [Nat.squarefree_iff_prime_squarefree] at hbad
  push Not at hbad
  obtain ⟨p,hp,hsq⟩ := hbad
  have hp' := Nat.mem_primeFactors.mpr ⟨hp,(dvd_mul_right ..).trans hsq,
    Ideal.absNorm_eq_zero_iff.not.mpr hJ⟩
  refine ⟨p,hp',?_⟩
  rw [←mul_prod_erase J.absNorm.primeFactors (fun q => q) hp',←mul_assoc,←pow_two]
  have hcop : (p^2).Coprime (∏ q ∈ J.absNorm.primeFactors.erase p, q) := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_prod_right_iff]
    intro q hq
    exact (Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2)).mpr
      (mem_erase.mp hq).1.symm
  apply hcop.mul_dvd_of_dvd_of_dvd (prime_sq_dvd_index hn hm E hm2 hp (hg _ hp') hJ (by rwa [sq]))
  apply prod_primes_dvd _ (fun q hq => (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2).prime)
  intro q hq
  have hh := (mem_erase.mp hq).2
  exact prime_dvd_index hn hm E (by omega) (Nat.prime_of_mem_primeFactors hh)
    (hg _ hh) (Nat.mem_primeFactors.mp hh).2.1

end Local

theorem norm_dvd_support_power {N : ℕ} (hN : N ≠ 0) (hH : 1 < (H:ℝ)) (hτ : 0 < τ)
    (hn : (N:ℝ) ≤ (H:ℝ)^b) (hc : (primorial ⌊(H:ℝ)^τ⌋₊).Coprime N) :
    N ∣ (∏ p ∈ N.primeFactors, p)^⌊b/τ⌋₊ := by
  rw [←Finset.prod_pow]
  apply dvd_trans (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hN))
  apply prod_dvd_prod_of_dvd
  intro p hp
  obtain ⟨hp',hdiv,_⟩ := Nat.mem_primeFactors.mp hp
  have hlow : (H:ℝ)^τ < p := by
    rw [← Nat.floor_lt (by positivity)]
    by_contra! hle
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp',hp'.dvd_primorial_iff.mpr hle,hdiv⟩) hc
  have hhigh := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.ordProj_dvd N p)
  apply pow_dvd_pow
  apply Nat.le_floor
  rw [le_div_iff₀ hτ,mul_comm,← Real.rpow_le_rpow_left_iff hH,
    Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  exact (pow_le_pow_left₀ (by positivity) hlow.le _).trans
    ((show (p:ℝ)^N.factorization p ≤ N by exact_mod_cast hhigh).trans hn)

private theorem radical_divisors (R : Finset ℕ) (hp : ∀ p ∈ R, p.Prime) {a : ℕ} (ha : 0 < a) :
    ((∏ p ∈ R,p)^a).divisors.card = (a+1)^R.card := by
  have hsf : Squarefree (∏ p ∈ R, p) := by
    refine squarefree_prod_of_pairwise_isCoprime (fun p hp' q hq hpq => ?_)
      (fun p hp' => (hp p hp').prime.squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp _ hp') (hp _ hq)).mpr hpq)
  rw [Nat.card_divisors (pow_ne_zero _ hsf.ne_zero),Nat.primeFactors_pow _ ha.ne',
    Nat.primeFactors_prod hp,←prod_const]
  apply prod_congr rfl
  intro p hpr
  have hdiv : p ∣ ∏ q ∈ R,q := dvd_prod_of_mem (fun q => q) hpr
  rw [Nat.factorization_pow,Finsupp.smul_apply,Nat.factorization_eq_one_of_squarefree hsf (hp p hpr) hdiv,
    smul_eq_mul,mul_one]

private theorem support_fiber (S : Finset (Ideal (𝓞 K))) (R : Finset ℕ)
    (hp : ∀ p ∈ R, p.Prime) {a : ℕ} (ha : 0 < a)
    (h : ∀ J ∈ S, J.absNorm ∣ (∏ p ∈ R, p)^a) :
    S.card ≤ ((a*Module.finrank ℚ K + 1)^Module.finrank ℚ K)^R.card := by
  let r := ∏ p ∈ R,p
  let L := Ideal.span {((r^a:ℕ):𝓞 K)}
  have hr0 : 0 < r := prod_pos (fun p hpr => (hp p hpr).pos)
  have hL : L ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr
    (Nat.cast_ne_zero.mpr (pow_pos hr0 a).ne')
  let _ := ideal_divisors_finite K L hL
  have hd (J) (hJ : J ∈ S) : J ∣ L :=
    Ideal.dvd_span_singleton.mpr (Ideal.mem_of_dvd J (Nat.cast_dvd_cast (h J hJ)) (Ideal.absNorm_mem J))
  let code : ↥S → {J : Ideal (𝓞 K) // J ∣ L} := fun J => ⟨J.val,hd J.val J.property⟩
  have hi : Function.Injective code := fun _ _ he =>
    Subtype.ext (congrArg (fun J : {J : Ideal (𝓞 K) // J ∣ L} => J.val) he)
  rw [← Nat.card_eq_finsetCard]
  apply (Nat.card_le_card_of_injective code hi).trans
  apply (ideal_divisors_bound K L hL).trans_eq
  rw [show L.absNorm=(r^a)^Module.finrank ℚ K by
    rw [show L = Ideal.span {((r^a:ℕ):𝓞 K)} from rfl,Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank],
    ←pow_mul,radical_divisors R hp (Nat.mul_pos ha Module.finrank_pos),←pow_mul,←pow_mul,mul_comm R.card]

private theorem support_sum (S : Finset (Ideal (𝓞 K))) (T : Finset ℕ)
    (hp : ∀ p ∈ T, p.Prime) {a : ℕ} (ha : 0 < a) {Y : ℝ} (hY : 0 < Y)
    (hsub : ∀ J ∈ S, J.absNorm.primeFactors ⊆ T)
    (hdiv : ∀ J ∈ S, J.absNorm ∣ (∏ p ∈ J.absNorm.primeFactors, p)^a)
    (w : Ideal (𝓞 K) → ℝ)
    (hw : ∀ J ∈ S, w J ≤ 1/(Y*∏ p ∈ J.absNorm.primeFactors,(p:ℝ))) :
    (∑ J ∈ S,w J) ≤ (1/Y) *
      ∏ p ∈ T, (1+(((a*Module.finrank ℚ K+1)^Module.finrank ℚ K:ℕ):ℝ)/p) := by
  let M := (a*Module.finrank ℚ K+1)^Module.finrank ℚ K
  let f := fun J : Ideal (𝓞 K) => J.absNorm.primeFactors
  have hmap : ∀ J ∈ S, f J ∈ T.powerset := fun J hj => mem_powerset.mpr (hsub J hj)
  rw [←sum_fiberwise_of_maps_to hmap w,prod_one_add,mul_sum]
  apply sum_le_sum
  intro R hR
  let A := S.filter (fun J => f J = R)
  have hprime (p) (hpr : p ∈ R) := hp p ((mem_powerset.mp hR) hpr)
  have hbound : (A.card:ℝ) ≤ (M:ℝ)^R.card := by
    have h : A.card ≤ M^R.card := by
      apply support_fiber A R hprime ha
      intro J hJ
      obtain ⟨hj,he⟩ := mem_filter.mp hJ
      change J.absNorm.primeFactors = R at he
      rw [←he]
      exact hdiv J hj
    exact_mod_cast h
  have hpos : 0 < ∏ p ∈ R,(p:ℝ) := prod_pos (fun p h => Nat.cast_pos.mpr (hprime p h).pos)
  calc
    _ ≤ ∑ _J ∈ A, (1:ℝ)/(Y*∏ p ∈ R,(p:ℝ)) := by
      apply sum_le_sum
      intro J hJ
      obtain ⟨hj,he⟩ := mem_filter.mp hJ
      rw [←he]
      exact hw J hj
    _ ≤ (M:ℝ)^R.card * (1/(Y*∏ p ∈ R,(p:ℝ))) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = _ := by
      rw [prod_div_distrib,prod_const]
      simp only [M,div_eq_mul_inv,mul_inv]
      ring

section Estimate

variable (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)

private theorem pointwise_error (hm2 : 2 ≤ m) {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥)
    {Y : ℝ} (hY : 0 < Y) (h : ∀ p ∈ J.absNorm.primeFactors, ¬p ∣ n*θ ∧ Y ≤ p) :
    |1 / ((coefficientLattice hn hm E J).toAddSubgroup.index:ℝ) - 1/(J.absNorm:ℝ)| ≤
      1/(Y*∏ p ∈ J.absNorm.primeFactors,(p:ℝ)) := by
  have hpos : 0 < ∏ p ∈ J.absNorm.primeFactors,(p:ℝ) :=
    prod_pos (fun _ hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos)
  by_cases hs : Squarefree J.absNorm
  · rw [coefficient_index_squarefree hn hm E (by omega) _ hs, sub_self,abs_zero]
    positivity
  obtain ⟨p,hp,hdiv⟩ := extra_prime_index hn hm E hm2 hJ (fun p hp => (h p hp).1) hs
  have hi := coefficient_index_pos hn hm E hJ
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ))
    (coefficient_index_dvd_norm hn hm E J)
  have h0 := one_div_le_one_div_of_le (Nat.cast_pos.mpr hi : 0 < (_:ℝ)) (Nat.cast_le.mpr hle)
  rw [abs_of_nonneg (sub_nonneg.mpr h0)]
  apply (sub_le_self _ (by positivity)).trans
  apply one_div_le_one_div_of_le (mul_pos hY hpos)
  apply (mul_le_mul_of_nonneg_right (h p hp).2 hpos.le).trans
  rw [←Nat.cast_prod,←Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_of_dvd hi hdiv)

theorem rough_moduli_mass_error (hm2 : 2 ≤ m) (hθ : 0 < θ) (hτ : 0 < τ) (hb : τ ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, ∀ S : Finset (Ideal (𝓞 K)),
      (∀ D ∈ S, D ≠ ⊥ ∧ (primorial ⌊(H:ℝ)^τ⌋₊).Coprime D.absNorm ∧ (D.absNorm:ℝ) ≤ (H:ℝ)^b) →
      (∑ D ∈ S,
        |1 / ((coefficientLattice hn hm E D).toAddSubgroup.index:ℝ) - 1/(D.absNorm:ℝ)|) ≤
          C * (H:ℝ)^(-τ) := by
  let a := ⌊b/τ⌋₊
  have ha : 0 < a := Nat.le_floor (by simpa using (one_le_div hτ).mpr hb)
  let M := (a*Module.finrank ℚ K+1)^Module.finrank ℚ K
  let C := Real.exp (M*(Real.log ((b+1)/τ) + 1))
  have hb' : τ < b+1 := by linarith
  have ht : Tendsto (fun H : ℕ => (H:ℝ)^τ) atTop atTop :=
    (tendsto_rpow_atTop hτ).comp tendsto_natCast_atTop_atTop
  have hmass := (ordinary_band_limit hτ hb').eventually_le_const
    (show Real.log ((b+1)/τ) < Real.log ((b+1)/τ) + 1 by linarith)
  refine ⟨C,Real.exp_pos _,?_⟩
  filter_upwards [hmass,ht.eventually_ge_atTop ((n*θ:ℕ):ℝ),eventually_gt_atTop (1:ℕ)]
    with H hsum hlarge hH
  intro S hS
  let T := ordinaryBand τ (b+1) H
  have hHr : 1 < (H:ℝ) := by exact_mod_cast hH
  have hY := Real.rpow_pos_of_pos (zero_lt_one.trans hHr) τ
  have hp (p) (h : p ∈ T) : p.Prime := (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2
  have hsub (J) (hj : J ∈ S) : J.absNorm.primeFactors ⊆ T := by
    intro p hpJ
    obtain ⟨hp0,hdiv,hnz⟩ := Nat.mem_primeFactors.mp hpJ
    obtain ⟨_,hc,hbound⟩ := hS J hj
    apply (mem_ordinaryBand hp0).mpr
    constructor
    · rw [←Nat.floor_lt hY.le]
      by_contra! h
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp0,hp0.dvd_primorial_iff.mpr h,hdiv⟩) hc
    · exact (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hdiv)).trans
        (hbound.trans (Real.rpow_le_rpow_of_exponent_le hHr.le (by linarith)))
  have hdiv (J) (hj : J ∈ S) : J.absNorm ∣ (∏ p ∈ J.absNorm.primeFactors,p)^a :=
    norm_dvd_support_power (Ideal.absNorm_eq_zero_iff.not.mpr (hS J hj).1)
      hHr hτ (hS J hj).2.2 (hS J hj).2.1
  have hprod : (∏ p ∈ T,(1+(M:ℝ)/p)) ≤ C := by
    apply le_trans _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg M)))
    rw [mul_sum, Real.exp_sum]
    refine prod_le_prod₀ (fun _ _ => by positivity) (fun p _ => ?_)
    rw [mul_one_div,add_comm]
    exact Real.add_one_le_exp _
  refine (support_sum S T hp ha hY hsub hdiv _ ?_).trans ?_
  · intro J hJ
    apply pointwise_error hn hm E hm2 (hS J hJ).1 hY
    intro p hpJ
    have hlow := ((mem_ordinaryBand (hp p (hsub J hJ hpJ))).mp (hsub J hJ hpJ)).1
    refine ⟨fun h => ?_,hlow.le⟩
    exact (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos hn hθ) h)).not_gt
      (hlarge.trans_lt hlow)
  · refine (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 1/(H:ℝ)^τ)).trans_eq ?_
    rw [Real.rpow_neg (Nat.cast_nonneg _),one_div,mul_comm]

end Estimate

end
end MaynardTruncated

namespace MaynardQuantitativeBrun

open NumberField Filter Finset MaynardTruncated MaynardFrozenSeries MaynardPrimeUpper
open MaynardFrozenLocal MaynardSelbergUpper MaynardSquarefree MaynardBrunSandwich
open MaynardPrimeSupport MaynardMaximal MaynardSingular MaynardLocalDensity MaynardIdealMertens
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {n m θ : ℕ} {κ C τ : ℝ}

private theorem density_difference (hn : 2 ≤ n) (hm2 : 2 ≤ m) (hm : m ≤ n)
    {p : ℕ} (hp : p.Prime) :
    |gridDensity n θ m p - gridDensity n θ n p| ≤ 2*((n:ℝ)+(n:ℝ)^2)/(p:ℝ)^2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f := MaynardPureNorm.purePolynomial n (θ : ZMod p)
  have hn' : 0 < n := by omega
  have hf : f.Monic := Polynomial.monic_X_pow_sub_C _ hn'.ne'
  have hdeg : f.natDegree = n := Polynomial.natDegree_X_pow_sub_C _
  have h₁ := normalized_density_error p hm2 f hf
  have h₂ := normalized_density_error p hn f hf
  rw [hdeg, ← grid_bad_count p hn' hm] at h₁
  rw [hdeg, ← grid_bad_count p hn' le_rfl] at h₂
  refine (abs_sub_le _ (((distinctRoots f).card:ℝ)/(p:ℝ)) _).trans ?_
  exact (add_le_add h₁ ((abs_sub_comm _ _).trans_le h₂)).trans_eq (by ring)

private theorem factor_error (hn : 2 ≤ n) (hm2 : 2 ≤ m) (hm : m ≤ n)
    (hθpos : 0 < θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (E : RationalOrder n θ ≃ₐ[ℚ] K) :
    ∀ᶠ p : ℕ in atTop, |factor K n θ m p - 1| ≤ 4*((n:ℝ)+(n:ℝ)^2)/(p:ℝ)^2 := by
  filter_upwards [eventually_gt_atTop (n*θ), eventually_ge_atTop (2*(2*n+n^2))] with p hpn hp2
  by_cases hp : p.Prime
  · have hn' : 0 < n := by omega
    have hgood : ¬ p ∣ n*θ := fun h => hpn.not_ge (Nat.le_of_dvd (Nat.mul_pos hn' hθpos) h)
    have hpp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hp2' : 2*(2*(n:ℝ)+(n:ℝ)^2) ≤ p := by exact_mod_cast hp2
    have hden : 1/2 ≤ 1 - gridDensity n θ n p := by
      have h1 : gridDensity n θ n p ≤ (2*(n:ℝ)+(n:ℝ)^2)/(p:ℝ) :=
        primeDensity_le_inv hn' hn le_rfl hp
      have h2 : (2*(n:ℝ)+(n:ℝ)^2)/(p:ℝ) ≤ 1/2 :=
        (div_le_iff₀ hpp).mpr (by linarith only [hp2'])
      linarith only [h1,h2]
    have hd : 0 < 1 - gridDensity n θ n p := by linarith only [hden]
    rw [factor, ite_eq_left hp, ← full_factor_away hn' hθ E hp hgood]
    rw [div_sub_one hd.ne', sub_sub_sub_cancel_left, abs_div,abs_of_pos hd, abs_sub_comm]
    apply (div_le_div_of_nonneg_right (density_difference hn hm2 hm hp) hd.le).trans
    exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden).trans_eq (by ring)
  · rw [factor, ite_eq_right hp, sub_self,abs_zero]
    positivity

private theorem telescope {q : ℕ → ℝ} {r M : ℝ} (hM : 0 < M)
    (hq : Tendsto q atTop (𝓝 r))
    (hd : ∀ᶠ n : ℕ in atTop, |q (n+1)-q n| ≤ M / ((n:ℝ)+1)^2) :
    ∃ D : ℝ, 0 < D ∧ ∀ z : ℕ, 1 ≤ z → |q z-r| ≤ D/z := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hd
  obtain ⟨L,hL⟩ := ((Set.finite_Iic N).image (fun m => |q m-r| * (m:ℝ))).bddAbove
  refine ⟨max M L,hM.trans_le (le_max_left ..), fun z hz => ?_⟩
  by_cases hzn : N ≤ z
  · have ht (m : ℕ) (hm : z ≤ m) : |q z-q m| ≤ M/z - M/m := by
      induction m,hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (hz.trans hm)
        have ha : M/((m:ℝ)+1)^2 ≤ M/m-M/((m:ℝ)+1) := by
          calc
            _ ≤ M/((m:ℝ)*((m:ℝ)+1)) :=
              div_le_div_of_nonneg_left hM.le (by positivity) (by nlinarith)
            _ = _ := by field_simp; ring
        have hb := (abs_sub_comm (q m) (q (m+1))).trans_le ((hN m (hzn.trans hm)).trans ha)
        rw [Nat.cast_succ]
        linarith only [ih,hb,abs_sub_le (q z) (q m) (q (m+1))]
    have hf := (hq.const_sub (q z)).abs
    have hg := ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop M).const_sub (M/z)
    rw [sub_zero] at hg
    exact (le_of_tendsto_of_tendsto hf hg ((eventually_ge_atTop z).mono ht)).trans
      (div_le_div_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _))
  · apply (le_div_iff₀ (Nat.cast_pos.mpr hz : (0:ℝ) < z)).mpr
    exact (hL (Set.mem_image_of_mem _ (show z ∈ Set.Iic N from le_of_not_ge hzn))).trans
      (le_max_right ..)

theorem euler_quotient_bound (hn : 2 ≤ n) (hm2 : 2 ≤ m) (hm : m ≤ n)
    (hθpos : 0 < θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (E : RationalOrder n θ ≃ₐ[ℚ] K) :
    ∃ D : ℝ, 0 < D ∧ ∀ z : ℕ, 1 ≤ z →
      |euler (density n m θ) z / idealProduct K z - singularRatio K n θ m| ≤ D/z := by
  let r := singularRatio K n θ m
  let q := fun z => euler (density n m θ) z / idealProduct K z
  have hq : Tendsto q atTop (𝓝 r) := euler_quotient hn hm2 hm hθpos hθ E
  have he (z : ℕ) : q z = ∏ p ∈ range (z+1), factor K n θ m p := by
    unfold q euler idealProduct
    rw [← prod_div_distrib,Nat.primesLE_eq_filter_range,prod_filter]
    rfl
  have hB := hq.abs.eventually_le_const (show |r| < |r| + 1 by linarith)
  have hn' : 0 < n := by omega
  apply telescope (M := (|r|+1)*(4*((n:ℝ)+(n:ℝ)^2))) (by positivity) hq
  filter_upwards [hB,(tendsto_add_atTop_nat 1).eventually
    (factor_error hn hm2 hm hθpos hθ E)] with z hz hf
  rw [he (z+1),prod_range_succ,← he z,← mul_sub_one,abs_mul]
  apply (mul_le_mul hz hf (abs_nonneg _) (by positivity)).trans_eq
  rw [Nat.cast_succ]
  ring

theorem euler_error_bound (hn : 2 ≤ n) (hm2 : 2 ≤ m) (hm : m ≤ n)
    (hθpos : 0 < θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (E : RationalOrder n θ ≃ₐ[ℚ] K) :
    ∃ D : ℝ, 0 < D ∧ ∀ z : ℕ, 1 ≤ z →
      |euler (density n m θ) z - singularRatio K n θ m * idealProduct K z| ≤ D/z := by
  obtain ⟨D,hD,h⟩ := euler_quotient_bound hn hm2 hm hθpos hθ E
  refine ⟨D,hD,fun z hz => ?_⟩
  have hp := idealProduct_pos K z
  have hle : idealProduct K z ≤ 1 := prod_le_one₀
    (fun p h => (ideal_factor_bounds K (Nat.mem_primesLE.mp h).2).1.le)
    (fun p h => (ideal_factor_bounds K (Nat.mem_primesLE.mp h).2).2)
  have he : euler (density n m θ) z - singularRatio K n θ m * idealProduct K z =
      (euler (density n m θ) z / idealProduct K z - singularRatio K n θ m)*idealProduct K z :=
    by rw [sub_mul,div_mul_cancel₀ _ hp.ne']
  rw [he,abs_mul,abs_of_pos hp]
  exact (mul_le_of_le_one_right (abs_nonneg _) hle).trans (h z hz)

theorem cutoff_le_power (hκ : 0 < κ) (hC : 0 < C) (hτ : 0 < τ) :
    ∀ᶠ H : ℕ in atTop, cutoff κ C H ≤ ⌊(H:ℝ)^τ⌋₊ := by
  have hu := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (order_tendsto hC)
  filter_upwards [hu.eventually_ge_atTop (κ/τ), eventually_ge_atTop (1:ℕ)] with H hh hH
  change κ/τ ≤ (order C H:ℝ) at hh
  apply Nat.floor_mono
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH)
  exact (div_le_iff₀ ((div_pos hκ hτ).trans_le hh)).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hτ).mp hh)

theorem cutoff_log_lower (hκ : 0 < κ) (hC : 0 < C) (L D : ℝ) :
    ∀ᶠ H : ℕ in atTop, D*(Real.log H)^L ≤ (cutoff κ C H:ℝ) := by
  let M := max L 0
  let A := (M+1)*(C+1)
  have hM : 0 ≤ M := le_max_right ..
  have hA : 0 < A := by unfold A; positivity
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he := ((isLittleO_log_rpow_rpow_atTop (2:ℝ) zero_lt_one).tendsto_div_nhds_zero.comp ht)
  filter_upwards [he.eventually_le_const (div_pos hκ hA),
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    ht.eventually_ge_atTop (max D 0+1), (order_tendsto hC).eventually_ge_atTop 1,
    eventually_gt_atTop (1:ℕ)] with H hsmall hℓ htD hu hH
  let t := Real.log H
  change 1 ≤ Real.log t at hℓ
  change max D 0+1 ≤ t at htD
  have ht1 : 1 ≤ t := by linarith only [htD,le_max_right D (0:ℝ)]
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hℓ0 : 0 < Real.log t := zero_lt_one.trans_le hℓ
  have hu0 : 0 < (order C H:ℝ) := Nat.cast_pos.mpr hu
  have hH0 : 0 < (H:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hH)
  change (Real.log t)^(2:ℝ)/t^(1:ℝ) ≤ κ/A at hsmall
  rw [Real.rpow_two,Real.rpow_one,div_le_div_iff₀ ht0 hA] at hsmall
  have hub : (order C H:ℝ) ≤ (C+1)*Real.log t := by
    apply (Nat.ceil_lt_add_one (mul_pos hC hℓ0).le).le.trans
    linarith only [hℓ]
  have hexp : t^(M+1) ≤ (H:ℝ)^(κ/(order C H:ℝ)) := by
    rw [Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos hH0, Real.exp_le_exp,
      ← mul_div_assoc, le_div_iff₀ hu0]
    apply (mul_le_mul_of_nonneg_left hub (by positivity : 0 ≤ Real.log t * (M+1))).trans
    change _ ≤ t * κ
    unfold A at hsmall
    linarith only [hsmall]
  have hbase : D*t^L + 1 ≤ (H:ℝ)^(κ/(order C H:ℝ)) := by
    calc
      _ ≤ max D 0 * t^M + t^M := add_le_add
        (mul_le_mul (le_max_left ..) (Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left ..))
          (by positivity) (le_max_right ..)) (Real.one_le_rpow ht1 hM)
      _ = (max D 0+1)*t^M := by ring
      _ ≤ t*t^M := mul_le_mul_of_nonneg_right htD (by positivity)
      _ = t^(M+1) := by rw [Real.rpow_add_one ht0.ne',mul_comm]
      _ ≤ _ := hexp
  exact le_of_add_le_add_right (hbase.trans (Nat.lt_floor_add_one _).le)

theorem euler_cutoff_log_saving (hn : 2 ≤ n) (hm2 : 2 ≤ m) (hm : m ≤ n)
    (hθpos : 0 < θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (E : RationalOrder n θ ≃ₐ[ℚ] K) (hκ : 0 < κ) (hC : 0 < C) (L : ℝ) :
    ∀ᶠ H : ℕ in atTop,
      |euler (density n m θ) (cutoff κ C H) -
        singularRatio K n θ m * idealProduct K (cutoff κ C H)| ≤ (Real.log H)^(-L) := by
  obtain ⟨D,_,h⟩ := euler_error_bound hn hm2 hm hθpos hθ E
  filter_upwards [cutoff_log_lower hκ hC L D,(cutoff_tendsto hκ hC).eventually_ge_atTop 1,
    eventually_gt_atTop (1:ℕ)] with H hl hz hH
  have ht := Real.log_pos (by exact_mod_cast hH : 1 < (H:ℝ))
  apply (h _ hz).trans
  rw [Real.rpow_neg ht.le,← one_div,div_le_div_iff₀ (Nat.cast_pos.mpr hz) (by positivity), one_mul]
  exact hl

end MaynardQuantitativeBrun
