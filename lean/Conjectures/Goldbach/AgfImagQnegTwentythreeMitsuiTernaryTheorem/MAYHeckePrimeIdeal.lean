import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYIdealDesmooth
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYEulerAtOnePlus
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Deriv
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYIdealMertens
import Mathlib
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMHeckeAnalytic

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardIdealAnalytic
open NumberField Filter Finset MaynardIdealDirichlet MaynardIdealMertens
open scoped nonZeroDivisors Asymptotics Topology

variable (K : Type*) [Field K] [NumberField K]

noncomputable def a (n : ℕ) : ℂ := Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}

theorem sum_coeff_norm (N : ℕ) :
    (∑ n ∈ Icc 1 N, ‖a K n‖) = ((boundedIdeals K N).card : ℝ) := by
  classical
  simp only [a, Complex.norm_natCast, ← Nat.cast_sum]
  congr 1
  rw [← Nat.card_eq_finsetCard]
  have hc : Nat.card (boundedIdeals K N) = Nat.card {J : (Ideal (𝓞 K))⁰ // Ideal.absNorm (J : Ideal (𝓞 K)) ≤ N} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivProp
    funext I; exact propext (mem_boundedIdeals K)
  rw [hc]
  symm
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Icc 1 N = Ioc 0 N from Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // I.absNorm = 0} by simp,
    sum_Ioc_add_eq_sum_Icc N.zero_le,
    ← Finset.card_preimage_eq_sum_card_image_eq (fun n _ => Ring.HasFiniteQuotients.finite_absNorm_eq n)]
  simp [Set.coe_eq_subtype]

theorem idealLSeriesSummable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (a K) s := by
  apply LSeriesSummable_of_sum_norm_bigO (r := 1) _ zero_le_one hs
  obtain ⟨D,hD,hb⟩ := bounded_ideals_count_linear K
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨D,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  rw [sum_coeff_norm, Real.rpow_one]
  simpa only [Real.norm_natCast] using hb N hN

theorem ideal_abscissa_lt {s : ℂ} (hs : 1 < s.re) : LSeries.abscissaOfAbsConv (a K) < s.re := by
  obtain ⟨t,ht₁,ht₂⟩ := exists_between hs
  have h := (idealLSeriesSummable K (s := (t:ℂ)) (by simpa using ht₁)).abscissaOfAbsConv_le
  exact h.trans_lt (by exact_mod_cast ht₂)

theorem idealLogSummable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => Complex.log (n:ℂ) * a K n) s :=
  LSeriesSummable_logMul_of_lt_re (ideal_abscissa_lt K hs)

theorem dedekindZeta_deriv {s : ℂ} (hs : 1 < s.re) :
    deriv (NumberField.dedekindZeta K) s = -LSeries (fun n : ℕ => Complex.log (n:ℂ) * a K n) s :=
  LSeries_deriv (ideal_abscissa_lt K hs)

end MaynardIdealAnalytic

namespace MaynardIdealAnalytic

open NumberField Filter Finset MaynardIdealNormConv MaynardIdealVonMangoldt
open scoped Topology

variable (K : Type*) [Field K] [NumberField K]

noncomputable def lambdaCoeff (n : ℕ) : ℂ := normPush K (fun J => (vonMangoldt J : ℂ)) n

theorem lambdaCoeff_convolution {n : ℕ} (hn : n ≠ 0) :
    LSeries.convolution (lambdaCoeff K) (a K) n = Complex.log (n : ℂ) * a K n := by
  classical
  have he := normPush_divisor_sum K (fun J => (vonMangoldt J : ℂ)) (Nat.pos_of_ne_zero hn)
  change (∑ I ∈ normFiber K n, ∑ J ∈ divisors I, (vonMangoldt J : ℂ)) =
    LSeries.convolution (lambdaCoeff K) (a K) n at he
  rw [← he]
  calc
    _ = ∑ _I ∈ normFiber K n, Complex.log (n : ℂ) := by
      apply sum_congr rfl
      intro I hi
      have hN := (mem_normFiber K).mp hi
      have hI : I ≠ ⊥ := fun h => hn (hN.symm.trans (Ideal.absNorm_eq_zero_iff.mpr h))
      rw [← Complex.ofReal_sum, vonMangoldt_divisor_sum hI, hN, Complex.ofReal_log (Nat.cast_nonneg _)]
      rfl
    _ = _ := by simp [a, card_normFiber, mul_comm]

theorem lambdaCoeff_norm_le {n : ℕ} (hn : n ≠ 0) :
    ‖lambdaCoeff K n‖ ≤ ‖Complex.log (n : ℂ) * a K n‖ := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  calc
    _ ≤ ∑ I ∈ normFiber K n, ‖(vonMangoldt I : ℂ)‖ := norm_sum_le ..
    _ ≤ ∑ _I ∈ normFiber K n, Real.log (n : ℝ) := by
      apply sum_le_sum
      intro I hi
      have hN := (mem_normFiber K).mp hi
      have hI : I ≠ ⊥ := fun h => hn (hN.symm.trans (Ideal.absNorm_eq_zero_iff.mpr h))
      rw [Complex.norm_real, Real.norm_of_nonneg (vonMangoldt_nonneg I), ← hN]
      exact vonMangoldt_le_log hI
    _ = _ := by
      have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := (Complex.ofReal_log (Nat.cast_nonneg n)).symm
      rw [hlog, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hn1)]
      simp only [sum_const, nsmul_eq_mul, a, card_normFiber, Complex.norm_natCast, mul_comm]

theorem lambda_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (lambdaCoeff K) s := by
  apply Summable.of_norm_bounded (g := fun n => ‖LSeries.term (fun k => Complex.log (k : ℂ) * a K k) s n‖)
    (summable_norm_iff.mpr (idealLogSummable K hs))
  intro n
  by_cases hn : n = 0
  · subst n; simp
  · exact LSeries.norm_term_le s (lambdaCoeff_norm_le K hn)

theorem negative_deriv_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    -deriv (dedekindZeta K) s = LSeries (lambdaCoeff K) s * dedekindZeta K s := by
  rw [dedekindZeta_deriv K hs, neg_neg]
  change _ = LSeries (lambdaCoeff K) s * LSeries (a K) s
  rw [← LSeries_convolution' (lambda_summable K hs) (idealLSeriesSummable K hs)]
  exact LSeries_congr (fun {_} hn => (lambdaCoeff_convolution K hn).symm) s

private theorem analytic_LSeries_of_summable_right {f : ℕ → ℂ}
    (hf : ∀ s : ℂ, 1 < s.re → LSeriesSummable f s) :
    AnalyticOnNhd ℂ (LSeries f) {z : ℂ | 1 < z.re} := by
  intro z hz
  change 1 < z.re at hz
  obtain ⟨t,ht,htz⟩ := exists_between hz
  have h := (hf (t : ℂ) (by simpa only [Complex.ofReal_re] using ht)).abscissaOfAbsConv_le
  apply LSeries_analyticOnNhd f
  exact h.trans_lt (by exact_mod_cast htz)

private theorem no_finite_order {a b : ℕ∞} (h : a + b + 1 = b) (hb : b ≠ ⊤) : False := by
  cases b using ENat.recTopCoe with
  | top => exact hb rfl
  | coe b =>
    cases a using ENat.recTopCoe with
    | top => simp at h
    | coe a =>
      have hh : a + b + 1 = b := by exact_mod_cast h
      omega

private theorem ode_nonzero {U : Set ℂ} (hu : IsOpen U) (hc : IsPreconnected U) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (hder : ∀ z ∈ U, deriv f z = g z * f z)
    (hpoint : ∃ z ∈ U, f z ≠ 0) {z : ℂ} (hz : z ∈ U) : f z ≠ 0 := by
  obtain ⟨v,hv,hvne⟩ := hpoint
  have hfin : analyticOrderAt f z ≠ ⊤ := by
    intro ht
    exact hvne (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hz (analyticOrderAt_eq_top.mp ht) hv)
  intro hz0
  have hlocal : deriv f =ᶠ[𝓝 z] g * f := by
    filter_upwards [hu.mem_nhds hz] with x hx
    exact hder x hx
  have hd := analyticOrderAt_congr hlocal
  rw [analyticOrderAt_mul (hg z hz) (hf z hz)] at hd
  have hstep : analyticOrderAt (deriv f) z + 1 = analyticOrderAt f z := by
    simpa only [hz0, sub_zero] using (hf z hz).analyticOrderAt_deriv_add_one
  rw [hd] at hstep
  exact no_finite_order hstep hfin

private theorem exists_dedekindZeta_ne_zero : ∃ z : ℂ, 1 < z.re ∧ dedekindZeta K z ≠ 0 := by
  by_contra! h
  have hz : (fun s : ℝ => ((s : ℂ) - 1) * dedekindZeta K s) =ᶠ[𝓝[>] (1 : ℝ)] (fun _ => (0 : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [h (s : ℂ) hs, mul_zero]
  have ht := (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr' hz
  have he : (dedekindZeta_residue K : ℂ) = 0 := tendsto_nhds_unique ht tendsto_const_nhds
  exact (dedekindZeta_residue_ne_zero K) (Complex.ofReal_eq_zero.mp he)

theorem dedekindZeta_ne_zero_right {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  let U := {z : ℂ | 1 < z.re}
  have hf : AnalyticOnNhd ℂ (dedekindZeta K) U :=
    analytic_LSeries_of_summable_right (fun z hz => idealLSeriesSummable K hz)
  have hg : AnalyticOnNhd ℂ (LSeries (lambdaCoeff K)) U :=
    analytic_LSeries_of_summable_right (fun z hz => lambda_summable K hz)
  apply ode_nonzero (g := -(LSeries (lambdaCoeff K))) (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt 1).isPreconnected hf hg.neg _ (exists_dedekindZeta_ne_zero K) hs
  intro z hz
  have he := negative_deriv_dedekindZeta K hz
  change _ = -(LSeries (lambdaCoeff K) z) * _
  rw [neg_mul, ← he, neg_neg]

theorem minus_log_derivative_eq {s : ℂ} (hs : 1 < s.re) :
    -deriv (dedekindZeta K) s / dedekindZeta K s = LSeries (lambdaCoeff K) s := by
  apply (div_eq_iff (dedekindZeta_ne_zero_right K hs)).mpr
  exact negative_deriv_dedekindZeta K hs

end MaynardIdealAnalytic

namespace MaynardIdealAnalytic
open NumberField Finset MaynardIdealNormConv MaynardIdealVonMangoldt MaynardPrimeSupport
open scoped ArithmeticFunction.vonMangoldt

variable (K : Type*) [Field K] [NumberField K]

noncomputable def lambdaReal (n : ℕ) : ℝ := normPush K vonMangoldt n

theorem lambdaReal_nonneg (n : ℕ) : 0 ≤ lambdaReal K n :=
  sum_nonneg (fun J _ => vonMangoldt_nonneg J)

theorem lambdaCoeff_eq_ofReal (n : ℕ) : lambdaCoeff K n = (lambdaReal K n : ℂ) := by
  simp only [lambdaCoeff, lambdaReal, normPush, Complex.ofReal_sum]

theorem norm_lambdaCoeff (n : ℕ) : ‖lambdaCoeff K n‖ = lambdaReal K n := by
  rw [lambdaCoeff_eq_ofReal, Complex.norm_real, Real.norm_of_nonneg (lambdaReal_nonneg K n)]

private theorem prime_power_norm {P : Ideal (𝓞 K)} (hP : Prime P) (b : ℕ) :
    let p := (P.under ℤ).absNorm
    p.Prime ∧ 0 < P.inertiaDeg ℤ ∧ (P^b).absNorm = p^(P.inertiaDeg ℤ * b) := by
  let _ : P.IsPrime := Ideal.isPrime_of_prime hP
  let _ : NeZero P := ⟨hP.ne_zero⟩
  refine ⟨Nat.absNorm_under_prime P, P.inertiaDeg_pos ℤ, ?_⟩
  rw [map_pow, pow_mul, Ideal.pow_inertiaDeg _ P]

theorem lambdaReal_of_not_prime_pow {n : ℕ} (hn : ¬ IsPrimePow n) : lambdaReal K n = 0 := by
  apply sum_eq_zero
  intro I hI
  apply vonMangoldt_of_not_prime_pow
  rintro ⟨P,b,hP,hb,rfl⟩
  obtain ⟨hp,hf,he⟩ := prime_power_norm K hP b
  exact hn ((isPrimePow_nat_iff n).mpr ⟨_,_,hp,Nat.mul_pos hf hb,he.symm.trans ((mem_normFiber K).mp hI)⟩)

theorem sum_inertia_le {p : ℕ} (hp : p.Prime) :
    ∑ P ∈ above K p, P.inertiaDeg ℤ ≤ Module.finrank ℚ K := by
  classical
  let I : Ideal ℤ := Ideal.span {(p:ℤ)}
  let _ : I.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  let _ := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) I).fintype
  calc
    _ = ∑ P : I.primesOver (𝓞 K), P.val.inertiaDeg ℤ := by
      rw [← sum_coe_sort]
      apply Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => mem_above K) _ _
      exact fun _ => rfl
    _ ≤ ∑ P : I.primesOver (𝓞 K), P.val.ramificationIdx ℤ * P.val.inertiaDeg ℤ :=
      sum_le_sum fun P _ => Nat.le_mul_of_pos_left _ (P.val.ramificationIdx_pos ℤ)
    _ = Module.finrank ℤ (𝓞 K) := Ideal.sum_ramification_inertia_eq_finrank I (𝓞 K)
    _ = _ := RingOfIntegers.rank K

theorem lambdaReal_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    lambdaReal K (p^a) =
      (↑(∑ P ∈ above K p with P.inertiaDeg ℤ ∣ a, P.inertiaDeg ℤ) : ℝ) * Real.log (p:ℝ) := by
  classical
  let S := (above K p).filter (fun P => P.inertiaDeg ℤ ∣ a)
  let e := fun P : Ideal (𝓞 K) => a / P.inertiaDeg ℤ
  let lift := fun P : Ideal (𝓞 K) => P ^ e P
  have hprops (P : Ideal (𝓞 K)) (h : P ∈ S) :
      Prime P ∧ 0 < e P ∧ P.absNorm = p ^ P.inertiaDeg ℤ ∧ (lift P).absNorm = p^a := by
    obtain ⟨hm,hd⟩ := mem_filter.mp h
    have hmem := (mem_above K).mp hm
    let _ : P.IsPrime := hmem.1
    let _ : P.LiesOver (Ideal.span {(p:ℤ)}) := hmem.2
    have h0 : P ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver
      (Ideal.span_singleton_eq_bot.not.mpr (Int.natCast_ne_zero.mpr hp.ne_zero)) hmem
    have hnorm := Ideal.pow_inertiaDeg p P
    refine ⟨(Ideal.prime_iff_isPrime h0).mpr hmem.1,
      Nat.div_pos (Nat.le_of_dvd ha hd) (P.inertiaDeg_pos ℤ), hnorm.symm, ?_⟩
    rw [show lift P = P ^ (a / P.inertiaDeg ℤ) from rfl, map_pow, ← hnorm,
      ← pow_mul, Nat.mul_div_cancel' hd]
  have hi : Set.InjOn lift S := by
    intro P hP Q hQ he
    obtain ⟨hPp,heP,_⟩ := hprops P hP
    obtain ⟨hQp,_⟩ := hprops Q hQ
    apply associated_iff_eq.mp (hPp.associated_of_dvd hQp (hPp.dvd_of_dvd_pow (n:=e Q) ?_))
    change P ∣ lift Q
    rw [← he]
    exact dvd_pow_self P heP.ne'
  have hsub : S.image lift ⊆ normFiber K (p^a) := by
    intro I hI
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hI
    exact (mem_normFiber K).mpr (hprops P hP).2.2.2
  have hrest (I : Ideal (𝓞 K)) (hI : I ∈ normFiber K (p^a)) (hnot : I ∉ S.image lift) :
      vonMangoldt I = 0 := by
    apply vonMangoldt_of_not_prime_pow
    rintro ⟨P,b,hP,hb,rfl⟩
    obtain ⟨hq,hf,hpow⟩ := prime_power_norm K hP b
    have he := hpow.symm.trans ((mem_normFiber K).mp hI)
    have hbase : (P.under ℤ).absNorm = p := by
      have h := congrArg Nat.minFac he
      rwa [hq.pow_minFac (Nat.mul_pos hf hb).ne',hp.pow_minFac ha.ne'] at h
    rw [hbase] at he
    have he' : P.inertiaDeg ℤ * b = a := Nat.pow_right_injective hp.two_le he
    have hm : P ∈ above K p := by
      rw [← hbase]
      exact (mem_above K).mpr ⟨Ideal.isPrime_of_prime hP,Int.liesOver_span_absNorm P⟩
    apply hnot
    refine mem_image.mpr ⟨P,mem_filter.mpr ⟨hm,⟨b,he'.symm⟩⟩,?_⟩
    exact congrArg (fun n : ℕ => P^n) (Nat.div_eq_of_eq_mul_right hf he'.symm)
  unfold lambdaReal normPush
  rw [← sum_subset hsub hrest, sum_image hi, Nat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro P hP
  obtain ⟨hprime,hpos,hN,_⟩ := hprops P hP
  rw [show lift P = P ^ e P from rfl, vonMangoldt_prime_pow hprime hpos, hN,
    Nat.cast_pow, Real.log_pow]

theorem lambdaReal_le (n : ℕ) :
    lambdaReal K n ≤ (Module.finrank ℚ K : ℝ) * Λ n := by
  classical
  by_cases hn : IsPrimePow n
  · obtain ⟨p,a,hp,ha,rfl⟩ := (isPrimePow_nat_iff n).mp hn
    rw [lambdaReal_prime_pow K hp ha, ArithmeticFunction.vonMangoldt_apply_pow ha.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hp.pos))
    apply Nat.cast_le.mpr
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)).trans
      (sum_inertia_le K hp)
  · rw [lambdaReal_of_not_prime_pow K hn, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn, mul_zero]

theorem norm_lambdaCoeff_le (n : ℕ) :
    ‖lambdaCoeff K n‖ ≤ (Module.finrank ℚ K : ℝ) * Λ n := by
  rw [norm_lambdaCoeff]
  exact lambdaReal_le K n

theorem sum_lambda_le_psi (x : ℝ) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, lambdaReal K n ≤ (Module.finrank ℚ K : ℝ) * Chebyshev.psi x := by
  rw [Chebyshev.psi, Finset.mul_sum]
  exact sum_le_sum fun n _ => lambdaReal_le K n

theorem sum_lambda_le {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, lambdaReal K n ≤ (Module.finrank ℚ K : ℝ) * (Real.log 4 + 4) * x := by
  rw [mul_assoc]
  exact (sum_lambda_le_psi K x).trans
    (mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self hx) (Nat.cast_nonneg _))

open MaynardIdealMertens
open scoped nonZeroDivisors

theorem bounded_sum_eq_normPush {R : Type*} [Semiring R]
    (f : Ideal (𝓞 K) → R) (N : ℕ) :
    ∑ I ∈ boundedIdeals K N, f (I : Ideal (𝓞 K)) = ∑ n ∈ Ioc 0 N, normPush K f n := by
  classical
  let project := fun I : (Ideal (𝓞 K))⁰ => Ideal.absNorm (I : Ideal (𝓞 K))
  have hmap (I) (hI : I ∈ boundedIdeals K N) : project I ∈ Ioc 0 N :=
    mem_Ioc.mpr ⟨Ideal.absNorm_pos_of_nonZeroDivisors I,(mem_boundedIdeals K).mp hI⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro n hn
  obtain ⟨hn0,hnN⟩ := mem_Ioc.mp hn
  unfold normPush
  apply sum_bij (fun (I : (Ideal (𝓞 K))⁰) _ => (I : Ideal (𝓞 K)))
  · intro I hi
    exact (mem_normFiber K).mpr (mem_filter.mp hi).2
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro J hJ
    have h := (mem_normFiber K).mp hJ
    have hJ0 : J ≠ ⊥ := fun he => hn0.ne' (h.symm.trans (Ideal.absNorm_eq_zero_iff.mpr he))
    refine ⟨⟨J,mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩,?_,rfl⟩
    exact mem_filter.mpr ⟨(mem_boundedIdeals K).mpr (h.trans_le hnN),h⟩
  · exact fun _ _ => rfl

theorem ideal_chebyshev (N : ℕ) :
    ∑ I ∈ boundedIdeals K N, vonMangoldt (I : Ideal (𝓞 K)) ≤
      (Module.finrank ℚ K : ℝ) * (Real.log 4 + 4) * N := by
  rw [bounded_sum_eq_normPush]
  simpa only [Nat.floor_natCast,lambdaReal] using sum_lambda_le K (Nat.cast_nonneg N)

end MaynardIdealAnalytic

namespace MaynardTwistedIkehara

open Complex Filter Finset ArithmeticFunction ArithmeticFunction.vonMangoldt
open scoped Topology ComplexConjugate

private theorem real_series {f : ℕ → ℂ} {s A B : ℂ}
    (ha : LSeriesHasSum f s A) (hb : LSeriesHasSum f (conj s) B) :
    LSeriesHasSum (fun n => ((f n).re : ℂ)) s ((A + conj B) / 2) := by
  have hc := Complex.hasSum_conj'.mpr (show HasSum (LSeries.term f (conj s)) B from hb)
  have he := (HasSum.add (show HasSum (LSeries.term f s) A from ha) hc).div_const (2:ℂ)
  apply he.congr_fun
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have harg : (n:ℂ).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]
    exact Real.pi_ne_zero.symm
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
    map_div₀, ← Complex.conj_cpow _ _ harg, map_natCast, Complex.re_eq_add_conj]
  ring

private theorem rational_aux {s : ℂ} (hs : 1 < s.re) :
    LFunctionResidueClassAux (1:ZMod 1) s =
      LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) s - 1 / (s-1) := by
  have he : residueClass (1:ZMod 1) = fun n => ArithmeticFunction.vonMangoldt n := by
    funext n
    simp only [residueClass, Set.indicator_apply, Set.mem_ofPred_eq,
      Subsingleton.elim (n:ZMod 1) 1, ↓reduceIte]
  have h := eqOn_LFunctionResidueClassAux (isUnit_one (M := ZMod 1)) hs
  rw [he, Nat.totient_one, Nat.cast_one, inv_one] at h
  exact h

private theorem real_average {f : ℕ → ℂ} {G : ℂ → ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n)
    (hg : ContinuousOn G {s : ℂ | 1 ≤ s.re})
    (he : ∀ s : ℂ, 1 < s.re → LSeriesHasSum f s (G s)) :
    Tendsto (fun x : ℝ => (∑ n ∈ Icc 0 ⌊x⌋₊, (f n).re) / x) atTop (𝓝 0) := by
  let u (n : ℕ) := d * ArithmeticFunction.vonMangoldt n + (f n).re
  let H (s : ℂ) := (d:ℂ) * LFunctionResidueClassAux (1:ZMod 1) s + (G s + conj (G (conj s))) / 2
  have hpos (n : ℕ) : 0 ≤ u n := by
    dsimp only [u]
    linarith only [(abs_le.mp ((Complex.abs_re_le_norm _).trans (hf n))).1]
  have hbound (N : ℕ) : ∑ n ∈ range N, u n ≤ (2*d*(Real.log 4+4)) * N := by
    calc
      _ ≤ ∑ n ∈ range N, 2*d*ArithmeticFunction.vonMangoldt n := by
        apply sum_le_sum
        intro n _
        dsimp only [u]
        linarith only [(Complex.re_le_norm (f n)).trans (hf n)]
      _ ≤ _ := by
        rw [← mul_sum, mul_assoc (2*d)]
        exact mul_le_mul_of_nonneg_left (Chebyshev.sum_range_vonMangoldt_le N) (by positivity)
  have hcont : ContinuousOn H {s : ℂ | 1 ≤ s.re} := by
    have hc := Complex.continuous_conj
    have hcomp := hg.comp hc.continuousOn (show Set.MapsTo (conj : ℂ → ℂ)
      {s : ℂ | 1 ≤ s.re} {s : ℂ | 1 ≤ s.re} from fun _ hs => hs)
    exact (continuousOn_const.mul (continuousOn_LFunctionResidueClassAux (1:ZMod 1))).add
      ((hg.add (hc.comp_continuousOn hcomp)).div_const _)
  have heq : Set.EqOn H (fun s => LSeries (fun n => (u n:ℂ)) s - (d:ℂ)/(s-1)) {s : ℂ | 1 < s.re} := by
    intro s hs
    have hr := real_series (he s hs) (he (conj s) hs)
    have hs' := ((LSeriesSummable_vonMangoldt (s:=s) hs).LSeriesHasSum.smul (d:ℂ)).add hr
    have hadd : (fun n => (u n:ℂ)) =
        (d:ℂ) • (fun n : ℕ => (ArithmeticFunction.vonMangoldt n:ℂ)) + (fun n => ((f n).re:ℂ)) := by
      funext n
      simp [u]
    dsimp only [H]
    rw [hadd, hs'.LSeries_eq, rational_aux hs]
    ring
  have hw := WienerIkehara.tendsto_sum_div (A := d) hbound hcont heq hpos
  have hrat := Chebyshev.tendsto_psi_div_atTop.const_mul d
  have h := hw.sub hrat
  rw [mul_one,sub_self] at h
  exact h.congr fun x => by
    simp only [u,sum_add_distrib,← mul_sum,Chebyshev.psi_eq_sum_Icc]
    ring

theorem complex_average {f : ℕ → ℂ} {G : ℂ → ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n)
    (hg : ContinuousOn G {s : ℂ | 1 ≤ s.re})
    (he : ∀ s : ℂ, 1 < s.re → LSeriesHasSum f s (G s)) :
    Tendsto (fun x : ℝ => (∑ n ∈ Icc 0 ⌊x⌋₊, f n) / (x:ℂ)) atTop (𝓝 0) := by
  have hr := real_average hd hf hg he
  have hfi (n : ℕ) : ‖((-I) • f) n‖ ≤ d * ArithmeticFunction.vonMangoldt n := by simpa [norm_mul] using hf n
  have hi := real_average hd hfi (continuousOn_const.mul hg) (fun s hs => (he s hs).smul (-I))
  have h := hr.ofReal.add (hi.ofReal.mul_const I)
  rw [ofReal_zero, zero_mul, add_zero] at h
  exact h.congr fun x => by
    simp only [Pi.smul_apply, smul_eq_mul, neg_mul, neg_re, I_mul_re, neg_neg, ofReal_div]
    rw [← Complex.re_sum, ← Complex.im_sum, div_mul_eq_mul_div, ← add_div, re_add_im]

end MaynardTwistedIkehara

namespace MaynardHeckeBoundary

open NumberField Filter Topology Complex CMGold

private theorem cast_limit : Tendsto (fun σ : ℝ => (σ:ℂ)) (𝓝[>] 1) (𝓝 (1:ℂ)) := by
  simpa only [ofReal_one] using
    (Complex.continuous_ofReal.continuousWithinAt (x := (1:ℝ)) (s := Set.Ioi 1)).tendsto

private theorem product_at_pole (K : Type) [Field K] [NumberField K]
    (F G : ℂ → ℂ) (hF : DifferentiableAt ℂ F 1)
    (hG : Tendsto (fun σ : ℝ => ((σ:ℂ)-1) * G σ) (𝓝[>] 1) (𝓝 0))
    (hprod : ∀ σ : ℝ, 1 < σ →
      1 ≤ ‖dedekindZeta K σ‖ ^ 3 * ‖F σ‖ ^ 4 * ‖G σ‖) : F 1 ≠ 0 := by
  intro hz
  have hpunct : Tendsto (fun σ : ℝ => (σ:ℂ)) (𝓝[>] 1) (𝓝[≠] (1:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨cast_limit, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    change (σ:ℂ) ≠ 1
    exact_mod_cast (show (1:ℝ) < σ from hσ).ne'
  have hslope : Tendsto (fun σ : ℝ => F σ / ((σ:ℂ) - 1)) (𝓝[>] 1) (𝓝 (deriv F 1)) := by
    simpa only [Function.comp_def, slope_def_field, hz, sub_zero] using
      hF.hasDerivAt.tendsto_slope.comp hpunct
  have hlimit := (((NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm.pow 3).mul
    (hslope.norm.pow 4)).mul hG.norm
  rw [norm_zero, mul_zero] at hlimit
  suffices h : (1:ℝ) ≤ 0 from zero_lt_one.not_ge h
  apply ge_of_tendsto hlimit
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hn : ‖(σ:ℂ)-1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by
    exact_mod_cast (show (1:ℝ) < σ from hσ).ne'))
  refine (hprod σ hσ).trans_eq ?_
  simp only [norm_mul, norm_div]
  field_simp

variable {K : Type} [Field K] [NumberField K] {ξ ξ₂ : Ideal (𝓞 K) →*₀ ℂ}

theorem nonzero_of_scaled_continuation (hξ : ∀ J, ‖ξ J‖ ≤ 1) (hξ₂ : ∀ J, ‖ξ₂ J‖ ≤ 1)
    (hsq : ∀ J, ξ J ≠ 0 → ξ₂ J = ξ J ^ 2) (t : ℝ) {F G : ℂ → ℂ}
    (hF : DifferentiableAt ℂ F (1 + I * t))
    (hG : Tendsto (fun σ : ℝ => ((σ:ℂ) - 1) * G (σ + 2*I*t)) (𝓝[>] 1) (𝓝 0))
    (hf : ∀ s : ℂ, 1 < s.re → F s = LSeries (qDirCoeff ξ) s)
    (hg : ∀ s : ℂ, 1 < s.re → G s = LSeries (qDirCoeff ξ₂) s) :
    F (1 + I * t) ≠ 0 := by
  apply product_at_pole K (fun s => F (s + I*t)) (fun s => G (s + 2*I*t))
  · exact (hF.hasDerivAt.comp_add_const 1 (I*t)).differentiableAt
  · exact hG
  intro σ hσ
  have ha : 1 < ((σ:ℂ) + I*t).re := by simp [hσ]
  have hb : 1 < ((σ:ℂ) + 2*I*t).re := by simp [hσ]
  rw [hf _ ha, hg _ hb, ← LSeries_qRepCount_eq_dedekindZeta]
  exact qLSeries_three_four_one hξ hξ₂ hsq hσ t

theorem nonzero_of_continuation (hξ : ∀ J, ‖ξ J‖ ≤ 1) (hξ₂ : ∀ J, ‖ξ₂ J‖ ≤ 1)
    (hsq : ∀ J, ξ J ≠ 0 → ξ₂ J = ξ J ^ 2) (t : ℝ) {F G : ℂ → ℂ}
    (hF : DifferentiableAt ℂ F (1 + I * t)) (hG : ContinuousAt G (1 + 2 * I * t))
    (hf : ∀ s : ℂ, 1 < s.re → F s = LSeries (qDirCoeff ξ) s)
    (hg : ∀ s : ℂ, 1 < s.re → G s = LSeries (qDirCoeff ξ₂) s) :
    F (1 + I * t) ≠ 0 := by
  apply nonzero_of_scaled_continuation hξ hξ₂ hsq t hF _ hf hg
  have h := (cast_limit.sub_const 1).mul (hG.tendsto.comp (cast_limit.add_const (2*I*t)))
  simpa only [Function.comp_def, sub_self, zero_mul] using h

theorem nonzero_of_dir_bounds (hξ : ∀ J, ‖ξ J‖ ≤ 1) (hξ₂ : ∀ J, ‖ξ₂ J‖ ≤ 1)
    (hsq : ∀ J, ξ J ≠ 0 → ξ₂ J = ξ J ^ 2)
    {δ D δ₂ D₂ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1 / 2) (hD : 1 ≤ D) (hb : DirBound ξ δ D)
    (hδ₂ : 0 < δ₂) (hu₂ : δ₂ ≤ 1 / 2) (hD₂ : 1 ≤ D₂) (hb₂ : DirBound ξ₂ δ₂ D₂)
    (t : ℝ) : qLFunction ξ (1 + I*t) ≠ 0 := by
  apply nonzero_of_continuation hξ hξ₂ hsq t (G := qLFunction ξ₂)
  · exact qLFunction_differentiableAt hδ hu hD hb (by simp [hδ])
  · exact (qLFunction_differentiableAt hδ₂ hu₂ hD₂ hb₂ (by simp [hδ₂])).continuousAt
  · exact fun _ hs => qLFunction_eq_LSeries hξ hs
  · exact fun _ hs => qLFunction_eq_LSeries hξ₂ hs

theorem nonzero_closed (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    (hline : ∀ t : ℝ, qLFunction ξ (1 + I*t) ≠ 0) {s : ℂ} (hs : 1 ≤ s.re) :
    qLFunction ξ s ≠ 0 := by
  rcases hs.eq_or_lt with he | hl
  · have h : s = 1 + I*s.im := by apply Complex.ext <;> simp [← he]
    rw [h]
    exact hline s.im
  rw [qLFunction_eq_LSeries hξ hl]
  exact LSeries_qDirCoeff_ne_zero hξ hl

theorem log_deriv_extension (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    (hline : ∀ t : ℝ, qLFunction ξ (1 + I*t) ≠ 0)
    {δ D : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1 / 2) (hD : 1 ≤ D) (hb : DirBound ξ δ D) :
    let F := fun s => -deriv (qLFunction ξ) s / qLFunction ξ s
    (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ F s) ∧
      ∀ s : ℂ, 1 < s.re → F s = LSeries (qPrimeCoeff ξ) s := by
  constructor
  · intro s hs
    have hf := qLFunction_analyticAt hδ hu hD hb (s := s) (by linarith)
    exact hf.deriv.neg.div hf (nonzero_closed hξ hline hs)
  intro s hs
  have he : qLFunction ξ =ᶠ[𝓝 s] LSeries (qDirCoeff ξ) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show s ∈ {z : ℂ | 1 < z.re} from hs)] with z hz
    exact qLFunction_eq_LSeries hξ hz
  change -deriv (qLFunction ξ) s / qLFunction ξ s = _
  rw [he.deriv_eq, qLFunction_eq_LSeries hξ hs, LSeries_qPrimeCoeff_eq_neg_logDeriv hξ hs]

end MaynardHeckeBoundary

namespace MaynardHeckeBoundary

open NumberField Filter Topology Finset CMGold MaynardIdealNormConv MaynardIdealAnalytic
open MaynardIdealVonMangoldt
open scoped ArithmeticFunction.vonMangoldt Classical

variable {K : Type} [Field K] [NumberField K] {ξ ξ₂ : Ideal (𝓞 K) →*₀ ℂ}

theorem vm_eq (J : Ideal (𝓞 K)) : vm J = vonMangoldt J := by
  by_cases h : IsPrimePow J
  · obtain ⟨P,k,hp,hk,rfl⟩ := h
    rw [vm_prime_pow hp hk, vonMangoldt_prime_pow hp hk]
  rw [vonMangoldt_of_not_prime_pow _ h, vm, dite_eq_right h]

theorem sum_vm_layer_le (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∑ J ∈ idealLayer K n, vm J ≤ (Module.finrank ℚ K : ℝ) * Λ n := by
  simp_rw [vm_eq]
  apply le_trans _ (lambdaReal_le K n)
  exact sum_le_sum_of_subset_of_nonneg
    (fun J hj => (mem_normFiber K).mpr (mem_idealLayer.mp hj).2) (fun J _ _ => vonMangoldt_nonneg J)

theorem norm_prime_coeff_le (hξ : ∀ J, ‖ξ J‖ ≤ 1) (n : ℕ) :
    ‖qPrimeCoeff ξ n‖ ≤ (Module.finrank ℚ K : ℝ) * Λ n := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (sum_vm_layer_le K n))
  apply sum_le_sum
  intro J _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (vm_nonneg J)]
  exact mul_le_of_le_one_right (vm_nonneg J) (hξ J)

theorem twisted_average_of_log_extension (hξ : ∀ J, ‖ξ J‖ ≤ 1) {G : ℂ → ℂ}
    (hg : ContinuousOn G {s : ℂ | 1 ≤ s.re})
    (he : ∀ s : ℂ, 1 < s.re → G s = LSeries (qPrimeCoeff ξ) s) :
    Tendsto (fun x : ℝ =>
      (∑ J ∈ idealBall K ⌊x⌋₊, (vm J : ℂ) * ξ J) / (x:ℂ)) atTop (𝓝 0) := by
  have h := MaynardTwistedIkehara.complex_average (Nat.cast_nonneg _)
    (norm_prime_coeff_le hξ) hg
    (fun s hs => LSeriesHasSum_iff.mpr ⟨LSeriesSummable_qPrimeCoeff hξ hs, (he s hs).symm⟩)
  apply h.congr
  intro x
  rw [sum_idealBall_eq_sum_norm, show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ from Icc_succ_left_eq_Ioc _ _,
    ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),
    qPrimeCoeff_zero, zero_add]
  rfl

theorem twisted_average (hξ : ∀ J, ‖ξ J‖ ≤ 1) (hξ₂ : ∀ J, ‖ξ₂ J‖ ≤ 1)
    (hsq : ∀ J, ξ J ≠ 0 → ξ₂ J = ξ J ^ 2)
    {δ D δ₂ D₂ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1 / 2) (hD : 1 ≤ D) (hb : DirBound ξ δ D)
    (hδ₂ : 0 < δ₂) (hu₂ : δ₂ ≤ 1 / 2) (hD₂ : 1 ≤ D₂) (hb₂ : DirBound ξ₂ δ₂ D₂) :
    Tendsto (fun x : ℝ =>
      (∑ J ∈ idealBall K ⌊x⌋₊, (vm J : ℂ) * ξ J) / (x:ℂ)) atTop (𝓝 0) := by
  have h := nonzero_of_dir_bounds hξ hξ₂ hsq hδ hu hD hb hδ₂ hu₂ hD₂ hb₂
  obtain ⟨ha,he⟩ := log_deriv_extension hξ h hδ hu hD hb
  exact twisted_average_of_log_extension hξ (fun s hs => (ha s hs).continuousAt.continuousWithinAt) he

theorem nonprime_norm_mass (K : Type) [Field K] [NumberField K] (x : ℝ) :
    (∑ J ∈ idealBall K ⌊x⌋₊ with ¬ J.absNorm.Prime, vm J) ≤
      (Module.finrank ℚ K : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) := by
  rw [sum_filter, sum_idealBall_eq_sum_norm, show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ from Icc_succ_left_eq_Ioc _ _,
    Chebyshev.psi_sub_theta_eq_sum_not_prime, mul_sum, sum_filter]
  apply sum_le_sum
  intro n _
  have h : ∑ J ∈ idealLayer K n, (if ¬J.absNorm.Prime then vm J else 0) =
      ∑ J ∈ idealLayer K n, (if ¬n.Prime then vm J else 0) :=
    sum_congr rfl (fun J hJ => by rw [(mem_idealLayer.mp hJ).2])
  rw [h]
  by_cases hp : n.Prime
  · simp [hp]
  simpa only [hp, not_false_eq_true, ↓reduceIte] using sum_vm_layer_le K n

theorem discarded_bound (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    (P : Ideal (𝓞 K) → Prop) [DecidablePred P]
    (hp : ∀ J, J.absNorm.Prime → P J) (x : ℝ) :
    ‖∑ J ∈ idealBall K ⌊x⌋₊ with ¬ P J, (vm J : ℂ) * ξ J‖ ≤
      (Module.finrank ℚ K : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (nonprime_norm_mass K x)
  refine (sum_le_sum (g := vm) ?_).trans ?_
  · intro J _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (vm_nonneg J)]
    exact mul_le_of_le_one_right (vm_nonneg J) (hξ J)
  apply sum_le_sum_of_subset_of_nonneg _ (fun J _ _ => vm_nonneg J)
  intro J hJ
  obtain ⟨ha,hn⟩ := mem_filter.mp hJ
  exact mem_filter.mpr ⟨ha,fun h => hn (hp J h)⟩

theorem weighted_prime_average (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    (P : Ideal (𝓞 K) → Prop) [DecidablePred P]
    (hp : ∀ J, J.absNorm.Prime → P J) (hP : ∀ J, P J → Prime J)
    {c : ℂ} (ht : Tendsto (fun x : ℝ =>
      (∑ J ∈ idealBall K ⌊x⌋₊, (vm J : ℂ) * ξ J) / (x:ℂ)) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ =>
      (∑ J ∈ idealBall K ⌊x⌋₊ with P J, (Real.log (J.absNorm:ℝ) : ℂ) * ξ J) / (x:ℂ))
      atTop (𝓝 c) := by
  have h := (Chebyshev.tendsto_psi_div_atTop.sub Chebyshev.tendsto_theta_div_atTop).const_mul
    (Module.finrank ℚ K:ℝ)
  rw [sub_self, mul_zero] at h
  have he : Tendsto (fun x : ℝ =>
      (∑ J ∈ idealBall K ⌊x⌋₊ with ¬ P J, (vm J : ℂ) * ξ J) / (x:ℂ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) _ h
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, ← sub_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (discarded_bound hξ P hp x) hx.le
  have ht' := ht.sub he
  rw [sub_zero] at ht'
  apply ht'.congr
  intro x
  rw [← sub_div, ← sum_filter_add_sum_filter_not _ P, add_sub_cancel_right]
  congr 1
  apply sum_congr rfl
  intro J hJ
  rw [vm_prime (hP J (mem_filter.mp hJ).2)]

theorem degree_one_average (hξ : ∀ J, ‖ξ J‖ ≤ 1) (hξ₂ : ∀ J, ‖ξ₂ J‖ ≤ 1)
    (hsq : ∀ J, ξ J ≠ 0 → ξ₂ J = ξ J ^ 2)
    {δ D δ₂ D₂ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1 / 2) (hD : 1 ≤ D) (hb : DirBound ξ δ D)
    (hδ₂ : 0 < δ₂) (hu₂ : δ₂ ≤ 1 / 2) (hD₂ : 1 ≤ D₂) (hb₂ : DirBound ξ₂ δ₂ D₂) :
    Tendsto (fun x : ℝ =>
      (∑ J ∈ idealBall K ⌊x⌋₊ with J.absNorm.Prime, (Real.log (J.absNorm:ℝ) : ℂ) * ξ J) / (x:ℂ))
      atTop (𝓝 0) := by
  refine weighted_prime_average hξ (fun J => J.absNorm.Prime) (fun _ h => h) ?_
    (twisted_average hξ hξ₂ hsq hδ hu hD hb hδ₂ hu₂ hD₂ hb₂)
  intro J hJ
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (Ideal.irreducible_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hJ))

theorem prime_layer_card_le (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    (idealLayer K p).card ≤ Module.finrank ℚ K := by
  have hs := sum_vm_layer_le K p
  have he (J : Ideal (𝓞 K)) (hJ : J ∈ idealLayer K p) : vm J = Real.log p := by
    have ha := (mem_idealLayer.mp hJ).2
    have hprime : Prime J := UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (Ideal.irreducible_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr (ha ▸ hp)))
    rw [vm_prime hprime,ha]
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, ArithmeticFunction.vonMangoldt_apply_prime hp] at hs
  exact Nat.cast_le.mp ((mul_le_mul_iff_left₀ (Real.log_pos (by exact_mod_cast hp.one_lt))).mp hs)

theorem log_weight_error (hξ : ∀ J, ‖ξ J‖ ≤ 1) {x : ℝ} (hx : 0 < x) :
    ‖(∑ J ∈ idealBall K ⌊x⌋₊ with J.absNorm.Prime, ξ J) * (Real.log x:ℂ)
      - ∑ J ∈ idealBall K ⌊x⌋₊ with J.absNorm.Prime, (Real.log (J.absNorm:ℝ):ℂ) * ξ J‖ ≤
      (Module.finrank ℚ K:ℝ) * (Nat.primeCounting ⌊x⌋₊ * Real.log x - Chebyshev.theta x) := by
  rw [sum_mul, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hc : (Nat.primeCounting ⌊x⌋₊:ℝ) * Real.log x = ∑ _p ∈ Nat.primesLE ⌊x⌋₊, Real.log x := by
    rw [sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting]
  rw [sum_filter, sum_idealBall_eq_sum_norm, hc,
    Chebyshev.theta_eq_sum_primesLE, ← sum_sub_distrib,
    mul_sum, Nat.primesLE_eq_filter_Icc_one, sum_filter]
  apply sum_le_sum
  intro p hp
  have hpos : 0 < (p:ℝ) := by exact_mod_cast (mem_Icc.mp hp).1
  have hle : (p:ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp (mem_Icc.mp hp).2
  have hlog := sub_nonneg.mpr (Real.log_le_log hpos hle)
  by_cases hpr : p.Prime
  · rw [ite_eq_left hpr]
    calc
      _ ≤ ∑ _J ∈ idealLayer K p, (Real.log x - Real.log p) := by
        apply sum_le_sum
        intro J hJ
        rw [(mem_idealLayer.mp hJ).2, ite_eq_left hpr, mul_comm (ξ J),
          ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog]
        exact mul_le_of_le_one_right hlog (hξ _)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (prime_layer_card_le K hpr)) hlog
  rw [ite_eq_right hpr]
  apply le_of_eq
  apply sum_eq_zero
  intro J hJ
  rw [(mem_idealLayer.mp hJ).2, ite_eq_right hpr]

theorem unweighted_of_weighted (hξ : ∀ J, ‖ξ J‖ ≤ 1) {c : ℂ}
    (ht : Tendsto (fun x : ℝ =>
      (∑ J ∈ idealBall K ⌊x⌋₊ with J.absNorm.Prime, (Real.log (J.absNorm:ℝ):ℂ) * ξ J) / (x:ℂ))
      atTop (𝓝 c)) :
    Tendsto (fun x : ℝ =>
      (∑ J ∈ idealBall K ⌊x⌋₊ with J.absNorm.Prime, ξ J) * (Real.log x:ℂ) / (x:ℂ))
      atTop (𝓝 c) := by
  have h := Chebyshev.isLittleO_primeCounting_mul_log_sub_theta.tendsto_div_nhds_zero.const_mul
    (Module.finrank ℚ K:ℝ)
  rw [mul_zero] at h
  have he : Tendsto (fun x : ℝ =>
      ((∑ J ∈ idealBall K ⌊x⌋₊ with J.absNorm.Prime, ξ J) * (Real.log x:ℂ)
        - ∑ J ∈ idealBall K ⌊x⌋₊ with J.absNorm.Prime, (Real.log (J.absNorm:ℝ):ℂ) * ξ J) / (x:ℂ))
        atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (log_weight_error hξ hx) hx.le
  have ht' := he.add ht
  rw [zero_add] at ht'
  exact ht'.congr fun _ => by rw [← add_div,sub_add_cancel]

theorem degree_one_unweighted (hξ : ∀ J, ‖ξ J‖ ≤ 1) (hξ₂ : ∀ J, ‖ξ₂ J‖ ≤ 1)
    (hsq : ∀ J, ξ J ≠ 0 → ξ₂ J = ξ J ^ 2)
    {δ D δ₂ D₂ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1 / 2) (hD : 1 ≤ D) (hb : DirBound ξ δ D)
    (hδ₂ : 0 < δ₂) (hu₂ : δ₂ ≤ 1 / 2) (hD₂ : 1 ≤ D₂) (hb₂ : DirBound ξ₂ δ₂ D₂) :
    Tendsto (fun x : ℝ =>
      (∑ J ∈ idealBall K ⌊x⌋₊ with J.absNorm.Prime, ξ J) * (Real.log x:ℂ) / (x:ℂ))
      atTop (𝓝 0) :=
  unweighted_of_weighted hξ (degree_one_average hξ hξ₂ hsq hδ hu hD hb hδ₂ hu₂ hD₂ hb₂)

theorem unweighted_prime_count (K : Type) [Field K] [NumberField K]
    (ht : Tendsto (fun x : ℝ => (∑ J ∈ idealBall K ⌊x⌋₊, vm J) / x) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ =>
      (((idealBall K ⌊x⌋₊).filter (fun J => J.absNorm.Prime)).card : ℝ) * Real.log x / x)
      atTop (𝓝 1) := by
  have hu : Tendsto (fun x : ℝ =>
      (∑ J ∈ idealBall K ⌊x⌋₊, (vm J : ℂ) * idealOne K J) / (x:ℂ)) atTop (𝓝 (1:ℂ)) := by
    have h := ht.ofReal
    rw [Complex.ofReal_one] at h
    apply h.congr
    intro x
    rw [Complex.ofReal_div,Complex.ofReal_sum]
    congr 1
    exact sum_congr rfl fun J hJ => by rw [idealOne_apply (mem_idealBall.mp hJ).1, mul_one]
  have hprime (J : Ideal (𝓞 K)) (hp : J.absNorm.Prime) : Prime J :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (Ideal.irreducible_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hp))
  have hw := weighted_prime_average norm_idealOne_le_one (fun J => J.absNorm.Prime)
    (fun _ h => h) hprime hu
  have h := unweighted_of_weighted norm_idealOne_le_one hw
  apply tendsto_ofReal_iff.mp
  rw [Complex.ofReal_one]
  apply h.congr
  intro x
  have he : (∑ J ∈ idealBall K ⌊x⌋₊ with J.absNorm.Prime, idealOne K J) =
      ∑ _J ∈ idealBall K ⌊x⌋₊ with _J.absNorm.Prime, (1:ℂ) :=
    sum_congr rfl fun J hJ => idealOne_apply (mem_idealBall.mp (mem_filter.mp hJ).1).1
  rw [he, sum_const, nsmul_one, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]

end MaynardHeckeBoundary
