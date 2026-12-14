import Mathlib
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis
import Conjectures.Erdos.Beal55SplitPrimeEstimate.StripGrowth

/-!
# Explicit formula and Chebyshev psi estimate for Dedekind zeta functions

For every number field `K` of degree `n = finrank ℚ K` and discriminant `D = |discr K|`:
1. We define the ideal von Mangoldt function `idealVonMangoldt K m` (sum of `log N(P)` over
   prime ideals `P` with `N(P)^k = m`), prove `0 ≤ idealVonMangoldt K m ≤ n * Λ(m)`,
   and establish `LSeries (idealVonMangoldt K) s = -logDeriv g s + 1 / (s - 1)` for `1 < s.re`.
2. Combining Hadamard's 3-4-1 nonvanishing on `Re(s) = 1` with `OaiDec12B05ExtendedRiemannHypothesis`,
   every zero of `g` in `Re(s) > 0` lies on `Re(s) = 1/2`.
3. Combining `StripGrowth.norm_continuation_ball_ratio` with `Goldbach.logDeriv_partial_fraction_disk`
   and the contour-integration machinery of `GrhProgressionError`, while preserving **linear**
   dependence on `log |discr K|` in both the zero sum and the left vertical integral, we prove:
     `|∑ m ≤ X, idealVonMangoldt K m - X| ≤ C * √X * log X * (n * log X + log |discr K|)`.
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology NumberField
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.CFT
open OAI.NumberTheory.Transcendence.Arith.Thesis
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical BigOperators Real ArithmeticFunction

namespace Beal55Split

section IdealVonMangoldt

variable (K : Type) [Field K] [NumberField K]

/-- The fundamental identity `∑_{v | p} e_v f_v = finrank ℚ K` over `pPlaces K p`. -/
lemma sum_pPlaces_e_mul_f (p : ℕ) (hp : p.Prime) :
    ∑ v ∈ pPlaces K p, v.e * v.f = Module.finrank ℚ K := by
  have hpi_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have _ : pI.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hpi_prime.irreducible
  let emb : (pPlaces K p) ≃ pI.primesOver (𝓞 K) :=
    { toFun := fun v =>
        ⟨v.1.asIdeal, v.1.isPrime, ⟨by
          have hres : v.1.resPrime.val = p := mem_pPlaces.mp v.2
          rw [v.1.under_int, hres]⟩⟩
      invFun := fun q =>
        ⟨⟨q.1, q.2.1, fun hbot => by
          have hmem : (p : ℤ) ∈ (⊥ : Ideal (𝓞 K)).under ℤ := by
            rw [← hbot, ← q.2.2.over]
            exact Ideal.subset_span (Set.mem_singleton _)
          rw [Ideal.mem_comap, Ideal.mem_bot, map_natCast, Nat.cast_eq_zero] at hmem
          exact hp.ne_zero hmem⟩, by
          rw [mem_pPlaces]
          change Ideal.absNorm (q.1.under ℤ) = p
          rw [← q.2.2.over]
          simp [pI]⟩
      left_inv := fun v => Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext rfl)
      right_inv := fun q => Subtype.ext rfl }
  let : Fintype (pI.primesOver (𝓞 K)) := Fintype.ofEquiv (pPlaces K p) emb
  have hsum : ∑ q : pI.primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ = Module.finrank ℤ (𝓞 K) :=
    Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝓞 K) (p := pI)
  rw [← Finset.sum_coe_sort (pPlaces K p),
    Fintype.sum_equiv emb (fun v => v.1.e * v.1.f) (fun q => q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) (fun _ => rfl),
    hsum, NumberField.RingOfIntegers.rank]

/-- Sum of inertia degrees above any rational prime `p` is at most `finrank ℚ K`. -/
lemma sum_pPlaces_f_le (p : ℕ) (hp : p.Prime) :
    ∑ v ∈ pPlaces K p, v.f ≤ Module.finrank ℚ K := by
  calc
    ∑ v ∈ pPlaces K p, v.f ≤ ∑ v ∈ pPlaces K p, v.e * v.f :=
      Finset.sum_le_sum fun v _ => Nat.le_mul_of_pos_left v.f v.e_pos
    _ = Module.finrank ℚ K := sum_pPlaces_e_mul_f K p hp

/-- The ideal von Mangoldt function: coefficient of `m ^ (-s)` in `-ζ_K'/ζ_K(s)`. -/
def idealVonMangoldt (m : ℕ) : ℝ :=
  if IsPrimePow m then
    let p := m.minFac
    let r := m.factorization p
    ∑ v ∈ pPlaces K p, if v.f ∣ r then (v.f : ℝ) * Real.log (p : ℝ) else 0
  else 0

lemma idealVonMangoldt_zero : idealVonMangoldt K 0 = 0 := by
  simp [idealVonMangoldt, not_isPrimePow_zero]

lemma idealVonMangoldt_one : idealVonMangoldt K 1 = 0 := by
  simp [idealVonMangoldt, not_isPrimePow_one]

lemma idealVonMangoldt_apply_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    idealVonMangoldt K (p ^ r) =
      ∑ v ∈ pPlaces K p, if v.f ∣ r then (v.f : ℝ) * Real.log (p : ℝ) else 0 := by
  have hpp : IsPrimePow (p ^ r) := hp.isPrimePow.pow (by omega)
  have hmf : (p ^ r).minFac = p := by
    have h1 : (p ^ r).minFac.Prime := Nat.minFac_prime (by
      have := hp.one_lt
      exact (one_lt_pow₀ this (by omega)).ne')
    have h2 : (p ^ r).minFac ∣ p ^ r := Nat.minFac_dvd _
    exact (Nat.prime_dvd_prime_iff_eq h1 hp).mp (h1.dvd_of_dvd_pow h2)
  have hfac : (p ^ r).factorization p = r := by
    rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
  simp [idealVonMangoldt, hpp, hmf, hp.factorization_self]

lemma idealVonMangoldt_nonneg (m : ℕ) : 0 ≤ idealVonMangoldt K m := by
  unfold idealVonMangoldt
  split_ifs with h
  · refine Finset.sum_nonneg fun v _ => ?_
    split_ifs
    · have hp : m.minFac.Prime := Nat.minFac_prime h.ne_one
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
    · exact le_rfl
  · exact le_rfl

/-- Sharp pointwise bound: `idealVonMangoldt K m ≤ finrank ℚ K * Λ(m)` for every `m : ℕ`. -/
lemma idealVonMangoldt_le_finrank_mul_vonMangoldt (m : ℕ) :
    idealVonMangoldt K m ≤ (Module.finrank ℚ K : ℝ) * Λ m := by
  unfold idealVonMangoldt
  split_ifs with h
  · have hp : m.minFac.Prime := Nat.minFac_prime h.ne_one
    have hlog_nn : 0 ≤ Real.log (m.minFac : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    have hvM : Λ m = Real.log (m.minFac : ℝ) := by
      rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left h]
    rw [hvM]
    calc
      ∑ v ∈ pPlaces K m.minFac, (if v.f ∣ m.factorization m.minFac then (v.f : ℝ) * Real.log m.minFac else 0)
        ≤ ∑ v ∈ pPlaces K m.minFac, (v.f : ℝ) * Real.log m.minFac := by
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (Nat.cast_nonneg _) hlog_nn
      _ = (∑ v ∈ pPlaces K m.minFac, (v.f : ℝ)) * Real.log m.minFac := (Finset.sum_mul _ _ _).symm
      _ ≤ (Module.finrank ℚ K : ℝ) * Real.log m.minFac := by
          gcongr
          exact_mod_cast sum_pPlaces_f_le K m.minFac hp
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h, mul_zero]

/-- Auxiliary coefficient `b_K m = idealVonMangoldt K m / log m` for the logarithm of `ζ_K`. -/
private def logZetaCoeff (m : ℕ) : ℂ :=
  ((idealVonMangoldt K m / Real.log (m : ℝ) : ℝ) : ℂ)

private lemma norm_logZetaCoeff_le (m : ℕ) :
    ‖logZetaCoeff K m‖ ≤ Module.finrank ℚ K := by
  unfold logZetaCoeff
  rw [Complex.norm_real, Real.norm_eq_abs]
  by_cases hm : m ≤ 1
  · interval_cases m <;> simp [idealVonMangoldt_zero, idealVonMangoldt_one]
  · have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hnn : 0 ≤ idealVonMangoldt K m / Real.log (m : ℝ) :=
      div_nonneg (idealVonMangoldt_nonneg K m) hlog_pos.le
    rw [abs_of_nonneg hnn, div_le_iff₀ hlog_pos]
    calc
      idealVonMangoldt K m ≤ (Module.finrank ℚ K : ℝ) * Λ m :=
        idealVonMangoldt_le_finrank_mul_vonMangoldt K m
      _ ≤ (Module.finrank ℚ K : ℝ) * Real.log (m : ℝ) :=
        mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log (Nat.cast_nonneg _)

private lemma logMul_logZetaCoeff :
    LSeries.logMul (logZetaCoeff K) = fun m => (idealVonMangoldt K m : ℂ) := by
  funext m
  unfold LSeries.logMul logZetaCoeff
  by_cases hm : m ≤ 1
  · interval_cases m <;> simp [idealVonMangoldt_zero, idealVonMangoldt_one]
  · have hlog_ne : Real.log (m : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
    have hlogC : Complex.log (m : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg m)]
      exact Complex.ofReal_ne_zero.mpr hlog_ne
    push_cast
    field_simp [hlogC]

private lemma abscissa_logZetaCoeff_le_one :
    LSeries.abscissaOfAbsConv (logZetaCoeff K) ≤ 1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun x hx => ?_
  have hx1 : (1 : ℝ) < (x : ℂ).re := by
    rw [Complex.ofReal_re]
    exact EReal.coe_lt_coe_iff.mp hx
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := Module.finrank ℚ K) ?_ hx1
  intro n _
  exact norm_logZetaCoeff_le K n

lemma LSeriesSummable_idealVonMangoldt {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun m => (idealVonMangoldt K m : ℂ)) s := by
  rw [← logMul_logZetaCoeff K]
  exact LSeriesSummable_logMul_of_lt_re ((abscissa_logZetaCoeff_le_one K).trans_lt (by exact_mod_cast hs))

/-- For `1 < s.re`, `exp (LSeries (logZetaCoeff K) s) = dedekindZeta K s`. -/
lemma exp_LSeries_logZetaCoeff_eq {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (LSeries (logZetaCoeff K) s) = dedekindZeta K s := by
  have hnorm_le_half : ∀ v : FinPlace K, ‖Artin.Dedekind.weight K s v.asIdeal‖ ≤ 1 / 2 := by
    intro v
    have hp2 : 2 ≤ v.resPrime.val := v.resPrime.prop.two_le
    have habs_ge : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
      rw [v.absNorm_eq]
      exact_mod_cast hp2.trans (Nat.le_self_pow (FinPlace.f_pos v).ne' _)
    have habs_pos : (0 : ℝ) < v.asIdeal.absNorm := by linarith
    simp only [Artin.Dedekind.weight, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos habs_pos, Complex.neg_re]
    calc
      (v.asIdeal.absNorm : ℝ) ^ (-s.re) ≤ (v.asIdeal.absNorm : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) habs_ge (by norm_num)
      _ = 1 / 2 := by norm_num
  have hnorm_lt : ∀ v : FinPlace K, ‖Artin.Dedekind.weight K s v.asIdeal‖ < 1 := fun v =>
    (hnorm_le_half v).trans_lt (by norm_num)
  have hterm_eq : ∀ v : FinPlace K, ‖Artin.Dedekind.weight K s v.asIdeal‖ = (v.asIdeal.absNorm : ℝ) ^ (-s.re) := by
    intro v
    have habs_pos : (0 : ℝ) < v.asIdeal.absNorm := by
      rw [v.absNorm_eq]
      exact_mod_cast pow_pos v.resPrime.prop.pos _
    simp only [Artin.Dedekind.weight, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos habs_pos, Complex.neg_re]
  have hsum_log_norm : Summable (fun v : FinPlace K => ‖-Complex.log (1 - Artin.Dedekind.weight K s v.asIdeal)‖) := by
    refine ((FinPlace.summable_absNorm K hs).mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) fun v => ?_
    have hlog_bd := Complex.norm_log_one_add_sub_self_le (z := -Artin.Dedekind.weight K s v.asIdeal) (by
      rw [norm_neg]; exact hnorm_lt v)
    rw [← sub_eq_add_neg, norm_neg, ← div_eq_mul_inv, div_div, mul_comm _ 2] at hlog_bd
    have htri := norm_sub_norm_le (Complex.log (1 - Artin.Dedekind.weight K s v.asIdeal))
      (-Artin.Dedekind.weight K s v.asIdeal)
    rw [norm_neg] at htri
    have h1 : 1 - ‖Artin.Dedekind.weight K s v.asIdeal‖ ≥ 1 / 2 := by linarith [hnorm_le_half v]
    have h2 : ‖Artin.Dedekind.weight K s v.asIdeal‖ ^ 2 / (2 * (1 - ‖Artin.Dedekind.weight K s v.asIdeal‖)) ≤
        ‖Artin.Dedekind.weight K s v.asIdeal‖ ^ 2 := div_le_self (sq_nonneg _) (by linarith)
    have h3 : ‖Artin.Dedekind.weight K s v.asIdeal‖ ^ 2 ≤ ‖Artin.Dedekind.weight K s v.asIdeal‖ := by
      nlinarith [norm_nonneg (Artin.Dedekind.weight K s v.asIdeal), hnorm_le_half v]
    rw [norm_neg, ← hterm_eq v]
    linarith
  have hexp_prod : HasProd (fun v : FinPlace K => (1 - Artin.Dedekind.weight K s v.asIdeal)⁻¹)
      (Complex.exp (∑' v : FinPlace K, -Complex.log (1 - Artin.Dedekind.weight K s v.asIdeal))) := by
    have ht := (Complex.continuous_exp.tendsto _).comp hsum_log_norm.of_norm.hasSum
    refine ht.congr fun S => ?_
    dsimp only [Function.comp_apply]
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Complex.exp_neg, Complex.exp_log]
    intro h0
    have h1 := norm_sub_norm_le (1 : ℂ) (Artin.Dedekind.weight K s v.asIdeal)
    rw [h0, norm_zero, norm_one] at h1
    linarith [hnorm_lt v]
  have hexp_eq : Complex.exp (∑' v : FinPlace K, -Complex.log (1 - Artin.Dedekind.weight K s v.asIdeal)) =
      dedekindZeta K s := hexp_prod.unique (Artin.Dedekind.euler K hs)
  rw [← hexp_eq]
  congr 1
  have htaylor : ∀ v : FinPlace K,
      -Complex.log (1 - Artin.Dedekind.weight K s v.asIdeal) =
        ∑' k : ℕ, (Artin.Dedekind.weight K s v.asIdeal) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) := fun v => by
    simpa [Nat.cast_add, Nat.cast_one] using (Complex.hasSum_taylorSeries_neg_log' (hnorm_lt v)).tsum_eq.symm
  simp_rw [htaylor]
  let g2 : FinPlace K × ℕ → ℂ := fun vk =>
    (Artin.Dedekind.weight K s vk.1.asIdeal) ^ (vk.2 + 1) / ((vk.2 + 1 : ℕ) : ℂ)
  have hg2_summ : Summable g2 := by
    refine Summable.of_norm ?_
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun v => ?_, ?_⟩
    · have hgeom : Summable (fun k : ℕ => ‖Artin.Dedekind.weight K s v.asIdeal‖ ^ (k + 1)) :=
        (summable_geometric_of_lt_one (norm_nonneg _) (hnorm_lt v)).comp_injective Nat.succ_injective
      refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
      simp only [g2, norm_div, norm_pow, Complex.norm_natCast]
      exact div_le_self (pow_nonneg (norm_nonneg _) _) (by exact_mod_cast Nat.succ_pos k)
    · refine ((FinPlace.summable_absNorm K hs).mul_left 2).of_nonneg_of_le
        (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun v => ?_
      have hgeom : Summable (fun k : ℕ => ‖Artin.Dedekind.weight K s v.asIdeal‖ ^ (k + 1)) :=
        (summable_geometric_of_lt_one (norm_nonneg _) (hnorm_lt v)).comp_injective Nat.succ_injective
      have hle1 : ∑' k : ℕ, ‖g2 (v, k)‖ ≤ ∑' k : ℕ, ‖Artin.Dedekind.weight K s v.asIdeal‖ ^ (k + 1) := by
        refine Summable.tsum_le_tsum (fun k => ?_) ?_ hgeom
        · simp only [g2, norm_div, norm_pow, Complex.norm_natCast]
          exact div_le_self (pow_nonneg (norm_nonneg _) _) (by exact_mod_cast Nat.succ_pos k)
        · refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
          simp only [g2, norm_div, norm_pow, Complex.norm_natCast]
          exact div_le_self (pow_nonneg (norm_nonneg _) _) (by exact_mod_cast Nat.succ_pos k)
      have hsum_geom : ∑' k : ℕ, ‖Artin.Dedekind.weight K s v.asIdeal‖ ^ (k + 1) =
          ‖Artin.Dedekind.weight K s v.asIdeal‖ / (1 - ‖Artin.Dedekind.weight K s v.asIdeal‖) := by
        simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) (hnorm_lt v),
          div_eq_mul_inv]
      calc
        ∑' k : ℕ, ‖g2 (v, k)‖ ≤ ‖Artin.Dedekind.weight K s v.asIdeal‖ / (1 - ‖Artin.Dedekind.weight K s v.asIdeal‖) :=
          hle1.trans_eq hsum_geom
        _ ≤ 2 * ‖Artin.Dedekind.weight K s v.asIdeal‖ := by
          rw [div_le_iff₀ (by linarith [hnorm_le_half v])]
          nlinarith [norm_nonneg (Artin.Dedekind.weight K s v.asIdeal), hnorm_le_half v]
        _ = 2 * (v.asIdeal.absNorm : ℝ) ^ (-s.re) := by rw [hterm_eq v]
  rw [← hg2_summ.tsum_prod' (fun v => hg2_summ.comp_injective (fun _ _ h => (Prod.mk.inj h).2))]
  let proj : FinPlace K × ℕ → ℕ := fun vk => vk.1.asIdeal.absNorm ^ (vk.2 + 1)
  have hfib := (Equiv.sigmaFiberEquiv proj).tsum_eq g2
  have hsig := ((Equiv.sigmaFiberEquiv proj).summable_iff.mpr hg2_summ).tsum_sigma
  rw [← hfib]
  change _ = ∑' c, (g2 ∘ Equiv.sigmaFiberEquiv proj) c
  rw [hsig]
  unfold LSeries
  refine tsum_congr fun m => ?_
  by_cases hm : IsPrimePow m
  · have hm_ne : m ≠ 0 := hm.ne_zero
    have hp : m.minFac.Prime := Nat.minFac_prime hm.ne_one
    set p := m.minFac
    set r := m.factorization p
    have hm_eq : m = p ^ r := by
      obtain ⟨q, k, hq, hk, rfl⟩ := hm
      have hqp : q.Prime := Nat.prime_iff.mpr hq
      have hmf : (q ^ k).minFac = q := by
        have h1 : (q ^ k).minFac.Prime := Nat.minFac_prime (one_lt_pow₀ hqp.one_lt (by omega)).ne'
        exact (Nat.prime_dvd_prime_iff_eq h1 hqp).mp (h1.dvd_of_dvd_pow (Nat.minFac_dvd _))
      have hfac : (q ^ k).factorization q = k := by
        rw [Nat.Prime.factorization_pow hqp, Finsupp.single_eq_same]
      simp [p, r, hmf, hqp.factorization_self]
    have hr_pos : 1 ≤ r := by
      by_contra hr0
      have : r = 0 := by omega
      rw [this, pow_zero] at hm_eq
      exact hm.ne_one hm_eq
    have hlog_m : Real.log (m : ℝ) = (r : ℝ) * Real.log (p : ℝ) := by
      rw [hm_eq, Nat.cast_pow, Real.log_pow]
    have hlog_p_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    have hfib_eq : ∑' x : {vk : FinPlace K × ℕ // proj vk = m}, g2 x.1 =
        (∑ v ∈ pPlaces K p, if v.f ∣ r then ((v.f : ℝ) / (r : ℝ) : ℂ) else 0) * ((m : ℂ) ^ (-s)) := by
      let S : Finset (FinPlace K) := (pPlaces K p).filter (fun v => v.f ∣ r)
      have htsum_eq : ∑' x : {vk : FinPlace K × ℕ // proj vk = m}, g2 x.1 =
          ∑ v ∈ S, ((v.f : ℂ) / (r : ℂ)) * ((m : ℂ) ^ (-s)) := by
        let emb : S ≃ {vk : FinPlace K × ℕ // proj vk = m} :=
          { toFun := fun v =>
              ⟨(v.1, r / v.1.f - 1), by
                have hvS := Finset.mem_filter.mp v.2
                have hres : v.1.resPrime.val = p := mem_pPlaces.mp hvS.1
                have hdvd : v.1.f ∣ r := hvS.2
                have hqpos : 1 ≤ r / v.1.f := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (FinPlace.f_pos v.1)
                simp only [proj, v.1.absNorm_eq, hres, ← pow_mul, Nat.sub_add_cancel hqpos,
                  Nat.mul_div_cancel' hdvd, ← hm_eq]⟩
            invFun := fun x =>
              ⟨x.1.1, by
                have hpx : x.1.1.resPrime.val ^ (x.1.1.f * (x.1.2 + 1)) = p ^ r := by
                  have h := x.2
                  simp only [proj, x.1.1.absNorm_eq, ← pow_mul] at h
                  exact h.trans hm_eq
                have hres : x.1.1.resPrime.val = p := by
                  have hd : x.1.1.resPrime.val ∣ p ^ r := by
                    rw [← hpx]
                    exact dvd_pow_self _ (Nat.mul_ne_zero (FinPlace.f_pos _).ne' (Nat.succ_ne_zero _))
                  exact (Nat.prime_dvd_prime_iff_eq x.1.1.resPrime.prop hp).mp (x.1.1.resPrime.prop.dvd_of_dvd_pow hd)
                rw [hres] at hpx
                have hexp : x.1.1.f * (x.1.2 + 1) = r := Nat.pow_right_injective hp.two_le hpx
                exact Finset.mem_filter.mpr ⟨mem_pPlaces.mpr hres, ⟨x.1.2 + 1, hexp.symm⟩⟩⟩
            left_inv := fun v => Subtype.ext rfl
            right_inv := fun x => by
              apply Subtype.ext
              apply Prod.ext
              · rfl
              · have hpx : x.1.1.resPrime.val ^ (x.1.1.f * (x.1.2 + 1)) = p ^ r := by
                  have h := x.2
                  simp only [proj, x.1.1.absNorm_eq, ← pow_mul] at h
                  exact h.trans hm_eq
                have hres : x.1.1.resPrime.val = p := by
                  have hd : x.1.1.resPrime.val ∣ p ^ r := by
                    rw [← hpx]
                    exact dvd_pow_self _ (Nat.mul_ne_zero (FinPlace.f_pos _).ne' (Nat.succ_ne_zero _))
                  exact (Nat.prime_dvd_prime_iff_eq x.1.1.resPrime.prop hp).mp (x.1.1.resPrime.prop.dvd_of_dvd_pow hd)
                rw [hres] at hpx
                have hexp : x.1.1.f * (x.1.2 + 1) = r := Nat.pow_right_injective hp.two_le hpx
                have hdiv : r / x.1.1.f = x.1.2 + 1 := by
                  rw [← hexp, Nat.mul_div_cancel_left _ (FinPlace.f_pos _)]
                dsimp only
                omega }
        rw [← emb.tsum_eq, tsum_fintype, ← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hvS := Finset.mem_filter.mp v.2
        have hdvd : v.1.f ∣ r := hvS.2
        have hres : v.1.resPrime.val = p := mem_pPlaces.mp hvS.1
        have hqpos : 1 ≤ r / v.1.f := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (FinPlace.f_pos v.1)
        have hpow_eq : (Artin.Dedekind.weight K s v.1.asIdeal) ^ (r / v.1.f - 1 + 1) = (m : ℂ) ^ (-s) := by
          rw [Nat.sub_add_cancel hqpos]
          simp only [Artin.Dedekind.weight]
          have h1 : ((v.1.asIdeal.absNorm : ℂ) ^ (-s)) ^ (r / v.1.f) =
              (((v.1.asIdeal.absNorm ^ (r / v.1.f) : ℕ) : ℂ)) ^ (-s) := by
            have habs_pos : (0 : ℝ) < (v.1.asIdeal.absNorm : ℝ) := by
              rw [v.1.absNorm_eq]; exact_mod_cast pow_pos v.1.resPrime.prop.pos _
            have hpow_pos : (0 : ℝ) < ((v.1.asIdeal.absNorm ^ (r / v.1.f) : ℕ) : ℝ) := by
              rw [Nat.cast_pow]; exact pow_pos habs_pos _
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr habs_pos.ne'),
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpow_pos.ne'),
              ← Complex.exp_nat_mul, ← Complex.ofReal_log habs_pos.le, ← Complex.ofReal_log hpow_pos.le,
              Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
          rw [h1]
          congr 2
          rw [v.1.absNorm_eq, hres, ← pow_mul, Nat.mul_div_cancel' hdvd, ← hm_eq]
        change (Artin.Dedekind.weight K s v.1.asIdeal) ^ (r / v.1.f - 1 + 1) /
            ((r / v.1.f - 1 + 1 : ℕ) : ℂ) = _
        rw [hpow_eq, Nat.sub_add_cancel hqpos, div_eq_mul_inv, mul_comm]
        congr 1
        have hf_ne : (v.1.f : ℂ) ≠ 0 := by exact_mod_cast (FinPlace.f_pos v.1).ne'
        have hq_cast : ((r / v.1.f : ℕ) : ℂ) = (r : ℂ) / (v.1.f : ℂ) := by
          rw [eq_div_iff hf_ne]
          exact_mod_cast Nat.div_mul_cancel hdvd
        rw [hq_cast, inv_div]
      rw [htsum_eq, ← Finset.sum_mul]
      congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    change LSeries.term (logZetaCoeff K) s m = ∑' x : {vk : FinPlace K × ℕ // proj vk = m}, g2 x.1
    rw [hfib_eq, LSeries.term_of_ne_zero hm_ne, div_eq_mul_inv, ← Complex.cpow_neg]
    congr 1
    simp only [logZetaCoeff, idealVonMangoldt, hm, ite_true, hlog_m, Complex.ofReal_div,
      Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · push_cast
      have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      have hlogC : Complex.log (p : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p)]
        exact Complex.ofReal_ne_zero.mpr hlog_p_ne
      rw [show m.minFac = p from rfl]
      field_simp [hlogC, hr_ne]
    · simp
  · have hzero_term : LSeries.term (logZetaCoeff K) s m = 0 := by
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [LSeries.term_of_ne_zero hm0]
        simp [logZetaCoeff, idealVonMangoldt, hm]
    rw [hzero_term]
    have hempty : IsEmpty {vk : FinPlace K × ℕ // proj vk = m} := ⟨fun ⟨⟨v, k⟩, h⟩ => by
      apply hm
      rw [← h]
      simp only [proj, v.absNorm_eq, ← pow_mul]
      exact v.resPrime.prop.isPrimePow.pow (Nat.mul_ne_zero (FinPlace.f_pos v).ne' (Nat.succ_ne_zero k))⟩
    change 0 = ∑' x : {vk : FinPlace K × ℕ // proj vk = m}, g2 x.1
    exact tsum_empty.symm

/-- Key analytic identity: for `1 < s.re`,
`LSeries (idealVonMangoldt K) s = -logDeriv g s + 1 / (s - 1)`. -/
theorem LSeries_idealVonMangoldt_eq {g : ℂ → ℂ} (hg : IsContinuation K g)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun m => (idealVonMangoldt K m : ℂ)) s = -logDeriv g s + 1 / (s - 1) := by
  have habs : LSeries.abscissaOfAbsConv (logZetaCoeff K) < s.re :=
    (abscissa_logZetaCoeff_le_one K).trans_lt (by exact_mod_cast hs)
  have hderiv_L := LSeries_hasDerivAt habs
  rw [logMul_logZetaCoeff] at hderiv_L
  have hderiv_exp : HasDerivAt (fun z => Complex.exp (LSeries (logZetaCoeff K) z))
      (Complex.exp (LSeries (logZetaCoeff K) s) * (-LSeries (fun m => (idealVonMangoldt K m : ℂ)) s)) s := by
    simpa [mul_comm] using hderiv_L.cexp
  have hev : (fun z => Complex.exp (LSeries (logZetaCoeff K) z)) =ᶠ[𝓝 s] dedekindZeta K := by
    filter_upwards [(isOpen_lt (f := fun _ : ℂ => (1 : ℝ)) continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact exp_LSeries_logZetaCoeff_eq K hz
  have hderiv_zeta : HasDerivAt (dedekindZeta K)
      (dedekindZeta K s * (-LSeries (fun m => (idealVonMangoldt K m : ℂ)) s)) s := by
    rw [exp_LSeries_logZetaCoeff_eq K hs] at hderiv_exp
    exact hderiv_exp.congr_of_eventuallyEq hev.symm
  have hzeta_ne : dedekindZeta K s ≠ 0 := by
    rw [← exp_LSeries_logZetaCoeff_eq K hs]
    exact Complex.exp_ne_zero _
  have hlog_zeta : logDeriv (dedekindZeta K) s = -LSeries (fun m => (idealVonMangoldt K m : ℂ)) s := by
    rw [logDeriv_apply, hderiv_zeta.deriv, mul_div_cancel_left₀ _ hzeta_ne]
  have hev_g : g =ᶠ[𝓝 s] fun z => (z - 1) * dedekindZeta K z := by
    filter_upwards [(isOpen_lt (f := fun _ : ℂ => (1 : ℝ)) continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact hg.eqOn z hz
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hs)
  have hlog_g : logDeriv g s = 1 / (s - 1) + logDeriv (dedekindZeta K) s := by
    have h1 : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have hmul : HasDerivAt (fun z => (z - 1) * dedekindZeta K z)
        (1 * dedekindZeta K s + (s - 1) * deriv (dedekindZeta K) s) s :=
      h1.mul hderiv_zeta.differentiableAt.hasDerivAt
    have hdg : HasDerivAt g (1 * dedekindZeta K s + (s - 1) * deriv (dedekindZeta K) s) s :=
      hmul.congr_of_eventuallyEq hev_g
    rw [logDeriv_apply, hdg.deriv, hg.eqOn s hs, logDeriv_apply]
    field_simp [hs1, hzeta_ne]
  rw [hlog_g, hlog_zeta]
  ring

end IdealVonMangoldt

section ZeroFreeAndERH

variable (K : Type) [Field K] [NumberField K]

/-- For an analytic function `f` not identically zero around `z₀`, `(z - z₀) * logDeriv f z → m`
where `m = analyticOrderNatAt f z₀`. -/
private lemma tendsto_mul_logDeriv_analyticOrder {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hne : analyticOrderAt f z₀ ≠ ⊤) :
    Tendsto (fun z : ℂ => (z - z₀) * logDeriv f z) (𝓝[≠] z₀) (𝓝 (analyticOrderNatAt f z₀ : ℂ)) := by
  let m := analyticOrderNatAt f z₀
  have hord : analyticOrderAt f z₀ = (m : ENat) := (Nat.cast_analyticOrderNatAt hne).symm
  obtain ⟨h, hh_ana, hh_ne, hfac⟩ := hf.analyticOrderAt_eq_natCast.mp hord
  have hfac' : ∀ᶠ z in 𝓝 z₀, f =ᶠ[𝓝 z] fun w => (w - z₀) ^ m * h w := by
    have h1 : ∀ᶠ w in 𝓝 z₀, f w = (w - z₀) ^ m * h w := by
      filter_upwards [hfac] with w hw
      simpa [smul_eq_mul] using hw
    exact eventually_eventually_nhds.mpr h1
  have hev : (fun z : ℂ => (z - z₀) * logDeriv f z) =ᶠ[𝓝[≠] z₀]
      fun z => (m : ℂ) + (z - z₀) * logDeriv h z := by
    have hopen_h : ∀ᶠ z in 𝓝 z₀, h z ≠ 0 ∧ AnalyticAt ℂ h z :=
      (hh_ana.continuousAt.eventually_ne hh_ne).and hh_ana.eventually_analyticAt
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hfac'.and hopen_h),
      self_mem_nhdsWithin] with z ⟨hdeq, hhz, hha⟩ hz0
    have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hz0
    have hpow_ne : (z - z₀) ^ m ≠ 0 := pow_ne_zero m hsub
    have hd1 : HasDerivAt (fun w : ℂ => (w - z₀) ^ m) ((m : ℂ) * (z - z₀) ^ (m - 1)) z := by
      have h := (hasDerivAt_pow m (z - z₀)).comp z ((hasDerivAt_id z).sub_const z₀)
      rw [mul_one] at h
      exact h
    have hd2 : HasDerivAt h (deriv h z) z := hha.differentiableAt.hasDerivAt
    have hdf : HasDerivAt f ((m : ℂ) * (z - z₀) ^ (m - 1) * h z + (z - z₀) ^ m * deriv h z) z :=
      (hd1.mul hd2).congr_of_eventuallyEq hdeq
    have hfz : f z = (z - z₀) ^ m * h z := hdeq.self_of_nhds
    rw [logDeriv_apply, logDeriv_apply, hdf.deriv, hfz]
    rcases m with _ | m'
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      have hpow' : (z - z₀) ^ m' ≠ 0 := pow_ne_zero m' hsub
      field_simp [hsub, hpow', hhz]
  have hcont : ContinuousAt (fun z : ℂ => (m : ℂ) + (z - z₀) * logDeriv h z) z₀ := by
    have hlogh : ContinuousAt (logDeriv h) z₀ := by
      unfold logDeriv
      exact (hh_ana.deriv.continuousAt).div hh_ana.continuousAt hh_ne
    exact continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hlogh)
  have hlim : Tendsto (fun z : ℂ => (m : ℂ) + (z - z₀) * logDeriv h z) (𝓝[≠] z₀) (𝓝 (m : ℂ)) := by
    have h1 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {z₀}ᶜ))
    simpa [sub_self] using h1
  exact hlim.congr' hev.symm

/-- Nonvanishing of `g` on `1 ≤ s.re` (Hadamard 3-4-1 at `s.re = 1`, Euler product for `1 < s.re`). -/
theorem continuation_ne_zero_of_one_le_re {g : ℂ → ℂ} (hg : IsContinuation K g)
    {s : ℂ} (hs : 1 ≤ s.re) : g s ≠ 0 := by
  by_cases hgt : 1 < s.re
  · rw [hg.eqOn s hgt]
    refine mul_ne_zero (sub_ne_zero.mpr (by rintro rfl; simp at hgt)) ?_
    rw [← exp_LSeries_logZetaCoeff_eq K hgt]
    exact Complex.exp_ne_zero _
  · have hre : s.re = 1 := le_antisymm (le_of_not_gt hgt) hs
    by_cases him : s.im = 0
    · have hs1 : s = 1 := Complex.ext hre him
      rw [hs1]; exact hg.one_ne_zero
    · -- Hadamard 3-4-1 at `s = 1 + I * t`, `t ≠ 0`.
      set t : ℝ := s.im
      have hntop : ∀ z : ℂ, analyticOrderAt g z ≠ ⊤ := fun z =>
        (show AnalyticOnNhd ℂ g Set.univ from fun w _ => hg.entire.analyticAt w).analyticOrderAt_ne_top_of_isPreconnected
          isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ z)
          (by rw [(hg.entire.analyticAt 1).analyticOrderAt_eq_zero.mpr hg.one_ne_zero]; exact ENat.zero_ne_top)
      let L : ℂ → ℂ := LSeries (fun m => (idealVonMangoldt K m : ℂ))
      -- For every `ε > 0`, `3 * Re L(1+ε) + 4 * Re L(1+ε+it) + Re L(1+ε+2it) ≥ 0`.
      have h341 : ∀ ε : ℝ, 0 < ε →
          0 ≤ 3 * (L (⟨1 + ε, 0⟩ : ℂ)).re + 4 * (L (⟨1 + ε, t⟩ : ℂ)).re +
            (L (⟨1 + ε, 2 * t⟩ : ℂ)).re := by
        intro ε hε
        have hs0 : Summable (fun m => LSeries.term (fun m => (idealVonMangoldt K m : ℂ)) (⟨1 + ε, 0⟩ : ℂ) m) :=
          LSeriesSummable_idealVonMangoldt K (by simp; linarith)
        have hs1 : Summable (fun m => LSeries.term (fun m => (idealVonMangoldt K m : ℂ)) (⟨1 + ε, t⟩ : ℂ) m) :=
          LSeriesSummable_idealVonMangoldt K (by simp; linarith)
        have hs2 : Summable (fun m => LSeries.term (fun m => (idealVonMangoldt K m : ℂ)) (⟨1 + ε, 2 * t⟩ : ℂ) m) :=
          LSeriesSummable_idealVonMangoldt K (by simp; linarith)
        have hre_term (y : ℝ) (m : ℕ) :
            (LSeries.term (fun m => (idealVonMangoldt K m : ℂ)) (⟨1 + ε, y⟩ : ℂ) m).re =
              if m = 0 then 0 else idealVonMangoldt K m * (m : ℝ) ^ (-(1 + ε)) * Real.cos (y * Real.log (m : ℝ)) := by
          split_ifs with hm0
          · subst hm0; simp
          · rw [LSeries.term_of_ne_zero hm0, div_eq_mul_inv, ← Complex.cpow_neg]
            have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
            rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hm_pos.ne'),
              ← Complex.ofReal_log hm_pos.le, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, Complex.exp_re]
            have h1 : (Complex.ofReal (Real.log m) * -(⟨1 + ε, y⟩ : ℂ)).re = -(1 + ε) * Real.log m := by
              simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
                Complex.neg_im]; ring
            have h2 : (Complex.ofReal (Real.log m) * -(⟨1 + ε, y⟩ : ℂ)).im = -(y * Real.log m) := by
              simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
                Complex.neg_im]; ring
            rw [h1, h2, Real.cos_neg, ← mul_assoc, mul_comm (-(1 + ε)), ← Real.rpow_def_of_pos hm_pos]
        have hr0 : Summable (fun m => (LSeries.term (fun m => (idealVonMangoldt K m : ℂ)) (⟨1 + ε, 0⟩ : ℂ) m).re) :=
          Complex.reCLM.summable hs0
        have hr1 : Summable (fun m => (LSeries.term (fun m => (idealVonMangoldt K m : ℂ)) (⟨1 + ε, t⟩ : ℂ) m).re) :=
          Complex.reCLM.summable hs1
        have hr2 : Summable (fun m => (LSeries.term (fun m => (idealVonMangoldt K m : ℂ)) (⟨1 + ε, 2 * t⟩ : ℂ) m).re) :=
          Complex.reCLM.summable hs2
        rw [show (L (⟨1 + ε, 0⟩ : ℂ)).re = ∑' m, (LSeries.term _ _ m).re from Complex.re_tsum hs0,
          show (L (⟨1 + ε, t⟩ : ℂ)).re = ∑' m, (LSeries.term _ _ m).re from Complex.re_tsum hs1,
          show (L (⟨1 + ε, 2 * t⟩ : ℂ)).re = ∑' m, (LSeries.term _ _ m).re from Complex.re_tsum hs2,
          ← tsum_mul_left, ← tsum_mul_left,
          ← (hr0.mul_left 3).tsum_add (hr1.mul_left 4),
          ← ((hr0.mul_left 3).add (hr1.mul_left 4)).tsum_add hr2]
        refine tsum_nonneg fun m => ?_
        rw [hre_term 0 m, hre_term t m, hre_term (2 * t) m]
        split_ifs with hm0
        · simp
        · have htrig : 3 * Real.cos (0 * Real.log (m : ℝ)) + 4 * Real.cos (t * Real.log (m : ℝ)) +
              Real.cos (2 * t * Real.log (m : ℝ)) = 2 * (1 + Real.cos (t * Real.log (m : ℝ))) ^ 2 := by
            rw [zero_mul, Real.cos_zero, show 2 * t * Real.log (m : ℝ) = 2 * (t * Real.log (m : ℝ)) by ring,
              Real.cos_two_mul]
            ring
          have hnn : 0 ≤ idealVonMangoldt K m * (m : ℝ) ^ (-(1 + ε)) :=
            mul_nonneg (idealVonMangoldt_nonneg K m) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          have hfac : 3 * (idealVonMangoldt K m * (m : ℝ) ^ (-(1 + ε)) * Real.cos (0 * Real.log (m : ℝ))) +
              4 * (idealVonMangoldt K m * (m : ℝ) ^ (-(1 + ε)) * Real.cos (t * Real.log (m : ℝ))) +
              idealVonMangoldt K m * (m : ℝ) ^ (-(1 + ε)) * Real.cos (2 * t * Real.log (m : ℝ)) =
              idealVonMangoldt K m * (m : ℝ) ^ (-(1 + ε)) *
                (2 * (1 + Real.cos (t * Real.log (m : ℝ))) ^ 2) := by
            rw [← htrig]; ring
          rw [hfac]
          exact mul_nonneg hnn (by positivity)
      -- Limit of `ε * L(1 + ε + i * y)` as `ε → 0⁺`.
      have hlim_L (y : ℝ) :
          Tendsto (fun ε : ℝ => ε * (L (⟨1 + ε, y⟩ : ℂ)).re) (𝓝[>] 0)
            (𝓝 ((if y = 0 then (1 : ℝ) else 0) - (analyticOrderNatAt g (⟨1, y⟩ : ℂ) : ℝ))) := by
        let z₀ : ℂ := ⟨1, y⟩
        have hpath : Tendsto (fun ε : ℝ => (⟨1 + ε, y⟩ : ℂ)) (𝓝[>] 0) (𝓝[≠] z₀) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hcont : Continuous (fun ε : ℝ => (⟨1 + ε, y⟩ : ℂ)) := by
              have h0 : Continuous (fun ε : ℝ => ((1 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
                (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).add continuous_const
              convert h0 using 1
              funext ε; apply Complex.ext <;> simp
            have ht0 : Tendsto (fun ε : ℝ => (⟨1 + ε, y⟩ : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (⟨1 + (0 : ℝ), y⟩ : ℂ)) :=
              hcont.continuousAt.tendsto
            simpa [z₀] using ht0.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
            intro heq
            have := congrArg Complex.re heq
            simp [z₀] at this
            linarith
        have hlim_log := (tendsto_mul_logDeriv_analyticOrder (hg.entire.analyticAt z₀) (hntop z₀)).comp hpath
        have hlim_log_re : Tendsto (fun ε : ℝ => (ε * logDeriv g (⟨1 + ε, y⟩ : ℂ)).re) (𝓝[>] 0)
            (𝓝 (analyticOrderNatAt g z₀ : ℝ)) := by
          have h1 := (Complex.continuous_re.tendsto _).comp hlim_log
          refine h1.congr' ?_
          filter_upwards with ε
          dsimp only [Function.comp_apply]
          have hsub : (⟨1 + ε, y⟩ : ℂ) - z₀ = (ε : ℂ) := by apply Complex.ext <;> simp [z₀]
          rw [hsub]
        have hlim_pole : Tendsto (fun ε : ℝ => ((ε : ℂ) / ((⟨1 + ε, y⟩ : ℂ) - 1)).re) (𝓝[>] 0)
            (𝓝 (if y = 0 then (1 : ℝ) else 0)) := by
          split_ifs with hy0
          · subst hy0
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
            have hsub : (⟨1 + ε, 0⟩ : ℂ) - 1 = (ε : ℂ) := by apply Complex.ext <;> simp
            rw [hsub, div_self (Complex.ofReal_ne_zero.mpr hε.ne'), Complex.one_re]
          · have hcont : ContinuousAt (fun ε : ℝ => ((ε : ℂ) / ((⟨1 + ε, y⟩ : ℂ) - 1)).re) 0 := by
              have hne : (⟨1 + (0 : ℝ), y⟩ : ℂ) - 1 ≠ 0 := by
                intro h0; have := congrArg Complex.im h0; simp at this; exact hy0 this
              have hpath_c : Continuous (fun ε : ℝ => (⟨1 + ε, y⟩ : ℂ) - 1) :=
                (Complex.continuous_ofReal.add (continuous_const (y := (y : ℂ) * Complex.I))).congr
                  (fun ε => by apply Complex.ext <;> simp)
              exact Complex.continuous_re.continuousAt.comp
                (Complex.continuous_ofReal.continuousAt.div hpath_c.continuousAt hne)
            simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
        refine (hlim_pole.sub hlim_log_re).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hL_eq := LSeries_idealVonMangoldt_eq K hg (s := (⟨1 + ε, y⟩ : ℂ)) (by simp; linarith)
        change _ = ε * (L (⟨1 + ε, y⟩ : ℂ)).re
        dsimp only [L]
        rw [hL_eq]
        have heq1 : ((ε : ℂ) * (-logDeriv g (⟨1 + ε, y⟩ : ℂ) + 1 / ((⟨1 + ε, y⟩ : ℂ) - 1))).re =
            ε * (-logDeriv g (⟨1 + ε, y⟩ : ℂ) + 1 / ((⟨1 + ε, y⟩ : ℂ) - 1)).re := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [← heq1, mul_add, mul_neg, mul_one_div, Complex.add_re, Complex.neg_re, sub_eq_add_neg, add_comm]
      have htot := ((hlim_L 0).const_mul 3).add ((hlim_L t).const_mul 4) |>.add (hlim_L (2 * t))
      have hge0 : 0 ≤ 3 * ((if (0 : ℝ) = 0 then (1 : ℝ) else 0) - (analyticOrderNatAt g (⟨1, 0⟩ : ℂ) : ℝ)) +
          4 * ((if t = 0 then (1 : ℝ) else 0) - (analyticOrderNatAt g (⟨1, t⟩ : ℂ) : ℝ)) +
          ((if 2 * t = 0 then (1 : ℝ) else 0) - (analyticOrderNatAt g (⟨1, 2 * t⟩ : ℂ) : ℝ)) := by
        refine ge_of_tendsto htot ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have h := h341 ε hε
        nlinarith
      have hord1 : analyticOrderNatAt g (⟨1, 0⟩ : ℂ) = 0 := by
        have h1eq : (⟨1, 0⟩ : ℂ) = 1 := Complex.ext rfl rfl
        rw [h1eq, analyticOrderNatAt, (hg.entire.analyticAt 1).analyticOrderAt_eq_zero.mpr hg.one_ne_zero]
        rfl
      have ht2 : 2 * t ≠ 0 := mul_ne_zero (by norm_num) him
      simp only [ite_true, him, ht2, ite_false, hord1, Nat.cast_zero, sub_zero, zero_sub] at hge0
      have hord_s : analyticOrderNatAt g (⟨1, t⟩ : ℂ) = 0 := by
        have hnn : (0 : ℝ) ≤ (analyticOrderNatAt g (⟨1, 2 * t⟩ : ℂ) : ℝ) := Nat.cast_nonneg _
        have hle : (4 : ℝ) * (analyticOrderNatAt g (⟨1, t⟩ : ℂ) : ℝ) ≤ 3 := by linarith
        have hlt : analyticOrderNatAt g (⟨1, t⟩ : ℂ) < 1 := by
          by_contra hge1
          have : (1 : ℝ) ≤ (analyticOrderNatAt g (⟨1, t⟩ : ℂ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
          linarith
        omega
      have hs_eq : s = ⟨1, t⟩ := Complex.ext hre rfl
      rw [hs_eq]
      intro hzs
      have hne0 := (hg.entire.analyticAt (⟨1, t⟩ : ℂ)).analyticOrderAt_ne_zero.mpr hzs
      rw [← Nat.cast_analyticOrderNatAt (hntop _), hord_s, Nat.cast_zero] at hne0
      exact hne0 rfl

/-- All zeros of `g` in the open right half-plane `0 < s.re` lie on the critical line `s.re = 1/2`. -/
theorem continuation_zeros_on_half {g : ℂ → ℂ} (hg : IsContinuation K g)
    {s : ℂ} (hs0 : 0 < s.re) (hgs : g s = 0) : s.re = 1 / 2 := by
  have hs1 : s.re < 1 := by
    by_contra hge
    exact continuation_ne_zero_of_one_le_re K hg (not_lt.mp hge) hgs
  have hne1 : s ≠ 1 := by rintro rfl; simp at hs1
  have hdiff : DifferentiableOn ℂ (meromorphicZeta g) ({1}ᶜ : Set ℂ) := fun z hz =>
    (hg.analyticAt (Set.mem_compl_singleton_iff.mp hz)).differentiableAt.differentiableWithinAt
  have hERH := Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis K (meromorphicZeta g)
    ⟨hdiff, fun z hz => hg.meromorphicZeta_eq hz⟩ s hs0 hs1
  exact hERH ((meromorphicZeta_zero_iff hne1).mpr hgs)

end ZeroFreeAndERH

section PartialFractionAndBounds

variable (K : Type) [Field K] [NumberField K]

/-- Linear-in-`log|discr K|` complexity weight `Q_K(t) = n * log(8 + |t|) + log|discr K|`. -/
def fieldWeight (t : ℝ) : ℝ :=
  (Module.finrank ℚ K : ℝ) * Real.log (8 + |t|) + Real.log |(NumberField.discr K : ℝ)|

lemma fieldWeight_ge_two (t : ℝ) : 2 ≤ fieldWeight K t := by
  unfold fieldWeight
  have hn1 : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hd1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast this
  have hlogD : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := Real.log_nonneg hd1
  have hlog8 : 2 ≤ Real.log (8 + |t|) := by
    have he2 : Real.exp 2 ≤ 8 := by
      have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 : ℝ)]
    have hle : Real.exp 2 ≤ 8 + |t| := he2.trans (by linarith [abs_nonneg t])
    exact (Real.le_log_iff_exp_le (by positivity)).mpr hle
  nlinarith

lemma fieldWeight_nonneg (t : ℝ) : 0 ≤ fieldWeight K t := by
  linarith [fieldWeight_ge_two K t]

/-- Disk Mittag-Leffler decomposition for `g` centered at `2 + I * t`, radius `15/8`. -/
lemma disk_partial_fraction_continuation {g : ℂ → ℂ} (hg : IsContinuation K g) (t : ℝ) :
    ∃ Z : Finset ℂ,
      (↑Z = {ρ ∈ closedBall (⟨2, t⟩ : ℂ) (33 / 20 : ℝ) | g ρ = 0}) ∧
      ((∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ)) ≤ 50 * fieldWeight K t) ∧
      ∀ s ∈ closedBall (⟨2, t⟩ : ℂ) (249 / 160 : ℝ), g s ≠ 0 →
        ‖logDeriv g s - ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖ ≤
          280000 * fieldWeight K t := by
  let n : ℕ := Module.finrank ℚ K
  let D : ℝ := |(NumberField.discr K : ℝ)|
  have hn1 : 1 ≤ n := Module.finrank_pos (R := ℚ) (M := K)
  have hd1 : 1 ≤ D := by
    show (1 : ℝ) ≤ |(NumberField.discr K : ℝ)|
    have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast this
  let B : ℝ := (12 : ℝ) ^ n * D * (8 + |t|) ^ (n + 1)
  have hB2 : 2 ≤ B := by
    have h12 : (12 : ℝ) ≤ (12 : ℝ) ^ n := le_self_pow₀ (by norm_num) (by omega)
    have h8 : (1 : ℝ) ≤ (8 + |t|) ^ (n + 1) := one_le_pow₀ (by linarith [abs_nonneg t])
    have h12D : 12 ≤ (12 : ℝ) ^ n * D := by nlinarith
    dsimp only [B]
    nlinarith
  have hlogB : Real.log B ≤ 4 * fieldWeight K t := by
    have hpos1 : (0 : ℝ) < (12 : ℝ) ^ n := by positivity
    have hpos2 : (0 : ℝ) < D := by linarith
    have hpos3 : (0 : ℝ) < (8 + |t|) ^ (n + 1) := by positivity
    have hexp : Real.log B = (n : ℝ) * Real.log 12 + Real.log D + ((n : ℝ) + 1) * Real.log (8 + |t|) := by
      dsimp only [B]
      rw [Real.log_mul (mul_pos hpos1 hpos2).ne' hpos3.ne',
        Real.log_mul hpos1.ne' hpos2.ne', Real.log_pow, Real.log_pow]
      push_cast; ring
    have hlog12 : Real.log 12 ≤ 2 * Real.log (8 + |t|) := by
      have hle : (12 : ℝ) ≤ (8 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
      calc
        Real.log 12 ≤ Real.log ((8 + |t|) ^ 2) := Real.log_le_log (by norm_num) hle
        _ = 2 * Real.log (8 + |t|) := by rw [Real.log_pow]; norm_num
    have hlog8_nn : 0 ≤ Real.log (8 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hlogD_nn : 0 ≤ Real.log D := Real.log_nonneg hd1
    rw [hexp]
    unfold fieldWeight
    nlinarith
  have hlog1211 : (1 / 12 : ℝ) ≤ Real.log (12 / 11 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 12 / 11)
    norm_num at h
    exact h
  have hf0 : g (⟨2, t⟩ : ℂ) ≠ 0 := continuation_ne_zero_of_one_le_re K hg (by simp)
  have hfB : ∀ w ∈ closedBall (⟨2, t⟩ : ℂ) (24 / 25 * (15 / 8 : ℝ)),
      ‖g w‖ ≤ B * ‖g (⟨2, t⟩ : ℂ)‖ := fun w hw =>
    norm_continuation_ball_ratio K hg t (closedBall_subset_closedBall (by norm_num) hw)
  obtain ⟨Z, hZset, hZcard, hZpf⟩ :=
    GoldbachGrhLogDerivative.logDeriv_partial_fraction_disk (c := (⟨2, t⟩ : ℂ)) (R := 15 / 8) (B := B)
      (by norm_num) (fun w _ => hg.entire.analyticAt w) hf0 hB2 hfB
  have hr1 : (22 / 25 : ℝ) * (15 / 8 : ℝ) = 33 / 20 := by norm_num
  have hr2 : (83 / 100 : ℝ) * (15 / 8 : ℝ) = 249 / 160 := by norm_num
  rw [hr1] at hZset
  rw [hr2] at hZpf
  refine ⟨Z, hZset, ?_, ?_⟩
  · calc
      ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) ≤ Real.log B / Real.log (12 / 11) := hZcard
      _ ≤ (4 * fieldWeight K t) / (1 / 12) :=
          div_le_div₀ (by linarith [fieldWeight_nonneg K t]) hlogB (by norm_num) hlog1211
      _ ≤ 50 * fieldWeight K t := by linarith [fieldWeight_nonneg K t]
  · intro s hs hgs
    calc
      ‖logDeriv g s - ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖
        ≤ 130200 / (15 / 8) * Real.log B := hZpf s hs hgs
      _ ≤ 130200 / (15 / 8) * (4 * fieldWeight K t) := by gcongr
      _ ≤ 280000 * fieldWeight K t := by linarith [fieldWeight_nonneg K t]

/-- Linear-in-`fieldWeight` bound on the left vertical line `Re(s) = 9/20`. -/
lemma left_vertical_logDeriv_le {g : ℂ → ℂ} (hg : IsContinuation K g) (t : ℝ) :
    ‖-logDeriv g (⟨9 / 20, t⟩ : ℂ) + 1 / ((⟨9 / 20, t⟩ : ℂ) - 1)‖ ≤
      282000 * fieldWeight K t := by
  obtain ⟨Z, hZset, hZcard, hZpf⟩ := disk_partial_fraction_continuation K hg t
  have hs_mem : (⟨9 / 20, t⟩ : ℂ) ∈ closedBall (⟨2, t⟩ : ℂ) (249 / 160 : ℝ) := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have hsub : (⟨9 / 20, t⟩ : ℂ) - (⟨2, t⟩ : ℂ) = ((-(31 / 20) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp; norm_num
      · simp
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hs_ne : g (⟨9 / 20, t⟩ : ℂ) ≠ 0 := fun h0 => by
    have hhalf := continuation_zeros_on_half K hg (by simp) h0
    simp at hhalf; norm_num at hhalf
  have hsum_bd : ‖∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / ((⟨9 / 20, t⟩ : ℂ) - ρ)‖ ≤
      1000 * fieldWeight K t := by
    calc
      ‖∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / ((⟨9 / 20, t⟩ : ℂ) - ρ)‖
        ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt g ρ : ℂ) / ((⟨9 / 20, t⟩ : ℂ) - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, 20 * (analyticOrderNatAt g ρ : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          have hρmem : ρ ∈ closedBall (⟨2, t⟩ : ℂ) (33 / 20 : ℝ) ∧ g ρ = 0 := by
            have := Set.ext_iff.mp hZset ρ
            exact this.mp (Finset.mem_coe.mpr hρ)
          have hρre_pos : 0 < ρ.re := by
            have hd := Metric.mem_closedBall.mp hρmem.1
            rw [Complex.dist_eq] at hd
            have := Complex.abs_re_le_norm (ρ - (⟨2, t⟩ : ℂ))
            simp at this
            linarith [(abs_le.mp (this.trans hd)).1]
          have hρhalf : ρ.re = 1 / 2 := continuation_zeros_on_half K hg hρre_pos hρmem.2
          have hdist : (1 / 20 : ℝ) ≤ ‖(⟨9 / 20, t⟩ : ℂ) - ρ‖ := by
            have := Complex.abs_re_le_norm ((⟨9 / 20, t⟩ : ℂ) - ρ)
            simp [hρhalf] at this
            norm_num at this
            linarith
          rw [norm_div, Complex.norm_natCast]
          calc
            (analyticOrderNatAt g ρ : ℝ) / ‖(⟨9 / 20, t⟩ : ℂ) - ρ‖
              ≤ (analyticOrderNatAt g ρ : ℝ) / (1 / 20) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hdist
            _ = 20 * (analyticOrderNatAt g ρ : ℝ) := by ring
      _ = 20 * ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 20 * (50 * fieldWeight K t) := by gcongr
      _ = 1000 * fieldWeight K t := by ring
  have hlog_bd : ‖logDeriv g (⟨9 / 20, t⟩ : ℂ)‖ ≤ 281000 * fieldWeight K t := by
    have htri := norm_sub_le (logDeriv g (⟨9 / 20, t⟩ : ℂ) -
        ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / ((⟨9 / 20, t⟩ : ℂ) - ρ))
      (-(∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / ((⟨9 / 20, t⟩ : ℂ) - ρ)))
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
    linarith [hZpf _ hs_mem hs_ne]
  have hpole_bd : ‖(1 : ℂ) / ((⟨9 / 20, t⟩ : ℂ) - 1)‖ ≤ fieldWeight K t := by
    have hge : (11 / 20 : ℝ) ≤ ‖(⟨9 / 20, t⟩ : ℂ) - 1‖ := by
      have := Complex.abs_re_le_norm ((⟨9 / 20, t⟩ : ℂ) - 1)
      simp at this; norm_num at this; linarith
    rw [norm_div, norm_one]
    have h1 : (1 : ℝ) / ‖(⟨9 / 20, t⟩ : ℂ) - 1‖ ≤ 1 / (11 / 20) :=
      one_div_le_one_div_of_le (by norm_num) hge
    linarith [fieldWeight_ge_two K t]
  calc
    ‖-logDeriv g (⟨9 / 20, t⟩ : ℂ) + 1 / ((⟨9 / 20, t⟩ : ℂ) - 1)‖
      ≤ ‖-logDeriv g (⟨9 / 20, t⟩ : ℂ)‖ + ‖(1 : ℂ) / ((⟨9 / 20, t⟩ : ℂ) - 1)‖ := norm_add_le _ _
    _ = ‖logDeriv g (⟨9 / 20, t⟩ : ℂ)‖ + ‖(1 : ℂ) / ((⟨9 / 20, t⟩ : ℂ) - 1)‖ := by rw [norm_neg]
    _ ≤ 281000 * fieldWeight K t + fieldWeight K t := add_le_add hlog_bd hpole_bd
    _ ≤ 282000 * fieldWeight K t := by linarith [fieldWeight_nonneg K t]

/-- Zero-count bound in any unit-height critical-strip band `|z.im - y| ≤ 1/2`. -/
lemma strip_band_zero_count {g : ℂ → ℂ} (hg : IsContinuation K g) (y : ℝ) :
    let B : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ |z.im - y| ≤ 1 / 2 ∧ g z = 0}
    B.Finite ∧ (∑ᶠ z : ℂ, B.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z) ≤ 50 * fieldWeight K y := by
  intro B
  obtain ⟨Z, hZset, hZcard, _⟩ := disk_partial_fraction_continuation K hg y
  have hsub : B ⊆ (Z : Set ℂ) := by
    intro z hz
    rw [hZset]
    refine ⟨?_, hz.2.2.2⟩
    have hhalf : z.re = 1 / 2 := continuation_zeros_on_half K hg hz.1 hz.2.2.2
    rw [Metric.mem_closedBall, Complex.dist_eq, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, hhalf]
    have him2 : (z.im - y) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hz.2.2.1 2
    nlinarith
  have hBfin : B.Finite := Z.finite_toSet.subset hsub
  refine ⟨hBfin, ?_⟩
  have hsupp : Function.support (B.indicator fun z => (analyticOrderNatAt g z : ℝ)) ⊆ (Z : Set ℂ) :=
    Set.support_indicator_subset.trans hsub
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  calc
    ∑ z ∈ Z, B.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z
      ≤ ∑ z ∈ Z, (analyticOrderNatAt g z : ℝ) := by
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hz : z ∈ B
        · simp [Set.indicator_of_mem hz]
        · simp [Set.indicator_of_notMem hz]
    _ ≤ 50 * fieldWeight K y := hZcard

/-- Existence of good contour heights with quadratic horizontal bound on `Re ∈ [9/20, 2]`. -/
lemma exists_good_height_horizontal {g : ℂ → ℂ} (hg : IsContinuation K g)
    (T : ℝ) (hT : 1 ≤ T ∨ T + 1 ≤ -1) :
    ∃ u ∈ Icc T (T + 1),
      (∀ z : ℂ, 0 < z.re → z.re < 1 → g z = 0 → z.im ≠ u) ∧
      ∀ σ ∈ Icc (9 / 20 : ℝ) 2,
        ‖-logDeriv g ((σ : ℂ) + (u : ℂ) * Complex.I) +
            1 / (((σ : ℂ) + (u : ℂ) * Complex.I) - 1)‖ ≤
          500000 * fieldWeight K u ^ 2 := by
  have hslice1 := strip_band_zero_count K hg T
  have hslice2 := strip_band_zero_count K hg (T + 1)
  let slice : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ |z.im - (T + 1 / 2)| ≤ 1 ∧ g z = 0}
  let B₁ : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ |z.im - T| ≤ 1 / 2 ∧ g z = 0}
  let B₂ : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ |z.im - (T + 1)| ≤ 1 / 2 ∧ g z = 0}
  have hsub : slice ⊆ B₁ ∪ B₂ := by
    intro z hz
    rcases le_total z.im (T + 1 / 2) with hle | hge
    · left
      refine ⟨hz.1, hz.2.1, ?_, hz.2.2.2⟩
      rw [abs_le]; constructor <;> linarith [(abs_le.mp hz.2.2.1).1]
    · right
      refine ⟨hz.1, hz.2.1, ?_, hz.2.2.2⟩
      rw [abs_le]; constructor <;> linarith [(abs_le.mp hz.2.2.1).2]
  have hfin : slice.Finite := (hslice1.1.union hslice2.1).subset hsub
  let countBound : ℝ := 50 * fieldWeight K T + 50 * fieldWeight K (T + 1)
  have hcount : (∑ᶠ z : ℂ, slice.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z) ≤ countBound := by
    let U := hslice1.1.toFinset ∪ hslice2.1.toFinset
    have hsupp_s : Function.support (slice.indicator fun z => (analyticOrderNatAt g z : ℝ)) ⊆ (U : Set ℂ) := by
      intro z hz
      have hzs := Set.support_indicator_subset hz
      have hzu := hsub hzs
      rw [Finset.coe_union, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      exact hzu
    have hsupp1 : Function.support (B₁.indicator fun z => (analyticOrderNatAt g z : ℝ)) ⊆ (U : Set ℂ) := by
      intro z hz
      have h1 := Set.support_indicator_subset hz
      rw [Finset.coe_union, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      exact Or.inl h1
    have hsupp2 : Function.support (B₂.indicator fun z => (analyticOrderNatAt g z : ℝ)) ⊆ (U : Set ℂ) := by
      intro z hz
      have h2 := Set.support_indicator_subset hz
      rw [Finset.coe_union, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      exact Or.inr h2
    rw [finsum_eq_sum_of_support_subset _ hsupp_s]
    have h1eq := finsum_eq_sum_of_support_subset _ hsupp1
    have h2eq := finsum_eq_sum_of_support_subset _ hsupp2
    calc
      ∑ z ∈ U, slice.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z
        ≤ ∑ z ∈ U, (B₁.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z +
            B₂.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z) := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hzs : z ∈ slice
          · rw [Set.indicator_of_mem hzs]
            rcases hsub hzs with h1 | h2
            · rw [Set.indicator_of_mem h1]
              exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _)
            · rw [Set.indicator_of_mem h2]
              exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _)
          · rw [Set.indicator_of_notMem hzs]
            exact add_nonneg (Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _)
              (Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _)
      _ = (∑ z ∈ U, B₁.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z) +
          (∑ z ∈ U, B₂.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z) := Finset.sum_add_distrib
      _ = (∑ᶠ z, B₁.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z) +
          (∑ᶠ z, B₂.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z) := by rw [← h1eq, ← h2eq]
      _ ≤ countBound := add_le_add hslice1.2 hslice2.2
  have hanchor : g (⟨2, T + 1 / 2⟩ : ℂ) ≠ 0 := continuation_ne_zero_of_one_le_re K hg (by simp)
  obtain ⟨u, huIcc, hgap⟩ := Goldbach.exists_goodHeight_of_stripCount T countBound
    (fun z _ => hg.entire.analyticAt z) hanchor hfin hcount
  have hu_ge1 : 1 ≤ |u| := by
    rcases hT with hT1 | hT2
    · have : 1 ≤ u := le_trans hT1 huIcc.1
      rw [abs_of_nonneg (by linarith)]; exact this
    · have : u ≤ -1 := le_trans huIcc.2 hT2
      rw [abs_of_neg (by linarith)]; linarith
  have hfw_comp (y : ℝ) (hy : |y - u| ≤ 1) : fieldWeight K y ≤ 2 * fieldWeight K u := by
    unfold fieldWeight
    have h8 : 8 + |y| ≤ (8 + |u|) ^ 2 := by
      have hyu : |y| ≤ |u| + 1 := by linarith [abs_sub_abs_le_abs_sub y u]
      nlinarith [abs_nonneg u]
    have hlog : Real.log (8 + |y|) ≤ 2 * Real.log (8 + |u|) := by
      calc
        Real.log (8 + |y|) ≤ Real.log ((8 + |u|) ^ 2) := Real.log_le_log (by positivity) h8
        _ = 2 * Real.log (8 + |u|) := by rw [Real.log_pow]; norm_num
    have hlogD_nn : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := by
      apply Real.log_nonneg
      have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
      exact_mod_cast this
    nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K)]
  have hcount_le : countBound ≤ 200 * fieldWeight K u := by
    have h1 := hfw_comp T (by rw [abs_le]; constructor <;> linarith [huIcc.1, huIcc.2])
    have h2 := hfw_comp (T + 1) (by rw [abs_le]; constructor <;> linarith [huIcc.1, huIcc.2])
    dsimp only [countBound]
    linarith
  refine ⟨u, huIcc, ?_, ?_⟩
  · intro z hz0 hz1 hgz heq
    have hg1 := hgap z hz0 hz1 hgz
    rw [heq, sub_self, abs_zero] at hg1
    have hpos : (0 : ℝ) < 1 / (2 * (1 + countBound)) := by
      have : 0 ≤ countBound := by dsimp only [countBound]; linarith [fieldWeight_nonneg K T, fieldWeight_nonneg K (T + 1)]
      positivity
    linarith
  · intro σ hσ
    obtain ⟨Z, hZset, hZcard, hZpf⟩ := disk_partial_fraction_continuation K hg u
    let s : ℂ := (σ : ℂ) + (u : ℂ) * Complex.I
    have hs_re : s.re = σ := by simp [s]
    have hs_im : s.im = u := by simp [s]
    have hs_mem : s ∈ closedBall (⟨2, u⟩ : ℂ) (249 / 160 : ℝ) := by
      rw [Metric.mem_closedBall, Complex.dist_eq]
      have hsub : s - (⟨2, u⟩ : ℂ) = ((σ - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [s]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hσ.2])]
      linarith [hσ.1]
    have hs_ne : g s ≠ 0 := by
      intro h0
      have hs0 : 0 < s.re := by linarith [hσ.1, hs_re]
      have hhalf : s.re = 1 / 2 := continuation_zeros_on_half K hg hs0 h0
      have hg1 := hgap s hs0 (by linarith) h0
      rw [hs_im, sub_self, abs_zero] at hg1
      have : 0 ≤ countBound := by dsimp only [countBound]; linarith [fieldWeight_nonneg K T, fieldWeight_nonneg K (T + 1)]
      linarith [show (0 : ℝ) < 1 / (2 * (1 + countBound)) by positivity]
    have hsum_bd : ‖∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖ ≤
        21000 * fieldWeight K u ^ 2 := by
      calc
        ‖∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖
          ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ Z, (2 * (1 + countBound)) * (analyticOrderNatAt g ρ : ℝ) := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            have hρmem : ρ ∈ closedBall (⟨2, u⟩ : ℂ) (33 / 20 : ℝ) ∧ g ρ = 0 := by
              have := Set.ext_iff.mp hZset ρ
              exact this.mp (Finset.mem_coe.mpr hρ)
            have hρre_pos : 0 < ρ.re := by
              have hd := Metric.mem_closedBall.mp hρmem.1
              rw [Complex.dist_eq] at hd
              have := Complex.abs_re_le_norm (ρ - (⟨2, u⟩ : ℂ))
              simp at this
              linarith [(abs_le.mp (this.trans hd)).1]
            have hρhalf : ρ.re = 1 / 2 := continuation_zeros_on_half K hg hρre_pos hρmem.2
            have hdist : 1 / (2 * (1 + countBound)) ≤ ‖s - ρ‖ := by
              have h1 := hgap ρ hρre_pos (by linarith) hρmem.2
              have h2 := Complex.abs_im_le_norm (s - ρ)
              simp only [Complex.sub_im, hs_im] at h2
              exact h1.trans h2
            have hcb_nn : 0 ≤ countBound := by
              dsimp only [countBound]; linarith [fieldWeight_nonneg K T, fieldWeight_nonneg K (T + 1)]
            rw [norm_div, Complex.norm_natCast]
            calc
              (analyticOrderNatAt g ρ : ℝ) / ‖s - ρ‖
                ≤ (analyticOrderNatAt g ρ : ℝ) / (1 / (2 * (1 + countBound))) :=
                  div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hdist
              _ = (2 * (1 + countBound)) * (analyticOrderNatAt g ρ : ℝ) := by
                  rw [div_div_eq_mul_div, div_one, mul_comm]
        _ = (2 * (1 + countBound)) * ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * (1 + 200 * fieldWeight K u)) * (50 * fieldWeight K u) := by
            have hfw2 := fieldWeight_ge_two K u
            have h1 : 0 ≤ 2 * (1 + countBound) := by
              have : 0 ≤ countBound := by dsimp only [countBound]; linarith [fieldWeight_nonneg K T, fieldWeight_nonneg K (T + 1)]
              positivity
            exact mul_le_mul (by linarith) hZcard (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by linarith)
        _ ≤ 21000 * fieldWeight K u ^ 2 := by nlinarith [fieldWeight_ge_two K u]
    have hlog_bd : ‖logDeriv g s‖ ≤ 280000 * fieldWeight K u + 21000 * fieldWeight K u ^ 2 := by
      have htri := norm_sub_le (logDeriv g s - ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ))
        (-(∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)))
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
      linarith [hZpf s hs_mem hs_ne]
    have hpole_bd : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 := by
      have hge1 : 1 ≤ ‖s - 1‖ := by
        have := Complex.abs_im_le_norm (s - 1)
        simp [hs_im] at this
        linarith
      rw [norm_div, norm_one]
      exact (div_le_one (by linarith)).mpr hge1
    calc
      ‖-logDeriv g s + 1 / (s - 1)‖ ≤ ‖logDeriv g s‖ + ‖(1 : ℂ) / (s - 1)‖ := by
        simpa [norm_neg] using norm_add_le (-logDeriv g s) (1 / (s - 1))
      _ ≤ 280000 * fieldWeight K u + 21000 * fieldWeight K u ^ 2 + 1 := by linarith
      _ ≤ 500000 * fieldWeight K u ^ 2 := by nlinarith [fieldWeight_ge_two K u]

end PartialFractionAndBounds

section ContourBounds

variable (K : Type) [Field K] [NumberField K]

/-- Universal integrable majorant on `ℝ` for `(1 + |t|)^(-11/10)`. -/
private lemma integrable_one_add_abs_rpow_neg :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-(11 / 10 : ℝ))) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 11 / 10) (by norm_num)
  simpa only [Real.norm_eq_abs] using h

/-- Universal integrable majorant on `ℝ` for `log(8 + |t|) * (1 + |t|)^(-11/10)`. -/
private lemma integrable_log_mul_rpow_neg :
    Integrable (fun t : ℝ => Real.log (8 + |t|) * (1 + |t|) ^ (-(11 / 10 : ℝ))) := by
  have hbase : Integrable (fun t : ℝ => (1 + |t|) ^ (-(21 / 20 : ℝ))) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 21 / 20) (by norm_num)
    simpa only [Real.norm_eq_abs] using h
  have h8ne : ∀ t : ℝ, 8 + |t| ≠ 0 := fun t => ne_of_gt (by linarith [abs_nonneg t])
  have h1ne : ∀ t : ℝ, 1 + |t| ≠ 0 := fun t => ne_of_gt (by linarith [abs_nonneg t])
  have hcont : Continuous (fun t : ℝ => Real.log (8 + |t|) * (1 + |t|) ^ (-(11 / 10 : ℝ))) :=
    (Continuous.log (continuous_const.add continuous_abs) h8ne).mul
      ((continuous_const.add continuous_abs).rpow continuous_const fun t => Or.inl (h1ne t))
  refine (hbase.const_mul 40).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have hu : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have h8u : 8 + |t| ≤ 8 * (1 + |t|) := by linarith [abs_nonneg t]
  have hlog_le : Real.log (8 + |t|) ≤ 40 * (1 + |t|) ^ (1 / 20 : ℝ) := by
    have h1 : Real.log (8 + |t|) ≤ Real.log 8 + Real.log (1 + |t|) := by
      calc
        Real.log (8 + |t|) ≤ Real.log (8 * (1 + |t|)) := Real.log_le_log (by positivity) h8u
        _ = Real.log 8 + Real.log (1 + |t|) := Real.log_mul (by norm_num) (by positivity)
    have hlog8 : Real.log 8 ≤ 8 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
    have hlog_rpow : Real.log (1 + |t|) ≤ 20 * (1 + |t|) ^ (1 / 20 : ℝ) := by
      have hr := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 1 + |t|) (1 / 20 : ℝ))
      rw [Real.log_rpow (by linarith)] at hr
      linarith
    have hr1 : 1 ≤ (1 + |t|) ^ (1 / 20 : ℝ) := Real.one_le_rpow hu (by norm_num)
    linarith
  rw [Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) (by positivity))]
  calc
    Real.log (8 + |t|) * (1 + |t|) ^ (-(11 / 10 : ℝ))
      ≤ (40 * (1 + |t|) ^ (1 / 20 : ℝ)) * (1 + |t|) ^ (-(11 / 10 : ℝ)) := by gcongr
    _ = 40 * ((1 + |t|) ^ (1 / 20 : ℝ) * (1 + |t|) ^ (-(11 / 10 : ℝ))) := by ring
    _ = 40 * (1 + |t|) ^ (-(21 / 20 : ℝ)) := by
        rw [← Real.rpow_add (by linarith)]
        norm_num

/-- Continuity of a vertical-line integrand on `Re(s) = σ` (`0 < σ`, `σ ≠ 1`). -/
private lemma continuous_vertical_integrand_aux {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≠ 1)
    (hgnz : ∀ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0)
    {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    Continuous (fun t : ℝ =>
      (-logDeriv g ((σ : ℂ) + (t : ℂ) * Complex.I) +
        1 / (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)) *
      GoldbachSmoothing.kernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  let γ : ℝ → ℂ := fun t => (σ : ℂ) + (t : ℂ) * Complex.I
  have hline : Continuous γ :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hz1_ne : γ t - 1 ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    simp [γ] at this
    exact hσ1 (sub_eq_zero.mp this)
  have hd_g : DifferentiableAt ℂ g (γ t) := hg (γ t)
  have hd_dg : DifferentiableAt ℂ (deriv g) (γ t) := (hg.analyticAt (γ t)).deriv.differentiableAt
  have hd_log : DifferentiableAt ℂ (logDeriv g) (γ t) := by
    show DifferentiableAt ℂ (fun w => deriv g w / g w) (γ t)
    exact hd_dg.div hd_g (hgnz t)
  have hd_pole : DifferentiableAt ℂ (fun w : ℂ => (1 : ℂ) / (w - 1)) (γ t) :=
    (differentiableAt_const (1 : ℂ)).div (differentiableAt_id.sub (differentiableAt_const (1 : ℂ))) hz1_ne
  have hd_kern : DifferentiableAt ℂ (GoldbachSmoothing.kernel x h) (γ t) :=
    (GoldbachSmoothing.kernel_analytic hx hh (γ t) (by show 0 < (γ t).re; simp [γ, hσ0])).differentiableAt
  exact ((hd_log.neg.add hd_pole).mul hd_kern).continuousAt.comp hline.continuousAt

/-- Linear-in-`log|discr K|` bound on the left vertical integral along `Re(s) = 9/20`. -/
lemma left_vertical_integral_linear_bound :
    ∃ C_L > 0, ∀ (K : Type) [Field K] [NumberField K] {g : ℂ → ℂ} (_hg : IsContinuation K g)
      (x a b : ℝ), 2 ≤ x → a ≤ b →
      ‖∫ t : ℝ in a..b,
          (-logDeriv g (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
            1 / ((((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)) *
          GoldbachSmoothing.kernel x (Real.sqrt x) (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C_L * Real.sqrt x *
          ((Module.finrank ℚ K : ℝ) + Real.log |(NumberField.discr K : ℝ)|) := by
  let I₁ : ℝ := ∫ t : ℝ, Real.log (8 + |t|) * (1 + |t|) ^ (-(11 / 10 : ℝ))
  let I₂ : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(11 / 10 : ℝ))
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun t =>
    mul_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) (by positivity)
  have hI₂ : 0 ≤ I₂ := integral_nonneg fun t => by positivity
  let C_L : ℝ := 282000 * 40 * (I₁ + I₂ + 1)
  refine ⟨C_L, by positivity, fun K _ _ g hg x a b hx hab => ?_⟩
  let h : ℝ := Real.sqrt x
  let F : ℝ → ℂ := fun t =>
    (-logDeriv g (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
      1 / ((((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)) *
    GoldbachSmoothing.kernel x h (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  let M : ℝ → ℝ := fun t =>
    (282000 * 40 * Real.sqrt x) *
      ((Module.finrank ℚ K : ℝ) * (Real.log (8 + |t|) * (1 + |t|) ^ (-(11 / 10 : ℝ))) +
        Real.log |(NumberField.discr K : ℝ)| * (1 + |t|) ^ (-(11 / 10 : ℝ)))
  have hM_int : Integrable M :=
    ((integrable_log_mul_rpow_neg.const_mul (Module.finrank ℚ K : ℝ)).add
      (integrable_one_add_abs_rpow_neg.const_mul (Real.log |(NumberField.discr K : ℝ)|))).const_mul _
  have hpt : ∀ t : ℝ, ‖F t‖ ≤ M t := by
    intro t
    have hzeq : ((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I = (⟨9 / 20, t⟩ : ℂ) := by
      apply Complex.ext <;> simp
    dsimp only [F, M]
    rw [norm_mul]
    have h1 : ‖-logDeriv g (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
        1 / ((((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)‖ ≤ 282000 * fieldWeight K t := by
      rw [hzeq]; exact left_vertical_logDeriv_le K hg t
    have h2 := GoldbachSmoothing.norm_left_vertical_kernel_le hx t
    calc
      ‖-logDeriv g (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
          1 / ((((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)‖ *
        ‖GoldbachSmoothing.kernel x h (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (282000 * fieldWeight K t) * (40 * Real.sqrt x * (1 + |t|) ^ (-(11 / 10 : ℝ))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by linarith [fieldWeight_nonneg K t])
      _ = (282000 * 40 * Real.sqrt x) *
          ((Module.finrank ℚ K : ℝ) * (Real.log (8 + |t|) * (1 + |t|) ^ (-(11 / 10 : ℝ))) +
            Real.log |(NumberField.discr K : ℝ)| * (1 + |t|) ^ (-(11 / 10 : ℝ))) := by
          unfold fieldWeight; ring
  have hM_nn : ∀ t : ℝ, 0 ≤ M t := fun t => (norm_nonneg (F t)).trans (hpt t)
  have hF_cont : Continuous F :=
    continuous_vertical_integrand_aux hg.entire (by norm_num) (by norm_num)
      (fun t h0 => by
        have hh := continuation_zeros_on_half K hg (by simp) h0
        simp at hh; norm_num at hh)
      (by linarith) (Real.sqrt_pos.mpr (by linarith))
  calc
    ‖∫ t : ℝ in a..b, F t‖ ≤ ∫ t : ℝ in a..b, ‖F t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t : ℝ in a..b, M t :=
      intervalIntegral.integral_mono_on hab (hF_cont.norm.intervalIntegrable a b) (hM_int.intervalIntegrable)
        fun t _ => hpt t
    _ = ∫ t in Ioc a b, M t := intervalIntegral.integral_of_le hab
    _ ≤ ∫ t : ℝ, M t := setIntegral_le_integral hM_int (Filter.Eventually.of_forall hM_nn)
    _ = (282000 * 40 * Real.sqrt x) * ((Module.finrank ℚ K : ℝ) * I₁ + Real.log |(NumberField.discr K : ℝ)| * I₂) := by
        dsimp only [M, I₁, I₂]
        rw [integral_const_mul, integral_add (integrable_log_mul_rpow_neg.const_mul _)
          (integrable_one_add_abs_rpow_neg.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ C_L * Real.sqrt x * ((Module.finrank ℚ K : ℝ) + Real.log |(NumberField.discr K : ℝ)|) := by
        have hlogD_nn : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := by
          apply Real.log_nonneg
          have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
          exact_mod_cast this
        have hn_nn : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
        have hinner : (Module.finrank ℚ K : ℝ) * I₁ + Real.log |(NumberField.discr K : ℝ)| * I₂ ≤
            (I₁ + I₂ + 1) * ((Module.finrank ℚ K : ℝ) + Real.log |(NumberField.discr K : ℝ)|) := by
          nlinarith
        dsimp only [C_L]
        calc
          282000 * 40 * Real.sqrt x *
              ((Module.finrank ℚ K : ℝ) * I₁ + Real.log |(NumberField.discr K : ℝ)| * I₂)
            ≤ 282000 * 40 * Real.sqrt x *
                ((I₁ + I₂ + 1) * ((Module.finrank ℚ K : ℝ) + Real.log |(NumberField.discr K : ℝ)|)) :=
              mul_le_mul_of_nonneg_left hinner (by positivity)
          _ = 282000 * 40 * (I₁ + I₂ + 1) * Real.sqrt x *
                ((Module.finrank ℚ K : ℝ) + Real.log |(NumberField.discr K : ℝ)|) := by ring

/-- Elementary tail sum bound preserving linear dependence on `logD`. -/
private lemma tail_sum_linear_bound {n logD : ℝ} (hn : 0 ≤ n) (hD : 0 ≤ logD)
    {N : ℕ} (hN1 : 1 ≤ N) (M : ℕ) :
    ∑ j ∈ Finset.Ico N M, (n * Real.log ((j : ℝ) + 10) + logD) / ((j : ℝ) * ((j : ℝ) + 1)) ≤
      (n * (Real.log ((N : ℝ) + 10) + 16) + logD) / (N : ℝ) := by
  have htele1 : ∑ j ∈ Finset.Ico N M, (1 : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)) ≤ 1 / (N : ℝ) := by
    rcases le_or_gt M N with hMN | hNM
    · rw [Finset.Ico_eq_empty_of_le hMN, Finset.sum_empty]; positivity
    · have hgen : ∀ k : ℕ, ∑ j ∈ Finset.Ico N (N + k), (1 : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)) =
          1 / (N : ℝ) - 1 / ((N + k : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show N + (k + 1) = (N + k) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih]
          have h1 : ((N + k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N + k ≠ 0)
          have h2 : ((N + k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
          have h3 : ((N + k + 1 : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [h3]
          field_simp [h1, h2]
          ring
      have hEq := hgen (M - N)
      rw [Nat.add_sub_cancel' hNM.le] at hEq
      rw [hEq]
      linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
  have htele2 : ∑ j ∈ Finset.Ico N M, (1 : ℝ) / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1)) ≤
      2 / Real.sqrt (N : ℝ) := by
    rcases le_or_gt M N with hMN | hNM
    · rw [Finset.Ico_eq_empty_of_le hMN, Finset.sum_empty]; positivity
    · have hstep : ∀ j : ℕ, 1 ≤ j →
          (1 : ℝ) / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1)) ≤
            2 / Real.sqrt (j : ℝ) - 2 / Real.sqrt ((j : ℝ) + 1) := by
        intro j hj
        have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
        have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hsj : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr hj0
        have hsj1 : 0 < Real.sqrt ((j : ℝ) + 1) := Real.sqrt_pos.mpr hj1
        have hdiff : 2 / Real.sqrt (j : ℝ) - 2 / Real.sqrt ((j : ℝ) + 1) =
            2 / (Real.sqrt (j : ℝ) * Real.sqrt ((j : ℝ) + 1) * (Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ))) := by
          have hsq : (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) *
              (Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ)) = 1 := by
            nlinarith [Real.sq_sqrt hj0.le, Real.sq_sqrt hj1.le]
          field_simp [hsj.ne', hsj1.ne', (add_pos hsj1 hsj).ne']
          linarith
        rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
        have hle : Real.sqrt (j : ℝ) ≤ Real.sqrt ((j : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
        have h1 : Real.sqrt (j : ℝ) * Real.sqrt ((j : ℝ) + 1) ≤ (j : ℝ) + 1 :=
          (mul_le_mul_of_nonneg_right hle hsj1.le).trans_eq (Real.mul_self_sqrt hj1.le)
        have h2 : Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt ((j : ℝ) + 1) := by linarith
        nlinarith [mul_le_mul h1 h2 (by positivity) hj1.le]
      have hgen : ∀ k : ℕ, ∑ j ∈ Finset.Ico N (N + k),
          (1 : ℝ) / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1)) ≤
            2 / Real.sqrt (N : ℝ) - 2 / Real.sqrt ((N + k : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show N + (k + 1) = (N + k) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
          have hs := hstep (N + k) (by omega)
          have hcast : ((N + k + 1 : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          linarith
      have hle := hgen (M - N)
      rw [Nat.add_sub_cancel' hNM.le] at hle
      linarith [show (0 : ℝ) ≤ 2 / Real.sqrt (M : ℝ) by positivity]
  have hlog_split : ∀ j ∈ Finset.Ico N M,
      (n * Real.log ((j : ℝ) + 10) + logD) / ((j : ℝ) * ((j : ℝ) + 1)) ≤
        (n * Real.log ((N : ℝ) + 10) + logD) * (1 / ((j : ℝ) * ((j : ℝ) + 1))) +
          (8 * n / Real.sqrt (N : ℝ)) * (1 / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1))) := by
    intro j hj
    have hjN : N ≤ j := (Finset.mem_Ico.mp hj).1
    have hjN_R : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjN
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_trans hN1 hjN)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hlog_j : Real.log ((j : ℝ) + 10) ≤
        Real.log ((N : ℝ) + 10) + 4 * Real.sqrt ((j : ℝ) + 1) / Real.sqrt (N : ℝ) := by
      have hratio : Real.log ((j : ℝ) + 10) - Real.log ((N : ℝ) + 10) =
          Real.log (((j : ℝ) + 10) / ((N : ℝ) + 10)) :=
        (Real.log_div (by positivity) (by positivity)).symm
      have hsqrt_le : Real.log (((j : ℝ) + 10) / ((N : ℝ) + 10)) ≤
          2 * Real.sqrt (((j : ℝ) + 10) / ((N : ℝ) + 10)) := by
        have hr := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr
          (div_pos (by positivity : (0 : ℝ) < (j : ℝ) + 10) (by positivity : (0 : ℝ) < (N : ℝ) + 10)))
        rw [Real.log_sqrt (by positivity)] at hr
        linarith
      have hcomp : ((j : ℝ) + 10) / ((N : ℝ) + 10) ≤ 4 * (((j : ℝ) + 1) / (N : ℝ)) := by
        rw [div_le_iff₀ (by positivity)]
        have halg : 4 * (((j : ℝ) + 1) / (N : ℝ)) * ((N : ℝ) + 10) =
            4 * ((j : ℝ) + 1) * ((N : ℝ) + 10) / (N : ℝ) := by ring
        rw [halg, le_div_iff₀ hNpos]
        nlinarith
      have hsq_comp : Real.sqrt (((j : ℝ) + 10) / ((N : ℝ) + 10)) ≤
          2 * Real.sqrt ((j : ℝ) + 1) / Real.sqrt (N : ℝ) := by
        calc
          Real.sqrt (((j : ℝ) + 10) / ((N : ℝ) + 10))
            ≤ Real.sqrt (4 * (((j : ℝ) + 1) / (N : ℝ))) := Real.sqrt_le_sqrt hcomp
          _ = 2 * Real.sqrt ((j : ℝ) + 1) / Real.sqrt (N : ℝ) := by
              rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num,
                Real.sqrt_div (by positivity), mul_div_assoc]
      have halg : 2 * (2 * Real.sqrt ((j : ℝ) + 1) / Real.sqrt (N : ℝ)) =
          4 * Real.sqrt ((j : ℝ) + 1) / Real.sqrt (N : ℝ) := by ring
      linarith
    have hnum : n * Real.log ((j : ℝ) + 10) + logD ≤
        (n * Real.log ((N : ℝ) + 10) + logD) +
          (4 * n / Real.sqrt (N : ℝ)) * Real.sqrt ((j : ℝ) + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_j hn
      have halg : n * (4 * Real.sqrt ((j : ℝ) + 1) / Real.sqrt (N : ℝ)) =
          (4 * n / Real.sqrt (N : ℝ)) * Real.sqrt ((j : ℝ) + 1) := by ring
      linarith
    have hden_pos : (0 : ℝ) < (j : ℝ) * ((j : ℝ) + 1) := by positivity
    have hterm2 : (4 * n / Real.sqrt (N : ℝ)) * Real.sqrt ((j : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1)) ≤
        (8 * n / Real.sqrt (N : ℝ)) * (1 / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1))) := by
      have hsq_j1 : Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1) = (j : ℝ) + 1 :=
        Real.mul_self_sqrt (by positivity)
      have hj_half : ((j : ℝ) + 1) / 2 ≤ (j : ℝ) := by linarith
      have hfrac : Real.sqrt ((j : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1)) ≤
          2 / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1)) := by
        rw [div_le_div_iff₀ hden_pos (by positivity)]
        nlinarith [hsq_j1, hj_half]
      calc
        (4 * n / Real.sqrt (N : ℝ)) * Real.sqrt ((j : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1))
          = (4 * n / Real.sqrt (N : ℝ)) * (Real.sqrt ((j : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1))) := by ring
        _ ≤ (4 * n / Real.sqrt (N : ℝ)) * (2 / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1))) := by gcongr
        _ = (8 * n / Real.sqrt (N : ℝ)) * (1 / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1))) := by ring
    calc
      (n * Real.log ((j : ℝ) + 10) + logD) / ((j : ℝ) * ((j : ℝ) + 1))
        ≤ ((n * Real.log ((N : ℝ) + 10) + logD) +
            (4 * n / Real.sqrt (N : ℝ)) * Real.sqrt ((j : ℝ) + 1)) / ((j : ℝ) * ((j : ℝ) + 1)) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ = (n * Real.log ((N : ℝ) + 10) + logD) * (1 / ((j : ℝ) * ((j : ℝ) + 1))) +
            (4 * n / Real.sqrt (N : ℝ)) * Real.sqrt ((j : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1)) := by ring
      _ ≤ (n * Real.log ((N : ℝ) + 10) + logD) * (1 / ((j : ℝ) * ((j : ℝ) + 1))) +
            (8 * n / Real.sqrt (N : ℝ)) * (1 / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1))) := by linarith
  have hlogN10_nn : 0 ≤ Real.log ((N : ℝ) + 10) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have h1_nn : 0 ≤ n * Real.log ((N : ℝ) + 10) + logD := add_nonneg (mul_nonneg hn hlogN10_nn) hD
  calc
    ∑ j ∈ Finset.Ico N M, (n * Real.log ((j : ℝ) + 10) + logD) / ((j : ℝ) * ((j : ℝ) + 1))
      ≤ ∑ j ∈ Finset.Ico N M, ((n * Real.log ((N : ℝ) + 10) + logD) * (1 / ((j : ℝ) * ((j : ℝ) + 1))) +
          (8 * n / Real.sqrt (N : ℝ)) * (1 / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1)))) :=
        Finset.sum_le_sum hlog_split
    _ = (n * Real.log ((N : ℝ) + 10) + logD) * (∑ j ∈ Finset.Ico N M, 1 / ((j : ℝ) * ((j : ℝ) + 1))) +
          (8 * n / Real.sqrt (N : ℝ)) * (∑ j ∈ Finset.Ico N M, 1 / (((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (n * Real.log ((N : ℝ) + 10) + logD) * (1 / (N : ℝ)) +
          (8 * n / Real.sqrt (N : ℝ)) * (2 / Real.sqrt (N : ℝ)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left htele1 h1_nn)
          (mul_le_mul_of_nonneg_left htele2 (by positivity))
    _ = (n * (Real.log ((N : ℝ) + 10) + 16) + logD) / (N : ℝ) := by
        have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (by positivity)
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
        have hsNpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
        field_simp [hNpos.ne', hsNpos.ne']
        nlinarith [hsqN]

/-- Linear-in-`log|discr K|` bound on any finite critical-line zero sum
`∑ ρ ∈ S, mult(ρ) * kernel x (√x) ρ`. -/
lemma zero_sum_linear_bound :
    ∃ C_Z > 0, ∀ (K : Type) [Field K] [NumberField K] {g : ℂ → ℂ} (_hg : IsContinuation K g)
      (x : ℝ) (S : Finset ℂ), 2 ≤ x →
      (∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 ∧ g ρ = 0) →
      ‖∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℂ) * GoldbachSmoothing.kernel x (Real.sqrt x) ρ‖ ≤
        C_Z * Real.sqrt x * Real.log x *
          ((Module.finrank ℚ K : ℝ) * Real.log x + Real.log |(NumberField.discr K : ℝ)|) := by
  refine ⟨200000, by norm_num, fun K _ _ g hg x S hx hS => ?_⟩
  let n : ℝ := Module.finrank ℚ K
  let logD : ℝ := Real.log |(NumberField.discr K : ℝ)|
  have hn1 : 1 ≤ n := by
    show (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ)
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hlogD_nn : 0 ≤ logD := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast this
  have hx0 : 0 < x := by linarith
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2_le : (1 / 2 : ℝ) ≤ Real.log x := by
    have he : Real.exp (1 / 2) ≤ 2 := by
      have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.le_log_iff_exp_le hx0).mpr (he.trans hx)
  let M_max : ℕ := S.sup (fun ρ => ⌊|ρ.im|⌋₊) + 1
  let band (j : ℕ) : Finset ℂ := S.filter (fun ρ => ⌊|ρ.im|⌋₊ = j)
  have hpart : ∑ ρ ∈ S, ‖(analyticOrderNatAt g ρ : ℂ) * GoldbachSmoothing.kernel x (Real.sqrt x) ρ‖ =
      ∑ j ∈ Finset.range M_max,
        ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ) * ‖GoldbachSmoothing.kernel x (Real.sqrt x) ρ‖ := by
    have hbij := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range M_max)
      (g := fun ρ => ⌊|ρ.im|⌋₊) (f := fun ρ => ‖(analyticOrderNatAt g ρ : ℂ) * GoldbachSmoothing.kernel x (Real.sqrt x) ρ‖)
      (fun ρ hρ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun ρ => ⌊|ρ.im|⌋₊) hρ)))
    rw [← hbij]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [norm_mul, Complex.norm_natCast]
  have hband_count : ∀ j : ℕ,
      (∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ)) ≤ 100 * (n * Real.log ((j : ℝ) + 10) + logD) := by
    intro j
    have hp := strip_band_zero_count K hg ((j : ℝ) + 1 / 2)
    have hn_neg := strip_band_zero_count K hg (-((j : ℝ) + 1 / 2))
    let Bpos : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ |z.im - ((j : ℝ) + 1 / 2)| ≤ 1 / 2 ∧ g z = 0}
    let Bneg : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ |z.im - (-((j : ℝ) + 1 / 2))| ≤ 1 / 2 ∧ g z = 0}
    have hsub : (band j : Set ℂ) ⊆ Bpos ∪ Bneg := by
      intro ρ hρ
      have hρf := Finset.mem_filter.mp hρ
      have hρS := hS ρ hρf.1
      have hfl1 : (j : ℝ) ≤ |ρ.im| := by rw [← hρf.2]; exact Nat.floor_le (abs_nonneg _)
      have hfl2 : |ρ.im| < (j : ℝ) + 1 := by rw [← hρf.2]; exact Nat.lt_floor_add_one _
      rcases le_total 0 ρ.im with hnn | hnp
      · left
        rw [abs_of_nonneg hnn] at hfl1 hfl2
        exact ⟨hρS.1, hρS.2.1, abs_le.mpr ⟨by linarith, by linarith⟩, hρS.2.2⟩
      · right
        rw [abs_of_nonpos hnp] at hfl1 hfl2
        exact ⟨hρS.1, hρS.2.1, abs_le.mpr ⟨by linarith, by linarith⟩, hρS.2.2⟩
    let U := hp.1.toFinset ∪ hn_neg.1.toFinset
    have hband_sub : band j ⊆ U := fun ρ hρ => by
      have := hsub hρ
      rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      exact this
    have hsupp1 : Function.support (Bpos.indicator fun z => (analyticOrderNatAt g z : ℝ)) ⊆ (U : Set ℂ) := by
      intro z hz
      rw [Finset.coe_union, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      exact Or.inl (Set.support_indicator_subset hz)
    have hsupp2 : Function.support (Bneg.indicator fun z => (analyticOrderNatAt g z : ℝ)) ⊆ (U : Set ℂ) := by
      intro z hz
      rw [Finset.coe_union, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      exact Or.inr (Set.support_indicator_subset hz)
    have hle_sum : ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ) ≤
        (∑ᶠ z, Bpos.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z) +
          (∑ᶠ z, Bneg.indicator (fun z => (analyticOrderNatAt g z : ℝ)) z) := by
      rw [finsum_eq_sum_of_support_subset _ hsupp1, finsum_eq_sum_of_support_subset _ hsupp2,
        ← Finset.sum_add_distrib]
      calc
        ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ)
          ≤ ∑ ρ ∈ band j, (Bpos.indicator (fun z => (analyticOrderNatAt g z : ℝ)) ρ +
              Bneg.indicator (fun z => (analyticOrderNatAt g z : ℝ)) ρ) := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            rcases hsub hρ with h1 | h2
            · rw [Set.indicator_of_mem h1]
              exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _)
            · rw [Set.indicator_of_mem h2]
              exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _)
        _ ≤ ∑ ρ ∈ U, (Bpos.indicator (fun z => (analyticOrderNatAt g z : ℝ)) ρ +
              Bneg.indicator (fun z => (analyticOrderNatAt g z : ℝ)) ρ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hband_sub fun _ _ _ => by
              exact add_nonneg (Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _)
                (Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _)
    have hfw_le : fieldWeight K ((j : ℝ) + 1 / 2) ≤ n * Real.log ((j : ℝ) + 10) + logD := by
      unfold fieldWeight
      have h1 : 8 + |(j : ℝ) + 1 / 2| ≤ (j : ℝ) + 10 := by
        rw [abs_of_nonneg (by positivity)]; linarith
      have hlog := Real.log_le_log (by positivity) h1
      dsimp only [n, logD]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K)]
    have hfw_neg : fieldWeight K (-((j : ℝ) + 1 / 2)) = fieldWeight K ((j : ℝ) + 1 / 2) := by
      rw [fieldWeight, fieldWeight, abs_neg]
    linarith [hp.2, hn_neg.2]
  let N : ℕ := ⌈Real.sqrt x⌉₊
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hsqx_pos).ne'
  have hsqx_le_N : Real.sqrt x ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ Real.sqrt x + 1 := (Nat.ceil_lt_add_one hsqx_pos.le).le
  have hkern_small : ∀ (j : ℕ) (ρ : ℂ), ρ ∈ band j →
      ‖GoldbachSmoothing.kernel x (Real.sqrt x) ρ‖ ≤ 8 * Real.sqrt x / ((j : ℝ) + 1) := by
    intro j ρ hρ
    have hρf := Finset.mem_filter.mp hρ
    have hρS := hS ρ hρf.1
    have hhalf : ρ.re = 1 / 2 := continuation_zeros_on_half K hg hρS.1 hρS.2.2
    have hkern := GoldbachSmoothing.norm_kernel_le hx0 hsqx_pos (s := ρ) (by linarith)
    rw [hhalf] at hkern
    have htop : (x + Real.sqrt x) ^ (1 / 2 : ℝ) ≤ 2 * Real.sqrt x := by
      have hsqx_le : Real.sqrt x ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
      rw [← Real.sqrt_eq_rpow]
      calc
        Real.sqrt (x + Real.sqrt x) ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt (by linarith)
        _ ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt x := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    have hbot : ((j : ℝ) + 1) / 4 ≤ ‖ρ‖ := by
      have hfl : (j : ℝ) ≤ |ρ.im| := by rw [← hρf.2]; exact Nat.floor_le (abs_nonneg _)
      have h1 := Complex.abs_re_le_norm ρ
      have h2 := Complex.abs_im_le_norm ρ
      rw [hhalf, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      linarith [Nat.cast_nonneg (α := ℝ) j]
    calc
      ‖GoldbachSmoothing.kernel x (Real.sqrt x) ρ‖ ≤ (x + Real.sqrt x) ^ (1 / 2 : ℝ) / ‖ρ‖ := hkern
      _ ≤ (2 * Real.sqrt x) / (((j : ℝ) + 1) / 4) :=
          div_le_div₀ (by positivity) htop (by positivity) hbot
      _ = 8 * Real.sqrt x / ((j : ℝ) + 1) := by field_simp; ring
  have hkern_large : ∀ (j : ℕ) (ρ : ℂ), 1 ≤ j → ρ ∈ band j →
      ‖GoldbachSmoothing.kernel x (Real.sqrt x) ρ‖ ≤ 12 * x / ((j : ℝ) * ((j : ℝ) + 1)) := by
    intro j ρ hj1 hρ
    have hρf := Finset.mem_filter.mp hρ
    have hρS := hS ρ hρf.1
    have hhalf : ρ.re = 1 / 2 := continuation_zeros_on_half K hg hρS.1 hρS.2.2
    have hkern := GoldbachSmoothing.norm_kernel_le_tail hx0 hsqx_pos (s := ρ)
    rw [hhalf] at hkern
    have htop : (x + Real.sqrt x) ^ (1 / 2 + 1 : ℝ) + x ^ (1 / 2 + 1 : ℝ) ≤ 6 * x * Real.sqrt x := by
      have hsqx_le : Real.sqrt x ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
      have h32 : ∀ u : ℝ, 0 ≤ u → u ^ (1 / 2 + 1 : ℝ) = u * Real.sqrt u := fun u hu => by
        rw [Real.rpow_add' hu (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm]
      rw [h32 (x + Real.sqrt x) (by positivity), h32 x hx0.le]
      have hsq2 : Real.sqrt (x + Real.sqrt x) ≤ 2 * Real.sqrt x := by
        calc
          Real.sqrt (x + Real.sqrt x) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
          _ = 2 * Real.sqrt x := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      nlinarith [Real.sqrt_nonneg x]
    have hbot1 : (j : ℝ) ≤ ‖ρ‖ := by
      have hfl : (j : ℝ) ≤ |ρ.im| := by rw [← hρf.2]; exact Nat.floor_le (abs_nonneg _)
      exact hfl.trans (Complex.abs_im_le_norm ρ)
    have hbot2 : ((j : ℝ) + 1) / 2 ≤ ‖ρ + 1‖ := by
      have hfl : (j : ℝ) ≤ |ρ.im| := by rw [← hρf.2]; exact Nat.floor_le (abs_nonneg _)
      have h1 := Complex.abs_re_le_norm (ρ + 1)
      have h2 := Complex.abs_im_le_norm (ρ + 1)
      simp [hhalf] at h1 h2
      norm_num at h1
      linarith
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
    calc
      ‖GoldbachSmoothing.kernel x (Real.sqrt x) ρ‖
        ≤ ((x + Real.sqrt x) ^ (1 / 2 + 1 : ℝ) + x ^ (1 / 2 + 1 : ℝ)) / (Real.sqrt x * ‖ρ‖ * ‖ρ + 1‖) := hkern
      _ ≤ (6 * x * Real.sqrt x) / (Real.sqrt x * (j : ℝ) * (((j : ℝ) + 1) / 2)) := by
          refine div_le_div₀ (by positivity) htop (by positivity) ?_
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hbot1 hbot2 (by positivity) (by positivity)) hsqx_pos.le
      _ = 12 * x / ((j : ℝ) * ((j : ℝ) + 1)) := by
          field_simp [hsqx_pos.ne', hj_pos.ne', (show (j : ℝ) + 1 ≠ 0 by positivity)]
          ring
  have hharm : ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 + Real.log (N : ℝ) := by
    have hgen : ∀ M : ℕ, 1 ≤ M → ∑ j ∈ Finset.range M, (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 + Real.log (M : ℝ) := by
      intro M hM
      induction M with
      | zero => omega
      | succ M ih =>
        rcases M with _ | M
        · simp
        · rw [Finset.sum_range_succ]
          have ih' := ih (by omega)
          have hstep : (1 : ℝ) / (((M + 1 : ℕ) : ℝ) + 1) ≤
              Real.log ((M + 2 : ℕ) : ℝ) - Real.log ((M + 1 : ℕ) : ℝ) := by
            have h1 := Real.one_sub_inv_le_log_of_pos (x := ((M + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) (by positivity)
            rw [Real.log_div (by positivity) (by positivity), inv_div] at h1
            have halg : 1 - ((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ) = 1 / (((M + 1 : ℕ) : ℝ) + 1) := by
              have hne : ((M + 2 : ℕ) : ℝ) ≠ 0 := by positivity
              have hcast : ((M + 1 : ℕ) : ℝ) + 1 = ((M + 2 : ℕ) : ℝ) := by push_cast; ring
              rw [hcast]; field_simp [hne]; push_cast; ring
            linarith
          linarith
    exact hgen N hN1
  let M_top : ℕ := max M_max N
  have hsub_range : Finset.range M_max ⊆ Finset.range M_top := Finset.range_mono (le_max_left _ _)
  have hlogN10_nn : 0 ≤ Real.log ((N : ℝ) + 10) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hhead : ∑ j ∈ Finset.range N,
      ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ) * ‖GoldbachSmoothing.kernel x (Real.sqrt x) ρ‖ ≤
        800 * Real.sqrt x * (n * Real.log ((N : ℝ) + 10) + logD) * (1 + Real.log (N : ℝ)) := by
    calc
      ∑ j ∈ Finset.range N,
          ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ) * ‖GoldbachSmoothing.kernel x (Real.sqrt x) ρ‖
        ≤ ∑ j ∈ Finset.range N,
            (∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ)) * (8 * Real.sqrt x / ((j : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun ρ hρ =>
            mul_le_mul_of_nonneg_left (hkern_small j ρ hρ) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range N,
            (100 * (n * Real.log ((N : ℝ) + 10) + logD)) * (8 * Real.sqrt x / ((j : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
          have hlog_le : Real.log ((j : ℝ) + 10) ≤ Real.log ((N : ℝ) + 10) :=
            Real.log_le_log (by positivity) (by linarith)
          exact mul_le_mul_of_nonneg_right
            ((hband_count j).trans (by nlinarith)) (by positivity)
      _ = 800 * Real.sqrt x * (n * Real.log ((N : ℝ) + 10) + logD) *
            ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 800 * Real.sqrt x * (n * Real.log ((N : ℝ) + 10) + logD) * (1 + Real.log (N : ℝ)) := by
          have h1 : 0 ≤ n * Real.log ((N : ℝ) + 10) + logD := add_nonneg (mul_nonneg (by linarith) hlogN10_nn) hlogD_nn
          exact mul_le_mul_of_nonneg_left hharm (by positivity)
  have htail : ∑ j ∈ Finset.Ico N M_top,
      ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ) * ‖GoldbachSmoothing.kernel x (Real.sqrt x) ρ‖ ≤
        1200 * Real.sqrt x * (n * (Real.log ((N : ℝ) + 10) + 16) + logD) := by
    calc
      ∑ j ∈ Finset.Ico N M_top,
          ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ) * ‖GoldbachSmoothing.kernel x (Real.sqrt x) ρ‖
        ≤ ∑ j ∈ Finset.Ico N M_top,
            (∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ)) * (12 * x / ((j : ℝ) * ((j : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun ρ hρ =>
            mul_le_mul_of_nonneg_left (hkern_large j ρ (le_trans hN1 (Finset.mem_Ico.mp hj).1) hρ) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.Ico N M_top,
            (100 * (n * Real.log ((j : ℝ) + 10) + logD)) * (12 * x / ((j : ℝ) * ((j : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hband_count j) (by positivity)
      _ = 1200 * x * ∑ j ∈ Finset.Ico N M_top, (n * Real.log ((j : ℝ) + 10) + logD) / ((j : ℝ) * ((j : ℝ) + 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 1200 * x * ((n * (Real.log ((N : ℝ) + 10) + 16) + logD) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (tail_sum_linear_bound (by linarith) hlogD_nn hN1 M_top) (by positivity)
      _ ≤ 1200 * x * ((n * (Real.log ((N : ℝ) + 10) + 16) + logD) / Real.sqrt x) := by
          have h1 : 0 ≤ n * (Real.log ((N : ℝ) + 10) + 16) + logD := by
            exact add_nonneg (mul_nonneg (by linarith) (by linarith)) hlogD_nn
          gcongr
      _ = 1200 * Real.sqrt x * (n * (Real.log ((N : ℝ) + 10) + 16) + logD) := by
          have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
          field_simp [hsqx_pos.ne']
          rw [sq, hsq]
  have hlogN10 : Real.log ((N : ℝ) + 10) ≤ 6 * Real.log x := by
    have hle : (N : ℝ) + 10 ≤ x ^ 6 := by
      have hsqx_le : Real.sqrt x ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
      have hx2 : 4 ≤ x ^ 2 := by nlinarith
      have hx4 : 16 ≤ x ^ 4 := by
        rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring]; nlinarith
      have hx5 : 16 * x ≤ x ^ 5 := by
        rw [show x ^ 5 = x ^ 4 * x by ring]; nlinarith
      have hx6 : 16 * x ≤ x ^ 6 := by
        rw [show x ^ 6 = x ^ 5 * x by ring]; nlinarith
      linarith
    calc
      Real.log ((N : ℝ) + 10) ≤ Real.log (x ^ 6) := Real.log_le_log (by positivity) hle
      _ = 6 * Real.log x := by rw [Real.log_pow]; norm_num
  have h1logN : 1 + Real.log (N : ℝ) ≤ 8 * Real.log x := by
    have hle : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 10) := Real.log_le_log (by positivity) (by linarith)
    linarith
  have hprod_head : (n * Real.log ((N : ℝ) + 10) + logD) * (1 + Real.log (N : ℝ)) ≤
      (n * (6 * Real.log x) + logD) * (8 * Real.log x) := by
    have h1 : n * Real.log ((N : ℝ) + 10) + logD ≤ n * (6 * Real.log x) + logD := by nlinarith
    have h3 : 0 ≤ 1 + Real.log (N : ℝ) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN1); linarith
    have h4 : 0 ≤ n * (6 * Real.log x) + logD := add_nonneg (mul_nonneg (by linarith) (by positivity)) hlogD_nn
    exact mul_le_mul h1 h1logN h3 h4
  calc
    ‖∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℂ) * GoldbachSmoothing.kernel x (Real.sqrt x) ρ‖
      ≤ ∑ ρ ∈ S, ‖(analyticOrderNatAt g ρ : ℂ) * GoldbachSmoothing.kernel x (Real.sqrt x) ρ‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.range M_max,
          ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ) * ‖GoldbachSmoothing.kernel x (Real.sqrt x) ρ‖ := hpart
    _ ≤ ∑ j ∈ Finset.range M_top,
          ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ) * ‖GoldbachSmoothing.kernel x (Real.sqrt x) ρ‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    _ = (∑ j ∈ Finset.range N,
          ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ) * ‖GoldbachSmoothing.kernel x (Real.sqrt x) ρ‖) +
        (∑ j ∈ Finset.Ico N M_top,
          ∑ ρ ∈ band j, (analyticOrderNatAt g ρ : ℝ) * ‖GoldbachSmoothing.kernel x (Real.sqrt x) ρ‖) :=
        (Finset.sum_range_add_sum_Ico _ (le_max_right _ _)).symm
    _ ≤ 800 * Real.sqrt x * (n * Real.log ((N : ℝ) + 10) + logD) * (1 + Real.log (N : ℝ)) +
        1200 * Real.sqrt x * (n * (Real.log ((N : ℝ) + 10) + 16) + logD) := add_le_add hhead htail
    _ ≤ 800 * Real.sqrt x * ((n * (6 * Real.log x) + logD) * (8 * Real.log x)) +
        1200 * Real.sqrt x * (n * (6 * Real.log x + 32 * Real.log x) + logD) := by
        have ht1 : 800 * Real.sqrt x * (n * Real.log ((N : ℝ) + 10) + logD) * (1 + Real.log (N : ℝ)) ≤
            800 * Real.sqrt x * ((n * (6 * Real.log x) + logD) * (8 * Real.log x)) := by
          rw [mul_assoc (800 * Real.sqrt x)]
          exact mul_le_mul_of_nonneg_left hprod_head (by positivity)
        have ht2 : 1200 * Real.sqrt x * (n * (Real.log ((N : ℝ) + 10) + 16) + logD) ≤
            1200 * Real.sqrt x * (n * (6 * Real.log x + 32 * Real.log x) + logD) := by
          gcongr
          linarith
        linarith
    _ ≤ 200000 * Real.sqrt x * Real.log x * (n * Real.log x + logD) := by
        have hlog_sq : Real.log x ≤ 2 * (Real.log x * Real.log x) := by nlinarith [hlog2_le]
        have hterm_n : 45600 * n * Real.log x ≤ 91200 * (n * (Real.log x * Real.log x)) := by
          have := mul_le_mul_of_nonneg_left hlog_sq (by linarith : 0 ≤ 45600 * n)
          linarith
        have hinner : 800 * ((n * (6 * Real.log x) + logD) * (8 * Real.log x)) +
            1200 * (n * (6 * Real.log x + 32 * Real.log x) + logD) ≤
            200000 * Real.log x * (n * Real.log x + logD) := by
          nlinarith [hterm_n, hlog2_le, hn1, hlogD_nn]
        calc
          800 * Real.sqrt x * ((n * (6 * Real.log x) + logD) * (8 * Real.log x)) +
              1200 * Real.sqrt x * (n * (6 * Real.log x + 32 * Real.log x) + logD)
            = Real.sqrt x * (800 * ((n * (6 * Real.log x) + logD) * (8 * Real.log x)) +
                1200 * (n * (6 * Real.log x + 32 * Real.log x) + logD)) := by ring
          _ ≤ Real.sqrt x * (200000 * Real.log x * (n * Real.log x + logD)) :=
              mul_le_mul_of_nonneg_left hinner hsqx_pos.le
          _ = 200000 * Real.sqrt x * Real.log x * (n * Real.log x + logD) := by ring

end ContourBounds

section ChebyshevPsi

/-- Main explicit-formula Chebyshev `ψ_K(X)` estimate, uniform in `K` and `X ≥ 2`,
with linear dependence on `log |discr K|`. -/
theorem chebyshev_psi_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K] (X : ℕ), 2 ≤ X →
      |∑ m ∈ Finset.range (X + 1), idealVonMangoldt K m - (X : ℝ)| ≤
        C * Real.sqrt X * Real.log X *
          ((Module.finrank ℚ K : ℝ) * Real.log X + Real.log |(NumberField.discr K : ℝ)|) := by
  obtain ⟨C_L, hCL, hL_bd⟩ := left_vertical_integral_linear_bound
  obtain ⟨C_Z, hCZ, hZ_bd⟩ := zero_sum_linear_bound
  let C : ℝ := C_L + C_Z + 10
  refine ⟨C, by positivity, fun K _ _ X hX => ?_⟩
  have _ : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  obtain ⟨g, hg⟩ := exists_of_trivialL K
  let x : ℝ := (X : ℝ)
  have hx2 : 2 ≤ x := by show (2 : ℝ) ≤ (X : ℝ); exact_mod_cast hX
  have hx0 : 0 < x := by linarith
  let h : ℝ := Real.sqrt x
  have hh0 : 0 < h := Real.sqrt_pos.mpr hx0
  let n : ℝ := Module.finrank ℚ K
  let D : ℝ := |(NumberField.discr K : ℝ)|
  let logD : ℝ := Real.log D
  have hn1 : 1 ≤ n := by
    show (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ)
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hD1 : 1 ≤ D := by
    show (1 : ℝ) ≤ |(NumberField.discr K : ℝ)|
    have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast this
  have hlogD_nn : 0 ≤ logD := Real.log_nonneg hD1
  have hlog2_le : (1 / 2 : ℝ) ≤ Real.log x := by
    have he : Real.exp (1 / 2) ≤ 2 := by
      have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.le_log_iff_exp_le hx0).mpr (he.trans hx2)
  -- Step 1: Smoothed Mellin inversion on `Re(s) = 2`.
  let a : ℕ → ℂ := fun m => (idealVonMangoldt K m : ℂ)
  have ha0 : a 0 = 0 := by simp [a, idealVonMangoldt_zero]
  have hAbs : Summable fun m => ‖LSeries.term a (2 : ℂ) m‖ :=
    (LSeriesSummable_idealVonMangoldt K (s := (2 : ℂ)) (by simp)).norm
  have hmellin := GoldbachSmoothing.cutoff_tsum_eq_vertical a ha0 hx0 hh0 (by norm_num : (0 : ℝ) < 2) hAbs
  simp only [Complex.ofReal_ofNat] at hmellin
  let f : ℂ → ℂ := fun z => (-logDeriv g z + 1 / (z - 1)) * GoldbachSmoothing.kernel x h z
  have hf_eq_right : (fun t : ℝ => LSeries a ((2 : ℂ) + (t : ℂ) * Complex.I) *
      GoldbachSmoothing.kernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)) =
      fun t : ℝ => f ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    funext t
    dsimp only [f, a]
    rw [LSeries_idealVonMangoldt_eq K hg (by simp)]
  have hf_int : Integrable (fun t : ℝ => f ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    rw [← hf_eq_right]
    have h2c : (((2 : ℝ) : ℂ)) = (2 : ℂ) := by norm_num
    simpa only [h2c] using
      GoldbachSmoothing.integrable_LSeries_mul_kernel a hx0 hh0 (by norm_num : (0 : ℝ) < 2) hAbs
  -- Step 2: Good height sequences for horizontal contours.
  let P : ℝ → Prop := fun u =>
    (∀ z : ℂ, 0 < z.re → z.re < 1 → g z = 0 → z.im ≠ u) ∧
    ∀ σ ∈ Icc (9 / 20 : ℝ) 2,
      ‖-logDeriv g ((σ : ℂ) + (u : ℂ) * Complex.I) +
          1 / (((σ : ℂ) + (u : ℂ) * Complex.I) - 1)‖ ≤
        500000 * fieldWeight K u ^ 2
  obtain ⟨lower, upper, _, hSign, hP, hLowerBot, hUpperTop, hLowerAbs, hUpperAbs⟩ :=
    Goldbach.exists_height_sequences P (fun T hT => exists_good_height_horizontal K hg T hT)
  -- Step 3: Rectangular residue identity for each `k : ℕ`.
  let Rbox (k : ℕ) : Set ℂ := Icc (9 / 20 : ℝ) 2 ×ℂ Icc (lower k) (upper k)
  have hS_exists (k : ℕ) : ∃ S : Finset ℂ,
      (∀ z ∈ Rbox k, g z = 0 ↔ z ∈ S) ∧
      (∀ ρ ∈ S, (9 / 20 : ℝ) < ρ.re ∧ ρ.re < 2 ∧ lower k < ρ.im ∧ ρ.im < upper k) ∧
      (∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 ∧ g ρ = 0) := by
    have hfin : {z ∈ Rbox k | g z = 0}.Finite := by
      let J : Finset ℤ := Finset.Icc (⌊lower k⌋ - 1) (⌈upper k⌉ + 1)
      have hcov : {z ∈ Rbox k | g z = 0} ⊆ ⋃ j ∈ (J : Set ℤ),
          {z | 0 < z.re ∧ z.re < 1 ∧ |z.im - (j : ℝ)| ≤ 1 / 2 ∧ g z = 0} := by
        intro z ⟨hzbox, hgz⟩
        have hzre := (Complex.mem_reProdIm.mp hzbox).1
        have hzim := (Complex.mem_reProdIm.mp hzbox).2
        have hhalf : z.re = 1 / 2 := continuation_zeros_on_half K hg (by linarith [hzre.1]) hgz
        let j : ℤ := ⌊z.im + 1 / 2⌋
        refine Set.mem_biUnion (x := j) ?_ ⟨by linarith, by linarith, ?_, hgz⟩
        · rw [Finset.mem_coe, Finset.mem_Icc]
          have h1 : (⌊lower k⌋ : ℝ) - 1 ≤ (j : ℝ) := by
            have := Int.floor_le (lower k)
            have := Int.lt_floor_add_one (z.im + 1 / 2)
            linarith [hzim.1]
          have h2 : (j : ℝ) ≤ (⌈upper k⌉ : ℝ) + 1 := by
            have := Int.le_ceil (upper k)
            have := Int.floor_le (z.im + 1 / 2)
            linarith [hzim.2]
          constructor
          · exact_mod_cast (show ((⌊lower k⌋ - 1 : ℤ) : ℝ) ≤ (j : ℝ) by push_cast; linarith)
          · exact_mod_cast (show (j : ℝ) ≤ ((⌈upper k⌉ + 1 : ℤ) : ℝ) by push_cast; linarith)
        · rw [abs_le]
          have h1 := Int.floor_le (z.im + 1 / 2)
          have h2 := Int.lt_floor_add_one (z.im + 1 / 2)
          constructor <;> linarith
      exact (J.finite_toSet.biUnion fun j _ => (strip_band_zero_count K hg (j : ℝ)).1).subset hcov
    refine ⟨hfin.toFinset, fun z hz => by simp [hz], ?_, ?_⟩
    · intro ρ hρ
      have hρm := (hfin.mem_toFinset.mp hρ)
      have hρbox := Complex.mem_reProdIm.mp hρm.1
      have hhalf : ρ.re = 1 / 2 := continuation_zeros_on_half K hg (by linarith [hρbox.1.1]) hρm.2
      have hne_l : ρ.im ≠ lower k := (hP k).1.1 ρ (by linarith) (by linarith) hρm.2
      have hne_u : ρ.im ≠ upper k := (hP k).2.1 ρ (by linarith) (by linarith) hρm.2
      exact ⟨by linarith, by linarith,
        lt_of_le_of_ne hρbox.2.1 (Ne.symm hne_l), lt_of_le_of_ne hρbox.2.2 hne_u⟩
    · intro ρ hρ
      have hρm := (hfin.mem_toFinset.mp hρ)
      have hρbox := Complex.mem_reProdIm.mp hρm.1
      have hhalf : ρ.re = 1 / 2 := continuation_zeros_on_half K hg (by linarith [hρbox.1.1]) hρm.2
      exact ⟨by linarith, by linarith, hρm.2⟩
  choose S hS_iff hS_int hS_strip using hS_exists
  let L_seq : ℕ → ℂ := fun k =>
    ∫ y : ℝ in lower k..upper k, f (((9 / 20 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  let Z_seq : ℕ → ℂ := fun k =>
    ∑ ρ ∈ S k, (analyticOrderNatAt g ρ : ℂ) * GoldbachSmoothing.kernel x h ρ
  let H_seq : ℕ → ℂ := fun k =>
    Complex.I * ((∫ σ : ℝ in (9 / 20 : ℝ)..2, f ((σ : ℂ) + (lower k : ℂ) * Complex.I)) -
      ∫ σ : ℝ in (9 / 20 : ℝ)..2, f ((σ : ℂ) + (upper k : ℂ) * Complex.I))
  have hrect : ∀ k : ℕ,
      (∫ y : ℝ in lower k..upper k, f ((2 : ℂ) + (y : ℂ) * Complex.I)) =
        L_seq k + (2 * Real.pi) • (GoldbachSmoothing.kernel x h 1 - Z_seq k) + H_seq k := by
    intro k
    have hK_ana : AnalyticOnNhd ℂ (GoldbachSmoothing.kernel x h) (Rbox k) := fun z hz =>
      GoldbachSmoothing.kernel_analytic hx0 hh0 z (by
        show 0 < z.re
        linarith [(Complex.mem_reProdIm.mp hz).1.1])
    have hord (ρ : ℂ) (_ : ρ ∈ S k) : analyticOrderAt g ρ ≠ ⊤ :=
      (show AnalyticOnNhd ℂ g Set.univ from fun w _ => hg.entire.analyticAt w).analyticOrderAt_ne_top_of_isPreconnected
        isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ ρ)
        (by rw [(hg.entire.analyticAt 1).analyticOrderAt_eq_zero.mpr hg.one_ne_zero]; exact ENat.zero_ne_top)
    have hres := Goldbach.rectBoundaryIntegral_neg_logDeriv_add_pole_mul (a := 9 / 20) (b := 2)
      (c := lower k) (d := upper k) g (GoldbachSmoothing.kernel x h) (S k) 1
      (by norm_num) (by norm_num) (hSign k).1 (hSign k).2
      (fun z _ => hg.entire.analyticAt z) hK_ana (hS_iff k) (hS_int k) hord hg.one_ne_zero
    have hright := Goldbach.right_vertical_integral_of_rect hres
    simpa only [f, L_seq, Z_seq, H_seq, one_mul, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_ofNat] using hright
  -- Step 4: Horizontal integrals vanish as `k → ∞`.
  have hH_zero : Tendsto H_seq atTop (𝓝 0) := by
    let A_h : ℝ := 500000 * (3 * n + 1) ^ 2
    have hfw_log (u : ℝ) : fieldWeight K u ≤ (3 * n + 1) * Real.log (2 * D * (2 + |u|)) := by
      unfold fieldWeight
      have h8 : 8 + |u| ≤ (2 * (2 + |u|)) ^ 2 := by nlinarith [abs_nonneg u]
      have h2D : 2 * (2 + |u|) ≤ 2 * D * (2 + |u|) := by nlinarith [abs_nonneg u]
      have hlog1 : Real.log (8 + |u|) ≤ 2 * Real.log (2 * D * (2 + |u|)) := by
        calc
          Real.log (8 + |u|) ≤ Real.log ((2 * (2 + |u|)) ^ 2) := Real.log_le_log (by positivity) h8
          _ = 2 * Real.log (2 * (2 + |u|)) := by rw [Real.log_pow]; norm_num
          _ ≤ 2 * Real.log (2 * D * (2 + |u|)) := by gcongr
      have hlog2 : logD ≤ Real.log (2 * D * (2 + |u|)) :=
        Real.log_le_log (by positivity) (by nlinarith [abs_nonneg u])
      have hlog_nn : 0 ≤ Real.log (2 * D * (2 + |u|)) := Real.log_nonneg (by nlinarith [abs_nonneg u])
      dsimp only [n, D, logD]
      nlinarith
    have hbound_h (u : ℝ) (hu : P u) : ∀ σ ∈ Icc (9 / 20 : ℝ) 2,
        ‖-logDeriv g ((σ : ℂ) + (u : ℂ) * Complex.I) +
            1 / (((σ : ℂ) + (u : ℂ) * Complex.I) - 1)‖ ≤
          A_h * Real.log (2 * D * (2 + |u|)) ^ 2 := by
      intro σ hσ
      calc
        ‖-logDeriv g ((σ : ℂ) + (u : ℂ) * Complex.I) +
            1 / (((σ : ℂ) + (u : ℂ) * Complex.I) - 1)‖
          ≤ 500000 * fieldWeight K u ^ 2 := hu.2 σ hσ
        _ ≤ 500000 * ((3 * n + 1) * Real.log (2 * D * (2 + |u|))) ^ 2 := by
            gcongr; exact fieldWeight_nonneg K u; exact hfw_log u
        _ = A_h * Real.log (2 * D * (2 + |u|)) ^ 2 := by dsimp only [A_h]; ring
    have hbot := Goldbach.tendsto_horizontal_kernel_integral_zero (a := 9 / 20) (q := D) (A := A_h)
      hx2 hh0 (by norm_num) hD1 (by positivity) (fun z => -logDeriv g z + 1 / (z - 1))
      lower hLowerAbs (Filter.Eventually.of_forall fun k => hbound_h (lower k) (hP k).1)
    have htop := Goldbach.tendsto_horizontal_kernel_integral_zero (a := 9 / 20) (q := D) (A := A_h)
      hx2 hh0 (by norm_num) hD1 (by positivity) (fun z => -logDeriv g z + 1 / (z - 1))
      upper hUpperAbs (Filter.Eventually.of_forall fun k => hbound_h (upper k) (hP k).2)
    simpa only [H_seq, f, sub_self, mul_zero] using (hbot.sub htop).const_mul Complex.I
  -- Step 5: Combine contour bounds via `vertical_contour_error_le` and remove smoothing.
  have hcontour := Goldbach.vertical_contour_error_le hf_int hLowerBot hUpperTop hH_zero
    (Filter.Eventually.of_forall hrect)
    (Lbound := C_L * h * (n + logD))
    (Filter.Eventually.of_forall fun k => hL_bd K hg x (lower k) (upper k) hx2 (le_trans (hSign k).1.le (hSign k).2.le))
    (Zbound := C_Z * h * Real.log x * (n * Real.log x + logD))
    (Filter.Eventually.of_forall fun k => hZ_bd K hg x (S k) hx2 (hS_strip k))
  rw [← hf_eq_right, ← hmellin, GoldbachSmoothing.kernel_at_one hh0] at hcontour
  have hsmooth := GoldbachSmoothing.norm_cutoff_sub_sharp a X hh0 (M := n * Real.log (2 * x)) (by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith); positivity) (fun m hm => by
      dsimp only [a]
      rw [Complex.norm_real, Real.norm_of_nonneg (idealVonMangoldt_nonneg K m)]
      by_cases hm0 : m = 0
      · subst hm0; rw [idealVonMangoldt_zero]
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith); positivity
      · calc
          idealVonMangoldt K m ≤ n * Λ m := idealVonMangoldt_le_finrank_mul_vonMangoldt K m
          _ ≤ n * Real.log (m : ℝ) := mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log (by positivity)
          _ ≤ n * Real.log (2 * x) := by
              have hsq_le : h ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
              exact mul_le_mul_of_nonneg_left
                (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)) (by linarith)) (by positivity))
  have hsharp_diff : ‖(∑ m ∈ Finset.range (X + 1), a m) - (x : ℂ)‖ ≤
      ‖(∑' m, a m * GoldbachSmoothing.cutoff x h m) - ((x + h / 2 : ℝ) : ℂ)‖ +
        ‖(∑' m, a m * GoldbachSmoothing.cutoff x h m) - ∑ m ∈ Finset.range (X + 1), a m‖ + h / 2 := by
    have heq : (∑ m ∈ Finset.range (X + 1), a m) - (x : ℂ) =
        ((∑' m, a m * GoldbachSmoothing.cutoff x h m) - ((x + h / 2 : ℝ) : ℂ)) -
          ((∑' m, a m * GoldbachSmoothing.cutoff x h m) - ∑ m ∈ Finset.range (X + 1), a m) +
          ((h / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [heq]
    calc
      ‖((∑' m, a m * GoldbachSmoothing.cutoff x h m) - ((x + h / 2 : ℝ) : ℂ)) -
          ((∑' m, a m * GoldbachSmoothing.cutoff x h m) - ∑ m ∈ Finset.range (X + 1), a m) +
          ((h / 2 : ℝ) : ℂ)‖
        ≤ ‖((∑' m, a m * GoldbachSmoothing.cutoff x h m) - ((x + h / 2 : ℝ) : ℂ)) -
            ((∑' m, a m * GoldbachSmoothing.cutoff x h m) - ∑ m ∈ Finset.range (X + 1), a m)‖ +
          ‖((h / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖(∑' m, a m * GoldbachSmoothing.cutoff x h m) - ((x + h / 2 : ℝ) : ℂ)‖ +
          ‖(∑' m, a m * GoldbachSmoothing.cutoff x h m) - ∑ m ∈ Finset.range (X + 1), a m‖ + h / 2 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          linarith [norm_sub_le ((∑' m, a m * GoldbachSmoothing.cutoff x h m) - ((x + h / 2 : ℝ) : ℂ))
            ((∑' m, a m * GoldbachSmoothing.cutoff x h m) - ∑ m ∈ Finset.range (X + 1), a m)]
  have hcast_lhs : |∑ m ∈ Finset.range (X + 1), idealVonMangoldt K m - x| =
      ‖(∑ m ∈ Finset.range (X + 1), a m) - (x : ℂ)‖ := by
    have heq : (∑ m ∈ Finset.range (X + 1), a m) - (x : ℂ) =
        (((∑ m ∈ Finset.range (X + 1), idealVonMangoldt K m - x : ℝ)) : ℂ) := by
      simp [a]
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  have hlog2x : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    linarith [Real.log_le_log (by norm_num) hx2]
  have h2pi_ge : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hL_term : (1 / (2 * Real.pi)) * (C_L * h * (n + logD)) ≤
      C_L * h * Real.log x * (n * Real.log x + logD) := by
    have hdiv : (1 / (2 * Real.pi)) * (C_L * h * (n + logD)) ≤ C_L * h * ((n + logD) / 4) := by
      have h4pi : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      rw [show (1 / (2 * Real.pi)) * (C_L * h * (n + logD)) = C_L * h * ((n + logD) / (2 * Real.pi)) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by linarith) (by norm_num) h4pi) (by positivity)
    have hlog_sq : (1 / 4 : ℝ) ≤ Real.log x * Real.log x := by nlinarith [hlog2_le]
    have hinner : (n + logD) / 4 ≤ Real.log x * (n * Real.log x + logD) := by
      have hn_part : n / 4 ≤ n * (Real.log x * Real.log x) := by nlinarith [hlog_sq, hn1]
      have hD_part : logD / 4 ≤ Real.log x * logD := by nlinarith [hlog2_le, hlogD_nn]
      linarith
    calc
      (1 / (2 * Real.pi)) * (C_L * h * (n + logD))
        ≤ C_L * h * ((n + logD) / 4) := hdiv
      _ ≤ C_L * h * (Real.log x * (n * Real.log x + logD)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = C_L * h * Real.log x * (n * Real.log x + logD) := by ring
  rw [hcast_lhs]
  calc
    ‖(∑ m ∈ Finset.range (X + 1), a m) - (x : ℂ)‖
      ≤ ((1 / (2 * Real.pi)) * (C_L * h * (n + logD)) +
          C_Z * h * Real.log x * (n * Real.log x + logD)) + h * (n * Real.log (2 * x)) + h / 2 := by
        linarith [hsharp_diff, hcontour, hsmooth]
    _ ≤ C_L * h * Real.log x * (n * Real.log x + logD) +
        C_Z * h * Real.log x * (n * Real.log x + logD) +
        h * (n * (2 * Real.log x)) + h / 2 := by
        have h1 : h * (n * Real.log (2 * x)) ≤ h * (n * (2 * Real.log x)) := by gcongr
        linarith [hL_term, h1]
    _ ≤ C * Real.sqrt X * Real.log X *
        ((Module.finrank ℚ K : ℝ) * Real.log X + Real.log |(NumberField.discr K : ℝ)|) := by
        have hinner : C_L * Real.log x * (n * Real.log x + logD) +
            C_Z * Real.log x * (n * Real.log x + logD) + n * (2 * Real.log x) + 1 / 2 ≤
            C * Real.log x * (n * Real.log x + logD) := by
          have hlog_sq : Real.log x ≤ 2 * (Real.log x * Real.log x) := by nlinarith [hlog2_le]
          have h14 : (1 / 4 : ℝ) ≤ Real.log x * Real.log x := by nlinarith [hlog2_le]
          have h10 : n * (2 * Real.log x) + 1 / 2 ≤ 10 * Real.log x * (n * Real.log x + logD) := by
            have ha : n * (2 * Real.log x) ≤ 4 * (n * (Real.log x * Real.log x)) := by
              have := mul_le_mul_of_nonneg_left hlog_sq (by linarith : 0 ≤ 2 * n)
              linarith
            have hb : (1 / 2 : ℝ) ≤ 6 * (n * (Real.log x * Real.log x)) := by
              have h1 : (1 / 4 : ℝ) ≤ n * (Real.log x * Real.log x) := by nlinarith [h14, hn1]
              linarith
            have hc : 0 ≤ 10 * Real.log x * logD := by nlinarith [hlog2_le, hlogD_nn]
            linarith
          dsimp only [C]
          linarith
        calc
          C_L * h * Real.log x * (n * Real.log x + logD) +
              C_Z * h * Real.log x * (n * Real.log x + logD) +
              h * (n * (2 * Real.log x)) + h / 2
            = h * (C_L * Real.log x * (n * Real.log x + logD) +
                C_Z * Real.log x * (n * Real.log x + logD) + n * (2 * Real.log x) + 1 / 2) := by ring
          _ ≤ h * (C * Real.log x * (n * Real.log x + logD)) :=
              mul_le_mul_of_nonneg_left hinner hh0.le
          _ = C * Real.sqrt X * Real.log X *
                ((Module.finrank ℚ K : ℝ) * Real.log X + Real.log |(NumberField.discr K : ℝ)|) := by
              dsimp only [h, x, n, D, logD]; ring

end ChebyshevPsi

end Beal55Split
