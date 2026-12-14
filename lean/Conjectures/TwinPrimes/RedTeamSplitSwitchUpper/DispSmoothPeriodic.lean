import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPoisson
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.TwoFactorSmoothDiag

section PartDispSmoothMean

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

open SwitchSqrt

noncomputable section

lemma card_shifted_progression_le_three (S : Finset ℕ) (a d : ℕ) (μ : ℤ) (hd : 0 < d)
    (hS : ∀ m ∈ S, a ≤ m ∧ m - a < 3 * d ∧ (m : ℤ) ≡ μ [ZMOD (d : ℤ)]) :
    S.card ≤ 3 := by
  have h := card_le_card_of_injOn (s := S) (t := range 3) (fun m => (m - a) / d) ?_ ?_
  · simpa using h
  · intro m hm
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (hS m hm).2.1)
  · intro m hm n hn hq
    obtain ⟨ham, _, hmμ⟩ := hS m hm
    obtain ⟨han, _, hnμ⟩ := hS n hn
    have hmod : m ≡ n [MOD d] := Int.natCast_modEq_iff.mp (hmμ.trans hnμ.symm)
    have hsub := Nat.ModEq.sub ham han hmod (Nat.ModEq.refl a)
    have hrem : (m - a) % d = (n - a) % d := hsub
    have hdiv₁ := Nat.div_add_mod (m - a) d
    have hdiv₂ := Nat.div_add_mod (n - a) d
    change (m - a) / d = (n - a) / d at hq
    rw [hq, hrem, hdiv₂] at hdiv₁
    omega

/-- Replacing a smooth progression count by its zero-frequency term costs a
uniform constant, for every positive modulus. -/
theorem finite_bump_progression_mean :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d N M : ℕ) (μ : ℤ) (M₀ : ℝ), 1 ≤ d → 1 ≤ M → 0 ≤ M₀ →
        M₀ + 3 * (M : ℝ) ≤ N →
        ‖(∑ m ∈ (Icc 1 N).filter (fun m : ℕ => (m : ℤ) ≡ μ [ZMOD (d : ℤ)]),
            bumpC (((m : ℝ) - M₀) / M)) -
          ((M / (d : ℝ) : ℝ) : ℂ) * bumpHat 0‖ ≤ C := by
  obtain ⟨C, hC, hPoisson⟩ := finite_poisson_bump 0
  refine ⟨max C 5, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
  intro d N M μ M₀ hd hM hM₀ hN
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hsmall : d ≤ M
  · have hh := hPoisson d N 0 μ M₀ (M : ℝ) hd hM₀ hMR hN
    norm_num [eC_zero] at hh
    simp only [Complex.ofReal_div, Complex.ofReal_natCast]
    refine hh.trans ?_
    calc
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one hMR).mpr (by exact_mod_cast hsmall)) hC.le
      _ ≤ _ := by simpa only [mul_one] using le_max_left C (5 : ℝ)
  · let a : ℕ := ⌈M₀⌉₊
    let R := (Icc 1 N).filter (fun m : ℕ => (m : ℤ) ≡ μ [ZMOD (d : ℤ)])
    let S := R.filter (fun m : ℕ => bumpC (((m : ℝ) - M₀) / M) ≠ 0)
    have hS : ∀ m ∈ S, a ≤ m ∧ m - a < 3 * d ∧ (m : ℤ) ≡ μ [ZMOD (d : ℤ)] := by
      intro m hm
      obtain ⟨hmR, hmnon⟩ := mem_filter.mp hm
      have hleft : 1 / 2 < ((m : ℝ) - M₀) / M := by
        by_contra! h
        exact hmnon (by simp [bumpC, bumpFun_eq_zero_of_le h])
      have hright : ((m : ℝ) - M₀) / M < 5 / 2 := by
        by_contra! h
        exact hmnon (by simp [bumpC, bumpFun_eq_zero_of_ge h])
      have ham : a ≤ m := by
        exact Nat.ceil_le.mpr (by have := (lt_div_iff₀ hMR).mp hleft; linarith)
      have hma : (m : ℝ) - a < 3 * (d : ℝ) := by
        have hdM : (M : ℝ) < d := by exact_mod_cast (lt_of_not_ge hsmall)
        have haR : M₀ ≤ (a : ℝ) := Nat.le_ceil _
        have := (div_lt_iff₀ hMR).mp hright
        linarith
      refine ⟨ham, ?_, (mem_filter.mp hmR).2⟩
      exact_mod_cast (by rw [Nat.cast_sub ham, Nat.cast_mul, Nat.cast_ofNat]; exact hma :
        ((m - a : ℕ) : ℝ) < ((3 * d : ℕ) : ℝ))
    have hcard : S.card ≤ 3 := card_shifted_progression_le_three S a d μ hd hS
    have hsum : (∑ m ∈ R, bumpC (((m : ℝ) - M₀) / M)) =
        ∑ m ∈ S, bumpC (((m : ℝ) - M₀) / M) := by
      rw [show S = R.filter _ from rfl, sum_filter (s := R)]
      apply sum_congr rfl
      intro m _
      split_ifs with h
      · rfl
      · exact not_not.mp h
    have hsumNorm : ‖∑ m ∈ R, bumpC (((m : ℝ) - M₀) / M)‖ ≤ 3 := by
      rw [hsum]
      calc
        _ ≤ ∑ m ∈ S, ‖bumpC (((m : ℝ) - M₀) / M)‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ S, (1 : ℝ) := by
          apply sum_le_sum
          intro m _
          rw [bumpC, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
          exact bumpFun_le_one _
        _ ≤ 3 := by simp only [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcard
    have hmainNorm : ‖((M / (d : ℝ) : ℝ) : ℂ) * bumpHat 0‖ ≤ 2 := by
      obtain ⟨c, hc₁, hc₂, hc⟩ := bumpHat_zero_real
      have hratio : (M : ℝ) / d ≤ 1 := (div_le_one hdR).mpr (by
        exact_mod_cast (lt_of_not_ge hsmall).le)
      rw [norm_mul, hc, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith : 0 ≤ c)]
      exact (mul_le_mul hratio hc₂ (by linarith) zero_le_one).trans_eq (one_mul _)
    exact (norm_sub_le _ _).trans ((add_le_add hsumNorm hmainNorm).trans ((show (3 : ℝ) + 2 ≤ 5 by norm_num).trans (le_max_right C 5)))

theorem finite_bump_unshifted_mean :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d M : ℕ) (μ : ℤ), 1 ≤ d → 1 ≤ M →
        ‖(∑ m ∈ (Icc 1 (3 * M)).filter (fun m : ℕ => (m : ℤ) ≡ μ [ZMOD (d : ℤ)]),
            bumpC ((m : ℝ) / M)) - ((M / (d : ℝ) : ℝ) : ℂ) * bumpHat 0‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := finite_bump_progression_mean
  refine ⟨C, hC, ?_⟩
  intro d M μ hd hM
  have hb := h d (3 * M) M μ 0 hd hM le_rfl (by push_cast; ring_nf; exact le_rfl)
  simpa only [sub_zero] using hb

end

end TwinSwitch.Disp

end PartDispSmoothMean

section PartDispSmoothPeriodic

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

open SwitchSqrt

noncomputable section

lemma sum_multiples_periodic (S : Finset ℕ) (B A : ℕ → ℂ) (e f : ℕ)
    (he : 0 < e) (hf : 0 < f) :
    (∑ m ∈ S.filter (fun m => e ∣ m), B m * A (m % f)) =
      ∑ a ∈ range f, A ((e * a) % f) *
        ∑ m ∈ S.filter (fun m => m ≡ e * a [MOD e * f]), B m := by
  let T := S.filter (fun m => e ∣ m)
  let q (m : ℕ) := m / e % f
  have hm : ∀ m ∈ T, q m ∈ range f := by
    intro m _
    exact mem_range.mpr (Nat.mod_lt _ hf)
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro a ha
  have haf := mem_range.mp ha
  have hset : T.filter (fun m => q m = a) =
      S.filter (fun m => m ≡ e * a [MOD e * f]) := by
    ext m
    simp only [T, mem_filter]
    constructor
    · rintro ⟨⟨hmS, ⟨k, rfl⟩⟩, hquot⟩
      have hq' : k % f = a := by simpa [q, Nat.mul_div_cancel_left _ he] using hquot
      have hmod : k ≡ a [MOD f] := hq'.trans (Nat.mod_eq_of_lt haf).symm
      exact ⟨hmS, hmod.mul_left' e⟩
    · rintro ⟨hmS, hm⟩
      have hed : e ∣ m := (hm.dvd_iff (dvd_mul_right e f)).mpr (dvd_mul_right e a)
      obtain ⟨k, rfl⟩ := hed
      refine ⟨⟨hmS, dvd_mul_right e k⟩, ?_⟩
      have hm' := Nat.ModEq.mul_left_cancel' he.ne' hm
      change k % f = a % f at hm'
      have hq' : k % f = a := Eq.trans hm' (Nat.mod_eq_of_lt haf)
      simpa [q, Nat.mul_div_cancel_left _ he] using hq'
  rw [hset, mul_sum]
  apply sum_congr rfl
  intro m hm
  have hmod := (mem_filter.mp hm).2.of_dvd (dvd_mul_left f e)
  change m % f = (e * a) % f at hmod
  rw [hmod, mul_comm]

lemma sum_coprime_mobius (S : Finset ℕ) (w : ℕ) (hw : 1 ≤ w) (B : ℕ → ℂ) :
    (∑ m ∈ S.filter (fun m => Nat.Coprime m w), B m) =
      ∑ e ∈ w.divisors, (ArithmeticFunction.moebius e : ℂ) *
        ∑ m ∈ S.filter (fun m => e ∣ m), B m := by
  calc
    _ = ∑ m ∈ S, B m *
        ∑ e ∈ w.divisors, if e ∣ m then (ArithmeticFunction.moebius e : ℂ) else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro m _
      rw [WeakChen17693.sum_moebius_divisors_gcd_eq hw]
      split_ifs <;> simp
    _ = _ := by
      simp_rw [mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [sum_filter]
      apply sum_congr rfl
      intro m _
      split_ifs <;> ring

lemma card_range_modEq_of_dvd {N d : ℕ} (hd : 0 < d) (h : d ∣ N) (a : ℕ) :
    ((range N).filter (fun m => m ≡ a [MOD d])).card = N / d := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hd a,
    Nat.mod_eq_zero_of_dvd h]
  simp

/-- The arithmetic average obtained by Möbius inversion of a periodic weight
on the integers coprime to a fixed modulus. -/
def coprimePeriodicMean (w f : ℕ) (A : ℕ → ℂ) : ℂ :=
  ∑ e ∈ w.divisors, (ArithmeticFunction.moebius e : ℂ) *
    (((e * f : ℕ) : ℂ)⁻¹ * ∑ a ∈ range f, A ((e * a) % f))

/-- Smooth averaging of a periodic weight over the units has error bounded by
the period times the number of divisors of the coprimality modulus. -/
theorem norm_bump_coprime_periodic_mean :
    ∃ C : ℝ, 0 < C ∧
      ∀ (w f N M : ℕ) (M₀ K : ℝ) (A : ℕ → ℂ),
        1 ≤ w → 1 ≤ f → 1 ≤ M → 0 ≤ M₀ → M₀ + 3 * (M : ℝ) ≤ N →
        0 ≤ K → (∀ a < f, ‖A a‖ ≤ K) →
        ‖(∑ m ∈ (Icc 1 N).filter (fun m => Nat.Coprime m w),
          bumpC (((m : ℝ) - M₀) / M) * A (m % f)) -
          (M : ℂ) * bumpHat 0 * coprimePeriodicMean w f A‖ ≤
          C * K * (f : ℝ) * w.divisors.card := by
  obtain ⟨C, hC, hmean⟩ := finite_bump_progression_mean
  refine ⟨C, hC, ?_⟩
  intro w f N M M₀ K A hw hf hM hM₀ hN hK hA
  let B (m : ℕ) := bumpC (((m : ℝ) - M₀) / M)
  let P (e a : ℕ) :=
    ∑ m ∈ (Icc 1 N).filter (fun m => m ≡ e * a [MOD e * f]), B m
  let G (e : ℕ) := ((M / ((e * f : ℕ) : ℝ) : ℝ) : ℂ) * bumpHat 0
  have hsplit : (∑ m ∈ (Icc 1 N).filter (fun m => Nat.Coprime m w), B m * A (m % f)) =
      ∑ e ∈ w.divisors, (ArithmeticFunction.moebius e : ℂ) *
        ∑ m ∈ (Icc 1 N).filter (fun m => e ∣ m), B m * A (m % f) := by
    exact sum_coprime_mobius _ _ hw _
  have hcoeff (e : ℕ) (he : e ∈ w.divisors) : 0 < e :=
    Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he) hw
  have hRewrite : (∑ m ∈ (Icc 1 N).filter (fun m => Nat.Coprime m w), B m * A (m % f)) -
        (M : ℂ) * bumpHat 0 * coprimePeriodicMean w f A =
      ∑ e ∈ w.divisors, (ArithmeticFunction.moebius e : ℂ) *
        ∑ a ∈ range f, A ((e * a) % f) * (P e a - G e) := by
    rw [hsplit, coprimePeriodicMean, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro e he
    rw [sum_multiples_periodic _ B A e f (hcoeff e he) hf]
    have hmain : (M : ℂ) * bumpHat 0 *
        ((ArithmeticFunction.moebius e : ℂ) * (((e * f : ℕ) : ℂ)⁻¹ *
          ∑ a ∈ range f, A ((e * a) % f))) =
        (ArithmeticFunction.moebius e : ℂ) * ∑ a ∈ range f, A ((e * a) % f) * G e := by
      rw [← sum_mul]
      unfold G
      push_cast
      ring
    rw [hmain, ← mul_sub, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro a _
    unfold P
    ring
  change ‖(∑ m ∈ (Icc 1 N).filter (fun m => Nat.Coprime m w), B m * A (m % f)) -
    (M : ℂ) * bumpHat 0 * coprimePeriodicMean w f A‖ ≤ _
  rw [hRewrite]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ w.divisors, (f : ℝ) * (K * C) := by
      apply sum_le_sum
      intro e he
      have hμ : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
        have h := ArithmeticFunction.abs_moebius_le_one (n := e)
        rw [Complex.norm_intCast, ← Int.cast_abs]
        exact_mod_cast h
      rw [norm_mul]
      calc
        _ ≤ 1 * ‖∑ a ∈ range f, A ((e * a) % f) * (P e a - G e)‖ :=
          mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
        _ ≤ 1 * ∑ a ∈ range f, K * C := by
          apply mul_le_mul_of_nonneg_left _ zero_le_one
          refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
          rw [norm_mul]
          have hPoiss := hmean (e * f) N M ((e * a : ℕ) : ℤ) M₀ (Nat.mul_pos (hcoeff e he) hf) hM hM₀ hN
          have hP : ‖P e a - G e‖ ≤ C := by
            simpa only [P, G, Int.natCast_modEq_iff] using hPoiss
          exact mul_le_mul (hA _ (Nat.mod_lt _ hf)) hP (norm_nonneg _) hK
        _ = _ := by simp
    _ = _ := by simp; ring


/-- When the period divides the coprimality modulus, the explicit Möbius
mean is the ordinary average of the weight on the unit residues. -/
theorem coprimePeriodicMean_eq_units (w f : ℕ) (hw : 0 < w) (hf : 0 < f)
    (hfw : f ∣ w) (A : ℕ → ℂ) :
    coprimePeriodicMean w f A =
      (w : ℂ)⁻¹ * ∑ a ∈ (range w).filter (fun a => Nat.Coprime a w), A (a % f) := by
  let N := w * f
  let S := (range N).filter (fun m => Nat.Coprime m w)
  have hsum : (∑ m ∈ S, A (m % f)) = (N : ℂ) * coprimePeriodicMean w f A := by
    rw [show S = _ from rfl, sum_coprime_mobius _ _ hw, coprimePeriodicMean, mul_sum]
    apply sum_congr rfl
    intro e he
    have hew := Nat.dvd_of_mem_divisors he
    have he0 := Nat.pos_of_dvd_of_pos hew hw
    have hef : e * f ∣ N := Nat.mul_dvd_mul_right hew f
    have h := sum_multiples_periodic (range N) (fun _ => (1 : ℂ)) A e f he0 hf
    simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at h
    rw [h]
    simp_rw [card_range_modEq_of_dvd (Nat.mul_pos he0 hf) hef]
    rw [← sum_mul]
    rw [Nat.cast_div_charZero hef]
    ring
  let A' (a : ℕ) := if Nat.Coprime a w then A (a % f) else 0
  have hsum' : (∑ m ∈ S, A (m % f)) =
      (f : ℂ) * ∑ a ∈ (range w).filter (fun a => Nat.Coprime a w), A (a % f) := by
    have hLift : (∑ m ∈ S, A (m % f)) = ∑ m ∈ range N, A' (m % w) := by
      unfold S A'
      rw [sum_filter]
      apply sum_congr rfl
      intro m _
      simp only [ZMod.coprime_mod_iff_coprime, Nat.mod_mod_of_dvd m hfw]
    rw [hLift]
    have hz := sum_multiples_periodic (range N) (fun _ => (1 : ℂ)) A' 1 w (by decide) hw
    simp only [Nat.one_dvd, filter_true, one_mul, sum_const, nsmul_eq_mul, mul_one] at hz
    rw [hz]
    have hc (a : ℕ) : ((range N).filter (fun m => m ≡ a [MOD w])).card = f := by
      rw [card_range_modEq_of_dvd hw (dvd_mul_right w f : w ∣ N)]
      exact Nat.mul_div_cancel_left f hw
    simp_rw [hc]
    rw [← sum_mul, mul_comm]
    congr 1
    rw [sum_filter]
    apply sum_congr rfl
    intro a ha
    rw [Nat.mod_eq_of_lt (mem_range.mp ha)]
  have hfC : (f : ℂ) ≠ 0 := by exact_mod_cast hf.ne'
  have hwC : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have heq := hsum.symm.trans hsum'
  unfold N at heq
  push_cast at heq
  apply (mul_left_cancel₀ hfC)
  calc
    _ = (w : ℂ)⁻¹ * (((w : ℂ) * f) * coprimePeriodicMean w f A) := by field_simp [hwC]
    _ = _ := by rw [heq]; ring

end

end TwinSwitch.Disp

end PartDispSmoothPeriodic
