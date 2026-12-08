import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

open scoped BigOperators

namespace PrimeDispersion

/-- The von Mangoldt sum through X, uniform in every nonprincipal character. -/
theorem nonprincipal_mangoldt_prefix :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → ∀ X : ℕ, 2 ≤ X →
        ‖GoldbachProgression.twistedVonMangoldt χ X‖ ≤
          C * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 := by
  classical
  obtain ⟨D, hD, hSmooth⟩ := Goldbach.uniform_smoothed_dirichlet_estimate LFunction_eq_zero_re
  refine ⟨D + 1, by linarith, ?_⟩
  intro q _ χ hχ X hX
  let h := Real.sqrt (X : ℝ)
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  let S := GoldbachProgression.twistedVonMangoldt χ X
  let A : ℂ := ∑' n, GoldbachSmoothing.twistedCoefficient χ n *
    GoldbachSmoothing.cutoff (X : ℝ) h n
  have hXR : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hqR : 1 ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hArg : 2 * (X : ℝ) ≤ 2 * (q : ℝ) * (X : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num)
      ((by linarith : (4 : ℝ) ≤ 2 * (X : ℝ)).trans hArg))
  have hError : ‖S - A‖ ≤ h * L ^ 2 := by
    rw [norm_sub_rev]
    apply (GoldbachSmoothing.norm_twisted_smoothing_error χ X hX).trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact (Real.log_le_log (by linarith) hArg).trans (by nlinarith [sq_nonneg (L - 1)])
  have hA : ‖A‖ ≤ D * h * L ^ 2 := by
    simpa [Goldbach.principalFlag, hχ, A, h, L] using hSmooth q χ X hX
  change ‖S‖ ≤ (D + 1) * h * L ^ 2
  calc
    ‖S‖ = ‖(S - A) + A‖ := by rw [sub_add_cancel]
    _ ≤ ‖S - A‖ + ‖A‖ := norm_add_le _ _
    _ ≤ h * L ^ 2 + D * h * L ^ 2 := add_le_add hError hA
    _ = _ := by ring

end PrimeDispersion

open Finset

namespace PrimeDispersion

private noncomputable def logPrimeCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n.Prime then χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0

private theorem logPrime_prefix_diff {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ)
    (hY : 1 ≤ Y) :
    ‖(∑ n ∈ range (Y + 1), χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
        ∑ n ∈ range (Y + 1), logPrimeCoeff χ n‖ ≤
      2 * Real.sqrt Y * Real.log Y := by
  classical
  let T := (Ioc 0 Y).filter (fun n => ¬ n.Prime)
  let f (n : ℕ) := χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)
  have hz : f 0 = 0 := by simp [f]
  have hs : (∑ n ∈ range (Y + 1), f n) - ∑ n ∈ range (Y + 1), logPrimeCoeff χ n =
      ∑ n ∈ T, f n := by
    rw [← sum_sub_distrib, Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le Y)]
    simp only [hz, logPrimeCoeff, Nat.not_prime_zero, ite_false, sub_zero, zero_add]
    simp only [T, sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hp : n.Prime <;> simp [hp, f]
  change ‖(∑ n ∈ range (Y + 1), f n) - ∑ n ∈ range (Y + 1), logPrimeCoeff χ n‖ ≤ _
  rw [hs]
  calc
    _ ≤ ∑ n ∈ T, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ T, ArithmeticFunction.vonMangoldt n := by
      apply sum_le_sum
      intro n _
      simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg)]
      exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
    _ = Chebyshev.psi Y - Chebyshev.theta Y := by
      simpa [T] using (Chebyshev.psi_sub_theta_eq_sum_not_prime (Y : ℝ)).symm
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hY)

private theorem interval_abel_norm {a b : ℕ} (hab : a < b) (f : ℕ → ℂ) (w : ℕ → ℝ)
    (hw : ∀ i, a < i → i ≤ b → 0 ≤ w i)
    (hdec : ∀ i, a < i → i < b → w (i+1) ≤ w i)
    {M : ℝ} (h : ∀ j, a ≤ j → j ≤ b → ‖∑ i ∈ range (j+1), f i‖ ≤ M) :
    ‖∑ i ∈ Ioc a b, w i • f i‖ ≤ 2 * w (a+1) * M := by
  let S (j : ℕ) := ∑ i ∈ range (j+1), f i
  have hi : Ioc a (b-1) = Ico (a+1) b := by
    ext j
    simp only [mem_Ioc, mem_Ico]
    omega
  have ha : a+1 ≤ b := by omega
  have hvar : ‖∑ i ∈ Ico (a+1) b, (w (i+1) - w i) • S i‖ ≤ (w (a+1)-w b)*M := calc
    _ ≤ ∑ i ∈ Ico (a+1) b, ‖(w (i+1)-w i) • S i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Ico (a+1) b, (w i-w (i+1))*M := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hia, hib⟩ := mem_Ico.mp hi
      have hd := hdec i (by omega) hib
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hd), neg_sub]
      exact mul_le_mul_of_nonneg_left (h i (by omega) hib.le) (sub_nonneg.mpr hd)
    _ = _ := by
      rw [← sum_mul]
      congr 1
      simpa only [neg_sub_neg] using sum_Ico_sub (fun i => -w i) ha
  have hbend : ‖w b • S b‖ ≤ w b * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw b hab le_rfl)]
    exact mul_le_mul_of_nonneg_left (h b hab.le le_rfl) (hw b hab le_rfl)
  have haend : ‖w (a+1) • S a‖ ≤ w (a+1) * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw _ (by omega) ha)]
    exact mul_le_mul_of_nonneg_left (h a le_rfl hab.le) (hw _ (by omega) ha)
  rw [sum_Ioc_by_parts w f hab, hi]
  change ‖w b • S b - w (a+1) • S a - ∑ i ∈ Ico (a+1) b, (w (i+1)-w i) • S i‖ ≤ _
  calc
    _ ≤ (‖w b • S b‖ + ‖w (a+1) • S a‖) + ‖∑ i ∈ Ico (a+1) b, (w (i+1)-w i) • S i‖ :=
      (norm_sub_le ..).trans (add_le_add (norm_sub_le ..) le_rfl)
    _ ≤ (w b*M + w (a+1)*M) + (w (a+1)-w b)*M := add_le_add (add_le_add hbend haend) hvar
    _ = _ := by ring

/-- Removing prime powers and the logarithm on a dyadic interval preserves the
square-root scale of the twisted von Mangoldt sum. -/
theorem prime_interval_bound {D : ℝ} (hD : 0 ≤ D) {q X : ℕ} (hq : 2 ≤ q) (hqX : q ≤ X)
    (χ : DirichletCharacter ℂ q)
    (hχ : ∀ Y : ℕ, 2 ≤ Y →
      ‖∑ n ∈ range (Y+1), χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
        D * Real.sqrt Y * Real.log (2 * (q : ℝ) * (Y : ℝ)) ^ 2) :
    ‖∑ p ∈ (Ioc X (2*X)).filter Nat.Prime, χ (p : ZMod q)‖ ≤
      (4*(D+2)) * Real.sqrt X * Real.log (4*(X : ℝ)^2)^2 := by
  let L := Real.log (4*(X : ℝ)^2)
  have hX : 2 ≤ X := hq.trans hqX
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqXr : (q : ℝ) ≤ X := by exact_mod_cast hqX
  have hL : 1 ≤ L := by
    have h₁ := Real.exp_one_lt_three.le
    have h₂ : (3 : ℝ) ≤ 4*(X : ℝ)^2 := by nlinarith [sq_nonneg ((X : ℝ)-2)]
    simpa [L] using Real.log_le_log (Real.exp_pos 1) (h₁.trans h₂)
  have hL0 : 0 ≤ L := by linarith
  let M := (2*(D+2)) * Real.sqrt X * L^2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hpre (Y : ℕ) (hXY : X ≤ Y) (hY : Y ≤ 2*X) :
      ‖∑ n ∈ range (Y+1), logPrimeCoeff χ n‖ ≤ M := by
    have hy2 : 2 ≤ Y := hX.trans hXY
    have hy : (2 : ℝ) ≤ Y := by exact_mod_cast hy2
    have hyX : (Y : ℝ) ≤ 2*(X : ℝ) := by exact_mod_cast hY
    have hs : Real.sqrt Y ≤ 2*Real.sqrt X := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith [Real.sq_sqrt (show 0 ≤ (X : ℝ) by positivity)]⟩
    have harg : 2*(q : ℝ)*(Y : ℝ) ≤ 4*(X : ℝ)^2 := calc
      _ ≤ 2*(X : ℝ)*(2*(X : ℝ)) := by gcongr
      _ = _ := by ring
    have hlog : Real.log (2*(q : ℝ)*(Y : ℝ)) ≤ L :=
      Real.log_le_log (by positivity) harg
    have hlog0 : 0 ≤ Real.log (2*(q : ℝ)*(Y : ℝ)) :=
      Real.log_nonneg (calc
        (1 : ℝ) ≤ 2*2*2 := by norm_num
        _ ≤ _ := by gcongr)
    have hlogY : Real.log Y ≤ L^2 :=
      (Real.log_le_log (by positivity) (show (Y : ℝ) ≤ 4*(X : ℝ)^2 by
        nlinarith [sq_nonneg ((X : ℝ)-2)])).trans (by nlinarith [sq_nonneg (L-1)])
    have H₁ := (hχ Y hy2).trans (show D * Real.sqrt Y * Real.log (2*(q : ℝ)*(Y : ℝ))^2 ≤
        D * (2 * Real.sqrt X) * L^2 by gcongr)
    have H₂ := (logPrime_prefix_diff χ Y (by omega)).trans
      (show 2 * Real.sqrt Y * Real.log Y ≤ 2 * (2 * Real.sqrt X) * L^2 by gcongr)
    rw [norm_sub_rev] at H₂
    exact (norm_le_norm_add_norm_sub' _ _).trans
      ((add_le_add H₁ H₂).trans_eq (by dsimp [M]; ring))
  let w (i : ℕ) := (Real.log i)⁻¹
  have hwpos (i : ℕ) (hi : X < i) : 0 < Real.log i := Real.log_pos (by
    exact_mod_cast (show 1 < i by omega))
  have hwb : w (X+1) ≤ 1 := by
    have h3 : (3 : ℝ) ≤ ((X+1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ X+1 by omega)
    have ht := Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans h3)
    rw [Real.log_exp] at ht
    simpa [w, one_div] using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) ht)
  have he := interval_abel_norm (show X < 2*X by omega) (logPrimeCoeff χ) w
    (fun i hi _ => (inv_pos.mpr (hwpos i hi)).le)
    (fun i hi _ => inv_anti₀ (hwpos i hi)
       (Real.log_le_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast Nat.le_succ i))) hpre
  have hid : (∑ i ∈ Ioc X (2*X), w i • logPrimeCoeff χ i) =
      ∑ p ∈ (Ioc X (2*X)).filter Nat.Prime, χ (p : ZMod q) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i hi
    by_cases hp : i.Prime
    · have hne := (hwpos i (mem_Ioc.mp hi).1).ne'
      simp only [w, logPrimeCoeff, hp, ite_true, ArithmeticFunction.vonMangoldt_apply_prime hp,
        Complex.real_smul, Complex.ofReal_inv]
      field_simp
      exact (div_eq_iff (Complex.ofReal_ne_zero.mpr hne)).mpr (mul_comm _ _)
    · simp [logPrimeCoeff, hp]
  rw [hid] at he
  calc
    _ ≤ 2 * w (X+1) * M := he
    _ ≤ (2*1)*M := by gcongr
    _ = _ := by dsimp [M,L]; ring

/-- For all sufficiently large integral endpoints, the dyadic interval contains
at least `X / (2 log (2X))` primes. -/
theorem eventually_dyadic_prime_card :
    ∀ᶠ X : ℕ in Filter.atTop, (X : ℝ)/2 ≤
      (((Ioc X (2*X)).filter Nat.Prime).card : ℝ) * Real.log (2*(X : ℝ)) := by
  have h₂ : Filter.Tendsto (fun x : ℝ => Chebyshev.theta (2*x)/(2*x)) Filter.atTop (nhds 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp (Filter.tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have ha := h₂.eventually (lt_mem_nhds (by norm_num : (7/8:ℝ) < 1))
  have hb := Chebyshev.tendsto_theta_div_atTop.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<5/4))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ha, tendsto_natCast_atTop_atTop.eventually hb,
    Filter.eventually_gt_atTop (0:ℕ)] with X h₂X h₁X hX
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have lower : (X : ℝ)/2 ≤ Chebyshev.theta (2*X) - Chebyshev.theta X := by
    have hf := (lt_div_iff₀ (show 0<2*(X:ℝ) by positivity)).mp h₂X
    have hg := (div_lt_iff₀ hx).mp h₁X
    linarith
  have hset : (2*X).primesLE \ X.primesLE = (Ioc X (2*X)).filter Nat.Prime := by
    ext n
    by_cases hpr : n.Prime <;> simp [Nat.mem_primesLE, hpr]
    omega
  have hsub := Nat.primesLE_mono (show X ≤ 2*X by omega)
  apply lower.trans
  rw [show 2*(X:ℝ) = ((2*X : ℕ) : ℝ) by simp, Chebyshev.theta_eq_sum_primesLE_log,
    Chebyshev.theta_eq_sum_primesLE_log, ←sum_sdiff_eq_sub hsub, hset]
  calc
    _ ≤ ∑ _ ∈ (Ioc X (2*X)).filter Nat.Prime, Real.log ((2*X : ℕ) : ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hi, hpr⟩ := mem_filter.mp hp
      exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast (mem_Ioc.mp hi).2)
    _ = _ := by simp

end PrimeDispersion

namespace PrimeDispersion

open scoped BigOperators ComplexConjugate

private noncomputable def residueMass {q : ℕ} (P : Finset ℕ) (x : ZMod q) : ℕ :=
  (P.filter fun n : ℕ => (n : ZMod q) = x).card

private theorem sum_residueMass {q : ℕ} [NeZero q] {R : Type*} [CommSemiring R]
    (P : Finset ℕ) (f : ZMod q → R) :
    ∑ x, (residueMass P x : R) * f x = ∑ n ∈ P, f (n : ZMod q) := by
  classical
  simpa only [residueMass, Finset.sum_const, nsmul_eq_mul] using
    Finset.sum_fiberwise' P (fun n : ℕ => (n : ZMod q)) f

private theorem character_parseval {q : ℕ} [Fact q.Prime] (P : Finset ℕ)
    (hP : ∀ n ∈ P, (n : ZMod q) ≠ 0) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ P, χ (n : ZMod q)‖ ^ 2 =
      (q.totient : ℝ) * ∑ x : ZMod q, (residueMass P x : ℝ) ^ 2 := by
  classical
  apply Complex.ofReal_injective
  calc
    _ = ∑ χ : DirichletCharacter ℂ q,
        conj (∑ n ∈ P, χ (n : ZMod q)) * (∑ n ∈ P, χ (n : ZMod q)) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      simpa only [Complex.ofReal_pow] using (Complex.conj_mul' (∑ n ∈ P, χ (n : ZMod q))).symm
    _ = ∑ n ∈ P, ∑ m ∈ P, ∑ χ : DirichletCharacter ℂ q,
          χ (n : ZMod q)⁻¹ * χ (m : ZMod q) := by
      have hc (χ : DirichletCharacter ℂ q) (x : ZMod q) : conj (χ x) = χ x⁻¹ :=
        (MulChar.star_apply' χ x).trans (MulChar.inv_apply' χ x)
      simp_rw [map_sum, hc, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ => Finset.sum_comm
    _ = ∑ n ∈ P, ∑ m ∈ P,
        if (n : ZMod q) = (m : ZMod q) then (q.totient : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m _ => ?_
      exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_iff_ne_zero.mpr (hP n hn)) _
    _ = (∑ n ∈ P, (residueMass P (n : ZMod q) : ℂ)) * q.totient := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      simp only [residueMass, eq_comm (a := (n : ZMod q))]
    _ = _ := by
      rw [← sum_residueMass P (fun x : ZMod q => (residueMass P x : ℂ))]
      push_cast
      simp only [pow_two]
      ring

private theorem residue_energy_le {q : ℕ} [Fact q.Prime] (P : Finset ℕ)
    (hP : ∀ n ∈ P, (n : ZMod q) ≠ 0) (E : ℝ)
    (hχ : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ n ∈ P, χ (n : ZMod q)‖ ≤ E) :
    (q.totient : ℝ) * ∑ x : ZMod q, (residueMass P x : ℝ) ^ 2 ≤
      (P.card : ℝ) ^ 2 + (q.totient : ℝ) * E ^ 2 := by
  classical
  have h1 : (∑ n ∈ P, (1 : DirichletCharacter ℂ q) (n : ZMod q)) = (P.card : ℂ) := by
    calc
      _ = ∑ _n ∈ P, (1 : ℂ) := Finset.sum_congr rfl fun n hn =>
        MulChar.one_apply (isUnit_iff_ne_zero.mpr (hP n hn))
      _ = _ := by simp
  rw [← character_parseval P hP]
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ((if χ = 1 then (P.card : ℝ) ^ 2 else 0) + E ^ 2) := by
      refine Finset.sum_le_sum fun χ _ => ?_
      by_cases he : χ = 1
      · subst χ
        simp [h1, sq_nonneg]
      · rw [ite_eq_right he, zero_add]
        exact pow_le_pow_left₀ (norm_nonneg _) (hχ χ he) _
    _ = _ := by
      simp [Finset.sum_add_distrib, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

private theorem pair_card_eq {q a : ℕ} [NeZero q] (P : Finset ℕ) (ha : a < q) :
    (((P.product P).filter (fun z => (z.1 + z.2) % q = a)).card : ℝ) =
      ∑ x : ZMod q, (residueMass P x : ℝ) * (residueMass P ((a : ZMod q) - x) : ℝ) := by
  classical
  rw [sum_residueMass P (fun x => (residueMass P ((a : ZMod q) - x) : ℝ))]
  suffices h : ((P.product P).filter (fun z => (z.1 + z.2) % q = a)).card =
      ∑ n ∈ P, residueMass P ((a : ZMod q) - (n : ZMod q)) by exact_mod_cast h
  simp only [residueMass, Finset.card_filter, Finset.product_eq_sprod, Finset.sum_product]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  have hh : (m : ZMod q) = (a : ZMod q) - (n : ZMod q) ↔ (n + m) % q = a := by
    rw [eq_sub_iff_add_eq', ← Nat.cast_add, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha]
  simp only [hh]

private theorem centered_convolution_le {G : Type*} [AddCommGroup G] [Fintype G]
    (r : G → ℝ) (a : G) (Q Z : ℝ) (hQ : 0 < Q) (hc : (Fintype.card G : ℝ) = Q)
    (hZ : ∑ x, r x = Z) :
    |Q * (∑ x, r x * r (a - x)) - Z ^ 2| ≤ Q * (∑ x, r x ^ 2) - Z ^ 2 := by
  classical
  have reflect (f : G → ℝ) : ∑ x, f (a - x) = ∑ x, f x := (Equiv.subLeft a).sum_comp f
  have center (v : G → ℝ) (hv : ∑ x, v x = Z) :
      Q * (∑ x, (r x - Z / Q) * (v x - Z / Q)) = Q * (∑ x, r x * v x) - Z ^ 2 := by
    have he : (∑ x, (r x - Z / Q) * (v x - Z / Q)) =
        ∑ x, (r x * v x - r x * (Z / Q) - (Z / Q) * v x + (Z / Q) ^ 2) :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, hZ, hv,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
    field_simp
    ring
  have corr (g : G → ℝ) : |∑ x, g x * g (a - x)| ≤ ∑ x, g x ^ 2 := by
    calc
      _ ≤ ∑ x, |g x * g (a - x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, (g x ^ 2 + g (a - x) ^ 2) / 2 := by
        refine Finset.sum_le_sum fun x _ => abs_le.mpr ⟨?_, ?_⟩
        · nlinarith [sq_nonneg (g x + g (a - x))]
        · nlinarith [sq_nonneg (g x - g (a - x))]
      _ = _ := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, reflect (fun x => g x ^ 2)]
        ring
  rw [← center (fun x => r (a - x)) ((reflect r).trans hZ), abs_mul, abs_of_pos hQ]
  have hs := center r hZ
  simp only [← pow_two] at hs
  rw [← hs]
  exact mul_le_mul_of_nonneg_left (corr (fun x => r x - Z / Q)) hQ.le

/-- A uniform estimate for nonprincipal multiplicative character sums controls the number
of ordered pairs in each additive residue class modulo a prime. -/
theorem prime_pair_mass_dispersion {q a : ℕ} (hq : q.Prime) (P : Finset ℕ)
    (hP : ∀ n ∈ P, (n : ZMod q) ≠ 0) (E : ℝ)
    (hχ : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ n ∈ P, χ (n : ZMod q)‖ ≤ E)
    (ha : a < q) :
    |(q : ℝ) * ((P.product P).filter (fun z => (z.1 + z.2) % q = a)).card - (P.card : ℝ) ^ 2|
      ≤ (q : ℝ) * E ^ 2 + (P.card : ℝ) ^ 2 / ((q : ℝ) - 1) := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  have hq1 : 1 < (q : ℝ) := by exact_mod_cast hq.one_lt
  have htot : (q.totient : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.totient_prime hq, Nat.cast_sub hq.one_le, Nat.cast_one]
  have he := residue_energy_le P hP E hχ
  rw [htot] at he
  have hz : (∑ x : ZMod q, (residueMass P x : ℝ)) = P.card := by
    simpa using sum_residueMass P (fun _ : ZMod q => (1 : ℝ))
  rw [pair_card_eq P ha]
  refine (centered_convolution_le (fun x : ZMod q => (residueMass P x : ℝ)) (a : ZMod q)
    q P.card (by linarith) (by simp) hz).trans ?_
  have hq0 : 0 ≤ (q : ℝ) := by positivity
  have hpos : 0 < (q : ℝ) - 1 := by linarith
  have hb : (∑ x : ZMod q, (residueMass P x : ℝ) ^ 2) ≤
      (P.card : ℝ) ^ 2 / ((q : ℝ) - 1) + E ^ 2 := by
    calc
      _ ≤ ((P.card : ℝ) ^ 2 + ((q : ℝ) - 1) * E ^ 2) / ((q : ℝ) - 1) :=
        (le_div_iff₀ hpos).mpr (by rwa [mul_comm])
      _ = _ := by field_simp
  have hh := mul_le_mul_of_nonneg_left hb hq0
  calc
    _ ≤ (q : ℝ) * ((P.card : ℝ) ^ 2 / ((q : ℝ) - 1) + E ^ 2) - (P.card : ℝ) ^ 2 := by linarith
    _ = _ := by field_simp; ring

end PrimeDispersion

namespace PrimeDispersion

open Filter

private theorem frac_power_nat (x a : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (x ^ a) ^ n = x ^ (a * (n : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]

theorem modulus_bounds {X q : ℕ} (hX : 256 ≤ X) (hlo : X^7 < q^8)
    (hhi : q^8 ≤ 256 * X^7) :
    q ≤ X ∧ (X:ℝ) ^ (7/8:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) ≤ 2 * (X:ℝ) ^ (7/8:ℝ) := by
  have qX : q^8 ≤ X^8 := hhi.trans (calc
    256 * X^7 ≤ X * X^7 := Nat.mul_le_mul_right _ hX
    _ = X^8 := by ring)
  have hpow : ((X:ℝ) ^ (7/8:ℝ)) ^ 8 = (X:ℝ)^7 := by
    rw [frac_power_nat _ _ (Nat.cast_nonneg _)]
    norm_num
  refine ⟨le_of_pow_le_pow_left₀ (by decide : 8≠0) (Nat.zero_le _) qX,?_,?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : 8≠0) (Nat.cast_nonneg _)
    rw [hpow]
    exact_mod_cast hlo.le
  · apply le_of_pow_le_pow_left₀ (by decide : 8≠0) (by positivity)
    rw [mul_pow,hpow]
    norm_num
    exact_mod_cast hhi

theorem polylog_absorption (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, C * (Real.log (4*(X:ℝ)^2))^k ≤ (X:ℝ) ^ (1/64:ℝ) := by
  let B : ℝ := C * 4^k
  have hB : 0 < B := by dsimp [B]; positivity
  have small := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (by norm_num : 0 < (1/64:ℝ))).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [small.bound (inv_pos.mpr hB), eventually_ge_atTop 2] with X h hX
  have hx : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : 0 < (X:ℝ) := by linarith
  have hx1 : 1 ≤ (X:ℝ) := by linarith
  have hl := Real.log_nonneg hx1
  have h' : (Real.log (X:ℝ)) ^ k ≤ B⁻¹ * (X:ℝ) ^ (1/64:ℝ) := by
    change ‖(Real.log (X:ℝ)) ^ (k:ℝ)‖ ≤ B⁻¹ * ‖(X:ℝ) ^ (1/64:ℝ)‖ at h
    simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl k),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _)] using h
  have form : Real.log (4*(X:ℝ)^2) = 2 * Real.log 2 + 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hx0.ne'), Real.log_pow]
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have hlog : Real.log (4*(X:ℝ)^2) ≤ 4 * Real.log X := by
    rw [form]
    linarith [Real.log_le_log (by norm_num : 0 < (2:ℝ)) hx]
  have hlog0 : 0 ≤ Real.log (4*(X:ℝ)^2) := by apply Real.log_nonneg; nlinarith
  calc
    _ ≤ C * (4 * Real.log X)^k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlog k) hC.le
    _ = B * (Real.log (X:ℝ))^k := by dsimp [B]; rw [mul_pow]; ring
    _ ≤ B * (B⁻¹ * (X:ℝ)^(1/64:ℝ)) := mul_le_mul_of_nonneg_left h' hB.le
    _ = _ := by rw [← mul_assoc,mul_inv_cancel₀ hB.ne',one_mul]

theorem sufficient_exponents {X q Z Δ : ℕ} {E : ℝ} (hX : 256 ≤ X) (hq : q.Prime)
    (hlo : X^7 < q^8) (hhi : q^8 ≤ 256 * X^7)
    (hE0 : 0 ≤ E) (hE : E ≤ (X:ℝ) ^ (33/64:ℝ)) (hZ : (X:ℝ) ^ (63/64:ℝ) ≤ Z)
    (hΔ : (Δ:ℝ) ≤ (q:ℝ)*E^2 + (Z:ℝ)^2/((q:ℝ)-1)) :
    X * Δ^16 ≤ 4^16 * Z^(2*16) := by
  have hx0 : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1≤X by omega)
  have hq2 : 2 ≤ (q:ℝ) := by exact_mod_cast hq.two_le
  have hq1 : 0 < (q:ℝ)-1 := by linarith
  obtain ⟨_,ql,qu⟩ := modulus_bounds hX hlo hhi
  have main : (X:ℝ)^(1/16:ℝ) * ((q:ℝ)*E^2) ≤ 2*(Z:ℝ)^2 := by
    calc
      _ ≤ (X:ℝ)^(1/16:ℝ) * ((2*(X:ℝ)^(7/8:ℝ))*((X:ℝ)^(33/64:ℝ))^2) := by gcongr
      _ = 2 * ((X:ℝ) ^ (63/64:ℝ))^2 := by
        rw [frac_power_nat _ _ hx0.le,frac_power_nat _ _ hx0.le]
        rw [show (X:ℝ)^(1/16:ℝ) * ((2*(X:ℝ)^(7/8:ℝ))*(X:ℝ)^((33/64:ℝ)*(2:ℕ))) =
            2*((X:ℝ)^(1/16:ℝ)*(X:ℝ)^(7/8:ℝ)*(X:ℝ)^((33/64:ℝ)*(2:ℕ))) by ring]
        rw [← Real.rpow_add hx0,← Real.rpow_add hx0]
        norm_num
      _ ≤ _ := by gcongr
  have smallq : (X:ℝ)^(1/16:ℝ) ≤ 2*((q:ℝ)-1) :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/16:ℝ) ≤ 7/8)).trans (ql.trans (by linarith))
  have corr : (X:ℝ)^(1/16:ℝ) * ((Z:ℝ)^2/((q:ℝ)-1)) ≤ 2*(Z:ℝ)^2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hq1).mpr
    calc
      _ ≤ (2*((q:ℝ)-1))*(Z:ℝ)^2 := by gcongr
      _ = _ := by ring
  have hD : (X:ℝ)^(1/16:ℝ) * (Δ:ℝ) ≤ 4*(Z:ℝ)^2 := by
    calc
      _ ≤ (X:ℝ)^(1/16:ℝ)*((q:ℝ)*E^2 + (Z:ℝ)^2/((q:ℝ)-1)) := by gcongr
      _ = _ := mul_add _ _ _
      _ ≤ _ := by linarith
  have hm : ((X:ℝ)^(1/16:ℝ))^16 = X := by rw [frac_power_nat _ _ hx0.le]; norm_num
  have hpow := pow_le_pow_left₀ (by positivity) hD 16
  rw [mul_pow,hm,mul_pow,← pow_mul] at hpow
  exact_mod_cast hpow

end PrimeDispersion

namespace PrimeDispersion

open Filter

theorem eventual_inputs (C : ℝ) (hC : 0 < C) :
    ∀ᶠ X : ℕ in atTop,
      C * Real.sqrt (X : ℝ) * Real.log (4 * (X : ℝ) ^ 2) ^ 2 ≤
          (X : ℝ) ^ (33 / 64 : ℝ) ∧
      (X : ℝ) ^ (63 / 64 : ℝ) ≤ (((Finset.Ioc X (2 * X)).filter Nat.Prime).card : ℝ) := by
  have hError := polylog_absorption C hC 2
  have hLog : ∀ᶠ X : ℕ in atTop,
      2 * Real.log (4 * (X : ℝ) ^ 2) ≤ (X : ℝ) ^ (1 / 64 : ℝ) := by
    simpa only [pow_one] using polylog_absorption 2 (by norm_num) 1
  filter_upwards [hError, hLog, eventually_dyadic_prime_card, eventually_ge_atTop (1 : ℕ)]
    with X hE hL hCard hX
  have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx : 0 < (X : ℝ) := zero_lt_one.trans_le hx1
  refine ⟨?_, ?_⟩
  · calc
      _ = Real.sqrt (X : ℝ) * (C * Real.log (4 * (X : ℝ) ^ 2) ^ 2) := by ring
      _ ≤ Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 64 : ℝ) :=
        mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; norm_num
  · let N : ℝ := ((Finset.Ioc X (2 * X)).filter Nat.Prime).card
    change (X : ℝ) / 2 ≤ N * Real.log (2 * (X : ℝ)) at hCard
    change (X : ℝ) ^ (63 / 64 : ℝ) ≤ N
    have hArg : 2 * (X : ℝ) ≤ 4 * (X : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx1) hx.le]
    have hDouble : 2 * Real.log (2 * (X : ℝ)) ≤ (X : ℝ) ^ (1 / 64 : ℝ) :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hArg)
        (by norm_num : (0 : ℝ) ≤ 2)).trans hL
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hx (1 / 64 : ℝ))
    calc
      (X : ℝ) ^ (63 / 64 : ℝ) * (X : ℝ) ^ (1 / 64 : ℝ) = X := by
        rw [← Real.rpow_add hx]; norm_num
      _ ≤ N * (2 * Real.log (2 * (X : ℝ))) := by linarith
      _ ≤ N * (X : ℝ) ^ (1 / 64 : ℝ) := mul_le_mul_of_nonneg_left hDouble (Nat.cast_nonneg _)

end PrimeDispersion

theorem Conjectures.Goldbach.LargePrimeModulusPairMassDispersion : (by
  classical
  exact
    ∃ d K X₀ : ℕ, 2 ≤ d ∧ 0 < K ∧ 256 ≤ X₀ ∧
      ∀ X q a : ℕ, X₀ ≤ X → q.Prime → X^7 < q^8 →
        q^8 ≤ 256 * X^7 → a < q →
        let P := (Finset.Ioc X (2 * X)).filter Nat.Prime
        let C := ((P.product P).filter (fun z => (z.1 + z.2) % q = a)).card
        let Δ := ((q : ℤ) * (C : ℤ) - (P.card : ℤ)^2).natAbs
        X * Δ^d ≤ K * P.card^(2*d)) := by
  classical
  obtain ⟨D, hD, hprefix⟩ := PrimeDispersion.nonprincipal_mangoldt_prefix
  let B : ℝ := 4 * (D + 2)
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (PrimeDispersion.eventual_inputs B hB)
  refine ⟨16, 4^16, max 256 N, by decide, by decide, le_max_left _ _, ?_⟩
  intro X q a hX hq hlo hhi ha
  let P := (Finset.Ioc X (2*X)).filter Nat.Prime
  let C := ((P.product P).filter (fun z => (z.1 + z.2) % q = a)).card
  let Δ := ((q : ℤ) * (C : ℤ) - (P.card : ℤ)^2).natAbs
  let E := B * Real.sqrt (X : ℝ) * Real.log (4*(X : ℝ)^2)^2
  have h256 : 256 ≤ X := (le_max_left _ _).trans hX
  have hqX := (PrimeDispersion.modulus_bounds h256 hlo hhi).1
  have hP : ∀ n ∈ P, (n : ZMod q) ≠ 0 := by
    intro n hn heq
    obtain ⟨hi, hnprime⟩ := Finset.mem_filter.mp hn
    have hnX := (Finset.mem_Ioc.mp hi).1
    have hd : q ∣ n := (ZMod.natCast_eq_zero_iff n q).mp heq
    have he : n = q := (hnprime.dvd_iff_eq hq.ne_one).mp hd
    omega
  let : NeZero q := ⟨hq.ne_zero⟩
  have hchars : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ n ∈ P, χ (n : ZMod q)‖ ≤ E := by
    intro χ hχ
    exact PrimeDispersion.prime_interval_bound hD.le hq.two_le hqX χ (hprefix q χ hχ)
  have hcount := PrimeDispersion.prime_pair_mass_dispersion hq P hP E hchars ha
  have hΔ : (Δ : ℝ) ≤ (q : ℝ) * E^2 + (P.card : ℝ)^2 / ((q : ℝ)-1) := by
    simpa only [Δ, C, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul,
      Int.cast_pow, Int.cast_natCast] using hcount
  have hevent := hN X ((le_max_right _ _).trans hX)
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  exact PrimeDispersion.sufficient_exponents h256 hq hlo hhi hE0 hevent.1 hevent.2 hΔ
