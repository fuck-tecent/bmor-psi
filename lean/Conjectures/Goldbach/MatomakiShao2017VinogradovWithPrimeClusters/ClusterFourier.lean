import Mathlib
import Conjectures.Goldbach.PrimeLocalCompatibleColors
import Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters.ClusterWeight
import Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters.ClusterDivisorMoment

/-!
Factored Fourier expansion of `sieveBeta`, exact tuple expansion of `wExclZ`, single-prime
Ramanujan cancellation for shared primes, and the universal `4 * q ^ (-9 / 10)` reduced-fraction
Fourier expansion for the coupled enveloping-Maynard majorant over `SF (primorial D) (R ^ 4)`.
-/

namespace MatomakiShao2017

open Finset BigOperators Real TZPS MaynardExpCluster PrimeLocalCompatibleColors

noncomputable section

/-- Factored Fourier expansion of `sieveBeta d a R`, exposing that the phase at frequency `r / q`
is `phase (r * rootMod d a q / q)` times a real coefficient `c₁ q` with `|c₁ q| ≤ 3 ^ ω(q) / φ(q)`. -/
lemma sieveBeta_fourier_factored {d a R : ℕ} (hR : 1 ≤ R) (had : a.Coprime d) :
    ∃ c₁ : ℕ → ℝ,
      (∀ q ∈ SF d (R ^ 2), |c₁ q| ≤ (3 : ℝ) ^ q.primeFactors.card / (q.totient : ℝ)) ∧
      (∀ n : ℤ, (sieveBeta d a R n : ℂ) =
        ∑ q ∈ SF d (R ^ 2), (c₁ q : ℂ) *
          ∑ r ∈ reducedRes q, phase ((r : ℝ) * (rootMod d a q : ℝ) / (q : ℝ)) *
            phase (-(r : ℝ) * (n : ℝ) / (q : ℝ))) := by
  let P := (Icc 1 R).sigma (fun u => Icc 1 (R / u))
  let Sqt : ℕ → ℕ → ℝ := fun q t =>
    ∑ l₁ ∈ Icc 1 (R / t), ∑ l₂ ∈ Icc 1 (R / t), rrA (q / Nat.gcd q t) l₁ l₂
  let c₁ : ℕ → ℝ := fun q =>
    (sqMu q / (q.totient : ℝ)) * ((1 / G d R) * ∑ t ∈ SF d R, (1 / (t.totient : ℝ)) * Sqt q t)
  have hGpos : 0 < G d R := lt_of_lt_of_le zero_lt_one (one_le_G hR)
  have hexp :
      (∀ q ∈ SF d (R ^ 2), ∀ b ∈ reducedRes q,
        ‖sCoeff d a q b * (((1 / G d R) * ∑ t ∈ SF d R, (1 / (t.totient : ℝ)) * Sqt q t : ℝ) : ℂ)‖ ≤
          (3 : ℝ) ^ q.primeFactors.card / (q.totient : ℝ)) ∧
      (∀ n : ℤ, (sieveBeta d a R n : ℂ) =
        ∑ q ∈ SF d (R ^ 2), ∑ b ∈ reducedRes q,
          (sCoeff d a q b * (((1 / G d R) * ∑ t ∈ SF d R, (1 / (t.totient : ℝ)) * Sqt q t : ℝ) : ℂ)) *
            phase (-(b : ℝ) * (n : ℝ) / (q : ℝ))) := by
    let w : ℕ → ℕ → ℂ := fun q b =>
      sCoeff d a q b * (((1 / G d R) * ∑ t ∈ SF d R, (1 / (t.totient : ℝ)) * Sqt q t : ℝ) : ℂ)
    have hall : w 1 0 = 1 ∧
        (∀ q ∈ SF d (R ^ 2), ∀ b ∈ reducedRes q, ‖w q b‖ ≤ (3 : ℝ) ^ q.primeFactors.card / (q.totient : ℝ)) ∧
        (∀ n : ℤ, (sieveBeta d a R n : ℂ) =
          ∑ q ∈ SF d (R ^ 2), ∑ b ∈ reducedRes q, w q b * phase (-(b : ℝ) * (n : ℝ) / (q : ℝ))) := by
      refine ⟨?_, ?_, ?_⟩
      · -- w 1 0 = 1
        dsimp [w]
        have hs10 : sCoeff d a 1 0 = 1 := by
          unfold sCoeff sqMu; simp [phase_zero]
        have hS1 : ∀ t ∈ SF d R, Sqt 1 t = 1 := by
          intro t ht
          have ht1 : 1 ≤ t := (mem_Icc.mp (mem_filter.mp ht).1).1
          have htR : t ≤ R := (mem_Icc.mp (mem_filter.mp ht).1).2
          have hRt : 1 ≤ R / t := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          dsimp [Sqt]
          simp only [Nat.gcd_one_left, Nat.div_one]
          have h1m : 1 ∈ Icc 1 (R / t) := mem_Icc.mpr ⟨le_rfl, hRt⟩
          rw [Finset.sum_eq_single 1]
          · rw [Finset.sum_eq_single 1]
            · rw [rrA_eval squarefree_one le_rfl le_rfl]; simp
            · intro l₂ hl₂ hne
              rw [rrA_eval squarefree_one le_rfl (mem_Icc.mp hl₂).1]
              have : ¬ (l₂ ∣ 1) := fun hd => hne (Nat.dvd_one.mp hd)
              simp [this]
            · intro h; exact absurd h1m h
          · intro l₁ hl₁ hne
            apply sum_eq_zero; intro l₂ hl₂
            rw [rrA_eval squarefree_one (mem_Icc.mp hl₁).1 (mem_Icc.mp hl₂).1]
            have : ¬ (l₁ ∣ 1) := fun hd => hne (Nat.dvd_one.mp hd)
            simp [this]
          · intro h; exact absurd h1m h
        rw [hs10, one_mul]
        have hsum : ∑ t ∈ SF d R, (1 / (t.totient : ℝ)) * Sqt 1 t = G d R := by
          unfold G
          refine sum_congr rfl fun t ht => by rw [hS1 t ht, mul_one]
        rw [hsum, one_div, inv_mul_cancel₀ hGpos.ne', Complex.ofReal_one]
      · -- ‖w q b‖ ≤ 3^ω(q) / φ(q)
        intro q hq b _
        have hq1 : 1 ≤ q := (mem_Icc.mp (mem_filter.mp hq).1).1
        have hsq : Squarefree q := (mem_filter.mp hq).2.1
        dsimp [w]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hs_norm : ‖sCoeff d a q b‖ = (1 : ℝ) / (q.totient : ℝ) := by
          unfold sCoeff sqMu
          rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow,
            abs_neg, abs_one, one_pow, abs_of_pos (by exact_mod_cast Nat.totient_pos.mpr hq1)]
        rw [hs_norm]
        have hSqt_le : ∀ t ∈ SF d R, |Sqt q t| ≤ (3 : ℝ) ^ q.primeFactors.card := by
          intro t ht
          let q' := q / Nat.gcd q t
          have hq'd : q' ∣ q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q t)
          have hq'sq : Squarefree q' := hsq.squarefree_of_dvd hq'd
          have hq'pf : q'.primeFactors.card ≤ q.primeFactors.card :=
            card_le_card (Nat.primeFactors_mono hq'd (by omega))
          dsimp [Sqt]
          have htri : |∑ l₁ ∈ Icc 1 (R / t), ∑ l₂ ∈ Icc 1 (R / t), rrA q' l₁ l₂| ≤
              ∑ x ∈ Icc 1 (R / t) ×ˢ Icc 1 (R / t), |rrA q' x.1 x.2| := by
            rw [← sum_product']; exact abs_sum_le_sum_abs _ _
          have hpair : ∑ x ∈ Icc 1 (R / t) ×ˢ Icc 1 (R / t), |rrA q' x.1 x.2| ≤
              (((q'.divisors ×ˢ q'.divisors).filter (fun x => q' ∣ x.1 * x.2)).card : ℝ) := by
            let Good := (q'.divisors ×ˢ q'.divisors).filter (fun x => q' ∣ x.1 * x.2)
            have hstep : ∑ x ∈ Icc 1 (R / t) ×ˢ Icc 1 (R / t), |rrA q' x.1 x.2| =
                ∑ x ∈ (Icc 1 (R / t) ×ˢ Icc 1 (R / t)).filter (fun x => x ∈ Good), (1 : ℝ) := by
              rw [sum_filter]
              refine sum_congr rfl fun ⟨l₁, l₂⟩ hx => ?_
              have hl1 := (mem_Icc.mp (mem_product.mp hx).1).1
              have hl2 := (mem_Icc.mp (mem_product.mp hx).2).1
              rw [rrA_eval hq'sq hl1 hl2]
              have hmem_iff : (l₁, l₂) ∈ Good ↔ (l₁ ∣ q' ∧ l₂ ∣ q' ∧ q' ∣ l₁ * l₂) := by
                have hq'0 : q' ≠ 0 := hq'sq.ne_zero
                simp only [Good, mem_filter, mem_product, Nat.mem_divisors]
                tauto
              by_cases hc : l₁ ∣ q' ∧ l₂ ∣ q' ∧ q' ∣ l₁ * l₂
              · rw [ite_eq_left hc, ite_eq_left (hmem_iff.mpr hc), abs_pow, abs_neg, abs_one, one_pow]
              · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hmem_iff.mp h)), abs_zero]
            rw [hstep, sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast card_le_card (fun x hx => (mem_filter.mp hx).2)
          calc
            |Sqt q t| ≤ (((q'.divisors ×ˢ q'.divisors).filter (fun x => q' ∣ x.1 * x.2)).card : ℝ) :=
              htri.trans hpair
            _ ≤ (3 : ℝ) ^ q'.primeFactors.card := by exact_mod_cast card_rrA_pairs_le q' hq'sq
            _ ≤ (3 : ℝ) ^ q.primeFactors.card := pow_le_pow_right₀ (by norm_num) hq'pf
        have havg : |(1 / G d R) * ∑ t ∈ SF d R, (1 / (t.totient : ℝ)) * Sqt q t| ≤
            (3 : ℝ) ^ q.primeFactors.card := by
          rw [abs_mul, abs_of_pos (div_pos one_pos hGpos)]
          have h1 : |∑ t ∈ SF d R, (1 / (t.totient : ℝ)) * Sqt q t| ≤
              G d R * (3 : ℝ) ^ q.primeFactors.card := by
            calc
              |∑ t ∈ SF d R, (1 / (t.totient : ℝ)) * Sqt q t|
                  ≤ ∑ t ∈ SF d R, |(1 / (t.totient : ℝ)) * Sqt q t| := abs_sum_le_sum_abs _ _
              _ ≤ ∑ t ∈ SF d R, (1 / (t.totient : ℝ)) * (3 : ℝ) ^ q.primeFactors.card := by
                refine sum_le_sum fun t ht => ?_
                rw [abs_mul, abs_of_nonneg (by positivity)]
                exact mul_le_mul_of_nonneg_left (hSqt_le t ht) (by positivity)
              _ = G d R * (3 : ℝ) ^ q.primeFactors.card := by rw [← sum_mul]; rfl
          calc
            (1 / G d R) * |∑ t ∈ SF d R, (1 / (t.totient : ℝ)) * Sqt q t|
                ≤ (1 / G d R) * (G d R * (3 : ℝ) ^ q.primeFactors.card) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (3 : ℝ) ^ q.primeFactors.card := by field_simp
        calc
          (1 / (q.totient : ℝ)) * |(1 / G d R) * ∑ t ∈ SF d R, (1 / (t.totient : ℝ)) * Sqt q t|
              ≤ (1 / (q.totient : ℝ)) * (3 : ℝ) ^ q.primeFactors.card :=
            mul_le_mul_of_nonneg_left havg (by positivity)
          _ = (3 : ℝ) ^ q.primeFactors.card / (q.totient : ℝ) := by ring
      · -- Fourier expansion identity
        intro n
        have hα := sieveAlpha_eq_mobius_sum (d := d) (a := a) (R := R) had n
        have hβ : (sieveBeta d a R n : ℂ) =
            ((1 / G d R : ℝ) : ℂ) *
              (∑ x ∈ P, ((ArithmeticFunction.moebius x.1 : ℝ) / gamma d x.2 * indCoprime d a x.2 n : ℂ)) *
              (∑ y ∈ P, ((ArithmeticFunction.moebius y.1 : ℝ) / gamma d y.2 * indCoprime d a y.2 n : ℂ)) := by
          unfold sieveBeta
          rw [hα, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_div, Complex.ofReal_pow,
            sq, Complex.ofReal_sum]
          simp_rw [Complex.ofReal_sum]
          rw [sum_sigma']
          push_cast; ring
        rw [hβ, mul_assoc, sum_mul_sum]
        have hterm_id : ∀ x ∈ P, ∀ y ∈ P,
            ((ArithmeticFunction.moebius x.1 : ℝ) / gamma d x.2 * indCoprime d a x.2 n : ℂ) *
            ((ArithmeticFunction.moebius y.1 : ℝ) / gamma d y.2 * indCoprime d a y.2 n : ℂ) =
            ∑ q ∈ SF d (R ^ 2), ∑ t ∈ SF d R,
              (((if q ∣ Nat.lcm x.2 y.2 ∧ t ∣ x.2 ∧ t ∣ y.2 then
                  (1 / (t.totient : ℝ)) * (ArithmeticFunction.moebius x.1 : ℝ) *
                    (ArithmeticFunction.moebius y.1 : ℝ)
                else 0) : ℝ) : ℂ) *
              ∑ b ∈ reducedRes q, sCoeff d a q b * phase (-(b : ℝ) * (n : ℝ) / (q : ℝ)) := by
          intro ⟨u₁, r₁⟩ hx ⟨u₂, r₂⟩ hy
          have hu1 : 1 ≤ u₁ := (mem_Icc.mp (mem_sigma.mp hx).1).1
          have hr1 : 1 ≤ r₁ := (mem_Icc.mp (mem_sigma.mp hx).2).1
          have hr1le : r₁ ≤ R / u₁ := (mem_Icc.mp (mem_sigma.mp hx).2).2
          have hr1R : r₁ ≤ R := hr1le.trans (Nat.div_le_self R u₁)
          have hu2 : 1 ≤ u₂ := (mem_Icc.mp (mem_sigma.mp hy).1).1
          have hr2 : 1 ≤ r₂ := (mem_Icc.mp (mem_sigma.mp hy).2).1
          have hr2le : r₂ ≤ R / u₂ := (mem_Icc.mp (mem_sigma.mp hy).2).2
          have hr2R : r₂ ≤ R := hr2le.trans (Nat.div_le_self R u₂)
          have hlcm_pos : 1 ≤ Nat.lcm r₁ r₂ :=
            Nat.pos_of_ne_zero (mt Nat.lcm_eq_zero_iff.mp (by omega))
          have hlcm_le : Nat.lcm r₁ r₂ ≤ R ^ 2 := by
            calc
              Nat.lcm r₁ r₂ ≤ r₁ * r₂ := Nat.le_of_dvd (by nlinarith) (Nat.lcm_dvd_mul r₁ r₂)
              _ ≤ R * R := Nat.mul_le_mul hr1R hr2R
              _ = R ^ 2 := (sq R).symm
          have hind : ((indCoprime d a r₁ n : ℝ) : ℂ) * ((indCoprime d a r₂ n : ℝ) : ℂ) =
              (indCoprime d a (Nat.lcm r₁ r₂) n : ℂ) := by
            rw [← Complex.ofReal_mul, ← indCoprime_lcm d a (by omega) (by omega) n]
          calc
            ((ArithmeticFunction.moebius u₁ : ℝ) / gamma d r₁ * indCoprime d a r₁ n : ℂ) *
                ((ArithmeticFunction.moebius u₂ : ℝ) / gamma d r₂ * indCoprime d a r₂ n : ℂ)
                = (((ArithmeticFunction.moebius u₁ : ℝ) * (ArithmeticFunction.moebius u₂ : ℝ) /
                    (gamma d r₁ * gamma d r₂) : ℝ) : ℂ) * (indCoprime d a (Nat.lcm r₁ r₂) n : ℂ) := by
                  rw [← hind]; push_cast; ring
            _ = (((ArithmeticFunction.moebius u₁ : ℝ) * (ArithmeticFunction.moebius u₂ : ℝ) *
                  (gamma d (Nat.lcm r₁ r₂) / (gamma d r₁ * gamma d r₂)) : ℝ) : ℂ) *
                ∑ q ∈ SF d (R ^ 2), (if q ∣ Nat.lcm r₁ r₂ then (1 : ℂ) else 0) *
                  ∑ b ∈ reducedRes q, sCoeff d a q b * phase (-(b : ℝ) * (n : ℝ) / (q : ℝ)) := by
                  rw [indCoprime_fourier_eq hlcm_pos hlcm_le had n]; push_cast; ring
            _ = ∑ q ∈ SF d (R ^ 2), ∑ t ∈ SF d R,
                (((if q ∣ Nat.lcm r₁ r₂ ∧ t ∣ r₁ ∧ t ∣ r₂ then
                    (1 / (t.totient : ℝ)) * (ArithmeticFunction.moebius u₁ : ℝ) *
                      (ArithmeticFunction.moebius u₂ : ℝ)
                  else 0) : ℝ) : ℂ) *
                ∑ b ∈ reducedRes q, sCoeff d a q b * phase (-(b : ℝ) * (n : ℝ) / (q : ℝ)) := by
                  rw [gamma_lcm_div_mul hr1 hr2 hr1R, mul_sum]
                  refine sum_congr rfl fun q _ => ?_
                  rw [mul_sum, Complex.ofReal_sum, sum_mul]
                  refine sum_congr rfl fun t _ => ?_
                  have hg_iff : t ∣ Nat.gcd r₁ r₂ ↔ t ∣ r₁ ∧ t ∣ r₂ := Nat.dvd_gcd_iff
                  by_cases hq : q ∣ Nat.lcm r₁ r₂
                  · by_cases ht : t ∣ Nat.gcd r₁ r₂
                    · rw [ite_eq_left hq, ite_eq_left ht, ite_eq_left ⟨hq, hg_iff.mp ht⟩]; push_cast; ring
                    · rw [ite_eq_left hq, ite_eq_right ht, ite_eq_right (fun h => ht (hg_iff.mpr h.2))]; simp
                  · simp [hq]
        -- Combine double sum over P × P and swap with q, t
        have hP_sum : ∑ x ∈ P, ∑ y ∈ P,
              ((ArithmeticFunction.moebius x.1 : ℝ) / gamma d x.2 * indCoprime d a x.2 n : ℂ) *
              ((ArithmeticFunction.moebius y.1 : ℝ) / gamma d y.2 * indCoprime d a y.2 n : ℂ) =
            ∑ q ∈ SF d (R ^ 2),
              (∑ t ∈ SF d R,
                (((1 / (t.totient : ℝ)) *
                  ∑ x ∈ P, ∑ y ∈ P,
                    (if q ∣ Nat.lcm x.2 y.2 ∧ t ∣ x.2 ∧ t ∣ y.2 then
                      (ArithmeticFunction.moebius x.1 : ℝ) * (ArithmeticFunction.moebius y.1 : ℝ)
                    else 0) : ℝ) : ℂ)) *
              ∑ b ∈ reducedRes q, sCoeff d a q b * phase (-(b : ℝ) * (n : ℝ) / (q : ℝ)) := by
          have hrew : ∑ x ∈ P, ∑ y ∈ P,
                ((ArithmeticFunction.moebius x.1 : ℝ) / gamma d x.2 * indCoprime d a x.2 n : ℂ) *
                ((ArithmeticFunction.moebius y.1 : ℝ) / gamma d y.2 * indCoprime d a y.2 n : ℂ) =
              ∑ x ∈ P, ∑ y ∈ P, ∑ q ∈ SF d (R ^ 2), ∑ t ∈ SF d R,
                (((if q ∣ Nat.lcm x.2 y.2 ∧ t ∣ x.2 ∧ t ∣ y.2 then
                    (1 / (t.totient : ℝ)) * (ArithmeticFunction.moebius x.1 : ℝ) *
                      (ArithmeticFunction.moebius y.1 : ℝ)
                  else 0) : ℝ) : ℂ) *
                ∑ b ∈ reducedRes q, sCoeff d a q b * phase (-(b : ℝ) * (n : ℝ) / (q : ℝ)) :=
            sum_congr rfl fun x hx => sum_congr rfl fun y hy => hterm_id x hx y hy
          rw [hrew]
          simp_rw [← sum_mul]
          have hswap1 : ∀ x ∈ P,
              ∑ y ∈ P, ∑ q ∈ SF d (R ^ 2),
                (∑ t ∈ SF d R, (((if q ∣ Nat.lcm x.2 y.2 ∧ t ∣ x.2 ∧ t ∣ y.2 then
                    (1 / (t.totient : ℝ)) * (ArithmeticFunction.moebius x.1 : ℝ) *
                      (ArithmeticFunction.moebius y.1 : ℝ)
                  else 0) : ℝ) : ℂ)) *
                ∑ b ∈ reducedRes q, sCoeff d a q b * phase (-(b : ℝ) * (n : ℝ) / (q : ℝ)) =
              ∑ q ∈ SF d (R ^ 2), ∑ y ∈ P,
                (∑ t ∈ SF d R, (((if q ∣ Nat.lcm x.2 y.2 ∧ t ∣ x.2 ∧ t ∣ y.2 then
                    (1 / (t.totient : ℝ)) * (ArithmeticFunction.moebius x.1 : ℝ) *
                      (ArithmeticFunction.moebius y.1 : ℝ)
                  else 0) : ℝ) : ℂ)) *
                ∑ b ∈ reducedRes q, sCoeff d a q b * phase (-(b : ℝ) * (n : ℝ) / (q : ℝ)) :=
            fun x _ => sum_comm
          rw [sum_congr rfl hswap1, sum_comm]
          refine sum_congr rfl fun q _ => ?_
          simp_rw [← sum_mul]
          congr 1
          have hswap2 : ∀ x ∈ P,
              ∑ y ∈ P, ∑ t ∈ SF d R,
                (((if q ∣ Nat.lcm x.2 y.2 ∧ t ∣ x.2 ∧ t ∣ y.2 then
                    (1 / (t.totient : ℝ)) * (ArithmeticFunction.moebius x.1 : ℝ) *
                      (ArithmeticFunction.moebius y.1 : ℝ)
                  else 0) : ℝ) : ℂ) =
              ∑ t ∈ SF d R, ∑ y ∈ P,
                (((if q ∣ Nat.lcm x.2 y.2 ∧ t ∣ x.2 ∧ t ∣ y.2 then
                    (1 / (t.totient : ℝ)) * (ArithmeticFunction.moebius x.1 : ℝ) *
                      (ArithmeticFunction.moebius y.1 : ℝ)
                  else 0) : ℝ) : ℂ) :=
            fun x _ => sum_comm
          rw [sum_congr rfl hswap2, sum_comm]
          refine sum_congr rfl fun t _ => ?_
          rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [Complex.ofReal_sum, mul_sum]
          refine sum_congr rfl fun y _ => ?_
          by_cases hcond : q ∣ Nat.lcm x.2 y.2 ∧ t ∣ x.2 ∧ t ∣ y.2
          · rw [ite_eq_left hcond, ite_eq_left hcond]; push_cast; ring
          · rw [ite_eq_right hcond, ite_eq_right hcond]; simp
        -- Bijection between the P×P sum and Sqt q t
        have hSqt_eq : ∀ q ∈ SF d (R ^ 2), ∀ t ∈ SF d R,
            ∑ x ∈ P, ∑ y ∈ P,
              (if q ∣ Nat.lcm x.2 y.2 ∧ t ∣ x.2 ∧ t ∣ y.2 then
                (ArithmeticFunction.moebius x.1 : ℝ) * (ArithmeticFunction.moebius y.1 : ℝ)
              else 0) = Sqt q t := by
          intro q hq t ht
          have ht1 : 1 ≤ t := (mem_Icc.mp (mem_filter.mp ht).1).1
          let P' := (Icc 1 (R / t)).sigma (fun l => l.divisors)
          have hsingle : ∀ (F : ℕ → ℕ → ℝ),
              ∑ x ∈ P, (if t ∣ x.2 then F x.1 (x.2 / t) else 0) =
              ∑ z ∈ P', F (z.1 / z.2) z.2 := by
            intro F
            rw [← sum_filter]
            refine Finset.sum_bij (fun x _ => ⟨x.1 * (x.2 / t), x.2 / t⟩) ?_ ?_ ?_ ?_
            · rintro ⟨u, r⟩ hx
              have hxr := (mem_filter.mp hx).1
              have htr : t ∣ r := (mem_filter.mp hx).2
              have hu1 : 1 ≤ u := (mem_Icc.mp (mem_sigma.mp hxr).1).1
              have hr1 : 1 ≤ r := (mem_Icc.mp (mem_sigma.mp hxr).2).1
              have hrle : r ≤ R / u := (mem_Icc.mp (mem_sigma.mp hxr).2).2
              have hr'pos : 1 ≤ r / t :=
                (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using Nat.le_of_dvd (by omega) htr)
              have hl1 : 1 ≤ u * (r / t) := by nlinarith
              have hlR : u * (r / t) ≤ R / t := by
                apply (Nat.le_div_iff_mul_le (by omega)).mpr
                calc
                  u * (r / t) * t = u * (r / t * t) := by ring
                  _ = u * r := by rw [Nat.div_mul_cancel htr]
                  _ ≤ R := by have := (Nat.le_div_iff_mul_le (by omega)).mp hrle; linarith
              exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hl1, hlR⟩,
                Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, by nlinarith⟩⟩
            · rintro ⟨u₁, r₁⟩ h₁ ⟨u₂, r₂⟩ h₂ heq
              have htr1 : t ∣ r₁ := (mem_filter.mp h₁).2
              have htr2 : t ∣ r₂ := (mem_filter.mp h₂).2
              have hr1_eq : r₁ / t = r₂ / t := by
                have := congrArg Sigma.snd heq; simpa using this
              have hl_eq : u₁ * (r₁ / t) = u₂ * (r₂ / t) := by
                have := congrArg Sigma.fst heq; simpa using this
              have hr_eq : r₁ = r₂ := by
                calc
                  r₁ = r₁ / t * t := (Nat.div_mul_cancel htr1).symm
                  _ = r₂ / t * t := by rw [hr1_eq]
                  _ = r₂ := Nat.div_mul_cancel htr2
              have hr'pos : 0 < r₁ / t := by
                have hr1 : 1 ≤ r₁ := (mem_Icc.mp (mem_sigma.mp (mem_filter.mp h₁).1).2).1
                exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using Nat.le_of_dvd (by omega) htr1)
              have hu_eq : u₁ = u₂ := Nat.eq_of_mul_eq_mul_right hr'pos (hr1_eq ▸ hl_eq)
              exact Sigma.ext hu_eq (heq_of_eq hr_eq)
            · rintro ⟨l, r'⟩ hz
              have hl1 : 1 ≤ l := (mem_Icc.mp (mem_sigma.mp hz).1).1
              have hlR : l ≤ R / t := (mem_Icc.mp (mem_sigma.mp hz).1).2
              have hr'd : r' ∣ l := Nat.dvd_of_mem_divisors (mem_sigma.mp hz).2
              have hr'1 : 1 ≤ r' := Nat.pos_of_dvd_of_pos hr'd (by omega)
              let u := l / r'
              have hu1 : 1 ≤ u := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using Nat.le_of_dvd (by omega) hr'd)
              have hul : u * r' = l := Nat.div_mul_cancel hr'd
              have hur : u * (t * r') ≤ R := by
                have hlRt : l * t ≤ R := (Nat.le_div_iff_mul_le (by omega)).mp hlR
                calc
                  u * (t * r') = (u * r') * t := by ring
                  _ = l * t := by rw [hul]
                  _ ≤ R := hlRt
              have huR : u ≤ R := by nlinarith
              have htr_le : t * r' ≤ R / u := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
              refine ⟨⟨u, t * r'⟩, ?_, ?_⟩
              · exact mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_Icc.mpr ⟨hu1, huR⟩,
                  mem_Icc.mpr ⟨by nlinarith, htr_le⟩⟩, dvd_mul_right t r'⟩
              · have hdiv : t * r' / t = r' := Nat.mul_div_right r' (by omega)
                exact Sigma.ext (by dsimp; rw [hdiv, hul]) (heq_of_eq (by dsimp; rw [hdiv]))
            · rintro ⟨u, r⟩ hx
              have htr : t ∣ r := (mem_filter.mp hx).2
              have hr1 : 1 ≤ r := (mem_Icc.mp (mem_sigma.mp (mem_filter.mp hx).1).2).1
              have hr'pos : 0 < r / t :=
                (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using Nat.le_of_dvd (by omega) htr)
              dsimp
              rw [Nat.mul_div_cancel u hr'pos]
          have hrew_iff : ∀ r₁ r₂ : ℕ, t ∣ r₁ → t ∣ r₂ →
              (q ∣ Nat.lcm r₁ r₂ ↔ q / Nat.gcd q t ∣ Nat.lcm (r₁ / t) (r₂ / t)) := by
            intro r₁ r₂ ht1' ht2'
            have hlcm_t : Nat.lcm r₁ r₂ = t * Nat.lcm (r₁ / t) (r₂ / t) := by
              conv_lhs => rw [← Nat.mul_div_cancel' ht1', ← Nat.mul_div_cancel' ht2']
              exact Nat.lcm_mul_left t (r₁ / t) (r₂ / t)
            rw [hlcm_t]
            let g := Nat.gcd q t
            let L := Nat.lcm (r₁ / t) (r₂ / t)
            have hgpos : 0 < g := Nat.gcd_pos_of_pos_right q (by omega)
            have hq_eq : q = g * (q / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q t)).symm
            have ht_eq : t = g * (t / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q t)).symm
            have hcop_gt : (q / g).Coprime (t / g) := Nat.coprime_div_gcd_div_gcd hgpos
            change q ∣ t * L ↔ q / g ∣ L
            have h1 : q ∣ t * L ↔ g * (q / g) ∣ g * ((t / g) * L) := by
              conv_lhs => rw [hq_eq, ht_eq, mul_assoc]
            rw [h1, mul_dvd_mul_iff_left hgpos.ne']
            exact ⟨fun h => hcop_gt.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h (t / g)⟩
          have hstep_x : ∑ x ∈ P, ∑ y ∈ P,
                (if q ∣ Nat.lcm x.2 y.2 ∧ t ∣ x.2 ∧ t ∣ y.2 then
                  (ArithmeticFunction.moebius x.1 : ℝ) * (ArithmeticFunction.moebius y.1 : ℝ)
                else 0) =
              ∑ x ∈ P, (if t ∣ x.2 then
                ∑ y ∈ P, (if t ∣ y.2 then
                  (if q / Nat.gcd q t ∣ Nat.lcm (x.2 / t) (y.2 / t) then
                    (ArithmeticFunction.moebius x.1 : ℝ) * (ArithmeticFunction.moebius y.1 : ℝ)
                  else 0)
                else 0)
              else 0) := by
            refine sum_congr rfl fun x _ => ?_
            by_cases htx : t ∣ x.2
            · rw [ite_eq_left htx]
              refine sum_congr rfl fun y _ => ?_
              by_cases hty : t ∣ y.2
              · simp only [htx, hty, and_true, ite_eq_left, hrew_iff x.2 y.2 htx hty]
              · simp [hty]
            · rw [ite_eq_right htx]
              apply sum_eq_zero; intro y _; simp [htx]
          rw [hstep_x]
          rw [hsingle (fun u₁ r'₁ => ∑ y ∈ P, if t ∣ y.2 then
            (if q / Nat.gcd q t ∣ Nat.lcm r'₁ (y.2 / t) then
              (ArithmeticFunction.moebius u₁ : ℝ) * (ArithmeticFunction.moebius y.1 : ℝ)
            else 0) else 0)]
          have hstep_y : ∀ z₁ ∈ P',
              (∑ y ∈ P, if t ∣ y.2 then
                (if q / Nat.gcd q t ∣ Nat.lcm z₁.2 (y.2 / t) then
                  (ArithmeticFunction.moebius (z₁.1 / z₁.2) : ℝ) * (ArithmeticFunction.moebius y.1 : ℝ)
                else 0) else 0) =
              ∑ z₂ ∈ P',
                (if q / Nat.gcd q t ∣ Nat.lcm z₁.2 z₂.2 then
                  (ArithmeticFunction.moebius (z₁.1 / z₁.2) : ℝ) *
                    (ArithmeticFunction.moebius (z₂.1 / z₂.2) : ℝ)
                else 0) := by
            intro z₁ _
            exact hsingle (fun u₂ r'₂ =>
              if q / Nat.gcd q t ∣ Nat.lcm z₁.2 r'₂ then
                (ArithmeticFunction.moebius (z₁.1 / z₁.2) : ℝ) * (ArithmeticFunction.moebius u₂ : ℝ)
              else 0)
          rw [sum_congr rfl hstep_y]
          dsimp [P', Sqt, rrA]
          rw [Finset.sum_sigma]
          refine sum_congr rfl fun l₁ _ => ?_
          simp_rw [Finset.sum_sigma]
          exact sum_comm
        rw [hP_sum, mul_sum]
        refine sum_congr rfl fun q hq => ?_
        rw [← mul_assoc, mul_sum]
        refine sum_congr rfl fun b _ => ?_
        dsimp [w]
        have hcoeff : ∑ t ∈ SF d R,
            (((1 / (t.totient : ℝ)) *
              ∑ x ∈ P, ∑ y ∈ P,
                (if q ∣ Nat.lcm x.2 y.2 ∧ t ∣ x.2 ∧ t ∣ y.2 then
                  (ArithmeticFunction.moebius x.1 : ℝ) * (ArithmeticFunction.moebius y.1 : ℝ)
                else 0) : ℝ) : ℂ) =
            ((∑ t ∈ SF d R, (1 / (t.totient : ℝ)) * Sqt q t : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine sum_congr rfl fun t ht => ?_
          rw [hSqt_eq q hq t ht]
        rw [hcoeff]
        push_cast; ring
    
    exact ⟨hall.2.1, hall.2.2⟩
  refine ⟨c₁, ?_, ?_⟩
  · intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp (mem_filter.mp hq).1).1
    have hb_ne : (reducedRes q).Nonempty := by
      have hpos : 0 < (reducedRes q).card := by
        simpa [reducedRes, Nat.totient, Nat.coprime_comm] using Nat.totient_pos.mpr hq1
      exact Finset.card_pos.mp hpos
    obtain ⟨b, hb⟩ := hb_ne
    have h := hexp.1 q hq b hb
    have hnorm : ‖sCoeff d a q b * (((1 / G d R) * ∑ t ∈ SF d R, (1 / (t.totient : ℝ)) * Sqt q t : ℝ) : ℂ)‖ = |c₁ q| := by
      unfold sCoeff; dsimp [c₁]
      rw [mul_right_comm, ← Complex.ofReal_mul, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rwa [hnorm] at h
  · intro n
    rw [hexp.2 n]
    refine Finset.sum_congr rfl fun q _ => ?_
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold sCoeff; dsimp [c₁]; push_cast; ring

/-- Periodicity of `phase` under integer shifts. -/
lemma phase_add_int (x : ℝ) (k : ℤ) : phase (x + (k : ℝ)) = phase x := by
  rw [phase_add, phase_int, mul_one]

/-- Compatibility of `rootMod W b q` under divisibility `q ∣ L`. -/
lemma rootMod_sub_dvd_of_dvd {W b q L : ℕ} (hq : 1 ≤ q) (hL1 : 1 ≤ L) (hL : Nat.Coprime L W) (hd : q ∣ L) :
    (q : ℤ) ∣ (rootMod W b L : ℤ) - (rootMod W b q : ℤ) := by
  have h1 : (q : ℤ) ∣ (W : ℤ) * (rootMod W b L : ℤ) + (b : ℤ) :=
    (Int.ofNat_dvd.mpr hd).trans (rootMod_dvd hL1 hL)
  have h2 : (q : ℤ) ∣ (W : ℤ) * (rootMod W b q : ℤ) + (b : ℤ) :=
    rootMod_dvd hq (hL.coprime_dvd_left hd)
  have hsub : (q : ℤ) ∣ (W : ℤ) * ((rootMod W b L : ℤ) - (rootMod W b q : ℤ)) := by
    have heq : (W : ℤ) * ((rootMod W b L : ℤ) - (rootMod W b q : ℤ)) =
        ((W : ℤ) * (rootMod W b L : ℤ) + (b : ℤ)) - ((W : ℤ) * (rootMod W b q : ℤ) + (b : ℤ)) := by ring
    rw [heq]; exact dvd_sub h1 h2
  have hcop : IsCoprime (q : ℤ) (W : ℤ) := Nat.isCoprime_iff_coprime.mpr (hL.coprime_dvd_left hd)
  exact hcop.dvd_of_dvd_mul_left hsub

/-- Exact reduced-fraction Fourier expansion of the congruence indicator `(L : ℤ) ∣ W * x + b`. -/
lemma ind_dvd_shifted_fourier {W b L : ℕ} (hL : 1 ≤ L) (hLW : Nat.Coprime L W) (x : ℤ) :
    (if (L : ℤ) ∣ (W : ℤ) * x + (b : ℤ) then (1 : ℂ) else 0) =
      ((1 / (L : ℝ) : ℝ) : ℂ) *
        ∑ q ∈ L.divisors, ∑ r ∈ reducedRes q,
          phase ((r : ℝ) * (rootMod W b q : ℝ) / (q : ℝ)) * phase (-(r : ℝ) * (x : ℝ) / (q : ℝ)) := by
  have hdvd_iff : (L : ℤ) ∣ (W : ℤ) * x + (b : ℤ) ↔ (L : ℤ) ∣ x - (rootMod W b L : ℤ) := by
    have hr := rootMod_dvd (a := b) hL hLW
    have heq : (W : ℤ) * x + (b : ℤ) - ((W : ℤ) * (rootMod W b L : ℤ) + (b : ℤ)) =
        (W : ℤ) * (x - (rootMod W b L : ℤ)) := by ring
    have hcop : IsCoprime (L : ℤ) (W : ℤ) := Nat.isCoprime_iff_coprime.mpr hLW
    constructor
    · intro h; exact hcop.dvd_of_dvd_mul_left (heq ▸ dvd_sub h hr)
    · intro h
      have h2 := dvd_add (dvd_mul_of_dvd_right h (W : ℤ)) hr
      rwa [show (W : ℤ) * (x - (rootMod W b L : ℤ)) + ((W : ℤ) * (rootMod W b L : ℤ) + (b : ℤ)) =
        (W : ℤ) * x + (b : ℤ) by ring] at h2
  have horth := phase_orthog hL (x - (rootMod W b L : ℤ))
  simp only [hdvd_iff]
  have hlhs : (if (L : ℤ) ∣ x - (rootMod W b L : ℤ) then (1 : ℂ) else 0) =
      ((1 / (L : ℝ) : ℝ) : ℂ) * ∑ t ∈ Finset.range L, phase (-(t : ℝ) * ((x - (rootMod W b L : ℤ) : ℤ) : ℝ) / (L : ℝ)) := by
    simpa [mul_comm] using horth.symm
  rw [hlhs]; congr 1
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun t _ => (⟨L / Nat.gcd L t, t / Nat.gcd L t⟩ : Σ q : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro t ht
    have htL := Finset.mem_range.mp ht
    set g := Nat.gcd L t
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left t hL
    have hgL : g ∣ L := Nat.gcd_dvd_left L t
    have hgt : g ∣ t := Nat.gcd_dvd_right L t
    exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hgL, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_div_of_lt_of_dvd hgL htL),
        (Nat.coprime_div_gcd_div_gcd hg_pos).symm⟩⟩
  · intro t₁ _ t₂ _ heq
    have hq := congrArg Sigma.fst heq
    have hr := congrArg Sigma.snd heq
    dsimp at hq hr
    set g₁ := Nat.gcd L t₁; set g₂ := Nat.gcd L t₂
    have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_left L t₁)
    have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_left L t₂)
    have hqpos : 0 < L / g₁ := Nat.div_pos (Nat.le_of_dvd hL (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hL)
    have hg : g₁ = g₂ := Nat.eq_of_mul_eq_mul_left hqpos (by rw [h1, hq, h2])
    have hg' : L.gcd t₁ = L.gcd t₂ := hg
    have hr' : t₁ / L.gcd t₁ = t₂ / L.gcd t₂ := hr
    rw [← Nat.div_mul_cancel (Nat.gcd_dvd_right L t₁), ← Nat.div_mul_cancel (Nat.gcd_dvd_right L t₂), hr', hg']
  · rintro ⟨q, r⟩ hqr
    have hq_div := Nat.mem_divisors.mp (Finset.mem_sigma.mp hqr).1
    have hr_f := Finset.mem_filter.mp (Finset.mem_sigma.mp hqr).2
    have hqpos : 1 ≤ q := Nat.pos_of_dvd_of_pos hq_div.1 hL
    have hrlt : r < q := Finset.mem_range.mp hr_f.1
    set g := L / q
    have hgq : q * g = L := Nat.mul_div_cancel' hq_div.1
    have hgpos : 0 < g := Nat.div_pos (Nat.le_of_dvd hL hq_div.1) hqpos
    have hgcd : Nat.gcd L (r * g) = g := by
      rw [← hgq, Nat.gcd_mul_right, hr_f.2.symm.gcd_eq_one, one_mul]
    refine ⟨r * g, Finset.mem_range.mpr (by nlinarith), ?_⟩
    exact Sigma.ext (by dsimp; rw [hgcd, ← hgq, Nat.mul_div_cancel _ hgpos])
      (heq_of_eq (by dsimp; rw [hgcd, Nat.mul_div_cancel _ hgpos]))
  · intro t _
    set g := Nat.gcd L t
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left t hL
    have hgL : g ∣ L := Nat.gcd_dvd_left L t
    have hgt : g ∣ t := Nat.gcd_dvd_right L t
    set q := L / g; set r := t / g
    have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hL hgL) hg_pos
    have hq_dvd : q ∣ L := Nat.div_dvd_of_dvd hgL
    have hratio : (t : ℝ) / (L : ℝ) = (r : ℝ) / (q : ℝ) := by
      have h1 : (t : ℝ) = (r : ℝ) * (g : ℝ) := by exact_mod_cast (Nat.div_mul_cancel hgt).symm
      have h2 : (L : ℝ) = (q : ℝ) * (g : ℝ) := by exact_mod_cast (Nat.div_mul_cancel hgL).symm
      rw [h1, h2]; field_simp [show (g : ℝ) ≠ 0 by positivity]
    obtain ⟨k, hk⟩ := rootMod_sub_dvd_of_dvd (b := b) hq_pos hL hLW hq_dvd
    have hkR : (rootMod W b L : ℝ) - (rootMod W b q : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
    rw [← phase_add]
    have harg : -(t : ℝ) * ((x - (rootMod W b L : ℤ) : ℤ) : ℝ) / (L : ℝ) =
        ((r : ℝ) * (rootMod W b q : ℝ) / (q : ℝ) + -(r : ℝ) * (x : ℝ) / (q : ℝ)) + ((r * k : ℤ) : ℝ) := by
      rw [show -(t : ℝ) * ((x - (rootMod W b L : ℤ) : ℤ) : ℝ) / (L : ℝ) =
        -((t : ℝ) / (L : ℝ)) * ((x : ℝ) - (rootMod W b L : ℝ)) by push_cast; ring, hratio]
      have hqne : (q : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hqne]
      rw [show (rootMod W b q : ℝ) = (rootMod W b L : ℝ) - (q : ℝ) * (k : ℝ) by linarith]; ring
    rw [harg, phase_add_int]

/-- Elementary exponential sum at a single modulus `p` and root `r0`. -/
def primSum (p : ℕ) (r0 x : ℤ) : ℂ :=
  ∑ a ∈ reducedRes p, phase ((a : ℝ) * (r0 : ℝ) / (p : ℝ)) * phase (-(a : ℝ) * (x : ℝ) / (p : ℝ))

/-- Partial-fraction bijection `reducedRes m × reducedRes n ≃ reducedRes (m * n)` for coprime `m, n`. -/
lemma sum_reducedRes_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n)
    (f : ℕ → ℂ) (g : ℕ → ℂ) (h : ℕ → ℂ)
    (hcompat : ∀ a₁ ∈ reducedRes m, ∀ a₂ ∈ reducedRes n,
      f a₁ * g a₂ = h (Nat.mod (a₁ * n + a₂ * m) (m * n))) :
    (∑ a₁ ∈ reducedRes m, f a₁) * (∑ a₂ ∈ reducedRes n, g a₂) = ∑ a ∈ reducedRes (m * n), h a := by
  rw [Finset.sum_mul_sum]
  let φ : ℕ × ℕ → ℕ := fun p => Nat.mod (p.1 * n + p.2 * m) (m * n)
  have hmaps : ∀ p ∈ reducedRes m ×ˢ reducedRes n, φ p ∈ reducedRes (m * n) := by
    rintro ⟨a₁, a₂⟩ hp
    have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    have hm1 : a₁ * n + a₂ * m ≡ a₁ * n [MOD m] := by
      rw [Nat.ModEq]; simp
    have hm2 : a₁ * n + a₂ * m ≡ a₂ * m [MOD n] := by
      rw [Nat.ModEq]; simp
    have hc_of : ∀ x y k : ℕ, x ≡ y [MOD k] → Nat.Coprime y k → Nat.Coprime x k := fun x y k hxy hy => by
      rw [Nat.Coprime, Nat.gcd_comm x k, Nat.gcd_rec, show x % k = y % k from hxy, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hy
    have hc : Nat.Coprime (a₁ * n + a₂ * m) (m * n) :=
      Nat.Coprime.mul_right (hc_of _ _ _ hm1 (h1.mul_left hcop.symm)) (hc_of _ _ _ hm2 (h2.mul_left hcop))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hm hn)),
      hc_of _ _ _ (Nat.mod_modEq _ _) hc⟩
  have hinj : ∀ p ∈ reducedRes m ×ˢ reducedRes n, ∀ q ∈ reducedRes m ×ˢ reducedRes n, φ p = φ q → p = q := by
    rintro ⟨a₁, a₂⟩ hp ⟨b₁, b₂⟩ hq heq
    have ha1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
    have ha2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
    have hb1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).1
    have hb2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).1
    have hmod : a₁ * n + a₂ * m ≡ b₁ * n + b₂ * m [MOD m * n] := heq
    have hm1 : a₁ * n ≡ b₁ * n [MOD m] := by
      have h0 := hmod.of_dvd (dvd_mul_right m n)
      exact (show a₁ * n ≡ a₁ * n + a₂ * m [MOD m] by rw [Nat.ModEq]; simp).trans
        (h0.trans (by rw [Nat.ModEq]; simp))
    have hm2 : a₂ * m ≡ b₂ * m [MOD n] := by
      have h0 := hmod.of_dvd (dvd_mul_left n m)
      exact (show a₂ * m ≡ a₁ * n + a₂ * m [MOD n] by rw [Nat.ModEq]; simp).trans
        (h0.trans (by rw [Nat.ModEq]; simp))
    have e1 := Nat.ModEq.cancel_right_of_coprime hcop hm1
    have e2 := Nat.ModEq.cancel_right_of_coprime hcop.symm hm2
    exact Prod.ext (e1.eq_of_lt_of_lt ha1 hb1) (e2.eq_of_lt_of_lt ha2 hb2)
  have himg : (reducedRes m ×ˢ reducedRes n).image φ = reducedRes (m * n) := by
    refine Finset.eq_of_subset_of_card_le (fun a ha => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha; exact hmaps p hp) ?_
    rw [Finset.card_image_of_injOn hinj, Finset.card_product]
    have hcard : ∀ k : ℕ, (reducedRes k).card = k.totient := fun k => by
      simp [reducedRes, Nat.totient, Nat.coprime_comm]
    rw [hcard m, hcard n, hcard (m * n), Nat.totient_mul hcop]
  rw [← himg, Finset.sum_image hinj, ← Finset.sum_product']
  exact Finset.sum_congr rfl fun p hp =>
    hcompat p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2

/-- Factorization of a shifted `reducedRes q` sum over prime factors of a squarefree `q`. -/
lemma reducedRes_shifted_eq_prod_primes {W b q : ℕ} {s x : ℤ}
    (hq : Squarefree q) (hcop : Nat.Coprime q W) :
    (∑ a ∈ reducedRes q, phase ((a : ℝ) * ((rootMod W b q : ℤ) - s : ℤ) / (q : ℝ)) *
      phase (-(a : ℝ) * (x : ℝ) / (q : ℝ))) =
    ∏ p ∈ q.primeFactors, primSum p ((rootMod W b p : ℤ) - s) x := by
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ Nat.Coprime p W) →
      (∑ a ∈ reducedRes (∏ p ∈ S, p),
        phase ((a : ℝ) * ((rootMod W b (∏ p ∈ S, p) : ℤ) - s : ℤ) / ((∏ p ∈ S, p : ℕ) : ℝ)) *
        phase (-(a : ℝ) * (x : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ))) =
      ∏ p ∈ S, primSum p ((rootMod W b p : ℤ) - s) x := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have hr1 : reducedRes 1 = {0} := by decide
      simp [hr1, phase_zero]
    | @insert p S hpS ih =>
      intro hS
      have hp := hS p (Finset.mem_insert_self p S)
      have hS' : ∀ r ∈ S, r.Prime ∧ Nat.Coprime r W := fun r hr => hS r (Finset.mem_insert_of_mem hr)
      set m := ∏ r ∈ S, r
      have hm1 : 1 ≤ m := Finset.prod_pos fun r hr => (hS' r hr).1.pos
      have hmW : Nat.Coprime m W := Nat.Coprime.prod_left fun r hr => (hS' r hr).2
      have hpm : Nat.Coprime p m := Nat.Coprime.prod_right fun r hr =>
        (Nat.coprime_primes hp.1 (hS' r hr).1).mpr (fun h => hpS (h ▸ hr))
      rw [Finset.prod_insert hpS, Finset.prod_insert hpS, ← ih hS']
      symm
      refine sum_reducedRes_mul hp.1.one_le hm1 hpm _ _ _ fun a₁ _ a₂ _ => ?_
      set raw := a₁ * m + a₂ * p
      set a := Nat.mod raw (p * m)
      have hdiv_mod : (raw : ℝ) = (a : ℝ) + ((p * m : ℕ) : ℝ) * ((raw / (p * m) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mod_add_div raw (p * m)).symm
      obtain ⟨k₁, hk₁⟩ := rootMod_sub_dvd_of_dvd (b := b) hp.1.one_le (Nat.mul_pos hp.1.pos hm1) (hp.2.mul_left hmW) (dvd_mul_right p m)
      obtain ⟨k₂, hk₂⟩ := rootMod_sub_dvd_of_dvd (b := b) hm1 (Nat.mul_pos hp.1.pos hm1) (hp.2.mul_left hmW) (dvd_mul_left m p)
      have hk1R : (rootMod W b (p * m) : ℝ) - (rootMod W b p : ℝ) = (p : ℝ) * (k₁ : ℝ) := by exact_mod_cast hk₁
      have hk2R : (rootMod W b (p * m) : ℝ) - (rootMod W b m : ℝ) = (m : ℝ) * (k₂ : ℝ) := by exact_mod_cast hk₂
      simp only [← phase_add]
      set Rpm : ℤ := (rootMod W b (p * m) : ℤ) - s - x
      let K_int : ℤ := -((a₁ : ℤ) * k₁ + (a₂ : ℤ) * k₂) + ((raw / (p * m) : ℕ) : ℤ) * Rpm
      have harg : (a₁ : ℝ) * ((rootMod W b p : ℤ) - s : ℤ) / (p : ℝ) + -(a₁ : ℝ) * (x : ℝ) / (p : ℝ) +
          ((a₂ : ℝ) * ((rootMod W b m : ℤ) - s : ℤ) / (m : ℝ) + -(a₂ : ℝ) * (x : ℝ) / (m : ℝ)) =
          ((a : ℝ) * ((rootMod W b (p * m) : ℤ) - s : ℤ) / ((p * m : ℕ) : ℝ) +
            -(a : ℝ) * (x : ℝ) / ((p * m : ℕ) : ℝ)) + (K_int : ℝ) := by
        dsimp [K_int, Rpm]
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        push_cast at hdiv_mod ⊢
        field_simp [hp0, hm0]
        have hraw : (raw : ℝ) = (a₁ : ℝ) * (m : ℝ) + (a₂ : ℝ) * (p : ℝ) := by exact_mod_cast rfl
        have hr1 : (rootMod W b p : ℝ) = (rootMod W b (p * m) : ℝ) - (p : ℝ) * (k₁ : ℝ) := by linarith
        have hr2 : (rootMod W b m : ℝ) = (rootMod W b (p * m) : ℝ) - (m : ℝ) * (k₂ : ℝ) := by linarith
        have ha_eq : (a : ℝ) = (a₁ : ℝ) * (m : ℝ) + (a₂ : ℝ) * (p : ℝ) - (p : ℝ) * (m : ℝ) * ((raw / (p * m) : ℕ) : ℝ) := by linarith
        have hqc : ((((raw : ℤ) / ((p : ℤ) * (m : ℤ)) : ℤ)) : ℝ) = ((raw / (p * m) : ℕ) : ℝ) := by rw [← Nat.cast_mul, ← Int.natCast_ediv]; norm_cast
        rw [hr1, hr2, ha_eq, hqc]; ring
      rw [harg, phase_add_int]
  conv_lhs => rw [squarefree_eq_prod_primeFactors hq]
  exact hgen q.primeFactors fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)⟩

/-- Generic assembly of a prime-indexed product of `reducedRes p` exponential sums into a single
`reducedRes (∏ S)` sum, preserving the product of coefficient bounds. -/
lemma prod_primes_reducedRes_assemble (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (α : ℕ → ℕ → ℂ) (B : ℕ → ℝ) (hB_nn : ∀ p ∈ S, 0 ≤ B p)
    (hα : ∀ p ∈ S, ∀ a ∈ reducedRes p, ‖α p a‖ ≤ B p) :
    ∃ β : ℕ → ℂ,
      (∀ a ∈ reducedRes (∏ p ∈ S, p), ‖β a‖ ≤ ∏ p ∈ S, B p) ∧
      (∀ x : ℤ, (∏ p ∈ S, ∑ a ∈ reducedRes p, α p a * phase (-(a : ℝ) * (x : ℝ) / (p : ℝ))) =
        ∑ a ∈ reducedRes (∏ p ∈ S, p), β a * phase (-(a : ℝ) * (x : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ))) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, fun _ _ => by simp, fun x => ?_⟩
    have hr1 : reducedRes 1 = {0} := by decide
    simp [hr1, phase_zero]
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    obtain ⟨β₀, hβ₀_bd, hβ₀_eq⟩ := ih hS' (fun r hr => hB_nn r (Finset.mem_insert_of_mem hr))
      (fun r hr => hα r (Finset.mem_insert_of_mem hr))
    set m := ∏ r ∈ S, r
    have hm1 : 1 ≤ m := Finset.prod_pos fun r hr => (hS' r hr).pos
    have hpm : Nat.Coprime p m := Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hp (hS' r hr)).mpr (fun h => hpS (h ▸ hr))
    let β : ℕ → ℂ := fun a =>
      ∑ x ∈ reducedRes p ×ˢ reducedRes m, if Nat.mod (x.1 * m + x.2 * p) (p * m) = a then α p x.1 * β₀ x.2 else 0
    have hinj : ∀ u ∈ reducedRes p ×ˢ reducedRes m, ∀ v ∈ reducedRes p ×ˢ reducedRes m,
        Nat.mod (u.1 * m + u.2 * p) (p * m) = Nat.mod (v.1 * m + v.2 * p) (p * m) → u = v := by
      rintro ⟨a₁, a₂⟩ hu ⟨b₁, b₂⟩ hv heq
      have hmod : a₁ * m + a₂ * p ≡ b₁ * m + b₂ * p [MOD p * m] := heq
      have e1 := Nat.ModEq.cancel_right_of_coprime hpm
        ((show a₁ * m ≡ a₁ * m + a₂ * p [MOD p] by rw [Nat.ModEq]; simp).trans
          ((hmod.of_dvd (dvd_mul_right p m)).trans (show b₁ * m + b₂ * p ≡ b₁ * m [MOD p] by rw [Nat.ModEq]; simp)))
      have e2 := Nat.ModEq.cancel_right_of_coprime hpm.symm
        ((show a₂ * p ≡ a₁ * m + a₂ * p [MOD m] by rw [Nat.ModEq]; simp).trans
          ((hmod.of_dvd (dvd_mul_left m p)).trans (show b₁ * m + b₂ * p ≡ b₂ * p [MOD m] by rw [Nat.ModEq]; simp)))
      exact Prod.ext
        (e1.eq_of_lt_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hu).1).1)
          (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hv).1).1))
        (e2.eq_of_lt_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hu).2).1)
          (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hv).2).1))
    refine ⟨β, fun a _ => ?_, fun x => ?_⟩
    · rw [Finset.prod_insert hpS]
      dsimp [β]
      by_cases hex : ∃ u ∈ reducedRes p ×ˢ reducedRes m, Nat.mod (u.1 * m + u.2 * p) (p * m) = a
      · obtain ⟨u, hu, hua⟩ := hex
        rw [Finset.sum_eq_single u (fun v hv hne => ite_eq_right fun h => hne (hinj v hv u hu (h.trans hua.symm)))
          (fun h => absurd hu h), ite_eq_left hua, norm_mul]
        exact mul_le_mul (hα p (Finset.mem_insert_self p S) u.1 (Finset.mem_product.mp hu).1)
          (hβ₀_bd u.2 (Finset.mem_product.mp hu).2) (norm_nonneg _) (hB_nn p (Finset.mem_insert_self p S))
      · push Not at hex
        rw [Finset.sum_eq_zero fun u hu => ite_eq_right (hex u hu), norm_zero]
        exact mul_nonneg (hB_nn p (Finset.mem_insert_self p S))
          (Finset.prod_nonneg fun r hr => hB_nn r (Finset.mem_insert_of_mem hr))
    · rw [Finset.prod_insert hpS, Finset.prod_insert hpS, hβ₀_eq x]
      refine sum_reducedRes_mul hp.one_le hm1 hpm _ _ _ fun a₁ ha1 a₂ ha2 => ?_
      have hβ_eval : β (Nat.mod (a₁ * m + a₂ * p) (p * m)) = α p a₁ * β₀ a₂ := by
        dsimp [β]
        rw [Finset.sum_eq_single (a₁, a₂)
          (fun v hv hne => ite_eq_right fun h => hne (hinj v hv (a₁, a₂) (Finset.mem_product.mpr ⟨ha1, ha2⟩) h))
          (fun h => absurd (Finset.mem_product.mpr ⟨ha1, ha2⟩) h), ite_eq_left rfl]
      rw [hβ_eval]
      set raw := a₁ * m + a₂ * p
      have hdiv_mod : (raw : ℝ) = (Nat.mod raw (p * m) : ℝ) + ((p * m : ℕ) : ℝ) * ((raw / (p * m) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mod_add_div raw (p * m)).symm
      have hph : phase (-(a₁ : ℝ) * (x : ℝ) / (p : ℝ)) * phase (-(a₂ : ℝ) * (x : ℝ) / (m : ℝ)) =
          phase (-(Nat.mod raw (p * m) : ℝ) * (x : ℝ) / ((p * m : ℕ) : ℝ)) := by
        rw [← phase_add]
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        have hraw : (raw : ℝ) = (a₁ : ℝ) * (m : ℝ) + (a₂ : ℝ) * (p : ℝ) := by exact_mod_cast rfl
        have harg : -(a₁ : ℝ) * (x : ℝ) / (p : ℝ) + -(a₂ : ℝ) * (x : ℝ) / (m : ℝ) =
            -(Nat.mod raw (p * m) : ℝ) * (x : ℝ) / ((p * m : ℕ) : ℝ) +
              ((-((raw / (p * m) : ℕ) : ℤ) * x : ℤ) : ℝ) := by
          push_cast at hdiv_mod ⊢; field_simp [hp0, hm0]
          have hqc : ((((raw : ℤ) / ((p : ℤ) * (m : ℤ)) : ℤ)) : ℝ) = ((raw / (p * m) : ℕ) : ℝ) := by rw [← Nat.cast_mul, ← Int.natCast_ediv]; norm_cast
          rw [show (Nat.mod raw (p * m) : ℝ) = (a₁ : ℝ) * (m : ℝ) + (a₂ : ℝ) * (p : ℝ) - (p : ℝ) * (m : ℝ) * ((raw / (p * m) : ℕ) : ℝ) by linarith, hqc]; ring
        rw [harg, phase_add_int]
      rw [mul_mul_mul_comm, hph]

/-- Single-prime Ramanujan product identity when `p ∤ (r1 - r2)`. -/
lemma primSum_mul_prime {p : ℕ} {r1 r2 : ℤ} (hp : p.Prime) (hnd : ¬ (p : ℤ) ∣ r1 - r2) :
    ∃ c : ℕ → ℂ, (∀ a ∈ reducedRes p, ‖c a‖ ≤ 2) ∧
      ∀ x : ℤ, primSum p r1 x * primSum p r2 x =
        (-1 : ℂ) + ∑ a ∈ reducedRes p, c a * phase (-(a : ℝ) * (x : ℝ) / (p : ℝ)) := by
  have hrp : reducedRes p = (Finset.range p).erase 0 := by
    ext u; simp only [reducedRes, Finset.mem_filter, Finset.mem_range, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨hu, hc⟩
      exact ⟨fun h0 => by subst h0; rw [Nat.coprime_zero_left] at hc; exact hp.ne_one hc, hu⟩
    · rintro ⟨h0, hu⟩
      exact ⟨hu, (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) hu)).symm⟩
  have hram_all : ∑ u ∈ reducedRes p, phase ((u : ℝ) * ((r1 - r2 : ℤ) : ℝ) / (p : ℝ)) = -1 := by
    have horth := phase_orthog hp.one_le (-(r1 - r2))
    rw [ite_eq_right (fun h => hnd (dvd_neg.mp h))] at horth
    have hsum0 : ∑ u ∈ Finset.range p, phase ((u : ℝ) * ((r1 - r2 : ℤ) : ℝ) / (p : ℝ)) = 0 := by
      have hp0 : ((1 / (p : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos one_pos (by exact_mod_cast hp.pos)).ne'
      have := (mul_eq_zero.mp horth).resolve_left hp0
      exact (Finset.sum_congr rfl fun u _ => by congr 1; push_cast; ring).trans this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos)] at hsum0
    simp only [Nat.cast_zero, zero_mul, zero_div, phase_zero] at hsum0
    rw [hrp]; exact eq_neg_of_add_eq_zero_right hsum0
  let c : ℕ → ℂ := fun a =>
    phase ((a : ℝ) * (r2 : ℝ) / (p : ℝ)) *
      ∑ u ∈ (reducedRes p).erase a, phase ((u : ℝ) * ((r1 - r2 : ℤ) : ℝ) / (p : ℝ))
  refine ⟨c, fun a ha => ?_, fun x => ?_⟩
  · dsimp [c]; rw [norm_mul, norm_phase, one_mul]
    have hsub := Finset.add_sum_erase (reducedRes p) (fun u => phase ((u : ℝ) * ((r1 - r2 : ℤ) : ℝ) / (p : ℝ))) ha
    have heq : ∑ u ∈ (reducedRes p).erase a, phase ((u : ℝ) * ((r1 - r2 : ℤ) : ℝ) / (p : ℝ)) =
        -1 - phase ((a : ℝ) * ((r1 - r2 : ℤ) : ℝ) / (p : ℝ)) := eq_sub_of_add_eq' (hsub.trans hram_all)
    rw [heq]
    exact (norm_sub_le _ _).trans (by rw [norm_neg, norm_one, norm_phase]; norm_num)
  · unfold primSum
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hfib : ∀ uv ∈ reducedRes p ×ˢ reducedRes p, Nat.mod (uv.1 + uv.2) p ∈ Finset.range p := fun uv _ =>
      Finset.mem_range.mpr (Nat.mod_lt (uv.1 + uv.2) hp.pos)
    rw [← Finset.sum_fiberwise_of_maps_to hfib, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos), ← hrp]
    have hterm : ∀ u v a : ℕ, Nat.mod (u + v) p = a →
        phase ((u : ℝ) * (r1 : ℝ) / (p : ℝ)) * phase (-(u : ℝ) * (x : ℝ) / (p : ℝ)) *
          (phase ((v : ℝ) * (r2 : ℝ) / (p : ℝ)) * phase (-(v : ℝ) * (x : ℝ) / (p : ℝ))) =
        phase ((a : ℝ) * (r2 : ℝ) / (p : ℝ)) * phase ((u : ℝ) * ((r1 - r2 : ℤ) : ℝ) / (p : ℝ)) *
          phase (-(a : ℝ) * (x : ℝ) / (p : ℝ)) := by
      intro u v a hva
      have hdiv : ((u + v : ℕ) : ℝ) = (a : ℝ) + (p : ℝ) * (((u + v) / p : ℕ) : ℝ) := by
        exact_mod_cast (show u + v = a + p * ((u + v) / p) by rw [← hva]; exact (Nat.mod_add_div (u + v) p).symm)
      simp only [← phase_add]
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      let k : ℤ := (((u + v) / p : ℕ) : ℤ) * (r2 - x)
      have harg : (u : ℝ) * (r1 : ℝ) / (p : ℝ) + -(u : ℝ) * (x : ℝ) / (p : ℝ) +
          ((v : ℝ) * (r2 : ℝ) / (p : ℝ) + -(v : ℝ) * (x : ℝ) / (p : ℝ)) =
          (a : ℝ) * (r2 : ℝ) / (p : ℝ) + (u : ℝ) * ((r1 - r2 : ℤ) : ℝ) / (p : ℝ) +
            -(a : ℝ) * (x : ℝ) / (p : ℝ) + (k : ℝ) := by
        dsimp [k]; push_cast at hdiv ⊢; field_simp [hp0]
        have hqc : ((((u : ℤ) + (v : ℤ)) / (p : ℤ) : ℤ) : ℝ) = (((u + v) / p : ℕ) : ℝ) := by rw [← Nat.cast_add, ← Int.natCast_ediv]; norm_cast
        rw [hqc, show (v : ℝ) = (a : ℝ) + (p : ℝ) * (((u + v) / p : ℕ) : ℝ) - (u : ℝ) by linarith]; ring
      rw [harg, phase_add_int]
    congr 1
    · refine (Finset.sum_congr rfl fun uv h => hterm uv.1 uv.2 0 (Finset.mem_filter.mp h).2).trans ?_
      simp only [Nat.cast_zero, zero_mul, zero_div, phase_zero, one_mul, mul_one, ← hram_all]
      refine Finset.sum_bij (fun uv _ => uv.1) (fun uv h => (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1) ?_ ?_ fun _ _ => by simp [phase_zero]
      · rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 hu; dsimp at hu; subst hu
        have hv1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2).1
        have hv2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2).1
        have hm1 : Nat.mod (u₁ + v₁) p = 0 := (Finset.mem_filter.mp h1).2
        have hm2 : Nat.mod (u₁ + v₂) p = 0 := (Finset.mem_filter.mp h2).2
        have hmod : u₁ + v₁ ≡ u₁ + v₂ [MOD p] := hm1.trans hm2.symm
        exact Prod.ext rfl ((Nat.ModEq.add_left_cancel' u₁ hmod).eq_of_lt_of_lt hv1 hv2)
      · intro u hu
        rw [hrp, Finset.mem_erase, Finset.mem_range] at hu
        refine ⟨(u, p - u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hrp ▸ Finset.mem_erase.mpr ⟨hu.1, Finset.mem_range.mpr hu.2⟩,
          hrp ▸ Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩, ?_⟩, rfl⟩
        rw [show u + (p - u) = p by omega]; exact Nat.mod_self p
    · refine Finset.sum_congr rfl fun a ha => ?_
      refine (Finset.sum_congr rfl fun uv h => hterm uv.1 uv.2 a (Finset.mem_filter.mp h).2).trans ?_
      dsimp [c]; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_bij (fun uv _ => uv.1) ?_ ?_ ?_ fun _ _ => rfl
      · rintro ⟨u, v⟩ h
        have hu := (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
        have hv := (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2
        rw [hrp, Finset.mem_erase, Finset.mem_range] at hv
        have hmod : Nat.mod (u + v) p = a := (Finset.mem_filter.mp h).2
        have hne : u ≠ a := fun hua => by
          subst hua
          have h1 : Nat.mod (u + v) p = Nat.mod (u + 0) p := hmod.trans (Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)).symm
          exact hv.1 ((Nat.ModEq.add_left_cancel' u h1).eq_of_lt_of_lt hv.2 hp.pos)
        exact Finset.mem_erase.mpr ⟨hne, hu⟩
      · rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 hu; dsimp at hu; subst hu
        have hv1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2).1
        have hv2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2).1
        exact Prod.ext rfl ((Nat.ModEq.add_left_cancel' u₁ ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)).eq_of_lt_of_lt hv1 hv2)
      · intro u hu
        have hne : u ≠ a := (Finset.mem_erase.mp hu).1
        have hum := (Finset.mem_erase.mp hu).2
        have hult := Finset.mem_range.mp (Finset.mem_filter.mp hum).1
        have halt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        let v := Nat.mod (a + p - u) p
        have hv0 : v ≠ 0 := by
          intro h0
          obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
          rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk2
          · simp at hk; omega
          · simp at hk; omega
          · have : p * 2 ≤ p * k := Nat.mul_le_mul_left p hk2; omega
        refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hum, hrp ▸ Finset.mem_erase.mpr ⟨hv0, Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)⟩⟩, ?_⟩, rfl⟩
        change (u + (a + p - u) % p) % p = a
        rw [Nat.add_mod_mod, show u + (a + p - u) = a + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt halt]

/-- Expansion of `wExclZ` over frequency-factorization tuples `qt ∈ QTuple K (R ^ 2) W j`. -/
lemma wExclZ_fourier_qt {K R D b : ℕ} {lam : (Fin K → ℕ) → ℝ} {j : Fin K}
    (hR : 1 ≤ R) (hKD : K ≤ D) (hbW : Nat.Coprime b (TZPS.primorial D)) (x : ℤ) :
    (wExclZ K R (TZPS.primorial D) b lam j x : ℂ) =
      ∑ qt ∈ QTuple K (R ^ 2) (TZPS.primorial D) j,
        (cLcm K R (TZPS.primorial D) j lam qt : ℂ) *
          ∏ i : Fin K, ∏ p ∈ (qt i).primeFactors, primSum p ((rootMod (TZPS.primorial D) b p : ℤ) - (i.val : ℤ)) x := by
  set W := TZPS.primorial D
  set Tj := (TupleBox K R W).filter (fun d => d j = 1)
  have hsq_exp : (wExclZ K R W b lam j x : ℂ) =
      ∑ d ∈ Tj, ∑ e ∈ Tj,
        if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
          ((lam d * lam e : ℝ) : ℂ) *
            ∏ i : Fin K, if ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ (W : ℤ) * (x + (i.val : ℤ)) + (b : ℤ) then (1 : ℂ) else 0
        else 0 := by
    unfold wExclZ; rw [sq, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
    have hd' := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
    have hprod_ind : (∏ i : Fin K, if ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ (W : ℤ) * (x + (i.val : ℤ)) + (b : ℤ) then (1 : ℂ) else 0) =
        if (∀ i : Fin K, (d i : ℤ) ∣ (W : ℤ) * (x + (i.val : ℤ)) + (b : ℤ)) ∧
           (∀ i : Fin K, (e i : ℤ) ∣ (W : ℤ) * (x + (i.val : ℤ)) + (b : ℤ)) then 1 else 0 := by
      have hiff : (∀ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ (W : ℤ) * (x + (i.val : ℤ)) + (b : ℤ)) ↔
          (∀ i : Fin K, (d i : ℤ) ∣ (W : ℤ) * (x + (i.val : ℤ)) + (b : ℤ)) ∧
          (∀ i : Fin K, (e i : ℤ) ∣ (W : ℤ) * (x + (i.val : ℤ)) + (b : ℤ)) := by
        simp only [← forall_and]
        exact forall_congr' fun i => by rw [Int.ofNat_dvd_left, Int.ofNat_dvd_left, Int.ofNat_dvd_left, Nat.lcm_dvd_iff]
      by_cases h : ∀ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ (W : ℤ) * (x + (i.val : ℤ)) + (b : ℤ)
      · rw [ite_eq_left (hiff.mp h)]; exact Finset.prod_eq_one fun i _ => ite_eq_left (h i)
      · rw [ite_eq_right fun hc => h (hiff.mpr hc)]; push Not at h; obtain ⟨i, hi⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    rw [hprod_ind]
    by_cases hall : (∀ i : Fin K, (d i : ℤ) ∣ (W : ℤ) * (x + (i.val : ℤ)) + (b : ℤ)) ∧
        (∀ i : Fin K, (e i : ℤ) ∣ (W : ℤ) * (x + (i.val : ℤ)) + (b : ℤ))
    · have hpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) := fun u v huv =>
        coprime_of_dvd_W_shiftZ hKD huv (hall.1 u) (hall.2 v) (hd' u).2.2.2
      rw [ite_eq_left hall, ite_eq_left hpair, ite_eq_left hall.1, ite_eq_left hall.2, mul_one, Complex.ofReal_mul]
    · by_cases hpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) <;>
        by_cases h1 : ∀ i : Fin K, (d i : ℤ) ∣ (W : ℤ) * (x + (i.val : ℤ)) + (b : ℤ) <;>
        by_cases h2 : ∀ i : Fin K, (e i : ℤ) ∣ (W : ℤ) * (x + (i.val : ℤ)) + (b : ℤ) <;>
        simp [hall, hpair, h1, h2] at hall ⊢
  have _ := hbW; have _ := hR
  rw [hsq_exp]
  have hterm : ∀ d ∈ Tj, ∀ e ∈ Tj,
      (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
        ((lam d * lam e : ℝ) : ℂ) *
          ∏ i : Fin K, if ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ (W : ℤ) * (x + (i.val : ℤ)) + (b : ℤ) then (1 : ℂ) else 0
      else 0) =
      ∑ qt ∈ QTuple K (R ^ 2) W j,
        ((if (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) ∧ (∀ i : Fin K, qt i ∣ Nat.lcm (d i) (e i)) then
            lam d * lam e / (∏ i : Fin K, (Nat.lcm (d i) (e i) : ℝ)) else 0 : ℝ) : ℂ) *
          ∏ i : Fin K, ∏ p ∈ (qt i).primeFactors, primSum p ((rootMod W b p : ℤ) - (i.val : ℤ)) x := by
    intro d hd e he
    by_cases hpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
    · rw [ite_eq_left hpair]
      have hdf := Finset.mem_filter.mp (Finset.mem_filter.mp hd).1
      have hef := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
      have hd' := mem_SqfTupleBox_iff.mp hdf.1
      have he' := mem_SqfTupleBox_iff.mp hef.1
      set L : Fin K → ℕ := fun i => Nat.lcm (d i) (e i)
      have hL1 : ∀ i, 1 ≤ L i := fun i => Nat.lcm_pos (hd' i).1 (he' i).1
      have hLW : ∀ i, Nat.Coprime (L i) W := fun i => (Nat.Coprime.mul_left (hd' i).2.2.2 (he' i).2.2.2).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
      have hLsq : ∀ i, Squarefree (L i) := fun i => by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hp2
        have hp_sq_or : p * p ∣ d i ∨ p * p ∣ e i := by
          have hfd := Nat.factorization_lcm (hd' i).2.2.1.ne_zero (he' i).2.2.1.ne_zero
          have h2 : 2 ≤ (L i).factorization p := by
            have := (Nat.Prime.pow_dvd_iff_le_factorization hp (Nat.ne_of_gt (hL1 i))).mp (pow_two p ▸ hp2)
            exact this
          rw [hfd, Finsupp.sup_apply] at h2
          rcases le_max_iff.mp h2 with h | h
          · left; exact by simpa [sq] using (Nat.Prime.pow_dvd_iff_le_factorization hp (hd' i).2.2.1.ne_zero).mpr h
          · right; exact by simpa [sq] using (Nat.Prime.pow_dvd_iff_le_factorization hp (he' i).2.2.1.ne_zero).mpr h
        rcases hp_sq_or with h | h
        · exact hp.not_isUnit ((hd' i).2.2.1 p h)
        · exact hp.not_isUnit ((he' i).2.2.1 p h)
      have hLpair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (L u) (L v) := fun u v huv => by
        have hdu_dv : Nat.Coprime (d u) (d v) := Nat.coprime_of_dvd fun p hp h1 h2 => by
          have hsub := Finset.prod_dvd_prod_of_subset {u, v} Finset.univ d (Finset.subset_univ _)
          rw [Finset.prod_pair huv] at hsub; exact hp.not_isUnit (hdf.2.1 p ((mul_dvd_mul h1 h2).trans hsub))
        have heu_ev : Nat.Coprime (e u) (e v) := Nat.coprime_of_dvd fun p hp h1 h2 => by
          have hsub := Finset.prod_dvd_prod_of_subset {u, v} Finset.univ e (Finset.subset_univ _)
          rw [Finset.prod_pair huv] at hsub; exact hp.not_isUnit (hef.2.1 p ((mul_dvd_mul h1 h2).trans hsub))
        have h1 : Nat.Coprime (d u) (L v) := (Nat.Coprime.mul_right hdu_dv (hpair u v huv)).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
        have h2 : Nat.Coprime (e u) (L v) := (Nat.Coprime.mul_right (hpair v u huv.symm).symm heu_ev).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
        exact (Nat.Coprime.mul_left h1 h2).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
      have hLprod_sq : Squarefree (∏ i : Fin K, L i) := by
        have hgen : ∀ s : Finset (Fin K), Squarefree (∏ i ∈ s, L i) := fun s => by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert i s his ih =>
            rw [Finset.prod_insert his]
            exact (Nat.squarefree_mul (Nat.Coprime.prod_right fun u hu => hLpair i u fun h => his (h ▸ hu))).mpr ⟨hLsq i, ih⟩
        exact hgen Finset.univ
      have hLprod_le : ∏ i : Fin K, L i ≤ R ^ 2 := by
        calc ∏ i : Fin K, L i ≤ ∏ i : Fin K, (d i * e i) :=
              Finset.prod_le_prod' fun i _ => Nat.le_of_dvd (Nat.mul_pos (hd' i).1 (he' i).1) (Nat.lcm_dvd_mul _ _)
          _ = (∏ i : Fin K, d i) * (∏ i : Fin K, e i) := Finset.prod_mul_distrib
          _ ≤ R * R := Nat.mul_le_mul hdf.2.2 hef.2.2
          _ = R ^ 2 := (sq R).symm
      have hcoord : ∀ i : Fin K,
          (if (L i : ℤ) ∣ (W : ℤ) * (x + (i.val : ℤ)) + (b : ℤ) then (1 : ℂ) else 0) =
          ((1 / (L i : ℝ) : ℝ) : ℂ) * ∑ q ∈ (L i).divisors,
            ∏ p ∈ q.primeFactors, primSum p ((rootMod W b p : ℤ) - (i.val : ℤ)) x := fun i => by
        rw [ind_dvd_shifted_fourier (hL1 i) (hLW i) (x + (i.val : ℤ))]
        congr 1; refine Finset.sum_congr rfl fun q hq => ?_
        have hqd := (Nat.mem_divisors.mp hq).1
        rw [← reducedRes_shifted_eq_prod_primes ((hLsq i).squarefree_of_dvd hqd) ((hLW i).coprime_dvd_left hqd)]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← phase_add, ← phase_add]; congr 1; push_cast; ring
      rw [Finset.prod_congr rfl fun i _ => hcoord i, Finset.prod_mul_distrib, Finset.prod_univ_sum,
        ← Complex.ofReal_prod, Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod, ← mul_assoc, Finset.mul_sum]
      have hsub : Fintype.piFinset (fun i : Fin K => (L i).divisors) ⊆ QTuple K (R ^ 2) W j := by
        intro qt hqt
        have hdvd : ∀ i, qt i ∣ L i := fun i => (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp hqt i)).1
        have hpd := Finset.prod_dvd_prod_of_dvd (s := Finset.univ) qt L fun i _ => hdvd i
        have hLj : L j = 1 := by simp [L, (Finset.mem_filter.mp hd).2, (Finset.mem_filter.mp he).2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_SqfTupleBox_iff.mpr fun i =>
          ⟨Nat.pos_of_dvd_of_pos (hdvd i) (hL1 i),
            (Nat.le_of_dvd (hL1 i) (hdvd i)).trans ((Nat.le_of_dvd (Finset.prod_pos fun k _ => hL1 k)
              (Finset.dvd_prod_of_mem L (Finset.mem_univ i))).trans hLprod_le),
            (hLsq i).squarefree_of_dvd (hdvd i), (hLW i).coprime_dvd_left (hdvd i)⟩,
          hLprod_sq.squarefree_of_dvd hpd,
          (Nat.le_of_dvd (Finset.prod_pos fun k _ => hL1 k) hpd).trans hLprod_le⟩,
          Nat.dvd_one.mp (hLj ▸ hdvd j)⟩
      refine (Finset.sum_congr rfl fun qt hqt => ?_).trans (Finset.sum_subset hsub fun qt _ hnq => ?_)
      · have hdvd : ∀ i, qt i ∣ L i := fun i => (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp hqt i)).1
        rw [ite_eq_left ⟨hpair, hdvd⟩]; push_cast; ring
      · have hnd : ¬ ∀ i, qt i ∣ L i := fun hall => hnq (Fintype.mem_piFinset.mpr fun i =>
          Nat.mem_divisors.mpr ⟨hall i, Nat.ne_of_gt (hL1 i)⟩)
        rw [ite_eq_right fun h => hnd h.2]; simp
    · rw [ite_eq_right hpair]; symm
      exact Finset.sum_eq_zero fun qt _ => by rw [ite_eq_right fun h => hpair h.1]; simp
  rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => hterm d hd e he]
  rw [Finset.sum_congr rfl fun d _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun qt _ => ?_
  unfold cLcm; dsimp only [Tj]; rw [Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun d _ => by rw [Complex.ofReal_sum, Finset.sum_mul]

/-- Helper multiplying a single `q₁` sieveBeta sum by a single `qt` Maynard cluster sum,
canceling shared primes via `primSum_mul_prime`. -/
private lemma pair_prime_product_expand {K D b q₁ : ℕ} {qt : Fin K → ℕ} {j : Fin K}
    (hKD : K ≤ D) (hq1_sq : Squarefree q₁) (hq1_cop : Nat.Coprime q₁ (TZPS.primorial D))
    (hqt_sq : Squarefree (∏ i : Fin K, qt i)) (hqt_cop : ∀ i, Nat.Coprime (qt i) (TZPS.primorial D))
    (hqt_j : qt j = 1) :
    let G := q₁.primeFactors ∩ (∏ i : Fin K, qt i).primeFactors
    let R1 := q₁.primeFactors \ (∏ i : Fin K, qt i).primeFactors
    let R2 := (∏ i : Fin K, qt i).primeFactors \ q₁.primeFactors
    ∃ wD : Finset ℕ → ℕ → ℂ,
      (∀ Ds ∈ G.powerset, ∀ a ∈ reducedRes (∏ p ∈ R1 ∪ R2 ∪ Ds, p), ‖wD Ds a‖ ≤ (2 : ℝ) ^ Ds.card) ∧
      (∀ x : ℤ,
        (∑ r ∈ reducedRes q₁, phase ((r : ℝ) * (rootMod (TZPS.primorial D) b q₁ : ℝ) / (q₁ : ℝ)) *
          phase (-(r : ℝ) * ((x + (j.val : ℤ) : ℤ) : ℝ) / (q₁ : ℝ))) *
        (∏ i : Fin K, ∏ p ∈ (qt i).primeFactors, primSum p ((rootMod (TZPS.primorial D) b p : ℤ) - (i.val : ℤ)) x) =
        ∑ Ds ∈ G.powerset, ∑ a ∈ reducedRes (∏ p ∈ R1 ∪ R2 ∪ Ds, p),
          wD Ds a * phase (-(a : ℝ) * (x : ℝ) / ((∏ p ∈ R1 ∪ R2 ∪ Ds, p : ℕ) : ℝ))) := by
  classical
  set W := TZPS.primorial D
  set q2 := ∏ i : Fin K, qt i
  set G := q₁.primeFactors ∩ q2.primeFactors
  set R1 := q₁.primeFactors \ q2.primeFactors
  set R2 := q2.primeFactors \ q₁.primeFactors
  have hi_ex : ∀ p ∈ q2.primeFactors, ∃ i : Fin K, p ∣ qt i := fun p hp => by
    obtain ⟨i, _, hi⟩ := (Nat.prime_of_mem_primeFactors hp).prime.exists_mem_finset_dvd (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨i, hi⟩
  let iOf : ℕ → Fin K := fun p => if h : p ∈ q2.primeFactors then Classical.choose (hi_ex p h) else j
  have hiOf_dvd : ∀ p ∈ q2.primeFactors, p ∣ qt (iOf p) := fun p hp => by
    dsimp [iOf]; rw [dif_pos hp]; exact Classical.choose_spec (hi_ex p hp)
  have hiOf_ne : ∀ p ∈ q2.primeFactors, iOf p ≠ j := fun p hp heq => by
    have hd := hiOf_dvd p hp
    rw [heq, hqt_j] at hd
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hd
  have hram : ∀ p ∈ G, ∃ c : ℕ → ℂ, (∀ a ∈ reducedRes p, ‖c a‖ ≤ 2) ∧
      ∀ x : ℤ, primSum p ((rootMod W b p : ℤ) - (j.val : ℤ)) x *
        primSum p ((rootMod W b p : ℤ) - ((iOf p).val : ℤ)) x =
        (-1 : ℂ) + ∑ a ∈ reducedRes p, c a * phase (-(a : ℝ) * (x : ℝ) / (p : ℝ)) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1
    have hpD := gt_D_of_mem_primeFactors_coprime hq1_cop (Finset.mem_inter.mp hp).1
    have hne := hiOf_ne p (Finset.mem_inter.mp hp).2
    refine primSum_mul_prime hpp fun hd => ?_
    have hdiff : ((rootMod W b p : ℤ) - (j.val : ℤ)) - ((rootMod W b p : ℤ) - ((iOf p).val : ℤ)) =
        ((iOf p).val : ℤ) - (j.val : ℤ) := by ring
    rw [hdiff] at hd
    have hnat := Int.ofNat_dvd_left.mp hd
    have hpos : 0 < (((iOf p).val : ℤ) - (j.val : ℤ)).natAbs := by
      have : (iOf p).val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    have hle := Nat.le_of_dvd hpos hnat
    have hi := (iOf p).isLt; have hj := j.isLt; omega
  let cRam : ℕ → ℕ → ℂ := fun p => if h : p ∈ G then Classical.choose (hram p h) else fun _ => 0
  have hcRam_bd : ∀ p ∈ G, ∀ a ∈ reducedRes p, ‖cRam p a‖ ≤ 2 := fun p hp => by
    dsimp [cRam]; rw [dif_pos hp]; exact (Classical.choose_spec (hram p hp)).1
  have hcRam_eq : ∀ p ∈ G, ∀ x : ℤ,
      primSum p ((rootMod W b p : ℤ) - (j.val : ℤ)) x *
        primSum p ((rootMod W b p : ℤ) - ((iOf p).val : ℤ)) x =
        (-1 : ℂ) + ∑ a ∈ reducedRes p, cRam p a * phase (-(a : ℝ) * (x : ℝ) / (p : ℝ)) := fun p hp => by
    dsimp [cRam]; rw [dif_pos hp]; exact (Classical.choose_spec (hram p hp)).2
  let α : ℕ → ℕ → ℂ := fun p a =>
    if p ∈ G then cRam p a
    else if p ∈ R1 then phase ((a : ℝ) * (((rootMod W b p : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (p : ℝ))
    else phase ((a : ℝ) * (((rootMod W b p : ℤ) - ((iOf p).val : ℤ) : ℤ) : ℝ) / (p : ℝ))
  let Bfn : ℕ → ℝ := fun p => if p ∈ G then 2 else 1
  have hD_ex : ∀ Ds ∈ G.powerset, ∃ β : ℕ → ℂ,
      (∀ a ∈ reducedRes (∏ p ∈ R1 ∪ R2 ∪ Ds, p), ‖β a‖ ≤ (2 : ℝ) ^ Ds.card) ∧
      (∀ x : ℤ, (∏ p ∈ R1 ∪ R2 ∪ Ds, ∑ a ∈ reducedRes p, α p a * phase (-(a : ℝ) * (x : ℝ) / (p : ℝ))) =
        ∑ a ∈ reducedRes (∏ p ∈ R1 ∪ R2 ∪ Ds, p), β a * phase (-(a : ℝ) * (x : ℝ) / ((∏ p ∈ R1 ∪ R2 ∪ Ds, p : ℕ) : ℝ))) := by
    intro Ds hDs
    have hDsG : Ds ⊆ G := Finset.mem_powerset.mp hDs
    have hpr : ∀ p ∈ R1 ∪ R2 ∪ Ds, p.Prime := fun p hp => by
      simp only [Finset.mem_union] at hp
      rcases hp with (h1 | h2) | h3
      · exact Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp h1).1
      · exact Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp h2).1
      · exact Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp (hDsG h3)).1
    obtain ⟨β, hβ1, hβ2⟩ := prod_primes_reducedRes_assemble (R1 ∪ R2 ∪ Ds) hpr α Bfn
      (fun p _ => by dsimp [Bfn]; split_ifs <;> norm_num)
      (fun p _ a ha => by
        dsimp [α, Bfn]; split_ifs with h1 h2
        · exact hcRam_bd p h1 a ha
        · rw [norm_phase]
        · rw [norm_phase])
    have hd1 : Disjoint R1 R2 := Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hd2 : Disjoint (R1 ∪ R2) Ds := Finset.disjoint_left.mpr fun p h12 h3 => by
      have hg := Finset.mem_inter.mp (hDsG h3)
      rcases Finset.mem_union.mp h12 with h1 | h2
      · exact (Finset.mem_sdiff.mp h1).2 hg.2
      · exact (Finset.mem_sdiff.mp h2).2 hg.1
    have hBprod : ∏ p ∈ R1 ∪ R2 ∪ Ds, Bfn p = (2 : ℝ) ^ Ds.card := by
      have hB1 : ∏ p ∈ R1, Bfn p = 1 := Finset.prod_eq_one fun p hp => by
        dsimp [Bfn]; exact ite_eq_right fun hg => (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hg).2
      have hB2 : ∏ p ∈ R2, Bfn p = 1 := Finset.prod_eq_one fun p hp => by
        dsimp [Bfn]; exact ite_eq_right fun hg => (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hg).1
      have hB3 : ∏ p ∈ Ds, Bfn p = (2 : ℝ) ^ Ds.card := by
        rw [Finset.prod_congr rfl fun p hp => show Bfn p = 2 by dsimp [Bfn]; exact ite_eq_left (hDsG hp), Finset.prod_const]
      rw [Finset.prod_union hd2, Finset.prod_union hd1, hB1, hB2, hB3, one_mul, one_mul]
    exact ⟨β, fun a ha => (hβ1 a ha).trans_eq hBprod, hβ2⟩
  let wD : Finset ℕ → ℕ → ℂ := fun Ds a =>
    if h : Ds ∈ G.powerset then ((-1 : ℂ) ^ (G \ Ds).card) * Classical.choose (hD_ex Ds h) a else 0
  refine ⟨wD, fun Ds hDs a ha => ?_, fun x => ?_⟩
  · dsimp [wD]; rw [dif_pos hDs, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact (Classical.choose_spec (hD_ex Ds hDs)).1 a ha
  · have hq1_eq : (∑ r ∈ reducedRes q₁, phase ((r : ℝ) * (rootMod W b q₁ : ℝ) / (q₁ : ℝ)) *
          phase (-(r : ℝ) * ((x + (j.val : ℤ) : ℤ) : ℝ) / (q₁ : ℝ))) =
        (∏ p ∈ R1, primSum p ((rootMod W b p : ℤ) - (j.val : ℤ)) x) *
        (∏ p ∈ G, primSum p ((rootMod W b p : ℤ) - (j.val : ℤ)) x) := by
      have h1 : (∑ r ∈ reducedRes q₁, phase ((r : ℝ) * (rootMod W b q₁ : ℝ) / (q₁ : ℝ)) *
            phase (-(r : ℝ) * ((x + (j.val : ℤ) : ℤ) : ℝ) / (q₁ : ℝ))) =
          ∏ p ∈ q₁.primeFactors, primSum p ((rootMod W b p : ℤ) - (j.val : ℤ)) x := by
        rw [← reducedRes_shifted_eq_prod_primes (b := b) (s := (j.val : ℤ)) hq1_sq hq1_cop]
        refine Finset.sum_congr rfl fun r _ => by rw [← phase_add, ← phase_add]; congr 1; push_cast; ring
      rw [h1, show q₁.primeFactors = R1 ∪ G from (Finset.sdiff_union_inter _ _).symm, Finset.prod_union (Finset.disjoint_left.mpr fun p ha hb => (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp hb).2)]
    have hq2_eq : (∏ i : Fin K, ∏ p ∈ (qt i).primeFactors, primSum p ((rootMod W b p : ℤ) - (i.val : ℤ)) x) =
        (∏ p ∈ R2, primSum p ((rootMod W b p : ℤ) - ((iOf p).val : ℤ)) x) *
        (∏ p ∈ G, primSum p ((rootMod W b p : ℤ) - ((iOf p).val : ℤ)) x) := by
      have hpair_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin K))) (fun i : Fin K => (qt i).primeFactors) := fun u _ v _ huv =>
        Finset.disjoint_left.mpr fun p hu hv => by
          have hpp := Nat.prime_of_mem_primeFactors hu
          have hsub := Finset.prod_dvd_prod_of_subset {u, v} Finset.univ qt (Finset.subset_univ _)
          rw [Finset.prod_pair huv] at hsub
          exact hpp.not_isUnit (hqt_sq p ((mul_dvd_mul (Nat.dvd_of_mem_primeFactors hu) (Nat.dvd_of_mem_primeFactors hv)).trans hsub))
      have hbi : (Finset.univ : Finset (Fin K)).biUnion (fun i => (qt i).primeFactors) = q2.primeFactors := by
        ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Nat.mem_primeFactors, ne_eq, q2]
        constructor
        · rintro ⟨i, hp, hpi, _⟩
          exact ⟨hp, hpi.trans (Finset.dvd_prod_of_mem qt (Finset.mem_univ i)), hqt_sq.ne_zero⟩
        · rintro ⟨hp, hpq, _⟩
          obtain ⟨i, _, hpi⟩ := hp.prime.exists_mem_finset_dvd hpq
          exact ⟨i, hp, hpi, (hqt_sq.squarefree_of_dvd (Finset.dvd_prod_of_mem qt (Finset.mem_univ i))).ne_zero⟩
      have hcongr : ∀ i : Fin K, ∀ p ∈ (qt i).primeFactors, i = iOf p := fun i p hp => by
        have hp2 : p ∈ q2.primeFactors := hbi ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩
        by_contra hne
        exact (Finset.disjoint_left.mp (hpair_disj (Finset.mem_coe.mpr (Finset.mem_univ i)) (Finset.mem_coe.mpr (Finset.mem_univ (iOf p))) hne)) hp
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hiOf_dvd p hp2,
            (hqt_sq.squarefree_of_dvd (Finset.dvd_prod_of_mem qt (Finset.mem_univ (iOf p)))).ne_zero⟩)
      have h1 : (∏ i : Fin K, ∏ p ∈ (qt i).primeFactors, primSum p ((rootMod W b p : ℤ) - (i.val : ℤ)) x) =
          ∏ p ∈ q2.primeFactors, primSum p ((rootMod W b p : ℤ) - ((iOf p).val : ℤ)) x := by
        rw [← hbi, Finset.prod_biUnion hpair_disj]
        exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun p hp => by rw [hcongr i p hp]
      rw [h1, show q2.primeFactors = R2 ∪ G from by dsimp only [R2, G]; rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter _ _).symm, Finset.prod_union (Finset.disjoint_left.mpr fun p ha hb => (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp hb).1)]
    rw [hq1_eq, hq2_eq]
    have hre : (∏ p ∈ R1, primSum p ((rootMod W b p : ℤ) - (j.val : ℤ)) x) *
          (∏ p ∈ G, primSum p ((rootMod W b p : ℤ) - (j.val : ℤ)) x) *
          ((∏ p ∈ R2, primSum p ((rootMod W b p : ℤ) - ((iOf p).val : ℤ)) x) *
          (∏ p ∈ G, primSum p ((rootMod W b p : ℤ) - ((iOf p).val : ℤ)) x)) =
        (∏ p ∈ R1, primSum p ((rootMod W b p : ℤ) - (j.val : ℤ)) x) *
        (∏ p ∈ R2, primSum p ((rootMod W b p : ℤ) - ((iOf p).val : ℤ)) x) *
        (∏ p ∈ G, ((-1 : ℂ) + ∑ a ∈ reducedRes p, cRam p a * phase (-(a : ℝ) * (x : ℝ) / (p : ℝ)))) := by
      rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun p hp => hcRam_eq p hp x]
    have hswap_g : ∏ p ∈ G, ((-1 : ℂ) + ∑ a ∈ reducedRes p, cRam p a * phase (-(a : ℝ) * (x : ℝ) / (p : ℝ))) =
        ∏ p ∈ G, ((∑ a ∈ reducedRes p, cRam p a * phase (-(a : ℝ) * (x : ℝ) / (p : ℝ))) + (-1 : ℂ)) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [hre, hswap_g, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Ds hDs => ?_
    have hDsG : Ds ⊆ G := Finset.mem_powerset.mp hDs
    have hd1 : Disjoint R1 R2 := Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hd2 : Disjoint (R1 ∪ R2) Ds := Finset.disjoint_left.mpr fun p h12 h3 => by
      have hg := Finset.mem_inter.mp (hDsG h3)
      rcases Finset.mem_union.mp h12 with h1 | h2
      · exact (Finset.mem_sdiff.mp h1).2 hg.2
      · exact (Finset.mem_sdiff.mp h2).2 hg.1
    have hA1 : ∏ p ∈ R1, ∑ a ∈ reducedRes p, α p a * phase (-(a : ℝ) * (x : ℝ) / (p : ℝ)) =
        ∏ p ∈ R1, primSum p ((rootMod W b p : ℤ) - (j.val : ℤ)) x :=
      Finset.prod_congr rfl fun p hp => Finset.sum_congr rfl fun a _ => by
        dsimp [α]
        rw [ite_eq_right fun hg => (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hg).2, ite_eq_left hp]
    have hA2 : ∏ p ∈ R2, ∑ a ∈ reducedRes p, α p a * phase (-(a : ℝ) * (x : ℝ) / (p : ℝ)) =
        ∏ p ∈ R2, primSum p ((rootMod W b p : ℤ) - ((iOf p).val : ℤ)) x :=
      Finset.prod_congr rfl fun p hp => Finset.sum_congr rfl fun a _ => by
        dsimp [α]
        rw [ite_eq_right fun hg => (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hg).1,
          ite_eq_right fun hr1 => (Finset.mem_sdiff.mp hr1).2 (Finset.mem_sdiff.mp hp).1]
    have hA3 : ∏ p ∈ Ds, ∑ a ∈ reducedRes p, α p a * phase (-(a : ℝ) * (x : ℝ) / (p : ℝ)) =
        ∏ p ∈ Ds, ∑ a ∈ reducedRes p, cRam p a * phase (-(a : ℝ) * (x : ℝ) / (p : ℝ)) :=
      Finset.prod_congr rfl fun p hp => Finset.sum_congr rfl fun a _ => by
        dsimp [α]; rw [ite_eq_left (hDsG hp)]
    have hcomb_p : (∏ p ∈ R1, primSum p ((rootMod W b p : ℤ) - (j.val : ℤ)) x) *
          (∏ p ∈ R2, primSum p ((rootMod W b p : ℤ) - ((iOf p).val : ℤ)) x) *
          ((∏ p ∈ Ds, ∑ a ∈ reducedRes p, cRam p a * phase (-(a : ℝ) * (x : ℝ) / (p : ℝ))) *
            ∏ _p ∈ G \ Ds, (-1 : ℂ)) =
        (-1 : ℂ) ^ (G \ Ds).card *
          ∏ p ∈ R1 ∪ R2 ∪ Ds, ∑ a ∈ reducedRes p, α p a * phase (-(a : ℝ) * (x : ℝ) / (p : ℝ)) := by
      rw [Finset.prod_const, Finset.prod_union hd2, Finset.prod_union hd1, hA1, hA2, hA3]; ring
    rw [hcomb_p, (Classical.choose_spec (hD_ex Ds hDs)).2 x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp [wD]; rw [dif_pos hDs]; ring

set_option maxHeartbeats 1600000 in
/-- Main reduced-fraction Fourier expansion of the coupled enveloping-Maynard majorant
`sieveBeta W b R (x + j) * (wExclZ K R W b lam j x / D2_diag)` over `SF W (R ^ 4)` with universal
coefficient decay `‖w q a‖ ≤ 4 * q ^ (-(9 / 10))`. -/
theorem majorant_fourier_expansion {K R D b : ℕ} {B τ : ℝ} {j : Fin K}
    (hK : 1 ≤ K) (hR : 2 ≤ R) (hD10 : 10 ≤ D)
    (hD_K10 : (230 * (K : ℝ)) ^ 10 + 100 ≤ (D : ℝ))
    (hB : 0 ≤ B) (hτ : 0 ≤ τ) (hbW : Nat.Coprime b (TZPS.primorial D)) :
    ∃ w : ℕ → ℕ → ℂ,
      (∀ q ∈ SF (TZPS.primorial D) (R ^ 4), ∀ a ∈ reducedRes q,
        ‖w q a‖ ≤ 4 * (q : ℝ) ^ (-(9 / 10 : ℝ))) ∧
      (∀ x : ℤ,
        ((sieveBeta (TZPS.primorial D) b R (x + (j.val : ℤ)) *
          (wExclZ K R (TZPS.primorial D) b (lambdaOfY K R (TZPS.primorial D) (yMaynard (TZPS.primorial D) B τ R)) j x /
            D2_diag R (TZPS.primorial D) j (yMaynard (TZPS.primorial D) B τ R)) : ℝ) : ℂ) =
        ∑ q ∈ SF (TZPS.primorial D) (R ^ 4), ∑ a ∈ reducedRes q,
          w q a * phase (-(a : ℝ) * (x : ℝ) / (q : ℝ))) := by
  classical
  set W := TZPS.primorial D
  set y := yMaynard W B τ R
  set lam := lambdaOfY K R W y
  set D2 := D2_diag R W j y
  have hD2_ge1 : 1 ≤ D2 := one_le_D2_diag_yMaynard hB hτ hR j
  have hD2_pos : 0 < D2 := by linarith
  have hK_le_D : 32 * (K * K) + 384 * K ≤ D := by
    have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have h2 : (230 * (K : ℝ)) ^ 2 ≤ (230 * (K : ℝ)) ^ 10 := pow_le_pow_right₀ (by linarith) (by decide)
    have h3 : (32 * ((K * K : ℕ) : ℝ) + 384 * (K : ℝ)) ≤ (D : ℝ) := by push_cast; nlinarith
    exact_mod_cast h3
  obtain ⟨c₁, hc1_bd, hsb_eq⟩ := sieveBeta_fourier_factored (d := W) (a := b) (R := R) (by omega) hbW
  let Idx := (SF W (R ^ 2) ×ˢ QTuple K (R ^ 2) W j).sigma fun pq =>
    (pq.1.primeFactors ∩ (∏ i : Fin K, pq.2 i).primeFactors).powerset
  let qOf : (Σ _ : ℕ × (Fin K → ℕ), Finset ℕ) → ℕ := fun z =>
    ∏ p ∈ (z.1.1.primeFactors \ (∏ i : Fin K, z.1.2 i).primeFactors) ∪
          ((∏ i : Fin K, z.1.2 i).primeFactors \ z.1.1.primeFactors) ∪ z.2, p
  let wDOf : (z : Σ _ : ℕ × (Fin K → ℕ), Finset ℕ) → ℕ → ℂ := fun z a =>
    if h : z.1 ∈ SF W (R ^ 2) ×ˢ QTuple K (R ^ 2) W j then
      Classical.choose (pair_prime_product_expand (b := b) (by omega : K ≤ D)
        (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2.1
        (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2.2
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp h).2).1).2.1
        (fun i => (mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp h).2).1).1 i).2.2.2)
        (Finset.mem_filter.mp (Finset.mem_product.mp h).2).2) z.2 a
    else 0
  let w : ℕ → ℕ → ℂ := fun q a =>
    ∑ z ∈ Idx.filter (fun z => qOf z = q), ((c₁ z.1.1 * (cLcm K R W j lam z.1.2 / D2) : ℝ) : ℂ) * wDOf z a
  have hmaps : ∀ z ∈ Idx, qOf z ∈ SF W (R ^ 4) := by
    rintro ⟨⟨q1, qt⟩, Ds⟩ hz
    have hpq := (Finset.mem_sigma.mp hz).1
    have hDs := Finset.mem_powerset.mp (Finset.mem_sigma.mp hz).2
    have hq1_f := Finset.mem_filter.mp (Finset.mem_product.mp hpq).1
    have hqt_f := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp hpq).2).1
    have hqt' := mem_SqfTupleBox_iff.mp hqt_f.1
    set q2 := ∏ i : Fin K, qt i
    have hq1_pos : 1 ≤ q1 := (Finset.mem_Icc.mp hq1_f.1).1
    have hq2_pos : 1 ≤ q2 := Nat.succ_le_of_lt (Finset.prod_pos fun i _ => (hqt' i).1)
    have hq2_cop : Nat.Coprime q2 W := Nat.Coprime.prod_left fun i _ => (hqt' i).2.2.2
    set S := (q1.primeFactors \ q2.primeFactors) ∪ (q2.primeFactors \ q1.primeFactors) ∪ Ds
    have hS_sub : S ⊆ (q1 * q2).primeFactors := fun p hp => by
      simp only [S, Finset.mem_union, Finset.mem_sdiff] at hp
      have hpm : p ∈ q1.primeFactors ∪ q2.primeFactors := by
        rcases hp with (⟨h1, _⟩ | ⟨h2, _⟩) | h3
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ h2
        · exact Finset.mem_union_left _ (Finset.mem_inter.mp (hDs h3)).1
      rwa [Nat.primeFactors_mul (by omega) (by omega)]
    have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS_sub hp)
    have hdvd : qOf ⟨(q1, qt), Ds⟩ ∣ q1 * q2 := by
      exact (Finset.prod_dvd_prod_of_subset S _ id hS_sub).trans (Nat.prod_primeFactors_dvd (q1 * q2))
    have hsq : Squarefree (qOf ⟨(q1, qt), Ds⟩) := by
      have hgen : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → Squarefree (∏ p ∈ T, p) := fun T => by
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert p T hpT ih =>
          intro hT; rw [Finset.prod_insert hpT]
          have hp := hT p (Finset.mem_insert_self p T)
          have hT' : ∀ r ∈ T, r.Prime := fun r hr => hT r (Finset.mem_insert_of_mem hr)
          exact (Nat.squarefree_mul (Nat.Coprime.prod_right fun r hr =>
            (Nat.coprime_primes hp (hT' r hr)).mpr (fun h => hpT (h ▸ hr)))).mpr ⟨hp.squarefree, ih hT'⟩
      exact hgen S hS_pr
    have hle : q1 * q2 ≤ R ^ 4 := by
      calc q1 * q2 ≤ R ^ 2 * R ^ 2 := Nat.mul_le_mul (Finset.mem_Icc.mp hq1_f.1).2 hqt_f.2.2
        _ = R ^ 4 := by ring
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Finset.prod_pos fun p hp => (hS_pr p hp).pos,
      (Nat.le_of_dvd (Nat.mul_pos hq1_pos hq2_pos) hdvd).trans hle⟩,
      hsq, (hq1_f.2.2.mul_left hq2_cop).coprime_dvd_left hdvd⟩
  refine ⟨w, ?_, ?_⟩
  · -- Coefficient decay `‖w q a‖ ≤ 4 * q ^ (-9/10)`
    intro q hq a ha
    have hq1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hq_sq := (Finset.mem_filter.mp hq).2.1
    have hq_cop := (Finset.mem_filter.mp hq).2.2
    have h1 : ‖w q a‖ ≤ (2 : ℝ) / (q.totient : ℝ) *
        (∑ c ∈ SF W (R ^ 2), (48 * (K : ℝ)) ^ c.primeFactors.card / ((c.totient : ℝ) ^ 2)) *
        (∑ tag ∈ Fintype.piFinset (fun _ : q.primeFactors => (Finset.univ : Finset (Fin 3))),
          ∏ p : q.primeFactors, if tag p = 0 then (3 : ℝ) else if tag p = 1 then 16 * (K : ℝ) else 96 * (K : ℝ)) := by
      let Fib := Idx.filter (fun z => qOf z = q)
      let cOf : (Σ _ : ℕ × (Fin K → ℕ), Finset ℕ) → ℕ := fun z =>
        ∏ p ∈ (z.1.1.primeFactors ∩ (∏ i : Fin K, z.1.2 i).primeFactors) \ z.2, p
      let tagOf : (Σ _ : ℕ × (Fin K → ℕ), Finset ℕ) → (q.primeFactors → Fin 3) := fun z p =>
        if (p : ℕ) ∈ z.2 then 2 else if (p : ℕ) ∣ z.1.1 then 0 else 1
      let PBox := SF W (R ^ 2) ×ˢ Fintype.piFinset (fun _ : q.primeFactors => (Finset.univ : Finset (Fin 3)))
      have hmaps2 : ∀ z ∈ Fib, (cOf z, tagOf z) ∈ PBox := by
        rintro ⟨⟨q1, qt⟩, Ds⟩ hz
        have hzi := (Finset.mem_filter.mp hz).1
        have hq1_f := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hzi).1).1
        have hq1_pos := (Finset.mem_Icc.mp hq1_f.1).1
        have hsub : (q1.primeFactors ∩ (∏ i : Fin K, qt i).primeFactors) \ Ds ⊆ q1.primeFactors :=
          Finset.sdiff_subset.trans Finset.inter_subset_left
        have hdvd : cOf ⟨(q1, qt), Ds⟩ ∣ q1 := (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd q1)
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.pos_of_dvd_of_pos hdvd hq1_pos, (Nat.le_of_dvd hq1_pos hdvd).trans (Finset.mem_Icc.mp hq1_f.1).2⟩,
          hq1_f.2.1.squarefree_of_dvd hdvd, hq1_f.2.2.coprime_dvd_left hdvd⟩, Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _⟩
      dsimp [w]
      refine (norm_sum_le _ _).trans ?_
      rw [← Finset.sum_fiberwise_of_maps_to hmaps2]
      have hrhs_eq : (2 : ℝ) / (q.totient : ℝ) *
            (∑ c ∈ SF W (R ^ 2), (48 * (K : ℝ)) ^ c.primeFactors.card / ((c.totient : ℝ) ^ 2)) *
            (∑ tag ∈ Fintype.piFinset (fun _ : q.primeFactors => (Finset.univ : Finset (Fin 3))),
              ∏ p : q.primeFactors, if tag p = 0 then (3 : ℝ) else if tag p = 1 then 16 * (K : ℝ) else 96 * (K : ℝ)) =
          ∑ ct ∈ PBox,
            (2 : ℝ) / (q.totient : ℝ) * ((48 * (K : ℝ)) ^ ct.1.primeFactors.card / ((ct.1.totient : ℝ) ^ 2)) *
              (∏ p : q.primeFactors, if ct.2 p = 0 then (3 : ℝ) else if ct.2 p = 1 then 16 * (K : ℝ) else 96 * (K : ℝ)) := by
        dsimp only [PBox]
        conv_lhs => arg 1; rw [Finset.mul_sum]
        rw [Finset.sum_mul_sum, Finset.sum_product]
      refine (Finset.sum_le_sum (g := fun ct => (2 : ℝ) / (q.totient : ℝ) * ((48 * (K : ℝ)) ^ ct.1.primeFactors.card / ((ct.1.totient : ℝ) ^ 2)) *
        (∏ p : q.primeFactors, if ct.2 p = 0 then (3 : ℝ) else if ct.2 p = 1 then 16 * (K : ℝ) else 96 * (K : ℝ))) fun ct hct => ?_).trans_eq hrhs_eq.symm
      rcases ct with ⟨c, tag⟩
      by_cases hne : (Fib.filter (fun z => (cOf z, tagOf z) = (c, tag))).Nonempty
      · set Sub := Fib.filter (fun z => (cOf z, tagOf z) = (c, tag))
        set S0 := q.primeFactors.filter fun p => if h : p ∈ q.primeFactors then tag ⟨p, h⟩ = 0 else False
        set S1 := q.primeFactors.filter fun p => if h : p ∈ q.primeFactors then tag ⟨p, h⟩ = 1 else False
        set S2 := q.primeFactors.filter fun p => if h : p ∈ q.primeFactors then tag ⟨p, h⟩ = 2 else False
        have hrecon : ∀ z ∈ Sub,
            z.1.1 = c * (∏ p ∈ S0, p) * (∏ p ∈ S2, p) ∧
            (∏ i : Fin K, z.1.2 i) = c * (∏ p ∈ S1, p) * (∏ p ∈ S2, p) ∧
            z.2 = S2 ∧ Disjoint c.primeFactors q.primeFactors := by
          rintro ⟨⟨q1, qt⟩, Ds⟩ hz
          have hzf := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1)
          have hzi := hzf.1
          have hqeq : qOf ⟨(q1, qt), Ds⟩ = q := hzf.2
          have hceq : cOf ⟨(q1, qt), Ds⟩ = c := congrArg Prod.fst (Finset.mem_filter.mp hz).2
          have hteq : tagOf ⟨(q1, qt), Ds⟩ = tag := congrArg Prod.snd (Finset.mem_filter.mp hz).2
          have hpq := (Finset.mem_sigma.mp hzi).1
          have hDs := Finset.mem_powerset.mp (Finset.mem_sigma.mp hzi).2
          have hq1_sq := (Finset.mem_filter.mp (Finset.mem_product.mp hpq).1).2.1
          have hqt_sq := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp hpq).2).1).2.1
          set q2 := ∏ i : Fin K, qt i
          set Sq := (q1.primeFactors \ q2.primeFactors) ∪ (q2.primeFactors \ q1.primeFactors) ∪ Ds
          have hSq_pr : ∀ p ∈ Sq, p.Prime := fun p hp => by
            simp only [Sq, Finset.mem_union, Finset.mem_sdiff] at hp
            rcases hp with (⟨h, _⟩ | ⟨h, _⟩) | h
            · exact Nat.prime_of_mem_primeFactors h
            · exact Nat.prime_of_mem_primeFactors h
            · exact Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp (hDs h)).1
          have hqpf : q.primeFactors = Sq := by
            have hne0 : (∏ r ∈ Sq, r) ≠ 0 := (Finset.prod_pos fun r hr => (hSq_pr r hr).pos).ne'
            rw [← hqeq]; dsimp only [qOf]; ext p; rw [Nat.mem_primeFactors]
            exact ⟨fun ⟨hp, hd, _⟩ => by
              obtain ⟨r, hr, hpr⟩ := hp.prime.exists_mem_finset_dvd hd
              rwa [(Nat.prime_dvd_prime_iff_eq hp (hSq_pr r hr)).mp hpr],
              fun hp => ⟨hSq_pr p hp, Finset.dvd_prod_of_mem id hp, hne0⟩⟩
          have hcpf : c.primeFactors = (q1.primeFactors ∩ q2.primeFactors) \ Ds := by
            have hcp : ∀ r ∈ (q1.primeFactors ∩ q2.primeFactors) \ Ds, r.Prime := fun r hr =>
              Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp (Finset.mem_sdiff.mp hr).1).1
            have hne0 : (∏ r ∈ (q1.primeFactors ∩ q2.primeFactors) \ Ds, r) ≠ 0 := (Finset.prod_pos fun r hr => (hcp r hr).pos).ne'
            rw [← hceq]; dsimp only [cOf]; ext p; rw [Nat.mem_primeFactors]
            exact ⟨fun ⟨hp, hd, _⟩ => by
              obtain ⟨r, hr, hpr⟩ := hp.prime.exists_mem_finset_dvd hd
              rwa [(Nat.prime_dvd_prime_iff_eq hp (hcp r hr)).mp hpr],
              fun hp => ⟨hcp p hp, Finset.dvd_prod_of_mem id hp, hne0⟩⟩
          have hS2 : Ds = S2 := by
            ext p; simp only [S2, Finset.mem_filter]
            constructor
            · intro hp
              have hpq' : p ∈ q.primeFactors := hqpf ▸ Finset.mem_union_right _ hp
              refine ⟨hpq', ?_⟩; rw [dif_pos hpq', ← hteq]; simp [tagOf, hp]
            · rintro ⟨hpq', h⟩; rw [dif_pos hpq', ← hteq] at h; dsimp [tagOf] at h
              by_contra hnd; rw [ite_eq_right hnd] at h; split_ifs at h <;> simp at h
          have hS0 : q1.primeFactors \ q2.primeFactors = S0 := by
            ext p; simp only [S0, Finset.mem_filter, Finset.mem_sdiff]
            constructor
            · rintro ⟨h1, h2⟩
              have hpq' : p ∈ q.primeFactors := hqpf ▸ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h1, h2⟩))
              have hnd : p ∉ Ds := fun hd => h2 (Finset.mem_inter.mp (hDs hd)).2
              refine ⟨hpq', ?_⟩; rw [dif_pos hpq', ← hteq]; simp [tagOf, hnd, Nat.dvd_of_mem_primeFactors h1]
            · rintro ⟨hpq', h⟩; rw [dif_pos hpq', ← hteq] at h; dsimp [tagOf] at h
              by_cases hnd : p ∈ Ds
              · simp [hnd] at h
              · rw [ite_eq_right hnd] at h
                by_cases hd1 : p ∣ q1
                · have h1 : p ∈ q1.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpq', hd1, hq1_sq.ne_zero⟩
                  rw [hqpf] at hpq'; simp only [Sq, Finset.mem_union, Finset.mem_sdiff] at hpq'
                  rcases hpq' with (h' | h') | h'
                  · exact h'
                  · exact absurd h1 h'.2
                  · exact absurd h' hnd
                · simp [hd1] at h
          have hS1 : q2.primeFactors \ q1.primeFactors = S1 := by
            ext p; simp only [S1, Finset.mem_filter, Finset.mem_sdiff]
            constructor
            · rintro ⟨h2, h1⟩
              have hpq' : p ∈ q.primeFactors := hqpf ▸ Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h2, h1⟩))
              have hnd : p ∉ Ds := fun hd => h1 (Finset.mem_inter.mp (hDs hd)).1
              have hnd1 : ¬ p ∣ q1 := fun hd => h1 (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h2, hd, hq1_sq.ne_zero⟩)
              refine ⟨hpq', ?_⟩; rw [dif_pos hpq', ← hteq]; simp [tagOf, hnd, hnd1]
            · rintro ⟨hpq', h⟩; rw [dif_pos hpq', ← hteq] at h; dsimp [tagOf] at h
              by_cases hnd : p ∈ Ds
              · simp [hnd] at h
              · rw [ite_eq_right hnd] at h
                by_cases hd1 : p ∣ q1
                · simp [hd1] at h
                · have hn1 : p ∉ q1.primeFactors := fun h1 => hd1 (Nat.dvd_of_mem_primeFactors h1)
                  rw [hqpf] at hpq'; simp only [Sq, Finset.mem_union, Finset.mem_sdiff] at hpq'
                  rcases hpq' with (h' | h') | h'
                  · exact absurd h'.1 hn1
                  · exact h'
                  · exact absurd h' hnd
          have hdisj : Disjoint c.primeFactors q.primeFactors := Finset.disjoint_left.mpr fun p hc' hq' => by
            rw [hcpf, Finset.mem_sdiff, Finset.mem_inter] at hc'
            rw [hqpf] at hq'; simp only [Sq, Finset.mem_union, Finset.mem_sdiff] at hq'
            rcases hq' with (h | h) | h
            · exact h.2 hc'.1.2
            · exact h.2 hc'.1.1
            · exact hc'.2 h
          have hc_sq : Squarefree c := (Finset.mem_filter.mp (Finset.mem_product.mp hct).1).2.1
          have hq1_eq : q1 = c * (∏ p ∈ S0, p) * (∏ p ∈ S2, p) := by
            dsimp only at hq1_sq
            rw [squarefree_eq_prod_primeFactors hq1_sq, squarefree_eq_prod_primeFactors hc_sq,
              ← hS0, ← hS2, hcpf, ← Finset.prod_union, ← Finset.prod_union]
            · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
              constructor
              · intro h1; by_cases h2 : p ∈ q2.primeFactors
                · by_cases hd : p ∈ Ds
                  · exact Or.inr hd
                  · exact Or.inl (Or.inl ⟨⟨h1, h2⟩, hd⟩)
                · exact Or.inl (Or.inr ⟨h1, h2⟩)
              · rintro ((⟨⟨h1, _⟩, _⟩ | ⟨h1, _⟩) | hd)
                · exact h1
                · exact h1
                · exact (Finset.mem_inter.mp (hDs hd)).1
            · exact Finset.disjoint_left.mpr fun p h1 hd => by
                rcases Finset.mem_union.mp h1 with ha' | hb'
                · exact (Finset.mem_sdiff.mp ha').2 hd
                · exact (Finset.mem_sdiff.mp hb').2 (Finset.mem_inter.mp (hDs hd)).2
            · exact Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).2
          have hq2_eq : q2 = c * (∏ p ∈ S1, p) * (∏ p ∈ S2, p) := by
            rw [squarefree_eq_prod_primeFactors hqt_sq, squarefree_eq_prod_primeFactors hc_sq,
              ← hS1, ← hS2, hcpf, ← Finset.prod_union, ← Finset.prod_union]
            · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
              constructor
              · intro h2; by_cases h1 : p ∈ q1.primeFactors
                · by_cases hd : p ∈ Ds
                  · exact Or.inr hd
                  · exact Or.inl (Or.inl ⟨⟨h1, h2⟩, hd⟩)
                · exact Or.inl (Or.inr ⟨h2, h1⟩)
              · rintro ((⟨⟨_, h2⟩, _⟩ | ⟨h2, _⟩) | hd)
                · exact h2
                · exact h2
                · exact (Finset.mem_inter.mp (hDs hd)).2
            · exact Finset.disjoint_left.mpr fun p h1 hd => by
                rcases Finset.mem_union.mp h1 with ha' | hb'
                · exact (Finset.mem_sdiff.mp ha').2 hd
                · exact (Finset.mem_sdiff.mp hb').2 (Finset.mem_inter.mp (hDs hd)).1
            · exact Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).1
          exact ⟨hq1_eq, hq2_eq, hS2, hdisj⟩
        obtain ⟨z0, hz0⟩ := hne
        obtain ⟨_, _, _, hdisj_cq⟩ := hrecon z0 hz0
        have hc_sq : Squarefree c := (Finset.mem_filter.mp (Finset.mem_product.mp hct).1).2.1
        set q1_v := c * (∏ p ∈ S0, p) * (∏ p ∈ S2, p)
        set q2_v := c * (∏ p ∈ S1, p) * (∏ p ∈ S2, p)
        have hd01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun p h0 h1 => by
          have e0 := (Finset.mem_filter.mp h0).2; have e1 := (Finset.mem_filter.mp h1).2
          have hp := (Finset.mem_filter.mp h0).1; rw [dif_pos hp] at e0 e1; rw [e0] at e1; simp at e1
        have hd02 : Disjoint S0 S2 := Finset.disjoint_left.mpr fun p h0 h2 => by
          have e0 := (Finset.mem_filter.mp h0).2; have e2 := (Finset.mem_filter.mp h2).2
          have hp := (Finset.mem_filter.mp h0).1; rw [dif_pos hp] at e0 e2; rw [e0] at e2; simp at e2
        have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun p h1 h2 => by
          have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
          have hp := (Finset.mem_filter.mp h1).1; rw [dif_pos hp] at e1 e2; rw [e1] at e2; simp at e2
        have hunion_q : S0 ∪ S1 ∪ S2 = q.primeFactors := by
          ext p; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
          · intro hp; rw [dif_pos hp, dif_pos hp, dif_pos hp]
            have ht3 : tag ⟨p, hp⟩ = 0 ∨ tag ⟨p, hp⟩ = 1 ∨ tag ⟨p, hp⟩ = 2 := by omega
            rcases ht3 with ht3 | ht3 | ht3 <;> simp [hp, ht3]
        have hq2_sq : Squarefree q2_v := by
          have h := (hrecon z0 hz0).2.1
          rw [← h]
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz0).1).1).1).2).1).2.1
        have hcard_sub : Sub.card ≤ K ^ q2_v.primeFactors.card := by
          have hinj : ∀ z₁ ∈ Sub, ∀ z₂ ∈ Sub, z₁.1.2 = z₂.1.2 → z₁ = z₂ := by
            rintro ⟨⟨a₁, qt₁⟩, d₁⟩ h1 ⟨⟨a₂, qt₂⟩, d₂⟩ h2 hqt; dsimp at hqt; subst hqt
            have r1 := hrecon _ h1; have r2 := hrecon _ h2
            have ha' : a₁ = a₂ := r1.1.trans r2.1.symm
            have hd' : d₁ = d₂ := r1.2.2.1.trans r2.2.2.1.symm
            subst ha' hd'; rfl
          have hsub : Sub.image (fun z => z.1.2) ⊆
              (Fintype.piFinset (fun _ : Fin K => q2_v.divisors)).filter fun r => ∏ i : Fin K, r i = q2_v := by
            intro qt hqt; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hqt
            have hp := (hrecon z hz).2.1
            exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
              Nat.mem_divisors.mpr ⟨hp ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i), hq2_sq.ne_zero⟩, hp⟩
          exact (Finset.card_image_of_injOn hinj).symm.trans_le ((Finset.card_le_card hsub).trans (card_factorizations_le hq2_sq))
        have hpt : ∀ z ∈ Sub,
            ‖((c₁ z.1.1 * (cLcm K R W j lam z.1.2 / D2) : ℝ) : ℂ) * wDOf z a‖ ≤
              (2 : ℝ) * (48 : ℝ) ^ c.primeFactors.card / ((c.totient : ℝ) ^ 2) *
                ((3 : ℝ) ^ S0.card * (16 : ℝ) ^ S1.card * (96 : ℝ) ^ S2.card / (q.totient : ℝ)) := by
          rintro ⟨⟨q1, qt⟩, Ds⟩ hz
          obtain ⟨hq1e, hq2e, hDse, _⟩ := hrecon _ hz
          have hzf := Finset.mem_filter.mp (Finset.mem_filter.mp hz).1
          have hzi := hzf.1
          have hpq := (Finset.mem_sigma.mp hzi).1
          have hq1_m := (Finset.mem_product.mp hpq).1
          have hqt_m := (Finset.mem_product.mp hpq).2
          have hDs_m := (Finset.mem_sigma.mp hzi).2
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hD2_pos]
          have hb1 := hc1_bd q1 hq1_m
          have hb2 := abs_cLcm_le (by omega) hD10 (by omega) j y (fun _ hr => yMaynard_supp hr)
            (yMaynard_nonneg hB hR) (yMaynard_dec hB hR) hqt_m
          have hb2' : |cLcm K R W j lam qt| / D2 ≤ 2 * (16 : ℝ) ^ (∏ i : Fin K, qt i).primeFactors.card / ((∏ i : Fin K, qt i).totient : ℝ) := by
            rw [div_le_iff₀ hD2_pos]; exact hb2
          have hb3 : ‖wDOf ⟨(q1, qt), Ds⟩ a‖ ≤ (2 : ℝ) ^ Ds.card := by
            dsimp [wDOf]; rw [dif_pos hpq]
            exact (Classical.choose_spec (pair_prime_product_expand (b := b) (by omega : K ≤ D)
              (Finset.mem_filter.mp hq1_m).2.1 (Finset.mem_filter.mp hq1_m).2.2
              (Finset.mem_filter.mp (Finset.mem_filter.mp hqt_m).1).2.1
              (fun i => (mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hqt_m).1).1 i).2.2.2)
              (Finset.mem_filter.mp hqt_m).2)).1 Ds hDs_m a (by rw [show (∏ p ∈ q1.primeFactors \ (∏ i : Fin K, qt i).primeFactors ∪ (∏ i : Fin K, qt i).primeFactors \ q1.primeFactors ∪ Ds, p) = q from hzf.2]; exact ha)
          have hpf_prod : ∀ A B C : Finset ℕ, Disjoint A B → Disjoint (A ∪ B) C →
              (∀ p ∈ A ∪ B ∪ C, p.Prime) →
              ((∏ p ∈ A, p) * (∏ p ∈ B, p) * (∏ p ∈ C, p)).primeFactors = A ∪ B ∪ C ∧
              (((∏ p ∈ A, p) * (∏ p ∈ B, p) * (∏ p ∈ C, p)).totient : ℝ) =
                (∏ p ∈ A, ((p : ℝ) - 1)) * (∏ p ∈ B, ((p : ℝ) - 1)) * (∏ p ∈ C, ((p : ℝ) - 1)) := by
            intro A B C hab habc hpr
            have heq : (∏ p ∈ A, p) * (∏ p ∈ B, p) * (∏ p ∈ C, p) = ∏ p ∈ A ∪ B ∪ C, p := by
              rw [Finset.prod_union habc, Finset.prod_union hab]
            have hne : (∏ p ∈ A ∪ B ∪ C, p) ≠ 0 := (Finset.prod_pos fun p hp => (hpr p hp).pos).ne'
            have hpf : (∏ p ∈ A ∪ B ∪ C, p).primeFactors = A ∪ B ∪ C := by
              ext p; simp only [Nat.mem_primeFactors, ne_eq, hne, not_false_eq_true, and_true]
              exact ⟨fun ⟨hp, hd⟩ => by obtain ⟨r, hr, hpr'⟩ := hp.prime.exists_mem_finset_dvd hd; rwa [(Nat.prime_dvd_prime_iff_eq hp (hpr r hr)).mp hpr'],
                fun hp => ⟨hpr p hp, Finset.dvd_prod_of_mem id hp⟩⟩
            have hsq' : Squarefree (∏ p ∈ A ∪ B ∪ C, p) := by
              have hgen : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → Squarefree (∏ p ∈ T, p) := fun T => by
                induction T using Finset.induction_on with
                | empty => intro _; simp
                | @insert p T hpT ih =>
                  intro hT; rw [Finset.prod_insert hpT]
                  exact (Nat.squarefree_mul (Nat.Coprime.prod_right fun r hr =>
                    (Nat.coprime_primes (hT p (Finset.mem_insert_self _ _)) (hT r (Finset.mem_insert_of_mem hr))).mpr (fun h => hpT (h ▸ hr)))).mpr
                    ⟨(hT p (Finset.mem_insert_self _ _)).squarefree, ih fun r hr => hT r (Finset.mem_insert_of_mem hr)⟩
              exact hgen _ hpr
            rw [heq, hpf, squarefree_totient_eq_prod hsq', hpf, Nat.cast_prod, Finset.prod_union habc, Finset.prod_union hab]
            refine ⟨rfl, ?_⟩
            congr 1; congr 1
            · exact Finset.prod_congr rfl fun p hp => Nat.cast_sub (hpr p (Finset.mem_union_left _ (Finset.mem_union_left _ hp))).one_le
            · exact Finset.prod_congr rfl fun p hp => Nat.cast_sub (hpr p (Finset.mem_union_left _ (Finset.mem_union_right _ hp))).one_le
            · exact Finset.prod_congr rfl fun p hp => Nat.cast_sub (hpr p (Finset.mem_union_right _ hp)).one_le
          have hsub0 : S0 ⊆ q.primeFactors := Finset.filter_subset _ _
          have hsub1 : S1 ⊆ q.primeFactors := Finset.filter_subset _ _
          have hsub2 : S2 ⊆ q.primeFactors := Finset.filter_subset _ _
          have hc0 : Disjoint c.primeFactors S0 := hdisj_cq.mono_right hsub0
          have hc1 : Disjoint c.primeFactors S1 := hdisj_cq.mono_right hsub1
          have hc02 : Disjoint (c.primeFactors ∪ S0) S2 := Finset.disjoint_union_left.mpr ⟨hdisj_cq.mono_right hsub2, hd02⟩
          have hc12 : Disjoint (c.primeFactors ∪ S1) S2 := Finset.disjoint_union_left.mpr ⟨hdisj_cq.mono_right hsub2, hd12⟩
          have hpr_c02 : ∀ p ∈ c.primeFactors ∪ S0 ∪ S2, p.Prime := fun p hp => by
            simp only [Finset.mem_union] at hp; rcases hp with (h | h) | h
            · exact Nat.prime_of_mem_primeFactors h
            · exact Nat.prime_of_mem_primeFactors (hsub0 h)
            · exact Nat.prime_of_mem_primeFactors (hsub2 h)
          have hpr_c12 : ∀ p ∈ c.primeFactors ∪ S1 ∪ S2, p.Prime := fun p hp => by
            simp only [Finset.mem_union] at hp; rcases hp with (h | h) | h
            · exact Nat.prime_of_mem_primeFactors h
            · exact Nat.prime_of_mem_primeFactors (hsub1 h)
            · exact Nat.prime_of_mem_primeFactors (hsub2 h)
          have hf1 := hpf_prod c.primeFactors S0 S2 hc0 hc02 hpr_c02
          have hf2 := hpf_prod c.primeFactors S1 S2 hc1 hc12 hpr_c12
          dsimp only [q1_v] at hq1e; dsimp only [q2_v] at hq2e
          rw [← squarefree_eq_prod_primeFactors hc_sq, ← hq1e] at hf1
          rw [← squarefree_eq_prod_primeFactors hc_sq, ← hq2e] at hf2
          have hfq : (q.totient : ℝ) = (∏ p ∈ S0, ((p : ℝ) - 1)) * (∏ p ∈ S1, ((p : ℝ) - 1)) * (∏ p ∈ S2, ((p : ℝ) - 1)) := by
            rw [squarefree_totient_eq_prod hq_sq, ← hunion_q, Nat.cast_prod,
              Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩), Finset.prod_union hd01]
            congr 1; congr 1
            · exact Finset.prod_congr rfl fun p hp => Nat.cast_sub (Nat.prime_of_mem_primeFactors (hsub0 hp)).one_le
            · exact Finset.prod_congr rfl fun p hp => Nat.cast_sub (Nat.prime_of_mem_primeFactors (hsub1 hp)).one_le
            · exact Finset.prod_congr rfl fun p hp => Nat.cast_sub (Nat.prime_of_mem_primeFactors (hsub2 hp)).one_le
          have hfc : (c.totient : ℝ) = ∏ p ∈ c.primeFactors, ((p : ℝ) - 1) := by
            rw [squarefree_totient_eq_prod hc_sq, Nat.cast_prod]
            exact Finset.prod_congr rfl fun p hp => Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le
          have hS2_ge1 : (1 : ℝ) ≤ ∏ p ∈ S2, ((p : ℝ) - 1) := by
            refine (Finset.prod_const_one (s := S2) (M := ℝ)).symm.trans_le (TZPS.prod_le_prod_nonneg (fun _ _ => zero_le_one) fun p hp => ?_)
            have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (hsub2 hp)).two_le
            linarith
          have hpos_p : ∀ T : Finset ℕ, T ⊆ q.primeFactors → (0 : ℝ) < ∏ p ∈ T, ((p : ℝ) - 1) := fun T hT =>
            Finset.prod_pos fun p hp => by
              have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (hT hp)).two_le
              linarith
          have hc_pos : (0 : ℝ) < (c.totient : ℝ) := by
            exact_mod_cast Nat.totient_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hct).1).1).1
          have hcomb := mul_le_mul (mul_le_mul hb1 hb2' (by positivity) (by positivity)) hb3 (norm_nonneg _) (by positivity)
          dsimp only at hDse
          refine hcomb.trans ?_
          rw [hf1.1, hf1.2, hf2.1, hf2.2, hDse, ← hfc, hfq,
            Finset.card_union_of_disjoint hc02, Finset.card_union_of_disjoint hc0,
            Finset.card_union_of_disjoint hc12, Finset.card_union_of_disjoint hc1]
          have hnum : (3 : ℝ) ^ (c.primeFactors.card + S0.card + S2.card) *
                (2 * (16 : ℝ) ^ (c.primeFactors.card + S1.card + S2.card)) * (2 : ℝ) ^ S2.card =
              2 * (48 : ℝ) ^ c.primeFactors.card * ((3 : ℝ) ^ S0.card * (16 : ℝ) ^ S1.card * (96 : ℝ) ^ S2.card) := by
            simp only [pow_add]
            rw [show (48 : ℝ) = 3 * 16 by norm_num, show (96 : ℝ) = 3 * 16 * 2 by norm_num, mul_pow, mul_pow, mul_pow]; ring
          have hden : (c.totient : ℝ) * (∏ p ∈ S0, ((p : ℝ) - 1)) * (∏ p ∈ S1, ((p : ℝ) - 1)) * (∏ p ∈ S2, ((p : ℝ) - 1)) *
                (c.totient : ℝ) ≤
              (c.totient : ℝ) * (∏ p ∈ S0, ((p : ℝ) - 1)) * (∏ p ∈ S2, ((p : ℝ) - 1)) *
                ((c.totient : ℝ) * (∏ p ∈ S1, ((p : ℝ) - 1)) * (∏ p ∈ S2, ((p : ℝ) - 1))) := by
            have hp0 := hpos_p S0 hsub0; have hp1 := hpos_p S1 hsub1; have hp2 := hpos_p S2 hsub2
            nlinarith [mul_le_mul_of_nonneg_left hS2_ge1 (by positivity : 0 ≤ (c.totient : ℝ) ^ 2 * (∏ p ∈ S0, ((p : ℝ) - 1)) * (∏ p ∈ S1, ((p : ℝ) - 1)) * (∏ p ∈ S2, ((p : ℝ) - 1)))]
          have hl : (3 : ℝ) ^ (c.primeFactors.card + S0.card + S2.card) /
                ((c.totient : ℝ) * (∏ p ∈ S0, ((p : ℝ) - 1)) * (∏ p ∈ S2, ((p : ℝ) - 1))) *
                (2 * (16 : ℝ) ^ (c.primeFactors.card + S1.card + S2.card) /
                  ((c.totient : ℝ) * (∏ p ∈ S1, ((p : ℝ) - 1)) * (∏ p ∈ S2, ((p : ℝ) - 1)))) * (2 : ℝ) ^ S2.card =
              (2 * (48 : ℝ) ^ c.primeFactors.card * ((3 : ℝ) ^ S0.card * (16 : ℝ) ^ S1.card * (96 : ℝ) ^ S2.card)) /
                ((c.totient : ℝ) * (∏ p ∈ S0, ((p : ℝ) - 1)) * (∏ p ∈ S2, ((p : ℝ) - 1)) *
                  ((c.totient : ℝ) * (∏ p ∈ S1, ((p : ℝ) - 1)) * (∏ p ∈ S2, ((p : ℝ) - 1)))) := by
            rw [← hnum]; ring
          have hr : (2 : ℝ) * (48 : ℝ) ^ c.primeFactors.card / (c.totient : ℝ) ^ 2 *
                ((3 : ℝ) ^ S0.card * (16 : ℝ) ^ S1.card * (96 : ℝ) ^ S2.card /
                  ((∏ p ∈ S0, ((p : ℝ) - 1)) * (∏ p ∈ S1, ((p : ℝ) - 1)) * (∏ p ∈ S2, ((p : ℝ) - 1)))) =
              (2 * (48 : ℝ) ^ c.primeFactors.card * ((3 : ℝ) ^ S0.card * (16 : ℝ) ^ S1.card * (96 : ℝ) ^ S2.card)) /
                ((c.totient : ℝ) * (∏ p ∈ S0, ((p : ℝ) - 1)) * (∏ p ∈ S1, ((p : ℝ) - 1)) * (∏ p ∈ S2, ((p : ℝ) - 1)) * (c.totient : ℝ)) := by ring
          rw [hl, hr]
          have hp0 := hpos_p S0 hsub0; have hp1 := hpos_p S1 hsub1; have hp2 := hpos_p S2 hsub2
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        have hq2_card : q2_v.primeFactors.card = c.primeFactors.card + S1.card + S2.card := by
          have hsub1 : S1 ⊆ q.primeFactors := Finset.filter_subset _ _
          have hsub2 : S2 ⊆ q.primeFactors := Finset.filter_subset _ _
          have hc1 : Disjoint c.primeFactors S1 := hdisj_cq.mono_right hsub1
          have hc12 : Disjoint (c.primeFactors ∪ S1) S2 := Finset.disjoint_union_left.mpr ⟨hdisj_cq.mono_right hsub2, hd12⟩
          have heq : q2_v = ∏ p ∈ c.primeFactors ∪ S1 ∪ S2, p := by
            dsimp [q2_v]; rw [Finset.prod_union hc12, Finset.prod_union hc1, ← squarefree_eq_prod_primeFactors hc_sq]
          have hpf : q2_v.primeFactors = c.primeFactors ∪ S1 ∪ S2 := by
            have hpr : ∀ p ∈ c.primeFactors ∪ S1 ∪ S2, p.Prime := fun p hp => by
              simp only [Finset.mem_union] at hp; rcases hp with (h | h) | h
              · exact Nat.prime_of_mem_primeFactors h
              · exact Nat.prime_of_mem_primeFactors (hsub1 h)
              · exact Nat.prime_of_mem_primeFactors (hsub2 h)
            rw [heq]; ext p
            simp only [Nat.mem_primeFactors, ne_eq, (Finset.prod_pos fun r hr => (hpr r hr).pos).ne', not_false_eq_true, and_true]
            exact ⟨fun ⟨hp, hd⟩ => by obtain ⟨r, hr, hpr'⟩ := hp.prime.exists_mem_finset_dvd hd; rwa [(Nat.prime_dvd_prime_iff_eq hp (hpr r hr)).mp hpr'],
              fun hp => ⟨hpr p hp, Finset.dvd_prod_of_mem id hp⟩⟩
          rw [hpf, Finset.card_union_of_disjoint hc12, Finset.card_union_of_disjoint hc1]
        have htag_prod : (∏ p : q.primeFactors, if tag p = 0 then (3 : ℝ) else if tag p = 1 then 16 * (K : ℝ) else 96 * (K : ℝ)) =
            (3 : ℝ) ^ S0.card * (16 * (K : ℝ)) ^ S1.card * (96 * (K : ℝ)) ^ S2.card := by
          let ftag : ℕ → ℝ := fun p => if h : p ∈ q.primeFactors then
            (if tag ⟨p, h⟩ = 0 then (3 : ℝ) else if tag ⟨p, h⟩ = 1 then 16 * (K : ℝ) else 96 * (K : ℝ)) else 1
          have hcoe : (∏ p : q.primeFactors, if tag p = 0 then (3 : ℝ) else if tag p = 1 then 16 * (K : ℝ) else 96 * (K : ℝ)) =
              ∏ p ∈ q.primeFactors, ftag p := by
            rw [← Finset.prod_coe_sort q.primeFactors ftag]
            exact Finset.prod_congr rfl fun p _ => by dsimp only [ftag]; rw [dif_pos p.2]
          rw [hcoe, ← hunion_q, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩), Finset.prod_union hd01]
          dsimp only [ftag]
          congr 1; congr 1
          · rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun p hp => ?_
            have h1 := Finset.mem_filter.mp hp; rw [dif_pos h1.1]; rw [dif_pos h1.1] at h1; simp [h1.2]
          · rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun p hp => ?_
            have h1 := Finset.mem_filter.mp hp; rw [dif_pos h1.1]; rw [dif_pos h1.1] at h1; simp [h1.2]
          · rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun p hp => ?_
            have h1 := Finset.mem_filter.mp hp; rw [dif_pos h1.1]; rw [dif_pos h1.1] at h1; simp [h1.2]
        refine ((Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans ?_
        have hcs : (Sub.card : ℝ) ≤ (K : ℝ) ^ q2_v.primeFactors.card := by exact_mod_cast hcard_sub
        refine (mul_le_mul_of_nonneg_right hcs (by positivity)).trans_eq ?_
        rw [hq2_card, htag_prod, pow_add, pow_add, mul_pow, mul_pow, mul_pow]; ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        exact mul_nonneg (by positivity) (Finset.prod_nonneg fun p _ => by split_ifs <;> positivity)
    have hc_sum : ∑ c ∈ SF W (R ^ 2), (48 * (K : ℝ)) ^ c.primeFactors.card / ((c.totient : ℝ) ^ 2) ≤ 2 :=
      sum_pow_omega_div_totient_sq_le (by positivity) (by omega) (by exact_mod_cast (by omega : 8 * (48 * K) ≤ D))
    have htag_sum : ∑ tag ∈ Fintype.piFinset (fun _ : q.primeFactors => (Finset.univ : Finset (Fin 3))),
          ∏ p : q.primeFactors, (if tag p = 0 then (3 : ℝ) else if tag p = 1 then 16 * (K : ℝ) else 96 * (K : ℝ)) ≤
        (115 * (K : ℝ)) ^ q.primeFactors.card := by
      rw [← Finset.prod_univ_sum (t := fun _ : q.primeFactors => (Finset.univ : Finset (Fin 3)))
        (f := fun (_ : q.primeFactors) (t : Fin 3) => if t = 0 then (3 : ℝ) else if t = 1 then 16 * (K : ℝ) else 96 * (K : ℝ))]
      have h1 : ∀ _ : q.primeFactors, (∑ t : Fin 3, if t = 0 then (3 : ℝ) else if t = 1 then 16 * (K : ℝ) else 96 * (K : ℝ)) ≤ 115 * (K : ℝ) := fun _ => by
        have hK1r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        rw [Fin.sum_univ_three]; simp; linarith
      refine (TZPS.prod_le_prod_nonneg (fun _ _ => Finset.sum_nonneg fun t _ => by split_ifs <;> positivity) fun p _ => h1 p).trans_eq ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have hK1r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hcomb : ‖w q a‖ ≤ 4 * ((115 * (K : ℝ)) ^ q.primeFactors.card / (q.totient : ℝ)) := by
      have hm1 : (2 : ℝ) / (q.totient : ℝ) *
            (∑ c ∈ SF W (R ^ 2), (48 * (K : ℝ)) ^ c.primeFactors.card / ((c.totient : ℝ) ^ 2)) ≤
          (2 : ℝ) / (q.totient : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left hc_sum (div_nonneg (by norm_num) (Nat.cast_nonneg _))
      have hm := mul_le_mul hm1 htag_sum
        (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)
      exact (h1.trans hm).trans_eq (by ring)
    have hpow := omega_div_totient_le_rpow (C := 115 * (K : ℝ)) (D := D) (q := q)
      (by linarith)
      (by linarith [show 2 * (115 * (K : ℝ)) = 230 * (K : ℝ) by ring]) hq1 hq_sq hq_cop
    linarith
  · -- Expansion identity for all `x : ℤ`
    intro x
    rw [Complex.ofReal_mul, Complex.ofReal_div, hsb_eq (x + (j.val : ℤ)), wExclZ_fourier_qt (by omega) (by omega) hbW x,
      Finset.sum_div, Finset.sum_mul_sum, ← Finset.sum_product']
    have hpair_step : ∀ pq ∈ SF W (R ^ 2) ×ˢ QTuple K (R ^ 2) W j,
        ((c₁ pq.1 : ℂ) * ∑ r ∈ reducedRes pq.1, phase ((r : ℝ) * (rootMod W b pq.1 : ℝ) / (pq.1 : ℝ)) *
          phase (-(r : ℝ) * ((x + (j.val : ℤ) : ℤ) : ℝ) / (pq.1 : ℝ))) *
        ((cLcm K R W j lam pq.2 : ℂ) *
          (∏ i : Fin K, ∏ p ∈ (pq.2 i).primeFactors, primSum p ((rootMod W b p : ℤ) - (i.val : ℤ)) x) / (D2 : ℂ)) =
        ∑ Ds ∈ (pq.1.primeFactors ∩ (∏ i : Fin K, pq.2 i).primeFactors).powerset,
          ∑ a ∈ reducedRes (qOf ⟨pq, Ds⟩),
            (((c₁ pq.1 * (cLcm K R W j lam pq.2 / D2) : ℝ) : ℂ) * wDOf ⟨pq, Ds⟩ a) *
              phase (-(a : ℝ) * (x : ℝ) / ((qOf ⟨pq, Ds⟩ : ℕ) : ℝ)) := by
      rintro ⟨q1, qt⟩ hpq
      have hspec := (Classical.choose_spec (pair_prime_product_expand (b := b) (by omega : K ≤ D)
        (Finset.mem_filter.mp (Finset.mem_product.mp hpq).1).2.1
        (Finset.mem_filter.mp (Finset.mem_product.mp hpq).1).2.2
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp hpq).2).1).2.1
        (fun i => (mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp hpq).2).1).1 i).2.2.2)
        (Finset.mem_filter.mp (Finset.mem_product.mp hpq).2).2)).2 x
      calc _ = ((c₁ q1 * (cLcm K R W j lam qt / D2) : ℝ) : ℂ) *
            ((∑ r ∈ reducedRes q1, phase ((r : ℝ) * (rootMod W b q1 : ℝ) / (q1 : ℝ)) *
              phase (-(r : ℝ) * ((x + (j.val : ℤ) : ℤ) : ℝ) / (q1 : ℝ))) *
            (∏ i : Fin K, ∏ p ∈ (qt i).primeFactors, primSum p ((rootMod W b p : ℤ) - (i.val : ℤ)) x)) := by push_cast; ring
        _ = _ := by
          rw [hspec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun Ds _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by dsimp [wDOf, qOf]; rw [dif_pos hpq]; ring
    rw [Finset.sum_congr rfl hpair_step]
    have hsig : ∑ pq ∈ SF W (R ^ 2) ×ˢ QTuple K (R ^ 2) W j, ∑ Ds ∈ (pq.1.primeFactors ∩ (∏ i : Fin K, pq.2 i).primeFactors).powerset,
        ∑ a ∈ reducedRes (qOf ⟨pq, Ds⟩), (((c₁ pq.1 * (cLcm K R W j lam pq.2 / D2) : ℝ) : ℂ) * wDOf ⟨pq, Ds⟩ a) * phase (-(a : ℝ) * (x : ℝ) / ((qOf ⟨pq, Ds⟩ : ℕ) : ℝ)) =
        ∑ z ∈ Idx, ∑ a ∈ reducedRes (qOf z), (((c₁ z.1.1 * (cLcm K R W j lam z.1.2 / D2) : ℝ) : ℂ) * wDOf z a) * phase (-(a : ℝ) * (x : ℝ) / ((qOf z : ℕ) : ℝ)) :=
      (Finset.sum_sigma' (SF W (R ^ 2) ×ˢ QTuple K (R ^ 2) W j)
        (fun pq => (pq.1.primeFactors ∩ (∏ i : Fin K, pq.2 i).primeFactors).powerset)
        (fun pq Ds => ∑ a ∈ reducedRes (qOf ⟨pq, Ds⟩), (((c₁ pq.1 * (cLcm K R W j lam pq.2 / D2) : ℝ) : ℂ) * wDOf ⟨pq, Ds⟩ a) * phase (-(a : ℝ) * (x : ℝ) / ((qOf ⟨pq, Ds⟩ : ℕ) : ℝ))))
    rw [hsig, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hcongr : ∑ z ∈ Idx.filter (fun z => qOf z = q), ∑ a ∈ reducedRes (qOf z),
          (((c₁ z.1.1 * (cLcm K R W j lam z.1.2 / D2) : ℝ) : ℂ) * wDOf z a) *
            phase (-(a : ℝ) * (x : ℝ) / ((qOf z : ℕ) : ℝ)) =
        ∑ z ∈ Idx.filter (fun z => qOf z = q), ∑ a ∈ reducedRes q,
          (((c₁ z.1.1 * (cLcm K R W j lam z.1.2 / D2) : ℝ) : ℂ) * wDOf z a) *
            phase (-(a : ℝ) * (x : ℝ) / (q : ℝ)) :=
      Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
    rw [hcongr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp [w]; rw [Finset.sum_mul]

end

end MatomakiShao2017
