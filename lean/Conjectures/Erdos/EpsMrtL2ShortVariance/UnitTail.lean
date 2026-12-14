import Conjectures.Erdos.EpsMrtL2ShortVariance.Center
import Conjectures.Erdos.EpsMrtL2ShortVariance.LowFrequency

namespace MrtShortVariance

open Filter Finset MeasureTheory OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical Topology

noncomputable section

def truncatedUnitFunction (f : ℕ → ℂ) (D n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors.filter (fun d => d ≤ D), halaszUnitCorrection f d

theorem unit_correction_tail_mass (f : ℕ → ℂ) (hf : Multiplicative f) (hf₁ : f 1 = 1)
    {N : ℕ} (hN : 0 < N) (D : ℕ) :
    (∑ n ∈ Ioc N (2 * N), ‖f n - truncatedUnitFunction f D n‖ / (n : ℝ)) ≤
      2 * ∑ d ∈ Ioc D (2 * N), ‖halaszUnitCorrection f d‖ / (d : ℝ) := by
  let g := fun d : ℕ => if D < d then ‖halaszUnitCorrection f d‖ else 0
  have hgn (d : ℕ) : 0 ≤ g d := by unfold g; split_ifs <;> positivity
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hpoint (n : ℕ) (hn : n ∈ Ioc N (2 * N)) :
      ‖f n - truncatedUnitFunction f D n‖ ≤ ∑ d ∈ n.divisors, g d := by
    have hn0 := hN.trans (mem_Ioc.mp hn).1
    have he : f n - truncatedUnitFunction f D n =
        ∑ d ∈ n.divisors.filter (fun d => D < d), halaszUnitCorrection f d := by
      rw [halasz_unit_correction_divisor_sum f hf hf₁ hn0]
      unfold truncatedUnitFunction
      have hh := sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ D) (halaszUnitCorrection f)
      simp only [not_le] at hh
      exact sub_eq_of_eq_add (by simpa only [add_comm] using hh.symm)
    rw [he]
    exact (norm_sum_le _ _).trans_eq (sum_filter _ _)
  have hhyper : (∑ n ∈ Icc 1 (2 * N), ∑ d ∈ n.divisors, g d) =
      ∑ d ∈ Icc 1 (2 * N), ((2 * N / d : ℕ) : ℝ) * g d := by
    have he (n : ℕ) : (∑ d ∈ n.divisors, g d) = ∑ p ∈ n.divisorsAntidiagonal, g p.1 := by
      rw [Nat.sum_divisorsAntidiagonal (fun a _ => g a)]
    simp_rw [he]
    rw [halasz_real_hyperbola (fun d _ => g d)]
    simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hterm (d : ℕ) (hd : d ∈ Icc 1 (2 * N)) :
      ((2 * N / d : ℕ) : ℝ) * g d ≤ (2 * (N : ℝ)) * (g d / (d : ℝ)) := by
    calc
      _ ≤ ((2 * (N : ℝ)) / (d : ℝ)) * g d := by
        have hh : ((2 * N / d : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) / d := Nat.cast_div_le
        push_cast at hh
        exact mul_le_mul_of_nonneg_right hh (hgn d)
      _ = _ := by ring
  have hsplit : (∑ d ∈ Icc 1 (2 * N), g d / (d : ℝ)) =
      ∑ d ∈ Ioc D (2 * N), ‖halaszUnitCorrection f d‖ / (d : ℝ) := by
    unfold g
    simp_rw [ite_div, zero_div, ← sum_filter]
    congr 1
    ext n
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  calc
    _ ≤ ∑ n ∈ Ioc N (2 * N), (∑ d ∈ n.divisors, g d) / (N : ℝ) := by
      apply sum_le_sum
      intro n hn
      exact (div_le_div_of_nonneg_right (hpoint n hn) (Nat.cast_nonneg _)).trans
        (div_le_div_of_nonneg_left (sum_nonneg (fun _ _ => hgn _)) hN0
          (by exact_mod_cast (mem_Ioc.mp hn).1.le))
    _ ≤ (∑ n ∈ Icc 1 (2 * N), ∑ d ∈ n.divisors, g d) / (N : ℝ) := by
      rw [← sum_div]
      apply div_le_div_of_nonneg_right _ hN0.le
      exact sum_le_sum_of_subset_of_nonneg
        (fun n hn => mem_Icc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega, (mem_Ioc.mp hn).2⟩)
        (fun _ _ _ => sum_nonneg (fun d _ => hgn d))
    _ ≤ ((2 * (N : ℝ)) * ∑ d ∈ Icc 1 (2 * N), g d / (d : ℝ)) / (N : ℝ) := by
      rw [hhyper, mul_sum]
      exact div_le_div_of_nonneg_right (sum_le_sum hterm) hN0.le
    _ = _ := by rw [hsplit]; field_simp

theorem unit_correction_tail_smoothing (f : ℕ → ℂ) (hf : Multiplicative f) (hf₁ : f 1 = 1)
    {N : ℕ} (hN : 0 < N) (D : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ x : ℝ, ‖exponentialSum (Ioc N (2 * N))
        (fun n => (f n - truncatedUnitFunction f D n) / (n : ℂ))
        (fun n => Real.log (n : ℝ)) δ x‖) ≤
      2 * δ * ∑ d ∈ Ioc D (2 * N), ‖halaszUnitCorrection f d‖ / (d : ℝ) := by
  apply (exponentialSum_mass_le _ _ _ hδ).trans
  simp_rw [norm_div, Complex.norm_natCast]
  have hh := mul_le_mul_of_nonneg_left (unit_correction_tail_mass f hf hf₁ hN D) hδ.le
  exact hh.trans_eq (by ring)

theorem near_unit_correction_prefix :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (f : ℕ → ℂ),
      f 1 = 1 → OneBounded f → ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ t : ℝ, distanceSquared f N t ≤ Real.log (Real.log N) / 8 →
      ∀ M : ℕ, Real.sqrt N ≤ (M : ℝ) → M ≤ N →
        (∑ d ∈ Icc 1 M, ‖halaszUnitCorrection
            (halaszTwistedFunction (mrtMissingCoefficient f Q) t) d‖) ≤
          C * M * (Real.log N) ^ (-(1 / 8 : ℝ)) := by
  let C := 2 * (halaszPrimePowerLogConstant + 1) * Real.exp 8
  have hC : 0 < C := by unfold C halaszPrimePowerLogConstant; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [halasz_near_masked_discrepancy, eventually_ge_atTop (4 : ℕ)] with N hN hN₄
  intro f hf₁ hf Q hQ hcut t ht M hM hMN
  let g := halaszTwistedFunction (mrtMissingCoefficient f Q) t
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN₄
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hM₂ : 2 ≤ M := by
    have htwo : (2 : ℝ) ≤ Real.sqrt (N : ℝ) := (Real.le_sqrt (by norm_num) hN0.le).mpr (by linarith)
    exact_mod_cast htwo.trans hM
  have hMlog : Real.log (N : ℝ) / 2 ≤ Real.log (M : ℝ) := by
    have hh := Real.log_le_log (Real.sqrt_pos.mpr hN0) hM
    rwa [Real.log_sqrt hN0.le] at hh
  have hG := halasz_twisted_oneBounded _ (mrtMissingCoefficient_oneBounded f hf Q) t
  have hG₁ := halasz_twisted_one _ (mrtMissingCoefficient_one f hf₁ Q hQ) t
  have hD : halaszPrimeDiscrepancy g 0 M ≤ 7 / 8 * Real.log (Real.log N) := by
    apply le_trans _ (hN f hf Q hQ hcut t ht)
    rw [halasz_twisted_prime_discrepancy]
    unfold halaszPrimeDiscrepancy
    exact sum_le_sum_of_subset_of_nonneg (halasz_prime_cutoff_subset hMN) (fun _ _ _ => by positivity)
  have hsum := halasz_unit_correction_mean g hG hG₁ M hM₂
  have he : Real.exp (7 / 8 * Real.log (Real.log N) + 8) =
      Real.exp 8 * (Real.log N) ^ (7 / 8 : ℝ) := by
    rw [Real.rpow_def_of_pos hL, ← Real.exp_add]
    congr 1
    ring
  apply hsum.trans
  calc
    _ ≤ (halaszPrimePowerLogConstant + 1) * M / (Real.log N / 2) *
        Real.exp (7 / 8 * Real.log (Real.log N) + 8) := by
      have hp : 0 ≤ halaszPrimePowerLogConstant + 1 := by unfold halaszPrimePowerLogConstant; positivity
      have hr := Real.exp_le_exp.mpr (add_le_add_right hD 8)
      gcongr
    _ = _ := by
      rw [he]
      unfold C
      have hh : (Real.log (N : ℝ)) ^ (7 / 8 : ℝ) / Real.log N =
          (Real.log N) ^ (-(1 / 8 : ℝ)) := by
        calc
          _ = (Real.log N) ^ (7 / 8 : ℝ) / (Real.log N) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_sub hL]; congr 1; norm_num
      rw [← hh]
      ring

theorem reciprocal_tail_of_prefix (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    {D N J : ℕ} (hD : 0 < D) (hN : N ≤ 2 ^ J * D) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ M : ℕ, D ≤ M → M ≤ N → (∑ d ∈ Icc 1 M, g d) ≤ A * M) :
    (∑ d ∈ Ioc D N, g d / (d : ℝ)) ≤ 2 * A * J := by
  rw [sum_dyadic_blocks _ _ D J (fun n hn => ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans hN⟩)]
  have hb (j : ℕ) (hj : j ∈ range J) :
      (∑ d ∈ (Ioc D N).filter (fun d => 2 ^ j * D < d ∧ d ≤ 2 ^ (j + 1) * D),
        g d / (d : ℝ)) ≤ 2 * A := by
    let U := 2 ^ j * D
    let V := min N (2 ^ (j + 1) * D)
    have hU : D ≤ U := by
      simpa only [U, one_mul] using Nat.mul_le_mul_right D (Nat.one_le_pow j 2 (by norm_num))
    have hU0 : (0 : ℝ) < U := by exact_mod_cast hD.trans_le hU
    have he : (Ioc D N).filter (fun d => 2 ^ j * D < d ∧ d ≤ 2 ^ (j + 1) * D) = Ioc U V := by
      ext d
      simp only [mem_filter, mem_Ioc, V, le_min_iff]
      change (D < d ∧ d ≤ N) ∧ U < d ∧ _ ↔ _
      omega
    rw [he]
    by_cases hUV : U ≤ V
    · have hV := h V (hU.trans hUV) (min_le_left _ _)
      have hV₂ : V ≤ 2 * U := by
        simpa only [U, V, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
          (min_le_right N (2 ^ (j + 1) * D))
      calc
        _ ≤ (∑ d ∈ Ioc U V, g d) / (U : ℝ) := by
          rw [sum_div]
          apply sum_le_sum
          intro d hd
          exact div_le_div_of_nonneg_left (hg d) hU0 (by exact_mod_cast (mem_Ioc.mp hd).1.le)
        _ ≤ (A * V) / (U : ℝ) := by
          apply div_le_div_of_nonneg_right _ hU0.le
          have hsub : Ioc U V ⊆ Icc 1 V := by
            intro d hd
            exact mem_Icc.mpr ⟨(hD.trans_le hU).trans (mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2⟩
          exact (sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hg d)).trans hV
        _ ≤ (A * (2 * (U : ℝ))) / (U : ℝ) := by
          have hle : (V : ℝ) ≤ 2 * (U : ℝ) := by exact_mod_cast hV₂
          gcongr
        _ = _ := by field_simp
    · rw [Ioc_eq_empty_of_le (le_of_not_ge hUV), sum_empty]
      positivity
  calc
    _ ≤ ∑ _j ∈ range J, 2 * A := sum_le_sum hb
    _ = _ := by simp [mul_comm]

end

end MrtShortVariance
