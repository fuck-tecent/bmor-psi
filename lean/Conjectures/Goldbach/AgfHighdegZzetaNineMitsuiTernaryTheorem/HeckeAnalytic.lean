import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Hecke
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.HeckeAbel

/- Adapted from zc635, QGold5HeckeL2 (Apache-2.0).
The truncation is chosen from the power saving and its constant. -/
open NumberField Finset Complex Filter Topology Set MeasureTheory
open scoped Classical
noncomputable section
namespace CMGoldNine

variable {K : Type} [Field K] [NumberField K] {ξ : Ideal (𝓞 K) →*₀ ℂ}

lemma qLFunction_eq_LSeries (hξ : ∀ J, ‖ξ J‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    qLFunction ξ s = LSeries (qDirCoeff ξ) s := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖qDirCoeff ξ k‖) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    have hcard : (fun n : ℕ => ((idealBall K n).card : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
      refine Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
        (a := dedekindZeta_residue K) ?_
      simpa using tendsto_card_idealBall_div K
    refine Asymptotics.IsBigO.trans (Asymptotics.isBigO_of_le _ fun n => ?_) hcard
    simp only [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      card_idealBall_eq_sum_qRepCount, Nat.cast_sum]
    exact (Finset.sum_le_sum fun k _ => norm_qDirCoeff_le hξ k).trans (le_abs_self _)
  rw [LSeries_eq_mul_integral' (qDirCoeff ξ) zero_le_one hs hO]
  unfold qLFunction qTail
  refine congrArg (fun x => s * x) ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [qDirSum_eq_sum_qDirCoeff]

private lemma summable_qRepCount_weight (K : Type) [Field K] [NumberField K]
    {η : ℝ} (hη : 0 < η) :
    Summable (fun n : ℕ => (qRepCount K n : ℝ) * (n : ℝ) ^ (-1 - η)) := by
  have hL := (LSeriesSummable_qRepCount K (s := ((1 + η : ℝ) : ℂ))
    (by simp; linarith only [hη])).norm
  refine hL.congr fun n => ?_
  by_cases hn : n = 0
  · subst n; simp [qRepCount, idealLayer_zero]
  simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos, Complex.ofReal_re,
    div_eq_mul_inv, ← Real.rpow_neg hnpos.le]
  congr 2; ring

private lemma finite_sum_norm_le (hξ : ∀ J, ‖ξ J‖ ≤ 1) {η : ℝ} (hη : 0 < η)
    {s : ℂ} (hs : 1 - η ≤ s.re) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, qDirCoeff ξ n * (n : ℂ) ^ (-s)‖ ≤
      (∑' n : ℕ, (qRepCount K n : ℝ) * (n : ℝ) ^ (-1 - η)) * (N : ℝ) ^ (2 * η) := by
  have hsumm := summable_qRepCount_weight K hη
  calc ‖∑ n ∈ Finset.Icc 1 N, qDirCoeff ξ n * (n : ℂ) ^ (-s)‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖qDirCoeff ξ n * (n : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ((qRepCount K n : ℝ) * (n : ℝ) ^ (-1 - η)) * (N : ℝ) ^ (2 * η) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
        have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
        rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.neg_re]
        calc ‖qDirCoeff ξ n‖ * (n : ℝ) ^ (-s.re)
            ≤ (qRepCount K n : ℝ) * (n : ℝ) ^ (-s.re) :=
              mul_le_mul_of_nonneg_right (norm_qDirCoeff_le hξ n) (Real.rpow_nonneg hn0.le _)
          _ ≤ (qRepCount K n : ℝ) * (n : ℝ) ^ (-1 + η) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hs])) (Nat.cast_nonneg _)
          _ = ((qRepCount K n : ℝ) * (n : ℝ) ^ (-1 - η)) * (n : ℝ) ^ (2 * η) := by
              rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; ring
          _ ≤ ((qRepCount K n : ℝ) * (n : ℝ) ^ (-1 - η)) * (N : ℝ) ^ (2 * η) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hnN (by positivity))
                (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hn0.le _))
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (hsumm.sum_le_tsum _ fun n _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- A saving of size δ gives an arbitrarily small growth exponent on a narrower strip. -/
theorem qLFunction_norm_small_power (K : Type) [Field K] [NumberField K]
    {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ (ξ : Ideal (𝓞 K) →*₀ ℂ) {D : ℝ},
      (∀ J, ‖ξ J‖ ≤ 1) → 1 ≤ D → DirBound ξ δ D → ∀ s : ℂ, 1 - η ≤ s.re →
        ‖qLFunction ξ s‖ ≤ C * (D * (‖s‖ + 2)) ^ ε := by
  let η := δ * ε / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hηδ : η ≤ δ / 2 := by
    dsimp [η]; exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hδ.le hε') (by norm_num)
  let S := ∑' n : ℕ, (qRepCount K n : ℝ) * (n : ℝ) ^ (-1 - η)
  have hS : 0 ≤ S := tsum_nonneg fun n =>
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let C₀ := S + 1 + 2 / δ
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨C₀ * 2 ^ (2 * η), η, by positivity, hη, ?_⟩
  intro ξ D hξ hD hb s hs
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  let A := D * (‖s‖ + 2)
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le hD (by linarith only [norm_nonneg s])
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  let B := A ^ (1 / δ)
  have hB1 : 1 ≤ B := Real.one_le_rpow hA1 (by positivity)
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  let N : ℕ := ⌈B⌉₊
  have hBN : B ≤ (N : ℝ) := Nat.le_ceil B
  have hNR : (1 : ℝ) ≤ N := hB1.trans hBN
  have hN1 : 1 ≤ N := by exact_mod_cast hNR
  have hNP : (0 : ℝ) < N := zero_lt_one.trans_le hNR
  have hN2 : (N : ℝ) ≤ 2 * B := by
    have hlt : (N : ℝ) < B + 1 := Nat.ceil_lt_add_one hB0.le
    linarith only [hlt, hB1]
  have hAN : A ≤ (N : ℝ) ^ δ := by
    calc A = B ^ δ := by
          dsimp [B]; rw [← Real.rpow_mul hA0.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ δ := Real.rpow_le_rpow hB0.le hBN hδ.le
  have hsδ : 1 - δ < s.re := by linarith only [hηδ, hs, hδ]
  have hgap : 1 / (s.re - (1 - δ)) ≤ 2 / δ := by
    rw [div_le_div_iff₀ (sub_pos.mpr hsδ) hδ]
    linarith only [hs, hηδ]
  have hbase : A * (N : ℝ) ^ ((1 - δ) - s.re) ≤ (N : ℝ) ^ (2 * η) := by
    calc A * (N : ℝ) ^ ((1 - δ) - s.re)
        ≤ (N : ℝ) ^ δ * (N : ℝ) ^ ((1 - δ) - s.re) :=
          mul_le_mul_of_nonneg_right hAN (by positivity)
      _ ≤ (N : ℝ) ^ (2 * η) := by
          rw [← Real.rpow_add hNP]
          exact Real.rpow_le_rpow_of_exponent_le hNR (by linarith only [hs, hη])
  have hterm1 : ‖∑ n ∈ Finset.Icc 1 N, qDirCoeff ξ n * (n : ℂ) ^ (-s)‖ ≤
      S * (N : ℝ) ^ (2 * η) := finite_sum_norm_le hξ hη hs N
  have hterm2 : ‖qDirSum ξ N * (N : ℂ) ^ (-s)‖ ≤ (N : ℝ) ^ (2 * η) := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNP, Complex.neg_re]
    have hDA : D ≤ A := le_mul_of_one_le_right hDpos.le (by linarith only [norm_nonneg s])
    calc ‖qDirSum ξ N‖ * (N : ℝ) ^ (-s.re)
        ≤ (D * (N : ℝ) ^ (1 - δ)) * (N : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hb N hN1) (by positivity)
      _ = D * (N : ℝ) ^ ((1 - δ) - s.re) := by
          rw [mul_assoc, ← Real.rpow_add hNP, sub_eq_add_neg (1 - δ)]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hDA (by positivity)).trans hbase
  have hterm3 : ‖s * qTail ξ N s‖ ≤ (2 / δ) * (N : ℝ) ^ (2 * η) := by
    rw [norm_mul]
    have hDA : ‖s‖ * D ≤ A := by
      dsimp [A]; rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith only) hDpos.le
    calc ‖s‖ * ‖qTail ξ N s‖
        ≤ ‖s‖ * (D * (N : ℝ) ^ ((1 - δ) - s.re) / (s.re - (1 - δ))) :=
          mul_le_mul_of_nonneg_left (qTail_norm_le hδ hδ' hD hb hNP hsδ) (norm_nonneg s)
      _ = 1 / (s.re - (1 - δ)) * (‖s‖ * D * (N : ℝ) ^ ((1 - δ) - s.re)) := by ring
      _ ≤ _ := mul_le_mul hgap
        ((mul_le_mul_of_nonneg_right hDA (by positivity)).trans hbase)
        (by positivity) (by positivity)
  rw [qLFunction_cutoff hδ hδ' hD hb hN1 hsδ]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  calc _ ≤ (S * (N : ℝ) ^ (2 * η) + (N : ℝ) ^ (2 * η)) + (2 / δ) * (N : ℝ) ^ (2 * η) :=
        by exact add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = C₀ * (N : ℝ) ^ (2 * η) := by dsimp [C₀]; ring
    _ ≤ C₀ * (2 * B) ^ (2 * η) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hNP.le hN2 (by positivity)) hC₀.le
    _ = C₀ * 2 ^ (2 * η) * A ^ ε := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hB0.le, ← mul_assoc]
        dsimp [B]
        rw [← Real.rpow_mul hA0.le, show (1 / δ) * (2 * η) = ε by
          dsimp [η]; field_simp]

/-- The same small power controls the first derivative after shrinking the strip. -/
theorem deriv_qLFunction_norm_small_power (K : Type) [Field K] [NumberField K]
    {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ (ξ : Ideal (𝓞 K) →*₀ ℂ) {D : ℝ},
      (∀ J, ‖ξ J‖ ≤ 1) → 1 ≤ D → DirBound ξ δ D → ∀ s : ℂ, 1 - η ≤ s.re →
        ‖qLFunction ξ s‖ ≤ C * (D * (‖s‖ + 2)) ^ ε ∧
        ‖deriv (qLFunction ξ) s‖ ≤ C * (D * (‖s‖ + 2)) ^ ε := by
  obtain ⟨C, η, hC, hη, hbnd⟩ := qLFunction_norm_small_power K hδ hδ' hε hε'
  let r := min (η / 2) (δ / 4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrη : r ≤ η / 2 := min_le_left _ _
  have hrδ : r ≤ δ / 4 := min_le_right _ _
  refine ⟨C + C * 2 ^ ε / r, r, by positivity, hr, ?_⟩
  intro ξ D hξ hD hb s hs
  have hD0 := zero_lt_one.trans_le hD
  have hre : ∀ z : ℂ, dist z s ≤ r → 1 - η ≤ z.re ∧ 1 - δ < z.re := by
    intro z hz
    have hd := Complex.re_le_norm (s - z)
    rw [Complex.sub_re, ← dist_eq_norm, dist_comm] at hd
    constructor <;> linarith only [hd, hz, hs, hrδ, hrη, hδ]
  constructor
  · refine (hbnd ξ hξ hD hb s (by linarith only [hs, hrη, hη])).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hdiff : DiffContOnCl ℂ (qLFunction ξ) (Metric.ball s r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro z hz
    exact (qLFunction_differentiableAt hδ hδ' hD hb
      (hre z (Metric.mem_closedBall.mp hz)).2).differentiableWithinAt
  have hcircle : ∀ z ∈ Metric.sphere s r,
      ‖qLFunction ξ z‖ ≤ C * 2 ^ ε * (D * (‖s‖ + 2)) ^ ε := by
    intro z hz
    have hdist := Metric.mem_sphere.mp hz
    have hnorm : ‖z‖ + 2 ≤ 2 * (‖s‖ + 2) := by
      have : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z - s) s
      linarith only [this, hdist, hrδ, hδ', norm_nonneg s]
    have hmul : D * (‖z‖ + 2) ≤ 2 * (D * (‖s‖ + 2)) := by
      rw [mul_left_comm 2]
      exact mul_le_mul_of_nonneg_left hnorm hD0.le
    calc ‖qLFunction ξ z‖
        ≤ C * (D * (‖z‖ + 2)) ^ ε := hbnd ξ hξ hD hb z (hre z hdist.le).1
      _ ≤ C * (2 * (D * (‖s‖ + 2))) ^ ε :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hmul hε.le) hC.le
      _ = C * 2 ^ ε * (D * (‖s‖ + 2)) ^ ε := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity), mul_assoc]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff hcircle).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (by positivity)

end CMGoldNine
end
