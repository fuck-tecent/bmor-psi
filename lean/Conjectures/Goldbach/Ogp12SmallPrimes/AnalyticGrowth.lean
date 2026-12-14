import Conjectures.Goldbach.Ogp12SmallPrimes.Layers

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField Filter Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardIdealAnalytic MaynardRiesz MaynardHeckeBoundary MaynardFiniteRay MaynardClassChar
open OAI.LargePrimeGaps Complex Topology
open scoped Classical nonZeroDivisors
noncomputable section

lemma tau_rpow_summable {s : ℝ} (hs : 1 < s) (k : ℕ) :
    Summable (fun n : ℕ => tau n ^ k / (n : ℝ) ^ s) := by
  induction k with
  | zero =>
    simpa [pow_zero, one_div] using Real.summable_one_div_nat_rpow.mpr hs
  | succ k ih =>
    let f := fun n : ℕ => tau n ^ k / (n : ℝ) ^ s
    have hnn (n : ℕ) : 0 ≤ f n := by unfold f tau; positivity
    have hsub (m n : ℕ) : f (m * n) ≤ f m * f n := by
      dsimp only [f]
      rw [div_mul_div_comm, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← mul_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by unfold tau; positivity) (tau_submul m n) k)
        (by positivity)
    apply summable_of_sum_range_le (c := (∑' n, f n) * (∑' n, f n))
      (fun _ => by unfold tau; positivity)
    intro N
    cases N with
    | zero => simp [mul_self_nonneg]
    | succ N =>
      have h0 : tau 0 ^ (k + 1) / (0 : ℝ) ^ s = 0 := by simp [tau]
      have hrange : ∀ M : ℕ, ∑ n ∈ range (M + 1), tau n ^ (k + 1) / (n : ℝ) ^ s =
          ∑ n ∈ Icc 1 M, tau n ^ (k + 1) / (n : ℝ) ^ s := by
        intro M
        induction M with
        | zero => simp [h0]
        | succ m ihm => rw [sum_range_succ, ihm, sum_Icc_succ_top (by omega)]
      rw [hrange N]
      let S := Icc 1 N
      have hcard (n : ℕ) (hn : n ∈ S) : tau n ^ (k + 1) / (n : ℝ) ^ s ≤
          ∑ p ∈ S ×ˢ S with p.1 * p.2 = n, f n := by
        have hmem {d : ℕ} (hd : d ∈ n.divisors) : d ∈ S := mem_Icc.mpr
          ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd (mem_Icc.mp hn).1
            (Nat.dvd_of_mem_divisors hd)).trans (mem_Icc.mp hn).2⟩
        have hc : n.divisors.card ≤ ((S ×ˢ S).filter fun p => p.1 * p.2 = n).card := by
          refine card_le_card_of_injOn (fun d => (d, n / d)) (fun d hd => ?_)
            (fun _ _ _ _ he => congrArg Prod.fst he)
          have hd' := Nat.dvd_of_mem_divisors hd
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hmem hd, hmem (Nat.mem_divisors.mpr
            ⟨Nat.div_dvd_of_dvd hd', (Nat.mem_divisors.mp hd).2⟩)⟩, Nat.mul_div_cancel' hd'⟩
        rw [sum_const, nsmul_eq_mul, pow_succ', mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (hnn n)
      calc
        ∑ n ∈ S, tau n ^ (k + 1) / (n : ℝ) ^ s
          ≤ ∑ n ∈ S, ∑ p ∈ S ×ˢ S with p.1 * p.2 = n, f n := sum_le_sum hcard
        _ = ∑ p ∈ S ×ˢ S with p.1 * p.2 ∈ S, f (p.1 * p.2) :=
            sum_fiberwise_eq_sum_filter' (S ×ˢ S) S (fun p => p.1 * p.2) f
        _ ≤ ∑ p ∈ S ×ˢ S, f p.1 * f p.2 := by
            refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hnn _)).trans ?_
            exact sum_le_sum fun p _ => hsub p.1 p.2
        _ = (∑ n ∈ S, f n) * (∑ n ∈ S, f n) := by rw [sum_product, sum_mul_sum]
        _ ≤ (∑' n, f n) * (∑' n, f n) := by
            have hle := ih.sum_le_tsum S (fun n _ => hnn n)
            exact mul_le_mul hle hle (sum_nonneg fun n _ => hnn n) (tsum_nonneg hnn)

private lemma finite_sum_norm_le {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ J, ‖ξ J‖ ≤ 1) {η : ℝ} (hη : 0 < η)
    {s : ℂ} (hs : 1 - η ≤ s.re) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, qDirCoeff ξ n * (n : ℂ) ^ (-s)‖ ≤
      (∑' n : ℕ, tau n ^ 2 * (n : ℝ) ^ (-1 - η)) * (N : ℝ) ^ (2 * η) := by
  have hsumm : Summable (fun n : ℕ => tau n ^ 2 * (n : ℝ) ^ (-1 - η)) := by
    have he : (-1 : ℝ) - η = -(1 + η) := by ring
    simpa only [he, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv] using
      tau_rpow_summable (show (1 : ℝ) < 1 + η by linarith) 2
  have hnorm (n : ℕ) : ‖qDirCoeff ξ n‖ ≤ tau n ^ 2 := by
    refine (CMGold.norm_qDirCoeff_le hξ n).trans ?_
    unfold tau
    exact_mod_cast repCount_divisors K hK n
  calc ‖∑ n ∈ Finset.Icc 1 N, qDirCoeff ξ n * (n : ℂ) ^ (-s)‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖qDirCoeff ξ n * (n : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (tau n ^ 2 * (n : ℝ) ^ (-1 - η)) * (N : ℝ) ^ (2 * η) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
        have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
        rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.neg_re]
        calc ‖qDirCoeff ξ n‖ * (n : ℝ) ^ (-s.re)
            ≤ tau n ^ 2 * (n : ℝ) ^ (-s.re) :=
              mul_le_mul_of_nonneg_right (hnorm n) (Real.rpow_nonneg hn0.le _)
          _ ≤ tau n ^ 2 * (n : ℝ) ^ (-1 + η) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hs])) (sq_nonneg _)
          _ = (tau n ^ 2 * (n : ℝ) ^ (-1 - η)) * (n : ℝ) ^ (2 * η) := by
              rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; ring
          _ ≤ (tau n ^ 2 * (n : ℝ) ^ (-1 - η)) * (N : ℝ) ^ (2 * η) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hnN (by positivity))
                (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hn0.le _))
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (hsumm.sum_le_tsum _ fun n _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem quad_growth
    {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K = 2 → ∀ (ξ : Ideal (𝓞 K) →*₀ ℂ) {D : ℝ},
      (∀ J, ‖ξ J‖ ≤ 1) → 1 ≤ D → DirBound ξ δ D → ∀ s : ℂ, 1 - η ≤ s.re →
        ‖qLFunction ξ s‖ ≤ C * (D * (‖s‖ + 2)) ^ ε := by
  let η := δ * ε / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hηδ : η ≤ δ / 2 := by
    dsimp [η]; exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hδ.le hε') (by norm_num)
  let S := ∑' n : ℕ, tau n ^ 2 * (n : ℝ) ^ (-1 - η)
  have hS : 0 ≤ S := tsum_nonneg fun n =>
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let C₀ := S + 1 + 2 / δ
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨C₀ * 2 ^ (2 * η), η, by positivity, hη, ?_⟩
  intro K _ _ hK ξ D hξ hD hb s hs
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
      S * (N : ℝ) ^ (2 * η) := finite_sum_norm_le hK hξ hη hs N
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

theorem quad_derivative
    {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K = 2 → ∀ (ξ : Ideal (𝓞 K) →*₀ ℂ) {D : ℝ},
      (∀ J, ‖ξ J‖ ≤ 1) → 1 ≤ D → DirBound ξ δ D → ∀ s : ℂ, 1 - η ≤ s.re →
        ‖qLFunction ξ s‖ ≤ C * (D * (‖s‖ + 2)) ^ ε ∧
        ‖deriv (qLFunction ξ) s‖ ≤ C * (D * (‖s‖ + 2)) ^ ε := by
  obtain ⟨C, η, hC, hη, hbnd⟩ := quad_growth hδ hδ' hε hε'
  let r := min (η / 2) (δ / 4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrη : r ≤ η / 2 := min_le_left _ _
  have hrδ : r ≤ δ / 4 := min_le_right _ _
  refine ⟨C + C * 2 ^ ε / r, r, by positivity, hr, ?_⟩
  intro K _ _ hK ξ D hξ hD hb s hs
  have hD0 := zero_lt_one.trans_le hD
  have hre : ∀ z : ℂ, dist z s ≤ r → 1 - η ≤ z.re ∧ 1 - δ < z.re := by
    intro z hz
    have hd := Complex.re_le_norm (s - z)
    rw [Complex.sub_re, ← dist_eq_norm, dist_comm] at hd
    constructor <;> linarith only [hd, hz, hs, hrδ, hrη, hδ]
  constructor
  · refine (hbnd K hK ξ hξ hD hb s (by linarith only [hs, hrη, hη])).trans ?_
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
        ≤ C * (D * (‖z‖ + 2)) ^ ε := hbnd K hK ξ hξ hD hb z (hre z hdist.le).1
      _ ≤ C * (2 * (D * (‖s‖ + 2))) ^ ε :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hmul hε.le) hC.le
      _ = C * 2 ^ ε * (D * (‖s‖ + 2)) ^ ε := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity), mul_assoc]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff hcircle).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (by positivity)


end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform
