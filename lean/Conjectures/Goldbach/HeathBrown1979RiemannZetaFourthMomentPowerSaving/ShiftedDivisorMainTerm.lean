import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorMainTermKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace HeathBrown1979

open Complex Real MeasureTheory Set Filter Finset
open scoped BigOperators Topology

noncomputable section

/-! ### Exact summed constants `b2, b1, b0` and `gaussWinMain` -/

/-- Exact summed real constants `b2, b1, b0` (`4 * (∑'_{h ≥ 1} a_k(h)).re`). -/
def mainPolyCoeff2 (c2 : ℕ → ℝ) : ℝ :=
  4 * (∑' h : ℕ, if h = 0 then (0 : ℂ) else mainTermCoeff2 c2 h).re

def mainPolyCoeff1 (c2 c1 : ℕ → ℝ) : ℝ :=
  4 * (∑' h : ℕ, if h = 0 then (0 : ℂ) else mainTermCoeff1 c2 c1 h).re

def mainPolyCoeff0 (c2 c1 c0 : ℕ → ℝ) : ℝ :=
  4 * (∑' h : ℕ, if h = 0 then (0 : ℂ) else mainTermCoeff0 c2 c1 c0 h).re

/-- Gaussian smoothing window (definitionally equal to `DoublePoissonWeil.gaussWin`). -/
def gaussWinMain (A B G t : ℝ) : ℝ :=
  (1 / (Real.sqrt Real.pi * G)) * ∫ u in A..B, Real.exp (-((t - u) / G) ^ 2)

/-! ### Section 1: Elementary growth and tail-sum bounds -/

private lemma log_pow_le_rpow_mt {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) (k : ℕ) :
    (Real.log x) ^ k ≤ ((k : ℝ) / δ) ^ k * x ^ δ := by
  by_cases hk : k = 0
  · subst hk; simp [Real.one_le_rpow hx hδ.le]
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hx_pos : 0 < x := by linarith
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (δ / (k : ℝ)))
    rw [Real.log_rpow hx_pos] at hlog
    have h1 : Real.log x ≤ ((k : ℝ) / δ) * x ^ (δ / (k : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left (by linarith : (δ / (k : ℝ)) * Real.log x ≤ x ^ (δ / (k : ℝ)))
        (by positivity : (0 : ℝ) ≤ (k : ℝ) / δ)
      have hL : ((k : ℝ) / δ) * ((δ / (k : ℝ)) * Real.log x) = Real.log x := by
        field_simp [hk_pos.ne', hδ.ne']
      linarith
    calc (Real.log x) ^ k
        ≤ (((k : ℝ) / δ) * x ^ (δ / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (Real.log_nonneg hx) h1 k
      _ = ((k : ℝ) / δ) ^ k * (x ^ (δ / (k : ℝ))) ^ k := by rw [mul_pow]
      _ = ((k : ℝ) / δ) ^ k * x ^ δ := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
          congr 1; field_simp [hk_pos.ne']

private lemma one_add_log_pow_le_rpow {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) (k : ℕ) :
    (1 + Real.log x) ^ k ≤ 2 ^ k * (1 + ((k : ℝ) / δ) ^ k) * x ^ δ := by
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1x : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  have hmax : 1 + Real.log x ≤ 2 * max 1 (Real.log x) := by
    linarith [le_max_left (1 : ℝ) (Real.log x), le_max_right (1 : ℝ) (Real.log x)]
  have hpow : (1 + Real.log x) ^ k ≤ 2 ^ k * (max 1 (Real.log x)) ^ k := by
    calc (1 + Real.log x) ^ k ≤ (2 * max 1 (Real.log x)) ^ k :=
          pow_le_pow_left₀ (by linarith) hmax k
      _ = 2 ^ k * (max 1 (Real.log x)) ^ k := mul_pow _ _ _
  have hmk : (max 1 (Real.log x)) ^ k ≤ 1 + (Real.log x) ^ k := by
    rcases le_total 1 (Real.log x) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hl k]
  have hl_bd := log_pow_le_rpow_mt hx hδ k
  have hsum : 1 + (Real.log x) ^ k ≤ (1 + ((k : ℝ) / δ) ^ k) * x ^ δ := by
    have : 0 ≤ ((k : ℝ) / δ) ^ k := by positivity
    nlinarith only [h1x, hl_bd, this]
  calc (1 + Real.log x) ^ k ≤ 2 ^ k * (max 1 (Real.log x)) ^ k := hpow
    _ ≤ 2 ^ k * ((1 + ((k : ℝ) / δ) ^ k) * x ^ δ) :=
        mul_le_mul_of_nonneg_left (hmk.trans hsum) (by positivity)
    _ = 2 ^ k * (1 + ((k : ℝ) / δ) ^ k) * x ^ δ := by ring

private lemma divisor_log_sq_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 1 ≤ h →
      (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 ≤ C * (h : ℝ) ^ η := by
  obtain ⟨Cd, hCd, hd_bd⟩ := divisor_card_le_rpow (ε := η / 2) (by positivity)
  let Cl : ℝ := 2 ^ 2 * (1 + ((2 : ℕ) / (η / 2)) ^ 2)
  refine ⟨Cd * Cl, by dsimp [Cl]; positivity, fun h hh => ?_⟩
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < (h : ℝ) := by linarith
  have h1 := hd_bd h hh
  have h2 := one_add_log_pow_le_rpow (x := (h : ℝ)) (δ := η / 2) hh1 (by positivity) 2
  calc (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2
      ≤ (Cd * (h : ℝ) ^ (η / 2)) * (Cl * (h : ℝ) ^ (η / 2)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (Cd * Cl) * ((h : ℝ) ^ (η / 2) * (h : ℝ) ^ (η / 2)) := by ring
    _ = (Cd * Cl) * (h : ℝ) ^ η := by rw [← Real.rpow_add hh0]; congr 2; ring

private lemma tsum_tail_rpow_le {p : ℝ} (hp : 1 < p) {H : ℕ} (hH : 1 ≤ H) :
    Summable (fun h : ℕ => if h ≤ H then (0 : ℝ) else (h : ℝ) ^ (-p)) ∧
    (∑' h : ℕ, if h ≤ H then (0 : ℝ) else (h : ℝ) ^ (-p)) ≤ (H : ℝ) ^ (1 - p) / (p - 1) := by
  have hsum_all : Summable (fun h : ℕ => (h : ℝ) ^ (-p)) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv (p := p)).mpr hp
  have hsum : Summable (fun h : ℕ => if h ≤ H then (0 : ℝ) else (h : ℝ) ^ (-p)) := by
    refine hsum_all.of_nonneg_of_le (fun h => by split_ifs <;> positivity) fun h => ?_
    split_ifs
    · positivity
    · exact le_rfl
  refine ⟨hsum, ?_⟩
  refine hsum.tsum_le_of_sum_le fun s => ?_
  let N : ℕ := max H (s.sup id)
  have hsub : s ⊆ Finset.range (N + 1) := fun h hh =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hh).trans (le_max_right _ _)))
  have hle_range : ∑ h ∈ s, (if h ≤ H then (0 : ℝ) else (h : ℝ) ^ (-p)) ≤
      ∑ h ∈ Finset.Ioc H N, (h : ℝ) ^ (-p) := by
    calc ∑ h ∈ s, (if h ≤ H then (0 : ℝ) else (h : ℝ) ^ (-p))
        ≤ ∑ h ∈ Finset.range (N + 1), (if h ≤ H then (0 : ℝ) else (h : ℝ) ^ (-p)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> positivity
      _ = ∑ h ∈ (Finset.range (N + 1)).filter (fun h => ¬ h ≤ H), (h : ℝ) ^ (-p) := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun h _ => by split_ifs <;> rfl
      _ = ∑ h ∈ Finset.Ioc H N, (h : ℝ) ^ (-p) := by
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext h; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]; omega
  refine hle_range.trans ?_
  have hstep : ∀ k : ℕ, H < k →
      (k : ℝ) ^ (-p) ≤ ((k - 1 : ℕ) : ℝ) ^ (1 - p) / (p - 1) - (k : ℝ) ^ (1 - p) / (p - 1) := by
    intro k hk
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k = k - 1 + 1)
    have hd : ∀ x ∈ Set.uIcc ((k - 1 : ℕ) : ℝ) (k : ℝ),
        HasDerivAt (fun y : ℝ => -(y ^ (1 - p) / (p - 1))) (x ^ (-p)) x := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      have hx0 : 0 < x := lt_of_lt_of_le hk1_pos hx.1
      have h1 := Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hx0.ne')
      refine (h1.div_const (p - 1)).neg.congr_deriv ?_
      have hp1 : p - 1 ≠ 0 := by linarith
      have hexp : 1 - p - 1 = -p := by ring
      rw [hexp]; field_simp [hp1]; ring
    have hcont : ContinuousOn (fun x : ℝ => x ^ (-p)) (Set.uIcc ((k - 1 : ℕ) : ℝ) (k : ℝ)) := by
      rw [Set.uIcc_of_le (by linarith)]
      exact continuousOn_id.rpow_const fun x hx => Or.inl (lt_of_lt_of_le hk1_pos hx.1).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
    have hmono : (k : ℝ) ^ (-p) ≤ ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), x ^ (-p) := by
      calc (k : ℝ) ^ (-p) = ∫ _x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), (k : ℝ) ^ (-p) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hk_eq]; ring
        _ ≤ ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), x ^ (-p) := by
            refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              hcont.intervalIntegrable fun x hx => ?_
            exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk1_pos hx.1) hx.2 (by linarith)
    rw [hftc] at hmono
    linarith
  have htel : ∀ M : ℕ, H ≤ M →
      ∑ k ∈ Finset.Ioc H M, (((k - 1 : ℕ) : ℝ) ^ (1 - p) / (p - 1) - (k : ℝ) ^ (1 - p) / (p - 1)) =
        (H : ℝ) ^ (1 - p) / (p - 1) - (M : ℝ) ^ (1 - p) / (p - 1) := by
    intro M hHM
    induction M, hHM using Nat.le_induction with
    | base => simp
    | succ M hHM ih =>
      have hins : Finset.Ioc H (M + 1) = insert (M + 1) (Finset.Ioc H M) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : M + 1 ∉ Finset.Ioc H M := by simp
      rw [hins, Finset.sum_insert hnot, ih]
      simp only [Nat.add_sub_cancel]; ring
  calc ∑ h ∈ Finset.Ioc H N, (h : ℝ) ^ (-p)
      ≤ ∑ h ∈ Finset.Ioc H N, (((h - 1 : ℕ) : ℝ) ^ (1 - p) / (p - 1) - (h : ℝ) ^ (1 - p) / (p - 1)) :=
        Finset.sum_le_sum fun k hk => hstep k (Finset.mem_Ioc.mp hk).1
    _ = (H : ℝ) ^ (1 - p) / (p - 1) - (N : ℝ) ^ (1 - p) / (p - 1) := htel N (le_max_left _ _)
    _ ≤ (H : ℝ) ^ (1 - p) / (p - 1) := by
        have : 0 ≤ (N : ℝ) ^ (1 - p) / (p - 1) := div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith)
        linarith

/-- Summability and `H^{-1 + η}` tail bound for the exact main-term coefficients `a2, a1, a0`. -/
theorem summable_and_tail_mainTermCoeff {c2 c1 c0 : ℕ → ℝ} {K : ℝ} (hK : 0 < K)
    (hc : ∀ h : ℕ, 1 ≤ h →
      |c2 h| ≤ K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 ∧
      |c1 h| ≤ K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 ∧
      |c0 h| ≤ K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) :
    Summable (fun h : ℕ => if h = 0 then (0 : ℂ) else mainTermCoeff2 c2 h) ∧
    Summable (fun h : ℕ => if h = 0 then (0 : ℂ) else mainTermCoeff1 c2 c1 h) ∧
    Summable (fun h : ℕ => if h = 0 then (0 : ℂ) else mainTermCoeff0 c2 c1 c0 h) ∧
    (∀ η : ℝ, 0 < η → η < 1 / 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 1 ≤ H →
        ‖(∑' h : ℕ, if h = 0 then (0 : ℂ) else mainTermCoeff2 c2 h) -
          ∑ h ∈ Finset.Icc 1 H, mainTermCoeff2 c2 h‖ ≤ C * (H : ℝ) ^ (-1 + η) ∧
        ‖(∑' h : ℕ, if h = 0 then (0 : ℂ) else mainTermCoeff1 c2 c1 h) -
          ∑ h ∈ Finset.Icc 1 H, mainTermCoeff1 c2 c1 h‖ ≤ C * (H : ℝ) ^ (-1 + η) ∧
        ‖(∑' h : ℕ, if h = 0 then (0 : ℂ) else mainTermCoeff0 c2 c1 c0 h) -
          ∑ h ∈ Finset.Icc 1 H, mainTermCoeff0 c2 c1 c0 h‖ ≤ C * (H : ℝ) ^ (-1 + η)) := by
  obtain ⟨CJ0, hCJ0, hJ0⟩ := norm_basisOscIntegral_le (r := 0) (by norm_num)
  obtain ⟨CJ1, hCJ1, hJ1⟩ := norm_basisOscIntegral_le (r := 1) (by norm_num)
  obtain ⟨CJ2, hCJ2, hJ2⟩ := norm_basisOscIntegral_le (r := 2) (by norm_num)
  let CJ : ℝ := max (max CJ0 CJ1) CJ2
  have hCJ : 0 < CJ := lt_of_lt_of_le hCJ0 (le_trans (le_max_left _ _) (le_max_left _ _))
  let L2pi : ℝ := |Real.log (2 * Real.pi)| + 1
  have hL2pi : 1 ≤ L2pi := by dsimp [L2pi]; linarith [abs_nonneg (Real.log (2 * Real.pi))]
  let A : ℝ := 10 * L2pi ^ 2 * CJ * K
  have hA : 0 < A := by dsimp [A]; positivity
  have hpt : ∀ h : ℕ, 1 ≤ h →
      ‖mainTermCoeff2 c2 h‖ ≤ A * ((h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) / (h : ℝ) ^ 2 ∧
      ‖mainTermCoeff1 c2 c1 h‖ ≤ A * ((h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) / (h : ℝ) ^ 2 ∧
      ‖mainTermCoeff0 c2 c1 c0 h‖ ≤ A * ((h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) / (h : ℝ) ^ 2 := by
    intro h hh
    set D : ℝ := (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2
    have hD : 0 ≤ D := by positivity
    have hch := hc h hh
    have hc2 : |c2 h| ≤ K * D := by dsimp [D]; linarith only [hch.1, show K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 = K * ((h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) by ring]
    have hc1 : |c1 h| ≤ K * D := by dsimp [D]; linarith only [hch.2.1, show K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 = K * ((h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) by ring]
    have hc0 : |c0 h| ≤ K * D := by dsimp [D]; linarith only [hch.2.2, show K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 = K * ((h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) by ring]
    have hj0 : ‖basisOscIntegral 0 h‖ ≤ CJ / (h : ℝ) ^ 2 :=
      (hJ0 h hh).trans (div_le_div_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (by positivity))
    have hj1 : ‖basisOscIntegral 1 h‖ ≤ CJ / (h : ℝ) ^ 2 :=
      (hJ1 h hh).trans (div_le_div_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (by positivity))
    have hj2 : ‖basisOscIntegral 2 h‖ ≤ CJ / (h : ℝ) ^ 2 :=
      (hJ2 h hh).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    have hKD_nn : 0 ≤ K * D := by positivity
    have hL_le : |Real.log (2 * Real.pi)| ≤ L2pi := by dsimp [L2pi]; linarith
    have hL2_le : (Real.log (2 * Real.pi)) ^ 2 ≤ L2pi ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hL_le 2
    have h1_le_L2 : 1 ≤ L2pi ^ 2 := by nlinarith
    have hL_le_L2 : L2pi ≤ L2pi ^ 2 := by nlinarith
    refine ⟨?_, ?_, ?_⟩
    · unfold mainTermCoeff2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |c2 h| * ‖basisOscIntegral 0 h‖ ≤ (K * D) * (CJ / (h : ℝ) ^ 2) :=
            mul_le_mul hc2 hj0 (norm_nonneg _) hKD_nn
        _ ≤ (10 * L2pi ^ 2) * ((K * D) * (CJ / (h : ℝ) ^ 2)) :=
            le_mul_of_one_le_left (by positivity) (by nlinarith)
        _ = A * D / (h : ℝ) ^ 2 := by dsimp [A]; ring
    · unfold mainTermCoeff1
      have h1 : |-2 * Real.log (2 * Real.pi) * c2 h + c1 h| ≤ 3 * L2pi * (K * D) := by
        have htri := abs_add_le (-2 * Real.log (2 * Real.pi) * c2 h) (c1 h)
        have ha : |-2 * Real.log (2 * Real.pi) * c2 h| = 2 * |Real.log (2 * Real.pi)| * |c2 h| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have ha' : 2 * |Real.log (2 * Real.pi)| * |c2 h| ≤ 2 * L2pi * (K * D) :=
          mul_le_mul (by linarith) hc2 (abs_nonneg _) (by positivity)
        have hb' : |c1 h| ≤ L2pi * (K * D) := hc1.trans (le_mul_of_one_le_left hKD_nn hL2pi)
        linarith only [htri, ha, ha', hb']
      have h2 : |-2 * c2 h| ≤ 2 * (K * D) := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
      calc ‖_ + _‖ ≤ ‖((-2 * Real.log (2 * Real.pi) * c2 h + c1 h : ℝ) : ℂ) * basisOscIntegral 0 h‖ +
            ‖((-2 * c2 h : ℝ) : ℂ) * basisOscIntegral 1 h‖ := norm_add_le _ _
        _ = |-2 * Real.log (2 * Real.pi) * c2 h + c1 h| * ‖basisOscIntegral 0 h‖ +
            |-2 * c2 h| * ‖basisOscIntegral 1 h‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (3 * L2pi * (K * D)) * (CJ / (h : ℝ) ^ 2) + (2 * (K * D)) * (CJ / (h : ℝ) ^ 2) := add_le_add
            (mul_le_mul h1 hj0 (norm_nonneg _) (by positivity))
            (mul_le_mul h2 hj1 (norm_nonneg _) (by positivity))
        _ = (3 * L2pi + 2) * ((K * D) * (CJ / (h : ℝ) ^ 2)) := by ring
        _ ≤ (10 * L2pi ^ 2) * ((K * D) * (CJ / (h : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = A * D / (h : ℝ) ^ 2 := by dsimp [A]; ring
    · unfold mainTermCoeff0
      have h1 : |(Real.log (2 * Real.pi)) ^ 2 * c2 h - Real.log (2 * Real.pi) * c1 h + c0 h| ≤ 3 * L2pi ^ 2 * (K * D) := by
        have ht1 := abs_add_le ((Real.log (2 * Real.pi)) ^ 2 * c2 h - Real.log (2 * Real.pi) * c1 h) (c0 h)
        have ht2 := abs_sub ((Real.log (2 * Real.pi)) ^ 2 * c2 h) (Real.log (2 * Real.pi) * c1 h)
        have ha : |(Real.log (2 * Real.pi)) ^ 2 * c2 h| ≤ L2pi ^ 2 * (K * D) := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.log (2 * Real.pi)))]; exact mul_le_mul hL2_le hc2 (abs_nonneg _) (by positivity)
        have hb : |Real.log (2 * Real.pi) * c1 h| ≤ L2pi ^ 2 * (K * D) := by
          rw [abs_mul]; exact mul_le_mul (hL_le.trans hL_le_L2) hc1 (abs_nonneg _) (by positivity)
        have hc0' : |c0 h| ≤ L2pi ^ 2 * (K * D) := hc0.trans (le_mul_of_one_le_left hKD_nn h1_le_L2)
        linarith only [ht1, ht2, ha, hb, hc0']
      have h2 : |2 * Real.log (2 * Real.pi) * c2 h - c1 h| ≤ 3 * L2pi ^ 2 * (K * D) := by
        have ht := abs_sub (2 * Real.log (2 * Real.pi) * c2 h) (c1 h)
        have ha : |2 * Real.log (2 * Real.pi) * c2 h| ≤ 2 * L2pi ^ 2 * (K * D) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact mul_le_mul (by linarith [hL_le.trans hL_le_L2]) hc2 (abs_nonneg _) (by positivity)
        have hb : |c1 h| ≤ L2pi ^ 2 * (K * D) := hc1.trans (le_mul_of_one_le_left hKD_nn h1_le_L2)
        linarith only [ht, ha, hb]
      have h3 : |c2 h| ≤ L2pi ^ 2 * (K * D) := hc2.trans (le_mul_of_one_le_left hKD_nn h1_le_L2)
      have htri1 := norm_add_le
        ((((Real.log (2 * Real.pi)) ^ 2 * c2 h - Real.log (2 * Real.pi) * c1 h + c0 h : ℝ) : ℂ) * basisOscIntegral 0 h +
          ((2 * Real.log (2 * Real.pi) * c2 h - c1 h : ℝ) : ℂ) * basisOscIntegral 1 h)
        ((c2 h : ℂ) * basisOscIntegral 2 h)
      have htri2 := norm_add_le
        ((((Real.log (2 * Real.pi)) ^ 2 * c2 h - Real.log (2 * Real.pi) * c1 h + c0 h : ℝ) : ℂ) * basisOscIntegral 0 h)
        (((2 * Real.log (2 * Real.pi) * c2 h - c1 h : ℝ) : ℂ) * basisOscIntegral 1 h)
      have hcomb : ‖(((Real.log (2 * Real.pi)) ^ 2 * c2 h - Real.log (2 * Real.pi) * c1 h + c0 h : ℝ) : ℂ) * basisOscIntegral 0 h +
          ((2 * Real.log (2 * Real.pi) * c2 h - c1 h : ℝ) : ℂ) * basisOscIntegral 1 h +
          (c2 h : ℂ) * basisOscIntegral 2 h‖ ≤
          |(Real.log (2 * Real.pi)) ^ 2 * c2 h - Real.log (2 * Real.pi) * c1 h + c0 h| * ‖basisOscIntegral 0 h‖ +
          |2 * Real.log (2 * Real.pi) * c2 h - c1 h| * ‖basisOscIntegral 1 h‖ +
          |c2 h| * ‖basisOscIntegral 2 h‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri1
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at htri2
        exact htri1.trans (add_le_add htri2 le_rfl)
      have h3L_nn : 0 ≤ 3 * L2pi ^ 2 * (K * D) := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg L2pi)) hKD_nn
      have h1L_nn : 0 ≤ L2pi ^ 2 * (K * D) := mul_nonneg (sq_nonneg L2pi) hKD_nn
      have hb1 := mul_le_mul h1 hj0 (norm_nonneg _) h3L_nn
      have hb2 := mul_le_mul h2 hj1 (norm_nonneg _) h3L_nn
      have hb3 := mul_le_mul h3 hj2 (norm_nonneg _) h1L_nn
      have hstep : ‖(((Real.log (2 * Real.pi)) ^ 2 * c2 h - Real.log (2 * Real.pi) * c1 h + c0 h : ℝ) : ℂ) * basisOscIntegral 0 h +
          ((2 * Real.log (2 * Real.pi) * c2 h - c1 h : ℝ) : ℂ) * basisOscIntegral 1 h +
          (c2 h : ℂ) * basisOscIntegral 2 h‖ ≤
          (3 * L2pi ^ 2 * (K * D)) * (CJ / (h : ℝ) ^ 2) +
            (3 * L2pi ^ 2 * (K * D)) * (CJ / (h : ℝ) ^ 2) +
            (L2pi ^ 2 * (K * D)) * (CJ / (h : ℝ) ^ 2) :=
        hcomb.trans (add_le_add (add_le_add hb1 hb2) hb3)
      calc _ ≤ (3 * L2pi ^ 2 * (K * D)) * (CJ / (h : ℝ) ^ 2) +
            (3 * L2pi ^ 2 * (K * D)) * (CJ / (h : ℝ) ^ 2) +
            (L2pi ^ 2 * (K * D)) * (CJ / (h : ℝ) ^ 2) := hstep
        _ = 7 * L2pi ^ 2 * ((K * D) * (CJ / (h : ℝ) ^ 2)) := by ring
        _ ≤ 10 * L2pi ^ 2 * ((K * D) * (CJ / (h : ℝ) ^ 2)) := by
            have hnn : 0 ≤ L2pi ^ 2 * ((K * D) * (CJ / (h : ℝ) ^ 2)) :=
              mul_nonneg (sq_nonneg L2pi) (mul_nonneg hKD_nn (div_nonneg hCJ.le (sq_nonneg _)))
            linarith only [hnn]
        _ = A * D / (h : ℝ) ^ 2 := by dsimp [A]; ring
  have hsum_of : ∀ (a : ℕ → ℂ),
      (∀ h : ℕ, 1 ≤ h → ‖a h‖ ≤ A * ((h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) / (h : ℝ) ^ 2) →
      Summable (fun h : ℕ => if h = 0 then (0 : ℂ) else a h) := by
    intro a ha
    obtain ⟨C0, hC0, hd0⟩ := divisor_log_sq_le_rpow (η := 1 / 4) (by norm_num)
    have hrpow : Summable (fun h : ℕ => (A * C0) * ((h : ℝ) ^ (7 / 4 : ℝ))⁻¹) :=
      ((Real.summable_nat_rpow_inv (p := 7 / 4)).mpr (by norm_num)).mul_left (A * C0)
    refine Summable.of_norm_bounded hrpow fun h => ?_
    by_cases hh : h = 0
    · simp [hh]
    · simp only [hh, ↓reduceIte]
      have hh0 : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hh)
      have h1 := ha h (by omega)
      have h2 := hd0 h (by omega)
      have hpow : (h : ℝ) ^ (1 / 4 : ℝ) / (h : ℝ) ^ 2 = ((h : ℝ) ^ (7 / 4 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg hh0.le, ← Real.rpow_natCast (h : ℝ) 2, Nat.cast_ofNat,
          ← Real.rpow_sub hh0]; congr 1; norm_num
      calc ‖a h‖ ≤ A * ((h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) / (h : ℝ) ^ 2 := h1
        _ ≤ A * (C0 * (h : ℝ) ^ (1 / 4 : ℝ)) / (h : ℝ) ^ 2 := by gcongr
        _ = (A * C0) * ((h : ℝ) ^ (1 / 4 : ℝ) / (h : ℝ) ^ 2) := by ring
        _ = (A * C0) * ((h : ℝ) ^ (7 / 4 : ℝ))⁻¹ := by rw [hpow]
  have hs2 := hsum_of (mainTermCoeff2 c2) fun h hh => (hpt h hh).1
  have hs1 := hsum_of (mainTermCoeff1 c2 c1) fun h hh => (hpt h hh).2.1
  have hs0 := hsum_of (mainTermCoeff0 c2 c1 c0) fun h hh => (hpt h hh).2.2
  refine ⟨hs2, hs1, hs0, ?_⟩
  intro η hη hη_half
  obtain ⟨Cη, hCη, hdη⟩ := divisor_log_sq_le_rpow hη
  have h1mη : 0 < 1 - η := by linarith
  refine ⟨A * Cη / (1 - η), by positivity, fun H hH => ?_⟩
  have htail_of : ∀ (a : ℕ → ℂ),
      Summable (fun h : ℕ => if h = 0 then (0 : ℂ) else a h) →
      (∀ h : ℕ, 1 ≤ h → ‖a h‖ ≤ A * ((h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) / (h : ℝ) ^ 2) →
      ‖(∑' h : ℕ, if h = 0 then (0 : ℂ) else a h) - ∑ h ∈ Finset.Icc 1 H, a h‖ ≤
        (A * Cη / (1 - η)) * (H : ℝ) ^ (-1 + η) := by
    intro a hsa ha
    let f : ℕ → ℂ := fun h => if h = 0 then 0 else a h
    have hsplit : (∑' h : ℕ, f h) - ∑ h ∈ Finset.Icc 1 H, a h =
        ∑' h : ℕ, if h ≤ H then (0 : ℂ) else a h := by
      have hfin_eq : ∑ h ∈ Finset.Icc 1 H, a h = ∑ h ∈ Finset.range (H + 1), f h := by
        have hr : Finset.range (H + 1) = insert 0 (Finset.Icc 1 H) := by
          ext h; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hr, Finset.sum_insert (by simp)]
        simp only [f, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun h hh => ?_
        have hh0 : h ≠ 0 := by have := (Finset.mem_Icc.mp hh).1; omega
        simp [hh0]
      rw [hfin_eq]
      have hadd := hsa.sum_add_tsum_compl (s := Finset.range (H + 1))
      have hcompl : (∑' x : ↑((Finset.range (H + 1) : Set ℕ)ᶜ), f x) =
          ∑' h : ℕ, if h ≤ H then (0 : ℂ) else a h := by
        rw [← tsum_subtype_eq_of_support_subset (s := (Finset.range (H + 1) : Set ℕ)ᶜ) (f := fun h => if h ≤ H then (0 : ℂ) else a h)]
        · refine tsum_congr fun ⟨h, hh⟩ => ?_
          simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt] at hh
          have hnot : ¬ h ≤ H := by omega
          have hh0 : h ≠ 0 := by omega
          simp [f, hh0, hnot]
        · intro h hh
          simp only [Function.mem_support] at hh
          split_ifs at hh with hle
          · exact False.elim (hh rfl)
          · simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range]; omega
      rw [hcompl] at hadd
      linear_combination hadd.symm
    rw [hsplit]
    obtain ⟨hsum_tail, hbd_tail⟩ := tsum_tail_rpow_le (p := 2 - η) (by linarith) hH
    have hnorm_le : ∀ h : ℕ, ‖if h ≤ H then (0 : ℂ) else a h‖ ≤
        (A * Cη) * (if h ≤ H then (0 : ℝ) else (h : ℝ) ^ (-(2 - η))) := by
      intro h
      by_cases hle : h ≤ H
      · simp [hle]
      · simp only [hle, ↓reduceIte]
        have hh1 : 1 ≤ h := by omega
        have hh0 : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 := ha h hh1
        have h2 := hdη h hh1
        have hpow : (h : ℝ) ^ η / (h : ℝ) ^ 2 = (h : ℝ) ^ (-(2 - η)) := by
          rw [← Real.rpow_natCast (h : ℝ) 2, Nat.cast_ofNat, ← Real.rpow_sub hh0]; congr 1; ring
        calc ‖a h‖ ≤ A * ((h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) / (h : ℝ) ^ 2 := h1
          _ ≤ A * (Cη * (h : ℝ) ^ η) / (h : ℝ) ^ 2 := by gcongr
          _ = (A * Cη) * ((h : ℝ) ^ η / (h : ℝ) ^ 2) := by ring
          _ = (A * Cη) * (h : ℝ) ^ (-(2 - η)) := by rw [hpow]
    calc ‖∑' h : ℕ, if h ≤ H then (0 : ℂ) else a h‖
        ≤ ∑' h : ℕ, ‖if h ≤ H then (0 : ℂ) else a h‖ := norm_tsum_le_tsum_norm
          ((hsum_tail.mul_left (A * Cη)).of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le)
      _ ≤ ∑' h : ℕ, (A * Cη) * (if h ≤ H then (0 : ℝ) else (h : ℝ) ^ (-(2 - η))) :=
          Summable.tsum_le_tsum hnorm_le
            ((hsum_tail.mul_left (A * Cη)).of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le)
            (hsum_tail.mul_left (A * Cη))
      _ = (A * Cη) * ∑' h : ℕ, if h ≤ H then (0 : ℝ) else (h : ℝ) ^ (-(2 - η)) := tsum_mul_left
      _ ≤ (A * Cη) * ((H : ℝ) ^ (1 - (2 - η)) / (2 - η - 1)) :=
          mul_le_mul_of_nonneg_left hbd_tail (by positivity)
      _ = (A * Cη / (1 - η)) * (H : ℝ) ^ (-1 + η) := by
          rw [show 1 - (2 - η) = -1 + η by ring, show 2 - η - 1 = 1 - η by ring]; ring
  exact ⟨htail_of _ hs2 fun h hh => (hpt h hh).1,
    htail_of _ hs1 fun h hh => (hpt h hh).2.1,
    htail_of _ hs0 fun h hh => (hpt h hh).2.2⟩

/-! ### Section 2: Per-shift `O(t^{-1/3} (1 + log t)^4)` approximations for simplified & exact kernels -/

private lemma norm_mainSimp_Ioi_sub_poly_le (c2 c1 c0 : ℕ → ℝ) {t : ℝ} (ht : 4 ≤ t)
    {h : ℕ} (hh : 1 ≤ h) (hsmall : 2 * Real.pi * (h : ℝ) ≤ t ^ ((1 : ℝ) / 3)) :
    let M₀ : ℝ := t ^ ((2 : ℝ) / 3) * (h : ℝ)
    ‖(∫ m in Set.Ioi M₀,
        (((c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h : ℝ) : ℂ) / (m : ℂ)) *
          (Complex.exp (((t * (h : ℝ) / m : ℝ) : ℂ) * Complex.I) * V0 1 t (m * m))) -
      (mainTermCoeff2 c2 h * (Real.log t : ℂ) ^ 2 +
       mainTermCoeff1 c2 c1 h * (Real.log t : ℂ) +
       mainTermCoeff0 c2 c1 c0 h)‖ ≤
      1400 * (|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log t) ^ 4 * t ^ (-(1 / 3 : ℝ)) := by
  intro M₀
  have ht0 : 0 < t := by linarith
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < (h : ℝ) := by linarith
  have ht23 : 1 ≤ t ^ ((2 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
  have hM₀1 : 1 ≤ M₀ := by dsimp [M₀]; nlinarith
  set Z₀ : ℝ := t / (2 * Real.pi * M₀)
  have hZ₀_eq : Z₀ = t ^ ((1 : ℝ) / 3) / (2 * Real.pi * (h : ℝ)) := by
    dsimp [Z₀, M₀]
    have hpow : t / t ^ ((2 : ℝ) / 3) = t ^ ((1 : ℝ) / 3) := by
      rw [show t / t ^ ((2 : ℝ) / 3) = t ^ (1 : ℝ) / t ^ ((2 : ℝ) / 3) by rw [Real.rpow_one],
        ← Real.rpow_sub ht0]; congr 1; norm_num
    rw [← hpow]; field_simp [Real.pi_ne_zero, hh0.ne', (Real.rpow_pos_of_pos ht0 _).ne']
  have hZ₀1 : 1 ≤ Z₀ := by rw [hZ₀_eq, one_le_div (by positivity)]; exact hsmall
  have hZ₀_le_t : Z₀ ≤ t := by
    rw [hZ₀_eq]
    have ht13 : t ^ ((1 : ℝ) / 3) ≤ t := by
      conv_rhs => rw [← Real.rpow_one t]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hden : 1 ≤ 2 * Real.pi * (h : ℝ) := by nlinarith [Real.two_le_pi, hh1]
    exact (div_le_self (by positivity) hden).trans ht13
  have hlogZ₀ : 1 + Real.log Z₀ ≤ 1 + Real.log t := by linarith [Real.log_le_log (by linarith) hZ₀_le_t]
  have h1lt_ge1 : 1 ≤ 1 + Real.log t := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ t)]
  rw [mainSimp_Ioi_eq_basis_combo c2 c1 c0 ht0 hM₀1 hh]
  set ℓ : ℝ := Real.log (2 * Real.pi)
  set I0 : ℂ := ∫ z in Set.Ioo (0 : ℝ) Z₀, (phiBasis 0 z : ℂ) * Complex.exp (((2 * Real.pi * (h : ℝ) * z : ℝ) : ℂ) * Complex.I)
  set I1 : ℂ := ∫ z in Set.Ioo (0 : ℝ) Z₀, (phiBasis 1 z : ℂ) * Complex.exp (((2 * Real.pi * (h : ℝ) * z : ℝ) : ℂ) * Complex.I)
  set I2 : ℂ := ∫ z in Set.Ioo (0 : ℝ) Z₀, (phiBasis 2 z : ℂ) * Complex.exp (((2 * Real.pi * (h : ℝ) * z : ℝ) : ℂ) * Complex.I)
  set d0 : ℂ := I0 - basisOscIntegral 0 h
  set d1 : ℂ := I1 - basisOscIntegral 1 h
  set d2 : ℂ := I2 - basisOscIntegral 2 h
  have hdiff_alg :
      ((c2 h : ℂ) * I0) * ((Real.log t : ℂ) ^ 2) +
        (((-2 * ℓ * c2 h + c1 h : ℝ) : ℂ) * I0 + ((-2 * c2 h : ℝ) : ℂ) * I1) * (Real.log t : ℂ) +
        (((ℓ ^ 2 * c2 h - ℓ * c1 h + c0 h : ℝ) : ℂ) * I0 +
          ((2 * ℓ * c2 h - c1 h : ℝ) : ℂ) * I1 + (c2 h : ℂ) * I2) -
      (mainTermCoeff2 c2 h * (Real.log t : ℂ) ^ 2 +
        mainTermCoeff1 c2 c1 h * (Real.log t : ℂ) +
        mainTermCoeff0 c2 c1 c0 h) =
      ((c2 h : ℂ) * (Real.log t : ℂ) ^ 2 + ((-2 * ℓ * c2 h + c1 h : ℝ) : ℂ) * (Real.log t : ℂ) +
        ((ℓ ^ 2 * c2 h - ℓ * c1 h + c0 h : ℝ) : ℂ)) * d0 +
      (((-2 * c2 h : ℝ) : ℂ) * (Real.log t : ℂ) + ((2 * ℓ * c2 h - c1 h : ℝ) : ℂ)) * d1 +
      (c2 h : ℂ) * d2 := by
    unfold mainTermCoeff2 mainTermCoeff1 mainTermCoeff0
    dsimp only [d0, d1, d2, ℓ]; ring
  rw [hdiff_alg]
  have h_hZ : 1 / ((h : ℝ) * Z₀) = 2 * Real.pi * t ^ (-(1 / 3 : ℝ)) := by
    rw [hZ₀_eq]
    have hpow : (t ^ ((1 : ℝ) / 3))⁻¹ = t ^ (-(1 / 3 : ℝ)) := (Real.rpow_neg ht0.le _).symm
    rw [← hpow]; field_simp [Real.pi_ne_zero, hh0.ne', (Real.rpow_pos_of_pos ht0 _).ne']
  have hpi_le : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
  have hd_bd : ∀ r : ℕ, r ≤ 2 →
      ‖(∫ z in Set.Ioo (0 : ℝ) Z₀, (phiBasis r z : ℂ) * Complex.exp (((2 * Real.pi * (h : ℝ) * z : ℝ) : ℂ) * Complex.I)) -
        basisOscIntegral r h‖ ≤ 150 * (1 + Real.log t) ^ 2 * t ^ (-(1 / 3 : ℝ)) := by
    intro r hr
    have h1 := norm_trunc_basisOscIntegral_sub_le hr hh hZ₀1
    have h1Z : 0 ≤ 1 + Real.log Z₀ := by linarith [Real.log_nonneg hZ₀1]
    have hpow_z : (1 + Real.log Z₀) ^ r ≤ (1 + Real.log t) ^ 2 :=
      (pow_le_pow_left₀ h1Z hlogZ₀ r).trans (pow_le_pow_right₀ h1lt_ge1 hr)
    calc ‖_‖ ≤ 21 * (1 + Real.log Z₀) ^ r / ((h : ℝ) * Z₀) := h1
      _ = 21 * (1 + Real.log Z₀) ^ r * (1 / ((h : ℝ) * Z₀)) := by ring
      _ = 21 * (2 * Real.pi) * (1 + Real.log Z₀) ^ r * t ^ (-(1 / 3 : ℝ)) := by rw [h_hZ]; ring
      _ ≤ 150 * (1 + Real.log t) ^ 2 * t ^ (-(1 / 3 : ℝ)) := by
          have h147 : 21 * (2 * Real.pi) ≤ 150 := by linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul h147 hpow_z (pow_nonneg h1Z r) (by norm_num)) (by positivity)
  have hℓ_pos : 0 ≤ ℓ := Real.log_nonneg (by linarith [Real.two_le_pi])
  have hℓ_le2 : ℓ ≤ 2 := by
    dsimp [ℓ]
    have h1 : 2 * Real.pi ≤ Real.exp 2 := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have he1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    calc Real.log (2 * Real.pi) ≤ Real.log (Real.exp 2) := Real.log_le_log (by positivity) h1
      _ = 2 := Real.log_exp 2
  set S : ℝ := |c2 h| + |c1 h| + |c0 h|
  have hS_nn : 0 ≤ S := by dsimp [S]; positivity
  have h1_le_L2 : 1 ≤ (1 + Real.log t) ^ 2 := by nlinarith
  have hK0_bd : ‖(c2 h : ℂ) * (Real.log t : ℂ) ^ 2 + ((-2 * ℓ * c2 h + c1 h : ℝ) : ℂ) * (Real.log t : ℂ) +
      ((ℓ ^ 2 * c2 h - ℓ * c1 h + c0 h : ℝ) : ℂ)‖ ≤ 4 * S * (1 + Real.log t) ^ 2 := by
    have hcast : (c2 h : ℂ) * (Real.log t : ℂ) ^ 2 + ((-2 * ℓ * c2 h + c1 h : ℝ) : ℂ) * (Real.log t : ℂ) +
        ((ℓ ^ 2 * c2 h - ℓ * c1 h + c0 h : ℝ) : ℂ) =
        ((c2 h * (Real.log t - ℓ) ^ 2 + c1 h * (Real.log t - ℓ) + c0 h : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have hdiff_abs : |Real.log t - ℓ| ≤ 2 * (1 + Real.log t) := by
      rw [abs_le]; constructor <;> linarith
    have hdiff_sq : (Real.log t - ℓ) ^ 2 ≤ 4 * (1 + Real.log t) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (Real.log t - ℓ), hdiff_abs]
    have ha1 : |c2 h * (Real.log t - ℓ) ^ 2| ≤ 4 * |c2 h| * (1 + Real.log t) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.log t - ℓ))]; nlinarith [abs_nonneg (c2 h), hdiff_sq]
    have ha2 : |c1 h * (Real.log t - ℓ)| ≤ 2 * |c1 h| * (1 + Real.log t) ^ 2 := by
      rw [abs_mul]
      have hlt2 : |Real.log t - ℓ| ≤ 2 * (1 + Real.log t) ^ 2 := by nlinarith [hdiff_abs, h1lt_ge1]
      nlinarith [abs_nonneg (c1 h), hlt2]
    have ha3 : |c0 h| ≤ |c0 h| * (1 + Real.log t) ^ 2 := le_mul_of_one_le_right (abs_nonneg _) h1_le_L2
    have ht1 := abs_add_le (c2 h * (Real.log t - ℓ) ^ 2 + c1 h * (Real.log t - ℓ)) (c0 h)
    have ht2 := abs_add_le (c2 h * (Real.log t - ℓ) ^ 2) (c1 h * (Real.log t - ℓ))
    dsimp only [S]
    nlinarith only [ht1, ht2, ha1, ha2, ha3, abs_nonneg (c2 h), abs_nonneg (c1 h), abs_nonneg (c0 h), sq_nonneg (1 + Real.log t)]
  have hK1_bd : ‖((-2 * c2 h : ℝ) : ℂ) * (Real.log t : ℂ) + ((2 * ℓ * c2 h - c1 h : ℝ) : ℂ)‖ ≤
      4 * S * (1 + Real.log t) ^ 2 := by
    have hcast : ((-2 * c2 h : ℝ) : ℂ) * (Real.log t : ℂ) + ((2 * ℓ * c2 h - c1 h : ℝ) : ℂ) =
        ((-2 * c2 h * (Real.log t - ℓ) - c1 h : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have hdiff_abs : |Real.log t - ℓ| ≤ 2 * (1 + Real.log t) ^ 2 := by
      have h1 : |Real.log t - ℓ| ≤ 2 * (1 + Real.log t) := by rw [abs_le]; constructor <;> linarith
      nlinarith [h1, h1lt_ge1]
    have ht := abs_sub (-2 * c2 h * (Real.log t - ℓ)) (c1 h)
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht
    have h1 : 2 * |c2 h| * |Real.log t - ℓ| ≤ 4 * |c2 h| * (1 + Real.log t) ^ 2 := by
      nlinarith [abs_nonneg (c2 h), hdiff_abs]
    have h2 : |c1 h| ≤ |c1 h| * (1 + Real.log t) ^ 2 := le_mul_of_one_le_right (abs_nonneg _) h1_le_L2
    dsimp only [S]
    nlinarith only [ht, h1, h2, abs_nonneg (c2 h), abs_nonneg (c1 h), abs_nonneg (c0 h), sq_nonneg (1 + Real.log t)]
  have hK2_bd : ‖(c2 h : ℂ)‖ ≤ S * (1 + Real.log t) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 : |c2 h| ≤ S := by dsimp [S]; linarith [abs_nonneg (c1 h), abs_nonneg (c0 h)]
    exact h1.trans (le_mul_of_one_le_right hS_nn h1_le_L2)
  have htri1 := norm_add_le
    (((c2 h : ℂ) * (Real.log t : ℂ) ^ 2 + ((-2 * ℓ * c2 h + c1 h : ℝ) : ℂ) * (Real.log t : ℂ) +
      ((ℓ ^ 2 * c2 h - ℓ * c1 h + c0 h : ℝ) : ℂ)) * d0 +
      (((-2 * c2 h : ℝ) : ℂ) * (Real.log t : ℂ) + ((2 * ℓ * c2 h - c1 h : ℝ) : ℂ)) * d1)
    ((c2 h : ℂ) * d2)
  have htri2 := norm_add_le
    (((c2 h : ℂ) * (Real.log t : ℂ) ^ 2 + ((-2 * ℓ * c2 h + c1 h : ℝ) : ℂ) * (Real.log t : ℂ) +
      ((ℓ ^ 2 * c2 h - ℓ * c1 h + c0 h : ℝ) : ℂ)) * d0)
    ((((-2 * c2 h : ℝ) : ℂ) * (Real.log t : ℂ) + ((2 * ℓ * c2 h - c1 h : ℝ) : ℂ)) * d1)
  have hm0 := mul_le_mul hK0_bd (hd_bd 0 (by norm_num)) (norm_nonneg _) (by positivity)
  have hm1 := mul_le_mul hK1_bd (hd_bd 1 (by norm_num)) (norm_nonneg _) (by positivity)
  have hm2 := mul_le_mul hK2_bd (hd_bd 2 (by norm_num)) (norm_nonneg _) (by positivity)
  rw [norm_mul] at htri1
  rw [norm_mul, norm_mul] at htri2
  have hpow4 : (1 + Real.log t) ^ 2 * (1 + Real.log t) ^ 2 = (1 + Real.log t) ^ 4 := by ring
  have htot : 4 * S * (1 + Real.log t) ^ 2 * (150 * (1 + Real.log t) ^ 2 * t ^ (-(1 / 3 : ℝ))) +
      4 * S * (1 + Real.log t) ^ 2 * (150 * (1 + Real.log t) ^ 2 * t ^ (-(1 / 3 : ℝ))) +
      S * (1 + Real.log t) ^ 2 * (150 * (1 + Real.log t) ^ 2 * t ^ (-(1 / 3 : ℝ))) =
      1350 * S * (1 + Real.log t) ^ 4 * t ^ (-(1 / 3 : ℝ)) := by
    rw [← hpow4]; ring
  have hnn : 0 ≤ S * (1 + Real.log t) ^ 4 * t ^ (-(1 / 3 : ℝ)) := by positivity
  linarith only [htri1, htri2, hm0, hm1, hm2, htot, hnn]

private lemma setIntegral_Ici_split_at {g : ℝ → ℂ} {M₀ : ℝ} (hM₀ : 1 ≤ M₀)
    (hg : IntegrableOn g (Set.Ici (1 : ℝ)) volume) :
    (∫ m in Set.Ici (1 : ℝ), g m) = (∫ m in (1 : ℝ)..M₀, g m) + ∫ m in Set.Ioi M₀, g m := by
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioi_ae_eq_Ici.symm,
    intervalIntegral.integral_of_le hM₀]
  have hunion : Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) M₀ ∪ Set.Ioi M₀ := by
    ext m; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hm; by_cases h1 : m ≤ M₀; exact Or.inl ⟨hm, h1⟩; exact Or.inr (lt_of_not_ge h1)
    · rintro (⟨hm, _⟩ | h1); exact hm; linarith
  have hdisj : Disjoint (Set.Ioc (1 : ℝ) M₀) (Set.Ioi M₀) :=
    Set.disjoint_left.mpr fun m h1 h2 => not_lt_of_ge h1.2 h2
  have hg_Ioi : IntegrableOn g (Set.Ioi (1 : ℝ)) volume := hg.mono_set Set.Ioi_subset_Ici_self
  rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    (hg_Ioi.mono_set Set.Ioc_subset_Ioi_self) (hg_Ioi.mono_set (Set.Ioi_subset_Ioi hM₀))]

/-- Per-shift `O(t^{-1/3} (1 + log t)^4)` approximation for `offDiagMainSimpTerm`. -/
theorem norm_offDiagMainSimpTerm_sub_poly_le (c2 c1 c0 : ℕ → ℝ) {t : ℝ} (ht : 4 ≤ t)
    {h : ℕ} (hh : 1 ≤ h) (hsmall : 2 * Real.pi * (h : ℝ) ≤ t ^ ((1 : ℝ) / 3)) :
    ‖offDiagMainSimpTerm c2 c1 c0 t h -
      (mainTermCoeff2 c2 h * (Real.log t : ℂ) ^ 2 +
       mainTermCoeff1 c2 c1 h * (Real.log t : ℂ) +
       mainTermCoeff0 c2 c1 c0 h)‖ ≤
      1500 * (|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log t) ^ 4 * t ^ (-(1 / 3 : ℝ)) := by
  have ht0 : 0 < t := by linarith
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  set M₀ : ℝ := t ^ ((2 : ℝ) / 3) * (h : ℝ)
  have ht23 : 1 ≤ t ^ ((2 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
  have hM₀1 : 1 ≤ M₀ := by dsimp [M₀]; nlinarith
  have hM₀_le_t : M₀ ≤ t := by
    dsimp [M₀]
    have hh_le : (h : ℝ) ≤ t ^ ((1 : ℝ) / 3) := by nlinarith [Real.two_le_pi, hsmall]
    calc t ^ ((2 : ℝ) / 3) * (h : ℝ) ≤ t ^ ((2 : ℝ) / 3) * t ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left hh_le (by positivity)
      _ = t := by rw [← Real.rpow_add ht0]; norm_num
  have hlogM₀ : 1 + Real.log M₀ ≤ 1 + Real.log t := by linarith [Real.log_le_log (by linarith) hM₀_le_t]
  have h1lt_ge1 : 1 ≤ 1 + Real.log t := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ t)]
  let g : ℝ → ℂ := fun m =>
    (((c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h : ℝ) : ℂ) / (m : ℂ)) *
      (Complex.exp (((t * (h : ℝ) / m : ℝ) : ℂ) * Complex.I) * V0 1 t (m * m))
  have hsplit : offDiagMainSimpTerm c2 c1 c0 t h = (∫ m in (1 : ℝ)..M₀, g m) + ∫ m in Set.Ioi M₀, g m :=
    setIntegral_Ici_split_at hM₀1 (integrableOn_mainSimp_Ici ht0)
  have hpiece1 : ‖∫ m in (1 : ℝ)..M₀, g m‖ ≤ 7 * (|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log t) ^ 2 * t ^ (-(1 / 3 : ℝ)) := by
    let tr : ℕ → ℝ → ℂ := fun r m =>
      (((Real.log m) ^ r / m : ℝ) : ℂ) * (Complex.exp (((t * (h : ℝ) / m : ℝ) : ℂ) * Complex.I) * V0 1 t (m * m))
    have htr_int : ∀ r : ℕ, r ≤ 2 → IntervalIntegrable (tr r) volume 1 M₀ := fun r hr => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hM₀1]
      have h0 := (integrableOn_mainSimp_Ici (c2 := fun _ => if r = 2 then 1 else 0)
        (c1 := fun _ => if r = 1 then 1 else 0) (c0 := fun _ => if r = 0 then 1 else 0) ht0 (h := h)).mono_set
        (fun m (hm : m ∈ Set.Ioc (1 : ℝ) M₀) => le_of_lt hm.1)
      refine h0.congr_fun (fun m _ => ?_) measurableSet_Ioc
      interval_cases r <;> simp [tr]
    have hlin : (∫ m in (1 : ℝ)..M₀, g m) =
        (c2 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 2 m) + (c1 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 1 m) +
        (c0 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 0 m) := by
      have hpt : ∀ m ∈ Set.uIcc (1 : ℝ) M₀, g m = (c2 h : ℂ) * tr 2 m + (c1 h : ℂ) * tr 1 m + (c0 h : ℂ) * tr 0 m := by
        intro m _; dsimp [g, tr]; push_cast; ring
      rw [intervalIntegral.integral_congr hpt,
        intervalIntegral.integral_add (((htr_int 2 (by norm_num)).const_mul _).add ((htr_int 1 (by norm_num)).const_mul _)) ((htr_int 0 (by norm_num)).const_mul _),
        intervalIntegral.integral_add ((htr_int 2 (by norm_num)).const_mul _) ((htr_int 1 (by norm_num)).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hlin]
    have hbd_r : ∀ r : ℕ, r ≤ 2 → ‖∫ m in (1 : ℝ)..M₀, tr r m‖ ≤ 7 * (1 + Real.log t) ^ 2 * t ^ (-(1 / 3 : ℝ)) := fun r hr =>
      (norm_ibp_simp_Icc_le hr ht hh).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [Real.log_nonneg hM₀1]) hlogM₀ 2) (by norm_num)) (by positivity))
    have htri1 := norm_add_le ((c2 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 2 m) + (c1 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 1 m))
      ((c0 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 0 m))
    have htri2 := norm_add_le ((c2 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 2 m)) ((c1 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 1 m))
    have hcomb : ‖(c2 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 2 m) + (c1 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 1 m) +
        (c0 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 0 m)‖ ≤
        |c2 h| * ‖∫ m in (1 : ℝ)..M₀, tr 2 m‖ + |c1 h| * ‖∫ m in (1 : ℝ)..M₀, tr 1 m‖ +
        |c0 h| * ‖∫ m in (1 : ℝ)..M₀, tr 0 m‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri1
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at htri2
      exact htri1.trans (add_le_add htri2 le_rfl)
    have hm2 := mul_le_mul_of_nonneg_left (hbd_r 2 (by norm_num)) (abs_nonneg (c2 h))
    have hm1 := mul_le_mul_of_nonneg_left (hbd_r 1 (by norm_num)) (abs_nonneg (c1 h))
    have hm0 := mul_le_mul_of_nonneg_left (hbd_r 0 (by norm_num)) (abs_nonneg (c0 h))
    linarith only [hcomb, hm2, hm1, hm0,
      show |c2 h| * (7 * (1 + Real.log t) ^ 2 * t ^ (-(1 / 3 : ℝ))) +
        |c1 h| * (7 * (1 + Real.log t) ^ 2 * t ^ (-(1 / 3 : ℝ))) +
        |c0 h| * (7 * (1 + Real.log t) ^ 2 * t ^ (-(1 / 3 : ℝ))) =
        7 * (|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log t) ^ 2 * t ^ (-(1 / 3 : ℝ)) by ring]
  have hpiece2 := norm_mainSimp_Ioi_sub_poly_le c2 c1 c0 ht hh hsmall
  dsimp only at hpiece2
  change ‖(∫ m in Set.Ioi M₀, g m) -
      (mainTermCoeff2 c2 h * (Real.log t : ℂ) ^ 2 + mainTermCoeff1 c2 c1 h * (Real.log t : ℂ) + mainTermCoeff0 c2 c1 c0 h)‖ ≤ _ at hpiece2
  have h1_le_L2 : (1 + Real.log t) ^ 2 ≤ (1 + Real.log t) ^ 4 := pow_le_pow_right₀ h1lt_ge1 (by norm_num)
  have hpiece1' : ‖∫ m in (1 : ℝ)..M₀, g m‖ ≤ 7 * (|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log t) ^ 4 * t ^ (-(1 / 3 : ℝ)) :=
    hpiece1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le_L2 (by positivity)) (by positivity))
  have hrew : offDiagMainSimpTerm c2 c1 c0 t h -
      (mainTermCoeff2 c2 h * (Real.log t : ℂ) ^ 2 + mainTermCoeff1 c2 c1 h * (Real.log t : ℂ) + mainTermCoeff0 c2 c1 c0 h) =
      (∫ m in (1 : ℝ)..M₀, g m) +
      ((∫ m in Set.Ioi M₀, g m) -
        (mainTermCoeff2 c2 h * (Real.log t : ℂ) ^ 2 + mainTermCoeff1 c2 c1 h * (Real.log t : ℂ) + mainTermCoeff0 c2 c1 c0 h)) := by
    rw [hsplit]; ring
  rw [hrew]
  have hnn : 0 ≤ (|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log t) ^ 4 * t ^ (-(1 / 3 : ℝ)) := by positivity
  have hna := norm_add_le (∫ m in (1 : ℝ)..M₀, g m)
    ((∫ m in Set.Ioi M₀, g m) -
      (mainTermCoeff2 c2 h * (Real.log t : ℂ) ^ 2 + mainTermCoeff1 c2 c1 h * (Real.log t : ℂ) + mainTermCoeff0 c2 c1 c0 h))
  linarith only [hna, hpiece1', hpiece2, hnn]

/-- Per-shift `O(t^{-1/3} (1 + log t)^4)` approximation for the exact kernel `offDiagMainTerm`. -/
theorem norm_offDiagMainTerm_sub_poly_le (c2 c1 c0 : ℕ → ℝ) {t : ℝ} (ht : 4 ≤ t)
    {h : ℕ} (hh : 1 ≤ h) (hsmall : 2 * Real.pi * (h : ℝ) ≤ t ^ ((1 : ℝ) / 3)) :
    ‖offDiagMainTerm c2 c1 c0 t h -
      (mainTermCoeff2 c2 h * (Real.log t : ℂ) ^ 2 +
       mainTermCoeff1 c2 c1 h * (Real.log t : ℂ) +
       mainTermCoeff0 c2 c1 c0 h)‖ ≤
      1500 * (|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log t) ^ 4 * t ^ (-(1 / 3 : ℝ)) := by
  have ht0 : 0 < t := by linarith
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < (h : ℝ) := by linarith
  set M₀ : ℝ := t ^ ((2 : ℝ) / 3) * (h : ℝ)
  have ht23 : 1 ≤ t ^ ((2 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
  have hM₀1 : 1 ≤ M₀ := by dsimp [M₀]; nlinarith
  have hM₀_le_t : M₀ ≤ t := by
    dsimp [M₀]
    have hh_le : (h : ℝ) ≤ t ^ ((1 : ℝ) / 3) := by nlinarith [Real.two_le_pi, hsmall]
    calc t ^ ((2 : ℝ) / 3) * (h : ℝ) ≤ t ^ ((2 : ℝ) / 3) * t ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left hh_le (by positivity)
      _ = t := by rw [← Real.rpow_add ht0]; norm_num
  have hlogM₀ : 1 + Real.log M₀ ≤ 1 + Real.log t := by linarith [Real.log_le_log (by linarith) hM₀_le_t]
  have h1lt_ge1 : 1 ≤ 1 + Real.log t := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ t)]
  let ge : ℝ → ℂ := fun m =>
    (((c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h : ℝ) : ℂ) /
      (Real.sqrt (m * (m + (h : ℝ))) : ℂ)) *
      (((((m + (h : ℝ)) / m : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) * V0 1 t (m * (m + (h : ℝ))))
  let gs : ℝ → ℂ := fun m =>
    (((c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h : ℝ) : ℂ) / (m : ℂ)) *
      (Complex.exp (((t * (h : ℝ) / m : ℝ) : ℂ) * Complex.I) * V0 1 t (m * m))
  have hge_int : IntegrableOn ge (Set.Ici (1 : ℝ)) volume := integrableOn_mainExact_Ici ht0
  have hgs_int : IntegrableOn gs (Set.Ici (1 : ℝ)) volume := integrableOn_mainSimp_Ici ht0
  have hsplit : offDiagMainTerm c2 c1 c0 t h = (∫ m in (1 : ℝ)..M₀, ge m) + ∫ m in Set.Ioi M₀, ge m :=
    setIntegral_Ici_split_at hM₀1 hge_int
  have hpiece1 : ‖∫ m in (1 : ℝ)..M₀, ge m‖ ≤ 25 * (|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log t) ^ 2 * t ^ (-(1 / 3 : ℝ)) := by
    let tr : ℕ → ℝ → ℂ := fun r m =>
      (((Real.log m) ^ r / Real.sqrt (m * (m + (h : ℝ))) : ℝ) : ℂ) *
        (((((m + (h : ℝ)) / m : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) * V0 1 t (m * (m + (h : ℝ))))
    have htr_int : ∀ r : ℕ, r ≤ 2 → IntervalIntegrable (tr r) volume 1 M₀ := fun r hr => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hM₀1]
      have h0 := (integrableOn_mainExact_Ici (c2 := fun _ => if r = 2 then 1 else 0)
        (c1 := fun _ => if r = 1 then 1 else 0) (c0 := fun _ => if r = 0 then 1 else 0) ht0 (h := h)).mono_set
        (fun m (hm : m ∈ Set.Ioc (1 : ℝ) M₀) => le_of_lt hm.1)
      refine h0.congr_fun (fun m _ => ?_) measurableSet_Ioc
      interval_cases r <;> simp [tr]
    have hlin : (∫ m in (1 : ℝ)..M₀, ge m) =
        (c2 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 2 m) + (c1 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 1 m) +
        (c0 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 0 m) := by
      have hpt : ∀ m ∈ Set.uIcc (1 : ℝ) M₀, ge m = (c2 h : ℂ) * tr 2 m + (c1 h : ℂ) * tr 1 m + (c0 h : ℂ) * tr 0 m := by
        intro m _; dsimp [ge, tr]; push_cast; ring
      rw [intervalIntegral.integral_congr hpt,
        intervalIntegral.integral_add (((htr_int 2 (by norm_num)).const_mul _).add ((htr_int 1 (by norm_num)).const_mul _)) ((htr_int 0 (by norm_num)).const_mul _),
        intervalIntegral.integral_add ((htr_int 2 (by norm_num)).const_mul _) ((htr_int 1 (by norm_num)).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hlin]
    have hbd_r : ∀ r : ℕ, r ≤ 2 → ‖∫ m in (1 : ℝ)..M₀, tr r m‖ ≤ 25 * (1 + Real.log t) ^ 2 * t ^ (-(1 / 3 : ℝ)) := fun r hr =>
      (norm_ibp_exact_Icc_le hr ht hh).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [Real.log_nonneg hM₀1]) hlogM₀ 2) (by norm_num)) (by positivity))
    have htri1 := norm_add_le ((c2 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 2 m) + (c1 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 1 m))
      ((c0 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 0 m))
    have htri2 := norm_add_le ((c2 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 2 m)) ((c1 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 1 m))
    have hcomb : ‖(c2 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 2 m) + (c1 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 1 m) +
        (c0 h : ℂ) * (∫ m in (1 : ℝ)..M₀, tr 0 m)‖ ≤
        |c2 h| * ‖∫ m in (1 : ℝ)..M₀, tr 2 m‖ + |c1 h| * ‖∫ m in (1 : ℝ)..M₀, tr 1 m‖ +
        |c0 h| * ‖∫ m in (1 : ℝ)..M₀, tr 0 m‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri1
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at htri2
      exact htri1.trans (add_le_add htri2 le_rfl)
    have hm2 := mul_le_mul_of_nonneg_left (hbd_r 2 (by norm_num)) (abs_nonneg (c2 h))
    have hm1 := mul_le_mul_of_nonneg_left (hbd_r 1 (by norm_num)) (abs_nonneg (c1 h))
    have hm0 := mul_le_mul_of_nonneg_left (hbd_r 0 (by norm_num)) (abs_nonneg (c0 h))
    linarith only [hcomb, hm2, hm1, hm0,
      show |c2 h| * (25 * (1 + Real.log t) ^ 2 * t ^ (-(1 / 3 : ℝ))) +
        |c1 h| * (25 * (1 + Real.log t) ^ 2 * t ^ (-(1 / 3 : ℝ))) +
        |c0 h| * (25 * (1 + Real.log t) ^ 2 * t ^ (-(1 / 3 : ℝ))) =
        25 * (|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log t) ^ 2 * t ^ (-(1 / 3 : ℝ)) by ring]
  have htel_Ioi : ‖(∫ m in Set.Ioi M₀, ge m) - ∫ m in Set.Ioi M₀, gs m‖ ≤
      15 * (|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log t) ^ 2 * t ^ (-(1 / 3 : ℝ)) := by
    have hge_M : IntegrableOn ge (Set.Ioi M₀) volume := hge_int.mono_set (Set.Ioi_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hM₀1))
    have hgs_M : IntegrableOn gs (Set.Ioi M₀) volume := hgs_int.mono_set (Set.Ioi_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hM₀1))
    rw [← MeasureTheory.integral_sub hge_M hgs_M]
    obtain ⟨hint2, hval2⟩ := integrableOn_log_div_sq (r := 2) (by norm_num) hM₀1
    obtain ⟨hint3, hval3⟩ := integrableOn_log_div_cube (r := 2) (by norm_num) hM₀1
    set S : ℝ := |c2 h| + |c1 h| + |c0 h|
    have hdom_int : IntegrableOn (fun m : ℝ =>
        (2 * S * (h : ℝ)) * ((1 + Real.log m) ^ 2 / m ^ 2) + (S * t * (h : ℝ) ^ 2) * ((1 + Real.log m) ^ 2 / m ^ 3))
        (Set.Ioi M₀) volume :=
      (hint2.const_mul _).add (hint3.const_mul _)
    have hpt_diff : ∀ m ∈ Set.Ioi M₀, ‖ge m - gs m‖ ≤
        (2 * S * (h : ℝ)) * ((1 + Real.log m) ^ 2 / m ^ 2) + (S * t * (h : ℝ) ^ 2) * ((1 + Real.log m) ^ 2 / m ^ 3) := by
      intro m hm
      have hm1 : 1 ≤ m := le_trans hM₀1 (le_of_lt hm)
      have hm0 : 0 < m := by linarith
      have hmh0 : 0 < m + (h : ℝ) := by linarith
      have hlm : 0 ≤ Real.log m := Real.log_nonneg hm1
      set P : ℝ := c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h
      have hP_le : |P| ≤ S * (1 + Real.log m) ^ 2 := by
        dsimp only [P, S]
        have ht1 := abs_add_le (c2 h * (Real.log m) ^ 2 + c1 h * Real.log m) (c0 h)
        have ht2 := abs_add_le (c2 h * (Real.log m) ^ 2) (c1 h * Real.log m)
        have ha : |c2 h * (Real.log m) ^ 2| ≤ |c2 h| * (1 + Real.log m) ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.log m))]; exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
        have hb : |c1 h * Real.log m| ≤ |c1 h| * (1 + Real.log m) ^ 2 := by
          rw [abs_mul, abs_of_nonneg hlm]; exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
        have hc : |c0 h| ≤ |c0 h| * (1 + Real.log m) ^ 2 := le_mul_of_one_le_right (abs_nonneg _) (by nlinarith)
        linarith only [ht1, ht2, ha, hb, hc]
      set a1 : ℂ := (Real.sqrt (m * (m + (h : ℝ))) : ℂ)⁻¹
      set a2 : ℂ := (m : ℂ)⁻¹
      set b1 : ℂ := ((((m + (h : ℝ)) / m : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I))
      set b2 : ℂ := Complex.exp (((t * (h : ℝ) / m : ℝ) : ℂ) * Complex.I)
      set v1 : ℂ := V0 1 t (m * (m + (h : ℝ)))
      set v2 : ℂ := V0 1 t (m * m)
      have hdiff_eq : ge m - gs m =
          (P : ℂ) * ((a1 - a2) * (b1 * v1) + a2 * ((b1 - b2) * v1) + a2 * (b2 * (v1 - v2))) := by
        dsimp only [ge, gs, P, a1, a2, b1, b2, v1, v2]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hb1_norm : ‖b1‖ = 1 := by
        dsimp only [b1]
        have hpos_r : 0 < (m + (h : ℝ)) / m := div_pos hmh0 hm0
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos_r.ne'), ← Complex.ofReal_log hpos_r.le,
          show ((Real.log ((m + (h : ℝ)) / m) : ℝ) : ℂ) * ((t : ℂ) * Complex.I) =
            ((t * Real.log ((m + (h : ℝ)) / m) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hb2_norm : ‖b2‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      have hv1_norm : ‖v1‖ ≤ 1 := by
        dsimp only [v1]
        rw [V0_one_eq_hbGaussCDF ht0 (mul_pos hm0 hmh0), Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hbGaussCDF_bounds _).1]
        exact (hbGaussCDF_bounds _).2
      have ha2_norm : ‖a2‖ = 1 / m := by
        dsimp only [a2]; rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm0, one_div]
      have ha_diff : ‖a1 - a2‖ ≤ (h : ℝ) / m ^ 2 := by
        dsimp only [a1, a2]
        have hcast : (Real.sqrt (m * (m + (h : ℝ))) : ℂ)⁻¹ - (m : ℂ)⁻¹ =
            (((Real.sqrt (m * (m + (h : ℝ))))⁻¹ - m⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_eq_abs]
        have hmh_prod : 0 ≤ m * (m + (h : ℝ)) := mul_nonneg hm0.le hmh0.le
        have hsq_ge : m ≤ Real.sqrt (m * (m + (h : ℝ))) := by
          rw [Real.le_sqrt hm0.le hmh_prod]; nlinarith only [hm0, hh0]
        have hsq_pos : 0 < Real.sqrt (m * (m + (h : ℝ))) := Real.sqrt_pos.mpr (mul_pos hm0 hmh0)
        have hle0 : (Real.sqrt (m * (m + (h : ℝ))))⁻¹ - m⁻¹ ≤ 0 := sub_nonpos.mpr (inv_anti₀ hm0 hsq_ge)
        rw [abs_of_nonpos hle0, neg_sub]
        have hsq_sub : Real.sqrt (m * (m + (h : ℝ))) - m ≤ (h : ℝ) := by
          have hsq2 : Real.sqrt (m * (m + (h : ℝ))) ^ 2 = m * (m + (h : ℝ)) := Real.sq_sqrt hmh_prod
          have hnn := sq_nonneg (Real.sqrt (m * (m + (h : ℝ))) - m)
          nlinarith only [hnn, hsq_ge, hsq2, hh0, hm0]
        have hrew : m⁻¹ - (Real.sqrt (m * (m + (h : ℝ))))⁻¹ =
            (Real.sqrt (m * (m + (h : ℝ))) - m) / (m * Real.sqrt (m * (m + (h : ℝ)))) := by
          field_simp [hm0.ne', hsq_pos.ne']
        rw [hrew]
        have hden : m ^ 2 ≤ m * Real.sqrt (m * (m + (h : ℝ))) := by nlinarith only [hsq_ge, hm0]
        exact div_le_div₀ hh0.le hsq_sub (pow_pos hm0 2) hden
      have hb_diff : ‖b1 - b2‖ ≤ t * ((h : ℝ) / m) ^ 2 := norm_ratio_cpow_I_sub_exp_le hm0 hh0.le ht0.le
      have hv_diff : ‖v1 - v2‖ ≤ (h : ℝ) / m := by
        dsimp only [v1, v2]
        rw [V0_one_eq_hbGaussCDF ht0 (mul_pos hm0 hmh0), V0_one_eq_hbGaussCDF ht0 (mul_pos hm0 hm0),
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        refine (hbGaussCDF_lipschitz _ _).trans ?_
        have hlog_sub : Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * (m + (h : ℝ))))) -
            Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * m))) = -Real.log (1 + (h : ℝ) / m) := by
          have hrew : (t ^ 2 / (4 * Real.pi ^ 2 * (m * (m + (h : ℝ))))) /
              (t ^ 2 / (4 * Real.pi ^ 2 * (m * m))) = (1 + (h : ℝ) / m)⁻¹ := by
            field_simp [Real.pi_ne_zero, ht0.ne', hm0.ne', hmh0.ne']
          rw [← Real.log_div (by positivity) (by positivity), hrew, Real.log_inv]
        rw [hlog_sub, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith [div_pos hh0 hm0]))]
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (h : ℝ) / m)
        linarith
      have htri1 := norm_add_le ((a1 - a2) * (b1 * v1) + a2 * ((b1 - b2) * v1)) (a2 * (b2 * (v1 - v2)))
      have htri2 := norm_add_le ((a1 - a2) * (b1 * v1)) (a2 * ((b1 - b2) * v1))
      have ht1 : ‖(a1 - a2) * (b1 * v1)‖ ≤ (h : ℝ) / m ^ 2 := by
        rw [norm_mul, norm_mul, hb1_norm, one_mul]
        exact (mul_le_mul ha_diff hv1_norm (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      have ht2 : ‖a2 * ((b1 - b2) * v1)‖ ≤ t * (h : ℝ) ^ 2 / m ^ 3 := by
        rw [norm_mul, norm_mul, ha2_norm]
        have hbv : ‖b1 - b2‖ * ‖v1‖ ≤ t * ((h : ℝ) / m) ^ 2 :=
          (mul_le_mul hb_diff hv1_norm (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
        calc (1 / m) * (‖b1 - b2‖ * ‖v1‖) ≤ (1 / m) * (t * ((h : ℝ) / m) ^ 2) :=
              mul_le_mul_of_nonneg_left hbv (by positivity)
          _ = t * (h : ℝ) ^ 2 / m ^ 3 := by ring
      have ht3 : ‖a2 * (b2 * (v1 - v2))‖ ≤ (h : ℝ) / m ^ 2 := by
        rw [norm_mul, norm_mul, ha2_norm, hb2_norm, one_mul]
        calc (1 / m) * ‖v1 - v2‖ ≤ (1 / m) * ((h : ℝ) / m) := mul_le_mul_of_nonneg_left hv_diff (by positivity)
          _ = (h : ℝ) / m ^ 2 := by ring
      have hsum_norm : ‖(a1 - a2) * (b1 * v1) + a2 * ((b1 - b2) * v1) + a2 * (b2 * (v1 - v2))‖ ≤
          2 * (h : ℝ) / m ^ 2 + t * (h : ℝ) ^ 2 / m ^ 3 := by
        have h2eq : (h : ℝ) / m ^ 2 + (h : ℝ) / m ^ 2 = 2 * (h : ℝ) / m ^ 2 := by ring
        linarith only [htri1, htri2, ht1, ht2, ht3, h2eq]
      calc |P| * ‖_‖ ≤ (S * (1 + Real.log m) ^ 2) * (2 * (h : ℝ) / m ^ 2 + t * (h : ℝ) ^ 2 / m ^ 3) :=
            mul_le_mul hP_le hsum_norm (norm_nonneg _) (by positivity)
        _ = (2 * S * (h : ℝ)) * ((1 + Real.log m) ^ 2 / m ^ 2) +
            (S * t * (h : ℝ) ^ 2) * ((1 + Real.log m) ^ 2 / m ^ 3) := by ring
    have hM₀_r1 : (h : ℝ) / M₀ ≤ t ^ (-(1 / 3 : ℝ)) := by
      dsimp [M₀]
      have hrew : (h : ℝ) / (t ^ ((2 : ℝ) / 3) * (h : ℝ)) = t ^ (-(2 / 3 : ℝ)) := by
        rw [Real.rpow_neg ht0.le]; field_simp [hh0.ne', (Real.rpow_pos_of_pos ht0 _).ne']
      rw [hrew]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hM₀_r2 : t * (h : ℝ) ^ 2 / M₀ ^ 2 = t ^ (-(1 / 3 : ℝ)) := by
      dsimp [M₀]
      have hpow : t / (t ^ ((2 : ℝ) / 3)) ^ 2 = t ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht0.le,
          show t / t ^ (((2 : ℝ) / 3) * (2 : ℕ)) = t ^ (1 : ℝ) / t ^ ((4 : ℝ) / 3) by
            rw [Real.rpow_one]; norm_num,
          ← Real.rpow_sub ht0]; congr 1; norm_num
      rw [← hpow]; field_simp [hh0.ne', (Real.rpow_pos_of_pos ht0 _).ne']
    have hlogM_sq : (1 + Real.log M₀) ^ 2 ≤ (1 + Real.log t) ^ 2 :=
      pow_le_pow_left₀ (by linarith [Real.log_nonneg hM₀1]) hlogM₀ 2
    calc ‖∫ m in Set.Ioi M₀, (ge m - gs m)‖
        ≤ ∫ m in Set.Ioi M₀, ‖ge m - gs m‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ m in Set.Ioi M₀, ((2 * S * (h : ℝ)) * ((1 + Real.log m) ^ 2 / m ^ 2) +
            (S * t * (h : ℝ) ^ 2) * ((1 + Real.log m) ^ 2 / m ^ 3)) :=
          MeasureTheory.setIntegral_mono_on (hge_M.sub hgs_M).norm hdom_int measurableSet_Ioi hpt_diff
      _ = (2 * S * (h : ℝ)) * (∫ m in Set.Ioi M₀, (1 + Real.log m) ^ 2 / m ^ 2) +
            (S * t * (h : ℝ) ^ 2) * (∫ m in Set.Ioi M₀, (1 + Real.log m) ^ 2 / m ^ 3) := by
          rw [MeasureTheory.integral_add (hint2.const_mul _) (hint3.const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      _ ≤ (2 * S * (h : ℝ)) * (5 * (1 + Real.log M₀) ^ 2 / M₀) +
            (S * t * (h : ℝ) ^ 2) * (5 * (1 + Real.log M₀) ^ 2 / M₀ ^ 2) := add_le_add
          (mul_le_mul_of_nonneg_left hval2 (by positivity))
          (mul_le_mul_of_nonneg_left hval3 (by positivity))
      _ = 10 * S * (1 + Real.log M₀) ^ 2 * ((h : ℝ) / M₀) +
            5 * S * (1 + Real.log M₀) ^ 2 * (t * (h : ℝ) ^ 2 / M₀ ^ 2) := by ring
      _ ≤ 10 * S * (1 + Real.log t) ^ 2 * t ^ (-(1 / 3 : ℝ)) +
            5 * S * (1 + Real.log t) ^ 2 * t ^ (-(1 / 3 : ℝ)) := by
          rw [hM₀_r2]
          exact add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left hlogM_sq (by positivity)) hM₀_r1 (by positivity) (by positivity))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogM_sq (by positivity)) (by positivity))
      _ = 15 * S * (1 + Real.log t) ^ 2 * t ^ (-(1 / 3 : ℝ)) := by ring
  have hpiece3 := norm_mainSimp_Ioi_sub_poly_le c2 c1 c0 ht hh hsmall
  dsimp only at hpiece3
  change ‖(∫ m in Set.Ioi M₀, gs m) -
      (mainTermCoeff2 c2 h * (Real.log t : ℂ) ^ 2 + mainTermCoeff1 c2 c1 h * (Real.log t : ℂ) + mainTermCoeff0 c2 c1 c0 h)‖ ≤ _ at hpiece3
  have h1_le_L2 : (1 + Real.log t) ^ 2 ≤ (1 + Real.log t) ^ 4 := pow_le_pow_right₀ h1lt_ge1 (by norm_num)
  have hrew : offDiagMainTerm c2 c1 c0 t h -
      (mainTermCoeff2 c2 h * (Real.log t : ℂ) ^ 2 + mainTermCoeff1 c2 c1 h * (Real.log t : ℂ) + mainTermCoeff0 c2 c1 c0 h) =
      (∫ m in (1 : ℝ)..M₀, ge m) + ((∫ m in Set.Ioi M₀, ge m) - ∫ m in Set.Ioi M₀, gs m) +
      ((∫ m in Set.Ioi M₀, gs m) -
        (mainTermCoeff2 c2 h * (Real.log t : ℂ) ^ 2 + mainTermCoeff1 c2 c1 h * (Real.log t : ℂ) + mainTermCoeff0 c2 c1 c0 h)) := by
    rw [hsplit]; ring
  rw [hrew]
  have htri1 := norm_add_le ((∫ m in (1 : ℝ)..M₀, ge m) + ((∫ m in Set.Ioi M₀, ge m) - ∫ m in Set.Ioi M₀, gs m))
    ((∫ m in Set.Ioi M₀, gs m) -
      (mainTermCoeff2 c2 h * (Real.log t : ℂ) ^ 2 + mainTermCoeff1 c2 c1 h * (Real.log t : ℂ) + mainTermCoeff0 c2 c1 c0 h))
  have htri2 := norm_add_le (∫ m in (1 : ℝ)..M₀, ge m) ((∫ m in Set.Ioi M₀, ge m) - ∫ m in Set.Ioi M₀, gs m)
  have h1' : ‖∫ m in (1 : ℝ)..M₀, ge m‖ ≤ 25 * (|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log t) ^ 4 * t ^ (-(1 / 3 : ℝ)) :=
    hpiece1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le_L2 (by positivity)) (by positivity))
  have h2' : ‖(∫ m in Set.Ioi M₀, ge m) - ∫ m in Set.Ioi M₀, gs m‖ ≤
      15 * (|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log t) ^ 4 * t ^ (-(1 / 3 : ℝ)) :=
    htel_Ioi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le_L2 (by positivity)) (by positivity))
  have hnn : 0 ≤ (|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log t) ^ 4 * t ^ (-(1 / 3 : ℝ)) := by positivity
  linarith only [htri1, htri2, h1', h2', hpiece3, hnn]

/-! ### Section 3: Continuity in `t`, pointwise-in-`t`, and Gaussian-window main-term assembly -/

lemma continuousOn_offDiagMainTerm (c2 c1 c0 : ℕ → ℝ) (h : ℕ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => offDiagMainTerm c2 c1 c0 t h) (Set.Icc a b) := by
  let B : ℝ := (|c2 h| + |c1 h| + |c0 h|) * (2 * Real.exp (1 / 2) * (max b a / (2 * Real.pi)))
  obtain ⟨hint_sq, _⟩ := integrableOn_log_div_sq (r := 2) (by norm_num) (a := 1) le_rfl
  have hdom : IntegrableOn (fun m : ℝ => B * ((1 + Real.log m) ^ 2 / m ^ 2)) (Set.Ici (1 : ℝ)) volume :=
    IntegrableOn.congr_set_ae (hint_sq.const_mul B) MeasureTheory.Ioi_ae_eq_Ici.symm
  unfold offDiagMainTerm
  refine MeasureTheory.continuousOn_of_dominated (bound := fun m : ℝ => B * ((1 + Real.log m) ^ 2 / m ^ 2)) ?_ ?_ hdom ?_
  · intro t ht
    exact (integrableOn_mainExact_Ici (lt_of_lt_of_le ha ht.1)).aestronglyMeasurable
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    refine (ae_restrict_mem measurableSet_Ici).mono fun m hm => ?_
    have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
    have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
    have hmh0 : 0 < m + (h : ℝ) := by linarith
    have hlm : 0 ≤ Real.log m := Real.log_nonneg hm
    have hpos_r : 0 < (m + (h : ℝ)) / m := div_pos hmh0 hm0
    have hcpow : ((((m + (h : ℝ)) / m : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) =
        Complex.exp (((t * Real.log ((m + (h : ℝ)) / m) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos_r.ne'), ← Complex.ofReal_log hpos_r.le]
      congr 1; push_cast; ring
    rw [hcpow, V0_one_eq_hbGaussCDF ht0 (mul_pos hm0 hmh0), norm_mul, norm_mul, norm_div,
      Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr (mul_pos hm0 hmh0)), Complex.norm_exp_ofReal_mul_I, one_mul,
      abs_of_nonneg (hbGaussCDF_bounds _).1]
    have hpoly_le : |c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h| ≤
        (|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log m) ^ 2 := by
      have ht1 := abs_add_le (c2 h * (Real.log m) ^ 2 + c1 h * Real.log m) (c0 h)
      have ht2 := abs_add_le (c2 h * (Real.log m) ^ 2) (c1 h * Real.log m)
      have ha' : |c2 h * (Real.log m) ^ 2| ≤ |c2 h| * (1 + Real.log m) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.log m))]; exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
      have hb' : |c1 h * Real.log m| ≤ |c1 h| * (1 + Real.log m) ^ 2 := by
        rw [abs_mul, abs_of_nonneg hlm]; exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
      have hc' : |c0 h| ≤ |c0 h| * (1 + Real.log m) ^ 2 := le_mul_of_one_le_right (abs_nonneg _) (by nlinarith)
      linarith only [ht1, ht2, ha', hb', hc']
    have hsqrt_ge : m ≤ Real.sqrt (m * (m + (h : ℝ))) := by rw [Real.le_sqrt hm0.le (by positivity)]; nlinarith
    have htb : t ≤ max b a := le_trans ht.2 (le_max_left b a)
    have hmax_pos : 0 < max b a := lt_of_lt_of_le ha (le_max_right b a)
    have h4pi : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
    have hcdf_le : hbGaussCDF (Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * (m + (h : ℝ)))))) ≤
        2 * Real.exp (1 / 2) * (max b a / (2 * Real.pi) / m) := by
      have hmono : hbGaussCDF (Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * (m + (h : ℝ)))))) ≤
          hbGaussCDF (2 * Real.log (max b a / (2 * Real.pi) / m)) := by
        apply hbGaussCDF_mono
        have hlog2 : Real.log ((max b a) ^ 2 / (4 * Real.pi ^ 2 * (m * m))) = 2 * Real.log (max b a / (2 * Real.pi) / m) := by
          have hrew : (max b a) ^ 2 / (4 * Real.pi ^ 2 * (m * m)) = (max b a / (2 * Real.pi) / m) ^ 2 := by
            field_simp [Real.pi_ne_zero, hm0.ne']; ring
          rw [hrew, Real.log_pow]; push_cast; ring
        rw [← hlog2]
        exact Real.log_le_log (by positivity)
          (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ ht0.le htb 2) (by positivity)
            (mul_le_mul_of_nonneg_left (by nlinarith only [hm0, hh0]) h4pi.le))
      exact hmono.trans (hbGaussCDF_two_log_div_le (by positivity) hm0)
    calc _ ≤ ((|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log m) ^ 2 / m) * (2 * Real.exp (1 / 2) * (max b a / (2 * Real.pi) / m)) :=
          mul_le_mul (div_le_div₀ (by positivity) hpoly_le hm0 hsqrt_ge) hcdf_le (hbGaussCDF_bounds _).1 (by positivity)
      _ = B * ((1 + Real.log m) ^ 2 / m ^ 2) := by dsimp [B]; ring
  · refine (ae_restrict_mem measurableSet_Ici).mono fun m hm => ?_
    have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
    have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
    have hmh0 : 0 < m + (h : ℝ) := by linarith
    have hpos_r : 0 < (m + (h : ℝ)) / m := div_pos hmh0 hm0
    have hcdf : Continuous hbGaussCDF := continuous_iff_continuousAt.mpr fun L => (hasDerivAt_hbGaussCDF L).continuousAt
    have harg : ContinuousOn (fun t : ℝ => Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * (m + (h : ℝ)))))) (Set.Icc a b) :=
      Real.continuousOn_log.comp ((continuousOn_id.pow 2).div_const _) fun t ht =>
        (div_pos (sq_pos_of_pos (lt_of_lt_of_le ha ht.1)) (by positivity)).ne'
    have hcont : ContinuousOn (fun t : ℝ =>
        (((c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h : ℝ) : ℂ) / (Real.sqrt (m * (m + (h : ℝ))) : ℂ)) *
          (Complex.exp (((t * Real.log ((m + (h : ℝ)) / m) : ℝ) : ℂ) * Complex.I) *
            (hbGaussCDF (Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * (m + (h : ℝ)))))) : ℂ))) (Set.Icc a b) :=
      continuousOn_const.mul
        ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)).continuousOn.mul
          (Complex.continuous_ofReal.comp_continuousOn (hcdf.comp_continuousOn harg)))
    refine hcont.congr fun t ht => ?_
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have hcpow : ((((m + (h : ℝ)) / m : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) =
        Complex.exp (((t * Real.log ((m + (h : ℝ)) / m) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos_r.ne'), ← Complex.ofReal_log hpos_r.le]
      congr 1; push_cast; ring
    rw [hcpow, V0_one_eq_hbGaussCDF ht0 (mul_pos hm0 hmh0)]

lemma continuousOn_offDiagMainSimpTerm (c2 c1 c0 : ℕ → ℝ) (h : ℕ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => offDiagMainSimpTerm c2 c1 c0 t h) (Set.Icc a b) := by
  let B : ℝ := (|c2 h| + |c1 h| + |c0 h|) * (2 * Real.exp (1 / 2) * (max b a / (2 * Real.pi)))
  obtain ⟨hint_sq, _⟩ := integrableOn_log_div_sq (r := 2) (by norm_num) (a := 1) le_rfl
  have hdom : IntegrableOn (fun m : ℝ => B * ((1 + Real.log m) ^ 2 / m ^ 2)) (Set.Ici (1 : ℝ)) volume :=
    IntegrableOn.congr_set_ae (hint_sq.const_mul B) MeasureTheory.Ioi_ae_eq_Ici.symm
  unfold offDiagMainSimpTerm
  refine MeasureTheory.continuousOn_of_dominated (bound := fun m : ℝ => B * ((1 + Real.log m) ^ 2 / m ^ 2)) ?_ ?_ hdom ?_
  · intro t ht
    exact (integrableOn_mainSimp_Ici (lt_of_lt_of_le ha ht.1)).aestronglyMeasurable
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    refine (ae_restrict_mem measurableSet_Ici).mono fun m hm => ?_
    have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
    have hlm : 0 ≤ Real.log m := Real.log_nonneg hm
    rw [V0_one_eq_hbGaussCDF ht0 (mul_pos hm0 hm0), norm_mul, norm_mul, norm_div,
      Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hm0, Complex.norm_exp_ofReal_mul_I, one_mul, abs_of_nonneg (hbGaussCDF_bounds _).1]
    have hpoly_le : |c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h| ≤
        (|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log m) ^ 2 := by
      have ht1 := abs_add_le (c2 h * (Real.log m) ^ 2 + c1 h * Real.log m) (c0 h)
      have ht2 := abs_add_le (c2 h * (Real.log m) ^ 2) (c1 h * Real.log m)
      have ha' : |c2 h * (Real.log m) ^ 2| ≤ |c2 h| * (1 + Real.log m) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.log m))]; exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
      have hb' : |c1 h * Real.log m| ≤ |c1 h| * (1 + Real.log m) ^ 2 := by
        rw [abs_mul, abs_of_nonneg hlm]; exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
      have hc' : |c0 h| ≤ |c0 h| * (1 + Real.log m) ^ 2 := le_mul_of_one_le_right (abs_nonneg _) (by nlinarith)
      linarith only [ht1, ht2, ha', hb', hc']
    have htb : t ≤ max b a := le_trans ht.2 (le_max_left b a)
    have hmax_pos : 0 < max b a := lt_of_lt_of_le ha (le_max_right b a)
    have hcdf_le : hbGaussCDF (Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * m)))) ≤
        2 * Real.exp (1 / 2) * (max b a / (2 * Real.pi) / m) := by
      have hmono : hbGaussCDF (Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * m)))) ≤
          hbGaussCDF (2 * Real.log (max b a / (2 * Real.pi) / m)) := by
        apply hbGaussCDF_mono
        have hlog2 : Real.log ((max b a) ^ 2 / (4 * Real.pi ^ 2 * (m * m))) = 2 * Real.log (max b a / (2 * Real.pi) / m) := by
          have hrew : (max b a) ^ 2 / (4 * Real.pi ^ 2 * (m * m)) = (max b a / (2 * Real.pi) / m) ^ 2 := by
            field_simp [Real.pi_ne_zero, hm0.ne']; ring
          rw [hrew, Real.log_pow]; push_cast; ring
        rw [← hlog2]
        exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht0.le htb 2) (by positivity))
      exact hmono.trans (hbGaussCDF_two_log_div_le (by positivity) hm0)
    calc _ ≤ ((|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log m) ^ 2 / m) * (2 * Real.exp (1 / 2) * (max b a / (2 * Real.pi) / m)) :=
          mul_le_mul (div_le_div_of_nonneg_right hpoly_le hm0.le) hcdf_le (hbGaussCDF_bounds _).1 (by positivity)
      _ = B * ((1 + Real.log m) ^ 2 / m ^ 2) := by dsimp [B]; ring
  · refine (ae_restrict_mem measurableSet_Ici).mono fun m hm => ?_
    have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
    have hcdf : Continuous hbGaussCDF := continuous_iff_continuousAt.mpr fun L => (hasDerivAt_hbGaussCDF L).continuousAt
    have harg : ContinuousOn (fun t : ℝ => Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * m)))) (Set.Icc a b) :=
      Real.continuousOn_log.comp ((continuousOn_id.pow 2).div_const _) fun t ht =>
        (div_pos (sq_pos_of_pos (lt_of_lt_of_le ha ht.1)) (by positivity)).ne'
    have hcont : ContinuousOn (fun t : ℝ =>
        (((c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h : ℝ) : ℂ) / (m : ℂ)) *
          (Complex.exp (((t * (h : ℝ) / m : ℝ) : ℂ) * Complex.I) *
            (hbGaussCDF (Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * m)))) : ℂ))) (Set.Icc a b) :=
      continuousOn_const.mul
        ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ((continuous_id.mul continuous_const).div_const m)).mul continuous_const)).continuousOn.mul
          (Complex.continuous_ofReal.comp_continuousOn (hcdf.comp_continuousOn harg)))
    refine hcont.congr fun t ht => ?_
    rw [V0_one_eq_hbGaussCDF (lt_of_lt_of_le ha ht.1) (mul_pos hm0 hm0)]

private lemma gaussWinMain_bounds {A B G t : ℝ} (hAB : A ≤ B) (hG : 0 < G) :
    0 ≤ gaussWinMain A B G t ∧ gaussWinMain A B G t ≤ 1 := by
  unfold gaussWinMain
  constructor
  · exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hAB fun _ _ => (Real.exp_pos _).le)
  · rw [intervalIntegral.integral_of_le hAB]
    have hint : Integrable (fun u : ℝ => Real.exp (-((t - u) / G) ^ 2)) volume := by
      have h0 := (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / G ^ 2)).comp_sub_right t
      have heq : (fun u : ℝ => Real.exp (-(1 / G ^ 2) * (u - t) ^ 2)) = fun u => Real.exp (-((t - u) / G) ^ 2) := by
        funext u; congr 1; field_simp [hG.ne']; ring
      rwa [heq] at h0
    have htot : (∫ u : ℝ, Real.exp (-((t - u) / G) ^ 2)) = Real.sqrt Real.pi * G := by
      have heq : (fun u : ℝ => Real.exp (-((t - u) / G) ^ 2)) = fun u => Real.exp (-(1 / G ^ 2) * (u - t) ^ 2) := by
        funext u; congr 1; field_simp [hG.ne']; ring
      rw [heq, MeasureTheory.integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(1 / G ^ 2) * y ^ 2)) t,
        integral_gaussian (1 / G ^ 2), show Real.pi / (1 / G ^ 2) = Real.pi * G ^ 2 by field_simp [hG.ne'],
        Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hG.le]
    have hle := MeasureTheory.setIntegral_le_integral (s := Set.Ioc A B) hint (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    rw [htot] at hle
    have hpos : 0 < Real.sqrt Real.pi * G := by positivity
    calc (1 / (Real.sqrt Real.pi * G)) * (∫ u in Set.Ioc A B, Real.exp (-((t - u) / G) ^ 2))
        ≤ (1 / (Real.sqrt Real.pi * G)) * (Real.sqrt Real.pi * G) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := one_div_mul_cancel hpos.ne'

private lemma continuous_gaussWinMain (A B G : ℝ) : Continuous (gaussWinMain A B G) := by
  unfold gaussWinMain
  refine continuous_const.mul ?_
  have hjoint : Continuous (fun p : ℝ × ℝ => Real.exp (-((p.1 - p.2) / G) ^ 2)) :=
    Real.continuous_exp.comp (((continuous_fst.sub continuous_snd).div_const G).pow 2).neg
  rw [continuous_iff_continuousAt]
  intro t₀
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (Eventually.of_forall fun t => (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun u _ => ?_)
    intervalIntegrable_const
    (Eventually.of_forall fun u _ =>
      (hjoint.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

/-- Shared engine for pointwise-in-`t` assembly on `t ∈ [T/8, 3*T]`. -/
private lemma mainTerm_pointwise_asymp_of {c2 c1 c0 : ℕ → ℝ} {K : ℝ} (hK : 0 < K)
    (hc : ∀ h : ℕ, 1 ≤ h →
      |c2 h| ≤ K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 ∧
      |c1 h| ≤ K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 ∧
      |c0 h| ≤ K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2)
    (Mterm : ℝ → ℕ → ℂ)
    (hM_bd : ∀ {t : ℝ}, 4 ≤ t → ∀ {h : ℕ}, 1 ≤ h → 2 * Real.pi * (h : ℝ) ≤ t ^ ((1 : ℝ) / 3) →
      ‖Mterm t h - (mainTermCoeff2 c2 h * (Real.log t : ℂ) ^ 2 +
        mainTermCoeff1 c2 c1 h * (Real.log t : ℂ) + mainTermCoeff0 c2 c1 c0 h)‖ ≤
        1500 * (|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log t) ^ 4 * t ^ (-(1 / 3 : ℝ)))
    (hM_cont : ∀ (h : ℕ) {a b : ℝ}, 0 < a → ContinuousOn (fun t : ℝ => Mterm t h) (Set.Icc a b))
    {α : ℝ} (hα_lo : (1 : ℝ) / 8 ≤ α) (hα_hi : α ≤ (5 : ℝ) / 24)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T → ∀ t ∈ Set.Icc (T / 8) (3 * T),
      let H : ℕ := ⌊T ^ α⌋₊
      |4 * (∑ h ∈ Finset.Icc 1 H, Mterm t h).re -
        (mainPolyCoeff2 c2 * (Real.log t) ^ 2 + mainPolyCoeff1 c2 c1 * Real.log t + mainPolyCoeff0 c2 c1 c0)| ≤
        C * T ^ (-(1 / 8 : ℝ) + ε) := by
  obtain ⟨_, _, _, htail_all⟩ := summable_and_tail_mainTermCoeff hK hc
  let η : ℝ := min (ε / 4) (1 / 4)
  have hη : 0 < η := by dsimp [η]; positivity
  have hη_le : η ≤ ε / 4 := min_le_left _ _
  have hη_half : η < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨Ct, hCt, htail⟩ := htail_all η hη hη_half
  obtain ⟨Cd, hCd, hd_bd⟩ := divisor_log_sq_le_rpow (η := η) hη
  let T₀ : ℝ := max 256 ((16 * Real.pi) ^ (8 : ℝ))
  have hT₀_ge256 : 256 ≤ T₀ := le_max_left _ _
  have hT₀_pos : 0 < T₀ := by linarith
  let H₀ : ℕ := ⌊T₀ ^ α⌋₊
  have hM_fin_bd : ∀ h ∈ Finset.Icc 1 H₀, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc ((1 : ℝ) / 2) (3 * T₀), ‖Mterm t h‖ ≤ B := by
    intro h _
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hM_cont h (a := 1 / 2) (b := 3 * T₀) (by norm_num))
    exact ⟨max B 0, le_max_right _ _, fun t ht => (hB t ht).trans (le_max_left _ _)⟩
  choose Bh hBh_nn hBh using hM_fin_bd
  let Bsum : ℝ := ∑ h ∈ Finset.Icc 1 H₀, if hh : h ∈ Finset.Icc 1 H₀ then Bh h hh else 0
  have hBsum_nn : 0 ≤ Bsum := Finset.sum_nonneg fun h hh => by simp [hh, hBh_nn h hh]
  let b2 : ℝ := mainPolyCoeff2 c2
  let b1 : ℝ := mainPolyCoeff1 c2 c1
  let b0 : ℝ := mainPolyCoeff0 c2 c1 c0
  let Bpoly : ℝ := (|b2| + |b1| + |b0|) * (1 + |Real.log (1 / 2)| + |Real.log (3 * T₀)|) ^ 2
  let C_small : ℝ := (4 * Bsum + Bpoly + 1) * T₀ ^ ((1 : ℝ) / 8)
  have hCsmall_pos : 0 < C_small := by dsimp [C_small, Bpoly]; positivity
  let Clog4 : ℝ := 2 ^ 4 * (1 + ((4 : ℕ) / η) ^ 4) * (3 : ℝ) ^ η
  let Clog2 : ℝ := 2 ^ 2 * (1 + ((2 : ℕ) / η) ^ 2) * (3 : ℝ) ^ η
  let C_big : ℝ := 4 * (3 * Ct * (2 : ℝ) ^ (1 - η) * Clog2 + 9000 * K * Cd * Clog4)
  have hCbig_pos : 0 < C_big := by dsimp [C_big, Clog4, Clog2]; positivity
  refine ⟨max C_small C_big, lt_of_lt_of_le hCsmall_pos (le_max_left _ _), ?_⟩
  intro T hT4 t ht H
  have hTpos : 0 < T := by linarith
  by_cases hT_le : T ≤ T₀
  · have ht_mem : t ∈ Set.Icc ((1 : ℝ) / 2) (3 * T₀) := ⟨by linarith [ht.1, hT4], by linarith [ht.2, hT_le]⟩
    have hH_le : H ≤ H₀ := Nat.floor_mono (Real.rpow_le_rpow hTpos.le hT_le (by linarith))
    have hsum_bd : |4 * (∑ h ∈ Finset.Icc 1 H, Mterm t h).re| ≤ 4 * Bsum := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc |(∑ h ∈ Finset.Icc 1 H, Mterm t h).re|
          ≤ ‖∑ h ∈ Finset.Icc 1 H, Mterm t h‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ h ∈ Finset.Icc 1 H, ‖Mterm t h‖ := norm_sum_le _ _
        _ ≤ ∑ h ∈ Finset.Icc 1 H, if hh : h ∈ Finset.Icc 1 H₀ then Bh h hh else 0 := by
            refine Finset.sum_le_sum fun h hh => ?_
            have hh0 : h ∈ Finset.Icc 1 H₀ := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, (Finset.mem_Icc.mp hh).2.trans hH_le⟩
            simp only [hh0, ↓reduceDIte]; exact hBh h hh0 t ht_mem
        _ ≤ Bsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hH_le)
            fun h hmem _ => by simp only [hmem, ↓reduceDIte]; exact hBh_nn h hmem
    have hpoly_bd : |b2 * (Real.log t) ^ 2 + b1 * Real.log t + b0| ≤ Bpoly := by
      have ht0 : 0 < t := by linarith [ht_mem.1]
      have hlog_abs : |Real.log t| ≤ |Real.log (1 / 2)| + |Real.log (3 * T₀)| := by
        rw [abs_le]; constructor
        · have := Real.log_le_log (by norm_num) ht_mem.1
          linarith [neg_abs_le (Real.log (1 / 2)), abs_nonneg (Real.log (3 * T₀))]
        · have := Real.log_le_log ht0 ht_mem.2
          linarith [le_abs_self (Real.log (3 * T₀)), abs_nonneg (Real.log (1 / 2))]
      set L0 : ℝ := 1 + |Real.log (1 / 2)| + |Real.log (3 * T₀)|
      have hL0_ge1 : 1 ≤ L0 := by dsimp [L0]; linarith [abs_nonneg (Real.log (1 / 2)), abs_nonneg (Real.log (3 * T₀))]
      have h1 : (Real.log t) ^ 2 ≤ L0 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by dsimp [L0]; linarith) 2
      have h2 : |Real.log t| ≤ L0 ^ 2 := by nlinarith [hlog_abs, hL0_ge1]
      have h3 : 1 ≤ L0 ^ 2 := by nlinarith
      have htri1 := abs_add_le (b2 * (Real.log t) ^ 2 + b1 * Real.log t) b0
      have htri2 := abs_add_le (b2 * (Real.log t) ^ 2) (b1 * Real.log t)
      have ha : |b2 * (Real.log t) ^ 2| ≤ |b2| * L0 ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.log t))]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      have hb : |b1 * Real.log t| ≤ |b1| * L0 ^ 2 := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have hc0 : |b0| ≤ |b0| * L0 ^ 2 := le_mul_of_one_le_right (abs_nonneg _) h3
      dsimp only [Bpoly]; linarith only [htri1, htri2, ha, hb, hc0]
    have hT_pow : 1 ≤ T₀ ^ ((1 : ℝ) / 8) * T ^ (-(1 / 8 : ℝ) + ε) := by
      have h1 : T ^ ((1 : ℝ) / 8) ≤ T₀ ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow hTpos.le hT_le (by norm_num)
      have h2 : 1 ≤ T ^ ε := Real.one_le_rpow (by linarith) hε.le
      have h3 : T ^ ((1 : ℝ) / 8) * T ^ (-(1 / 8 : ℝ) + ε) = T ^ ε := by
        rw [← Real.rpow_add hTpos]; congr 1; ring
      have h4 : T ^ ((1 : ℝ) / 8) * T ^ (-(1 / 8 : ℝ) + ε) ≤ T₀ ^ ((1 : ℝ) / 8) * T ^ (-(1 / 8 : ℝ) + ε) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      linarith
    have htri := abs_sub (4 * (∑ h ∈ Finset.Icc 1 H, Mterm t h).re) (b2 * (Real.log t) ^ 2 + b1 * Real.log t + b0)
    have hbd1 : |4 * (∑ h ∈ Finset.Icc 1 H, Mterm t h).re - (b2 * (Real.log t) ^ 2 + b1 * Real.log t + b0)| ≤
        4 * Bsum + Bpoly + 1 := by linarith only [htri, hsum_bd, hpoly_bd]
    calc |4 * (∑ h ∈ Finset.Icc 1 H, Mterm t h).re - (b2 * (Real.log t) ^ 2 + b1 * Real.log t + b0)|
        ≤ 4 * Bsum + Bpoly + 1 := hbd1
      _ ≤ (4 * Bsum + Bpoly + 1) * (T₀ ^ ((1 : ℝ) / 8) * T ^ (-(1 / 8 : ℝ) + ε)) :=
          le_mul_of_one_le_right (by dsimp [Bpoly]; positivity) hT_pow
      _ = C_small * T ^ (-(1 / 8 : ℝ) + ε) := by dsimp [C_small]; ring
      _ ≤ max C_small C_big * T ^ (-(1 / 8 : ℝ) + ε) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hT_big : T₀ ≤ T := le_of_not_ge hT_le
    have hT256 : 256 ≤ T := le_trans hT₀_ge256 hT_big
    have ht4 : 4 ≤ t := by linarith [ht.1]
    have ht0 : 0 < t := by linarith
    have hT_alpha_ge2 : 2 ≤ T ^ α := by
      have h1 : (2 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 8) := by
        rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      calc (2 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 8) := h1
        _ ≤ T ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by norm_num) hT256 (by norm_num)
        _ ≤ T ^ α := Real.rpow_le_rpow_of_exponent_le (by linarith) hα_lo
    have hH_ge1 : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr (by
      have h2 : 2 ≤ H := Nat.le_floor hT_alpha_ge2; omega)
    have hH_lo : T ^ α / 2 ≤ (H : ℝ) := by
      have hlt : T ^ α < (H : ℝ) + 1 := Nat.lt_floor_add_one (T ^ α)
      linarith
    have hH_hi : (H : ℝ) ≤ T ^ α := Nat.floor_le (by positivity)
    have hsmall_all : ∀ h ∈ Finset.Icc 1 H, 2 * Real.pi * (h : ℝ) ≤ t ^ ((1 : ℝ) / 3) := by
      intro h hh
      have hh_le : (h : ℝ) ≤ T ^ α := (by exact_mod_cast (Finset.mem_Icc.mp hh).2 : (h : ℝ) ≤ (H : ℝ)).trans hH_hi
      have hT_pi : 16 * Real.pi ≤ T ^ ((1 : ℝ) / 8) := by
        have h1 : (16 * Real.pi) ^ (8 : ℝ) ≤ T := le_trans (le_max_right _ _) hT_big
        calc 16 * Real.pi = ((16 * Real.pi) ^ (8 : ℝ)) ^ ((1 : ℝ) / 8) := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ T ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have hT_exp : 4 * Real.pi ≤ T ^ ((1 : ℝ) / 3 - α) := by
        calc 4 * Real.pi ≤ 16 * Real.pi := by linarith [Real.pi_pos]
          _ ≤ T ^ ((1 : ℝ) / 8) := hT_pi
          _ ≤ T ^ ((1 : ℝ) / 3 - α) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hT8 : (T / 8) ^ ((1 : ℝ) / 3) = T ^ ((1 : ℝ) / 3) / 2 := by
        rw [Real.div_rpow hTpos.le (by norm_num : (0 : ℝ) ≤ 8),
          show (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 by
            rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
      calc 2 * Real.pi * (h : ℝ) ≤ 2 * Real.pi * T ^ α := mul_le_mul_of_nonneg_left hh_le (by positivity)
        _ = (4 * Real.pi * T ^ α) / 2 := by ring
        _ ≤ (T ^ ((1 : ℝ) / 3 - α) * T ^ α) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hT_exp (by positivity)) (by norm_num)
        _ = T ^ ((1 : ℝ) / 3) / 2 := by rw [← Real.rpow_add hTpos, sub_add_cancel]
        _ = (T / 8) ^ ((1 : ℝ) / 3) := hT8.symm
        _ ≤ t ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) ht.1 (by norm_num)
    -- Rewrite the target difference via complex real parts
    set A2 : ℂ := ∑' h : ℕ, if h = 0 then (0 : ℂ) else mainTermCoeff2 c2 h
    set A1 : ℂ := ∑' h : ℕ, if h = 0 then (0 : ℂ) else mainTermCoeff1 c2 c1 h
    set A0 : ℂ := ∑' h : ℕ, if h = 0 then (0 : ℂ) else mainTermCoeff0 c2 c1 c0 h
    set S2 : ℂ := ∑ h ∈ Finset.Icc 1 H, mainTermCoeff2 c2 h
    set S1 : ℂ := ∑ h ∈ Finset.Icc 1 H, mainTermCoeff1 c2 c1 h
    set S0 : ℂ := ∑ h ∈ Finset.Icc 1 H, mainTermCoeff0 c2 c1 c0 h
    have hre_poly : b2 * (Real.log t) ^ 2 + b1 * Real.log t + b0 =
        4 * (A2 * (Real.log t : ℂ) ^ 2 + A1 * (Real.log t : ℂ) + A0).re := by
      dsimp only [b2, b1, b0, mainPolyCoeff2, mainPolyCoeff1, mainPolyCoeff0, A2, A1, A0]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        show ((Real.log t : ℂ) ^ 2) = (((Real.log t) ^ 2 : ℝ) : ℂ) by push_cast; rfl]
      ring
    rw [hre_poly, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), ← Complex.sub_re]
    have hcore : |((∑ h ∈ Finset.Icc 1 H, Mterm t h) - (A2 * (Real.log t : ℂ) ^ 2 + A1 * (Real.log t : ℂ) + A0)).re| ≤
        (3 * Ct * (2 : ℝ) ^ (1 - η) * Clog2 + 9000 * K * Cd * Clog4) * T ^ (-(1 / 8 : ℝ) + ε) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      have hdecomp : (∑ h ∈ Finset.Icc 1 H, Mterm t h) - (A2 * (Real.log t : ℂ) ^ 2 + A1 * (Real.log t : ℂ) + A0) =
          (∑ h ∈ Finset.Icc 1 H, (Mterm t h - (mainTermCoeff2 c2 h * (Real.log t : ℂ) ^ 2 +
            mainTermCoeff1 c2 c1 h * (Real.log t : ℂ) + mainTermCoeff0 c2 c1 c0 h))) +
          ((S2 - A2) * (Real.log t : ℂ) ^ 2 + (S1 - A1) * (Real.log t : ℂ) + (S0 - A0)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, S2, S1, S0]
        ring
      rw [hdecomp]
      -- Bound the finite sum of per-shift errors
      have hlogt_le : 1 + Real.log t ≤ 1 + Real.log (3 * T) := by linarith [Real.log_le_log ht0 ht.2]
      have h1lt_nn : 0 ≤ 1 + Real.log t := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ t)]
      have hlog4_bd : (1 + Real.log t) ^ 4 ≤ Clog4 * T ^ η := by
        have h1 := one_add_log_pow_le_rpow (x := 3 * T) (δ := η) (by linarith) hη 4
        rw [Real.mul_rpow (by norm_num) hTpos.le] at h1
        calc (1 + Real.log t) ^ 4 ≤ (1 + Real.log (3 * T)) ^ 4 := pow_le_pow_left₀ h1lt_nn hlogt_le 4
          _ ≤ 2 ^ 4 * (1 + ((4 : ℕ) / η) ^ 4) * ((3 : ℝ) ^ η * T ^ η) := h1
          _ = Clog4 * T ^ η := by dsimp [Clog4]; ring
      have hlog2_bd : (1 + Real.log t) ^ 2 ≤ Clog2 * T ^ η := by
        have h1 := one_add_log_pow_le_rpow (x := 3 * T) (δ := η) (by linarith) hη 2
        rw [Real.mul_rpow (by norm_num) hTpos.le] at h1
        calc (1 + Real.log t) ^ 2 ≤ (1 + Real.log (3 * T)) ^ 2 := pow_le_pow_left₀ h1lt_nn hlogt_le 2
          _ ≤ 2 ^ 2 * (1 + ((2 : ℕ) / η) ^ 2) * ((3 : ℝ) ^ η * T ^ η) := h1
          _ = Clog2 * T ^ η := by dsimp [Clog2]; ring
      have ht_m13 : t ^ (-(1 / 3 : ℝ)) ≤ 2 * T ^ (-(1 / 3 : ℝ)) := by
        have h1 : t ^ (-(1 / 3 : ℝ)) ≤ (T / 8) ^ (-(1 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) ht.1 (by norm_num)
        have h2 : (T / 8) ^ (-(1 / 3 : ℝ)) = 2 * T ^ (-(1 / 3 : ℝ)) := by
          rw [Real.div_rpow hTpos.le (by norm_num : (0 : ℝ) ≤ 8),
            show (8 : ℝ) ^ (-(1 / 3 : ℝ)) = (1 / 2 : ℝ) by
              rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
                show (3 : ℝ) * -(1 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]]
          ring
        linarith
      have hsum_err : ‖∑ h ∈ Finset.Icc 1 H, (Mterm t h - (mainTermCoeff2 c2 h * (Real.log t : ℂ) ^ 2 +
            mainTermCoeff1 c2 c1 h * (Real.log t : ℂ) + mainTermCoeff0 c2 c1 c0 h))‖ ≤
          9000 * K * Cd * Clog4 * T ^ (-(1 / 8 : ℝ) + ε) := by
        calc ‖∑ h ∈ Finset.Icc 1 H, _‖
            ≤ ∑ h ∈ Finset.Icc 1 H, ‖Mterm t h - (mainTermCoeff2 c2 h * (Real.log t : ℂ) ^ 2 +
                mainTermCoeff1 c2 c1 h * (Real.log t : ℂ) + mainTermCoeff0 c2 c1 c0 h)‖ := norm_sum_le _ _
          _ ≤ ∑ h ∈ Finset.Icc 1 H, (4500 * K * Cd * (T ^ α) ^ η) * (1 + Real.log t) ^ 4 * t ^ (-(1 / 3 : ℝ)) := by
              refine Finset.sum_le_sum fun h hh => ?_
              have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
              have hch := hc h hh1
              have hS_le : |c2 h| + |c1 h| + |c0 h| ≤ 3 * K * Cd * (T ^ α) ^ η := by
                have hd1 := hd_bd h hh1
                have hh_le_T : (h : ℝ) ≤ T ^ α := (by exact_mod_cast (Finset.mem_Icc.mp hh).2 : (h : ℝ) ≤ (H : ℝ)).trans hH_hi
                have hp_le : (h : ℝ) ^ η ≤ (T ^ α) ^ η := Real.rpow_le_rpow (Nat.cast_nonneg _) hh_le_T hη.le
                have h3 : |c2 h| + |c1 h| + |c0 h| ≤ 3 * K * ((h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) := by
                  linarith only [hch.1, hch.2.1, hch.2.2,
                    show K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 = K * ((h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2) by ring]
                calc |c2 h| + |c1 h| + |c0 h|
                    ≤ 3 * K * (Cd * (h : ℝ) ^ η) := h3.trans (mul_le_mul_of_nonneg_left hd1 (by positivity))
                  _ ≤ 3 * K * (Cd * (T ^ α) ^ η) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_le hCd.le) (by positivity)
                  _ = 3 * K * Cd * (T ^ α) ^ η := by ring
              have hstep_h : 1500 * (|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log t) ^ 4 * t ^ (-(1 / 3 : ℝ)) ≤
                  (4500 * K * Cd * (T ^ α) ^ η) * (1 + Real.log t) ^ 4 * t ^ (-(1 / 3 : ℝ)) := by
                have h1 := mul_le_mul_of_nonneg_left hS_le (by norm_num : (0 : ℝ) ≤ 1500)
                have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg h1lt_nn 4)
                have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht0.le (-(1 / 3 : ℝ)))
                exact h3.trans_eq (by ring)
              exact (hM_bd ht4 hh1 (hsmall_all h hh)).trans hstep_h
          _ = (H : ℝ) * ((4500 * K * Cd * (T ^ α) ^ η) * (1 + Real.log t) ^ 4 * t ^ (-(1 / 3 : ℝ))) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          _ ≤ T ^ α * ((4500 * K * Cd * (T ^ α) ^ η) * (Clog4 * T ^ η) * (2 * T ^ (-(1 / 3 : ℝ)))) := by
              gcongr
          _ = 9000 * K * Cd * Clog4 * (T ^ α * (T ^ α) ^ η * T ^ η * T ^ (-(1 / 3 : ℝ))) := by ring
          _ ≤ 9000 * K * Cd * Clog4 * T ^ (-(1 / 8 : ℝ) + ε) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← Real.rpow_mul hTpos.le, ← Real.rpow_add hTpos, ← Real.rpow_add hTpos, ← Real.rpow_add hTpos]
              refine Real.rpow_le_rpow_of_exponent_le (by linarith only [hT4]) ?_
              have hαη : α * η ≤ η := by nlinarith only [hα_hi, hη]
              linarith only [hα_hi, hαη, hη_le, hε]
      -- Bound the tail error from `S_k - A_k`
      have htail_H := htail H hH_ge1
      have hH_pow : (H : ℝ) ^ (-1 + η) ≤ (2 : ℝ) ^ (1 - η) * T ^ (-α * (1 - η)) := by
        have h1 : (H : ℝ) ^ (-1 + η) ≤ (T ^ α / 2) ^ (-1 + η) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hH_lo (by linarith only [hη_half])
        have h2 : (T ^ α / 2) ^ (-1 + η) = (2 : ℝ) ^ (1 - η) * T ^ (-α * (1 - η)) := by
          rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hTpos.le,
            div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          have e1 : -(-1 + η) = 1 - η := by ring
          have e2 : α * (-1 + η) = -α * (1 - η) := by ring
          rw [e1, e2, mul_comm]
        linarith only [h1, h2]
      have hT_tail_exp : T ^ (-α * (1 - η)) * T ^ η ≤ T ^ (-(1 / 8 : ℝ) + ε) := by
        rw [← Real.rpow_add hTpos]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith only [hT4]) ?_
        have hαη : α * η ≤ η := by nlinarith only [hα_hi, hη]
        linarith only [hα_lo, hαη, hη_le, hε]
      have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith only [ht4])
      have h1lt_ge1 : 1 ≤ 1 + Real.log t := by linarith only [hlogt_nn]
      have hl2_le : (Real.log t) ^ 2 ≤ (1 + Real.log t) ^ 2 := by nlinarith only [hlogt_nn]
      have hl1_le : Real.log t ≤ (1 + Real.log t) ^ 2 := by nlinarith only [hlogt_nn]
      have hl0_le : 1 ≤ (1 + Real.log t) ^ 2 := by nlinarith only [hlogt_nn]
      have ht_tail_err : ‖(S2 - A2) * (Real.log t : ℂ) ^ 2 + (S1 - A1) * (Real.log t : ℂ) + (S0 - A0)‖ ≤
          3 * Ct * (2 : ℝ) ^ (1 - η) * Clog2 * T ^ (-(1 / 8 : ℝ) + ε) := by
        have htri1 := norm_add_le ((S2 - A2) * (Real.log t : ℂ) ^ 2 + (S1 - A1) * (Real.log t : ℂ)) (S0 - A0)
        have htri2 := norm_add_le ((S2 - A2) * (Real.log t : ℂ) ^ 2) ((S1 - A1) * (Real.log t : ℂ))
        have hCtH_nn : 0 ≤ Ct * (H : ℝ) ^ (-1 + η) := mul_nonneg hCt.le (Real.rpow_nonneg (Nat.cast_nonneg H) _)
        have hn2 : ‖(S2 - A2) * (Real.log t : ℂ) ^ 2‖ ≤ Ct * (H : ℝ) ^ (-1 + η) * (1 + Real.log t) ^ 2 := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogt_nn, norm_sub_rev]
          exact mul_le_mul htail_H.1 hl2_le (sq_nonneg _) hCtH_nn
        have hn1 : ‖(S1 - A1) * (Real.log t : ℂ)‖ ≤ Ct * (H : ℝ) ^ (-1 + η) * (1 + Real.log t) ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogt_nn, norm_sub_rev]
          exact mul_le_mul htail_H.2.1 hl1_le hlogt_nn hCtH_nn
        have hn0 : ‖S0 - A0‖ ≤ Ct * (H : ℝ) ^ (-1 + η) * (1 + Real.log t) ^ 2 := by
          rw [norm_sub_rev]
          exact htail_H.2.2.trans (le_mul_of_one_le_right hCtH_nn hl0_le)
        calc ‖(S2 - A2) * (Real.log t : ℂ) ^ 2 + (S1 - A1) * (Real.log t : ℂ) + (S0 - A0)‖
            ≤ 3 * (Ct * (H : ℝ) ^ (-1 + η) * (1 + Real.log t) ^ 2) := by linarith only [htri1, htri2, hn2, hn1, hn0]
          _ ≤ 3 * (Ct * ((2 : ℝ) ^ (1 - η) * T ^ (-α * (1 - η))) * (Clog2 * T ^ η)) := by gcongr
          _ = 3 * Ct * (2 : ℝ) ^ (1 - η) * Clog2 * (T ^ (-α * (1 - η)) * T ^ η) := by ring
          _ ≤ 3 * Ct * (2 : ℝ) ^ (1 - η) * Clog2 * T ^ (-(1 / 8 : ℝ) + ε) :=
              mul_le_mul_of_nonneg_left hT_tail_exp (by positivity)
      calc ‖_ + _‖ ≤ ‖∑ h ∈ Finset.Icc 1 H, _‖ + ‖(S2 - A2) * (Real.log t : ℂ) ^ 2 + (S1 - A1) * (Real.log t : ℂ) + (S0 - A0)‖ :=
            norm_add_le _ _
        _ ≤ 9000 * K * Cd * Clog4 * T ^ (-(1 / 8 : ℝ) + ε) +
              3 * Ct * (2 : ℝ) ^ (1 - η) * Clog2 * T ^ (-(1 / 8 : ℝ) + ε) := add_le_add hsum_err ht_tail_err
        _ = (3 * Ct * (2 : ℝ) ^ (1 - η) * Clog2 + 9000 * K * Cd * Clog4) * T ^ (-(1 / 8 : ℝ) + ε) := by ring
    calc 4 * |((∑ h ∈ Finset.Icc 1 H, Mterm t h) - (A2 * (Real.log t : ℂ) ^ 2 + A1 * (Real.log t : ℂ) + A0)).re|
        ≤ 4 * ((3 * Ct * (2 : ℝ) ^ (1 - η) * Clog2 + 9000 * K * Cd * Clog4) * T ^ (-(1 / 8 : ℝ) + ε)) :=
          mul_le_mul_of_nonneg_left hcore (by norm_num)
      _ = C_big * T ^ (-(1 / 8 : ℝ) + ε) := by dsimp [C_big]; ring
      _ ≤ max C_small C_big * T ^ (-(1 / 8 : ℝ) + ε) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Pointwise-in-`t` asymptotic for the exact-kernel shifted-divisor main term on `t ∈ [T/8, 3*T]`,
for any cutoff exponent `1/8 ≤ α ≤ 5/24` (e.g., `H = ⌊T^{1/8 + δ}⌋₊`). -/
theorem offDiagMain_pointwise_asymp {c2 c1 c0 : ℕ → ℝ} {K : ℝ} (hK : 0 < K)
    (hc : ∀ h : ℕ, 1 ≤ h →
      |c2 h| ≤ K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 ∧
      |c1 h| ≤ K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 ∧
      |c0 h| ≤ K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2)
    {α : ℝ} (hα_lo : (1 : ℝ) / 8 ≤ α) (hα_hi : α ≤ (5 : ℝ) / 24)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T → ∀ t ∈ Set.Icc (T / 8) (3 * T),
      let H : ℕ := ⌊T ^ α⌋₊
      |4 * (∑ h ∈ Finset.Icc 1 H, offDiagMainTerm c2 c1 c0 t h).re -
        (mainPolyCoeff2 c2 * (Real.log t) ^ 2 + mainPolyCoeff1 c2 c1 * Real.log t + mainPolyCoeff0 c2 c1 c0)| ≤
        C * T ^ (-(1 / 8 : ℝ) + ε) :=
  mainTerm_pointwise_asymp_of hK hc (offDiagMainTerm c2 c1 c0)
    (fun {_} ht {_} hh hsm => norm_offDiagMainTerm_sub_poly_le c2 c1 c0 ht hh hsm)
    (fun h {_ _} ha => continuousOn_offDiagMainTerm c2 c1 c0 h ha) hα_lo hα_hi hε

/-- Pointwise-in-`t` asymptotic for the simplified-kernel shifted-divisor main term on `t ∈ [T/8, 3*T]`. -/
theorem offDiagMainSimp_pointwise_asymp {c2 c1 c0 : ℕ → ℝ} {K : ℝ} (hK : 0 < K)
    (hc : ∀ h : ℕ, 1 ≤ h →
      |c2 h| ≤ K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 ∧
      |c1 h| ≤ K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 ∧
      |c0 h| ≤ K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2)
    {α : ℝ} (hα_lo : (1 : ℝ) / 8 ≤ α) (hα_hi : α ≤ (5 : ℝ) / 24)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T → ∀ t ∈ Set.Icc (T / 8) (3 * T),
      let H : ℕ := ⌊T ^ α⌋₊
      |4 * (∑ h ∈ Finset.Icc 1 H, offDiagMainSimpTerm c2 c1 c0 t h).re -
        (mainPolyCoeff2 c2 * (Real.log t) ^ 2 + mainPolyCoeff1 c2 c1 * Real.log t + mainPolyCoeff0 c2 c1 c0)| ≤
        C * T ^ (-(1 / 8 : ℝ) + ε) :=
  mainTerm_pointwise_asymp_of hK hc (offDiagMainSimpTerm c2 c1 c0)
    (fun {_} ht {_} hh hsm => norm_offDiagMainSimpTerm_sub_poly_le c2 c1 c0 ht hh hsm)
    (fun h {_ _} ha => continuousOn_offDiagMainSimpTerm c2 c1 c0 h ha) hα_lo hα_hi hε

/-- Gaussian-window integrated main-term polynomial assembly:
`|(∫_{T/4}^{2T} gaussWinMain (T/2) T G t * offDiagMain(t)) - (∫_{T/4}^{2T} gaussWinMain (T/2) T G t * (b2 (log t)^2 + b1 log t + b0))| ≤ C * T^(7/8 + ε)`. -/
theorem offDiagMain_gaussWindow_asymp {c2 c1 c0 : ℕ → ℝ} {K : ℝ} (hK : 0 < K)
    (hc : ∀ h : ℕ, 1 ≤ h →
      |c2 h| ≤ K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 ∧
      |c1 h| ≤ K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2 ∧
      |c0 h| ≤ K * (h.divisors.card : ℝ) * (1 + Real.log (h : ℝ)) ^ 2)
    {α : ℝ} (hα_lo : (1 : ℝ) / 8 ≤ α) (hα_hi : α ≤ (5 : ℝ) / 24)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T →
      let G : ℝ := T ^ ((7 : ℝ) / 8)
      let H : ℕ := ⌊T ^ α⌋₊
      |(∫ t in (T / 4)..(2 * T), gaussWinMain (T / 2) T G t *
          (4 * (∑ h ∈ Finset.Icc 1 H, offDiagMainTerm c2 c1 c0 t h).re)) -
        (∫ t in (T / 4)..(2 * T), gaussWinMain (T / 2) T G t *
          (mainPolyCoeff2 c2 * (Real.log t) ^ 2 + mainPolyCoeff1 c2 c1 * Real.log t + mainPolyCoeff0 c2 c1 c0))| ≤
        C * T ^ (((7 : ℝ) / 8) + ε) := by
  obtain ⟨Cp, hCp, hpt⟩ := offDiagMain_pointwise_asymp hK hc hα_lo hα_hi hε
  refine ⟨2 * Cp, by positivity, fun T hT4 => ?_⟩
  intro G H
  have hTpos : 0 < T := by linarith
  have hGpos : 0 < G := Real.rpow_pos_of_pos hTpos _
  have hab : T / 4 ≤ 2 * T := by linarith
  let fM : ℝ → ℝ := fun t => 4 * (∑ h ∈ Finset.Icc 1 H, offDiagMainTerm c2 c1 c0 t h).re
  let fP : ℝ → ℝ := fun t => mainPolyCoeff2 c2 * (Real.log t) ^ 2 + mainPolyCoeff1 c2 c1 * Real.log t + mainPolyCoeff0 c2 c1 c0
  have hfM_c : ContinuousOn fM (Set.Icc (T / 4) (2 * T)) := by
    have hsum_c : ContinuousOn (fun t : ℝ => ∑ h ∈ Finset.Icc 1 H, offDiagMainTerm c2 c1 c0 t h) (Set.Icc (T / 4) (2 * T)) := by
      have hind : ∀ s : Finset ℕ, ContinuousOn (fun t : ℝ => ∑ h ∈ s, offDiagMainTerm c2 c1 c0 t h) (Set.Icc (T / 4) (2 * T)) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simpa using (continuousOn_const (c := (0 : ℂ)))
        | insert a s ha ih =>
          have heq : (fun t : ℝ => ∑ h ∈ insert a s, offDiagMainTerm c2 c1 c0 t h) =
              fun t => offDiagMainTerm c2 c1 c0 t a + ∑ h ∈ s, offDiagMainTerm c2 c1 c0 t h := by
            funext t; exact Finset.sum_insert ha
          rw [heq]
          exact (continuousOn_offDiagMainTerm c2 c1 c0 a (by positivity)).add ih
      exact hind (Finset.Icc 1 H)
    exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hsum_c)
  have hfP_c : ContinuousOn fP (Set.Icc (T / 4) (2 * T)) := by
    have hlc : ContinuousOn Real.log (Set.Icc (T / 4) (2 * T)) :=
      Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le (by positivity) ht.1).ne'
    exact ((continuousOn_const.mul (hlc.pow 2)).add (continuousOn_const.mul hlc)).add continuousOn_const
  have hw_c : ContinuousOn (gaussWinMain (T / 2) T G) (Set.Icc (T / 4) (2 * T)) :=
    (continuous_gaussWinMain (T / 2) T G).continuousOn
  have hi1 : IntervalIntegrable (fun t => gaussWinMain (T / 2) T G t * fM t) volume (T / 4) (2 * T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hw_c.mul hfM_c).integrableOn_Icc
  have hi2 : IntervalIntegrable (fun t => gaussWinMain (T / 2) T G t * fP t) volume (T / 4) (2 * T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hw_c.mul hfP_c).integrableOn_Icc
  rw [← intervalIntegral.integral_sub hi1 hi2]
  have hnorm_le : ‖∫ t in (T / 4)..(2 * T), (gaussWinMain (T / 2) T G t * fM t - gaussWinMain (T / 2) T G t * fP t)‖ ≤
      ∫ _t in (T / 4)..(2 * T), Cp * T ^ (-(1 / 8 : ℝ) + ε) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    refine intervalIntegral.integral_mono_on hab (hi1.sub hi2).norm intervalIntegrable_const fun t ht => ?_
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    have hwb := gaussWinMain_bounds (A := T / 2) (B := T) (G := G) (t := t) (by linarith) hGpos
    rw [abs_of_nonneg hwb.1]
    have ht_big : t ∈ Set.Icc (T / 8) (3 * T) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    calc gaussWinMain (T / 2) T G t * |fM t - fP t|
        ≤ 1 * (Cp * T ^ (-(1 / 8 : ℝ) + ε)) := mul_le_mul hwb.2 (hpt T hT4 t ht_big) (abs_nonneg _) zero_le_one
      _ = Cp * T ^ (-(1 / 8 : ℝ) + ε) := one_mul _
  rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul] at hnorm_le
  have hpow : T * T ^ (-(1 / 8 : ℝ) + ε) = T ^ (((7 : ℝ) / 8) + ε) := by
    rw [show T * T ^ (-(1 / 8 : ℝ) + ε) = T ^ (1 : ℝ) * T ^ (-(1 / 8 : ℝ) + ε) by rw [Real.rpow_one],
      ← Real.rpow_add hTpos]; congr 1; ring
  calc _ ≤ (2 * T - T / 4) * (Cp * T ^ (-(1 / 8 : ℝ) + ε)) := hnorm_le
    _ ≤ (2 * T) * (Cp * T ^ (-(1 / 8 : ℝ) + ε)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2 * Cp * (T * T ^ (-(1 / 8 : ℝ) + ε)) := by ring
    _ = 2 * Cp * T ^ (((7 : ℝ) / 8) + ε) := by rw [hpow]

/-- Exact Estermann instantiation of `offDiagMain_pointwise_asymp`. -/
theorem estermannMain_pointwise_asymp {α : ℝ} (hα_lo : (1 : ℝ) / 8 ≤ α) (hα_hi : α ≤ (5 : ℝ) / 24)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T → ∀ t ∈ Set.Icc (T / 8) (3 * T),
      let H : ℕ := ⌊T ^ α⌋₊
      |4 * (∑ h ∈ Finset.Icc 1 H, offDiagMainTerm estermannC2 estermannC1 estermannC0 t h).re -
        (mainPolyCoeff2 estermannC2 * (Real.log t) ^ 2 +
         mainPolyCoeff1 estermannC2 estermannC1 * Real.log t +
         mainPolyCoeff0 estermannC2 estermannC1 estermannC0)| ≤
        C * T ^ (-(1 / 8 : ℝ) + ε) := by
  obtain ⟨K, hK, hc⟩ := abs_estermannC_le
  exact offDiagMain_pointwise_asymp hK hc hα_lo hα_hi hε

/-- Exact Estermann instantiation of `offDiagMain_gaussWindow_asymp`. -/
theorem estermannMain_gaussWindow_asymp {α : ℝ} (hα_lo : (1 : ℝ) / 8 ≤ α) (hα_hi : α ≤ (5 : ℝ) / 24)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T →
      let G : ℝ := T ^ ((7 : ℝ) / 8)
      let H : ℕ := ⌊T ^ α⌋₊
      |(∫ t in (T / 4)..(2 * T), gaussWinMain (T / 2) T G t *
          (4 * (∑ h ∈ Finset.Icc 1 H, offDiagMainTerm estermannC2 estermannC1 estermannC0 t h).re)) -
        (∫ t in (T / 4)..(2 * T), gaussWinMain (T / 2) T G t *
          (mainPolyCoeff2 estermannC2 * (Real.log t) ^ 2 +
           mainPolyCoeff1 estermannC2 estermannC1 * Real.log t +
           mainPolyCoeff0 estermannC2 estermannC1 estermannC0))| ≤
        C * T ^ (((7 : ℝ) / 8) + ε) := by
  obtain ⟨K, hK, hc⟩ := abs_estermannC_le
  exact offDiagMain_gaussWindow_asymp hK hc hα_lo hα_hi hε

end

end HeathBrown1979
