import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.QuantCore
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.PhaseBound
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.ScaleGrowth
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelCore
import Conjectures.Goldbach.Helfgott2013MinorArcPrimeExponentialSum
import Conjectures.Goldbach.FrontierSqrtModulusArcBand

open Filter Finset MrtTt2018

namespace BilateralAnchor

/-- Apply the quantitative reduction to the odd progression at the step scale.
The two input errors come from the global GRH estimate and the Brun sieve gap. -/
theorem phase_ap
    (hr : ∀ X₀ : ℕ, 4 ≤ X₀ → ∀ c C : ℝ, 0 < c → 0 < C →
      ∀ᶠ N : ℕ in atTop, ∃ L : ℝ, Real.log N ≤ L ∧
        scaleReady 2 10 X₀ (H N) (phaseRank N) c C (phaseRadius N)
          (phaseKappa N) (phaseEps N) L) :
    ∀ᶠ N : ℕ in atTop, ∀ (P : ℕ) [NeZero P], P.Prime →
      10 * H N < P → P ≤ 20 * H N →
      ∀ (S : Finset (ZMod P)) (ρ κ : ℝ) (φ : ZMod P → ℝ) (u : ZMod P),
        S.card ≤ phaseRank N → phaseRadius N ≤ ρ → ρ ≤ 1 / 128 →
        phaseKappa N ≤ κ → κ ≤ 1 → IsLocQuad S ρ φ →
        ‖((H N : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 (H N),
          ((ArithmeticFunction.vonMangoldt (2 * h + 1) -
            lambdaQ (expCut N) (2 * h + 1) : ℝ) : ℂ) *
          (bohrCutoff S ρ κ ((h : ZMod P) - u) : ℂ) *
          eR (φ ((h : ZMod P) - u))‖ ≤ phaseEps N := by
  obtain ⟨X₀, hX₀, hPNT⟩ := primes_in_dyadic_card_ge
  obtain ⟨c, hc, C, hC, he⟩ := (grh_lambda_sub_lambdaQ_exp_sum_core
    (Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re)
    Conjectures.Goldbach.Helfgott2013MinorArcPrimeExponentialSum.1)
  obtain ⟨c', C', hc', hC', hgap⟩ := brun_gap
  have hg := (Mild.const hC').exp_saving
    (mild_phaseEps.div (Mild.const (by norm_num : (0 : ℝ) < 32))) hc'
  have ht : Tendsto H atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop
      (show (0 : ℝ) < 1 / 10 by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hr X₀ hX₀ c C hc hC, hg, ht.eventually_ge_atTop 16,
    eventually_height, expCut_three, mild_phaseEps.1] with N hn hg' hh hn' hR hε
  obtain ⟨L, hl, hscale⟩ := hn
  intro P _ hp hlo hhi S ρ κ φ u hs hρ hρ' hκ hκ' hφ
  have hQ : 2 ≤ roughQ (2 * H N + 1) := le_trans (by decide : 2 ≤ 3) hR
  have hmin : 0 < phaseRadius N := Real.exp_pos _
  have hk : 0 < phaseKappa N := by unfold phaseKappa; positivity
  have hρpos := hmin.trans_le hρ
  have hsup : ρ * (1 + κ) ≤ 2 * ρ := by
    linarith only [mul_le_mul_of_nonneg_left hκ' hρpos.le]
  have hlog : 1 ≤ Real.log ((2 * H N + 1 : ℕ) : ℝ) ∧
      Real.log ((2 * H N + 1 : ℕ) : ℝ) ≤ L := by
    constructor
    · apply (Real.le_log_iff_exp_le (by positivity)).mpr
      exact Real.exp_one_lt_d9.le.trans (by
        have : (16 : ℝ) ≤ H N := by exact_mod_cast hh
        push_cast
        linarith)
    · exact (Real.log_le_log (by positivity)
        (by exact_mod_cast (show 2 * H N + 1 ≤ N by have := hn'.1; omega))).trans hl
  have hlogP : Real.log ((4 * P : ℕ) : ℝ) ≤ 2 * L := by
    have hPpos : 0 < P := hp.pos
    have hsq : 4 * P ≤ N^2 := by
      have := hn'.1
      exact (show 4 * P ≤ 80 * H N by omega).trans
        (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (4 * P : ℕ))
      (show ((4 * P : ℕ) : ℝ) ≤ (N : ℝ)^2 by exact_mod_cast hsq)
    rw [Real.log_pow, Nat.cast_ofNat] at h
    exact h.trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  have hgap' := (hgap (H N) hh hQ).trans hg'
  have ht' := quantitative_reduction (w := 2) (M := 10) (b := 1) (d := phaseRank N)
    (L := L) le_rfl (by decide) hc hC hmin hk (hκ.trans hκ') hε hX₀ hPNT
    hh hp hlo hhi (by rw [primorial_two]; decide) (Nat.coprime_one_left _)
    (by rw [primorial_two]; exact hscale)
    (by rw [primorial_two]; exact hlog) hlogP
    (by rw [primorial_two]; exact sieveD_sqrt _ hh)
    (by rw [primorial_two]; exact hQ) he
    (by simpa only [primorial_two, Nat.cast_ofNat,
      show (16 : ℝ) * 2 = 32 by norm_num] using hgap')
    S ρ ρ κ φ u hs hρ (hρ'.trans (by norm_num)) hρ hκ hκ' hsup hφ
  simpa only [expCut, primorial_two] using ht'

end BilateralAnchor

namespace BilateralAnchor
open Filter Finset MrtTt2018

theorem phase_test : PhaseTest := by
  have ht : Tendsto H atTop atTop := tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [phase_ap phase_scales, phase_error, ht.eventually_ge_atTop 2, expCut_three,
    mild_phaseEps.1] with N hap herr hH hR heps
  obtain ⟨P, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (10 * H N) (by omega)
  have hprime : Fact P.Prime := ⟨hp⟩
  have hhi' : P ≤ 20 * H N := by omega
  refine ⟨P, hprime, hlo, hhi', ?_⟩
  intro T ρ φ t hT hr hr' hq
  let κ := 1 / (200 * ((T.card : ℝ) + 1))
  have hκ : 0 < κ := by unfold κ; positivity
  have hk : κ ≤ 1 := by
    unfold κ
    rw [div_le_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) T.card]
  have hT' : T.card ≤ phaseRank N := Nat.le_floor hT
  have hl : phaseKappa N ≤ κ := by
    unfold phaseKappa κ
    gcongr
  apply lt_of_le_of_lt _ (herr P hhi')
  apply phase_bound (H N) P (expCut N) hp hH hlo hR T ρ κ φ t
    ((Real.exp_pos _).trans_le hr) hκ hq _ heps.le
  intro S ψ u hs hψ
  exact hap P hp hlo hhi' S ρ κ ψ u (hs.trans hT') hr hr' hl hk hψ

/-- A power saving in the logarithm for the short variable, including
the cutoff interval and the change of cyclic group. -/
theorem quadratic_estimate :
    ∀ᶠ N : ℕ in atTop, (Real.log N)^25 *
      cube8 (onBand (H N) (N+1) (fun n => w n - roughWeight (expCut N) n)) ≤ (H N : ℝ)^4 :=
  phase_to_cube phase_test

end BilateralAnchor
