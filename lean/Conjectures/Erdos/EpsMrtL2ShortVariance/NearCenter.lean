import Conjectures.Erdos.EpsMrtL2ShortVariance.CenteredTransfer
import Conjectures.Erdos.EpsMrtL2ShortVariance.UnitAveraging
import Conjectures.Erdos.EpsMrtL2ShortVariance.UnitTail

namespace MrtShortVariance

open Complex Filter Finset MeasureTheory OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical ComplexConjugate Topology

noncomputable section

private theorem unit_mass_of_small_distance :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (f : ℕ → ℂ), f 1 = 1 → OneBounded f →
      ∀ t : ℝ, distanceSquared f N t ≤ Real.log (Real.log N) / 4 →
      ∀ m : ℕ, Real.sqrt N ≤ (m : ℝ) → m ≤ N →
        (∑ d ∈ Icc 1 m, ‖halaszUnitCorrection (halaszTwistedFunction f t) d‖) ≤
          C * m * (Real.log N) ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨K, hK⟩ := primeReciprocalInput
  let C := 2 * (halaszPrimePowerLogConstant + 1) * Real.exp 8
  have hC : 0 < C := by unfold C halaszPrimePowerLogConstant; positivity
  refine ⟨C, hC, ?_⟩
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop (4 * K),
    eventually_ge_atTop (4 : ℕ)] with N hL hK' hN
  intro f hf₁ hf t hdist m hml hmN
  let g := halaszTwistedFunction f t
  let L := Real.log (N : ℝ)
  change 4 * K ≤ Real.log L at hK'
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hN₄ : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : 0 < (N : ℝ) := by linarith
  have hMert : (∑ p ∈ primesUpTo N, 1 / (p : ℝ)) ≤ (5 / 4 : ℝ) * Real.log L := by
    have he : primesUpTo N = sievePrimesUpTo (N : ℝ) := by
      ext p
      simp [primesUpTo, sievePrimesUpTo]
    have hh := (abs_le.mp (hK N (by linarith))).2
    rw [← he] at hh
    linarith
  have hD : halaszPrimeDiscrepancy g 0 m ≤ (7 / 8 : ℝ) * Real.log L := by
    calc
      _ ≤ halaszPrimeDiscrepancy g 0 N :=
        sum_le_sum_of_subset_of_nonneg (halasz_prime_cutoff_subset hmN) (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [halasz_twisted_prime_discrepancy]
        have hh := halasz_undeleted_discrepancy_sq f hf ∅ t N
        simp only [notMem_empty, not_false_eq_true, filter_true] at hh
        change (halaszPrimeDiscrepancy f t N) ^ 2 ≤
          2 * (∑ p ∈ primesUpTo N, 1 / (p : ℝ)) * distanceSquared f N t at hh
        have hsq := hh.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hMert (by norm_num)) hdist
          (halasz_distance_nonneg f hf N t) (by positivity))
        apply le_of_not_gt
        intro h
        nlinarith only [hsq, mul_self_lt_mul_self (show 0 ≤ (7 / 8 : ℝ) * Real.log L by positivity) h,
          sq_nonneg (Real.log L)]
  have hm₂ : 2 ≤ m := by
    have hh : (2 : ℝ) ≤ Real.sqrt (N : ℝ) :=
      (Real.le_sqrt (by norm_num) hN₀.le).mpr (by norm_num; exact hN)
    exact_mod_cast hh.trans hml
  have hlogm : L / 2 ≤ Real.log (m : ℝ) := by
    have hh := Real.log_le_log (Real.sqrt_pos.mpr hN₀) hml
    rwa [Real.log_sqrt hN₀.le] at hh
  have hh := halasz_unit_correction_mean g (halasz_twisted_oneBounded _ hf t)
    (halasz_twisted_one _ hf₁ t) m hm₂
  have hbase : 0 < halaszPrimePowerLogConstant + 1 := by unfold halaszPrimePowerLogConstant; positivity
  have hp : Real.exp (7 / 8 * Real.log L + 8) = Real.exp 8 * L ^ (7 / 8 : ℝ) := by
    rw [Real.exp_add, Real.rpow_def_of_pos hL0, mul_comm (Real.log L)]
    ring
  have he : L ^ (7 / 8 : ℝ) / L = L ^ (-(1 / 8 : ℝ)) := by
    rw [← Real.rpow_sub_one hL0.ne']
    norm_num
  calc
    _ ≤ (halaszPrimePowerLogConstant + 1) * m / (L / 2) *
        Real.exp (7 / 8 * Real.log L + 8) := by
      apply hh.trans
      have hexp := Real.exp_le_exp.mpr (add_le_add_right hD 8)
      gcongr
    _ = _ := by
      rw [hp, ← he]
      unfold C
      ring

private theorem near_scale :
    ∀ᶠ X : ℝ in atTop,
      let L := Real.log X
      let A := ⌊X⌋₊
      let N := ⌊4 * X⌋₊
      let K := ⌊X / L ^ 16⌋₊
      let J := ⌈40 * Real.log L⌉₊
      let T := Real.log (4 * X) ^ 8 + 1
      2 ≤ X ∧ 1 ≤ L ∧ X / 2 ≤ (A : ℝ) ∧ N ≤ 5 * A ∧ T ≤ (N : ℝ) ∧
        T ≤ 257 * L ^ 8 ∧ (K : ℝ) ≤ X / L ^ 16 ∧ 2 * K ≤ A ∧
        Real.sqrt N ≤ (K : ℝ) ∧ N ≤ 2 ^ J * K ∧ (J : ℝ) ≤ 41 * Real.log L ∧
        Real.log L ≤ Real.log (Real.log N) ∧ Real.log (Real.log (4 * X)) ≤
          2 * Real.log (Real.log N) := by
  have hpow := (log_power_div_power_tendsto_zero 16 (by norm_num : (0 : ℝ) < 1 / 2)).eventually
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hsize := (log_power_div_power_tendsto_zero 8 (by norm_num : (0 : ℝ) < 1)).eventually
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 257))
  filter_upwards [hpow, hsize, eventually_ge_atTop (5 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1] with X hpow hsize hX hL hLogL
  dsimp only
  let L := Real.log X
  let A := ⌊X⌋₊
  let N := ⌊4 * X⌋₊
  let K := ⌊X / L ^ 16⌋₊
  let J := ⌈40 * Real.log L⌉₊
  let T := Real.log (4 * X) ^ 8 + 1
  change 1 ≤ Real.log L at hLogL
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hA := Nat.lt_floor_add_one X
  change X < (A : ℝ) + 1 at hA
  have hN := Nat.lt_floor_add_one (4 * X)
  change 4 * X < (N : ℝ) + 1 at hN
  have hNlo : X ≤ (N : ℝ) := by linarith
  have hNhi : (N : ℝ) ≤ 4 * X := Nat.floor_le (by positivity)
  have hlog₄ : Real.log (4 * X) ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) hX0.ne']
    have hfour : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp [L]
    linarith
  have hT : T ≤ 257 * L ^ 8 := by
    have hh := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ 4 * X)) hlog₄ 8
    rw [mul_pow] at hh
    norm_num at hh
    have h₁ := one_le_pow₀ hL1 (n := 8)
    unfold T
    linarith
  have hTX : T ≤ X := by
    apply hT.trans
    change L ^ (8 : ℝ) / X ^ (1 : ℝ) ≤ _ at hsize
    rw [Real.rpow_ofNat, Real.rpow_one] at hsize
    linarith [(div_le_iff₀ hX0).mp hsize]
  have hKhi : (K : ℝ) ≤ X / L ^ 16 := Nat.floor_le (by positivity)
  change L ^ (16 : ℝ) / X ^ (1 / 2 : ℝ) ≤ _ at hpow
  rw [Real.rpow_ofNat, ← Real.sqrt_eq_rpow] at hpow
  have hs := (div_le_iff₀ (Real.sqrt_pos.mpr hX0)).mp hpow
  have hy : 4 * L ^ 16 ≤ Real.sqrt X := by linarith
  have hKhuge : 4 * Real.sqrt X ≤ X / L ^ 16 := by
    apply (le_div_iff₀ (pow_pos hL0 _)).mpr
    calc
      _ ≤ Real.sqrt X * Real.sqrt X := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_right hy (Real.sqrt_nonneg X)
      _ = _ := Real.mul_self_sqrt hX0.le
  have hKlo : X / (2 * L ^ 16) ≤ (K : ℝ) := by
    have h := Nat.lt_floor_add_one (X / L ^ 16)
    change X / L ^ 16 < (K : ℝ) + 1 at h
    have h₁ : 1 ≤ Real.sqrt X := (Real.le_sqrt (by norm_num) hX0.le).mpr (by linarith)
    rw [show X / (2 * L ^ 16) = (X / L ^ 16) / 2 by rw [div_div, mul_comm]]
    linarith
  have hKroot : Real.sqrt N ≤ (K : ℝ) := by
    have hs' := Real.sqrt_le_sqrt hNhi
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), show Real.sqrt 4 = 2 by norm_num] at hs'
    rw [show X / (2 * L ^ 16) = (X / L ^ 16) / 2 by rw [div_div, mul_comm]] at hKlo
    linarith
  have hKA : 2 * K ≤ A := by
    have hfour : (4 : ℝ) ≤ L ^ 16 := (by norm_num : (4 : ℝ) ≤ 2 ^ 16).trans
      (pow_le_pow_left₀ (by norm_num) hL 16)
    have hh : (K : ℝ) ≤ X / 4 := hKhi.trans
      (div_le_div_of_nonneg_left hX0.le (by norm_num) hfour)
    exact_mod_cast (show 2 * (K : ℝ) ≤ A by linarith)
  have hKJ : N ≤ 2 ^ J * K := by
    have hlog₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hJlo : 40 * Real.log L ≤ (J : ℝ) := Nat.le_ceil _
    have hJpow : L ^ 20 ≤ (2 : ℝ) ^ J := by
      apply (Real.log_le_log_iff (pow_pos hL0 _) (by positivity)).mp
      rw [Real.log_pow, Real.log_pow]
      norm_num
      linarith only [hJlo, mul_le_mul_of_nonneg_left hlog₂ (Nat.cast_nonneg J)]
    have hL₄ : (8 : ℝ) ≤ L ^ 4 := (by norm_num : (8 : ℝ) ≤ 2 ^ 4).trans
      (pow_le_pow_left₀ (by norm_num) hL 4)
    have hh : (N : ℝ) ≤ (2 : ℝ) ^ J * (K : ℝ) := by
      calc
        _ ≤ 4 * X := hNhi
        _ ≤ X * L ^ 4 / 2 := by nlinarith only [mul_le_mul_of_nonneg_left hL₄ hX0.le]
        _ = L ^ 20 * (X / (2 * L ^ 16)) := by field_simp
        _ ≤ _ := mul_le_mul hJpow hKlo (by positivity) (by positivity)
    exact_mod_cast hh
  have hLN : L ≤ Real.log (N : ℝ) := Real.log_le_log hX0 hNlo
  have hLLN : Real.log L ≤ Real.log (Real.log (N : ℝ)) := Real.log_le_log hL0 hLN
  have hLL₄ : Real.log (Real.log (4 * X)) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
    have hh := Real.log_le_log (Real.log_pos (by linarith : 1 < 4 * X)) hlog₄
    rw [Real.log_mul (by norm_num) hL0.ne'] at hh
    have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  exact ⟨by linarith, hL1, by linarith, by exact_mod_cast (show (N : ℝ) ≤ 5 * A by linarith),
    hTX.trans hNlo, hT, hKhi, hKA, hKroot, hKJ, by
      change (J : ℝ) ≤ 41 * Real.log L
      have hh := Nat.ceil_lt_add_one (by linarith : 0 ≤ 40 * Real.log L)
      change (J : ℝ) < 40 * Real.log L + 1 at hh
      linarith, hLLN, hLL₄⟩

private theorem near_loss :
    ∀ᶠ X : ℝ in atTop, let L := Real.log X
      1 ≤ L ∧ 1 / X ≤ 1 / L ^ (1 / 50 : ℝ) ∧
        L ^ (-(1 / 8 : ℝ)) ≤ 1 / L ^ (1 / 50 : ℝ) ∧
        Real.log L * L ^ (-(1 / 8 : ℝ)) ≤ 1 / L ^ (1 / 50 : ℝ) := by
  have hs := (log_power_div_power_tendsto_zero 1
    (by norm_num : (0 : ℝ) < 1 / 8 - 1 / 50)).eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [Real.tendsto_log_atTop.eventually hs,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (2 : ℝ)] with X hn hL hX
  dsimp only
  let L := Real.log X
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hX0 : 0 < X := by linarith
  have he : (1 / (L ^ (1 / 50 : ℝ))) = L ^ (-(1 / 50 : ℝ)) := by
    rw [Real.rpow_neg hL0.le, one_div]
  refine ⟨hL, ?_, ?_, ?_⟩
  · apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos hL0 _)
    exact (Real.rpow_le_self_of_one_le hL (by norm_num)).trans
      (by linarith [Real.log_le_sub_one_of_pos hX0])
  · rw [he]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  · change Real.log L * L ^ (-(1 / 8 : ℝ)) ≤ 1 / L ^ (1 / 50 : ℝ)
    change Real.log L ^ (1 : ℝ) / L ^ (1 / 8 - 1 / 50 : ℝ) ≤ 1 at hn
    rw [Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hL0 _), one_mul] at hn
    rw [he]
    apply (mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hL0.le _)).trans_eq
    rw [← Real.rpow_add hL0]
    norm_num

theorem centered_mellin_translate (f : ℕ → ℂ) (t cFreq : ℝ) (c : ℂ) (S : Finset ℕ) :
    angularMellinPolynomial S (centeredCoefficient f cFreq c) t =
      angularMellinPolynomial S (fun n => halaszTwistedFunction f cFreq n - c) (t - cFreq) / 3 := by
  have hphase (v : ℝ) (n : ℕ) :
      Complex.exp (((-Real.log (n : ℝ) * v : ℝ) : ℂ) * I) = halaszPowerPhase v n := by
    unfold halaszPowerPhase
    rw [show -Real.log (n : ℝ) * v = -v * Real.log (n : ℝ) by ring]
  have hadd (v w : ℝ) (n : ℕ) :
      halaszPowerPhase (v + w) n = halaszPowerPhase v n * halaszPowerPhase w n := by
    unfold halaszPowerPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold angularMellinPolynomial
  simp only [hphase, sum_div]
  apply sum_congr rfl
  intro n _
  have ht : halaszPowerPhase t n = halaszPowerPhase cFreq n * halaszPowerPhase (t - cFreq) n := by
    rw [← hadd, add_sub_cancel]
  have hu : halaszPowerPhase (-cFreq) n * halaszPowerPhase cFreq n = 1 := by
    rw [← hadd, neg_add_cancel]
    simp [halaszPowerPhase]
  rw [centeredCoefficient, halaszTwistedFunction, ← halaszPowerPhase_eq_conj_twist, ht]
  linear_combination - (c / 3 / (n : ℂ) * halaszPowerPhase (t - cFreq) n) * hu

set_option maxHeartbeats 1200000 in
theorem centered_mellin_near :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (f : ℕ → ℂ), f 1 = 1 → OneBounded f → Multiplicative f →
      ∀ t : ℝ, distanceSquared f ⌊4 * X⌋₊ t ≤ Real.log (Real.log (4 * X)) / 8 →
      let c := shortMean (fun n => f n * halaszPowerPhase t n) X X
      let T := Real.log (4 * X) ^ 8 + 1
      (∫ u in t - T..t + T, ‖angularMellinPolynomial (Ioc ⌊X⌋₊ ⌊4 * X⌋₊)
        (centeredCoefficient f t c) u‖ ^ 2) ≤ C / (Real.log X) ^ (1 / 50 : ℝ) := by
  obtain ⟨C, hC, hmass⟩ := unit_mass_of_small_distance
  let A₀ : ℝ := 4 * 257 * (144 * 258) ^ 2
  let A₁ : ℝ := 2400 * Real.exp 1 * (747 * C + 1)
  refine ⟨A₀ + A₁, by unfold A₀ A₁; positivity, ?_⟩
  have hNtop : Tendsto (fun X : ℝ => ⌊4 * X⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  filter_upwards [hNtop.eventually hmass, near_scale, near_loss] with X hmass hscale hloss
  intro f hf₁ hf hfm t hdist
  let L := Real.log X
  let A := ⌊X⌋₊
  let N := ⌊4 * X⌋₊
  let K := ⌊X / L ^ 16⌋₊
  let J := ⌈40 * Real.log L⌉₊
  let T := Real.log (4 * X) ^ 8 + 1
  let g := halaszTwistedFunction f t
  let c := shortMean g X X
  let a := fun n : ℕ => g n - c
  let M := ∑ d ∈ Icc 1 K, ‖halaszUnitCorrection g d‖
  let E := ∑ d ∈ Ioc K N, ‖halaszUnitCorrection g d‖ / (d : ℝ)
  obtain ⟨hX, hL, hAx, hNA, hTN, hTmax, hKhi, hKA, hroot, hKJ, hJ, hll, hll₄⟩ := hscale
  obtain ⟨_, hInv, hDecay, hLogDecay⟩ := hloss
  change 2 * K ≤ A at hKA
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < L := by linarith
  have hAr : 0 < (A : ℝ) := by linarith
  have hA : 0 < A := Nat.cast_pos.mp hAr
  have hAN : A ≤ N := Nat.floor_mono (by linarith)
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hA.trans_le hAN
  have hK : 0 < K := Nat.cast_pos.mp ((Real.sqrt_pos.mpr hN₀).trans_le hroot)
  have hKr : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKN : K ≤ N := by omega
  have hNL : (N : ℝ) ≤ 4 * X := Nat.floor_le (by positivity)
  have hLN : L ≤ Real.log (N : ℝ) :=
    Real.log_le_log hX0 (by
      have hh := Nat.lt_floor_add_one (4 * X)
      change 4 * X < (N : ℝ) + 1 at hh
      linarith)
  have hg := halasz_twisted_oneBounded f hf t
  have hgm := halasz_twisted_multiplicative f hfm t
  have hg₁ := halasz_twisted_one f hf₁ t
  have hcm : ‖c‖ ≤ 2 := (norm_shortMean_le g hg hX0.le hX0).trans
    ((div_le_iff₀ hX0).mpr (by linarith))
  have ha (n : ℕ) (hn : 0 < n) : ‖a n‖ ≤ 3 :=
    (norm_sub_le _ _).trans (by linarith [hg n hn])
  have hdist' : distanceSquared f N t ≤ Real.log (Real.log N) / 4 := by linarith only [hdist, hll₄]
  have hmass' (m : ℕ) (hm : K ≤ m) (hmN : m ≤ N) :
      (∑ d ∈ Icc 1 m, ‖halaszUnitCorrection g d‖) ≤ (C * L ^ (-(1 / 8 : ℝ))) * m := by
    apply (hmass f hf₁ hf t hdist' m (hroot.trans (by exact_mod_cast hm)) hmN).trans
    have hh := Real.rpow_le_rpow_of_nonpos hL0 hLN (by norm_num : (-(1 / 8 : ℝ)) ≤ 0)
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C * (m : ℝ))).trans_eq (by ring)
  have hM : M ≤ (C * L ^ (-(1 / 8 : ℝ))) * K := hmass' K le_rfl hKN
  have hE : E ≤ 82 * C / L ^ (1 / 50 : ℝ) := by
    have hh := reciprocal_tail_of_prefix (fun d => ‖halaszUnitCorrection g d‖)
      (fun _ => norm_nonneg _) hK hKJ (by positivity) hmass'
    change E ≤ 2 * (C * L ^ (-(1 / 8 : ℝ))) * J at hh
    calc
      _ ≤ 2 * (C * L ^ (-(1 / 8 : ℝ))) * (41 * Real.log L) :=
        hh.trans (mul_le_mul_of_nonneg_left hJ (by positivity))
      _ = 82 * C * (Real.log L * L ^ (-(1 / 8 : ℝ))) := by ring
      _ ≤ _ := by
        rw [show 82 * C / L ^ (1 / 50 : ℝ) = 82 * C * (1 / L ^ (1 / 50 : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left hLogDecay (by positivity)
  have hbound : (∑ n ∈ Ioc A N, ‖backwardMean a K n‖) ≤
      (N : ℝ) * ((747 * C + 1) / L ^ (1 / 50 : ℝ)) := by
    have hKX : K ≤ ⌊X⌋₊ := by change K ≤ A; omega
    have hNX : ⌊2 * X⌋₊ ≤ N := Nat.floor_mono (by linarith)
    have hm := unit_backwardMean_mass g hgm hg₁ hg (X := X) (B := N) hX hNX hK hKX K
    change (∑ n ∈ Ioc A N, ‖backwardMean a K n‖) ≤
      (N : ℝ) * (M / K + 2 / X * (M + N * E) + 1 / X + E) at hm
    have hMbase : M ≤ C / L ^ (1 / 50 : ℝ) * K := hM.trans (by
      rw [show C / L ^ (1 / 50 : ℝ) = C * (1 / L ^ (1 / 50 : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDecay hC.le) hKr.le)
    have hMK : M / (K : ℝ) ≤ C / L ^ (1 / 50 : ℝ) := (div_le_iff₀ hKr).mpr hMbase
    have hMX : M ≤ C / L ^ (1 / 50 : ℝ) * X := by
      apply hMbase.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hKhi.trans (div_le_self hX0.le (one_le_pow₀ hL))
    have hEX : (N : ℝ) * E ≤ 4 * X * (82 * C / L ^ (1 / 50 : ℝ)) :=
      mul_le_mul hNL hE (sum_nonneg (fun _ _ => by positivity)) (by positivity)
    have hh := mul_le_mul_of_nonneg_left (add_le_add hMX hEX)
      (show 0 ≤ 2 / X by positivity)
    have hcalc : 2 / X * (C / L ^ (1 / 50 : ℝ) * X + 4 * X * (82 * C / L ^ (1 / 50 : ℝ))) =
        658 * C / L ^ (1 / 50 : ℝ) := by field_simp; ring
    rw [hcalc] at hh
    apply hm.trans
    apply mul_le_mul_of_nonneg_left _ hN₀.le
    have hp : 0 ≤ C / L ^ (1 / 50 : ℝ) := by positivity
    calc
      _ ≤ C / L ^ (1 / 50 : ℝ) + 658 * C / L ^ (1 / 50 : ℝ) +
          1 / L ^ (1 / 50 : ℝ) + 82 * C / L ^ (1 / 50 : ℝ) := by
        exact add_le_add (add_le_add (add_le_add hMK hh) hInv) hE
      _ ≤ _ := by rw [add_div]; nlinarith only [hp,
        show 658 * C / L ^ (1 / 50 : ℝ) = 658 * (C / L ^ (1 / 50 : ℝ)) by ring,
        show 82 * C / L ^ (1 / 50 : ℝ) = 82 * (C / L ^ (1 / 50 : ℝ)) by ring,
        show 747 * C / L ^ (1 / 50 : ℝ) = 747 * (C / L ^ (1 / 50 : ℝ)) by ring]
  have hT0 : 0 < T := by unfold T; positivity
  have hs := mellin_low_energy_of_backwardMean a hA hAN hNA hK hKA (by norm_num) ha hT0
  have hdiff : 4 * T * (24 * 3 * (1 + T) * (K : ℝ) / A) ^ 2 ≤ A₀ / L ^ (1 / 50 : ℝ) := by
    have hKA' : (K : ℝ) / A ≤ 2 / L ^ 16 := by
      calc
        _ ≤ (X / L ^ 16) / (X / 2) := by gcongr
        _ = _ := by field_simp
    have hT' : 1 + T ≤ 258 * L ^ 8 := by linarith [one_le_pow₀ hL (n := 8)]
    calc
      _ = 4 * T * (72 * (1 + T) * ((K : ℝ) / A)) ^ 2 := by ring
      _ ≤ 4 * (257 * L ^ 8) * (72 * (258 * L ^ 8) * (2 / L ^ 16)) ^ 2 := by gcongr
      _ = A₀ / L ^ 8 := by unfold A₀; field_simp; ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by unfold A₀; positivity) (Real.rpow_pos_of_pos hL0 _)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hBterm : 16 * Real.exp 1 * (T + (N : ℝ)) * 3 / (A : ℝ) ^ 2 *
        (∑ n ∈ Ioc A N, ‖backwardMean a K n‖) ≤ A₁ / L ^ (1 / 50 : ℝ) := by
    have hNAr : (N : ℝ) ≤ 5 * A := by exact_mod_cast hNA
    calc
      _ ≤ 16 * Real.exp 1 * (2 * (5 * (A : ℝ))) * 3 / (A : ℝ) ^ 2 *
          (5 * (A : ℝ) * ((747 * C + 1) / L ^ (1 / 50 : ℝ))) := by
        apply mul_le_mul _ (hbound.trans (by gcongr)) (sum_nonneg (fun _ _ => norm_nonneg _))
          (by positivity)
        gcongr
        linarith
      _ = _ := by unfold A₁; field_simp; ring
  have henergy : (∫ u in -T..T, ‖angularMellinPolynomial (Ioc A N) a u‖ ^ 2) ≤
      (A₀ + A₁) / L ^ (1 / 50 : ℝ) :=
    hs.trans ((add_le_add hdiff hBterm).trans_eq (by ring))
  have hc : c = shortMean (fun n => f n * halaszPowerPhase t n) X X := by
    simp only [halaszPowerPhase_eq_conj_twist]
    rfl
  change (∫ u in t - T..t + T, ‖angularMellinPolynomial (Ioc A N)
    (centeredCoefficient f t (shortMean _ X X)) u‖ ^ 2) ≤ _
  rw [← hc]
  simp_rw [centered_mellin_translate, norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num, div_pow]
  rw [intervalIntegral.integral_div]
  change (∫ u in t - T..t + T, ‖angularMellinPolynomial (Ioc A N) a (u - t)‖ ^ 2) /
    (3 : ℝ) ^ 2 ≤ _
  rw [intervalIntegral.integral_comp_sub_right
    (f := fun u => ‖angularMellinPolynomial (Ioc A N) a u‖ ^ 2) t,
    show t - T - t = -T by ring, add_sub_cancel_left]
  exact (div_le_self (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _))
    (by norm_num)).trans henergy

end

end MrtShortVariance
