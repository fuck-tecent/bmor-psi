import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.Archive.SiftedRestrictionCore
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.CriticalScale

open Finset Real Filter Erdos12Proof KcWPM
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase unitMean)

noncomputable section

namespace KcCriticalRestriction

private def weight (M : ℕ) (W : ℝ) (n : ℕ) :=
  bumpW ((M : ℝ)/2) W n * KcNPS.w n

private theorem weight_nn (M n : ℕ) (W : ℝ) : 0 ≤ weight M W n := by
  apply mul_nonneg (bump_nonneg _)
  dsimp [KcNPS.w]
  split_ifs with hp
  · exact log_nonneg (by exact_mod_cast hp.one_le)
  · exact le_rfl

private theorem mass : ∃ A : ℝ, 0 < A ∧ ∀ (M : ℕ) (W : ℝ),
    Even M → 32 ≤ (M : ℝ) → 1 ≤ W → sqrt M ≤ W → sqrt M*log (3*(M:ℝ)) ≤ W →
    W ≤ (M:ℝ)/10 → ∑ n ∈ winI M W, weight M W n ≤ A*W := by
  obtain ⟨c,hc,H⟩ := smoothed_rational_approx
  refine ⟨3+2*c, by linarith, ?_⟩
  intro M W hEven hM hW hs hsc hupper
  have h := H M 1 0 W 0 hEven hM ((sqrt_le_sqrt (by linarith)).trans hs) hupper
    (by decide) (by norm_num; linarith) (by decide) (by norm_num)
  have h1 : unitMean 1 0 = 1 := by norm_num [unitMean, phase]
  rw [h1] at h
  norm_num at h
  have hx : 0 ≤ ∑ n ∈ winI M W, weight M W n := sum_nonneg fun n _ => weight_nn _ _ _
  have he : WΦ M W 0 = ((∑ n ∈ winI M W, weight M W n : ℝ) : ℂ) := by
    simp only [WΦ, mul_zero, zero_mul, phase, Complex.ofReal_zero, Complex.exp_zero, mul_one,
      Complex.ofReal_sum, weight]
  have hn : ‖WΦ M W 0‖ = ∑ n ∈ winI M W, weight M W n := by
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
  rw [← hn]
  refine (norm_le_norm_add_norm_sub' _ (VΦ M W 0)).trans ((add_le_add (norm_VΦ_le M hW 0) h).trans ?_)
  have hl : 1 ≤ log (3*(M:ℝ)) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith [Real.exp_one_lt_d9]
  have hm := log_le_log (by linarith : 0 < (M:ℝ)) (show (M:ℝ) ≤ 3*M by linarith)
  have hq := mul_le_mul_of_nonneg_left (show log M+1 ≤ 2*log (3*(M:ℝ)) by linarith)
    (mul_nonneg hc.le (sqrt_nonneg (M:ℝ)))
  nlinarith [mul_le_mul_of_nonneg_left hsc hc.le]

private def primeWindow (M : ℕ) (W : ℝ) : Finset ℕ := (winI M W).filter Nat.Prime

private def indices (M : ℕ) (W : ℝ) : Finset ℤ :=
  (primeWindow M W).image (fun n : ℕ => (n : ℤ))

private theorem as_fourier (M : ℕ) (W x : ℝ) :
    finiteFourierSum (indices M W) (fun n => ((weight M W n.toNat : ℝ) : ℂ)) x =
      WΦ M W x := by
  classical
  unfold finiteFourierSum indices WΦ
  rw [sum_image (by intro a _ b _ hab; exact Int.ofNat_inj.mp hab)]
  unfold primeWindow
  rw [sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hp : n.Prime
  · simp only [hp,ite_true,Int.toNat_natCast,weight]
    congr 1
    unfold unitExp phase
    congr 1
    push_cast
    ring
  · simp only [hp,ite_false, KcNPS.w,mul_zero,Complex.ofReal_zero,zero_mul]

private theorem win_bounds (M : ℕ) (W : ℝ) (hW : 1 ≤ W) (hsmall : W ≤ (M:ℝ)/10)
    {n : ℕ} (hn : n ∈ winI M W) : W < (n:ℝ) ∧ (n:ℝ) ≤ M := by
  have hF := Nat.floor_le (show 0 ≤ W by linarith)
  have m1 : M ≤ 2*(M/2)+1 := by omega
  have m2 : 2*(M/2) ≤ M := by omega
  have r1 : (M:ℝ) ≤ 2*(M/2:ℕ)+1 := by exact_mod_cast m1
  have r2 : (2:ℝ)*(M/2:ℕ) ≤ M := by exact_mod_cast m2
  obtain ⟨hl,hh⟩ := mem_Icc.mp hn
  have l : M/2 ≤ n+⌊W⌋₊ := by omega
  have l' : (M/2:ℕ) ≤ (n:ℝ)+⌊W⌋₊ := by exact_mod_cast l
  have r' : (n:ℝ) ≤ (M/2:ℕ)+ (⌊W⌋₊:ℝ) := by exact_mod_cast hh
  constructor <;> linarith

theorem window_integral (v : ℝ) (hv : 2 < v) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ℕ) (W : ℝ), Even M → 32 ≤ (M:ℝ) →
      roughSieveThreshold ≤ W → 1 ≤ W → sqrt M ≤ W →
      sqrt M*log (3*(M:ℝ)) ≤ W → W ≤ (M:ℝ)/10 →
      (∫ x in (0:ℝ)..1, ‖WΦ M W x‖^v) ≤ K*W^(v-1) := by
  classical
  obtain ⟨A,hA,H⟩ := mass
  let B := 2*A
  let K := restrictionMomentConstant v * (2*B/(fullSieveDensityConstant/8))^(v/2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : 0 < K := by
    dsimp [K]
    exact mul_pos (restrictionMomentConstant_pos hv)
      (Real.rpow_pos_of_pos (div_pos (by positivity) (by linarith [fullSieveDensityConstant_pos])) _)
  refine ⟨K*4^(v-1), by positivity, ?_⟩
  intro M W he hM hD hW hs hsc hsmall
  let k := 2*⌊W⌋₊+2
  let L := (M/2-⌊W⌋₊ : ℕ)
  let b := fun n : ℤ => ((weight M W n.toNat : ℝ) : ℂ)
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hf := Nat.floor_le (show 0 ≤ W by linarith)
  have hg := Nat.lt_floor_add_one W
  have hkW : W ≤ k := by dsimp [k]; push_cast; linarith [(Nat.cast_nonneg ⌊W⌋₊ : (0:ℝ) ≤ ⌊W⌋₊)]
  have hk4 : (k:ℝ) ≤ 4*W := by dsimp [k]; push_cast; linarith
  have hlog := log_nonneg hW
  have hlogM : log M ≤ 2*log W := by
    have hM' := Real.sq_sqrt (Nat.cast_nonneg M)
    have hh := pow_le_pow_left₀ (sqrt_nonneg _) hs 2
    have H' := log_le_log (by linarith : 0 < (M:ℝ)) (show (M:ℝ) ≤ W^2 by linarith)
    simpa only [log_pow, Nat.cast_ofNat] using H'
  have hI : ∀ n ∈ indices M W, (L:ℝ) ≤ n ∧ (n:ℝ) ≤ L+k := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨hm,-⟩ := mem_filter.mp hm
    obtain ⟨l,h⟩ := mem_Icc.mp hm
    have hh : m ≤ L+k := by dsimp [L,k]; omega
    exact ⟨by exact_mod_cast l, by exact_mod_cast hh⟩
  have hsift : ∀ n ∈ indices M W, ∀ p ∈ primesThrough W, (n : ZMod p) ≠ 0 := by
    intro n hn p hp hnz
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨hi,hp'⟩ := mem_filter.mp hm
    obtain ⟨hpr,hpW⟩ := (mem_primesThrough (by linarith : 0 ≤ W)).mp hp
    have hdvd := (ZMod.natCast_eq_zero_iff m p).mp (by simpa only [Int.cast_natCast] using hnz)
    have heq := (Nat.prime_dvd_prime_iff_eq hpr hp').mp hdvd
    rw [heq] at hpW
    exact (win_bounds M W hW hsmall hi).1.not_ge hpW
  have hen : coefficientEnergy (indices M W) b ≤ B*k*log W := by
    unfold coefficientEnergy indices
    rw [sum_image (by intro a _ b _ hab; exact Int.ofNat_inj.mp hab)]
    calc
      _ ≤ ∑ n ∈ primeWindow M W, (2*log W)*weight M W n := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hi,hp⟩ := mem_filter.mp hn
        have hn' := (win_bounds M W hW hsmall hi).2
        have hl := Real.log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < n) hn'
        have hw : weight M W n ≤ 2*log W := by
          unfold weight
          simp only [KcNPS.w,hp,ite_true]
          have hp0 := Real.log_nonneg (by exact_mod_cast hp.one_le : (1:ℝ) ≤ n)
          exact (mul_le_of_le_one_left hp0 (bump_le_one _)).trans (hl.trans hlogM)
        simp only [b, Int.toNat_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nn _ _ _),pow_two]
        exact mul_le_mul_of_nonneg_right hw (weight_nn _ _ _)
      _ ≤ (2*log W)*∑ n ∈ winI M W, weight M W n := by
        rw [mul_sum]
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro n _ _
        exact mul_nonneg (by positivity) (weight_nn _ _ _)
      _ ≤ _ := by
        have hb := mul_le_mul_of_nonneg_left (H M W he hM hW hs hsc hsmall) (show 0 ≤ 2*log W by positivity)
        have hwk := mul_le_mul_of_nonneg_right hkW (mul_nonneg hA.le hlog)
        dsimp only [B]
        linarith [show 2*log W*(A*W)=2*(W*(A*log W)) by ring,
          show 2*A*k*log W=2*((k:ℝ)*(A*log W)) by ring]
  have bound := KcNearContinuous.log_free_integral k hk hv hD hkW hB.le hI hsift hen
  simp_rw [show (fun n : ℤ => b n) = (fun n : ℤ => ((weight M W n.toNat : ℝ) : ℂ)) by rfl,
    as_fourier] at bound
  refine bound.trans ?_
  change K*(k:ℝ)^(v-1) ≤ (K*4^(v-1))*W^(v-1)
  rw [mul_assoc K, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by linarith)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hk4 (by linarith)) hK.le

theorem critical_integral (v : ℝ) (hv : 2 < v) :
    ∃ K : ℝ, 0 < K ∧ ∀ C : ℝ, 1 ≤ C → ∀ᶠ M : ℕ in atTop, Even M →
      let W := KcSqrtLogScale.width C M
      (∫ x in Set.Icc (0:ℝ) 1, ‖WΦ M W x‖^v) ≤ K*W^(v-1) := by
  obtain ⟨K,hK,H⟩ := window_integral v hv
  refine ⟨K,hK,?_⟩
  intro C hC
  have hw := tendsto_natCast_atTop_atTop.eventually (KcSqrtLogScale.eventually_width hC (by norm_num : (1:ℝ) ≤ 10))
  have hr := (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (max 1 roughSieveThreshold)
  filter_upwards [hw,hr,eventually_ge_atTop 32] with M hw hr hM he
  change sqrt M ≤ KcSqrtLogScale.width C M ∧ 10*KcSqrtLogScale.width C M ≤ M at hw
  change max 1 roughSieveThreshold ≤ sqrt M at hr
  have hM' : (32:ℝ) ≤ M := by exact_mod_cast hM
  have hlog : 0 ≤ log (3*(M:ℝ)) := log_nonneg (by linarith)
  have hsc : sqrt M*log (3*(M:ℝ)) ≤ KcSqrtLogScale.width C M := by
    dsimp only [KcSqrtLogScale.width]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sqrt_nonneg _) hC) hlog
  have h := H M _ he hM' (((le_max_right _ _).trans hr).trans hw.1)
    (((le_max_left _ _).trans hr).trans hw.1) hw.1 hsc (by linarith [hw.2])
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  dsimp only
  rwa [MeasureTheory.integral_Icc_eq_integral_Ioc]

end KcCriticalRestriction
