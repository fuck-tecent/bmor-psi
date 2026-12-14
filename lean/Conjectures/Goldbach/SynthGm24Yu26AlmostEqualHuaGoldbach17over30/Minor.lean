import Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30.Base
import Conjectures.Goldbach.HardyLittlewood1922WaringAsymptoticMajorMinor.HuaMoment

open Filter Finset MeasureTheory
open scoped Topology
open scoped Classical ENNReal

noncomputable section

namespace YuAlmostEqual

private theorem wave_eq_vmv (x : ℝ) :
    wave x = AnalyticNumberTheory.ExponentialSums.hlWaring_vmvE x := by
  unfold wave AnalyticNumberTheory.ExponentialSums.hlWaring_vmvE
  push_cast <;> rfl

private theorem star_wave (x : ℝ) : starRingEnd ℂ (wave x) = wave (-x) := by
  change star (wave x) = wave (-x)
  simpa only [wave_eq_vmv] using AnalyticNumberTheory.ExponentialSums.hlWaring_star_vmvE x

private theorem wave_orthogonal (b : ℝ) (n : ℤ) :
    (∫ x in b..b + 1, wave ((n : ℝ) * x)) = if n = 0 then 1 else 0 := by
  rw [(wave_periodic_mul n).intervalIntegral_add_eq b 0, zero_add]
  simpa only [wave_eq_vmv] using
    AnalyticNumberTheory.ExponentialSums.hlWaring_intervalIntegral_vmvE_int n

private theorem wave_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    wave (∑ i ∈ S, f i) = ∏ i ∈ S, wave (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [wave]
  | insert a S ha ih => rw [sum_insert ha, prod_insert ha, wave_add, ih]

private def winding {ι : Type*} (S : Finset ι) (f : ι → ℤ) (x : ℝ) : ℂ :=
  ∑ i ∈ S, wave ((f i : ℝ) * x)

private theorem winding_cross {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (f : ι → ℤ) (g : κ → ℤ) (b : ℝ) :
    (∫ x in b..b + 1, winding S f x * starRingEnd ℂ (winding T g x)) =
      ∑ i ∈ S, ∑ j ∈ T, if f i = g j then (1 : ℂ) else 0 := by
  have hterm (n : ℤ) : Continuous (fun x : ℝ => wave ((n : ℝ) * x)) :=
    continuous_wave.comp (by fun_prop)
  have hexpand (x : ℝ) :
      winding S f x * starRingEnd ℂ (winding T g x) =
        ∑ i ∈ S, ∑ j ∈ T, wave (((f i - g j : ℤ) : ℝ) * x) := by
    unfold winding
    rw [map_sum, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [star_wave, ← wave_add]
    congr 1
    push_cast
    ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · exact sum_congr rfl fun j _ => by simp only [wave_orthogonal, sub_eq_zero]
    · exact fun j _ => (hterm _).intervalIntegrable _ _
  · intro i _
    exact (continuous_finsetSum _ fun j _ => hterm _).intervalIntegrable _ _

private theorem winding_power {ι : Type*} (S : Finset ι) (f : ι → ℤ)
    (m : ℕ) (x : ℝ) :
    winding S f x ^ m =
      winding (Fintype.piFinset fun _ : Fin m => S) (fun u => ∑ i, f (u i)) x := by
  unfold winding
  rw [Finset.sum_pow']
  refine sum_congr rfl fun u _ => ?_
  rw [← wave_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul]

private theorem winding_moment {ι : Type*} (S : Finset ι) (f : ι → ℤ) (m : ℕ) (b : ℝ) :
    (∫ x in b..b + 1, ‖winding S f x‖ ^ (2 * m)) =
      ∑ u ∈ (Fintype.piFinset fun _ : Fin m => S),
        ∑ v ∈ (Fintype.piFinset fun _ : Fin m => S),
          if (∑ i, f (u i)) = ∑ i, f (v i) then (1 : ℝ) else 0 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hpoint (x : ℝ) :
      ((‖winding S f x‖ ^ (2 * m) : ℝ) : ℂ) =
        winding (Fintype.piFinset fun _ : Fin m => S) (fun u => ∑ i, f (u i)) x *
          starRingEnd ℂ (winding (Fintype.piFinset fun _ : Fin m => S)
            (fun u => ∑ i, f (u i)) x) := by
    rw [mul_comm 2 m, pow_mul, ← norm_pow]
    rw [AnalyticNumberTheory.ExponentialSums.hlWaring_vmv_norm_sq_eq_mul_star,
      winding_power]
    rfl
  simp_rw [hpoint]
  rw [winding_cross]
  push_cast
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

theorem primeSum_secondMoment (L R : ℕ) (b : ℝ) :
    (∫ x in b..b + 1, ‖primeSum L R x‖ ^ 2) ≤ ((R - L : ℕ) : ℝ) := by
  let S := (Ioc L R).filter Nat.Prime
  have hpoint (x : ℝ) :
      ((‖primeSum L R x‖ ^ 2 : ℝ) : ℂ) =
        winding S Int.ofNat x * starRingEnd ℂ (winding S Int.ofNat x) := by
    have hsum : primeSum L R x = winding S Int.ofNat x := by
      simp [primeSum, winding, S]
    rw [hsum, AnalyticNumberTheory.ExponentialSums.hlWaring_vmv_norm_sq_eq_mul_star]
    rfl
  have heq : (∫ x in b..b + 1, ‖primeSum L R x‖ ^ 2) = (S.card : ℝ) := by
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hpoint]
    rw [winding_cross]
    have hsum (i : ℕ) (hi : i ∈ S) :
        (∑ j ∈ S, if Int.ofNat i = Int.ofNat j then (1 : ℂ) else 0) = 1 := by
      rw [sum_eq_single_of_mem i hi]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
    rw [sum_congr rfl hsum]
    simp
  rw [heq]
  exact_mod_cast (card_filter_le _ _).trans (by simp)

theorem polynomialSum_hua (k : ℕ) (_hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℕ) (b : ℝ),
      (∫ x in b..b + 1, ‖polynomialSum k P x‖ ^ (2 ^ k : ℕ)) ≤
        C * (P : ℝ) ^ (((2 ^ k : ℕ) : ℝ) - (k : ℝ) + ε) := by
  obtain ⟨C, hC, hbound⟩ := AnalyticNumberTheory.ExponentialSums.hua_lemma k hε
  refine ⟨C, hC, fun P b => ?_⟩
  let S : Finset ℕ := Icc 1 P
  let T : Finset ℕ := S.filter Nat.Prime
  let m := 2 ^ (k - 1)
  let f : ℕ → ℤ := fun n => (n : ℤ) ^ k
  let g : ℕ → ℤ := fun n => (2 : ℤ) ^ k * f n
  let c : ℤ := (2 : ℤ) ^ k
  have hc : 0 < c := by dsimp [c]; positivity
  have hm : (2 : ℕ) ^ k = 2 * m := by
    change (2 : ℕ) ^ k = 2 * 2 ^ (k - 1)
    conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ']
  have hT (x : ℝ) : polynomialSum k P x = winding T g x := by
    unfold polynomialSum winding T S g f
    refine sum_congr rfl fun n _ => ?_
    congr 2
    push_cast
    rw [mul_pow]
  have hS (x : ℝ) : winding S f x =
      ∑ n ∈ Icc 1 P, Complex.exp (2 * Real.pi * (x * (n : ℝ) ^ k) * Complex.I) := by
    unfold winding S f
    refine sum_congr rfl fun n _ => ?_
    rw [wave_eq_vmv]
    unfold AnalyticNumberTheory.ExponentialSums.hlWaring_vmvE
    congr 1
    push_cast
    ring
  have hscale (u v : Fin m → ℕ) :
      ((∑ i, g (u i)) = ∑ i, g (v i)) ↔ ((∑ i, f (u i)) = ∑ i, f (v i)) := by
    change (∑ i, c * f (u i)) = (∑ i, c * f (v i)) ↔ _
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_right_inj' hc.ne']
  have hsub : (Fintype.piFinset fun _ : Fin m => T) ⊆
      (Fintype.piFinset fun _ : Fin m => S) := by
    intro u hu
    exact Fintype.mem_piFinset.mpr fun i =>
      (Finset.filter_subset _ _) (Fintype.mem_piFinset.mp hu i)
  calc
    (∫ x in b..b + 1, ‖polynomialSum k P x‖ ^ (2 ^ k : ℕ)) ≤
        ∫ x in (0 : ℝ)..1, ‖winding S f x‖ ^ (2 ^ k : ℕ) := by
      simp_rw [hT, hm]
      have hfull := winding_moment S f m 0
      rw [zero_add] at hfull
      rw [winding_moment, hfull]
      simp_rw [hscale]
      let W (u v : Fin m → ℕ) : ℝ := if (∑ i, f (u i)) = ∑ i, f (v i) then 1 else 0
      have hW (u v : Fin m → ℕ) : 0 ≤ W u v := by
        unfold W
        split_ifs <;> norm_num
      let U := Fintype.piFinset fun _ : Fin m => T
      let V := Fintype.piFinset fun _ : Fin m => S
      change (∑ u ∈ U, ∑ v ∈ U, W u v) ≤ ∑ u ∈ V, ∑ v ∈ V, W u v
      calc
        _ ≤ ∑ u ∈ U, ∑ v ∈ V, W u v :=
          sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hW u v)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => sum_nonneg fun v _ => hW u v)
    _ ≤ C * (P : ℝ) ^ (((2 ^ k : ℕ) : ℝ) - (k : ℝ) + ε) := by
      simpa only [hS, Nat.cast_pow, Nat.cast_ofNat] using hbound P

private theorem compact_memLp (b : ℝ) (A : Set ℝ) (hA : MeasurableSet A)
    (hsub : A ⊆ Set.Ioc b (b + 1)) (f : ℝ → ℝ) (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict A) := by
  have hfinite : volume A < ⊤ :=
    (measure_mono hsub).trans_lt measure_Ioc_lt_top
  letI : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hfinite.ne
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (hf.norm.continuousOn : ContinuousOn (fun x => ‖f x‖) (Set.Icc b (b + 1)))
  have htop : MemLp f ⊤ (volume.restrict A) := by
    apply memLp_top_of_bound hf.aestronglyMeasurable M
    filter_upwards [ae_restrict_mem hA] with x hx
    exact hM ⟨x, Set.Ioc_subset_Icc_self (hsub hx), rfl⟩
  exact htop.mono_exponent le_top

theorem minor_integral (k : ℕ) (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L R P : ℕ) (b B : ℝ) (A : Set ℝ) (v : ℤ),
      MeasurableSet A → A ⊆ Set.Ioc b (b + 1) → 0 ≤ B →
      (∀ x ∈ A, ‖primeSum L R x‖ ≤ B) →
      let s : ℝ := ((2 ^ k : ℕ) : ℝ)
      ‖∫ x in A, (primeSum L R x) ^ 2 * polynomialSum k P x * wave ((v : ℝ) * x)‖ ≤
        B ^ (2 / s) * ((R - L : ℕ) : ℝ) ^ (1 - 1 / s) *
          (C * (P : ℝ) ^ (s - (k : ℝ) + ε)) ^ (1 / s) := by
  obtain ⟨C, hC, hHua⟩ := polynomialSum_hua k hk hε
  refine ⟨C, hC, fun L R P b B A v hA hsub hB hpoint => ?_⟩
  dsimp only
  let s : ℝ := ((2 ^ k : ℕ) : ℝ)
  let r : ℝ := s / (s - 1)
  let S : ℝ → ℝ := fun x => ‖primeSum L R x‖
  let T : ℝ → ℝ := fun x => ‖polynomialSum k P x‖
  have hs : 1 < s := by
    dsimp [s]
    exact_mod_cast (show 1 < (2 : ℕ) ^ k from one_lt_pow₀ (by norm_num) (by omega))
  have hsr : s.HolderConjugate r := (Real.holderConjugate_iff_eq_conjExponent hs).2 rfl
  have hr : 1 < r := hsr.symm.lt
  have hinv : 1 / r = 1 - 1 / s := by
    have h := (Real.holderConjugate_iff.mp hsr).2
    simp only [one_div] at *
    linarith
  have hExp : 2 * (r - 1) * (1 / r) = 2 / s := by
    have hr0 : r ≠ 0 := by linarith
    have h : 2 * r * (1 / r) = 2 := by field_simp [hr0]
    rw [mul_sub, mul_one, sub_mul, h, hinv]
    ring
  have hcS : Continuous S := (continuous_primeSum L R).norm
  have hcT : Continuous T := (continuous_polynomialSum k P).norm
  have hS2 : (∫ x in A, S x ^ 2) ≤ ((R - L : ℕ) : ℝ) := by
    apply le_trans _ (primeSum_secondMoment L R b)
    rw [intervalIntegral.integral_of_le (show b ≤ b + 1 by linarith)]
    exact integral_mono_measure (Measure.restrict_mono hsub le_rfl)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((hcS.pow 2).intervalIntegrable b (b + 1)).1
  have hT : (∫ x in A, T x ^ s) ≤ C * (P : ℝ) ^ (s - (k : ℝ) + ε) := by
    simp_rw [show ∀ x, T x ^ s = T x ^ (2 ^ k : ℕ) from
      fun x => Real.rpow_natCast (T x) _]
    apply le_trans _ (hHua P b)
    rw [intervalIntegral.integral_of_le (show b ≤ b + 1 by linarith)]
    exact integral_mono_measure (Measure.restrict_mono hsub le_rfl)
      (Filter.Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) _)
      ((hcT.pow _).intervalIntegrable b (b + 1)).1
  have lpS := compact_memLp b A hA hsub (fun x => S x ^ 2) (hcS.pow 2) (ENNReal.ofReal r)
  have lpT := compact_memLp b A hA hsub T hcT (ENNReal.ofReal s)
  have hSH : (∫ x in A, (S x ^ (2 : ℕ)) ^ r) ≤
      B ^ (2 * (r - 1)) * ((R - L : ℕ) : ℝ) := by
    have hr₀ : 0 ≤ r := by linarith
    have hcPow : Continuous (fun x => (S x ^ (2 : ℕ)) ^ r) :=
      (Real.continuous_rpow_const hr₀).comp (hcS.pow 2)
    have hmon : (∫ x in A, (S x ^ (2 : ℕ)) ^ r) ≤
        ∫ x in A, B ^ (2 * (r - 1)) * S x ^ 2 := by
      refine setIntegral_mono_on
        ((hcPow.intervalIntegrable b (b + 1)).1.mono_set hsub)
        (((continuous_const.mul (hcS.pow 2)).intervalIntegrable b (b + 1)).1.mono_set hsub)
        hA fun x hx => ?_
      have hSx : 0 ≤ S x := norm_nonneg _
      have heq : (S x ^ (2 : ℕ)) ^ r =
          S x ^ (2 * (r - 1)) * S x ^ (2 : ℕ) := by
        calc
          _ = S x ^ ((2 : ℝ) * r) := by
            simpa only [Nat.cast_ofNat] using (Real.rpow_natCast_mul hSx 2 r).symm
          _ = _ := by
            rw [show (2 : ℝ) * r = 2 * (r - 1) + 2 by ring,
              Real.rpow_add_of_nonneg hSx (by linarith) (by norm_num : (0 : ℝ) ≤ 2)]
            have hc : S x ^ (2 : ℝ) = S x ^ (2 : ℕ) := by
              simpa only [Nat.cast_ofNat] using Real.rpow_natCast (S x) 2
            rw [hc]
      rw [heq]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hSx (hpoint x hx) (by linarith))
        (sq_nonneg _)
    rw [integral_const_mul] at hmon
    exact hmon.trans (mul_le_mul_of_nonneg_left hS2 (Real.rpow_nonneg hB _))
  have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg hsr.symm
    (Filter.Eventually.of_forall fun x => sq_nonneg (S x))
    (Filter.Eventually.of_forall fun x => norm_nonneg (polynomialSum k P x)) lpS lpT
  have hnonS : 0 ≤ ∫ x in A, (S x ^ (2 : ℕ)) ^ r :=
    integral_nonneg fun _ => Real.rpow_nonneg (sq_nonneg _) _
  have hnonT : 0 ≤ ∫ x in A, T x ^ s :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  calc
    _ ≤ ∫ x in A, S x ^ 2 * T x := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp only [norm_mul, norm_pow, norm_wave, mul_one, S, T]
    _ ≤ _ := hhol
    _ ≤ (B ^ (2 * (r - 1)) * ((R - L : ℕ) : ℝ)) ^ (1 / r) *
        (C * (P : ℝ) ^ (s - (k : ℝ) + ε)) ^ (1 / s) :=
      mul_le_mul
        (Real.rpow_le_rpow hnonS hSH (by positivity))
        (Real.rpow_le_rpow hnonT hT (by positivity))
        (Real.rpow_nonneg hnonT _)
        (Real.rpow_nonneg (by positivity) _)
    _ = _ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hB _) (Nat.cast_nonneg _),
        ← Real.rpow_mul hB, hExp, hinv]

theorem eventually_prime_mass :
    ∀ᶠ P : ℕ in atTop, (P : ℝ) / (2 * Real.log (P : ℝ)) ≤
      (((Icc 1 P).filter Nat.Prime).card : ℝ) := by
  have hnz : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  have hlim := (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp Nat.isEquivalent_primeCounting
  have hlarge : ∀ᶠ x : ℝ in atTop,
      (1 / 2 : ℝ) < (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) :=
    hlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hlarge
  refine eventually_atTop.mpr ⟨max 2 ⌈M⌉₊, fun P hP => ?_⟩
  have hPM : M ≤ (P : ℝ) := (Nat.le_ceil M).trans
    (by exact_mod_cast (le_max_right 2 ⌈M⌉₊).trans hP)
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast (le_max_left 2 ⌈M⌉₊).trans hP
  have hlog : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  have hquot : 0 < (P : ℝ) / Real.log (P : ℝ) := div_pos (by linarith) hlog
  have ht := hM (P : ℝ) hPM
  rw [Nat.floor_natCast] at ht
  have hp := (lt_div_iff₀ hquot).mp ht
  have hset : (Icc 1 P).filter Nat.Prime = P.primesLE := by
    ext p
    rw [mem_filter, mem_Icc, Nat.mem_primesLE]
    constructor
    · exact fun h => ⟨h.1.2, h.2⟩
    · exact fun h => ⟨⟨h.2.one_lt.le, h.1⟩, h.2⟩
  rw [hset, Nat.primesLE_card_eq_primeCounting]
  convert hp.le using 1 <;> field_simp [hlog.ne'] <;> ring

end YuAlmostEqual
