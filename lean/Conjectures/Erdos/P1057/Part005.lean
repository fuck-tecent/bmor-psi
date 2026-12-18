import Conjectures.Erdos.P1057.Part004

section
namespace Bounty
open scoped Topology BigOperators
section
open Finset MeasureTheory
open Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeBandHarmonic_bounds_of_counting {A B a b : ℝ}
    (hA : 1 < A) (hAB : A ≤ B)
    (hlower : ∀ t ∈ Set.Icc A B, a * t / Real.log t ≤ primeCountingReal t)
    (hupper : ∀ t ∈ Set.Icc A B, primeCountingReal t ≤ b * t / Real.log t) :
    a * (∫ t in A..B, 1 / (t * Real.log t)) - b / Real.log A ≤ primeBandHarmonic A B ∧
      primeBandHarmonic A B ≤
        b * (∫ t in A..B, 1 / (t * Real.log t)) + b / Real.log B := by
  have hA0 : 0 < A := lt_trans zero_lt_one hA
  have hB0 : 0 < B := hA0.trans_le hAB
  have hlogint : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t)) volume A B := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hAB]
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have ht1 : 1 < t := hA.trans_le ht.1
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht1)
    have hlog0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht1)
    have hprod0 : t * Real.log t ≠ 0 := mul_ne_zero ht0 hlog0
    fun_prop
  have hpiint := prime_counting_quotient_intervalIntegrable hA0 hAB
  have hloint :
      a * (∫ t in A..B, 1 / (t * Real.log t)) ≤
        ∫ t in A..B, primeCountingReal t / t^2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hAB (hlogint.const_mul a) hpiint
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (hA0.trans_le ht.1)
    have he : a * (1 / (t * Real.log t)) = (a * t / Real.log t) / t^2 := by
      field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (hlower t ht) (sq_nonneg t)
  have hupint :
      (∫ t in A..B, primeCountingReal t / t^2) ≤
        b * (∫ t in A..B, 1 / (t * Real.log t)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hAB hpiint (hlogint.const_mul b)
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (hA0.trans_le ht.1)
    have he : b * (1 / (t * Real.log t)) = (b * t / Real.log t) / t^2 := by
      field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (hupper t ht) (sq_nonneg t)
  have hleft : primeCountingReal A / A ≤ b / Real.log A := by
    apply (div_le_iff₀ hA0).mpr
    calc
      primeCountingReal A ≤ b * A / Real.log A := hupper A ⟨le_rfl, hAB⟩
      _ = (b / Real.log A) * A := by ring
  have hright : primeCountingReal B / B ≤ b / Real.log B := by
    apply (div_le_iff₀ hB0).mpr
    calc
      primeCountingReal B ≤ b * B / Real.log B := hupper B ⟨hAB, le_rfl⟩
      _ = (b / Real.log B) * B := by ring
  have hleft0 : 0 ≤ primeCountingReal A / A := div_nonneg (primeCountingReal_nonneg A) hA0.le
  have hright0 : 0 ≤ primeCountingReal B / B := div_nonneg (primeCountingReal_nonneg B) hB0.le
  rw [primeBandHarmonic_eq_abel hA0 hAB]
  constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeBandHarmonic_exp_bounds_of_counting {t lam a b : ℝ}
    (ht : 0 < t) (hlam : 1 ≤ lam)
    (hlower : ∀ u ∈ Set.Icc (Real.exp t) (Real.exp (lam * t)),
      a * u / Real.log u ≤ primeCountingReal u)
    (hupper : ∀ u ∈ Set.Icc (Real.exp t) (Real.exp (lam * t)),
      primeCountingReal u ≤ b * u / Real.log u) :
    a * Real.log lam - b / t ≤ primeBandHarmonic (Real.exp t) (Real.exp (lam * t)) ∧
      primeBandHarmonic (Real.exp t) (Real.exp (lam * t)) ≤
        b * Real.log lam + b / (lam * t) := by
  have h := primeBandHarmonic_bounds_of_counting (Real.one_lt_exp_iff.mpr ht)
    (Real.exp_le_exp.mpr (le_mul_of_one_le_left ht.le hlam)) hlower hupper
  simpa only [integral_one_div_mul_log_exp ht hlam, Real.log_exp] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_primeBandHarmonic_bounds_of_counting {a b lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlam : 1 < lam)
    (hcount : ∀ᶠ u : ℝ in atTop,
      a * u / Real.log u ≤ primeCountingReal u ∧
        primeCountingReal u ≤ b * u / Real.log u) :
    ∀ᶠ t : ℝ in atTop,
      a * Real.log lam / 2 ≤ primeBandHarmonic (Real.exp t) (Real.exp (lam * t)) ∧
        primeBandHarmonic (Real.exp t) (Real.exp (lam * t)) ≤ 2 * b * Real.log lam := by
  obtain ⟨u0, hu0⟩ := eventually_atTop.1 hcount
  have hlog : 0 < Real.log lam := Real.log_pos hlam
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop u0,
    eventually_ge_atTop (2 * b / (a * Real.log lam)),
    eventually_ge_atTop (1 / Real.log lam)] with t ht1 htu htl hth
  have ht : 0 < t := zero_lt_one.trans_le ht1
  have hu : u0 ≤ Real.exp t := htu.trans (by linarith [Real.add_one_le_exp t])
  have hband := primeBandHarmonic_exp_bounds_of_counting ht hlam.le
    (fun u hmem => (hu0 u (hu.trans hmem.1)).1)
    (fun u hmem => (hu0 u (hu.trans hmem.1)).2)
  have hlo : b / t ≤ a * Real.log lam / 2 := by
    have h := (div_le_iff₀ (mul_pos ha hlog)).mp htl
    apply (div_le_iff₀ ht).mpr
    nlinarith
  have hhi : b / (lam * t) ≤ b * Real.log lam := by
    have h := (div_le_iff₀ hlog).mp hth
    have hlt : t ≤ lam * t := le_mul_of_one_le_left ht.le hlam.le
    have hh : 1 ≤ Real.log lam * (lam * t) := by nlinarith
    apply (div_le_iff₀ (mul_pos (zero_lt_one.trans hlam) ht)).mpr
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hh)]
  constructor <;> linarith [hband.1, hband.2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_primeBandHarmonic_bounds {lam : ℝ} (hlam : 1 < lam) :
    ∀ᶠ t : ℝ in atTop,
      (Real.log 2 / 2) * Real.log lam / 2 ≤
        primeBandHarmonic (Real.exp t) (Real.exp (lam * t)) ∧
      primeBandHarmonic (Real.exp t) (Real.exp (lam * t)) ≤
        2 * (Real.log 4 + 1) * Real.log lam := by
  apply eventually_primeBandHarmonic_bounds_of_counting
    prime_counting_lower_constant_pos prime_counting_upper_constant_pos hlam
  exact eventually_primeCounting_chebyshev_bounds
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_primeBandHarmonic_bounds {lam : ℝ} (hlam : 1 < lam) :
    ∃ vmin vmax : ℝ, 0 < vmin ∧ 0 < vmax ∧ ∀ᶠ t : ℝ in atTop,
      vmin ≤ primeBandHarmonic (Real.exp t) (Real.exp (lam * t)) ∧
        primeBandHarmonic (Real.exp t) (Real.exp (lam * t)) ≤ vmax := by
  refine ⟨(Real.log 2 / 2) * Real.log lam / 2,
    2 * (Real.log 4 + 1) * Real.log lam, ?_, ?_, eventually_primeBandHarmonic_bounds hlam⟩
  · exact div_pos (mul_pos prime_counting_lower_constant_pos (Real.log_pos hlam)) (by norm_num)
  · exact mul_pos (mul_pos (by norm_num) prime_counting_upper_constant_pos) (Real.log_pos hlam)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_primeBandHarmonic_threshold {lam : ℝ} (hlam : 1 < lam) :
    ∃ vmin vmax t0 : ℝ, 0 < vmin ∧ 0 < vmax ∧ 0 < t0 ∧
      ∀ t : ℝ, t0 ≤ t →
        vmin ≤ primeBandHarmonic (Real.exp t) (Real.exp (lam * t)) ∧
          primeBandHarmonic (Real.exp t) (Real.exp (lam * t)) ≤ vmax := by
  obtain ⟨vmin, vmax, hvmin, hvmax, hevent⟩ := exists_primeBandHarmonic_bounds hlam
  obtain ⟨t0, ht0⟩ := eventually_atTop.1 hevent
  refine ⟨vmin, vmax, max 1 t0, hvmin, hvmax,
    zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro t ht
  exact ht0 t ((le_max_right _ _).trans ht)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeBand_subset_of_bounds {A B C D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hCA : C ≤ A) (hBD : B ≤ D) : primeBand A B ⊆ primeBand C D := by
  intro p hp
  obtain ⟨hp, hAp, hpB⟩ := (mem_primeBand_iff hA hB p).mp hp
  exact (mem_primeBand_iff hC hD p).mpr ⟨hp, hCA.trans_lt hAp, hpB.trans hBD⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem disjoint_primeBand_of_le {A B C D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hBC : B ≤ C) : Disjoint (primeBand A B) (primeBand C D) := by
  apply disjoint_left.mpr
  intro p hp hq
  have hpB := ((mem_primeBand_iff hA hB p).mp hp).2.2
  have hCp := ((mem_primeBand_iff hC hD p).mp hq).2.1
  exact (not_lt_of_ge (hpB.trans hBC)) hCp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def dyadicPrimeBand (s lower upper : ℝ) (j : ℕ) : Finset ℕ :=
  primeBand (Real.exp (lower * s / 2^j)) (Real.exp (upper * s / 2^j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_dyadicPrimeBand_iff (s lower upper : ℝ) (j p : ℕ) :
    p ∈ dyadicPrimeBand s lower upper j ↔
      p.Prime ∧ Real.exp (lower * s / 2^j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (upper * s / 2^j) := by
  exact mem_primeBand_iff (Real.exp_pos _).le (Real.exp_pos _).le p
section
variable
  {s lower upper : ℝ}
  {i j : ℕ}
  (hs : 0 ≤ s)
  (hlower : 0 ≤ lower)
  (hgap : upper ≤ 2 * lower)
  (hij : i < j)
include s lower upper i j hs hlower hgap hij
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_band_endpoint_le  :
    upper * s / 2^j ≤ lower * s / 2^i := by
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2^j)
    (by positivity : (0 : ℝ) < 2^i)).mpr
  have hp : (2 : ℝ)^(i+1) ≤ 2^j := pow_le_pow_right₀ (by norm_num) hij
  have hmul := mul_le_mul_of_nonneg_left hp (mul_nonneg hlower hs)
  have hbound := mul_le_mul_of_nonneg_right hgap (mul_nonneg hs (by positivity : (0 : ℝ) ≤ 2^i))
  rw [pow_succ] at hmul
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem disjoint_dyadicPrimeBand_of_lt  :
    Disjoint (dyadicPrimeBand s lower upper i) (dyadicPrimeBand s lower upper j) := by
  apply Disjoint.symm
  apply disjoint_primeBand_of_le (Real.exp_pos _).le (Real.exp_pos _).le
    (Real.exp_pos _).le (Real.exp_pos _).le
  exact Real.exp_le_exp.mpr (dyadic_band_endpoint_le hs hlower hgap hij)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pairwise_disjoint_dyadicPrimeBand {s lower upper : ℝ}
    (hs : 0 ≤ s) (hlower : 0 ≤ lower) (hgap : upper ≤ 2 * lower) :
    Pairwise (fun i j : ℕ => Disjoint (dyadicPrimeBand s lower upper i)
      (dyadicPrimeBand s lower upper j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact disjoint_dyadicPrimeBand_of_lt hs hlower hgap hij
  · exact (disjoint_dyadicPrimeBand_of_lt hs hlower hgap hji).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicPrimeBand_subset_of_bounds {s lower upper lower' upper' : ℝ} (j : ℕ)
    (hs : 0 ≤ s) (hlower : lower' ≤ lower) (hupper : upper ≤ upper') :
    dyadicPrimeBand s lower upper j ⊆ dyadicPrimeBand s lower' upper' j := by
  apply primeBand_subset_of_bounds (Real.exp_pos _).le (Real.exp_pos _).le
    (Real.exp_pos _).le (Real.exp_pos _).le
  · apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlower hs) (by positivity)
  · apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hupper hs) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem disjoint_dyadicPrimeBand_of_separated {s a b c d : ℝ} (j : ℕ)
    (hs : 0 ≤ s) (hbc : b ≤ c) :
    Disjoint (dyadicPrimeBand s a b j) (dyadicPrimeBand s c d j) := by
  apply disjoint_primeBand_of_le (Real.exp_pos _).le (Real.exp_pos _).le
    (Real.exp_pos _).le (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbc hs) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateQBand (s : ℝ) (j : ℕ) : Finset ℕ :=
  dyadicPrimeBand s 1 (6/5) j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidatePBand (s : ℝ) (j : ℕ) : Finset ℕ :=
  dyadicPrimeBand s (3/2) (9/5) j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidatePrimeBand (s : ℝ) (a : ℕ × Bool) : Finset ℕ :=
  if a.2 then candidatePBand s a.1 else candidateQBand s a.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidatePrimeBand_subset_outer {s : ℝ} (hs : 0 ≤ s) (a : ℕ × Bool) :
    candidatePrimeBand s a ⊆ dyadicPrimeBand s 1 (9/5) a.1 := by
  rcases a with ⟨j, u⟩
  cases u <;> simp only [candidatePrimeBand, Bool.false_eq_true, ↓reduceIte,
    candidateQBand, candidatePBand]
  · exact dyadicPrimeBand_subset_of_bounds j hs (by norm_num) (by norm_num)
  · exact dyadicPrimeBand_subset_of_bounds j hs (by norm_num) (by norm_num)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pairwise_disjoint_candidatePrimeBand {s : ℝ} (hs : 0 ≤ s) :
    Pairwise (fun a b : ℕ × Bool => Disjoint (candidatePrimeBand s a)
      (candidatePrimeBand s b)) := by
  intro a b hab
  by_cases h : a.1 = b.1
  · rcases a with ⟨i, u⟩
    rcases b with ⟨j, v⟩
    simp only at h
    subst j
    cases u <;> cases v
    · exact (hab rfl).elim
    · exact disjoint_dyadicPrimeBand_of_separated i hs (by norm_num)
    · exact (disjoint_dyadicPrimeBand_of_separated i hs (by norm_num : (6/5 : ℝ) ≤ 3/2)).symm
    · exact (hab rfl).elim
  · exact (pairwise_disjoint_dyadicPrimeBand hs (by norm_num) (by norm_num : (9/5 : ℝ) ≤ 2*1) h).mono
      (candidatePrimeBand_subset_outer hs a) (candidatePrimeBand_subset_outer hs b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem disjoint_candidatePBand_candidateQBand {s : ℝ} (hs : 0 ≤ s) (i j : ℕ) :
    Disjoint (candidatePBand s i) (candidateQBand s j) := by
  exact pairwise_disjoint_candidatePrimeBand hs
    (show (i, true) ≠ (j, false) by intro h; cases Prod.mk.inj h |>.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicPrimeBand_prime_range {s lower upper A B : ℝ} {j p : ℕ}
    (hp : p ∈ dyadicPrimeBand s lower upper j)
    (hA : A ≤ lower * s / 2^j) (hB : upper * s / 2^j ≤ B) :
    p.Prime ∧ Real.exp A < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp B := by
  obtain ⟨hp, hl, hu⟩ := (mem_dyadicPrimeBand_iff s lower upper j p).mp hp
  exact ⟨hp, (Real.exp_le_exp.mpr hA).trans_lt hl, hu.trans (Real.exp_le_exp.mpr hB)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicPrimeBand_eq_log_ratio (s lower upper : ℝ) (j : ℕ) (hlower : lower ≠ 0) :
    dyadicPrimeBand s lower upper j =
      primeBand (Real.exp (lower * s / 2^j))
        (Real.exp ((upper / lower) * (lower * s / 2^j))) := by
  have h : (upper / lower) * (lower * s / 2^j) = upper * s / 2^j := by
    field_simp
  rw [h]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicPrimeBand_harmonic_eq_log_ratio (s lower upper : ℝ) (j : ℕ)
    (hlower : lower ≠ 0) :
    (∑ p ∈ dyadicPrimeBand s lower upper j, 1 / (p : ℝ)) =
      primeBandHarmonic (Real.exp (lower * s / 2^j))
        (Real.exp ((upper / lower) * (lower * s / 2^j))) := by
  rw [dyadicPrimeBand_eq_log_ratio s lower upper j hlower]
  rfl
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def dyadicGroupIndices (s lower upper A B : ℝ) : Finset ℕ :=
  Icc (Nat.ceil (Real.log (upper * s / B) / Real.log 2))
    (Nat.floor (Real.log (lower * s / A) / Real.log 2))
section
variable
  {s lower upper A B : ℝ}
  {j : ℕ}
  (hs : 0 < s)
  (hlower : 0 < lower)
  (hupper : 0 < upper)
  (hA : 0 < A)
  (hB : 0 < B)
include s lower upper A B j hs hlower hupper hA hB
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_scale_bounds_of_log_bounds
    (hjLower : Real.log (upper * s / B) / Real.log 2 ≤ j)
    (hjUpper : (j : ℝ) ≤ Real.log (lower * s / A) / Real.log 2) :
    A ≤ lower * s / 2^j ∧ upper * s / 2^j ≤ B := by
  have htwo : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hp : (0 : ℝ) < 2^j := by positivity
  have hupper' := (div_le_iff₀ htwo).mp hjLower
  have hlower' := (le_div_iff₀ htwo).mp hjUpper
  rw [← Real.log_pow] at hupper' hlower'
  have hu := (Real.log_le_log_iff (by positivity : 0 < upper * s / B) hp).mp hupper'
  have hl := (Real.log_le_log_iff hp (by positivity : 0 < lower * s / A)).mp hlower'
  constructor
  · apply (le_div_iff₀ hp).mpr
    simpa only [mul_comm] using (le_div_iff₀ hA).mp hl
  · apply (div_le_iff₀ hp).mpr
    simpa only [mul_comm] using (div_le_iff₀ hB).mp hu
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_scale_bounds_of_mem
    (hNonneg : 0 ≤ Real.log (lower * s / A) / Real.log 2)
    (hj : j ∈ dyadicGroupIndices s lower upper A B) :
    A ≤ lower * s / 2^j ∧ upper * s / 2^j ≤ B := by
  obtain ⟨hjLower, hjUpper⟩ := mem_Icc.mp hj
  exact dyadic_scale_bounds_of_log_bounds hs hlower hupper hA hB
    (Nat.ceil_le.mp hjLower) ((Nat.le_floor_iff hNonneg).mp hjUpper)
end
end
section
open Filter Finset
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_ceil_floor_Icc_card_bounds {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    v - u - 1 ≤ ((Icc (Nat.ceil u) (Nat.floor v)).card : ℝ) ∧
      ((Icc (Nat.ceil u) (Nat.floor v)).card : ℝ) ≤ v - u + 1 := by
  have hc := Nat.le_ceil u
  have hc' := Nat.ceil_lt_add_one hu
  have hf := Nat.floor_le (hu.trans huv)
  have hf' := Nat.lt_floor_add_one v
  have hsub : Nat.ceil u ≤ Nat.floor v + 1 :=
    (Nat.ceil_le).mpr (by exact_mod_cast huv.trans hf'.le)
  rw [Nat.card_Icc, Nat.cast_sub hsub, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_log_affine_index_count {A B : ℝ}
    (hA : 0 < A) (hAB : A < B) (a b : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      ((B - A) / 2) * Real.log L ≤
          ((Icc (Nat.ceil (A * Real.log L + a))
            (Nat.floor (B * Real.log L + b))).card : ℝ) ∧
      ((Icc (Nat.ceil (A * Real.log L + a))
            (Nat.floor (B * Real.log L + b))).card : ℝ) ≤
          (2 * (B - A)) * Real.log L := by
  have hleft : Tendsto (fun L : ℝ => A * Real.log L) atTop atTop :=
    Tendsto.const_mul_atTop hA Real.tendsto_log_atTop
  have hgap : Tendsto (fun L : ℝ => (B - A) * Real.log L) atTop atTop :=
    Tendsto.const_mul_atTop (sub_pos.mpr hAB) Real.tendsto_log_atTop
  filter_upwards [hleft.eventually (eventually_ge_atTop (-a)),
    hgap.eventually (eventually_ge_atTop (2 * (|b - a| + 1)))] with L hl hg
  have habs₁ := le_abs_self (b - a)
  have habs₂ := neg_abs_le (b - a)
  have hu : 0 ≤ A * Real.log L + a := by linarith
  have huv : A * Real.log L + a ≤ B * Real.log L + b := by nlinarith
  obtain ⟨hlo, hhi⟩ := nat_ceil_floor_Icc_card_bounds hu huv
  constructor <;> nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem geometric_log_index_eq {c s L : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hL : 0 < L) (γ : ℝ) :
    Real.log (c * (s * L) / L^γ) / Real.log 2 =
      ((1 - γ) / Real.log 2) * Real.log L + Real.log (c * s) / Real.log 2 := by
  have hp : c * (s * L) = (c * s) * L := by ring
  rw [hp, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hL]
  ring
section
variable
  {α β s c₃ c₄ : ℝ}
  (hαβ : α < β)
  (hβ : β < 1)
  (hs : 0 < s)
  (hc₃ : 0 < c₃)
  (hc₄ : 0 < c₄)
include α β s c₃ c₄ hαβ hβ hs hc₃ hc₄
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_geometric_log_index_count  :
    ∀ᶠ L : ℝ in atTop,
      ((β - α) / (2 * Real.log 2)) * Real.log L ≤
          ((Icc (Nat.ceil (Real.log (c₄ * (s * L) / L^β) / Real.log 2))
            (Nat.floor (Real.log (c₃ * (s * L) / L^α) / Real.log 2))).card : ℝ) ∧
      ((Icc (Nat.ceil (Real.log (c₄ * (s * L) / L^β) / Real.log 2))
            (Nat.floor (Real.log (c₃ * (s * L) / L^α) / Real.log 2))).card : ℝ) ≤
          (2 * (β - α) / Real.log 2) * Real.log L := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hA : 0 < (1 - β) / Real.log 2 := div_pos (by linarith) hlog
  have hAB : (1 - β) / Real.log 2 < (1 - α) / Real.log 2 :=
    (div_lt_div_iff_of_pos_right hlog).mpr (by linarith)
  have hcount := eventually_log_affine_index_count hA hAB
    (Real.log (c₄ * s) / Real.log 2) (Real.log (c₃ * s) / Real.log 2)
  filter_upwards [hcount, eventually_gt_atTop (0 : ℝ)] with L hcount hL
  rw [geometric_log_index_eq hc₄ hs hL β, geometric_log_index_eq hc₃ hs hL α]
  have hlo : ((1 - α) / Real.log 2 - (1 - β) / Real.log 2) / 2 =
      (β - α) / (2 * Real.log 2) := by ring
  have hhi : 2 * ((1 - α) / Real.log 2 - (1 - β) / Real.log 2) =
      2 * (β - α) / Real.log 2 := by ring
  simpa only [hlo, hhi] using hcount
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_geometric_log_indices_nonneg  :
    ∀ᶠ L : ℝ in atTop,
      0 ≤ Real.log (c₄ * (s * L) / L^β) / Real.log 2 ∧
      0 ≤ Real.log (c₃ * (s * L) / L^α) / Real.log 2 := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hA : 0 < (1 - β) / Real.log 2 := div_pos (by linarith) hlog
  have hB : 0 < (1 - α) / Real.log 2 := div_pos (by linarith) hlog
  have htA : Tendsto (fun L : ℝ => ((1 - β) / Real.log 2) * Real.log L) atTop atTop :=
    Tendsto.const_mul_atTop hA Real.tendsto_log_atTop
  have htB : Tendsto (fun L : ℝ => ((1 - α) / Real.log 2) * Real.log L) atTop atTop :=
    Tendsto.const_mul_atTop hB Real.tendsto_log_atTop
  filter_upwards [htA.eventually (eventually_ge_atTop (-(Real.log (c₄ * s) / Real.log 2))),
    htB.eventually (eventually_ge_atTop (-(Real.log (c₃ * s) / Real.log 2))),
    eventually_gt_atTop (0 : ℝ)] with L hA' hB' hL
  rw [geometric_log_index_eq hc₄ hs hL β, geometric_log_index_eq hc₃ hs hL α]
  constructor <;> linarith
end
end
section
open Filter Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def powerRangePrimeIndices (s lower upper α β L : ℝ) : Finset ℕ :=
  dyadicGroupIndices (s * L) lower upper (L^α) (L^β)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_concrete_dyadic_prime_groups {s lower upper α β : ℝ}
    (hs : 0 < s) (hlower : 0 < lower) (hlu : lower < upper)
    (hgap : upper ≤ 2 * lower) (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) :
    ∃ v V : ℝ, 0 < v ∧ 0 < V ∧ ∀ᶠ L : ℝ in atTop,
      ((β - α) / (2 * Real.log 2)) * Real.log L ≤
        ((powerRangePrimeIndices s lower upper α β L).card : ℝ) ∧
      ((powerRangePrimeIndices s lower upper α β L).card : ℝ) ≤
        (2 * (β - α) / Real.log 2) * Real.log L ∧
      Pairwise (fun i j : ℕ => Disjoint (dyadicPrimeBand (s * L) lower upper i)
        (dyadicPrimeBand (s * L) lower upper j)) ∧
      ∀ j ∈ powerRangePrimeIndices s lower upper α β L,
        (v ≤ ∑ p ∈ dyadicPrimeBand (s * L) lower upper j, 1 / (p : ℝ)) ∧
        (∑ p ∈ dyadicPrimeBand (s * L) lower upper j, 1 / (p : ℝ)) ≤ V ∧
        ∀ p ∈ dyadicPrimeBand (s * L) lower upper j,
          p.Prime ∧ Real.exp (L^α) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (L^β) := by
  have hupper : 0 < upper := hlower.trans hlu
  have hlam : 1 < upper / lower := (one_lt_div hlower).mpr hlu
  obtain ⟨v, V, t0, hv, hV, _, ht0⟩ := exists_primeBandHarmonic_threshold hlam
  refine ⟨v, V, hv, hV, ?_⟩
  filter_upwards [eventually_geometric_log_index_count hαβ hβ hs hlower hupper,
    eventually_geometric_log_indices_nonneg hαβ hβ hs hlower hupper,
    (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop t0),
    eventually_gt_atTop (0 : ℝ)] with L hcard hind ht hL
  refine ⟨hcard.1, hcard.2,
    pairwise_disjoint_dyadicPrimeBand (mul_pos hs hL).le hlower.le hgap, ?_⟩
  intro j hj
  have hA : 0 < L^α := Real.rpow_pos_of_pos hL α
  have hB : 0 < L^β := Real.rpow_pos_of_pos hL β
  obtain ⟨hlo, hhi⟩ := dyadic_scale_bounds_of_mem (mul_pos hs hL) hlower hupper hA hB hind.2 hj
  have hmass := ht0 (lower * (s * L) / 2^j) (ht.trans hlo)
  rw [← dyadicPrimeBand_harmonic_eq_log_ratio (s * L) lower upper j hlower.ne'] at hmass
  refine ⟨hmass.1, hmass.2, ?_⟩
  intro p hp
  exact dyadicPrimeBand_prime_range hp hlo hhi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_P_groups {s α β : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) :
    ∃ v V : ℝ, 0 < v ∧ 0 < V ∧ ∀ᶠ L : ℝ in atTop,
      ((β - α) / (2 * Real.log 2)) * Real.log L ≤
        ((powerRangePrimeIndices s (3/2) (9/5) α β L).card : ℝ) ∧
      ((powerRangePrimeIndices s (3/2) (9/5) α β L).card : ℝ) ≤
        (2 * (β - α) / Real.log 2) * Real.log L ∧
      Pairwise (fun i j : ℕ => Disjoint (candidatePBand (s * L) i)
        (candidatePBand (s * L) j)) ∧
      ∀ j ∈ powerRangePrimeIndices s (3/2) (9/5) α β L,
        (v ≤ ∑ p ∈ candidatePBand (s * L) j, 1 / (p : ℝ)) ∧
        (∑ p ∈ candidatePBand (s * L) j, 1 / (p : ℝ)) ≤ V ∧
        ∀ p ∈ candidatePBand (s * L) j,
          p.Prime ∧ Real.exp (L^α) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (L^β) := by
  exact eventually_concrete_dyadic_prime_groups hs (by norm_num) (by norm_num)
    (by norm_num) hα hαβ hβ
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateQIndices (c L : ℝ) : Finset ℕ :=
  Icc 0 ⌊Real.log (c * L / (20 * Real.log L)) / Real.log 2⌋₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidateQIndices_geometry {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (hlog : 1 ≤ Real.log L) (hlarge : 20 * Real.log L ≤ c * L)
    (hsmall : c ≤ 20 * Real.log L) :
    ((candidateQIndices c L).card : ℝ) ≤ (1 / Real.log 2 + 1) * Real.log L ∧
      ∀ j ∈ candidateQIndices c L,
        20 * Real.log L ≤ c * L / 2^j ∧
          (6/5 : ℝ) * (c * L) / 2^j ≤ (6/5 : ℝ) * c * L := by
  have hlog0 : 0 < Real.log L := zero_lt_one.trans_le hlog
  have hlog2 : 0 < Real.log 2 := by positivity
  have hden : 0 < 20 * Real.log L := by positivity
  let z := c * L / (20 * Real.log L)
  have hz1 : 1 ≤ z := (one_le_div hden).mpr hlarge
  have hz0 : 0 < z := zero_lt_one.trans_le hz1
  have hf0 : 0 ≤ Real.log z / Real.log 2 := div_nonneg (Real.log_nonneg hz1) hlog2.le
  have hzL : z ≤ L := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_le_mul_of_nonneg_right hsmall hL.le]
  constructor
  · have hf : Real.log z / Real.log 2 ≤ Real.log L / Real.log 2 :=
      div_le_div_of_nonneg_right (Real.log_le_log hz0 hzL) hlog2.le
    have hfloor := Nat.floor_le hf0
    have hcard : ((candidateQIndices c L).card : ℝ) = (⌊Real.log z / Real.log 2⌋₊ : ℝ) + 1 := by
      simp [candidateQIndices, z, Nat.card_Icc]
    rw [hcard]
    calc
      _ ≤ Real.log L / Real.log 2 + 1 := by linarith
      _ ≤ Real.log L / Real.log 2 + Real.log L := by linarith
      _ = _ := by ring
  · intro j hj
    have hj' : (j : ℝ) ≤ Real.log z / Real.log 2 :=
      (Nat.le_floor_iff hf0).mp (mem_Icc.mp hj).2
    have hp : (2 : ℝ)^j ≤ z := by
      apply (Real.log_le_log_iff (by positivity) hz0).mp
      rw [Real.log_pow]
      exact (le_div_iff₀ hlog2).mp hj'
    have hp0 : (0 : ℝ) < 2^j := by positivity
    constructor
    · apply (le_div_iff₀ hp0).mpr
      have hh := (le_div_iff₀ hden).mp hp
      nlinarith
    · have hp1 : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
      apply (div_le_iff₀ hp0).mpr
      nlinarith [mul_le_mul_of_nonneg_left hp1 (show 0 ≤ (6/5 : ℝ) * c * L by positivity)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidateQIndices_parameters {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ Real.log L ∧
      20 * Real.log L ≤ c * L ∧ c ≤ 20 * Real.log L := by
  have hlogdiv : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (c / 20)),
    hlogdiv.eventually_lt_const (show 0 < c / 20 by positivity)] with L hL hlog hcL hratio
  refine ⟨hL, hlog, ?_, ?_⟩
  · have hh := (div_lt_iff₀ hL).mp hratio
    nlinarith
  · linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidateQIndices_geometry {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
      ((candidateQIndices c L).card : ℝ) ≤ (1 / Real.log 2 + 1) * Real.log L ∧
      ∀ j ∈ candidateQIndices c L,
        20 * Real.log L ≤ c * L / 2^j ∧
          (6/5 : ℝ) * (c * L) / 2^j ≤ (6/5 : ℝ) * c * L := by
  filter_upwards [eventually_candidateQIndices_parameters hc] with L h
  exact candidateQIndices_geometry hc h.1 h.2.1 h.2.2.1 h.2.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidateQBands_bounds {c : ℝ} (hc : 0 < c) :
    ∃ vmin vmax : ℝ, 0 < vmin ∧ 0 < vmax ∧ ∀ᶠ L : ℝ in atTop,
      0 < L ∧
      ((candidateQIndices c L).card : ℝ) ≤ (1 / Real.log 2 + 1) * Real.log L ∧
      ∀ j ∈ candidateQIndices c L,
        20 * Real.log L ≤ c * L / 2^j ∧
        (6/5 : ℝ) * (c * L) / 2^j ≤ (6/5 : ℝ) * c * L ∧
        vmin ≤ (∑ p ∈ candidateQBand (c * L) j, 1 / (p : ℝ)) ∧
          (∑ p ∈ candidateQBand (c * L) j, 1 / (p : ℝ)) ≤ vmax := by
  obtain ⟨vmin, vmax, t0, hvmin, hvmax, ht0, hmass⟩ :=
    exists_primeBandHarmonic_threshold (show (1 : ℝ) < 6/5 by norm_num)
  refine ⟨vmin, vmax, hvmin, hvmax, ?_⟩
  filter_upwards [eventually_candidateQIndices_parameters hc,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (t0 / 20))] with L h hthreshold
  obtain ⟨hcard, hends⟩ := candidateQIndices_geometry hc h.1 h.2.1 h.2.2.1 h.2.2.2
  refine ⟨h.1, hcard, ?_⟩
  intro j hj
  obtain ⟨hlo, hhi⟩ := hends j hj
  refine ⟨hlo, hhi, ?_⟩
  have ht : t0 ≤ c * L / 2^j := by linarith
  have hm := hmass (c * L / 2^j) ht
  have he : (∑ p ∈ candidateQBand (c * L) j, 1 / (p : ℝ)) =
      primeBandHarmonic (Real.exp (c * L / 2^j))
        (Real.exp ((6/5 : ℝ) * (c * L / 2^j))) := by
    simpa only [candidateQBand, one_mul, div_one] using
      dyadicPrimeBand_harmonic_eq_log_ratio (c * L) 1 (6/5) j one_ne_zero
  rwa [he]
end
section
open Filter Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateSmallPIndices (s L : ℝ) : Finset ℕ :=
  powerRangePrimeIndices s (3/2) (9/5) (1/10) (1/5) L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateBigPIndices (s L : ℝ) : Finset ℕ :=
  powerRangePrimeIndices s (3/2) (9/5) (3/10) (2/5) L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidatePIndices (s L : ℝ) : Finset ℕ :=
  candidateSmallPIndices s L ∪ candidateBigPIndices s L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_P_pool_bounds {s : ℝ} (hs : 0 < s) :
    ∃ v V : ℝ, 0 < v ∧ 0 < V ∧ ∀ᶠ L : ℝ in atTop,
      1 ≤ L ∧
      (1 / (20 * Real.log 2)) * Real.log L ≤ ((candidateSmallPIndices s L).card : ℝ) ∧
      (1 / (20 * Real.log 2)) * Real.log L ≤ ((candidateBigPIndices s L).card : ℝ) ∧
      ((candidatePIndices s L).card : ℝ) ≤ (2 / (5 * Real.log 2)) * Real.log L ∧
      Pairwise (fun i j : ℕ => Disjoint (candidatePBand (s * L) i)
        (candidatePBand (s * L) j)) ∧
      ∀ j ∈ candidatePIndices s L,
        (v ≤ ∑ p ∈ candidatePBand (s * L) j, 1 / (p : ℝ)) ∧
        (∑ p ∈ candidatePBand (s * L) j, 1 / (p : ℝ)) ≤ V ∧
        ∀ p ∈ candidatePBand (s * L) j,
          p.Prime ∧ Real.exp (L^(1/10 : ℝ)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (L^(2/5 : ℝ)) := by
  obtain ⟨v₁, V₁, hv₁, hV₁, hsmall⟩ :=
    eventually_candidate_P_groups (α := (1/10 : ℝ)) (β := (1/5 : ℝ))
      hs (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨v₂, V₂, hv₂, hV₂, hbig⟩ :=
    eventually_candidate_P_groups (α := (3/10 : ℝ)) (β := (2/5 : ℝ))
      hs (by norm_num) (by norm_num) (by norm_num)
  refine ⟨min v₁ v₂, max V₁ V₂, lt_min hv₁ hv₂, hV₁.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hsmall, hbig, eventually_ge_atTop (1 : ℝ)] with L hsmall hbig hL
  rcases hsmall with ⟨hslo, hshi, hpair, hsdata⟩
  rcases hbig with ⟨hblo, hbhi, _, hbdata⟩
  have hlo : ((1/5 : ℝ) - 1/10) / (2 * Real.log 2) = 1 / (20 * Real.log 2) := by ring
  have hlo' : ((2/5 : ℝ) - 3/10) / (2 * Real.log 2) = 1 / (20 * Real.log 2) := by ring
  have hhi : 2 * ((1/5 : ℝ) - 1/10) / Real.log 2 = 1 / (5 * Real.log 2) := by ring
  have hhi' : 2 * ((2/5 : ℝ) - 3/10) / Real.log 2 = 1 / (5 * Real.log 2) := by ring
  rw [hlo] at hslo
  rw [hlo'] at hblo
  rw [hhi] at hshi
  rw [hhi'] at hbhi
  refine ⟨hL, hslo, hblo, ?_, hpair, ?_⟩
  · have hcard : ((candidatePIndices s L).card : ℝ) ≤
        ((candidateSmallPIndices s L).card : ℝ) + ((candidateBigPIndices s L).card : ℝ) := by
      exact_mod_cast (card_union_le (candidateSmallPIndices s L) (candidateBigPIndices s L))
    change ((candidateSmallPIndices s L).card : ℝ) ≤ _ at hshi
    change ((candidateBigPIndices s L).card : ℝ) ≤ _ at hbhi
    calc
      _ ≤ ((candidateSmallPIndices s L).card : ℝ) + ((candidateBigPIndices s L).card : ℝ) := hcard
      _ ≤ (1 / (5 * Real.log 2)) * Real.log L + (1 / (5 * Real.log 2)) * Real.log L :=
        (add_le_add) hshi hbhi
      _ = _ := by ring
  · intro j hj
    rcases mem_union.mp hj with hj | hj
    · obtain ⟨hv, hV, hp⟩ := hsdata j hj
      refine ⟨(min_le_left _ _).trans hv, hV.trans (le_max_left _ _), ?_⟩
      intro p hpj
      obtain ⟨hpp, hpl, hpu⟩ := hp p hpj
      exact ⟨hpp, hpl, hpu.trans (Real.exp_le_exp.mpr
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)))⟩
    · obtain ⟨hv, hV, hp⟩ := hbdata j hj
      refine ⟨(min_le_right _ _).trans hv, hV.trans (le_max_right _ _), ?_⟩
      intro p hpj
      obtain ⟨hpp, hpl, hpu⟩ := hp p hpj
      exact ⟨hpp, (Real.exp_le_exp.mpr
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))).trans_lt hpl, hpu⟩
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev BirthForestCode (n : ℕ) := ∀ j : Fin n, Option (Fin j.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def birthForestParentEmbedding {n : ℕ} (j : Fin n) : Fin j.val ↪ Fin n where
  toFun p := ⟨p.val, p.isLt.trans j.isLt⟩
  inj' := by
    intro p q h
    exact Fin.ext (congrArg (fun x : Fin n => x.val) h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def birthForestEdges {n : ℕ} (code : BirthForestCode n) : Finset (Fin n × Fin n) :=
  univ.filter fun e => (code e.2).map (birthForestParentEmbedding e.2) = some e.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_birthForestEdges {n : ℕ} (code : BirthForestCode n) (p j : Fin n) :
    (p, j) ∈ birthForestEdges code ↔
      (code j).map (birthForestParentEmbedding j) = some p := by
  simp [birthForestEdges]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestEdges_injective {n : ℕ} :
    Function.Injective (@birthForestEdges n) := by
  intro c d h
  funext j
  apply Option.map_injective (birthForestParentEmbedding j).injective
  apply Option.ext
  intro p
  simpa only [mem_birthForestEdges] using
    (show (p, j) ∈ birthForestEdges c ↔ (p, j) ∈ birthForestEdges d from by rw [h])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def birthForestRank {n : ℕ} (code : BirthForestCode n) : ℕ :=
  (birthForestEdges code).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestEdges_child_injective {n : ℕ} (code : BirthForestCode n) :
    Set.InjOn Prod.snd (birthForestEdges code : Set (Fin n × Fin n)) := by
  rintro ⟨p, j⟩ hp ⟨q, k⟩ hq hjk
  change j = k at hjk
  subst k
  have hp' := (mem_birthForestEdges code p j).mp hp
  have hq' := (mem_birthForestEdges code q j).mp hq
  exact Prod.ext (Option.some.inj (hp'.symm.trans hq')) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestEdges_image_snd {n : ℕ} (code : BirthForestCode n) :
    (birthForestEdges code).image Prod.snd = univ.filter (fun j => (code j).isSome) := by
  ext j
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨p, k⟩, hp, hkj⟩
    change k = j at hkj
    subst k
    have h := Option.isSome_of_eq_some ((mem_birthForestEdges code p j).mp hp)
    simpa only [Option.isSome_map] using h
  · intro hj
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hj
    refine ⟨(birthForestParentEmbedding j p, j), ?_, rfl⟩
    simp [mem_birthForestEdges, hp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestRank_eq_card_isSome {n : ℕ} (code : BirthForestCode n) :
    birthForestRank code = (univ.filter (fun j => (code j).isSome)).card := by
  rw [birthForestRank, ← birthForestEdges_image_snd code]
  exact (card_image_of_injOn (birthForestEdges_child_injective code)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestRank_eq_sum {n : ℕ} (code : BirthForestCode n) :
    birthForestRank code = ∑ j : Fin n, (match code j with | none => 0 | some _ => 1) := by
  rw [birthForestRank_eq_card_isSome, card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro j hj
  cases code j <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def birthForestTouched {n : ℕ} (code : BirthForestCode n) : Finset (Fin n) :=
  (birthForestEdges code).image Prod.fst ∪ (birthForestEdges code).image Prod.snd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestTouched_card_le {n : ℕ} (code : BirthForestCode n) :
    (birthForestTouched code).card ≤ 2 * birthForestRank code := by
  calc
    (birthForestTouched code).card ≤
        ((birthForestEdges code).image Prod.fst).card +
          ((birthForestEdges code).image Prod.snd).card := card_union_le _ _
    _ ≤ (birthForestEdges code).card + (birthForestEdges code).card :=
      Nat.add_le_add (card_image_le) (card_image_le)
    _ = 2 * birthForestRank code := by simp [birthForestRank, two_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def birthForestCodesOfRank (n r : ℕ) : Finset (BirthForestCode n) :=
  univ.filter fun code => birthForestRank code = r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestCodesOfRank_card_le_choose (n r : ℕ) :
    (birthForestCodesOfRank n r).card ≤ (n * n).choose r := by
  have hsubset : (birthForestCodesOfRank n r).image birthForestEdges ⊆
      powersetCard r (univ : Finset (Fin n × Fin n)) := by
    intro edges he
    obtain ⟨code, hc, rfl⟩ := mem_image.mp he
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hc).2⟩
  calc
    (birthForestCodesOfRank n r).card =
        ((birthForestCodesOfRank n r).image birthForestEdges).card :=
      (card_image_of_injective _ birthForestEdges_injective).symm
    _ ≤ (powersetCard r (univ : Finset (Fin n × Fin n))).card := card_le_card hsubset
    _ = (n * n).choose r := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestCodesOfRank_card_le_pow (n r : ℕ) :
    (birthForestCodesOfRank n r).card ≤ n ^ (2 * r) := by
  calc
    (birthForestCodesOfRank n r).card ≤ (n * n).choose r :=
      birthForestCodesOfRank_card_le_choose n r
    _ ≤ (n * n) ^ r := Nat.choose_le_pow _ _
    _ = n ^ (2 * r) := by rw [← pow_two, ← pow_mul]
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def birthValuesDistinct {n : ℕ} {α : Type*}
    (performed : Fin n → Prop) (f : Fin n → α) : Prop :=
  Set.InjOn f {i | performed i}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def earlierBirthCollisionSum {n : ℕ} {α : Type*}
    (performed : Fin n → Prop) (f : Fin n → α) (j : Fin n) : ℤ := by
  classical
  exact ∑ i : Fin n, if i < j ∧ performed i ∧ performed j ∧ f i = f j then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem earlierBirthCollisionSum_eq_zero {n : ℕ} {α : Type*}
    (performed : Fin n → Prop) (f : Fin n → α)
    (h : birthValuesDistinct performed f) (j : Fin n) :
    earlierBirthCollisionSum performed f j = 0 := by
  classical
  apply sum_eq_zero
  intro i _
  have hn : ¬ (i < j ∧ performed i ∧ performed j ∧ f i = f j) := by
    rintro ⟨hij, hi, hj, hf⟩
    exact (ne_of_lt hij) (h hi hj hf)
  exact if_neg hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_earlierBirthCollisionSum_eq_one {n : ℕ} {α : Type*}
    (performed : Fin n → Prop) (f : Fin n → α)
    (h : ¬ birthValuesDistinct performed f) :
    ∃ j, earlierBirthCollisionSum performed f j = 1 := by
  classical
  let bad : Finset (Fin n) := univ.filter (fun j =>
    ∃ i, i < j ∧ performed i ∧ performed j ∧ f i = f j)
  have hbad : bad.Nonempty := by
    have hn : ¬ ∀ i j, performed i → performed j → f i = f j → i = j := by
      intro hh
      exact h (fun _ hi _ hj hf => hh _ _ hi hj hf)
    push Not at hn
    obtain ⟨i, j, hi, hj, hf, hne⟩ := hn
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ⟨j, mem_filter.mpr ⟨mem_univ _, i, hij, hi, hj, hf⟩⟩
    · exact ⟨i, mem_filter.mpr ⟨mem_univ _, j, hji, hj, hi, hf.symm⟩⟩
  let j := bad.min' hbad
  have hjmem : j ∈ bad := min'_mem bad hbad
  obtain ⟨i, hij, hpi, hpj, hfij⟩ := (mem_filter.mp hjmem).2
  have hminimal : ∀ k ∈ bad, j ≤ k := fun k hk => min'_le bad k hk
  have hsingle : ∀ k, (k < j ∧ performed k ∧ performed j ∧ f k = f j) ↔ k = i := by
    intro k
    constructor
    · rintro ⟨hkj, hpk, _, hfkj⟩
      rcases lt_trichotomy k i with hki | hki | hik
      · have himem : i ∈ bad := mem_filter.mpr
          ⟨mem_univ _, k, hki, hpk, hpi, hfkj.trans hfij.symm⟩
        exact False.elim ((not_lt_of_ge (hminimal i himem)) hij)
      · exact hki
      · have hkmem : k ∈ bad := mem_filter.mpr
          ⟨mem_univ _, i, hik, hpi, hpk, hfij.trans hfkj.symm⟩
        exact False.elim ((not_lt_of_ge (hminimal k hkmem)) hkj)
    · rintro rfl
      exact ⟨hij, hpi, hpj, hfij⟩
  refine ⟨j, ?_⟩
  simp only [earlierBirthCollisionSum, hsingle, sum_ite_eq', mem_univ, if_true]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distinct_birth_product {n : ℕ} {α : Type*}
    (performed : Fin n → Prop) (f : Fin n → α) :
    (if birthValuesDistinct performed f then (1 : ℤ) else 0) =
      ∏ j : Fin n, (1 - earlierBirthCollisionSum performed f j) := by
  classical
  by_cases h : birthValuesDistinct performed f
  · simp only [if_pos h, earlierBirthCollisionSum_eq_zero performed f h,
      sub_zero, prod_const_one]
  · obtain ⟨j, hj⟩ := exists_earlierBirthCollisionSum_eq_one performed f h
    rw [if_neg h]
    exact (prod_eq_zero (mem_univ j) (by rw [hj, sub_self])).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_birthForestParents {n : ℕ} (j : Fin n) (F : Fin n → ℤ) :
    (∑ i : Fin n, if i < j then F i else 0) =
      ∑ i : Fin j.val, F (birthForestParentEmbedding j i) := by
  have he : (univ : Finset (Fin n)).filter (fun i => i < j) =
      (univ : Finset (Fin j.val)).map (birthForestParentEmbedding j) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hij
      exact ⟨⟨i.val, hij⟩, Fin.ext rfl⟩
    · rintro ⟨k, rfl⟩
      exact k.isLt
  rw [← sum_filter, he, sum_map]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def birthForestChoiceCompatible {n : ℕ} {α : Type*}
    (performed : Fin n → Prop) (f : Fin n → α)
    (j : Fin n) : Option (Fin j.val) → Prop
  | none => True
  | some i => performed (birthForestParentEmbedding j i) ∧ performed j ∧
      f (birthForestParentEmbedding j i) = f j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def birthForestCompatible {n : ℕ} {α : Type*}
    (performed : Fin n → Prop) (f : Fin n → α) (code : BirthForestCode n) : Prop :=
  ∀ j, birthForestChoiceCompatible performed f j (code j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def birthForestChoiceWeight {n : ℕ} {α : Type*}
    (performed : Fin n → Prop) (f : Fin n → α)
    (j : Fin n) : Option (Fin j.val) → ℤ
  | none => 1
  | some i => if birthForestChoiceCompatible performed f j (some i) then -1 else 0
section
variable
  {n : ℕ}
  {α : Type*}
  (performed : Fin n → Prop)
  (f : Fin n → α)
include n α performed f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestChoiceWeight_sum  (j : Fin n) :
    (∑ p : Option (Fin j.val), birthForestChoiceWeight performed f j p) =
      1 - earlierBirthCollisionSum performed f j := by
  rw [Fintype.sum_option]
  simp only [birthForestChoiceWeight]
  have he : earlierBirthCollisionSum performed f j =
      ∑ i : Fin j.val, if birthForestChoiceCompatible performed f j (some i) then 1 else 0 := by
    unfold earlierBirthCollisionSum
    simp only [ite_and]
    rw [sum_birthForestParents]
    apply sum_congr rfl
    intro i _
    by_cases hi : performed (birthForestParentEmbedding j i) <;>
      by_cases hj : performed j <;>
      by_cases hf : f (birthForestParentEmbedding j i) = f j <;>
      simp [birthForestChoiceCompatible, hi, hj, hf]
  rw [he]
  have hn : (∑ i : Fin j.val,
      if birthForestChoiceCompatible performed f j (some i) then (-1 : ℤ) else 0) =
      -(∑ i : Fin j.val,
        if birthForestChoiceCompatible performed f j (some i) then (1 : ℤ) else 0) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [hn]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestChoiceWeight_prod  (code : BirthForestCode n) :
    (∏ j, birthForestChoiceWeight performed f j (code j)) =
      (-1 : ℤ) ^ birthForestRank code *
        (if birthForestCompatible performed f code then 1 else 0) := by
  have hlocal : ∀ j, birthForestChoiceWeight performed f j (code j) =
      (-1 : ℤ) ^ (match code j with | none => 0 | some _ => 1) *
        (if birthForestChoiceCompatible performed f j (code j) then 1 else 0) := by
    intro j
    cases code j with
    | none => simp [birthForestChoiceWeight, birthForestChoiceCompatible]
    | some i =>
      by_cases h : birthForestChoiceCompatible performed f j (some i) <;>
        simp [birthForestChoiceWeight, h]
  simp_rw [hlocal]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, birthForestRank_eq_sum code]
  congr 1
  rw [Fintype.prod_boole]
  by_cases h : birthForestCompatible performed f code
  · have hh : ∀ i, birthForestChoiceCompatible performed f i (code i) := h
    rw [if_pos hh, if_pos h]
  · have hh : ¬ ∀ i, birthForestChoiceCompatible performed f i (code i) := h
    rw [if_neg hh, if_neg h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distinct_birth_forest_expansion  :
    (if birthValuesDistinct performed f then (1 : ℤ) else 0) =
      ∑ code : BirthForestCode n, (-1 : ℤ) ^ birthForestRank code *
        (if birthForestCompatible performed f code then 1 else 0) := by
  rw [distinct_birth_product]
  simp_rw [← birthForestChoiceWeight_sum performed f]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro code _
  exact birthForestChoiceWeight_prod performed f code
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distinct_birth_forest_expansion_ring {R : Type*} [Ring R]
    {n : ℕ} {α : Type*} (performed : Fin n → Prop) (f : Fin n → α) :
    (if birthValuesDistinct performed f then (1 : R) else 0) =
      ∑ code : BirthForestCode n, (-1 : R) ^ birthForestRank code *
        (if birthForestCompatible performed f code then 1 else 0) := by
  have h := congrArg (fun z : ℤ => (z : R)) (distinct_birth_forest_expansion performed f)
  push_cast at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestCompatible_iff_edges {n : ℕ} {α : Type*}
    (performed : Fin n → Prop) (f : Fin n → α) (code : BirthForestCode n) :
    birthForestCompatible performed f code ↔
      ∀ i j, (i, j) ∈ birthForestEdges code →
        performed i ∧ performed j ∧ f i = f j := by
  constructor
  · intro h i j hij
    have hj := h j
    rw [mem_birthForestEdges] at hij
    cases hc : code j with
    | none => simp [hc] at hij
    | some p =>
      have he : birthForestParentEmbedding j p = i := by simpa [hc] using hij
      simpa only [hc, birthForestChoiceCompatible, he] using hj
  · intro h j
    cases hc : code j with
    | none => trivial
    | some p =>
      exact h (birthForestParentEmbedding j p) j (by simp [mem_birthForestEdges, hc])
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestRank_le_addresses {n : ℕ} (code : BirthForestCode n) :
    birthForestRank code ≤ n := by
  rw [birthForestRank_eq_card_isSome]
  exact (card_filter_le _ _).trans (by simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def distinctBirthPathSum {Ω α : Type*} {n : ℕ}
    (paths : Finset Ω) (w : Ω → ℂ) (performed : Ω → Fin n → Prop)
    (f : Ω → Fin n → α) : ℂ :=
  ∑ ω ∈ paths, if birthValuesDistinct (performed ω) (f ω) then w ω else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def birthForestPathSum {Ω α : Type*} {n : ℕ}
    (paths : Finset Ω) (w : Ω → ℂ) (performed : Ω → Fin n → Prop)
    (f : Ω → Fin n → α) (code : BirthForestCode n) : ℂ :=
  ∑ ω ∈ paths, if birthForestCompatible (performed ω) (f ω) code then w ω else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distinct_birth_path_expansion {Ω α : Type*} {n : ℕ}
    (paths : Finset Ω) (w : Ω → ℂ) (performed : Ω → Fin n → Prop)
    (f : Ω → Fin n → α) :
    distinctBirthPathSum paths w performed f =
      ∑ code : BirthForestCode n, (-1 : ℂ) ^ birthForestRank code *
        birthForestPathSum paths w performed f code := by
  have hpoint : ∀ ω, (if birthValuesDistinct (performed ω) (f ω) then w ω else 0) =
      ∑ code : BirthForestCode n, (-1 : ℂ) ^ birthForestRank code *
        (if birthForestCompatible (performed ω) (f ω) code then w ω else 0) := by
    intro ω
    have h := congrArg (fun z : ℂ => z * w ω)
      (distinct_birth_forest_expansion_ring (R := ℂ) (performed ω) (f ω))
    simpa only [sum_mul, mul_assoc, ite_mul, one_mul, zero_mul] using h
  unfold distinctBirthPathSum birthForestPathSum
  simp_rw [hpoint]
  rw [sum_comm]
  apply sum_congr rfl
  intro code _
  rw [mul_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_birthForestRank_envelope (n : ℕ) (B : ℕ → ℝ) :
    (∑ code : BirthForestCode n, B (birthForestRank code)) =
      ∑ r ∈ range (n + 1), (birthForestCodesOfRank n r).card * B r := by
  have hmem : ∀ code ∈ (univ : Finset (BirthForestCode n)),
      birthForestRank code ∈ range (n + 1) := by
    intro code _
    exact mem_range.mpr (Nat.lt_succ_of_le (birthForestRank_le_addresses code))
  have h := sum_fiberwise_of_maps_to' hmem B
  simpa only [birthForestCodesOfRank, sum_const, nsmul_eq_mul] using h.symm
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def birthForestCodeInit {n : ℕ} (code : BirthForestCode (n + 1)) : BirthForestCode n :=
  fun j => code j.castSucc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestParentEmbedding_castSucc {n : ℕ} (j : Fin n) (p : Fin j.val) :
    birthForestParentEmbedding j.castSucc p = (birthForestParentEmbedding j p).castSucc := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestParentEmbedding_last {n : ℕ} (p : Fin n) :
    birthForestParentEmbedding (Fin.last n) p = p.castSucc := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestRank_init {n : ℕ} (code : BirthForestCode (n + 1)) :
    birthForestRank code = birthForestRank (birthForestCodeInit code) +
      (match code (Fin.last n) with | none => 0 | some _ => 1) := by
  rw [birthForestRank_eq_sum, Fin.sum_univ_castSucc, birthForestRank_eq_sum]
  congr 1
  · apply sum_congr rfl
    intro j hj
    unfold birthForestCodeInit
    cases code j.castSucc <;> rfl
  · cases code (Fin.last n) <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def birthForestEqualValues {n : ℕ} {α : Type*} (code : BirthForestCode n)
    (f : Fin n → α) : Prop :=
  ∀ (j : Fin n) (p : Fin j.val), code j = some p →
    f j = f (birthForestParentEmbedding j p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def birthForestLocalFactor {n : ℕ} {α : Type*}
    (code : BirthForestCode n) (w : Fin n → α → ℝ) (f : Fin n → α) (j : Fin n) : ℝ := by
  classical
  exact match code j with
    | none => w j (f j)
    | some p => if f j = f (birthForestParentEmbedding j p) then w j (f j) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def birthForestAssignmentMass {n : ℕ} {α : Type*}
    (code : BirthForestCode n) (w : Fin n → α → ℝ) (f : Fin n → α) : ℝ :=
  ∏ j, birthForestLocalFactor code w f j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def birthForestMass {n : ℕ} {α : Type*} [Fintype α]
    (code : BirthForestCode n) (w : Fin n → α → ℝ) : ℝ :=
  ∑ f : Fin n → α, birthForestAssignmentMass code w f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestAssignmentMass_nonneg {n : ℕ} {α : Type*}
    (code : BirthForestCode n) (w : Fin n → α → ℝ)
    (hw : ∀ j a, 0 ≤ w j a) (f : Fin n → α) :
    0 ≤ birthForestAssignmentMass code w f := by
  apply prod_nonneg
  intro j hj
  unfold birthForestLocalFactor
  split
  · exact hw _ _
  · split_ifs <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestAssignmentMass_snoc {n : ℕ} {α : Type*}
    (code : BirthForestCode (n + 1)) (w : Fin (n + 1) → α → ℝ)
    (f : Fin n → α) (a : α) :
    birthForestAssignmentMass code w (Fin.snoc f a) =
      birthForestAssignmentMass (birthForestCodeInit code) (fun j => w j.castSucc) f *
        (match code (Fin.last n) with
        | none => w (Fin.last n) a
        | some p => if a = f p then w (Fin.last n) a else 0) := by
  classical
  unfold birthForestAssignmentMass
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply prod_congr rfl
    intro j hj
    unfold birthForestLocalFactor birthForestCodeInit
    cases hc : code j.castSucc with
    | none => simp
    | some p =>
      dsimp only
      rw [show birthForestParentEmbedding j.castSucc p =
        (birthForestParentEmbedding j p).castSucc from rfl]
      simp
  · unfold birthForestLocalFactor
    cases hc : code (Fin.last n) with
    | none => simp
    | some p =>
      dsimp only
      rw [show birthForestParentEmbedding (Fin.last n) p = p.castSucc from rfl]
      simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestMass_last {n : ℕ} {α : Type*} [Fintype α]
    (code : BirthForestCode (n + 1)) (w : Fin (n + 1) → α → ℝ) :
    birthForestMass code w =
      match code (Fin.last n) with
      | none => birthForestMass (birthForestCodeInit code) (fun j => w j.castSucc) *
          ∑ a, w (Fin.last n) a
      | some p => ∑ f : Fin n → α,
          birthForestAssignmentMass (birthForestCodeInit code) (fun j => w j.castSucc) f *
            w (Fin.last n) (f p) := by
  classical
  unfold birthForestMass
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => α)).sum_comp]
  rw [Fintype.sum_prod_type, sum_comm]
  change (∑ f : Fin n → α, ∑ a : α, birthForestAssignmentMass code w (Fin.snoc f a)) = _
  simp only [birthForestAssignmentMass_snoc]
  cases hc : code (Fin.last n) with
  | none => simp [← mul_sum, ← sum_mul]
  | some p => simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestAssignmentMass_eq {n : ℕ} {α : Type*}
    (code : BirthForestCode n) (w : Fin n → α → ℝ) (f : Fin n → α) :
    birthForestAssignmentMass code w f =
      if birthForestEqualValues code f then ∏ j, w j (f j) else 0 := by
  classical
  by_cases h : birthForestEqualValues code f
  · rw [if_pos h]
    apply prod_congr rfl
    intro j hj
    unfold birthForestLocalFactor
    cases hc : code j with
    | none => rfl
    | some p => simp [h j p hc]
  · rw [if_neg h]
    unfold birthForestEqualValues at h
    push Not at h
    obtain ⟨j, p, hc, hneq⟩ := h
    apply prod_eq_zero (mem_univ j)
    simp [birthForestLocalFactor, hc, hneq]
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def birthForestHistory {n : ℕ} {α : Type*} (f : Fin n → α) (j : Fin n) : Fin j.val → α :=
  fun p => f (birthForestParentEmbedding j p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestHistory_snoc_castSucc {n : ℕ} {α : Type*}
    (f : Fin n → α) (a : α) (j : Fin n) :
    birthForestHistory (Fin.snoc f a) j.castSucc = birthForestHistory f j := by
  funext p
  unfold birthForestHistory
  rw [birthForestParentEmbedding_castSucc, Fin.snoc_castSucc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestHistory_snoc_last {n : ℕ} {α : Type*} (f : Fin n → α) (a : α) :
    birthForestHistory (Fin.snoc f a) (Fin.last n) = f := by
  funext p
  unfold birthForestHistory
  rw [birthForestParentEmbedding_last, Fin.snoc_castSucc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev BirthForestCausalWeights (n : ℕ) (α : Type*) :=
  ∀ j : Fin n, (Fin j.val → α) → α → ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def birthForestCausalAssignmentMass {n : ℕ} {α : Type*}
    (code : BirthForestCode n) (w : BirthForestCausalWeights n α) (f : Fin n → α) : ℝ :=
  birthForestAssignmentMass code (fun j a => w j (birthForestHistory f j) a) f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def birthForestCausalMass {n : ℕ} {α : Type*} [Fintype α]
    (code : BirthForestCode n) (w : BirthForestCausalWeights n α) : ℝ :=
  ∑ f : Fin n → α, birthForestCausalAssignmentMass code w f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestCausalAssignmentMass_nonneg {n : ℕ} {α : Type*}
    (code : BirthForestCode n) (w : BirthForestCausalWeights n α)
    (hw : ∀ j h a, 0 ≤ w j h a) (f : Fin n → α) :
    0 ≤ birthForestCausalAssignmentMass code w f :=
  birthForestAssignmentMass_nonneg code _ (fun j a => hw j _ a) f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestCausalAssignmentMass_snoc {n : ℕ} {α : Type*}
    (code : BirthForestCode (n + 1)) (w : BirthForestCausalWeights (n + 1) α)
    (f : Fin n → α) (a : α) :
    birthForestCausalAssignmentMass code w (Fin.snoc f a) =
      birthForestCausalAssignmentMass (birthForestCodeInit code) (fun j => w j.castSucc) f *
        (match code (Fin.last n) with
        | none => w (Fin.last n) f a
        | some p => if a = f p then w (Fin.last n) f a else 0) := by
  unfold birthForestCausalAssignmentMass
  rw [birthForestAssignmentMass_snoc]
  cases code (Fin.last n) <;>
    simp only [birthForestHistory_snoc_castSucc, birthForestHistory_snoc_last]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestCausalMass_last {n : ℕ} {α : Type*} [Fintype α]
    (code : BirthForestCode (n + 1)) (w : BirthForestCausalWeights (n + 1) α) :
    birthForestCausalMass code w =
      match code (Fin.last n) with
      | none => ∑ f : Fin n → α,
          birthForestCausalAssignmentMass (birthForestCodeInit code) (fun j => w j.castSucc) f *
            ∑ a, w (Fin.last n) f a
      | some p => ∑ f : Fin n → α,
          birthForestCausalAssignmentMass (birthForestCodeInit code) (fun j => w j.castSucc) f *
            w (Fin.last n) f (f p) := by
  unfold birthForestCausalMass
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => α)).sum_comp]
  rw [Fintype.sum_prod_type, sum_comm]
  change (∑ f : Fin n → α, ∑ a : α, birthForestCausalAssignmentMass code w (Fin.snoc f a)) = _
  simp only [birthForestCausalAssignmentMass_snoc]
  cases code (Fin.last n) with
  | none => simp [← mul_sum]
  | some p => simp
end
section
open Finset MeasureTheory
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def birthEdgeLocalFrequency {n : ℕ}
    (E : Finset (Fin n × Fin n)) (θ : (Fin n × Fin n) → ℝ) (j : Fin n) : ℝ :=
  (∑ e ∈ E with e.2 = j, θ e) - ∑ e ∈ E with e.1 = j, θ e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def birthForestLocalFrequency {n : ℕ} (code : BirthForestCode n)
    (θ : (Fin n × Fin n) → ℝ) (j : Fin n) : ℝ :=
  birthEdgeLocalFrequency (birthForestEdges code) θ j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_edge_incidence_sum {V E : Type*} [Fintype V] [DecidableEq V]
    (edges : Finset E) (endpoint : E → V) (θ : E → ℝ) (f : V → ℝ) :
    (∑ j : V, (∑ e ∈ edges with endpoint e = j, θ e) * f j) =
      ∑ e ∈ edges, θ e * f (endpoint e) := by
  simp only [sum_mul, sum_filter]
  rw [sum_comm]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_edge_frequency_pairing {n : ℕ} (E : Finset (Fin n × Fin n))
    (θ : (Fin n × Fin n) → ℝ) (f : Fin n → ℝ) :
    (∑ e ∈ E, θ e * (f e.2 - f e.1)) =
      ∑ j : Fin n, birthEdgeLocalFrequency E θ j * f j := by
  simp only [birthEdgeLocalFrequency, sub_mul, mul_sub, sum_sub_distrib]
  rw [birth_edge_incidence_sum, birth_edge_incidence_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physicalReturnPhase_weighted_product {E : Type*} (edges : Finset E)
    (θ : E → ℝ) (f : E → ℤ) :
    (∏ e ∈ edges, physicalReturnPhase (θ e) (f e)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((∑ e ∈ edges, θ e * (f e : ℝ) : ℝ) : ℂ)) := by
  simp only [physicalReturnPhase, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_edge_phases_eq_vertex_phases {n : ℕ} (E : Finset (Fin n × Fin n))
    (θ : (Fin n × Fin n) → ℝ) (f : Fin n → ℤ) :
    (∏ e ∈ E, physicalReturnPhase (θ e) (f e.2 - f e.1)) =
      ∏ j : Fin n, physicalReturnPhase (birthEdgeLocalFrequency E θ j) (f j) := by
  rw [physicalReturnPhase_weighted_product, physicalReturnPhase_weighted_product]
  have h := birth_edge_frequency_pairing E θ (fun j => (f j : ℝ))
  exact congrArg (fun a : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ)))
    (by simpa only [Int.cast_sub] using h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_forest_phases_eq_local_phases {n : ℕ} (code : BirthForestCode n)
    (θ : (Fin n × Fin n) → ℝ) (f : Fin n → ℤ) :
    (∏ e ∈ birthForestEdges code, physicalReturnPhase (θ e) (f e.2 - f e.1)) =
      ∏ j : Fin n, physicalReturnPhase (birthForestLocalFrequency code θ j) (f j) :=
  birth_edge_phases_eq_vertex_phases (birthForestEdges code) θ f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestLocalFrequency_eq_zero_of_not_touched {n : ℕ}
    (code : BirthForestCode n) (θ : (Fin n × Fin n) → ℝ) (j : Fin n)
    (hj : j ∉ birthForestTouched code) : birthForestLocalFrequency code θ j = 0 := by
  have hp : ∀ e ∈ birthForestEdges code, e.1 ≠ j := by
    intro e he hej
    exact hj (mem_union.mpr (Or.inl (mem_image.mpr ⟨e, he, hej⟩)))
  have hc : ∀ e ∈ birthForestEdges code, e.2 ≠ j := by
    intro e he hej
    exact hj (mem_union.mpr (Or.inr (mem_image.mpr ⟨e, he, hej⟩)))
  have hpempty : (birthForestEdges code).filter (fun e => e.1 = j) = ∅ :=
    filter_eq_empty_iff.mpr hp
  have hcempty : (birthForestEdges code).filter (fun e => e.2 = j) = ∅ :=
    filter_eq_empty_iff.mpr hc
  simp only [birthForestLocalFrequency, birthEdgeLocalFrequency, hpempty, hcempty,
    sum_empty, sub_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physicalReturnPhase_frequency_zero (h : ℤ) : physicalReturnPhase 0 h = 1 := by
  simp [physicalReturnPhase]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_forest_phase_eq_one_of_not_touched {n : ℕ}
    (code : BirthForestCode n) (θ : (Fin n × Fin n) → ℝ) (f : Fin n → ℤ) (j : Fin n)
    (hj : j ∉ birthForestTouched code) :
    physicalReturnPhase (birthForestLocalFrequency code θ j) (f j) = 1 := by
  rw [birthForestLocalFrequency_eq_zero_of_not_touched code θ j hj,
    physicalReturnPhase_frequency_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physicalReturnPhase_norm (θ : ℝ) (h : ℤ) : ‖physicalReturnPhase θ h‖ = 1 := by
  simp [physicalReturnPhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_edge_equalities_fourier {n : ℕ} (E : Finset (Fin n × Fin n)) (f : Fin n → ℤ) :
    (if ∀ e ∈ E, f e.2 = f e.1 then (1 : ℂ) else 0) =
      ∏ e ∈ E, ∫ t : ℝ in (0 : ℝ)..1, physicalReturnPhase t (f e.2 - f e.1) := by
  simp_rw [physicalReturnPhase_integral, sub_eq_zero]
  rw [Finset.prod_boole]
  split_ifs <;> rfl
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForest_rank_split {M : Type*} [AddCommMonoid M] {n : ℕ}
    (F : BirthForestCode n → M) (r₀ : ℕ) :
    (∑ code : BirthForestCode n, F code) =
      (∑ code ∈ univ.filter (fun code => birthForestRank code < r₀), F code) +
        ∑ code ∈ univ.filter (fun code => r₀ ≤ birthForestRank code), F code := by
  simpa only [not_lt] using
    (sum_filter_add_sum_filter_not univ (fun code => birthForestRank code < r₀) F).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_birthForestRank_tail (n r₀ : ℕ) (B : ℕ → ℝ) :
    (∑ code ∈ (univ : Finset (BirthForestCode n)).filter
        (fun code => r₀ ≤ birthForestRank code), B (birthForestRank code)) =
      ∑ r ∈ Ico r₀ (n + 1), (birthForestCodesOfRank n r).card * B r := by
  rw [sum_filter, sum_birthForestRank_envelope n (fun r => if r₀ ≤ r then B r else 0)]
  simp_rw [mul_ite, mul_zero]
  rw [← sum_filter]
  congr 1
  ext r
  simp only [mem_filter, mem_range, mem_Ico, and_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForest_rank_tail_norm_le {n : ℕ} (F : BirthForestCode n → ℂ)
    (r₀ : ℕ) {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 ≤ ε)
    (hδ : (n : ℝ) ^ 2 * ε < 1)
    (hF : ∀ code, r₀ ≤ birthForestRank code →
      ‖F code‖ ≤ H * ε ^ birthForestRank code) :
    ‖∑ code ∈ (univ : Finset (BirthForestCode n)).filter
        (fun code => r₀ ≤ birthForestRank code),
      (-1 : ℂ) ^ birthForestRank code * F code‖ ≤
      H * ((n : ℝ) ^ 2 * ε) ^ r₀ / (1 - (n : ℝ) ^ 2 * ε) := by
  have hδ0 : 0 ≤ (n : ℝ) ^ 2 * ε := mul_nonneg (sq_nonneg _) hε
  calc
    ‖∑ code ∈ (univ : Finset (BirthForestCode n)).filter
        (fun code => r₀ ≤ birthForestRank code),
      (-1 : ℂ) ^ birthForestRank code * F code‖ ≤
        ∑ code ∈ (univ : Finset (BirthForestCode n)).filter
          (fun code => r₀ ≤ birthForestRank code),
          ‖(-1 : ℂ) ^ birthForestRank code * F code‖ := norm_sum_le _ _
    _ = ∑ code ∈ (univ : Finset (BirthForestCode n)).filter
          (fun code => r₀ ≤ birthForestRank code), ‖F code‖ := by
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    _ ≤ ∑ code ∈ (univ : Finset (BirthForestCode n)).filter
          (fun code => r₀ ≤ birthForestRank code), H * ε ^ birthForestRank code :=
      sum_le_sum (fun code hc => hF code (mem_filter.mp hc).2)
    _ = ∑ r ∈ Ico r₀ (n + 1), (birthForestCodesOfRank n r).card * (H * ε ^ r) :=
      sum_birthForestRank_tail n r₀ (fun r => H * ε ^ r)
    _ ≤ ∑ r ∈ Ico r₀ (n + 1), H * ((n : ℝ) ^ 2 * ε) ^ r := by
      apply sum_le_sum
      intro r _
      have hc : ((birthForestCodesOfRank n r).card : ℝ) ≤ (n : ℝ) ^ (2 * r) := by
        exact_mod_cast birthForestCodesOfRank_card_le_pow n r
      calc
        ((birthForestCodesOfRank n r).card : ℝ) * (H * ε ^ r) ≤
            (n : ℝ) ^ (2 * r) * (H * ε ^ r) :=
          mul_le_mul_of_nonneg_right hc (mul_nonneg hH (pow_nonneg hε r))
        _ = H * ((n : ℝ) ^ 2 * ε) ^ r := by
          rw [mul_pow, pow_mul]
          ring
    _ = H * ∑ r ∈ Ico r₀ (n + 1), ((n : ℝ) ^ 2 * ε) ^ r := (mul_sum _ _ _).symm
    _ ≤ H * (((n : ℝ) ^ 2 * ε) ^ r₀ / (1 - (n : ℝ) ^ 2 * ε)) :=
      mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hδ0 hδ) hH
    _ = H * ((n : ℝ) ^ 2 * ε) ^ r₀ / (1 - (n : ℝ) ^ 2 * ε) := by rw [mul_div_assoc]
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def birthForestOptionalWeights {n : ℕ} {α : Type*}
    (code : BirthForestCode n) (w : BirthForestCausalWeights n (Option α)) :
    BirthForestCausalWeights n (Option α) :=
  fun j h a => match code j, a with
    | some _, none => 0
    | _, _ => w j h a
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def tiltedPhysicalBirthLaw {G : Type*} {P : G → Finset ℕ}
    (V : G → ℝ) (g : G) (b : P g → ℝ) (p : P g) : ℝ :=
  physicalLabelLaw V g p / b p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tiltedPhysicalBirthLaw_nonneg {G : Type*} {P : G → Finset ℕ}
    (V : G → ℝ) (g : G) (b : P g → ℝ) (hV : 0 ≤ V g)
    (hb : ∀ p, 0 ≤ b p) (p : P g) : 0 ≤ tiltedPhysicalBirthLaw V g b p := by
  exact div_nonneg (div_nonneg zero_le_one
    (mul_nonneg hV (Nat.cast_nonneg p.val))) (hb p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tiltedPhysicalBirthLaw_sum_bounds {G : Type*} {P : G → Finset ℕ}
    (V : G → ℝ) (g : G) (b : P g → ℝ) (hV : 0 < V g)
    (hMass : ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (hb : ∀ p, 1 / 2 ≤ b p ∧ b p ≤ 1) :
    1 ≤ ∑ p : P g, tiltedPhysicalBirthLaw V g b p ∧
      (∑ p : P g, tiltedPhysicalBirthLaw V g b p) ≤ 2 :=
  memory_tilted_physical_label_mass V g b hV hMass hb
end
section
open Finset Classical
end
section
open Finset Classical
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def birthAssignmentPermutation {α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin n → α) ≃ (Fin n → α) where
  toFun f := fun j => f (σ j)
  invFun f := fun j => f (σ.symm j)
  left_inv f := by funext j; simp
  right_inv f := by funext j; simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def birthPermutationAverage {α : Type*} {n : ℕ}
    (φ : (Fin n → α) → ℂ) (f : Fin n → α) : ℂ :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin n), φ (fun j => f (σ j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthPermutationAverage_invariant {α : Type*} {n : ℕ}
    (φ : (Fin n → α) → ℂ) (f : Fin n → α) (τ : Equiv.Perm (Fin n)) :
    birthPermutationAverage φ (fun j => f (τ j)) = birthPermutationAverage φ f := by
  unfold birthPermutationAverage
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Equiv.Perm (Fin n) => φ (fun j => f (σ j)))
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteCompressionKernel {C S R : Type*} [Fintype S] [Semiring R]
    (A : ℕ → C → S → R) (B : ℕ → S → C → R) (G : ℕ → S → S → R)
    (j : ℕ) (x y : C) : R :=
  ∑ z, ∑ w, A j x z * G j z w * B j w y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteCompressionStep {C S R : Type*}
    [Fintype C] [Fintype S] [Semiring R]
    (A : ℕ → C → S → R) (B : ℕ → S → C → R) (G : ℕ → S → S → R)
    (j : ℕ) (z w : S) : R :=
  ∑ u, ∑ c, G (j + 1) z u * B (j + 1) u c * A j c w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteCompressionInitial {C S R : Type*}
    [Fintype C] [Fintype S] [Semiring R]
    (B : ℕ → S → C → R) (G : ℕ → S → S → R) (f : C → R) (z : S) : R :=
  ∑ w, ∑ c, G 0 z w * B 0 w c * f c
section
variable
  {C S R : Type*}
  [sharedInstance1 : Fintype C]
  [sharedInstance2 : Fintype S]
  [sharedInstance3 : Semiring R]
  (A : ℕ → C → S → R)
  (B : ℕ → S → C → R)
  (G : ℕ → S → S → R)
include C S R sharedInstance1 sharedInstance2 sharedInstance3 A B G
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_compression_kernel_action
    (v : C → R) (j : ℕ) (x : C) :
    (∑ y, finiteCompressionKernel A B G j x y * v y) =
      ∑ z, A j x z * (∑ w, ∑ y, G j z w * B j w y * v y) := by
  simp only [finiteCompressionKernel, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  exact sum_comm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_path_action_compress
    (f : C → R) (n : ℕ) (x : C) :
    finitePathAction (finiteCompressionKernel A B G) f (n + 1) x =
      ∑ z, A n x z * finitePathAction (finiteCompressionStep A B G)
        (finiteCompressionInitial B G f) n z := by
  induction n generalizing x with
  | zero =>
    change (∑ y, finiteCompressionKernel A B G 0 x y * f y) =
      ∑ z, A 0 x z * finiteCompressionInitial B G f z
    exact finite_compression_kernel_action A B G f 0 x
  | succ n ih =>
    rw [finitePathAction, finite_compression_kernel_action]
    apply sum_congr rfl
    intro z _
    congr 1
    simp_rw [ih]
    simp only [finitePathAction, finiteCompressionStep, sum_mul, mul_sum, mul_assoc]
    symm
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    exact sum_comm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_path_action_compress_weighted
    (f q : C → R) (n : ℕ) :
    (∑ x, q x * finitePathAction (finiteCompressionKernel A B G) f (n + 1) x) =
      ∑ z, (∑ x, q x * A n x z) *
        finitePathAction (finiteCompressionStep A B G)
          (finiteCompressionInitial B G f) n z := by
  simp only [finite_path_action_compress, mul_sum, sum_mul, mul_assoc]
  exact sum_comm
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_path_action_diagonal_gauge {X 𝕜 : Type*} [Fintype X] [Field 𝕜]
    (K : ℕ → X → X → 𝕜) (d : ℕ → X → 𝕜)
    (hd : ∀ j x, d j x ≠ 0) (f : X → 𝕜) (n : ℕ) (x : X) :
    finitePathAction (fun j x y => (d (j + 1) x)⁻¹ * K j x y * d j y)
      (fun x => (d 0 x)⁻¹ * f x) n x =
      (d n x)⁻¹ * finitePathAction K f n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      simp only [finitePathAction, ih, mul_sum]
      apply sum_congr rfl
      intro y hy
      field_simp [hd]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem diagonal_visit_edge_composition
    {X 𝕜 : Type*} [Fintype X] [Field 𝕜]
    (G E : X → X → 𝕜) (dnext dprev : X → 𝕜)
    (hdnext : ∀ x, dnext x ≠ 0) (x y : X) :
    (∑ z, (G x z / (dnext x * dnext z)) *
      (dnext z * E z y * dprev y)) =
      (dnext x)⁻¹ * (∑ z, G x z * E z y) * dprev y := by
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro z hz
  field_simp [hdnext]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem diagonal_initial_visit
    {X 𝕜 : Type*} [Fintype X] [Field 𝕜]
    (G : X → X → 𝕜) (d f : X → 𝕜) (hd : ∀ x, d x ≠ 0)
    (hf : ∀ x, f x ≠ 0 → d x = 1) (x : X) :
    (∑ y, (G x y / (d x * d y)) * f y) =
      (d x)⁻¹ * ∑ y, G x y * f y := by
  rw [mul_sum]
  apply sum_congr rfl
  intro y hy
  by_cases hfy : f y = 0
  · simp [hfy]
  · rw [hf y hfy]
    field_simp [hd]
section
variable
  {X 𝕜 : Type*}
  [sharedInstance1 : Fintype X]
  [sharedInstance2 : Field 𝕜]
  (G E : ℕ → X → X → 𝕜)
  (d : ℕ → X → 𝕜)
  (hd : ∀ j x, d j x ≠ 0)
include X 𝕜 sharedInstance1 sharedInstance2 G E d hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem alternating_visit_edge_diagonal_gauge
     (f : X → 𝕜)
    (hf : ∀ x, f x ≠ 0 → d 0 x = 1) (n : ℕ) (x : X) :
    finitePathAction
      (fun j x y => ∑ z, (G (j + 1) x z / (d (j + 1) x * d (j + 1) z)) *
        (d (j + 1) z * E j z y * d j y))
      (fun x => ∑ y, (G 0 x y / (d 0 x * d 0 y)) * f y) n x =
      (d n x)⁻¹ * finitePathAction
        (fun j x y => ∑ z, G (j + 1) x z * E j z y)
        (fun x => ∑ y, G 0 x y * f y) n x := by
  simp_rw [diagonal_visit_edge_composition _ _ _ _ (hd _),
    diagonal_initial_visit _ _ _ (hd 0) hf]
  exact finite_path_action_diagonal_gauge _ d hd _ n x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem alternating_visit_edge_diagonal_pairing
     (f q : X → 𝕜) (n : ℕ)
    (hf : ∀ x, f x ≠ 0 → d 0 x = 1)
    (hq : ∀ x, q x ≠ 0 → d n x = 1) :
    (∑ x, q x * finitePathAction
      (fun j x y => ∑ z, (G (j + 1) x z / (d (j + 1) x * d (j + 1) z)) *
        (d (j + 1) z * E j z y * d j y))
      (fun x => ∑ y, (G 0 x y / (d 0 x * d 0 y)) * f y) n x) =
      ∑ x, q x * finitePathAction
        (fun j x y => ∑ z, G (j + 1) x z * E j z y)
        (fun x => ∑ y, G 0 x y * f y) n x := by
  simp_rw [alternating_visit_edge_diagonal_gauge G E d hd f hf]
  apply sum_congr rfl
  intro x hx
  by_cases hqx : q x = 0
  · simp [hqx]
  · simp [hq x hqx]
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev GhostPhaseState (R : Type*) := Option (GhostFiniteState R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostActiveInput {R : Type*} [DecidableEq R]
    (h : R) (β : ℝ) : GhostFiniteState R → ℝ
  | none => β
  | some none => 0
  | some (some r) => if r = h then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostActiveOutput {R : Type*} [DecidableEq R]
    (h : R) : GhostFiniteState R → ℝ
  | none => 0
  | some none => 1
  | some (some r) => if r = h then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseGather {R : Type*} [DecidableEq R]
    (a : Bool) (h : R) (β : ℝ) : GhostPhaseState R → GhostFiniteState R → ℝ :=
  if a then fun z y => match z with
    | none => ghostActiveInput h β y
    | some _ => 0
  else fun z y => match z with
    | none => 0
    | some c => if c = y then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseScatter {R : Type*} [DecidableEq R]
    (a : Bool) (h : R) : GhostFiniteState R → GhostPhaseState R → ℝ :=
  if a then fun x z => match z with
    | none => ghostActiveOutput h x
    | some _ => 0
  else fun x z => match z with
    | none => 0
    | some c => if x = c then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseVisit {R : Type*} [DecidableEq R]
    (a : Bool) (h : R) (η β : ℝ) : GhostPhaseState R → GhostPhaseState R → ℝ :=
  if a then fun z w => match z, w with
    | none, none => 1
    | _, _ => 0
  else fun z w => match z, w with
    | some x, some y => ghostFiniteKernel h η β x y
    | _, _ => 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseEdge {R : Type*} [Fintype R] [DecidableEq R]
    (aTarget aSource : Bool) (hTarget hSource : R) (β : ℝ)
    (z w : GhostPhaseState R) : ℝ :=
  ∑ c : GhostFiniteState R,
    ghostPhaseGather aTarget hTarget β z c * ghostPhaseScatter aSource hSource c w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_active_kernel_factor {R : Type*} [DecidableEq R]
    (h : R) (η β : ℝ) (x y : GhostFiniteState R) :
    activeGhostFiniteKernel true h η β x y =
      ghostActiveOutput h x * ghostActiveInput h β y := by
  rcases x with _ | (_ | r) <;> rcases y with _ | (_ | s) <;>
    simp [activeGhostFiniteKernel, ghostActiveOutput, ghostActiveInput]
  split <;> simp_all
  tauto
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_kernel_factorization {R : Type*} [Fintype R] [DecidableEq R]
    (a : Bool) (h : R) (η β : ℝ) (x y : GhostFiniteState R) :
    activeGhostFiniteKernel a h η β x y =
      ∑ z : GhostPhaseState R, ∑ w : GhostPhaseState R,
        ghostPhaseScatter a h x z * ghostPhaseVisit a h η β z w *
          ghostPhaseGather a h β w y := by
  cases a
  · simp [ghostPhaseScatter, ghostPhaseVisit, ghostPhaseGather,
      activeGhostFiniteKernel, ite_mul, mul_ite]
  · simp [ghostPhaseScatter, ghostPhaseVisit, ghostPhaseGather,
      ghost_active_kernel_factor]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_edge_active_active {R : Type*} [Fintype R] [DecidableEq R]
    (hTarget hSource : R) (β : ℝ) :
    ghostPhaseEdge true true hTarget hSource β none none =
      if hSource = hTarget then 1 else 0 := by
  simp [ghostPhaseEdge, ghostPhaseGather, ghostPhaseScatter,
    ghostActiveInput, ghostActiveOutput, mul_ite, eq_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_edge_inactive_active {R : Type*} [Fintype R] [DecidableEq R]
    (hTarget hSource : R) (β : ℝ) (x : GhostFiniteState R) :
    ghostPhaseEdge false true hTarget hSource β (some x) none =
      ghostActiveOutput hSource x := by
  simp [ghostPhaseEdge, ghostPhaseGather, ghostPhaseScatter, ite_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_edge_active_inactive {R : Type*} [Fintype R] [DecidableEq R]
    (hTarget hSource : R) (β : ℝ) (y : GhostFiniteState R) :
    ghostPhaseEdge true false hTarget hSource β none (some y) =
      ghostActiveInput hTarget β y := by
  simp [ghostPhaseEdge, ghostPhaseGather, ghostPhaseScatter, mul_ite]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_edge_inactive_inactive {R : Type*} [Fintype R] [DecidableEq R]
    (hTarget hSource : R) (β : ℝ) (x y : GhostFiniteState R) :
    ghostPhaseEdge false false hTarget hSource β (some x) (some y) =
      if x = y then 1 else 0 := by
  simp [ghostPhaseEdge, ghostPhaseGather, ghostPhaseScatter]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ghostPhaseMask {I : Type*} {R : I → Type*} (a : I → Bool)
    (x : (i : I) → Option (GhostFiniteState (R i))) : Prop :=
  ∀ i, (x i).isSome = !(a i)
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseDiagonal {R : Type*} [DecidableEq R]
    (hit : R) (ρ : ℝ) : GhostPhaseState R → ℝ
  | some (some (some r)) => if r = hit then ρ else 1
  | _ => 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghostPhaseDiagonal_ne_zero {R : Type*} [DecidableEq R]
    (hit : R) {ρ : ℝ} (hρ : ρ ≠ 0) (x : Option (GhostFiniteState R)) :
    ghostPhaseDiagonal hit ρ x ≠ 0 := by
  rcases x with _ | (_ | (_ | r))
  · exact one_ne_zero
  · exact one_ne_zero
  · exact one_ne_zero
  · simp only [ghostPhaseDiagonal]
    split
    · exact hρ
    · exact one_ne_zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseDampedVisit {R : Type*} [DecidableEq R]
    (a : Bool) (hit : R) (η β ρ : ℝ) (z w : GhostPhaseState R) : ℝ :=
  ghostPhaseVisit a hit η β z w /
    (ghostPhaseDiagonal hit ρ z * ghostPhaseDiagonal hit ρ w)
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseDampedEdge {R : Type*} [Fintype R] [DecidableEq R]
    (aTarget aSource : Bool) (hTarget hSource : R) (β ρTarget ρSource : ℝ)
    (z w : GhostPhaseState R) : ℝ :=
  ghostPhaseDiagonal hTarget ρTarget z *
    ghostPhaseEdge aTarget aSource hTarget hSource β z w *
      ghostPhaseDiagonal hSource ρSource w
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ghostFiniteTerminal {R : Type*} : GhostFiniteState R → ℝ
  | none => 1
  | some none => 1
  | some (some _) => 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseInitial {R : Type*} (a : Bool) (β : ℝ) :
    GhostPhaseState R → ℝ :=
  if a then fun z => match z with
    | none => β
    | some _ => 0
  else fun z => match z with
    | none => 0
    | some c => ghostFiniteInitial c
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ghostPhaseTerminal {R : Type*} (a : Bool) : GhostPhaseState R → ℝ :=
  if a then fun z => match z with
    | none => 1
    | some _ => 0
  else fun z => match z with
    | none => 0
    | some c => ghostFiniteTerminal c
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_gather_initial {R : Type*} [Fintype R] [DecidableEq R]
    (a : Bool) (h : R) (β : ℝ) (z : GhostPhaseState R) :
    (∑ c, ghostPhaseGather a h β z c * ghostFiniteInitial c) =
      ghostPhaseInitial a β z := by
  cases a <;> cases z <;>
    simp [ghostPhaseGather, ghostPhaseInitial, ghostActiveInput, ghostFiniteInitial]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_scatter_terminal {R : Type*} [Fintype R] [DecidableEq R]
    (a : Bool) (h : R) (z : GhostPhaseState R) :
    (∑ c, ghostFiniteTerminal c * ghostPhaseScatter a h c z) =
      ghostPhaseTerminal a z := by
  cases a <;> cases z <;>
    simp [ghostPhaseScatter, ghostPhaseTerminal, ghostActiveOutput,
      ghostFiniteTerminal, mul_ite]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseHistory {R : Type*} [Fintype R] [DecidableEq R]
    (a : ℕ → Bool) (h : ℕ → R) (η : ℕ → ℝ) (β : ℝ) (n : ℕ) : ℝ :=
  ∑ x, ghostPhaseTerminal (a n) x * finitePathAction
    (fun j x y => ∑ z, ghostPhaseVisit (a (j + 1)) (h (j + 1)) (η (j + 1)) β x z *
      ghostPhaseEdge (a (j + 1)) (a j) (h (j + 1)) (h j) β z y)
    (fun x => ∑ y, ghostPhaseVisit (a 0) (h 0) (η 0) β x y *
      ghostPhaseInitial (a 0) β y) n x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_history_eq_vacuum {R : Type*} [Fintype R] [DecidableEq R]
    (a : ℕ → Bool) (h : ℕ → R) (η : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    ghostPhaseHistory a h η β n =
      (activeGhostRun a h η β (n + 1)).unborn +
      (activeGhostRun a h η β (n + 1)).completed := by
  let A := fun j => ghostPhaseScatter (a j) (h j)
  let B := fun j => ghostPhaseGather (a j) (h j) β
  let G := fun j => ghostPhaseVisit (a j) (h j) (η j) β
  have hK : finiteCompressionKernel A B G =
      (fun j => activeGhostFiniteKernel (a j) (h j) (η j) β) := by
    funext j x y
    exact (ghost_phase_kernel_factorization (a j) (h j) (η j) β x y).symm
  have hE : finiteCompressionStep A B G =
      (fun j x y => ∑ z, G (j + 1) x z *
        ghostPhaseEdge (a (j + 1)) (a j) (h (j + 1)) (h j) β z y) := by
    funext j x y
    simp only [finiteCompressionStep, ghostPhaseEdge, mul_sum, mul_assoc, A, B]
  have hI : finiteCompressionInitial B G ghostFiniteInitial =
      (fun x => ∑ y, G 0 x y * ghostPhaseInitial (a 0) β y) := by
    funext x
    simp only [finiteCompressionInitial, B]
    simp_rw [mul_assoc, ← mul_sum, ghost_phase_gather_initial]
  have hc := finite_path_action_compress_weighted A B G
    ghostFiniteInitial ghostFiniteTerminal n
  rw [hK, hE, hI] at hc
  simp_rw [A, ghost_phase_scatter_terminal] at hc
  have hv : (∑ x, ghostFiniteTerminal x *
      finitePathAction (fun j => activeGhostFiniteKernel (a j) (h j) (η j) β)
        ghostFiniteInitial (n + 1) x) =
      (activeGhostRun a h η β (n + 1)).unborn +
      (activeGhostRun a h η β (n + 1)).completed := by
    simp only [active_ghost_finite_action_eq_vector, ghostFiniteTerminal,
      Fintype.sum_option, activeGhostFiniteVector, one_mul, zero_mul,
      sum_const_zero, add_zero]
  rw [hv] at hc
  exact hc.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_history_residue_identity {R : Type*}
    [Fintype R] [DecidableEq R] [Nonempty R]
    (a : ℕ → Bool) (h : ℕ → R) (η : ℕ → ℝ) (n : ℕ) (b : ℝ)
    (hb : b = 1 - (∑ j ∈ range (n + 1), η j) / Fintype.card R)
    (hb0 : b ≠ 0) :
    b * ghostPhaseHistory a h η ((Fintype.card R : ℝ) * b)⁻¹ n =
      (∑ r : R, activeResidueWeight (range (n + 1))
        ((range (n + 1)).filter (fun j => a j = true)) h η r) / Fintype.card R := by
  rw [ghost_phase_history_eq_vacuum,
    activeGhost_vacuum_identity a h η (n + 1) b hb hb0]
  simp_rw [activeGhost_product_eq_weight]
  exact mul_div_cancel₀ _ hb0
end
section
open Finset
section Local
variable {R : Type*} [DecidableEq R]
end Local
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_prod_invalid {I M : Type*} [Fintype I] [CommMonoidWithZero M]
    {R : I → Type*} (a : I → Bool) (z : (i : I) → GhostPhaseState (R i))
    (f : I → M) (hf : ∀ i, (z i).isSome ≠ !(a i) → f i = 0)
    (hz : ¬ ghostPhaseMask a z) : (∏ i, f i) = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, (z i).isSome ≠ !(a i) := by
    simpa only [ghostPhaseMask, not_forall] using hz
  exact prod_eq_zero (mem_univ i) (hf i hi)
section Tensor
variable {I : Type*} [Fintype I] {R : I → Type*} [∀ i, DecidableEq (R i)]
end Tensor
section Weighted
variable {I : Type*} [Fintype I] [DecidableEq I] {R : I → Type*}
variable [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
end Weighted
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def alternatingTensorPairing {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] {𝕜 : Type*} [CommSemiring 𝕜]
    (G E : ℕ → (i : I) → X i → X i → 𝕜)
    (f q : (i : I) → X i → 𝕜) (n : ℕ) : 𝕜 :=
  ∑ x : (i : I) → X i, (∏ i, q i (x i)) * finitePathAction
    (fun j (x y : (i : I) → X i) =>
      ∑ z : (i : I) → X i, (∏ i, G (j + 1) i (x i) (z i)) *
        ∏ i, E j i (z i) (y i))
    (fun x => ∑ y : (i : I) → X i, (∏ i, G 0 i (x i) (y i)) *
      ∏ i, f i (y i)) n x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem alternating_tensor_pairing_factor {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] {𝕜 : Type*} [CommSemiring 𝕜]
    (G E : ℕ → (i : I) → X i → X i → 𝕜)
    (f q : (i : I) → X i → 𝕜) (n : ℕ) :
    alternatingTensorPairing G E f q n =
      ∏ i, ∑ x : X i, q i x * finitePathAction
        (fun j x y => ∑ z, G (j + 1) i x z * E j i z y)
        (fun x => ∑ y, G 0 i x y * f i y) n x := by
  classical
  unfold alternatingTensorPairing
  have hstep : (fun j (x y : (i : I) → X i) =>
      ∑ z : (i : I) → X i, (∏ i, G (j + 1) i (x i) (z i)) *
        ∏ i, E j i (z i) (y i)) =
      (fun j (x y : (i : I) → X i) =>
        ∏ i, ∑ z, G (j + 1) i (x i) z * E j i z (y i)) := by
    funext j x y
    simp_rw [← prod_mul_distrib]
    exact (Fintype.prod_sum (fun i z => G (j + 1) i (x i) z * E j i z (y i))).symm
  have hinit : (fun x : (i : I) → X i =>
      ∑ y : (i : I) → X i, (∏ i, G 0 i (x i) (y i)) * ∏ i, f i (y i)) =
      (fun x : (i : I) → X i => ∏ i, ∑ y, G 0 i (x i) y * f i y) := by
    funext x
    simp_rw [← prod_mul_distrib]
    exact (Fintype.prod_sum (fun i y => G 0 i (x i) y * f i y)).symm
  rw [hstep, hinit]
  simp_rw [finite_path_action_tensor
    (fun j i x y => ∑ z, G (j + 1) i x z * E j i z y)
    (fun i x => ∑ y, G 0 i x y * f i y)]
  simp only [← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => q i x * finitePathAction
    (fun j x y => ∑ z, G (j + 1) i x z * E j i z y)
    (fun x => ∑ y, G 0 i x y * f i y) n x)).symm
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_initial_diagonal_one {R : Type*} [DecidableEq R]
    (a : Bool) (hit : R) (β ρ : ℝ) (z : GhostPhaseState R)
    (hz : ghostPhaseInitial a β z ≠ 0) :
    ghostPhaseDiagonal hit ρ z = 1 := by
  cases a <;> rcases z with _ | (_ | (_ | r)) <;>
    simp_all [ghostPhaseInitial, ghostFiniteInitial, ghostPhaseDiagonal]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_terminal_diagonal_one {R : Type*} [DecidableEq R]
    (a : Bool) (hit : R) (ρ : ℝ) (z : GhostPhaseState R)
    (hz : ghostPhaseTerminal a z ≠ 0) :
    ghostPhaseDiagonal hit ρ z = 1 := by
  cases a <;> rcases z with _ | (_ | (_ | r)) <;>
    simp_all [ghostPhaseTerminal, ghostFiniteTerminal, ghostPhaseDiagonal]
end
section
open Finset
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ghostPhaseRunCount (a : ℕ → Bool) : ℕ → ℕ
  | 0 => if a 0 then 1 else 0
  | n + 1 => ghostPhaseRunCount a n + if a (n + 1) && !(a n) then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseRunInitial {R : Type*} (a : Bool) (β V : ℝ)
    (x : GhostPhaseState R) : ℝ :=
  (if a then V⁻¹ else 1) * ghostPhaseInitial a β x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseRunEdge {R : Type*} [Fintype R] [DecidableEq R]
    (aTarget aSource : Bool) (hTarget hSource : R) (β V : ℝ)
    (x y : GhostPhaseState R) : ℝ :=
  (if aTarget && !aSource then V⁻¹ else 1) *
    ghostPhaseEdge aTarget aSource hTarget hSource β x y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseRunHistory {R : Type*} [Fintype R] [DecidableEq R]
    (a : ℕ → Bool) (h : ℕ → R) (η : ℕ → ℝ) (β V : ℝ) (n : ℕ) : ℝ :=
  ∑ x, ghostPhaseTerminal (a n) x * finitePathAction
    (fun j x y => ∑ z, ghostPhaseVisit (a (j + 1)) (h (j + 1)) (η (j + 1)) β x z *
      ghostPhaseRunEdge (a (j + 1)) (a j) (h (j + 1)) (h j) β V z y)
    (fun x => ∑ y, ghostPhaseVisit (a 0) (h 0) (η 0) β x y *
      ghostPhaseRunInitial (a 0) β V y) n x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_run_history_eq {R : Type*} [Fintype R] [DecidableEq R]
    (a : ℕ → Bool) (h : ℕ → R) (η : ℕ → ℝ) (β V : ℝ) (n : ℕ) :
    ghostPhaseRunHistory a h η β V n =
      (V⁻¹) ^ ghostPhaseRunCount a n * ghostPhaseHistory a h η β n := by
  let K := fun j (x y : GhostPhaseState R) =>
    ∑ z, ghostPhaseVisit (a (j + 1)) (h (j + 1)) (η (j + 1)) β x z *
      ghostPhaseEdge (a (j + 1)) (a j) (h (j + 1)) (h j) β z y
  let f := fun x : GhostPhaseState R =>
    ∑ y, ghostPhaseVisit (a 0) (h 0) (η 0) β x y * ghostPhaseInitial (a 0) β y
  let c := fun j => if a (j + 1) && !(a j) then V⁻¹ else 1
  let d := if a 0 then V⁻¹ else 1
  have hK : (fun j (x y : GhostPhaseState R) =>
      ∑ z, ghostPhaseVisit (a (j + 1)) (h (j + 1)) (η (j + 1)) β x z *
        ghostPhaseRunEdge (a (j + 1)) (a j) (h (j + 1)) (h j) β V z y) =
      (fun j x y => c j * K j x y) := by
    funext j x y
    simp only [ghostPhaseRunEdge, K, c, mul_sum]
    apply sum_congr rfl
    intro z _
    ring
  have hf : (fun x : GhostPhaseState R =>
      ∑ y, ghostPhaseVisit (a 0) (h 0) (η 0) β x y * ghostPhaseRunInitial (a 0) β V y) =
      (fun x => d * f x) := by
    funext x
    simp only [ghostPhaseRunInitial, d, f, mul_sum]
    apply sum_congr rfl
    intro y _
    ring
  have hc (j : ℕ) : c j * (V⁻¹) ^ ghostPhaseRunCount a j =
      (V⁻¹) ^ ghostPhaseRunCount a (j + 1) := by
    simp only [ghostPhaseRunCount, pow_add, c]
    cases a (j + 1) <;> cases a j <;> simp [mul_comm]
  have haction (m : ℕ) (x : GhostPhaseState R) :
      finitePathAction (fun j x y => c j * K j x y) (fun x => d * f x) m x =
        (V⁻¹) ^ ghostPhaseRunCount a m * finitePathAction K f m x := by
    induction m generalizing x with
    | zero =>
      simp only [finitePathAction, ghostPhaseRunCount, d]
      cases a 0 <;> simp
    | succ m ih =>
      simp only [finitePathAction, ih]
      calc
        _ = (c m * (V⁻¹) ^ ghostPhaseRunCount a m) *
            (∑ y, K m x y * finitePathAction K f m y) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro y _
          ring
        _ = _ := by rw [hc]
  unfold ghostPhaseRunHistory
  rw [hK, hf]
  simp_rw [haction]
  change (∑ x, ghostPhaseTerminal (a n) x *
      ((V⁻¹) ^ ghostPhaseRunCount a n * finitePathAction K f n x)) =
    (V⁻¹) ^ ghostPhaseRunCount a n *
      (∑ x, ghostPhaseTerminal (a n) x * finitePathAction K f n x)
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_run_history_residue_identity {R : Type*}
    [Fintype R] [DecidableEq R] [Nonempty R]
    (a : ℕ → Bool) (h : ℕ → R) (η : ℕ → ℝ) (V : ℝ) (n : ℕ) (b : ℝ)
    (hb : b = 1 - (∑ j ∈ range (n + 1), η j) / Fintype.card R)
    (hb0 : b ≠ 0) :
    b * ghostPhaseRunHistory a h η ((Fintype.card R : ℝ) * b)⁻¹ V n =
      (V⁻¹) ^ ghostPhaseRunCount a n *
        ((∑ r : R, activeResidueWeight (range (n + 1))
          ((range (n + 1)).filter (fun j => a j = true)) h η r) / Fintype.card R) := by
  rw [ghost_phase_run_history_eq, ← mul_assoc, mul_comm b, mul_assoc]
  rw [ghost_phase_history_residue_identity a h η n b hb hb0]
end
section
open Finset
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ghostPhaseShift {R : Type*} [AddGroup R] (t : R) :
    GhostPhaseState R ≃ GhostPhaseState R :=
  Equiv.optionCongr (ghostMemoryShift t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghostPhaseShift_active {R : Type*} [AddGroup R] (t : R) :
    ghostPhaseShift t (none : GhostPhaseState R) = none := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghostPhaseShift_unborn {R : Type*} [AddGroup R] (t : R) :
    ghostPhaseShift t (some none : GhostPhaseState R) = some none := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghostPhaseShift_completed {R : Type*} [AddGroup R] (t : R) :
    ghostPhaseShift t (some (some none) : GhostPhaseState R) = some (some none) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghostPhaseShift_pending {R : Type*} [AddGroup R] (t r : R) :
    ghostPhaseShift t (some (some (some r))) = some (some (some (r - t))) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghostPhaseShift_add {R : Type*} [AddGroup R]
    (t u : R) (x : GhostPhaseState R) :
    ghostPhaseShift (t + u) x = ghostPhaseShift t (ghostPhaseShift u x) := by
  cases x with
  | none => rfl
  | some x =>
      change some (ghostMemoryShift (t + u) x) =
        some (ghostMemoryShift t (ghostMemoryShift u x))
      rw [ghostMemoryShift_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghostPhaseShift_symm {R : Type*} [AddGroup R]
    (t : R) (x : GhostPhaseState R) :
    (ghostPhaseShift t).symm x = ghostPhaseShift (-t) x := by
  cases x with
  | none => rfl
  | some x =>
      change some ((ghostMemoryShift t).symm x) = some (ghostMemoryShift (-t) x)
      rw [ghostMemoryShift_symm]
section
variable
  {R : Type*}
  [sharedInstance1 : AddGroup R]
  [sharedInstance2 : DecidableEq R]
  (a : Bool)
  (h t : R)
include R sharedInstance1 sharedInstance2 a h t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_gather_translation  (β : ℝ) (z : GhostPhaseState R) (c : GhostFiniteState R) :
    ghostPhaseGather a h β z c =
      ghostPhaseGather a (h - t) β (ghostPhaseShift t z) (ghostMemoryShift t c) := by
  cases a <;> rcases z with _ | (_ | (_ | r)) <;> rcases c with _ | (_ | s) <;>
    simp [ghostPhaseGather, ghostActiveInput, ghostPhaseShift, ghostMemoryShift]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_scatter_translation  (c : GhostFiniteState R) (z : GhostPhaseState R) :
    ghostPhaseScatter a h c z =
      ghostPhaseScatter a (h - t) (ghostMemoryShift t c) (ghostPhaseShift t z) := by
  cases a <;> rcases z with _ | (_ | (_ | r)) <;> rcases c with _ | (_ | s) <;>
    simp [ghostPhaseScatter, ghostActiveOutput, ghostPhaseShift, ghostMemoryShift]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_visit_translation  (η β : ℝ) (x y : GhostPhaseState R) :
    ghostPhaseVisit a h η β x y =
      ghostPhaseVisit a (h - t) η β (ghostPhaseShift t x) (ghostPhaseShift t y) := by
  cases a <;> rcases x with _ | (_ | (_ | r)) <;> rcases y with _ | (_ | (_ | s)) <;>
    simp [ghostPhaseVisit, ghostFiniteKernel, ghostPhaseShift, ghostMemoryShift]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_edge_translation {R : Type*}
    [AddGroup R] [Fintype R] [DecidableEq R]
    (aTarget aSource : Bool) (hTarget hSource t : R) (β : ℝ)
    (x y : GhostPhaseState R) :
    ghostPhaseEdge aTarget aSource hTarget hSource β x y =
      ghostPhaseEdge aTarget aSource (hTarget - t) (hSource - t) β
        (ghostPhaseShift t x) (ghostPhaseShift t y) := by
  unfold ghostPhaseEdge
  calc
    _ = ∑ c, ghostPhaseGather aTarget (hTarget - t) β
          (ghostPhaseShift t x) (ghostMemoryShift t c) *
        ghostPhaseScatter aSource (hSource - t)
          (ghostMemoryShift t c) (ghostPhaseShift t y) := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [ghost_phase_gather_translation aTarget hTarget t,
        ghost_phase_scatter_translation aSource hSource t]
    _ = _ := (ghostMemoryShift t).sum_comp
      (fun c => ghostPhaseGather aTarget (hTarget - t) β (ghostPhaseShift t x) c *
        ghostPhaseScatter aSource (hSource - t) c (ghostPhaseShift t y))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_diagonal_translation {R : Type*} [AddGroup R] [DecidableEq R]
    (h t : R) (ρ : ℝ) (x : GhostPhaseState R) :
    ghostPhaseDiagonal h ρ x = ghostPhaseDiagonal (h - t) ρ (ghostPhaseShift t x) := by
  rcases x with _ | (_ | (_ | r)) <;>
    simp [ghostPhaseDiagonal, ghostPhaseShift, ghostMemoryShift]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_damped_visit_translation {R : Type*} [AddGroup R] [DecidableEq R]
    (a : Bool) (h t : R) (η β ρ : ℝ) (x y : GhostPhaseState R) :
    ghostPhaseDampedVisit a h η β ρ x y =
      ghostPhaseDampedVisit a (h - t) η β ρ (ghostPhaseShift t x) (ghostPhaseShift t y) := by
  unfold ghostPhaseDampedVisit
  rw [ghost_phase_visit_translation a h t, ghost_phase_diagonal_translation h t ρ x,
    ghost_phase_diagonal_translation h t ρ y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_diagonal_relative_zero {R : Type*} [AddGroup R] [DecidableEq R]
    (h : R) (ρ : ℝ) (x : GhostPhaseState R) :
    ghostPhaseDiagonal h ρ ((ghostPhaseShift h).symm x) = ghostPhaseDiagonal 0 ρ x := by
  rw [ghost_phase_diagonal_translation h h]
  simp only [sub_self, Equiv.apply_symm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_damped_visit_relative_zero {R : Type*} [AddGroup R] [DecidableEq R]
    (a : Bool) (h : R) (η β ρ : ℝ) (x y : GhostPhaseState R) :
    ghostPhaseDampedVisit a h η β ρ ((ghostPhaseShift h).symm x) ((ghostPhaseShift h).symm y) =
      ghostPhaseDampedVisit a 0 η β ρ x y := by
  rw [ghost_phase_damped_visit_translation a h h]
  simp only [sub_self, Equiv.apply_symm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseMovingEdge {R : Type*}
    [AddGroup R] [Fintype R] [DecidableEq R]
    (aTarget aSource : Bool) (delta : R) (β : ℝ) (x y : GhostPhaseState R) : ℝ :=
  ghostPhaseEdge aTarget aSource 0 (-delta) β x (ghostPhaseShift delta y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_edge_conjugation {R : Type*}
    [AddGroup R] [Fintype R] [DecidableEq R]
    (aTarget aSource : Bool) (hTarget hSource : R) (β : ℝ) (x y : GhostPhaseState R) :
    ghostPhaseEdge aTarget aSource hTarget hSource β
      ((ghostPhaseShift hTarget).symm x) ((ghostPhaseShift hSource).symm y) =
      ghostPhaseMovingEdge aTarget aSource (hTarget - hSource) β x y := by
  rw [ghost_phase_edge_translation aTarget aSource hTarget hSource hTarget,
    Equiv.apply_symm_apply, ghostPhaseShift_symm, ← ghostPhaseShift_add]
  simp only [ghostPhaseMovingEdge, sub_self, sub_eq_add_neg, neg_add_rev, neg_neg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseDampedMovingEdge {R : Type*}
    [AddGroup R] [Fintype R] [DecidableEq R]
    (aTarget aSource : Bool) (delta : R) (β ρTarget ρSource : ℝ)
    (x y : GhostPhaseState R) : ℝ :=
  ghostPhaseDiagonal 0 ρTarget x * ghostPhaseMovingEdge aTarget aSource delta β x y *
    ghostPhaseDiagonal 0 ρSource y
section
variable
  {R : Type*}
  [sharedInstance1 : AddGroup R]
  [sharedInstance2 : Fintype R]
  [sharedInstance3 : DecidableEq R]
include R sharedInstance1 sharedInstance2 sharedInstance3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_damped_moving_edge_eq_shifted
    (aTarget aSource : Bool) (delta : R) (β ρTarget ρSource : ℝ)
    (x y : GhostPhaseState R) :
    ghostPhaseDampedMovingEdge aTarget aSource delta β ρTarget ρSource x y =
      ghostPhaseDampedEdge aTarget aSource 0 (-delta) β ρTarget ρSource
        x (ghostPhaseShift delta y) := by
  unfold ghostPhaseDampedMovingEdge ghostPhaseDampedEdge ghostPhaseMovingEdge
  rw [ghost_phase_diagonal_translation 0 delta ρSource y]
  simp only [zero_sub]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_damped_edge_conjugation
    (aTarget aSource : Bool) (hTarget hSource : R) (β ρTarget ρSource : ℝ)
    (x y : GhostPhaseState R) :
    ghostPhaseDampedEdge aTarget aSource hTarget hSource β ρTarget ρSource
      ((ghostPhaseShift hTarget).symm x) ((ghostPhaseShift hSource).symm y) =
      ghostPhaseDampedMovingEdge aTarget aSource (hTarget - hSource) β ρTarget ρSource x y := by
  unfold ghostPhaseDampedEdge ghostPhaseDampedMovingEdge
  rw [ghost_phase_edge_conjugation,
    ghost_phase_diagonal_relative_zero, ghost_phase_diagonal_relative_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_moving_edge_active_active  (delta : R) (β : ℝ) :
    ghostPhaseMovingEdge true true delta β none none =
      if delta = 0 then 1 else 0 := by
  rw [ghostPhaseMovingEdge, ghostPhaseShift_active, ghost_phase_edge_active_active]
  simp only [neg_eq_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_moving_edge_inactive_active
    (delta : R) (β : ℝ) (x : GhostFiniteState R) :
    ghostPhaseMovingEdge false true delta β (some x) none =
      match x with
      | none => 0
      | some none => 1
      | some (some r) => if r = -delta then 1 else 0 := by
  rw [ghostPhaseMovingEdge, ghostPhaseShift_active, ghost_phase_edge_inactive_active]
  rcases x with _ | (_ | r) <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_moving_edge_active_inactive
    (delta : R) (β : ℝ) (y : GhostFiniteState R) :
    ghostPhaseMovingEdge true false delta β none (some y) =
      match y with
      | none => β
      | some none => 0
      | some (some r) => if r = delta then 1 else 0 := by
  change ghostPhaseEdge true false 0 (-delta) β none (some (ghostMemoryShift delta y)) = _
  rw [ghost_phase_edge_active_inactive]
  rcases y with _ | (_ | r) <;>
    simp [ghostActiveInput, ghostMemoryShift, sub_eq_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_moving_edge_inactive_inactive
    (delta : R) (β : ℝ) (x y : GhostFiniteState R) :
    ghostPhaseMovingEdge false false delta β (some x) (some y) =
      if x = ghostMemoryShift delta y then 1 else 0 := by
  exact ghost_phase_edge_inactive_inactive 0 (-delta) β x (ghostMemoryShift delta y)
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_run_count_eq_active_run_count {α : Type*} [DecidableEq α]
    (A : ℕ → Finset α) (n : ℕ) (p : α) :
    ghostPhaseRunCount (fun j => decide (p ∈ A j)) n = activeRunCount A n p := by
  induction n with
  | zero => simp [ghostPhaseRunCount, activeRunCount]
  | succ n ih =>
    rw [ghostPhaseRunCount, ih]
    simp only [activeRunCount]
    rw [sum_range_succ]
    simp [mem_sdiff, Nat.add_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_phase_run_count {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ}
    (L : ℕ → PhysicalMarkLists P J ell) (n : ℕ) (p : PhysicalPrime P) :
    ghostPhaseRunCount (fun j => decide (p ∈ physicalMarkedPrimes (L j))) n =
      activeRunCount (fun j => physicalGroupMarks (L j) p.1) n p.2.val := by
  simp_rw [mem_physical_marked_primes]
  exact ghost_phase_run_count_eq_active_run_count _ n p.2.val
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_binary_kernel_expansion {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {R : Type*} [CommSemiring R]
    (x u : (i : I) → X i) (a b : I → R) (F : ((i : I) → X i) → R) :
    (∑ y : (i : I) → X i,
      (∏ i, (a i * (if y i = x i then 1 else 0) +
        b i * (if y i = u i then 1 else 0))) * F y) =
      ∑ c : I → Bool, (∏ i, if c i then b i else a i) *
        F (fun i => if c i then u i else x i) := by
  classical
  have hlocal (i : I) (y : X i) :
      a i * (if y = x i then 1 else 0) + b i * (if y = u i then 1 else 0) =
        ∑ c : Bool, if y = (if c then u i else x i) then (if c then b i else a i)
          else 0 := by
    simp [mul_ite, add_comm]
  have hcollapse (v : (i : I) → X i) (w : I → R) :
      (∑ y : (i : I) → X i, (∏ i, if y i = v i then w i else 0) * F y) =
        (∏ i, w i) * F v := by
    simp_rw [Fintype.prod_ite_zero, ← funext_iff]
    simp
  calc
    _ = ∑ y : (i : I) → X i,
        (∏ i, ∑ c : Bool,
          if y i = (if c then u i else x i) then (if c then b i else a i) else 0) *
          F y := by
      simp_rw [hlocal]
    _ = ∑ y : (i : I) → X i,
        (∑ c : I → Bool, ∏ i,
          if y i = (if c i then u i else x i) then (if c i then b i else a i) else 0) *
          F y := by
      simp_rw [Fintype.prod_sum]
    _ = ∑ c : I → Bool, ∑ y : (i : I) → X i,
        (∏ i, if y i = (if c i then u i else x i) then (if c i then b i else a i)
          else 0) * F y := by
      simp only [sum_mul]
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro c _
      exact hcollapse (fun i => if c i then u i else x i)
        (fun i => if c i then b i else a i)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ghostPhaseEndpoint {R : Type*} (h : R) : GhostPhaseState R → GhostPhaseState R
  | some none => some (some (some h))
  | some (some (some _)) => some (some none)
  | z => z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseRetain {R : Type*} [DecidableEq R]
    (a : Bool) (h : R) (η ρ : ℝ) (z : GhostPhaseState R) : ℝ :=
  ghostPhaseDampedVisit a h η 0 ρ z z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseEndpointWeight {R : Type*} [DecidableEq R]
    (a : Bool) (h : R) (η β ρ : ℝ) : GhostPhaseState R → ℝ :=
  if a then fun _ => 0 else fun z => match z with
    | some none => -β * η / ρ
    | some (some (some r)) => if r = h then -η / ρ else 0
    | _ => 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_visit_two_choices {R : Type*} [DecidableEq R]
    (a : Bool) (h : R) (η β ρ : ℝ) (x y : GhostPhaseState R) :
    ghostPhaseDampedVisit a h η β ρ x y =
      ghostPhaseRetain a h η ρ y * (if x = y then 1 else 0) +
      ghostPhaseEndpointWeight a h η β ρ y *
        (if x = ghostPhaseEndpoint h y then 1 else 0) := by
  cases a <;> rcases x with _ | (_ | (_ | r)) <;>
    rcases y with _ | (_ | (_ | s)) <;>
    simp [ghostPhaseRetain, ghostPhaseDampedVisit, ghostPhaseVisit, ghostFiniteKernel,
      ghostPhaseDiagonal, ghostPhaseEndpointWeight, ghostPhaseEndpoint]
  all_goals split_ifs <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_tensor_visit_choices {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (a : I → Bool) (h : (i : I) → R i) (η β ρ : I → ℝ)
    (y : (i : I) → GhostPhaseState (R i))
    (F : ((i : I) → GhostPhaseState (R i)) → ℝ) :
    (∑ x, (∏ i, ghostPhaseDampedVisit (a i) (h i) (η i) (β i) (ρ i)
      (x i) (y i)) * F x) =
      ∑ c : I → Bool,
        (∏ i, if c i then ghostPhaseEndpointWeight (a i) (h i) (η i) (β i) (ρ i) (y i)
          else ghostPhaseRetain (a i) (h i) (η i) (ρ i) (y i)) *
        F (fun i => if c i then ghostPhaseEndpoint (h i) (y i) else y i) := by
  simp_rw [ghost_phase_visit_two_choices]
  exact finite_binary_kernel_expansion y (fun i => ghostPhaseEndpoint (h i) (y i))
    (fun i => ghostPhaseRetain (a i) (h i) (η i) (ρ i) (y i))
    (fun i => ghostPhaseEndpointWeight (a i) (h i) (η i) (β i) (ρ i) (y i)) F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_endpoint_weight_support {R : Type*} [DecidableEq R]
    (a : Bool) (h : R) (η β ρ : ℝ) (y : GhostPhaseState R)
    (hy : ghostPhaseEndpointWeight a h η β ρ y ≠ 0) :
    a = false ∧ (y = some none ∨ y = some (some (some h))) := by
  cases a <;> rcases y with _ | (_ | (_ | r)) <;>
    simp_all [ghostPhaseEndpointWeight]
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_weighted_power_le {ι : Type*} [Fintype ι]
    (w l : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hl : ∀ i, 0 ≤ l i)
    {R : ℕ} (hR : 1 ≤ R) :
    (∑ i, w i * l i) ^ R ≤
      (∑ i, w i) ^ (R - 1) * ∑ i, w i * (l i) ^ R := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R ≠ 0)
  let W := ∑ i, w i
  have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ => hw i)
  by_cases hzero : W = 0
  · have hwzero : ∀ i, w i = 0 := by
      intro i
      have hi : w i ≤ W := Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
      exact le_antisymm (hzero ▸ hi) (hw i)
    simp [hwzero]
  · have hWpos : 0 < W := lt_of_le_of_ne hW (Ne.symm hzero)
    have hj := (convexOn_pow (𝕜 := ℝ) (n + 1)).map_centerMass_le
      (t := Finset.univ) (w := w) (p := l)
      (fun i _ => hw i) hWpos (fun i _ => hl i)
    simp only [Finset.centerMass, smul_eq_mul, Function.comp_apply] at hj
    change (W⁻¹ * ∑ i, w i * l i) ^ (n + 1) ≤
      W⁻¹ * ∑ i, w i * l i ^ (n + 1) at hj
    have hm := mul_le_mul_of_nonneg_left hj (pow_nonneg hW (n + 1))
    have hc : W ^ (n + 1) * W⁻¹ ^ (n + 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hzero, one_pow]
    rw [mul_pow, ← mul_assoc, hc, one_mul] at hm
    simpa only [Nat.succ_sub_one, pow_succ, mul_assoc, mul_inv_cancel_left₀ hzero, W] using hm
end
section
open scoped BigOperators InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem spectral_coordinates_pow (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric)
    (R : ℕ) (f : E) (i : Fin (Module.finrank ℂ E)) :
    (hT.eigenvectorBasis rfl).repr ((T ^ R) f) i =
      (hT.eigenvalues rfl i : ℂ) ^ R * (hT.eigenvectorBasis rfl).repr f i := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [pow_succ', Module.End.mul_apply,
      hT.eigenvectorBasis_apply_self_apply rfl, ih, pow_succ']
    simp only [RCLike.ofReal_eq_complex_ofReal, mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem spectral_moment_eq_sum (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric)
    (R : ℕ) (f : E) :
    (inner ℂ f ((T ^ R) f)).re =
      ∑ i, ‖inner ℂ (hT.eigenvectorBasis rfl i) f‖ ^ 2 *
        (hT.eigenvalues rfl i) ^ R := by
  rw [← (hT.eigenvectorBasis rfl).sum_inner_mul_inner f ((T ^ R) f), Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi := spectral_coordinates_pow T hT R f i
  simp only [OrthonormalBasis.repr_apply_apply] at hi
  rw [hi]
  rw [show (inner ℂ f (hT.eigenvectorBasis rfl i)) *
      ((hT.eigenvalues rfl i : ℂ) ^ R * inner ℂ (hT.eigenvectorBasis rfl i) f) =
      (hT.eigenvalues rfl i : ℂ) ^ R *
      (inner ℂ f (hT.eigenvectorBasis rfl i) *
      inner ℂ (hT.eigenvectorBasis rfl i) f) by ring]
  rw [← inner_conj_symm f (hT.eigenvectorBasis rfl i), RCLike.conj_mul]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring
end
section
open scoped BigOperators InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem positive_spectral_moment_power (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric)
    (hpos : ∀ f : E, 0 ≤ (inner ℂ f (T f)).re) (f : E) {R : ℕ} (hR : 1 ≤ R) :
    (inner ℂ f (T f)).re ^ R ≤
      ‖f‖ ^ (2 * (R - 1)) * (inner ℂ f ((T ^ R) f)).re := by
  have hl (i : Fin (Module.finrank ℂ E)) : 0 ≤ hT.eigenvalues rfl i :=
    eigenvalue_nonneg_of_nonneg (hT.hasEigenvalue_eigenvalues rfl i) hpos
  have h := finite_weighted_power_le
    (fun i => ‖inner ℂ (hT.eigenvectorBasis rfl i) f‖ ^ 2)
    (hT.eigenvalues rfl) (fun _ => sq_nonneg _) hl hR
  rw [(hT.eigenvectorBasis rfl).sum_sq_norm_inner_right,
    ← spectral_moment_eq_sum T hT R f, ← pow_mul] at h
  have hfirst := spectral_moment_eq_sum T hT 1 f
  simp only [pow_one] at hfirst
  rwa [← hfirst] at h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem positive_spectral_moment_nonneg (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric)
    (hpos : ∀ f : E, 0 ≤ (inner ℂ f (T f)).re) (R : ℕ) (f : E) :
    0 ≤ (inner ℂ f ((T ^ R) f)).re := by
  rw [spectral_moment_eq_sum T hT R f]
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (sq_nonneg _)
  exact pow_nonneg
    (eigenvalue_nonneg_of_nonneg (hT.hasEigenvalue_eigenvalues rfl i) hpos) R
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_pairing_moment_power (A : E →ₗ[ℂ] E) (f g : E) {R : ℕ} (hR : 1 ≤ R) :
    ‖inner ℂ f (A g)‖ ^ (2 * R) ≤
      ‖g‖ ^ (2 * R) * ‖f‖ ^ (2 * (R - 1)) *
        (inner ℂ f (((A * A.adjoint) ^ R) f)).re := by
  have hsym : (A * A.adjoint).IsSymmetric :=
    LinearMap.isSymmetric_self_comp_adjoint A
  have hpos (v : E) : 0 ≤ (inner ℂ v ((A * A.adjoint) v)).re := by
    rw [Module.End.mul_apply, ← LinearMap.adjoint_inner_left]
    exact inner_self_nonneg (𝕜 := ℂ) (x := A.adjoint v)
  have hmoment := positive_spectral_moment_power (A * A.adjoint) hsym hpos f hR
  have hinner : (inner ℂ f ((A * A.adjoint) f)).re = ‖A.adjoint f‖ ^ 2 := by
    rw [Module.End.mul_apply, ← LinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hinner, ← pow_mul] at hmoment
  have hcs : ‖inner ℂ f (A g)‖ ≤ ‖A.adjoint f‖ * ‖g‖ := by
    rw [← LinearMap.adjoint_inner_left]
    exact norm_inner_le_norm _ _
  calc
    ‖inner ℂ f (A g)‖ ^ (2 * R) ≤ (‖A.adjoint f‖ * ‖g‖) ^ (2 * R) :=
      pow_le_pow_left₀ (norm_nonneg _) hcs _
    _ = ‖g‖ ^ (2 * R) * ‖A.adjoint f‖ ^ (2 * R) := by rw [mul_pow, mul_comm]
    _ ≤ ‖g‖ ^ (2 * R) *
        (‖f‖ ^ (2 * (R - 1)) * (inner ℂ f (((A * A.adjoint) ^ R) f)).re) :=
      mul_le_mul_of_nonneg_left hmoment (pow_nonneg (norm_nonneg _) _)
    _ = _ := by ring
end
end Bounty
end
