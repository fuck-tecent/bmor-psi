import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIIModel

/-!
# Weighted Dispersion Model Approximation (`WeightedModelApproxProp`)

Proves:
1. `fejer_weighted_ap_sum_approx` and `fixedZ_coarse_sw_approx`
2. `coarseAngleProfile_sub_four_boxProfileWeight_le`
3. `weighted_model_approx : WeightedModelApproxProp`
-/

open scoped BigOperators Classical
open Filter MeasureTheory GaussianChen

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

noncomputable section

section FixedZCoarseSW

lemma typeIIAlphaSpec_nonneg {X M : ℕ} {α : ℕ → ℝ} (hα : TypeIIAlphaSpec X M α) (n : ℕ) :
    0 ≤ α n := by
  rcases hα with ⟨_, _, _, _, _, hdef⟩ | ⟨_, _, _, _, _, _, _, hdef⟩
  · rw [hdef n]; split_ifs <;> norm_num
  · rw [hdef n]; split_ifs <;> norm_num

def radL (M N s : ℕ) : ℕ := M + s * (M / N)

def radR (M N s : ℕ) : ℕ :=
  if s + 1 = N then 2 * M else M + (s + 1) * (M / N) - 1

lemma rad_bounds {M N s : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (hs : s < N) :
    M ≤ radL M N s ∧ radL M N s ≤ radR M N s ∧ radR M N s ≤ 2 * M ∧
      radR M N s - radL M N s ≤ M / N + N := by
  have hq : 1 ≤ M / N := Nat.div_pos hNM hN
  unfold radL radR
  split_ifs with hlast
  · have hmul : s * (M / N) ≤ M :=
      (Nat.mul_le_mul_right _ (by omega : s ≤ N)).trans (Nat.mul_div_le M N)
    have hrem : M - s * (M / N) ≤ M / N + N := by
      have hdm := Nat.div_add_mod M N
      have hmod := Nat.mod_lt M (by omega : 0 < N)
      have hNmul : N * (M / N) = s * (M / N) + M / N := by rw [← hlast]; ring
      omega
    refine ⟨by omega, by omega, le_rfl, by omega⟩
  · have hmul : (s + 1) * (M / N) ≤ M :=
      (Nat.mul_le_mul_right _ (by omega : s + 1 ≤ N)).trans (Nat.mul_div_le M N)
    have hstep : (s + 1) * (M / N) = s * (M / N) + M / N := by ring
    refine ⟨by omega, by omega, by omega, by omega⟩

lemma rad_partition_Icc {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    Finset.Icc M (2 * M) = (Finset.range N).biUnion (fun s => Finset.Icc (radL M N s) (radR M N s)) := by
  have hq : 1 ≤ M / N := Nat.div_pos hNM hN
  ext n
  simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · intro ⟨h1, h2⟩
    let s := min (N - 1) ((n - M) / (M / N))
    refine ⟨s, by omega, ?_, ?_⟩
    · unfold radL
      have hmul : s * (M / N) ≤ n - M :=
        (Nat.mul_le_mul_right (M / N) (min_le_right _ _)).trans (Nat.div_mul_le_self (n - M) (M / N))
      omega
    · unfold radR
      split_ifs with hlast
      · exact h2
      · have hs_eq : s = (n - M) / (M / N) := by dsimp [s]; exact min_eq_right (by omega)
        have hlt : n - M < (s + 1) * (M / N) := by
          rw [hs_eq, Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega)
        omega
  · rintro ⟨s, hs, hlo, hhi⟩
    obtain ⟨h1, _, h3, _⟩ := rad_bounds hN hNM hs
    exact ⟨h1.trans hlo, hhi.trans h3⟩

lemma rad_pairwiseDisjoint {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) (fun s => Finset.Icc (radL M N s) (radR M N s)) := by
  have hq : 1 ≤ M / N := Nat.div_pos hNM hN
  intro s₁ hs₁ s₂ hs₂ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro n h1 h2
  have hs1 : s₁ < N := Finset.mem_range.1 hs₁
  have hs2 : s₂ < N := Finset.mem_range.1 hs₂
  rcases Finset.mem_Icc.1 h1 with ⟨h1l, h1r⟩
  rcases Finset.mem_Icc.1 h2 with ⟨h2l, h2r⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnot : s₁ + 1 ≠ N := by omega
    unfold radR at h1r; rw [ite_eq_right hnot] at h1r
    unfold radL at h2l
    have hmul : (s₁ + 1) * (M / N) ≤ s₂ * (M / N) := Nat.mul_le_mul_right _ (by omega)
    omega
  · have hnot : s₂ + 1 ≠ N := by omega
    unfold radR at h2r; rw [ite_eq_right hnot] at h2r
    unfold radL at h1l
    have hmul : (s₂ + 1) * (M / N) ≤ s₁ * (M / N) := Nat.mul_le_mul_right _ (by omega)
    omega

lemma fejer_weighted_ap_sum_approx {M L₁ L₂ K : ℕ} {α : ℕ → ℝ} {d a₀ z : GaussianInt}
    {u v E_sw : ℝ}
    (hK : 1 ≤ K) (hM : 1 ≤ M) (hz : z ≠ 0) (huv : |v - u| ≤ 2 * Real.pi)
    (hsw : ∀ k : ℤ, k ∈ Finset.Icc (-(K - 1 : ℤ)) ((K - 1 : ℤ)) →
      ‖(∑ w ∈ (primaryPrimitiveSet M).filter (fun w =>
          L₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ L₂ ∧ gModMk d w = gModMk d a₀),
          (α w.norm.natAbs : ℂ) * gAngleCharM k w) -
        (if k = 0 then (((4 / (gPhi d : ℝ)) *
          ∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ) : ℝ) : ℂ) else 0)‖ ≤ E_sw) :
    |(∑ w ∈ (primaryPrimitiveSet M).filter (fun w =>
          L₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ L₂ ∧ gModMk d w = gModMk d a₀),
          α w.norm.natAbs * (fejerIntervalPoly K u v (Complex.arg (gToC (w * z)))).re) -
      (((v - u) / (2 * Real.pi)) * ((4 / (gPhi d : ℝ)) *
        ∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ)))| ≤
      (2 * (K : ℝ)) * E_sw := by
  set W := (primaryPrimitiveSet M).filter (fun w =>
      L₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ L₂ ∧ gModMk d w = gModMk d a₀)
  set I_K := Finset.Icc (-(K - 1 : ℤ)) ((K - 1 : ℤ))
  set MT : ℝ := (4 / (gPhi d : ℝ)) * ∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ)
  have hsum_re : (∑ w ∈ W, α w.norm.natAbs * (fejerIntervalPoly K u v (Complex.arg (gToC (w * z)))).re) =
      (∑ k ∈ I_K, (fejerIntervalCoeff K u v k * gAngleCharM k z) *
        ∑ w ∈ W, (α w.norm.natAbs : ℂ) * gAngleCharM k w).re := by
    have hswap : (∑ k ∈ I_K, (fejerIntervalCoeff K u v k * gAngleCharM k z) *
        ∑ w ∈ W, (α w.norm.natAbs : ℂ) * gAngleCharM k w) =
      ∑ w ∈ W, (α w.norm.natAbs : ℂ) * fejerIntervalPoly K u v (Complex.arg (gToC (w * z))) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hw0 : w ≠ 0 := by
        intro h0; have := (mem_primaryPrimitiveSet_iff.1 (Finset.mem_filter.1 hw).1).1
        rw [h0] at this; simp at this; omega
      rw [fejerIntervalPoly_arg_eq_gAngleCharM K u v hw0 hz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hswap, Complex.re_sum]
    refine Finset.sum_congr rfl fun w _ => by simp [Complex.mul_re]
  have hmain_eq : (((v - u) / (2 * Real.pi)) * MT) =
      (∑ k ∈ I_K, (fejerIntervalCoeff K u v k * gAngleCharM k z) *
        (if k = 0 then (MT : ℂ) else 0)).re := by
    rw [Finset.sum_eq_single (0 : ℤ)]
    · have hc0 : fejerIntervalCoeff K u v 0 = (((v - u) / (2 * Real.pi) : ℝ) : ℂ) := by
        unfold fejerIntervalCoeff; simp
      have hg0 : gAngleCharM 0 z = 1 := by unfold gAngleCharM; rw [ite_eq_right hz]; simp
      rw [ite_eq_left rfl, hc0, hg0, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
    · intro k _ hk0; rw [ite_eq_right hk0, mul_zero]
    · intro h0; exfalso; exact h0 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  rw [hsum_re, hmain_eq, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ I_K,
      ‖(fejerIntervalCoeff K u v k * gAngleCharM k z) *
          (∑ w ∈ W, (α w.norm.natAbs : ℂ) * gAngleCharM k w) -
        (fejerIntervalCoeff K u v k * gAngleCharM k z) *
          (if k = 0 then (MT : ℂ) else 0)‖ ≤ E_sw := fun k hk => by
    rw [← mul_sub, norm_mul, norm_mul]
    have hc_le : ‖fejerIntervalCoeff K u v k‖ ≤ 1 := by
      by_cases hk0 : k = 0
      · subst hk0; unfold fejerIntervalCoeff; rw [ite_eq_left rfl, Complex.norm_real, Real.norm_eq_abs,
          abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        exact (div_le_one (by positivity)).2 huv
      · exact norm_fejerIntervalCoeff_le hK u v hk hk0
    have hg_le : ‖gAngleCharM k z‖ ≤ 1 := by
      unfold gAngleCharM; rw [ite_eq_right hz, norm_zpow]
      have hne : gToC z ≠ 0 := by
        intro h0; apply hz
        have hsq := norm_gToC_sq z
        rw [h0, norm_zero, zero_pow (by norm_num)] at hsq
        have hn0 : z.norm = 0 := Int.natAbs_eq_zero.1 (by exact_mod_cast hsq.symm)
        rw [gnorm_eq] at hn0
        exact Zsqrtd.ext (show z.re = 0 by nlinarith) (show z.im = 0 by nlinarith)
      have ha1 : ‖angleUnit (gToC z)‖ = 1 := by
        unfold angleUnit
        rw [ite_eq_right hne, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (norm_pos_iff.2 hne), div_self (norm_pos_iff.2 hne).ne']
      rw [ha1, one_zpow]
    have hprod1 : ‖fejerIntervalCoeff K u v k‖ * ‖gAngleCharM k z‖ ≤ 1 :=
      (mul_le_mul hc_le hg_le (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
    exact (mul_le_mul hprod1 (hsw k hk) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (I_K.card : ℝ) ≤ 2 * (K : ℝ) := by
    have hnat : I_K.card ≤ 2 * K := by dsimp [I_K]; rw [Int.card_Icc]; omega
    exact_mod_cast hnat
  have hE_nn : 0 ≤ E_sw := (norm_nonneg _).trans (hsw 0 (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
  exact mul_le_mul_of_nonneg_right hcard hE_nn

private lemma min_one_div_sub_le {c r₁ r₂ : ℝ} (hc : 0 ≤ c) (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) :
    min 1 (c / r₁) - min 1 (c / r₂) ≤ 1 - r₁ / r₂ := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ h12
  by_cases h1 : c / r₁ ≤ 1
  · have h2 : c / r₂ ≤ 1 := (div_le_div_of_nonneg_left hc hr₁ h12).trans h1
    rw [min_eq_right h1, min_eq_right h2]
    have hid : c / r₁ - c / r₂ = (c / r₁) * (1 - r₁ / r₂) := by field_simp [hr₁.ne', hr₂.ne']
    rw [hid]
    exact (mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 ((div_le_one hr₂).2 h12))).trans_eq (one_mul _)
  · push Not at h1
    rw [min_eq_left h1.le]
    by_cases h2 : c / r₂ ≤ 1
    · rw [min_eq_right h2]
      have hge : r₁ / r₂ ≤ c / r₂ := by
        rw [div_le_div_iff_of_pos_right hr₂]; linarith [(one_lt_div hr₁).1 h1]
      linarith
    · push Not at h2
      rw [min_eq_left h2.le, sub_self]
      exact sub_nonneg.2 ((div_le_one hr₂).2 h12)

lemma binAngle_bounds {X J j : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    0 ≤ binAngleLo X J j r₁ r₂ ∧ binAngleLo X J j r₁ r₂ ≤ Real.pi / 2 ∧
      0 ≤ binAngleHi X J j r₁ r₂ ∧ binAngleHi X J j r₁ r₂ ≤ Real.pi / 2 := by
  have ha_ge : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.arcsin (min 1 x) := fun x hx =>
    Real.arcsin_nonneg.2 (le_min zero_le_one hx)
  have hc_le : ∀ x : ℝ, 0 ≤ x → Real.arccos (min 1 x) ≤ Real.pi / 2 := fun x hx => by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    linarith [Real.arcsin_nonneg.2 (le_min zero_le_one hx)]
  unfold binAngleLo binAngleHi
  refine ⟨le_trans (Real.arccos_nonneg _) (le_max_right _ _),
    max_le (Real.arcsin_le_pi_div_two _) (hc_le _ (by positivity)),
    le_min (ha_ge _ (by positivity)) (Real.arccos_nonneg _),
    le_trans (min_le_left _ _) (Real.arcsin_le_pi_div_two _)⟩

lemma binAngle_mono_lipschitz {X J j : ℕ} {r_lo r_hi : ℝ} (hr_lo : 0 < r_lo) (hle : r_lo ≤ r_hi) :
    binAngleLo X J j r_hi r_lo ≤ binAngleLo X J j r_lo r_hi ∧
      binAngleLo X J j r_lo r_hi - binAngleLo X J j r_hi r_lo ≤ 3 * Real.sqrt (1 - r_lo / r_hi) ∧
      binAngleHi X J j r_hi r_lo ≤ binAngleHi X J j r_lo r_hi ∧
      binAngleHi X J j r_lo r_hi - binAngleHi X J j r_hi r_lo ≤ 3 * Real.sqrt (1 - r_lo / r_hi) := by
  have hr_hi : 0 < r_hi := lt_of_lt_of_le hr_lo hle
  have hsin_step : ∀ c : ℝ, 0 ≤ c →
      Real.arcsin (min 1 (c / r_hi)) ≤ Real.arcsin (min 1 (c / r_lo)) ∧
      Real.arcsin (min 1 (c / r_lo)) - Real.arcsin (min 1 (c / r_hi)) ≤ 3 * Real.sqrt (1 - r_lo / r_hi) := by
    intro c hc
    have h1 : min (1 : ℝ) (c / r_hi) ≤ min 1 (c / r_lo) :=
      min_le_min_left (1 : ℝ) (div_le_div_of_nonneg_left hc hr_lo hle)
    refine ⟨Real.arcsin_le_arcsin h1, ?_⟩
    exact (arcsin_sub_le_three_sqrt (le_min zero_le_one (div_nonneg hc hr_hi.le)) h1 (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_one_div_sub_le hc hr_lo hle)) (by norm_num))
  have hcos_step : ∀ c : ℝ, 0 ≤ c →
      Real.arccos (min 1 (c / r_lo)) ≤ Real.arccos (min 1 (c / r_hi)) ∧
      Real.arccos (min 1 (c / r_hi)) - Real.arccos (min 1 (c / r_lo)) ≤ 3 * Real.sqrt (1 - r_lo / r_hi) := by
    intro c hc
    have h1 : min (1 : ℝ) (c / r_hi) ≤ min 1 (c / r_lo) :=
      min_le_min_left (1 : ℝ) (div_le_div_of_nonneg_left hc hr_lo hle)
    refine ⟨Real.arccos_le_arccos h1, ?_⟩
    exact (arccos_sub_le_three_sqrt (le_min zero_le_one (div_nonneg hc hr_hi.le)) h1 (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_one_div_sub_le hc hr_lo hle)) (by norm_num))
  obtain ⟨ha1, ha2⟩ := hsin_step ((subLeft X J j : ℝ) ^ 2) (by positivity)
  obtain ⟨hc1, hc2⟩ := hcos_step (2 * (boxK X : ℝ)) (by positivity)
  obtain ⟨hb1, hb2⟩ := hsin_step ((subRight X J j : ℝ) ^ 2) (by positivity)
  obtain ⟨hd1, hd2⟩ := hcos_step (2 * (boxK0Cut X : ℝ)) (by positivity)
  unfold binAngleLo binAngleHi
  refine ⟨max_le_max ha1 hc1, ?_, min_le_min hb1 hd1, ?_⟩
  · have : max (Real.arcsin (min 1 ((subLeft X J j : ℝ) ^ 2 / r_lo))) (Real.arccos (min 1 (2 * (boxK X : ℝ) / r_hi))) ≤
        max (Real.arcsin (min 1 ((subLeft X J j : ℝ) ^ 2 / r_hi))) (Real.arccos (min 1 (2 * (boxK X : ℝ) / r_lo))) +
          3 * Real.sqrt (1 - r_lo / r_hi) := max_le
      (by linarith [le_max_left (Real.arcsin (min 1 ((subLeft X J j : ℝ) ^ 2 / r_hi))) (Real.arccos (min 1 (2 * (boxK X : ℝ) / r_lo)))])
      (by linarith [le_max_right (Real.arcsin (min 1 ((subLeft X J j : ℝ) ^ 2 / r_hi))) (Real.arccos (min 1 (2 * (boxK X : ℝ) / r_lo)))])
    linarith
  · have hmin : min (Real.arcsin (min 1 ((subRight X J j : ℝ) ^ 2 / r_lo))) (Real.arccos (min 1 (2 * (boxK0Cut X : ℝ) / r_hi))) ≤
        min (Real.arcsin (min 1 ((subRight X J j : ℝ) ^ 2 / r_hi))) (Real.arccos (min 1 (2 * (boxK0Cut X : ℝ) / r_lo))) +
          3 * Real.sqrt (1 - r_lo / r_hi) := by
      rcases min_cases (Real.arcsin (min 1 ((subRight X J j : ℝ) ^ 2 / r_hi)))
        (Real.arccos (min 1 (2 * (boxK0Cut X : ℝ) / r_lo))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; exact (min_le_left _ _).trans (by linarith [hb2])
      · rw [hm]; exact (min_le_right _ _).trans (by linarith [hd2])
    linarith

lemma binAngle_mid_sandwich {X J j : ℕ} {r_lo r r_hi : ℝ} (hr_lo : 0 < r_lo) (h1 : r_lo ≤ r) (h2 : r ≤ r_hi) :
    binAngleLo X J j r_hi r_lo ≤ binAngleLo X J j r r ∧
      binAngleLo X J j r r ≤ binAngleLo X J j r_lo r_hi ∧
      binAngleHi X J j r_hi r_lo ≤ binAngleHi X J j r r ∧
      binAngleHi X J j r r ≤ binAngleHi X J j r_lo r_hi := by
  have hr : 0 < r := lt_of_lt_of_le hr_lo h1
  unfold binAngleLo binAngleHi
  have hs1 : ∀ c : ℝ, 0 ≤ c → Real.arcsin (min 1 (c / r_hi)) ≤ Real.arcsin (min 1 (c / r)) :=
    fun c hc => Real.arcsin_le_arcsin (min_le_min_left (1 : ℝ) (div_le_div_of_nonneg_left hc hr h2))
  have hs2 : ∀ c : ℝ, 0 ≤ c → Real.arcsin (min 1 (c / r)) ≤ Real.arcsin (min 1 (c / r_lo)) :=
    fun c hc => Real.arcsin_le_arcsin (min_le_min_left (1 : ℝ) (div_le_div_of_nonneg_left hc hr_lo h1))
  have hc1 : ∀ c : ℝ, 0 ≤ c → Real.arccos (min 1 (c / r_lo)) ≤ Real.arccos (min 1 (c / r)) :=
    fun c hc => Real.arccos_le_arccos (min_le_min_left (1 : ℝ) (div_le_div_of_nonneg_left hc hr_lo h1))
  have hc2 : ∀ c : ℝ, 0 ≤ c → Real.arccos (min 1 (c / r)) ≤ Real.arccos (min 1 (c / r_hi)) :=
    fun c hc => Real.arccos_le_arccos (min_le_min_left (1 : ℝ) (div_le_div_of_nonneg_left hc hr h2))
  exact ⟨max_le_max (hs1 _ (by positivity)) (hc1 _ (by positivity)),
    max_le_max (hs2 _ (by positivity)) (hc2 _ (by positivity)),
    min_le_min (hs1 _ (by positivity)) (hc1 _ (by positivity)),
    min_le_min (hs2 _ (by positivity)) (hc2 _ (by positivity))⟩

set_option maxHeartbeats 600000 in
lemma single_bin_rad_ap_approx {X J j M L₁ L₂ K : ℕ} {α : ℕ → ℝ} {d a₀ z : GaussianInt}
    {δ_ang E_sw : ℝ}
    (hK : 1 ≤ K) (hM : 1 ≤ M) (hL1 : 1 ≤ L₁) (hL12 : L₁ ≤ L₂)
    (hL0 : 1 ≤ subLeft X J j) (hK0 : 1 ≤ boxK0Cut X)
    (hz : z ≠ 0) (hm_pos : 1 ≤ z.norm.natAbs)
    (hα_nn : ∀ n, 0 ≤ α n)
    (hδ : 0 < δ_ang) (hδ_le : δ_ang ≤ Real.pi / 4)
    (hsw : ∀ k : ℤ, k ∈ Finset.Icc (-(K - 1 : ℤ)) ((K - 1 : ℤ)) →
      ‖(∑ w ∈ (primaryPrimitiveSet M).filter (fun w =>
          L₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ L₂ ∧ gModMk d w = gModMk d a₀),
          (α w.norm.natAbs : ℂ) * gAngleCharM k w) -
        (if k = 0 then (((4 / (gPhi d : ℝ)) *
          ∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ) : ℝ) : ℂ) else 0)‖ ≤ E_sw) :
    let W := (primaryPrimitiveSet M).filter (fun w =>
        L₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ L₂ ∧ gModMk d w = gModMk d a₀)
    let m := z.norm.natAbs
    let r_lo := Real.sqrt ((L₁ : ℝ) * (m : ℝ))
    let r_hi := Real.sqrt ((L₂ : ℝ) * (m : ℝ))
    let S_rho := ∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ)
    |(∑ w ∈ W, if (2 * (boxK0Cut X : ℝ)) ≤ reProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
          reProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (2 * (boxK X : ℝ)) ∧
          (subLeft X J j : ℝ) ^ 2 < imProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
          imProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X J j : ℝ) ^ 2 then α w.norm.natAbs else 0) -
      ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) *
        ∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ) *
          max 0 (binAngleHi X J j (Real.sqrt ((n * m : ℕ) : ℝ)) (Real.sqrt ((n * m : ℕ) : ℝ)) -
            binAngleLo X J j (Real.sqrt ((n * m : ℕ) : ℝ)) (Real.sqrt ((n * m : ℕ) : ℝ)))| ≤
      (4 / (gPhi d : ℝ)) * S_rho *
        ((6 * Real.sqrt (1 - r_lo / r_hi) + 2 * δ_ang) / (2 * Real.pi) +
          Real.pi ^ 2 / ((K : ℝ) * δ_ang ^ 2)) +
      (2 * (K : ℝ) + Real.pi ^ 2 / ((K : ℝ) * δ_ang ^ 2)) * E_sw := by
  dsimp only
  set W := (primaryPrimitiveSet M).filter (fun w =>
      L₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ L₂ ∧ gModMk d w = gModMk d a₀)
  set m := z.norm.natAbs
  set r_lo := Real.sqrt ((L₁ : ℝ) * (m : ℝ))
  set r_hi := Real.sqrt ((L₂ : ℝ) * (m : ℝ))
  set S_rho := ∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ)
  have hr_lo_pos : 0 < r_lo := Real.sqrt_pos.2 (mul_pos (by exact_mod_cast hL1) (by exact_mod_cast hm_pos))
  have hr_le : r_lo ≤ r_hi := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hL12) (Nat.cast_nonneg _))
  have hr_hi_pos : 0 < r_hi := lt_of_lt_of_le hr_lo_pos hr_le
  have hS_rho_nn : 0 ≤ S_rho := Finset.sum_nonneg fun n _ => mul_nonneg (hα_nn n) (Nat.cast_nonneg _)
  have hE_nn : 0 ≤ E_sw := (norm_nonneg _).trans (hsw 0 (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
  have hpi := Real.pi_pos
  have hsum_α_le : (∑ w ∈ W, α w.norm.natAbs) ≤ (4 / (gPhi d : ℝ)) * S_rho + E_sw := by
    have h0 := hsw 0 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have hrew : (∑ w ∈ W, (α w.norm.natAbs : ℂ) * gAngleCharM 0 w) = ((∑ w ∈ W, α w.norm.natAbs : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun w hw => ?_
      have hw0 : w ≠ 0 := by
        intro h0; have := (mem_primaryPrimitiveSet_iff.1 (Finset.mem_filter.1 hw).1).1
        rw [h0] at this; simp at this; omega
      unfold gAngleCharM; rw [ite_eq_right hw0]; simp
    rw [hrew, ite_eq_left rfl, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h0
    linarith [(abs_le.1 h0).2]
  set a_out := binAngleLo X J j r_hi r_lo
  set b_out := binAngleHi X J j r_lo r_hi
  set a_in := binAngleLo X J j r_lo r_hi
  set b_in := binAngleHi X J j r_hi r_lo
  have hnorm_wz : ∀ w ∈ W, r_lo ≤ ‖gToC (w * z)‖ ∧ ‖gToC (w * z)‖ ≤ r_hi := fun w hw => by
    rcases (Finset.mem_filter.1 hw).2 with ⟨h1, h2, _⟩
    have hsq : ‖gToC (w * z)‖ ^ 2 = ((w.norm.natAbs : ℝ) * (m : ℝ)) := by
      rw [norm_gToC_sq, gnorm, Zsqrtd.norm_mul, Int.natAbs_mul, Nat.cast_mul]
    have hrt : ‖gToC (w * z)‖ = Real.sqrt ((w.norm.natAbs : ℝ) * (m : ℝ)) := by
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hrt]
    exact ⟨Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg _)),
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (Nat.cast_nonneg _))⟩
  obtain ⟨hlo_le, hlo_lip, hhi_le, hhi_lip⟩ := binAngle_mono_lipschitz (X := X) (J := J) (j := j) hr_lo_pos hr_le
  have hprof_lo : max 0 (b_in - a_in) * S_rho ≤
      ∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ) *
        max 0 (binAngleHi X J j (Real.sqrt ((n * m : ℕ) : ℝ)) (Real.sqrt ((n * m : ℕ) : ℝ)) -
          binAngleLo X J j (Real.sqrt ((n * m : ℕ) : ℝ)) (Real.sqrt ((n * m : ℕ) : ℝ))) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n hn => ?_
    rcases Finset.mem_Icc.1 hn with ⟨h1, h2⟩
    have hr1 : r_lo ≤ Real.sqrt ((n * m : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg _))
    have hr2 : Real.sqrt ((n * m : ℕ) : ℝ) ≤ r_hi := by
      rw [Nat.cast_mul]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (Nat.cast_nonneg _))
    obtain ⟨_, hlo2, hhi1, _⟩ := binAngle_mid_sandwich (X := X) (J := J) (j := j) hr_lo_pos hr1 hr2
    rw [mul_comm (max 0 (b_in - a_in))]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) (mul_nonneg (hα_nn n) (Nat.cast_nonneg _))
  have hprof_hi : (∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ) *
        max 0 (binAngleHi X J j (Real.sqrt ((n * m : ℕ) : ℝ)) (Real.sqrt ((n * m : ℕ) : ℝ)) -
          binAngleLo X J j (Real.sqrt ((n * m : ℕ) : ℝ)) (Real.sqrt ((n * m : ℕ) : ℝ)))) ≤
      max 0 (b_out - a_out) * S_rho := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n hn => ?_
    rcases Finset.mem_Icc.1 hn with ⟨h1, h2⟩
    have hr1 : r_lo ≤ Real.sqrt ((n * m : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg _))
    have hr2 : Real.sqrt ((n * m : ℕ) : ℝ) ≤ r_hi := by
      rw [Nat.cast_mul]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (Nat.cast_nonneg _))
    obtain ⟨hlo1, _, _, hhi2⟩ := binAngle_mid_sandwich (X := X) (J := J) (j := j) hr_lo_pos hr1 hr2
    rw [mul_comm (max 0 (b_out - a_out))]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) (mul_nonneg (hα_nn n) (Nat.cast_nonneg _))
  have hgap_max : max 0 (b_out - a_out) - max 0 (b_in - a_in) ≤ 6 * Real.sqrt (1 - r_lo / r_hi) := by
    have hnn : 0 ≤ 6 * Real.sqrt (1 - r_lo / r_hi) := by positivity
    have h1 : max 0 (b_out - a_out) ≤ max 0 (b_in - a_in) + 6 * Real.sqrt (1 - r_lo / r_hi) :=
      max_le (by linarith [le_max_left (0 : ℝ) (b_in - a_in)])
        (by linarith [le_max_right (0 : ℝ) (b_in - a_in)])
    linarith
  set S_ind := ∑ w ∈ W, if (2 * (boxK0Cut X : ℝ)) ≤ reProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
        reProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (2 * (boxK X : ℝ)) ∧
        (subLeft X J j : ℝ) ^ 2 < imProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
        imProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X J j : ℝ) ^ 2 then α w.norm.natAbs else 0
  set T_ker := Real.pi ^ 2 / ((K : ℝ) * δ_ang ^ 2)
  have hTker_nn : 0 ≤ T_ker := by positivity
  have hS_upper : S_ind ≤
      ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_out - a_out) + 2 * δ_ang) * S_rho +
      T_ker * ((4 / (gPhi d : ℝ)) * S_rho + E_sw) + 2 * (K : ℝ) * E_sw := by
    by_cases hab : a_out ≤ b_out
    · have ha0 : 0 ≤ a_out := (binAngle_bounds hr_hi_pos hr_lo_pos).1
      have hb_pi : b_out ≤ Real.pi / 2 := (binAngle_bounds hr_lo_pos hr_hi_pos).2.2.2
      have hfs := (fejerIntervalPoly_sandwich hK ha0 hab hb_pi hδ hδ_le).1
      have hpt : S_ind ≤ (∑ w ∈ W, α w.norm.natAbs *
            (fejerIntervalPoly K (a_out - δ_ang) (b_out + δ_ang) (Complex.arg (gToC (w * z)))).re) +
          T_ker * (∑ w ∈ W, α w.norm.natAbs) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun w hw => ?_
        obtain ⟨hr1, hr2⟩ := hnorm_wz w hw
        have hsand := (coarseBoxBin_angle_sandwich (X := X) (J := J) (j := j) hr_lo_pos hr1 hr2 hL0 hK0).1
        have harg := hfs (Complex.arg (gToC (w * z))) (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
        split_ifs with hin
        · rw [ite_eq_left (hsand hin)] at harg
          linarith [mul_le_mul_of_nonneg_left harg (hα_nn w.norm.natAbs)]
        · have h0 : (0 : ℝ) ≤ if a_out ≤ Complex.arg (gToC (w * z)) ∧ Complex.arg (gToC (w * z)) ≤ b_out then 1 else 0 := by
            split_ifs <;> norm_num
          linarith [mul_nonneg (hα_nn w.norm.natAbs) (show 0 ≤ (fejerIntervalPoly K (a_out - δ_ang) (b_out + δ_ang) (Complex.arg (gToC (w * z)))).re + T_ker by linarith)]
      have huv : |(b_out + δ_ang) - (a_out - δ_ang)| ≤ 2 * Real.pi := by
        rw [abs_of_nonneg (by linarith)]; linarith
      have hsw_up := (abs_le.1 (fejer_weighted_ap_sum_approx hK hM hz huv hsw)).2
      have hmax_eq : b_out + δ_ang - (a_out - δ_ang) = max 0 (b_out - a_out) + 2 * δ_ang := by
        rw [max_eq_right (sub_nonneg.2 hab)]; ring
      have hrew : ((b_out + δ_ang - (a_out - δ_ang)) / (2 * Real.pi)) * ((4 / (gPhi d : ℝ)) * S_rho) =
          ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_out - a_out) + 2 * δ_ang) * S_rho := by
        rw [hmax_eq]; ring
      linarith [mul_le_mul_of_nonneg_left hsum_α_le hTker_nn]
    · push Not at hab
      have hS0 : S_ind = 0 := Finset.sum_eq_zero fun w hw => ite_eq_right fun hin => by
        obtain ⟨hr1, hr2⟩ := hnorm_wz w hw
        linarith [(coarseBoxBin_angle_sandwich (X := X) (J := J) (j := j) hr_lo_pos hr1 hr2 hL0 hK0).1 hin]
      rw [hS0]
      have hnn1 : 0 ≤ ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_out - a_out) + 2 * δ_ang) * S_rho :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith [le_max_left (0 : ℝ) (b_out - a_out)])) hS_rho_nn
      linarith [show 0 ≤ T_ker * ((4 / (gPhi d : ℝ)) * S_rho + E_sw) by positivity,
        show 0 ≤ 2 * (K : ℝ) * E_sw by positivity]
  have hS_lower : ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_in - a_in) - 2 * δ_ang) * S_rho -
      T_ker * ((4 / (gPhi d : ℝ)) * S_rho + E_sw) - 2 * (K : ℝ) * E_sw ≤ S_ind := by
    by_cases hab : a_in + 2 * δ_ang < b_in
    · have ha_lt_b : a_in < b_in := by linarith
      have ha0 : 0 ≤ a_in := (binAngle_bounds hr_lo_pos hr_hi_pos).1
      have hb_pi : b_in ≤ Real.pi / 2 := (binAngle_bounds hr_hi_pos hr_lo_pos).2.2.2
      have hL2_lt : (subLeft X J j : ℝ) ^ 2 < r_lo := by
        by_contra hge; push Not at hge
        have ha_eq : Real.arcsin (min 1 (((subLeft X J j : ℝ) ^ 2) / r_lo)) = Real.pi / 2 := by
          rw [min_eq_left ((one_le_div hr_lo_pos).2 hge), Real.arcsin_one]
        have ha_ge : Real.pi / 2 ≤ a_in := by
          dsimp [a_in]; unfold binAngleLo; rw [← ha_eq]; exact le_max_left _ _
        linarith
      have hK2_lt : 2 * (boxK0Cut X : ℝ) < r_lo := by
        by_contra hge; push Not at hge
        have hb_eq : Real.arccos (min 1 ((2 * (boxK0Cut X : ℝ)) / r_lo)) = 0 := by
          rw [min_eq_left ((one_le_div hr_lo_pos).2 hge), Real.arccos_one]
        have hb_le0 : b_in ≤ 0 := by
          dsimp [b_in]; unfold binAngleHi; rw [← hb_eq]; exact min_le_right _ _
        linarith
      have hfs := (fejerIntervalPoly_sandwich hK ha0 ha_lt_b.le hb_pi hδ hδ_le).2 (by linarith)
      have hpt : (∑ w ∈ W, α w.norm.natAbs *
            (fejerIntervalPoly K (a_in + δ_ang) (b_in - δ_ang) (Complex.arg (gToC (w * z)))).re) -
          T_ker * (∑ w ∈ W, α w.norm.natAbs) ≤ S_ind := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun w hw => ?_
        obtain ⟨hr1, hr2⟩ := hnorm_wz w hw
        have hsand := (coarseBoxBin_angle_sandwich (X := X) (J := J) (j := j) hr_lo_pos hr1 hr2 hL0 hK0).2
        set θ := Complex.arg (gToC (w * z))
        by_cases hgt : a_in < θ ∧ θ ≤ b_in
        · rw [ite_eq_left (hsand ⟨hgt.1, hgt.2, hL2_lt, hK2_lt⟩)]
          have harg := hfs θ (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
          rw [ite_eq_left ⟨hgt.1.le, hgt.2⟩] at harg
          linarith [mul_le_mul_of_nonneg_left harg (hα_nn w.norm.natAbs)]
        · have hle_ker : (fejerIntervalPoly K (a_in + δ_ang) (b_in - δ_ang) θ).re ≤ T_ker := by
            by_cases heq : θ = a_in
            · rw [fejerIntervalPoly_eq_integral hK, Complex.ofReal_re]
              have hbd : ∀ t ∈ Set.Icc (a_in + δ_ang) (b_in - δ_ang), fejerKernel2Pi K (θ - t) ≤ T_ker := fun t ht => by
                refine fejerKernel2Pi_le_of_dist hK hδ (by linarith) fun n => ?_
                have hsub_hi : θ - t ≤ -δ_ang := by linarith [ht.1]
                have hsub_lo : -(Real.pi / 2) ≤ θ - t := by linarith [ht.2]
                by_cases hn0 : n = 0
                · subst hn0; simp; rw [abs_of_neg (by linarith)]; linarith
                · by_cases hpos : 1 ≤ n
                  · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
                    have hng : θ - t - 2 * Real.pi * (n : ℝ) < 0 := by nlinarith [hpi, hsub_hi, hnr, hδ]
                    rw [abs_of_neg hng]; nlinarith [hpi, hsub_hi, hnr, hδ]
                  · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
                    have hnn : 0 ≤ θ - t - 2 * Real.pi * (n : ℝ) := by nlinarith [hpi, hsub_lo, hnr]
                    rw [abs_of_nonneg hnn]; nlinarith [hpi, hsub_lo, hnr, hδ_le]
              have hint : ∫ t in (a_in + δ_ang)..(b_in - δ_ang), fejerKernel2Pi K (θ - t) ≤
                  ∫ _t in (a_in + δ_ang)..(b_in - δ_ang), T_ker := by
                refine intervalIntegral.integral_mono_on (by linarith) ?_ intervalIntegrable_const hbd
                exact (show Continuous (fun t : ℝ => fejerKernel2Pi K (θ - t)) by unfold fejerKernel2Pi; fun_prop).intervalIntegrable (μ := MeasureTheory.volume) _ _
              rw [intervalIntegral.integral_const, smul_eq_mul] at hint
              calc (1 / (2 * Real.pi)) * ∫ t in (a_in + δ_ang)..(b_in - δ_ang), fejerKernel2Pi K (θ - t)
                  ≤ (1 / (2 * Real.pi)) * (((b_in - δ_ang) - (a_in + δ_ang)) * T_ker) :=
                    mul_le_mul_of_nonneg_left hint (by positivity)
                _ ≤ (1 / (2 * Real.pi)) * ((2 * Real.pi) * T_ker) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hTker_nn) (by positivity)
                _ = T_ker := by field_simp [hpi.ne']
            · have hnot : ¬ (a_in ≤ θ ∧ θ ≤ b_in) := fun h => hgt ⟨lt_of_le_of_ne h.1 (Ne.symm heq), h.2⟩
              have harg := hfs θ (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
              rw [ite_eq_right hnot] at harg; linarith
          have h0 : (0 : ℝ) ≤ if (2 * (boxK0Cut X : ℝ)) ≤ reProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
              reProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (2 * (boxK X : ℝ)) ∧
              (subLeft X J j : ℝ) ^ 2 < imProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
              imProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X J j : ℝ) ^ 2 then α w.norm.natAbs else 0 := by
            split_ifs; exact hα_nn _; exact le_rfl
          linarith [mul_le_mul_of_nonneg_left hle_ker (hα_nn w.norm.natAbs)]
      have huv : |(b_in - δ_ang) - (a_in + δ_ang)| ≤ 2 * Real.pi := by
        rw [abs_of_nonneg (by linarith)]; linarith
      have hsw_lo := (abs_le.1 (fejer_weighted_ap_sum_approx hK hM hz huv hsw)).1
      have hmax_eq : b_in - δ_ang - (a_in + δ_ang) = max 0 (b_in - a_in) - 2 * δ_ang := by
        rw [max_eq_right (sub_nonneg.2 ha_lt_b.le)]; ring
      have hrew : ((b_in - δ_ang - (a_in + δ_ang)) / (2 * Real.pi)) * ((4 / (gPhi d : ℝ)) * S_rho) =
          ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_in - a_in) - 2 * δ_ang) * S_rho := by
        rw [hmax_eq]; ring
      linarith [mul_le_mul_of_nonneg_left hsum_α_le hTker_nn]
    · push Not at hab
      have hS_nn : 0 ≤ S_ind := Finset.sum_nonneg fun w _ => by split_ifs; exact hα_nn _; exact le_rfl
      have hnp : max 0 (b_in - a_in) - 2 * δ_ang ≤ 0 := by linarith [max_le (by linarith : (0 : ℝ) ≤ 2 * δ_ang) (by linarith : b_in - a_in ≤ 2 * δ_ang)]
      have h1 : ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_in - a_in) - 2 * δ_ang) * S_rho ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnp) hS_rho_nn
      linarith [show 0 ≤ T_ker * ((4 / (gPhi d : ℝ)) * S_rho + E_sw) by positivity,
        show 0 ≤ 2 * (K : ℝ) * E_sw by positivity]
  rw [abs_le]
  have h4p_nn : 0 ≤ (4 / (gPhi d : ℝ)) / (2 * Real.pi) := by positivity
  have hmain_lo := mul_le_mul_of_nonneg_left hprof_lo h4p_nn
  have hmain_hi := mul_le_mul_of_nonneg_left hprof_hi h4p_nn
  have hgap_mul : ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_out - a_out) - max 0 (b_in - a_in)) * S_rho ≤
      (4 / (gPhi d : ℝ)) * S_rho * (6 * Real.sqrt (1 - r_lo / r_hi) / (2 * Real.pi)) := by
    rw [show ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_out - a_out) - max 0 (b_in - a_in)) * S_rho =
        ((4 / (gPhi d : ℝ)) * S_rho / (2 * Real.pi)) * (max 0 (b_out - a_out) - max 0 (b_in - a_in)) by ring,
      show (4 / (gPhi d : ℝ)) * S_rho * (6 * Real.sqrt (1 - r_lo / r_hi) / (2 * Real.pi)) =
        ((4 / (gPhi d : ℝ)) * S_rho / (2 * Real.pi)) * (6 * Real.sqrt (1 - r_lo / r_hi)) by ring]
    exact mul_le_mul_of_nonneg_left hgap_max (by positivity)
  have hrew_rhs : (4 / (gPhi d : ℝ)) * S_rho *
        ((6 * Real.sqrt (1 - r_lo / r_hi) + 2 * δ_ang) / (2 * Real.pi) + T_ker) +
        (2 * (K : ℝ) + T_ker) * E_sw =
      (4 / (gPhi d : ℝ)) * S_rho * (6 * Real.sqrt (1 - r_lo / r_hi) / (2 * Real.pi)) +
      ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (2 * δ_ang) * S_rho +
      T_ker * ((4 / (gPhi d : ℝ)) * S_rho + E_sw) + 2 * (K : ℝ) * E_sw := by ring
  have hrew_up : ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_out - a_out) + 2 * δ_ang) * S_rho -
      ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_in - a_in) * S_rho) =
      ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_out - a_out) - max 0 (b_in - a_in)) * S_rho +
      ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (2 * δ_ang) * S_rho := by ring
  have hrew_lo : ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_out - a_out) * S_rho) -
      ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_in - a_in) - 2 * δ_ang) * S_rho =
      ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_out - a_out) - max 0 (b_in - a_in)) * S_rho +
      ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (2 * δ_ang) * S_rho := by ring
  constructor <;> linarith only [hS_upper, hS_lower, hmain_lo, hmain_hi, hgap_mul, hrew_rhs, hrew_up, hrew_lo]

private lemma gModMk_natCast_eq_iff_coords {N : ℕ} (_hN : 1 ≤ N) (w a : GaussianInt) :
    gModMk ((N : ℕ) : GaussianInt) w = gModMk ((N : ℕ) : GaussianInt) a ↔
      ((N : ℤ) ∣ (w.re - a.re) ∧ (N : ℤ) ∣ (w.im - a.im)) := by
  rw [gModMk_eq_iff, natCast_dvd_gaussian_iff]; rfl

private lemma psiMod_congr_mod_8g {g : ℕ} (hg : 1 ≤ g) {w a z : GaussianInt}
    (hmod : gModMk ((8 * g : ℕ) : GaussianInt) w = gModMk ((8 * g : ℕ) : GaussianInt) a) :
    psiMod g w z = psiMod g a z ∧ (((w * z).im : ZMod 8) = ((a * z).im : ZMod 8)) := by
  obtain ⟨hre, him⟩ := (gModMk_natCast_eq_iff_coords (by omega) w a).1 hmod
  have him_diff : ((8 * g : ℕ) : ℤ) ∣ ((w * z).im - (a * z).im) := by
    rw [show (w * z).im - (a * z).im = (w.re - a.re) * z.im + (w.im - a.im) * z.re by rw [gmul_im, gmul_im]; ring]
    exact dvd_add (dvd_mul_of_dvd_left hre _) (dvd_mul_of_dvd_left him _)
  constructor
  · unfold psiMod; refine Finset.prod_congr rfl fun p hp => ?_
    have hpd : (p : ℤ) ∣ ((w * z).im - (a * z).im) :=
      dvd_trans (by exact_mod_cast dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) 8) him_diff
    have hiff : (p : ℤ) ∣ (w * z).im ↔ (p : ℤ) ∣ (a * z).im := ⟨fun h => by
        rw [show (a * z).im = (w * z).im - ((w * z).im - (a * z).im) by ring]; exact dvd_sub h hpd,
      fun h => by rw [show (w * z).im = (a * z).im + ((w * z).im - (a * z).im) by ring]; exact dvd_add h hpd⟩
    by_cases h : (p : ℤ) ∣ (a * z).im
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h1 => h (hiff.1 h1)), ite_eq_right h]
  · have h8d : (8 : ℤ) ∣ ((w * z).im - (a * z).im) :=
      dvd_trans (by exact_mod_cast dvd_mul_right 8 g) him_diff
    have hz0 : (((w * z).im - (a * z).im : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).2 h8d
    rw [Int.cast_sub, sub_eq_zero] at hz0; exact hz0

private lemma existsUnique_xy_mod_8g {g : ℕ} (hg : 1 ≤ g) {w z : GaussianInt}
    (hprim : Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary w)
    (hcop : Nat.Coprime w.norm.natAbs (8 * g)) (h8 : ((w * z).im : ZMod 8) = 1) :
    ∃! xy : ℕ × ℕ,
      xy ∈ (Finset.range (8 * g) ×ˢ Finset.range (8 * g)).filter (fun xy =>
        Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) (8 * g) ∧
        Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ ∧
        ((⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ * z).im : ZMod 8) = 1) ∧
      gModMk ((8 * g : ℕ) : GaussianInt) w = gModMk ((8 * g : ℕ) : GaussianInt) ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ := by
  have h8g_pos : (0 : ℤ) < ((8 * g : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < 8 * g)
  set rx := (Int.emod w.re ((8 * g : ℕ) : ℤ)).toNat
  set ry := (Int.emod w.im ((8 * g : ℕ) : ℤ)).toNat
  have hrx_eq : (rx : ℤ) = Int.emod w.re ((8 * g : ℕ) : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ h8g_pos.ne')
  have hry_eq : (ry : ℤ) = Int.emod w.im ((8 * g : ℕ) : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ h8g_pos.ne')
  have hrx_lt : rx < 8 * g := (Int.toNat_lt (Int.emod_nonneg _ h8g_pos.ne')).2 (Int.emod_lt_of_pos _ h8g_pos)
  have hry_lt : ry < 8 * g := (Int.toNat_lt (Int.emod_nonneg _ h8g_pos.ne')).2 (Int.emod_lt_of_pos _ h8g_pos)
  have hmod : gModMk ((8 * g : ℕ) : GaussianInt) w = gModMk ((8 * g : ℕ) : GaussianInt) ⟨(rx : ℤ), (ry : ℤ)⟩ := by
    rw [gModMk_natCast_eq_iff_coords (by omega)]
    have h1 := Int.mul_ediv_add_emod w.re ((8 * g : ℕ) : ℤ)
    have h2 := Int.mul_ediv_add_emod w.im ((8 * g : ℕ) : ℤ)
    exact ⟨⟨w.re / ((8 * g : ℕ) : ℤ), by rw [hrx_eq]; exact eq_sub_of_add_eq h1 |>.symm⟩,
      ⟨w.im / ((8 * g : ℕ) : ℤ), by rw [hry_eq]; exact eq_sub_of_add_eq h2 |>.symm⟩⟩
  have h4dvd : (⟨4, 0⟩ : GaussianInt) ∣ ((8 * g : ℕ) : GaussianInt) :=
    ⟨((2 * g : ℕ) : GaussianInt), by apply Zsqrtd.ext <;> simp; ring⟩
  have hprim_r := isPrimary_of_gModMk_eq h4dvd hprim hmod.symm
  have h8_r : ((⟨(rx : ℤ), (ry : ℤ)⟩ * z).im : ZMod 8) = 1 := ((psiMod_congr_mod_8g hg hmod).2).symm.trans h8
  have hcop_r : Nat.Coprime (rx ^ 2 + ry ^ 2) (8 * g) := by
    have hnorm_eq : (⟨(rx : ℤ), (ry : ℤ)⟩ : GaussianInt).norm.natAbs = rx ^ 2 + ry ^ 2 := by
      rw [gnorm_eq]; exact_mod_cast Int.natAbs_natCast (rx ^ 2 + ry ^ 2)
    rw [← hnorm_eq, ← isCoprime_natCast_iff (by omega : 1 ≤ 8 * g)]
    rcases (isCoprime_natCast_iff (by omega) w).2 hcop with ⟨u, v, huv⟩
    rcases gModMk_eq_iff.1 hmod with ⟨q, hq⟩
    refine ⟨u, v + u * q, ?_⟩; linear_combination huv - u * (by linear_combination hq : w = ⟨(rx : ℤ), (ry : ℤ)⟩ + ((8 * g : ℕ) : GaussianInt) * q)
  refine ⟨(rx, ry), ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hrx_lt, Finset.mem_range.2 hry_lt⟩,
    hcop_r, hprim_r, h8_r⟩, hmod⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hmem, hmod2⟩
  rcases Finset.mem_product.1 (Finset.mem_filter.1 hmem).1 with ⟨hx, hy⟩
  have hxlt : x < 8 * g := Finset.mem_range.1 hx
  have hylt : y < 8 * g := Finset.mem_range.1 hy
  obtain ⟨hd1, hd2⟩ := (gModMk_natCast_eq_iff_coords (by omega) ⟨(rx : ℤ), (ry : ℤ)⟩ ⟨(x : ℤ), (y : ℤ)⟩).1 (hmod.symm.trans hmod2)
  have huniq : ∀ a b : ℕ, a < 8 * g → b < 8 * g → ((8 * g : ℕ) : ℤ) ∣ ((a : ℤ) - (b : ℤ)) → b = a := fun a b ha hb ⟨q, hq⟩ => by
    have hq0 : q = 0 := by
      by_contra hne
      have h1 : ((8 * g : ℕ) : ℤ) ≤ |(a : ℤ) - (b : ℤ)| := by
        rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        nlinarith [Int.one_le_abs hne, Nat.cast_nonneg (α := ℤ) (8 * g)]
      have h2 : |(a : ℤ) - (b : ℤ)| < ((8 * g : ℕ) : ℤ) := by rw [abs_lt]; constructor <;> omega
      omega
    rw [hq0, mul_zero] at hq; omega
  exact Prod.ext (huniq rx x hrx_lt hxlt hd1) (huniq ry y hry_lt hylt hd2)

private lemma sum_rhoCM_Icc_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Icc M (2 * M), (rhoCM d : ℝ) ≤ 14000 * (M : ℝ) := by
  have h1 : ∑ d ∈ Finset.Icc M (2 * M), (rhoCM d : ℝ) ≤ ∑ d ∈ Finset.Icc 1 (2 * M), (rhoCM d : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => Finset.mem_Icc.2 ⟨hM.trans (Finset.mem_Icc.1 hn).1, (Finset.mem_Icc.1 hn).2⟩)
      fun _ _ _ => Nat.cast_nonneg _
  have ha := (abs_le.1 (sum_rhoCM_asymptotic (Y := 2 * M) (by omega))).2
  have hC2 := C2Const_bounds.2
  have h34 : ((2 * M : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤ ((2 * M : ℕ) : ℝ) := by
    conv_rhs => rw [← Real.rpow_one ((2 * M : ℕ) : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * M)) (by norm_num)
  have hcast : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
  rw [hcast] at ha h34; nlinarith [Nat.cast_nonneg (α := ℝ) M]

private lemma fixedZ_coarse_decomp {X z₀ J M G₀ N_rad : ℕ} {α : ℕ → ℝ} {z : GaussianInt}
    (hNrad1 : 1 ≤ N_rad) (hNrad_le_M : N_rad ≤ M)
    (hz_re : (2 : ℤ) ∣ z.re) (hz_im : ¬ (2 : ℤ) ∣ z.im)
    (hcop_z : ∀ g ∈ oddSqfUpTo G₀, Nat.Coprime g z.norm.natAbs)
    (hcop_α : ∀ g ∈ oddSqfUpTo G₀, ∀ d : ℕ, α d ≠ 0 → M ≤ d ∧ d ≤ 2 * M ∧ Nat.Coprime d (8 * g)) :
    let U8g : ℕ → Finset (ℕ × ℕ) := fun g =>
      (Finset.range (8 * g) ×ˢ Finset.range (8 * g)).filter (fun xy =>
        Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) (8 * g) ∧
        Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ ∧
        ((⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ * z).im : ZMod 8) = 1)
    let F_ind : ℕ → ℕ → ℕ → ℕ × ℕ → ℝ := fun g j s xy =>
      ∑ w ∈ (primaryPrimitiveSet M).filter (fun w =>
        radL M N_rad s ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ radR M N_rad s ∧
        gModMk ((8 * g : ℕ) : GaussianInt) w = gModMk ((8 * g : ℕ) : GaussianInt) ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩),
        if (2 * (boxK0Cut X : ℝ)) ≤ reProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
            reProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (2 * (boxK X : ℝ)) ∧
            (subLeft X J j : ℝ) ^ 2 < imProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
            imProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X J j : ℝ) ^ 2 then α w.norm.natAbs else 0
    let F_main : ℕ → ℕ → ℕ → ℝ := fun g j s =>
      ((4 / (gPhi ((8 * g : ℕ) : GaussianInt) : ℝ)) / (2 * Real.pi)) *
        ∑ d ∈ Finset.Icc (radL M N_rad s) (radR M N_rad s), α d * (rhoCM d : ℝ) *
          max 0 (binAngleHi X J j (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)) (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)) -
            binAngleLo X J j (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)) (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)))
    dispModelCoarse X z₀ J M G₀ α z -
      (((1 / Real.pi) * ∑ g ∈ oddSqfUpTo G₀, psiAvg g / (Nat.totient g : ℝ)) *
        ∑ d ∈ Finset.Icc M (2 * M), α d * (rhoCM d : ℝ) * coarseAngleProfile X z₀ J (d * z.norm.natAbs)) =
    8 * ∑ g ∈ oddSqfUpTo G₀, (1 / (Nat.totient g : ℝ)) *
      ∑ j ∈ Finset.range J, (allPrimesProd z₀ / ((subLeft X J j : ℝ) + (subRight X J j : ℝ))) *
        ∑ s ∈ Finset.range N_rad, ∑ xy ∈ U8g g,
          psiMod g ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z * (F_ind g j s xy - F_main g j s) := by
  intro U8g F_ind F_main
  let inBin : ℕ → GaussianInt → Prop := fun j w =>
    (2 * (boxK0Cut X : ℝ)) ≤ reProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
    reProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (2 * (boxK X : ℝ)) ∧
    (subLeft X J j : ℝ) ^ 2 < imProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
    imProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X J j : ℝ) ^ 2
  have hLHS : dispModelCoarse X z₀ J M G₀ α z =
      8 * ∑ g ∈ oddSqfUpTo G₀, (1 / (Nat.totient g : ℝ)) *
        ∑ j ∈ Finset.range J, (allPrimesProd z₀ / ((subLeft X J j : ℝ) + (subRight X J j : ℝ))) *
          ∑ s ∈ Finset.range N_rad, ∑ xy ∈ U8g g, psiMod g ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z * F_ind g j s xy := by
    unfold dispModelCoarse; rw [ite_eq_left ⟨hz_re, hz_im⟩]; congr 1
    have hinner : ∀ g ∈ oddSqfUpTo G₀, ∀ j ∈ Finset.range J,
        (∑ w ∈ primaryPrimitiveSet M,
          if ((w * z).im : ZMod 8) = 1 ∧ inBin j w then α w.norm.natAbs * psiMod g w z else 0) =
        ∑ s ∈ Finset.range N_rad, ∑ xy ∈ U8g g, psiMod g ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z * F_ind g j s xy := fun g hg j _ => by
      have hg1 : 1 ≤ g := (Finset.mem_Icc.1 (Finset.mem_filter.1 hg).1).1
      have hpart_w : ∀ w ∈ primaryPrimitiveSet M,
          (if ((w * z).im : ZMod 8) = 1 ∧ inBin j w then α w.norm.natAbs * psiMod g w z else 0) =
          ∑ s ∈ Finset.range N_rad, ∑ xy ∈ U8g g,
            if radL M N_rad s ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ radR M N_rad s ∧
               gModMk ((8 * g : ℕ) : GaussianInt) w = gModMk ((8 * g : ℕ) : GaussianInt) ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ then
              psiMod g ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z * (if inBin j w then α w.norm.natAbs else 0)
            else 0 := fun w hw => by
        by_cases hα0 : α w.norm.natAbs = 0
        · simp [hα0]
        · obtain ⟨hlo, hhi, hcop8g⟩ := hcop_α g hg w.norm.natAbs hα0
          by_cases h8 : ((w * z).im : ZMod 8) = 1
          · obtain ⟨s₀, ⟨hs₀_r, hs₀_lo, hs₀_hi⟩, hs_uniq⟩ : ∃! s ∈ Finset.range N_rad,
                radL M N_rad s ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ radR M N_rad s := by
              have hmem : w.norm.natAbs ∈ (Finset.range N_rad).biUnion (fun s => Finset.Icc (radL M N_rad s) (radR M N_rad s)) := by
                rw [← rad_partition_Icc hNrad1 hNrad_le_M]; exact Finset.mem_Icc.2 ⟨hlo, hhi⟩
              rcases Finset.mem_biUnion.1 hmem with ⟨s₀, hs₀, hI0⟩
              refine ⟨s₀, ⟨hs₀, Finset.mem_Icc.1 hI0⟩, fun s ⟨hs, hI⟩ => ?_⟩
              by_contra hne
              exact Finset.disjoint_left.1 (rad_pairwiseDisjoint hNrad1 hNrad_le_M hs hs₀ hne) (Finset.mem_Icc.2 hI) hI0
            obtain ⟨xy₀, ⟨hxy₀, hmod₀⟩, hxy_uniq⟩ :=
              existsUnique_xy_mod_8g hg1 (mem_primaryPrimitiveSet_iff.1 hw).2.2.1 hcop8g h8
            rw [Finset.sum_eq_single s₀]
            · rw [Finset.sum_eq_single xy₀]
              · conv_rhs => rw [ite_eq_left ⟨hs₀_lo, hs₀_hi, hmod₀⟩]
                rw [(psiMod_congr_mod_8g hg1 hmod₀).1]
                by_cases hB : inBin j w
                · rw [ite_eq_left ⟨h8, hB⟩, ite_eq_left hB]; ring
                · rw [ite_eq_right (fun h => hB h.2), ite_eq_right hB, mul_zero]
              · intro xy hxy hne; exact ite_eq_right (fun h => hne (hxy_uniq xy ⟨hxy, h.2.2⟩))
              · intro hnot; exact absurd hxy₀ hnot
            · intro s hs hne
              exact Finset.sum_eq_zero fun xy _ => ite_eq_right (fun h => hne (hs_uniq s ⟨hs, h.1, h.2.1⟩))
            · intro hnot; exact absurd hs₀_r hnot
          · rw [ite_eq_right (fun h => h8 h.1)]
            symm; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun xy hxy => ite_eq_right fun h => ?_
            exact h8 ((psiMod_congr_mod_8g hg1 h.2.2).2.trans (Finset.mem_filter.1 hxy).2.2.2)
      rw [Finset.sum_congr rfl hpart_w, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun xy _ => ?_
      rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hstep1 : (∑ w ∈ primaryPrimitiveSet M,
        if ((w * z).im : ZMod 8) = 1 then
          α w.norm.natAbs * coarseBoxDensity X z₀ J w ((z.re : ℝ), (z.im : ℝ)) *
            ∑ g ∈ oddSqfUpTo G₀, psiMod g w z / (Nat.totient g : ℝ)
        else 0) =
      ∑ g ∈ oddSqfUpTo G₀, (1 / (Nat.totient g : ℝ)) *
        ∑ j ∈ Finset.range J, (allPrimesProd z₀ / ((subLeft X J j : ℝ) + (subRight X J j : ℝ))) *
          ∑ w ∈ primaryPrimitiveSet M,
            if ((w * z).im : ZMod 8) = 1 ∧ inBin j w then α w.norm.natAbs * psiMod g w z else 0 := by
      have hexp : ∀ w ∈ primaryPrimitiveSet M,
          (if ((w * z).im : ZMod 8) = 1 then
            α w.norm.natAbs * coarseBoxDensity X z₀ J w ((z.re : ℝ), (z.im : ℝ)) *
              ∑ g ∈ oddSqfUpTo G₀, psiMod g w z / (Nat.totient g : ℝ)
          else 0) =
          ∑ g ∈ oddSqfUpTo G₀, (1 / (Nat.totient g : ℝ)) *
            ∑ j ∈ Finset.range J, (allPrimesProd z₀ / ((subLeft X J j : ℝ) + (subRight X J j : ℝ))) *
              (if ((w * z).im : ZMod 8) = 1 ∧ inBin j w then α w.norm.natAbs * psiMod g w z else 0) := fun w _ => by
        unfold coarseBoxDensity
        by_cases h8 : ((w * z).im : ZMod 8) = 1
        · rw [ite_eq_left h8]
          by_cases hre : 2 * (boxK0Cut X : ℝ) ≤ reProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
              reProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ)
          · rw [ite_eq_left hre, Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases him : (subLeft X J j : ℝ) ^ 2 < imProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
                imProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X J j : ℝ) ^ 2
            · rw [ite_eq_left him, ite_eq_left ⟨h8, hre.1, hre.2, him.1, him.2⟩]; ring
            · rw [ite_eq_right him, ite_eq_right (fun h => him ⟨h.2.2.2.1, h.2.2.2.2⟩)]; ring
          · rw [ite_eq_right hre, mul_zero, zero_mul]
            symm; refine Finset.sum_eq_zero fun _ _ => by
              rw [Finset.sum_eq_zero (fun j _ => by rw [ite_eq_right (fun h => hre ⟨h.2.1, h.2.2.1⟩), mul_zero]), mul_zero]
        · rw [ite_eq_right h8]; symm; refine Finset.sum_eq_zero fun _ _ => by
            rw [Finset.sum_eq_zero (fun j _ => by rw [ite_eq_right (fun h => h8 h.1), mul_zero]), mul_zero]
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
    rw [hstep1]
    refine Finset.sum_congr rfl fun g hg => ?_
    congr 1; refine Finset.sum_congr rfl fun j hj => ?_
    congr 1; exact hinner g hg j hj
  have hRHS : (((1 / Real.pi) * ∑ g ∈ oddSqfUpTo G₀, psiAvg g / (Nat.totient g : ℝ)) *
        ∑ d ∈ Finset.Icc M (2 * M), α d * (rhoCM d : ℝ) * coarseAngleProfile X z₀ J (d * z.norm.natAbs)) =
      8 * ∑ g ∈ oddSqfUpTo G₀, (1 / (Nat.totient g : ℝ)) *
        ∑ j ∈ Finset.range J, (allPrimesProd z₀ / ((subLeft X J j : ℝ) + (subRight X J j : ℝ))) *
          ∑ s ∈ Finset.range N_rad, ∑ xy ∈ U8g g, psiMod g ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z * F_main g j s := by
    have hprof : (∑ d ∈ Finset.Icc M (2 * M), α d * (rhoCM d : ℝ) * coarseAngleProfile X z₀ J (d * z.norm.natAbs)) =
        ∑ j ∈ Finset.range J, (allPrimesProd z₀ / ((subLeft X J j : ℝ) + (subRight X J j : ℝ))) *
          ∑ s ∈ Finset.range N_rad, ∑ d ∈ Finset.Icc (radL M N_rad s) (radR M N_rad s),
            α d * (rhoCM d : ℝ) *
              max 0 (binAngleHi X J j (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)) (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)) -
                binAngleLo X J j (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)) (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ))) := by
      unfold coarseAngleProfile; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [rad_partition_Icc hNrad1 hNrad_le_M, Finset.sum_biUnion (rad_pairwiseDisjoint hNrad1 hNrad_le_M)]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun d _ => by ring
    rw [hprof]
    have hL : ((1 / Real.pi) * ∑ g ∈ oddSqfUpTo G₀, psiAvg g / (Nat.totient g : ℝ)) *
        (∑ j ∈ Finset.range J, (allPrimesProd z₀ / ((subLeft X J j : ℝ) + (subRight X J j : ℝ))) *
          ∑ s ∈ Finset.range N_rad, ∑ d ∈ Finset.Icc (radL M N_rad s) (radR M N_rad s),
            α d * (rhoCM d : ℝ) *
              max 0 (binAngleHi X J j (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)) (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)) -
                binAngleLo X J j (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)) (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)))) =
        ∑ g ∈ oddSqfUpTo G₀, ((1 / Real.pi) * (psiAvg g / (Nat.totient g : ℝ))) *
          (∑ j ∈ Finset.range J, (allPrimesProd z₀ / ((subLeft X J j : ℝ) + (subRight X J j : ℝ))) *
            ∑ s ∈ Finset.range N_rad, ∑ d ∈ Finset.Icc (radL M N_rad s) (radR M N_rad s),
              α d * (rhoCM d : ℝ) *
                max 0 (binAngleHi X J j (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)) (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)) -
                  binAngleLo X J j (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)) (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)))) := by
      rw [← Finset.sum_mul]; congr 1; rw [Finset.mul_sum]
    rw [hL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rcases Finset.mem_filter.1 hg with ⟨hgI, hg_odd, hg_sqf⟩
    have hpsi_sum := sum_psiMod_units_mod_8g (Finset.mem_Icc.1 hgI).1 hg_odd hg_sqf hz_re hz_im (hcop_z g hg)
    have hpsi_mul : (∑ xy ∈ U8g g, psiMod g ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z) *
        ((4 / (gPhi ((8 * g : ℕ) : GaussianInt) : ℝ)) / (2 * Real.pi)) = (1 / (8 * Real.pi)) * psiAvg g := by
      rw [show (∑ xy ∈ U8g g, psiMod g ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z) *
          ((4 / (gPhi ((8 * g : ℕ) : GaussianInt) : ℝ)) / (2 * Real.pi)) =
          ((∑ xy ∈ U8g g, psiMod g ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z) / (gPhi ((8 * g : ℕ) : GaussianInt) : ℝ)) * (2 / Real.pi) by ring,
        hpsi_sum]; ring
    have hg_rhs : (∑ j ∈ Finset.range J, (allPrimesProd z₀ / ((subLeft X J j : ℝ) + (subRight X J j : ℝ))) *
          ∑ s ∈ Finset.range N_rad, ∑ xy ∈ U8g g, psiMod g ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z * F_main g j s) =
        ((1 / (8 * Real.pi)) * psiAvg g) *
          ∑ j ∈ Finset.range J, (allPrimesProd z₀ / ((subLeft X J j : ℝ) + (subRight X J j : ℝ))) *
            ∑ s ∈ Finset.range N_rad, ∑ d ∈ Finset.Icc (radL M N_rad s) (radR M N_rad s),
              α d * (rhoCM d : ℝ) *
                max 0 (binAngleHi X J j (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)) (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)) -
                  binAngleLo X J j (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)) (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, mul_comm ((1 / (8 * Real.pi)) * psiAvg g), mul_assoc]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [← hpsi_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun xy _ => by dsimp [F_main]; ring
    rw [hg_rhs]; ring
  rw [hLHS, hRHS, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun xy _ => by ring

set_option maxHeartbeats 800000 in
theorem fixedZ_coarse_sw_approx :
    ∀ δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 1000 →
      ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
        let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
        let G₀ := Nat.floor ((Real.log (X : ℝ)) ^ 28)
        let J := Nat.floor ((Real.log (X : ℝ)) ^ 118)
        ∀ (M : ℕ) (α : ℕ → ℝ),
          Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4 + δ)) ≤ M →
          M ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ)) →
          TypeIIAlphaSpec X M α →
          ∀ z ∈ zBox X M, (2 : ℤ) ∣ z.re → ¬ (2 : ℤ) ∣ z.im →
            (∀ g ∈ oddSqfUpTo G₀, Nat.Coprime g z.norm.natAbs) →
            |dispModelCoarse X z₀ J M G₀ α z -
              (((1 / Real.pi) * ∑ g ∈ oddSqfUpTo G₀, psiAvg g / (Nat.totient g : ℝ)) *
                ∑ d ∈ Finset.Icc M (2 * M), α d * (rhoCM d : ℝ) *
                  coarseAngleProfile X z₀ J (d * z.norm.natAbs))| ≤
              (M : ℝ) / ((boxP1 X : ℝ) * (Real.log (X : ℝ)) ^ 8) := by
  intro δ hδ hδ_le
  obtain ⟨X_sw, C_sw, hXsw100, hCsw_pos, hSW⟩ :=
    typeIIAlphaSpec_ap_angle_sw (A := 1300) (B := 580) (by norm_num) (by norm_num)
  obtain ⟨X_l1, hXl1⟩ := Filter.eventually_atTop.1
    (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (a := (400 : ℝ)) (s := (1 : ℝ) / 16) (by norm_num))
  obtain ⟨X_l2, hXl2⟩ := Filter.eventually_atTop.1
    (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (a := (40 : ℝ)) (s := (1 : ℝ) / 400) (by norm_num))
  let C_log : ℝ := max 10000 (100000000 * C_sw + 100000000)
  let X₀ := max (max X_sw (Nat.ceil (Real.exp C_log))) (max (Nat.ceil X_l1) (Nat.ceil X_l2))
  refine ⟨X₀, hXsw100.trans ((le_max_left _ _).trans (le_max_left _ _)), fun X hX => ?_⟩
  dsimp only
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set G₀ := Nat.floor ((Real.log (X : ℝ)) ^ 28)
  set J := Nat.floor ((Real.log (X : ℝ)) ^ 118)
  have hXsw_le : X_sw ≤ X := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hX
  have hX100 : 100000 ≤ X := hXsw100.trans hXsw_le
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog_C : C_log ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp C_log ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) (le_max_left _ _)).trans hX)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hlog_ge : (10000 : ℝ) ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hlog_C
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlog_ge]
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith only [hlog_ge]
  have hXl1' : (Real.log (X : ℝ)) ^ (400 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 16) :=
    hXl1 (X : ℝ) ((Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_left _ _) (le_max_right _ _)).trans hX))
  have hXl2' : (Real.log (X : ℝ)) ^ (40 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 400) :=
    hXl2 (X : ℝ) ((Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _)).trans hX))
  set Lr := Real.log (X : ℝ)
  set N_rad := Nat.floor (Lr ^ (380 : ℝ))
  set K_F := Nat.floor (Lr ^ (560 : ℝ))
  set δ_ang : ℝ := 1 / Lr ^ (186 : ℝ)
  set z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200))
  have hrpow_ge_self : ∀ e : ℝ, 1 ≤ e → Lr ≤ Lr ^ e := fun e he => by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlog_ge1 he
  have hrpow_ge2 : ∀ e : ℝ, 1 ≤ e → (2 : ℝ) ≤ Lr ^ e := fun e he =>
    (by linarith only [hlog_ge] : (2 : ℝ) ≤ Lr).trans (hrpow_ge_self e he)
  have hNrad_ge : Lr ^ (380 : ℝ) / 2 ≤ (N_rad : ℝ) := by
    linarith only [Nat.sub_one_lt_floor (Lr ^ (380 : ℝ)), hrpow_ge2 380 (by norm_num)]
  have hNrad1 : 1 ≤ N_rad := by
    have : (1 : ℝ) ≤ (N_rad : ℝ) := by linarith only [hNrad_ge, hrpow_ge2 380 (by norm_num)]
    exact_mod_cast this
  have hKF_ge : Lr ^ (560 : ℝ) / 2 ≤ (K_F : ℝ) := by
    linarith only [Nat.sub_one_lt_floor (Lr ^ (560 : ℝ)), hrpow_ge2 560 (by norm_num)]
  have hKF1 : 1 ≤ K_F := by
    have : (1 : ℝ) ≤ (K_F : ℝ) := by linarith only [hKF_ge, hrpow_ge2 560 (by norm_num)]
    exact_mod_cast this
  have hKF_le_B : (K_F : ℝ) ≤ Lr ^ (580 : ℝ) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num))
  have hδ_pos : 0 < δ_ang := by dsimp [δ_ang]; positivity
  have hδ_le_pi4 : δ_ang ≤ Real.pi / 4 := by
    dsimp [δ_ang]
    have : 1 / Lr ^ (186 : ℝ) ≤ 1 / 10000 :=
      one_div_le_one_div_of_le (by norm_num) (hlog_ge.trans (hrpow_ge_self 186 (by norm_num)))
    linarith [Real.pi_gt_three]
  have hP1_16 : 16 ≤ boxP1 X := by
    have h128 : (128 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
      ((by linarith only [hlog_ge] : (128 : ℝ) ≤ Lr).trans (hrpow_ge_self 400 (by norm_num))).trans
        (hXl1'.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)))
    have hfl := Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 4))
    have hnat : 64 ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) := by
      have : (64 : ℝ) ≤ (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by linarith only [h128, hfl]
      exact_mod_cast this
    unfold boxP1; omega
  have hP1_pos : (0 : ℝ) < (boxP1 X : ℝ) := by exact_mod_cast (by omega : 0 < boxP1 X)
  have hG0_ge1 : 1 ≤ G₀ := Nat.le_floor (one_le_pow₀ hlog_ge1)
  have hG0_le : (G₀ : ℝ) ≤ Lr ^ (28 : ℝ) := by
    have h1 : (G₀ : ℝ) ≤ Lr ^ (28 : ℕ) := Nat.floor_le (by positivity)
    rw [← Real.rpow_natCast] at h1; simpa using h1
  have hG0_lt_z1 : 8 * G₀ < z₁ := by
    have h8 : 8 * Lr ^ (28 : ℝ) + 1 ≤ Lr ^ (40 : ℝ) := by
      have h12 : (9 : ℝ) ≤ Lr ^ (12 : ℝ) := (by linarith only [hlog_ge] : (9 : ℝ) ≤ Lr).trans (hrpow_ge_self 12 (by norm_num))
      have hge1 : (1 : ℝ) ≤ Lr ^ (28 : ℝ) := Real.one_le_rpow hlog_ge1 (by norm_num)
      rw [show (40 : ℝ) = (28 : ℝ) + 12 by norm_num, Real.rpow_add hlog_pos]; nlinarith only [h12, hge1]
    have hx := hXl2'.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num : (1 : ℝ) / 400 ≤ 1 / 200))
    have hfl := Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 200))
    have hltR : ((8 * G₀ : ℕ) : ℝ) < (z₁ : ℝ) := by push_cast; linarith only [hG0_le, h8, hx, hfl]
    exact Nat.cast_lt.1 hltR
  have hz1_ge3 : 3 ≤ z₁ := by omega
  intro M α hM_lo hM_hi hα z hz hz_re hz_im hcop_z
  have hα_nn := typeIIAlphaSpec_nonneg hα
  have hM_ge_quarter : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) ≤ M :=
    (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hδ]))).trans hM_lo
  have hM_le_X : M ≤ X := hM_hi.trans (by
    have h1 : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ)) : ℝ) ≤ (X : ℝ) :=
      (Nat.floor_le (by positivity)).trans
        ((Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hδ] : (1 : ℝ) / 2 - δ ≤ 1)).trans (by rw [Real.rpow_one]))
    exact_mod_cast h1)
  have hM_ge_Nrad_sq : N_rad ^ 2 ≤ M := by
    have hNr : (N_rad : ℝ) ≤ Lr ^ (380 : ℝ) := Nat.floor_le (by positivity)
    have hsq : (N_rad : ℝ) ^ 2 ≤ Lr ^ (760 : ℝ) := by
      calc (N_rad : ℝ) ^ 2 ≤ (Lr ^ (380 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hNr 2
        _ = Lr ^ (760 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
    have h800 : Lr ^ (800 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := by
      calc Lr ^ (800 : ℝ) = (Lr ^ (400 : ℝ)) ^ (2 : ℕ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
        _ ≤ ((X : ℝ) ^ ((1 : ℝ) / 16)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hXl1' 2
        _ = (X : ℝ) ^ ((1 : ℝ) / 8) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    have h760_le : Lr ^ (760 : ℝ) + 1 ≤ Lr ^ (800 : ℝ) := by
      rw [show (800 : ℝ) = (760 : ℝ) + 40 by norm_num, Real.rpow_add hlog_pos]
      nlinarith only [hrpow_ge2 40 (by norm_num), Real.one_le_rpow hlog_ge1 (by norm_num : (0 : ℝ) ≤ 760)]
    have h1 : (N_rad : ℝ) ^ 2 + 1 ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have hx := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num : (1 : ℝ) / 8 ≤ 1 / 4)
      linarith only [hsq, h760_le, h800, hx]
    have hlt : ((N_rad ^ 2 : ℕ) : ℝ) < (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by
      rw [Nat.cast_pow]; linarith only [h1, Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 4))]
    exact (Nat.cast_lt.1 hlt).le.trans hM_ge_quarter
  have hNrad_le_M : N_rad ≤ M := (Nat.le_self_pow (by norm_num : 2 ≠ 0) N_rad).trans hM_ge_Nrad_sq
  have hM1 : 1 ≤ M := hNrad1.trans hNrad_le_M
  have hz1_le_M : z₁ ≤ M :=
    (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num : (1 : ℝ) / 200 ≤ 1 / 4))).trans hM_ge_quarter
  have hsupp := typeIIAlphaSpec_support_props hα hz1_le_M hz1_ge3
  have hz_ne0 : z ≠ 0 := by intro h0; rw [h0] at hz_im; exact hz_im (by simp)
  have hm_pos : 1 ≤ z.norm.natAbs := by
    have him_ne : z.im ≠ 0 := fun h0 => hz_im (by rw [h0]; simp)
    have h1 : 1 ≤ z.im ^ 2 := by nlinarith [Int.one_le_abs him_ne, sq_abs z.im]
    have : 0 < z.norm := by rw [gnorm_eq]; nlinarith [sq_nonneg z.re]
    omega
  have hcop_α : ∀ g ∈ oddSqfUpTo G₀, ∀ d : ℕ, α d ≠ 0 → M ≤ d ∧ d ≤ 2 * M ∧ Nat.Coprime d (8 * g) := fun g hg d hd => by
    obtain ⟨h1, h2, _, _, _, hr⟩ := hsupp d hd
    have hg1 : 1 ≤ g := (Finset.mem_Icc.1 (Finset.mem_filter.1 hg).1).1
    have hg_le : g ≤ G₀ := (Finset.mem_Icc.1 (Finset.mem_filter.1 hg).1).2
    refine ⟨h1, h2, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hle1 : z₁ ≤ p := hr p (Nat.mem_primeFactors.2 ⟨hp, dvd_trans hpd (Nat.gcd_dvd_left _ _), by omega⟩)
    have hle2 : p ≤ 8 * g := Nat.le_of_dvd (by omega) (dvd_trans hpd (Nat.gcd_dvd_right _ _))
    omega
  rw [fixedZ_coarse_decomp hNrad1 hNrad_le_M hz_re hz_im hcop_z hcop_α]
  dsimp only
  set U8g : ℕ → Finset (ℕ × ℕ) := fun g =>
    (Finset.range (8 * g) ×ˢ Finset.range (8 * g)).filter (fun xy =>
      Nat.Coprime (xy.1 ^ 2 + xy.2 ^ 2) (8 * g) ∧
      Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ ∧
      ((⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ * z).im : ZMod 8) = 1)
  have hTker_le : Real.pi ^ 2 / ((K_F : ℝ) * δ_ang ^ 2) ≤ 1 / Lr ^ (186 : ℝ) := by
    have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
    dsimp [δ_ang]; rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hK3 : 10 * (Lr ^ (186 : ℝ)) ^ 2 * Lr ^ (186 : ℝ) ≤ (K_F : ℝ) := by
      have hpow3 : Lr ^ (560 : ℝ) = (Lr ^ (186 : ℝ)) ^ 2 * Lr ^ (186 : ℝ) * Lr ^ (2 : ℝ) := by
        rw [sq, ← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos]; congr 1; norm_num
      have h20' : (20 : ℝ) ≤ Lr ^ (2 : ℝ) := (by linarith only [hlog_ge] : (20 : ℝ) ≤ Lr).trans (hrpow_ge_self 2 (by norm_num))
      have hnn : 0 ≤ (Lr ^ (186 : ℝ)) ^ 2 * Lr ^ (186 : ℝ) := by positivity
      have : 10 * ((Lr ^ (186 : ℝ)) ^ 2 * Lr ^ (186 : ℝ)) ≤ Lr ^ (560 : ℝ) / 2 := by
        rw [hpow3]; nlinarith only [h20', hnn]
      linarith only [this, hKF_ge]
    have h10 : 10 * Lr ^ (186 : ℝ) ≤ (K_F : ℝ) / (Lr ^ (186 : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hK3, show 10 * Lr ^ (186 : ℝ) * (Lr ^ (186 : ℝ)) ^ 2 = 10 * (Lr ^ (186 : ℝ)) ^ 2 * Lr ^ (186 : ℝ) by ring]
    rw [show (K_F : ℝ) * (1 / Lr ^ (186 : ℝ)) ^ 2 = (K_F : ℝ) / (Lr ^ (186 : ℝ)) ^ 2 by ring]
    nlinarith only [hpi2, h10, show (0 : ℝ) ≤ Lr ^ (186 : ℝ) by positivity]
  have hJ_le : (J : ℝ) ≤ Lr ^ (118 : ℝ) := by
    have h1 : (J : ℝ) ≤ Lr ^ (118 : ℕ) := Nat.floor_le (by positivity)
    rw [← Real.rpow_natCast] at h1; simpa using h1
  have hNrad_le : (N_rad : ℝ) ≤ Lr ^ (380 : ℝ) := Nat.floor_le (by positivity)
  have hKF_le : (K_F : ℝ) ≤ Lr ^ (560 : ℝ) := Nat.floor_le (by positivity)
  have hper_g : ∀ g ∈ oddSqfUpTo G₀,
      |(1 / (Nat.totient g : ℝ)) *
        ∑ j ∈ Finset.range J, (allPrimesProd z₀ / ((subLeft X J j : ℝ) + (subRight X J j : ℝ))) *
          ∑ s ∈ Finset.range N_rad, ∑ xy ∈ U8g g,
            psiMod g ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z *
              ((∑ w ∈ (primaryPrimitiveSet M).filter (fun w =>
                  radL M N_rad s ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ radR M N_rad s ∧
                  gModMk ((8 * g : ℕ) : GaussianInt) w = gModMk ((8 * g : ℕ) : GaussianInt) ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩),
                  if (2 * (boxK0Cut X : ℝ)) ≤ reProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
                      reProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (2 * (boxK X : ℝ)) ∧
                      (subLeft X J j : ℝ) ^ 2 < imProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
                      imProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X J j : ℝ) ^ 2 then α w.norm.natAbs else 0) -
                ((4 / (gPhi ((8 * g : ℕ) : GaussianInt) : ℝ)) / (2 * Real.pi)) *
                  ∑ d ∈ Finset.Icc (radL M N_rad s) (radR M N_rad s), α d * (rhoCM d : ℝ) *
                    max 0 (binAngleHi X J j (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)) (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)) -
                      binAngleLo X J j (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)) (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ))))| ≤
      ((M : ℝ) / (boxP1 X : ℝ)) * (112000 / Lr ^ (40 : ℝ) + 192 * C_sw / Lr ^ (158 : ℝ)) := by
    intro g hg
    rcases Finset.mem_filter.1 hg with ⟨hgI, hg_odd, hg_sqf⟩
    have hg1 : 1 ≤ g := (Finset.mem_Icc.1 hgI).1
    have hg_le_nat : g ≤ G₀ := (Finset.mem_Icc.1 hgI).2
    have hg_le : (g : ℝ) ≤ Lr ^ (28 : ℝ) := (by exact_mod_cast hg_le_nat : (g : ℝ) ≤ (G₀ : ℝ)).trans hG0_le
    set dg : GaussianInt := ((8 * g : ℕ) : GaussianInt)
    have hdg_ne : dg ≠ 0 := by intro h0; have := congrArg Zsqrtd.re h0; simp [dg] at this; omega
    have h4_dg : (⟨4, 0⟩ : GaussianInt) ∣ dg := ⟨((2 * g : ℕ) : GaussianInt), by apply Zsqrtd.ext <;> simp [dg]; ring⟩
    have hdg_norm : gnorm dg = 64 * g ^ 2 := by
      unfold gnorm; rw [gnorm_eq]; dsimp [dg]
      rw [show ((8 * (g : ℤ)) ^ 2 + 0) = ((64 * g ^ 2 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    have hdg_le_B : (gnorm dg : ℝ) ≤ Lr ^ (580 : ℝ) := by
      rw [hdg_norm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      calc (64 : ℝ) * (g : ℝ) ^ 2 ≤ 64 * (Lr ^ (28 : ℝ)) ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hg_le 2) (by norm_num)
        _ = 64 * Lr ^ (56 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
        _ ≤ Lr ^ (524 : ℝ) * Lr ^ (56 : ℝ) := mul_le_mul_of_nonneg_right
            ((by linarith only [hlog_ge] : (64 : ℝ) ≤ Lr).trans (hrpow_ge_self 524 (by norm_num))) (by positivity)
        _ = Lr ^ (580 : ℝ) := by rw [← Real.rpow_add hlog_pos]; congr 1; norm_num
    have hdg_rough : ∀ p : ℕ, Nat.Prime p → Odd p → p ∣ gnorm dg → p < z₁ := fun p hp hodd hpd => by
      rw [hdg_norm] at hpd
      rcases hp.dvd_mul.1 hpd with h64 | hg2
      · exfalso
        have h2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 6 from h64))
        rcases hodd with ⟨k, hk⟩; omega
      · have : p ≤ g := Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow hg2); omega
    have hcard_U8g : (U8g g).card ≤ gPhi dg := by
      rw [← card_unitPairs_eq_gPhi (by omega : 1 ≤ 8 * g)]
      exact Finset.card_le_card fun xy hxy => by rcases Finset.mem_filter.1 hxy with ⟨hpr, hcop, _, _⟩; exact Finset.mem_filter.2 ⟨hpr, hcop⟩
    have hcard_U8g_le64 : (U8g g).card ≤ 64 * g ^ 2 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_product, Finset.card_range]; nlinarith)
    have hphi_dg_pos : (0 : ℝ) < (gPhi dg : ℝ) := by
      have h1 : 1 ≤ gPhi dg := by
        rw [← card_unitPairs_eq_gPhi (by omega : 1 ≤ 8 * g)]
        exact Finset.card_pos.2 ⟨(1, 0), Finset.mem_filter.2 ⟨Finset.mem_product.2
          ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩, by simp⟩⟩
      exact_mod_cast h1
    have hphi1 : (1 : ℝ) ≤ (Nat.totient g : ℝ) := by exact_mod_cast Nat.totient_pos.2 (by omega)
    have hinv1 : 1 / (Nat.totient g : ℝ) ≤ 1 := (div_le_one (by linarith only [hphi1])).2 hphi1
    rw [abs_mul, abs_of_pos (one_div_pos.2 (by linarith only [hphi1]))]
    let diffTerm : ℕ → ℕ → ℕ × ℕ → ℝ := fun j s xy =>
      (∑ w ∈ (primaryPrimitiveSet M).filter (fun w =>
          radL M N_rad s ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ radR M N_rad s ∧
          gModMk dg w = gModMk dg ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩),
          if (2 * (boxK0Cut X : ℝ)) ≤ reProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
              reProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (2 * (boxK X : ℝ)) ∧
              (subLeft X J j : ℝ) ^ 2 < imProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
              imProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X J j : ℝ) ^ 2 then α w.norm.natAbs else 0) -
        ((4 / (gPhi dg : ℝ)) / (2 * Real.pi)) *
          ∑ d ∈ Finset.Icc (radL M N_rad s) (radR M N_rad s), α d * (rhoCM d : ℝ) *
            max 0 (binAngleHi X J j (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)) (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)) -
              binAngleLo X J j (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)) (Real.sqrt ((d * z.norm.natAbs : ℕ) : ℝ)))
    have hsum_j : |∑ j ∈ Finset.range J, (allPrimesProd z₀ / ((subLeft X J j : ℝ) + (subRight X J j : ℝ))) *
          ∑ s ∈ Finset.range N_rad, ∑ xy ∈ U8g g,
            psiMod g ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z * diffTerm j s xy| ≤
        (J : ℝ) * (1 / (boxP1 X : ℝ)) * (g : ℝ) *
          (4 * (14000 * (M : ℝ)) * (2 / Lr ^ (186 : ℝ)) +
            (N_rad : ℝ) * ((64 * g ^ 2 : ℕ) : ℝ) * (3 * (K_F : ℝ)) * (C_sw * (M : ℝ) / Lr ^ (1300 : ℝ))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hper_j : ∀ j ∈ Finset.range J,
          |(allPrimesProd z₀ / ((subLeft X J j : ℝ) + (subRight X J j : ℝ))) *
            ∑ s ∈ Finset.range N_rad, ∑ xy ∈ U8g g, psiMod g ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z * diffTerm j s xy| ≤
          (1 / (boxP1 X : ℝ)) * (g : ℝ) *
            (4 * (14000 * (M : ℝ)) * (2 / Lr ^ (186 : ℝ)) +
              (N_rad : ℝ) * ((64 * g ^ 2 : ℕ) : ℝ) * (3 * (K_F : ℝ)) * (C_sw * (M : ℝ) / Lr ^ (1300 : ℝ))) := by
        intro j _
        have hL0 : 1 ≤ subLeft X J j := by have := boxP1_le_subLeft_add_one (H := J) (j := j) hX100; omega
        have hcoeff_le : allPrimesProd z₀ / ((subLeft X J j : ℝ) + (subRight X J j : ℝ)) ≤ 1 / (boxP1 X : ℝ) := by
          have hap1 : allPrimesProd z₀ ≤ 1 := by
            unfold allPrimesProd
            calc ∏ p ∈ allPrimesLt z₀, (1 - 1 / (p : ℝ)) ≤ ∏ _p ∈ allPrimesLt z₀, (1 : ℝ) :=
                  Finset.prod_le_prod₀ (fun p hp => by
                    unfold allPrimesLt at hp
                    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
                    linarith [(div_le_one (by linarith)).2 (by linarith : (1 : ℝ) ≤ (p : ℝ))])
                  (fun p _ => by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity])
              _ = 1 := by simp
          have hden : (boxP1 X : ℝ) ≤ (subLeft X J j : ℝ) + (subRight X J j : ℝ) := by
            have h1 : (boxP1 X : ℝ) ≤ (subLeft X J j : ℝ) + 1 := by exact_mod_cast boxP1_le_subLeft_add_one (H := J) (j := j) hX100
            have h2 : (subLeft X J j : ℝ) ≤ (subRight X J j : ℝ) := by exact_mod_cast subLeft_le_subRight X J j
            have h16 : (16 : ℝ) ≤ (boxP1 X : ℝ) := by exact_mod_cast hP1_16
            linarith
          exact div_le_div₀ zero_le_one hap1 hP1_pos hden
        rw [abs_mul, abs_of_pos (div_pos (allPrimesProd_pos z₀) (by positivity)), mul_assoc]
        refine mul_le_mul hcoeff_le ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _) (by positivity)
        have hper_s : ∀ s ∈ Finset.range N_rad,
            |∑ xy ∈ U8g g, psiMod g ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z * diffTerm j s xy| ≤
            (g : ℝ) * (4 * (∑ d ∈ Finset.Icc (radL M N_rad s) (radR M N_rad s), α d * (rhoCM d : ℝ)) * (2 / Lr ^ (186 : ℝ)) +
              ((64 * g ^ 2 : ℕ) : ℝ) * (3 * (K_F : ℝ)) * (C_sw * (M : ℝ) / Lr ^ (1300 : ℝ))) := by
          intro s hs
          obtain ⟨hL_geM, hL_leR, hR_le2M, hdiff_s⟩ := rad_bounds hNrad1 hNrad_le_M (Finset.mem_range.1 hs)
          set L₁ := radL M N_rad s; set L₂ := radR M N_rad s
          set S_s := ∑ d ∈ Finset.Icc L₁ L₂, α d * (rhoCM d : ℝ)
          have hS_s_nn : 0 ≤ S_s := Finset.sum_nonneg fun d _ => mul_nonneg (hα_nn d) (Nat.cast_nonneg _)
          have hsqrt_gap : 6 * Real.sqrt (1 - Real.sqrt ((L₁ : ℝ) * (z.norm.natAbs : ℝ)) / Real.sqrt ((L₂ : ℝ) * (z.norm.natAbs : ℝ))) ≤
              1 / Lr ^ (186 : ℝ) := by
            have hrat : 1 - Real.sqrt ((L₁ : ℝ) * (z.norm.natAbs : ℝ)) / Real.sqrt ((L₂ : ℝ) * (z.norm.natAbs : ℝ)) ≤ 2 / (N_rad : ℝ) := by
              have h1 : 1 - Real.sqrt ((L₁ : ℝ) * (z.norm.natAbs : ℝ)) / Real.sqrt ((L₂ : ℝ) * (z.norm.natAbs : ℝ)) ≤ 1 - (L₁ : ℝ) / (L₂ : ℝ) := by
                have hsq : Real.sqrt ((L₁ : ℝ) * (z.norm.natAbs : ℝ)) / Real.sqrt ((L₂ : ℝ) * (z.norm.natAbs : ℝ)) = Real.sqrt ((L₁ : ℝ) / (L₂ : ℝ)) := by
                  rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp [(by exact_mod_cast hm_pos : (0 : ℝ) < (z.norm.natAbs : ℝ)).ne']
                rw [hsq]
                have hle1 : (L₁ : ℝ) / (L₂ : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast (hM1.trans (hL_geM.trans hL_leR)))).2 (by exact_mod_cast hL_leR)
                have hrt : (L₁ : ℝ) / (L₂ : ℝ) ≤ Real.sqrt ((L₁ : ℝ) / (L₂ : ℝ)) := by
                  rw [Real.le_sqrt (by positivity) (by positivity)]
                  nlinarith only [hle1, show (0 : ℝ) ≤ (L₁ : ℝ) / (L₂ : ℝ) by positivity]
                linarith only [hrt]
              have h2 : 1 - (L₁ : ℝ) / (L₂ : ℝ) ≤ 2 / (N_rad : ℝ) := by
                have hL2_pos : (0 : ℝ) < (L₂ : ℝ) := by exact_mod_cast (hM1.trans (hL_geM.trans hL_leR))
                have hdiffR : (L₂ : ℝ) - (L₁ : ℝ) ≤ 2 * (M : ℝ) / (N_rad : ℝ) := by
                  have hc : (L₂ : ℝ) - (L₁ : ℝ) ≤ ((M / N_rad : ℕ) : ℝ) + (N_rad : ℝ) := by
                    rw [← Nat.cast_sub hL_leR]; exact_mod_cast hdiff_s
                  have hdiv : ((M / N_rad : ℕ) : ℝ) ≤ (M : ℝ) / (N_rad : ℝ) := Nat.cast_div_le
                  have hN_le : (N_rad : ℝ) ≤ (M : ℝ) / (N_rad : ℝ) := by
                    rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < N_rad))]
                    nlinarith [show (N_rad : ℝ) ^ 2 ≤ (M : ℝ) from by exact_mod_cast hM_ge_Nrad_sq]
                  linarith only [hc, hdiv, hN_le, show (M : ℝ) / (N_rad : ℝ) + (M : ℝ) / (N_rad : ℝ) = 2 * (M : ℝ) / (N_rad : ℝ) by ring]
                calc 1 - (L₁ : ℝ) / (L₂ : ℝ) = ((L₂ : ℝ) - (L₁ : ℝ)) / (L₂ : ℝ) := by field_simp [hL2_pos.ne']
                  _ ≤ (2 * (M : ℝ) / (N_rad : ℝ)) / (M : ℝ) := div_le_div₀ (by positivity) hdiffR (by positivity) (by exact_mod_cast (hL_geM.trans hL_leR))
                  _ = 2 / (N_rad : ℝ) := by field_simp [(by exact_mod_cast hM1 : (0 : ℝ) < (M : ℝ)).ne']
              exact h1.trans h2
            have h4 : 2 / (N_rad : ℝ) ≤ 4 / Lr ^ (380 : ℝ) := by
              linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) hNrad_ge,
                show (2 : ℝ) / (Lr ^ (380 : ℝ) / 2) = 4 / Lr ^ (380 : ℝ) by ring]
            have hrt_le : Real.sqrt (4 / Lr ^ (380 : ℝ)) ≤ 2 / Lr ^ (190 : ℝ) := by
              rw [Real.sqrt_le_left (by positivity), div_pow, ← Real.rpow_natCast (Lr ^ (190 : ℝ)) 2, ← Real.rpow_mul hlog_pos.le]
              norm_num
            have h12 : 12 / Lr ^ (190 : ℝ) ≤ 1 / Lr ^ (186 : ℝ) := by
              rw [show (190 : ℝ) = (186 : ℝ) + 4 by norm_num, Real.rpow_add hlog_pos,
                div_le_div_iff₀ (by positivity) (by positivity), one_mul]
              have h4 : (12 : ℝ) ≤ Lr ^ (4 : ℝ) := (by linarith only [hlog_ge] : (12 : ℝ) ≤ Lr).trans (hrpow_ge_self 4 (by norm_num))
              nlinarith only [h4, show (0 : ℝ) < Lr ^ (186 : ℝ) by positivity]
            calc 6 * Real.sqrt (1 - Real.sqrt ((L₁ : ℝ) * (z.norm.natAbs : ℝ)) / Real.sqrt ((L₂ : ℝ) * (z.norm.natAbs : ℝ)))
                ≤ 6 * Real.sqrt (4 / Lr ^ (380 : ℝ)) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hrat.trans h4)) (by norm_num)
              _ ≤ 6 * (2 / Lr ^ (190 : ℝ)) := mul_le_mul_of_nonneg_left hrt_le (by norm_num)
              _ = 12 / Lr ^ (190 : ℝ) := by ring
              _ ≤ 1 / Lr ^ (186 : ℝ) := h12
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hper_xy : ∀ xy ∈ U8g g,
              |psiMod g ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z * diffTerm j s xy| ≤
              (g : ℝ) * ((4 / (gPhi dg : ℝ)) * S_s * (2 / Lr ^ (186 : ℝ)) +
                (3 * (K_F : ℝ)) * (C_sw * (M : ℝ) / Lr ^ (1300 : ℝ))) := by
            intro xy hxy
            rcases (Finset.mem_filter.1 hxy).2 with ⟨hcop_xy, hprim_xy, _⟩
            have hcop_g : IsCoprime (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : GaussianInt) dg := by
              rw [isCoprime_natCast_iff (by omega : 1 ≤ 8 * g)]
              have hn : (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : GaussianInt).norm.natAbs = xy.1 ^ 2 + xy.2 ^ 2 := by
                rw [gnorm_eq]; exact_mod_cast Int.natAbs_natCast (xy.1 ^ 2 + xy.2 ^ 2)
              rwa [hn]
            have hsw_xy : ∀ k : ℤ, k ∈ Finset.Icc (-(K_F - 1 : ℤ)) ((K_F - 1 : ℤ)) →
                ‖(∑ w ∈ (primaryPrimitiveSet M).filter (fun w =>
                    L₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ L₂ ∧ gModMk dg w = gModMk dg ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩),
                    (α w.norm.natAbs : ℂ) * gAngleCharM k w) -
                  (if k = 0 then (((4 / (gPhi dg : ℝ)) * S_s : ℝ) : ℂ) else 0)‖ ≤
                C_sw * (M : ℝ) / Lr ^ (1300 : ℝ) := fun k hk => by
              have hk_le : (k.natAbs : ℝ) ≤ Lr ^ (580 : ℝ) :=
                ((Nat.cast_le (α := ℝ)).2 (by rcases Finset.mem_Icc.1 hk with ⟨h1, h2⟩; omega : k.natAbs ≤ K_F)).trans hKF_le_B
              exact hSW X hXsw_le M α hM_ge_quarter hM_le_X hα L₁ L₂ hL_geM hL_leR hR_le2M
                dg hdg_ne h4_dg hdg_le_B hdg_rough ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ hprim_xy hcop_g k hk_le
            rw [abs_mul]
            refine mul_le_mul (abs_psiMod_le_self hg1 hg_sqf ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ z) ?_ (abs_nonneg _) (Nat.cast_nonneg _)
            refine (single_bin_rad_ap_approx (X := X) (J := J) (j := j) hKF1 hM1 (hM1.trans hL_geM) hL_leR
              hL0 (le_max_left 1 _) hz_ne0 hm_pos hα_nn hδ_pos hδ_le_pi4 hsw_xy).trans ?_
            have hcoeff1 : (6 * Real.sqrt (1 - Real.sqrt ((L₁ : ℝ) * (z.norm.natAbs : ℝ)) / Real.sqrt ((L₂ : ℝ) * (z.norm.natAbs : ℝ))) + 2 * δ_ang) /
                (2 * Real.pi) + Real.pi ^ 2 / ((K_F : ℝ) * δ_ang ^ 2) ≤ 2 / Lr ^ (186 : ℝ) := by
              have hfrac : (6 * Real.sqrt (1 - Real.sqrt ((L₁ : ℝ) * (z.norm.natAbs : ℝ)) / Real.sqrt ((L₂ : ℝ) * (z.norm.natAbs : ℝ))) + 2 * δ_ang) /
                  (2 * Real.pi) ≤ 1 / Lr ^ (186 : ℝ) := by
                rw [div_le_iff₀ (by positivity)]
                dsimp [δ_ang]; nlinarith only [hsqrt_gap, Real.pi_gt_three, show (0 : ℝ) < 1 / Lr ^ (186 : ℝ) by positivity]
              linarith only [hfrac, hTker_le, show (1 : ℝ) / Lr ^ (186 : ℝ) + 1 / Lr ^ (186 : ℝ) = 2 / Lr ^ (186 : ℝ) by ring]
            have hcoeff2 : 2 * (K_F : ℝ) + Real.pi ^ 2 / ((K_F : ℝ) * δ_ang ^ 2) ≤ 3 * (K_F : ℝ) := by
              have hle1 : Real.pi ^ 2 / ((K_F : ℝ) * δ_ang ^ 2) ≤ 1 :=
                hTker_le.trans ((div_le_one (by positivity)).2 (Real.one_le_rpow hlog_ge1 (by norm_num)))
              linarith only [hle1, show (1 : ℝ) ≤ (K_F : ℝ) from by exact_mod_cast hKF1]
            exact add_le_add (mul_le_mul_of_nonneg_left hcoeff1 (by positivity))
              (mul_le_mul_of_nonneg_right hcoeff2 (by positivity))
          refine (Finset.sum_le_sum hper_xy).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul, mul_add, mul_add]
          have hrat : ((U8g g).card : ℝ) / (gPhi dg : ℝ) ≤ 1 := (div_le_one hphi_dg_pos).2 (by exact_mod_cast hcard_U8g)
          have hcard_le1 : ((U8g g).card : ℝ) * ((g : ℝ) * ((4 / (gPhi dg : ℝ)) * S_s * (2 / Lr ^ (186 : ℝ)))) ≤
              (g : ℝ) * (4 * S_s * (2 / Lr ^ (186 : ℝ))) := by
            rw [show ((U8g g).card : ℝ) * ((g : ℝ) * ((4 / (gPhi dg : ℝ)) * S_s * (2 / Lr ^ (186 : ℝ)))) =
                (((U8g g).card : ℝ) / (gPhi dg : ℝ)) * ((g : ℝ) * (4 * S_s * (2 / Lr ^ (186 : ℝ)))) by ring]
            exact (mul_le_mul_of_nonneg_right hrat (by positivity)).trans_eq (one_mul _)
          have hcard_le2 : ((U8g g).card : ℝ) * ((g : ℝ) * ((3 * (K_F : ℝ)) * (C_sw * (M : ℝ) / Lr ^ (1300 : ℝ)))) ≤
              (g : ℝ) * (((64 * g ^ 2 : ℕ) : ℝ) * (3 * (K_F : ℝ)) * (C_sw * (M : ℝ) / Lr ^ (1300 : ℝ))) := by
            have h64 : ((U8g g).card : ℝ) ≤ ((64 * g ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcard_U8g_le64
            rw [show ((U8g g).card : ℝ) * ((g : ℝ) * ((3 * (K_F : ℝ)) * (C_sw * (M : ℝ) / Lr ^ (1300 : ℝ)))) =
                ((U8g g).card : ℝ) * ((g : ℝ) * (3 * (K_F : ℝ)) * (C_sw * (M : ℝ) / Lr ^ (1300 : ℝ))) by ring,
              show (g : ℝ) * (((64 * g ^ 2 : ℕ) : ℝ) * (3 * (K_F : ℝ)) * (C_sw * (M : ℝ) / Lr ^ (1300 : ℝ))) =
                ((64 * g ^ 2 : ℕ) : ℝ) * ((g : ℝ) * (3 * (K_F : ℝ)) * (C_sw * (M : ℝ) / Lr ^ (1300 : ℝ))) by ring]
            exact mul_le_mul_of_nonneg_right h64 (by positivity)
          linarith only [hcard_le1, hcard_le2]
        refine (Finset.sum_le_sum hper_s).trans ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
        · have hpull : (∑ s ∈ Finset.range N_rad, 4 * (∑ d ∈ Finset.Icc (radL M N_rad s) (radR M N_rad s), α d * (rhoCM d : ℝ)) *
                (2 / Lr ^ (186 : ℝ))) =
              4 * (∑ d ∈ Finset.Icc M (2 * M), α d * (rhoCM d : ℝ)) * (2 / Lr ^ (186 : ℝ)) := by
            rw [rad_partition_Icc hNrad1 hNrad_le_M, Finset.sum_biUnion (rad_pairwiseDisjoint hNrad1 hNrad_le_M),
              Finset.mul_sum, Finset.sum_mul]
          rw [hpull]
          have hsum_αr : (∑ d ∈ Finset.Icc M (2 * M), α d * (rhoCM d : ℝ)) ≤ 14000 * (M : ℝ) :=
            (Finset.sum_le_sum fun d _ => mul_le_of_le_one_left (Nat.cast_nonneg _) (abs_le.1 (typeIIAlphaSpec_abs_le_one hα d)).2).trans
              (sum_rhoCM_Icc_le hM1)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_αr (by norm_num)) (by positivity)
        · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring_nf; exact le_rfl
      refine (Finset.sum_le_sum hper_j).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring_nf; exact le_rfl
    refine (mul_le_mul_of_nonneg_left hsum_j (by positivity)).trans ?_
    have h1 : (1 / (Nat.totient g : ℝ)) * ((J : ℝ) * (1 / (boxP1 X : ℝ)) * (g : ℝ) *
          (4 * (14000 * (M : ℝ)) * (2 / Lr ^ (186 : ℝ)))) ≤
        ((M : ℝ) / (boxP1 X : ℝ)) * (112000 / Lr ^ (40 : ℝ)) := by
      rw [show (1 / (Nat.totient g : ℝ)) * ((J : ℝ) * (1 / (boxP1 X : ℝ)) * (g : ℝ) *
            (4 * (14000 * (M : ℝ)) * (2 / Lr ^ (186 : ℝ)))) =
          ((M : ℝ) / (boxP1 X : ℝ)) * (112000 * ((1 / (Nat.totient g : ℝ)) * ((J : ℝ) * (g : ℝ)) / Lr ^ (186 : ℝ))) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hJg : (1 / (Nat.totient g : ℝ)) * ((J : ℝ) * (g : ℝ)) ≤ Lr ^ (146 : ℝ) := by
        calc _ ≤ 1 * (Lr ^ (118 : ℝ) * Lr ^ (28 : ℝ)) :=
              mul_le_mul hinv1 (mul_le_mul hJ_le hg_le (Nat.cast_nonneg _) (by positivity)) (by positivity) zero_le_one
          _ = Lr ^ (146 : ℝ) := by rw [one_mul, ← Real.rpow_add hlog_pos]; congr 1; norm_num
      have hdiv : (1 / (Nat.totient g : ℝ)) * ((J : ℝ) * (g : ℝ)) / Lr ^ (186 : ℝ) ≤ 1 / Lr ^ (40 : ℝ) := by
        rw [show (186 : ℝ) = (146 : ℝ) + 40 by norm_num, Real.rpow_add hlog_pos,
          div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact mul_le_mul_of_nonneg_right hJg (by positivity)
      linarith [mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 112000),
        show (112000 : ℝ) * (1 / Lr ^ (40 : ℝ)) = 112000 / Lr ^ (40 : ℝ) by ring]
    have h2 : (1 / (Nat.totient g : ℝ)) * ((J : ℝ) * (1 / (boxP1 X : ℝ)) * (g : ℝ) *
          ((N_rad : ℝ) * ((64 * g ^ 2 : ℕ) : ℝ) * (3 * (K_F : ℝ)) * (C_sw * (M : ℝ) / Lr ^ (1300 : ℝ)))) ≤
        ((M : ℝ) / (boxP1 X : ℝ)) * (192 * C_sw / Lr ^ (158 : ℝ)) := by
      rw [show (1 / (Nat.totient g : ℝ)) * ((J : ℝ) * (1 / (boxP1 X : ℝ)) * (g : ℝ) *
            ((N_rad : ℝ) * ((64 * g ^ 2 : ℕ) : ℝ) * (3 * (K_F : ℝ)) * (C_sw * (M : ℝ) / Lr ^ (1300 : ℝ)))) =
          ((M : ℝ) / (boxP1 X : ℝ)) * (192 * C_sw *
            ((1 / (Nat.totient g : ℝ)) * ((J : ℝ) * (g : ℝ) ^ 3 * (N_rad : ℝ) * (K_F : ℝ)) / Lr ^ (1300 : ℝ))) by push_cast; ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hg3 : (g : ℝ) ^ 3 ≤ Lr ^ (84 : ℝ) := by
        calc (g : ℝ) ^ 3 ≤ (Lr ^ (28 : ℝ)) ^ (3 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hg_le 3
          _ = Lr ^ (84 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
      have hprod : (1 / (Nat.totient g : ℝ)) * ((J : ℝ) * (g : ℝ) ^ 3 * (N_rad : ℝ) * (K_F : ℝ)) ≤ Lr ^ (1142 : ℝ) := by
        calc _ ≤ 1 * (Lr ^ (118 : ℝ) * Lr ^ (84 : ℝ) * Lr ^ (380 : ℝ) * Lr ^ (560 : ℝ)) :=
              mul_le_mul hinv1 (mul_le_mul (mul_le_mul (mul_le_mul hJ_le hg3 (by positivity) (by positivity))
                hNrad_le (Nat.cast_nonneg _) (by positivity)) hKF_le (Nat.cast_nonneg _) (by positivity)) (by positivity) zero_le_one
          _ = Lr ^ (1142 : ℝ) := by
              rw [one_mul, ← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos]; congr 1; norm_num
      have hdiv : (1 / (Nat.totient g : ℝ)) * ((J : ℝ) * (g : ℝ) ^ 3 * (N_rad : ℝ) * (K_F : ℝ)) / Lr ^ (1300 : ℝ) ≤ 1 / Lr ^ (158 : ℝ) := by
        rw [show (1300 : ℝ) = (1142 : ℝ) + 158 by norm_num, Real.rpow_add hlog_pos,
          div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact mul_le_mul_of_nonneg_right hprod (by positivity)
      linarith [mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 192 * C_sw),
        show (192 * C_sw) * (1 / Lr ^ (158 : ℝ)) = 192 * C_sw / Lr ^ (158 : ℝ) by ring]
    have hdist : (1 / (Nat.totient g : ℝ)) * ((J : ℝ) * (1 / (boxP1 X : ℝ)) * (g : ℝ) *
          (4 * (14000 * (M : ℝ)) * (2 / Lr ^ (186 : ℝ)) +
            (N_rad : ℝ) * ((64 * g ^ 2 : ℕ) : ℝ) * (3 * (K_F : ℝ)) * (C_sw * (M : ℝ) / Lr ^ (1300 : ℝ)))) =
        (1 / (Nat.totient g : ℝ)) * ((J : ℝ) * (1 / (boxP1 X : ℝ)) * (g : ℝ) * (4 * (14000 * (M : ℝ)) * (2 / Lr ^ (186 : ℝ)))) +
        (1 / (Nat.totient g : ℝ)) * ((J : ℝ) * (1 / (boxP1 X : ℝ)) * (g : ℝ) *
          ((N_rad : ℝ) * ((64 * g ^ 2 : ℕ) : ℝ) * (3 * (K_F : ℝ)) * (C_sw * (M : ℝ) / Lr ^ (1300 : ℝ)))) := by ring
    rw [hdist, mul_add]
    exact add_le_add h1 h2
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  have hcard_G0 : ((oddSqfUpTo G₀).card : ℝ) ≤ Lr ^ (28 : ℝ) := by
    have hc : (oddSqfUpTo G₀).card ≤ G₀ := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    exact ((Nat.cast_le (α := ℝ)).2 hc).trans hG0_le
  calc 8 * |∑ g ∈ oddSqfUpTo G₀, _|
      ≤ 8 * ∑ g ∈ oddSqfUpTo G₀, (((M : ℝ) / (boxP1 X : ℝ)) * (112000 / Lr ^ (40 : ℝ) + 192 * C_sw / Lr ^ (158 : ℝ))) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hper_g)) (by norm_num)
    _ = 8 * (((oddSqfUpTo G₀).card : ℝ) * (((M : ℝ) / (boxP1 X : ℝ)) * (112000 / Lr ^ (40 : ℝ) + 192 * C_sw / Lr ^ (158 : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 8 * (Lr ^ (28 : ℝ) * (((M : ℝ) / (boxP1 X : ℝ)) * (112000 / Lr ^ (40 : ℝ) + 192 * C_sw / Lr ^ (158 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_G0 (by positivity)) (by norm_num)
    _ = ((M : ℝ) / (boxP1 X : ℝ)) * (896000 / Lr ^ (12 : ℝ) + 1536 * C_sw / Lr ^ (130 : ℝ)) := by
        have h40 : Lr ^ (40 : ℝ) = Lr ^ (28 : ℝ) * Lr ^ (12 : ℝ) := by rw [← Real.rpow_add hlog_pos]; congr 1; norm_num
        have h158 : Lr ^ (158 : ℝ) = Lr ^ (28 : ℝ) * Lr ^ (130 : ℝ) := by rw [← Real.rpow_add hlog_pos]; congr 1; norm_num
        rw [h40, h158]; field_simp [(Real.rpow_pos_of_pos hlog_pos _).ne']; ring
    _ ≤ ((M : ℝ) / (boxP1 X : ℝ)) * (1 / Lr ^ 8) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hlog_geC : 100000000 * C_sw + 100000000 ≤ Lr := (le_max_right _ _).trans hlog_C
        have h8eq : Lr ^ (8 : ℝ) = Lr ^ 8 := by rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h1 : 896000 / Lr ^ (12 : ℝ) ≤ (1 / 2 : ℝ) / Lr ^ 8 := by
          rw [← h8eq, show (12 : ℝ) = (8 : ℝ) + 4 by norm_num, Real.rpow_add hlog_pos,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have h4 : (2 * 896000 : ℝ) ≤ Lr ^ (4 : ℝ) := (by linarith only [hlog_geC, hCsw_pos] : (2 * 896000 : ℝ) ≤ Lr).trans (hrpow_ge_self 4 (by norm_num))
          nlinarith only [h4, show (0 : ℝ) < Lr ^ (8 : ℝ) by positivity]
        have h2 : 1536 * C_sw / Lr ^ (130 : ℝ) ≤ (1 / 2 : ℝ) / Lr ^ 8 := by
          rw [← h8eq, show (130 : ℝ) = (8 : ℝ) + 122 by norm_num, Real.rpow_add hlog_pos,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have h122 : (2 * 1536 * C_sw : ℝ) ≤ Lr ^ (122 : ℝ) := (by linarith only [hlog_geC, hCsw_pos] : (2 * 1536 * C_sw : ℝ) ≤ Lr).trans (hrpow_ge_self 122 (by norm_num))
          nlinarith only [h122, show (0 : ℝ) < Lr ^ (8 : ℝ) by positivity]
        linarith only [h1, h2, show ((1 / 2 : ℝ) / Lr ^ 8 + (1 / 2 : ℝ) / Lr ^ 8) = 1 / Lr ^ 8 by ring]
    _ = (M : ℝ) / ((boxP1 X : ℝ) * Lr ^ 8) := by ring

end FixedZCoarseSW

section CoarseAngleVsBoxProfile

noncomputable def cTwo202 : ℝ := (2 : ℝ) ^ (202 : ℝ)
noncomputable def cTwo405 : ℝ := (2 : ℝ) ^ (405 : ℝ)
noncomputable def cTwo610 : ℝ := (2 : ℝ) ^ (610 : ℝ)

lemma cTwo_pos : 0 < cTwo202 ∧ 0 < cTwo405 ∧ 0 < cTwo610 := by
  refine ⟨?_, ?_, ?_⟩ <;> [unfold cTwo202; unfold cTwo405; unfold cTwo610] <;> positivity

lemma two_pow_201_le_cTwo202 : ((2 ^ 201 : ℕ) : ℝ) ≤ cTwo202 := by
  unfold cTwo202
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

lemma two_pow_200_le_cTwo202 : ((2 ^ 200 : ℕ) : ℝ) ≤ cTwo202 := by
  unfold cTwo202
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

lemma cTwo202_sq_le_cTwo405 : cTwo202 * cTwo202 ≤ cTwo405 := by
  unfold cTwo202 cTwo405
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

lemma cTwo405_mul_cTwo202_le_cTwo610 : cTwo405 * cTwo202 ≤ cTwo610 := by
  unfold cTwo405 cTwo202 cTwo610
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

lemma box_upper_le_X {X : ℕ} (hX : 100000 ≤ X) :
    (2 * boxK X) ^ 2 + (boxP2 X) ^ 4 ≤ X := by
  have hK : (2 * boxK X) ^ 2 ≤ X / 4 := by
    have h4 : 4 * boxK X ≤ Nat.sqrt X := by unfold boxK; omega
    have hsq : (4 * boxK X) ^ 2 ≤ X := (Nat.pow_le_pow_left h4 2).trans (by simpa [sq] using Nat.sqrt_le X)
    have : 4 * (2 * boxK X) ^ 2 = (4 * boxK X) ^ 2 := by ring
    omega
  have hP2 : (boxP2 X) ^ 4 ≤ X / 16 := by
    have h1 : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / 2 := by
      unfold boxP2
      have hd : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) : ℝ) ≤ (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) / 2 :=
        Nat.cast_div_le
      exact hd.trans (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by norm_num))
    have h4 : ((boxP2 X : ℝ)) ^ 4 ≤ (X : ℝ) / 16 := by
      calc (boxP2 X : ℝ) ^ 4 ≤ ((X : ℝ) ^ ((1 : ℝ) / 4) / 2) ^ (4 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4
        _ = ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) / 16 := by ring
        _ = (X : ℝ) / 16 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X)]; norm_num
    have h16 : (16 : ℝ) * ((boxP2 X ^ 4 : ℕ) : ℝ) ≤ (X : ℝ) := by
      rw [Nat.cast_pow]; linarith only [h4]
    have hnat : 16 * boxP2 X ^ 4 ≤ X := by exact_mod_cast h16
    omega
  omega

lemma boxProfileWeight_eq_zero_of_not_Icc {X z₀ n : ℕ} (hX : 100000 ≤ X)
    (hn : ¬ (2 ≤ n ∧ n ≤ X)) : boxProfileWeight X z₀ n = 0 := by
  unfold boxProfileWeight
  refine Finset.sum_eq_zero fun b hb => ?_
  have hbI := (Finset.mem_Icc.1 (Finset.mem_filter.1 hb).1)
  have hup := box_upper_le_X hX
  have hP1 := (box_params_ge hX).1
  have hK0 := boxK0_pos X
  have hb4_lo : 2 ≤ (2 * boxK0 X) ^ 2 + b ^ 4 := by
    have : 1 ≤ b ^ 4 := Nat.one_le_pow 4 b (by omega)
    nlinarith
  have hb4_hi : (2 * boxK X) ^ 2 + b ^ 4 ≤ X := by
    have : b ^ 4 ≤ boxP2 X ^ 4 := Nat.pow_le_pow_left hbI.2 4
    omega
  rw [ite_eq_right]; intro h; omega

lemma arcsin_min_le_arccos_min_of_sq_add_le {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r)
    (hle : a ^ 2 + b ^ 2 ≤ r ^ 2) :
    Real.arcsin (min 1 (a / r)) ≤ Real.arccos (min 1 (b / r)) := by
  have ha1 : a / r ≤ 1 := (div_le_one hr).2 (by nlinarith)
  have hb1 : b / r ≤ 1 := (div_le_one hr).2 (by nlinarith)
  rw [min_eq_right ha1, min_eq_right hb1]
  have harc_nn : 0 ≤ Real.arccos (b / r) := Real.arccos_nonneg _
  have harc_le : Real.arccos (b / r) ≤ Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_le_arccos (by positivity)
  have hsin : a / r ≤ Real.sin (Real.arccos (b / r)) := by
    rw [Real.sin_arccos, Real.le_sqrt (by positivity) (by nlinarith [div_nonneg hb hr.le])]
    rw [div_pow, div_pow, le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]
    exact hle
  calc Real.arcsin (a / r) ≤ Real.arcsin (Real.sin (Real.arccos (b / r))) := Real.arcsin_le_arcsin hsin
    _ = Real.arccos (b / r) := Real.arcsin_sin (by linarith [Real.pi_pos]) harc_le

lemma arccos_min_le_arcsin_min_of_le_sq_add {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r)
    (hge : r ^ 2 ≤ a ^ 2 + b ^ 2) :
    Real.arccos (min 1 (b / r)) ≤ Real.arcsin (min 1 (a / r)) := by
  by_cases ha1 : 1 ≤ a / r
  · rw [min_eq_left ha1, Real.arcsin_one, ← Real.arccos_zero]
    exact Real.arccos_le_arccos (le_min zero_le_one (div_nonneg hb hr.le))
  · by_cases hb1 : 1 ≤ b / r
    · rw [min_eq_left hb1, Real.arccos_one]
      exact Real.arcsin_nonneg.2 (le_min zero_le_one (div_nonneg ha hr.le))
    · push Not at ha1 hb1
      rw [min_eq_right ha1.le, min_eq_right hb1.le]
      have harc_nn : 0 ≤ Real.arccos (b / r) := Real.arccos_nonneg _
      have harc_le : Real.arccos (b / r) ≤ Real.pi / 2 := by
        rw [← Real.arccos_zero]; exact Real.arccos_le_arccos (div_nonneg hb hr.le)
      have hsin : Real.sin (Real.arccos (b / r)) ≤ a / r := by
        rw [Real.sin_arccos, Real.sqrt_le_left (div_nonneg ha hr.le)]
        rw [div_pow, div_pow, sub_le_iff_le_add, ← add_div, one_le_div (by positivity)]
        exact hge
      calc Real.arccos (b / r) = Real.arcsin (Real.sin (Real.arccos (b / r))) :=
            (Real.arcsin_sin (by linarith [Real.pi_pos]) harc_le).symm
        _ ≤ Real.arcsin (a / r) := Real.arcsin_le_arcsin hsin

lemma coarseAngleProfile_nonneg (X z₀ J n : ℕ) : 0 ≤ coarseAngleProfile X z₀ J n :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (div_nonneg (allPrimesProd_pos z₀).le (by positivity)) (le_max_left _ _)

lemma coarseAngleProfile_le_two_div_boxP1 {X z₀ J n : ℕ}
    (hX : 100000 ≤ X) (hP1 : 16 ≤ boxP1 X) :
    coarseAngleProfile X z₀ J n ≤ 2 / (boxP1 X : ℝ) := by
  have hap1 : allPrimesProd z₀ ≤ 1 := by
    unfold allPrimesProd
    calc ∏ p ∈ allPrimesLt z₀, (1 - 1 / (p : ℝ)) ≤ ∏ _p ∈ allPrimesLt z₀, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun p hp => by
            unfold allPrimesLt at hp
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
            linarith [(div_le_one (by linarith)).2 (by linarith : (1 : ℝ) ≤ (p : ℝ))])
          (fun p _ => by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity])
      _ = 1 := by simp
  have hP1_pos : (0 : ℝ) < (boxP1 X : ℝ) := by exact_mod_cast (by omega : 0 < boxP1 X)
  let f : ℕ → ℝ := fun j => Real.arcsin (min 1 ((subLeft X J j : ℝ) ^ 2 / Real.sqrt (n : ℝ)))
  have hterm : ∀ j ∈ Finset.range J,
      (allPrimesProd z₀ / ((subLeft X J j : ℝ) + (subRight X J j : ℝ))) *
        max 0 (binAngleHi X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) -
          binAngleLo X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ))) ≤
      (1 / (boxP1 X : ℝ)) * (f (j + 1) - f j) := by
    intro j _
    have hcoeff : allPrimesProd z₀ / ((subLeft X J j : ℝ) + (subRight X J j : ℝ)) ≤ 1 / (boxP1 X : ℝ) := by
      have h1 : (boxP1 X : ℝ) ≤ (subLeft X J j : ℝ) + 1 := by exact_mod_cast boxP1_le_subLeft_add_one (H := J) (j := j) hX
      have h2 : (subLeft X J j : ℝ) ≤ (subRight X J j : ℝ) := by exact_mod_cast subLeft_le_subRight X J j
      have h16 : (16 : ℝ) ≤ (boxP1 X : ℝ) := by exact_mod_cast hP1
      exact div_le_div₀ zero_le_one hap1 hP1_pos (by linarith)
    have hdiff_le : max 0 (binAngleHi X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) -
          binAngleLo X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ))) ≤ f (j + 1) - f j := by
      have hsub : binAngleHi X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) -
          binAngleLo X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) ≤ f (j + 1) - f j := by
        have hhi : binAngleHi X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) ≤ f (j + 1) := by
          unfold binAngleHi; dsimp only [f]; rw [subRight_eq_subLeft_succ]; exact min_le_left _ _
        have hlo : f j ≤ binAngleLo X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) := by
          unfold binAngleLo; exact le_max_left _ _
        linarith
      have hmono : f j ≤ f (j + 1) := Real.arcsin_le_arcsin (min_le_min_left 1
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast subLeft_le_subRight X J j) 2) (Real.sqrt_nonneg _)))
      exact max_le (by linarith) hsub
    exact mul_le_mul hcoeff hdiff_le (le_max_left _ _) (by positivity)
  calc coarseAngleProfile X z₀ J n
      ≤ ∑ j ∈ Finset.range J, (1 / (boxP1 X : ℝ)) * (f (j + 1) - f j) := Finset.sum_le_sum hterm
    _ = (1 / (boxP1 X : ℝ)) * (f J - f 0) := by rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ ≤ (1 / (boxP1 X : ℝ)) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hhi : f J ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
        have hlo : 0 ≤ f 0 := Real.arcsin_nonneg.2 (le_min zero_le_one (by positivity))
        linarith [Real.pi_lt_four]
    _ = 2 / (boxP1 X : ℝ) := by ring

noncomputable def boxProfileCut (X z₀ n : ℕ) : ℝ :=
  ∑ b ∈ boxRoughs X z₀,
    if (2 * boxK0Cut X) ^ 2 + b ^ 4 < n ∧ n ≤ (2 * boxK X) ^ 2 + b ^ 4 then
      1 / Real.sqrt ((n - b ^ 4 : ℕ) : ℝ)
    else 0

noncomputable def boxProfileStrip (X z₀ n : ℕ) : ℝ :=
  ∑ b ∈ boxRoughs X z₀,
    if (2 * boxK0 X) ^ 2 + b ^ 4 < n ∧ n ≤ (2 * boxK0Cut X) ^ 2 + b ^ 4 then
      1 / Real.sqrt ((n - b ^ 4 : ℕ) : ℝ)
    else 0

lemma four_mul_boxProfileWeight_eq {X z₀ n : ℕ}
    (hK0 : boxK0 X ≤ boxK0Cut X) (hK1 : boxK0Cut X ≤ boxK X) :
    4 * boxProfileWeight X z₀ n = boxProfileCut X z₀ n + boxProfileStrip X z₀ n := by
  unfold boxProfileWeight boxProfileCut boxProfileStrip
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : (2 * boxK0 X) ^ 2 + b ^ 4 ≤ (2 * boxK0Cut X) ^ 2 + b ^ 4 := by nlinarith
  have h2 : (2 * boxK0Cut X) ^ 2 + b ^ 4 ≤ (2 * boxK X) ^ 2 + b ^ 4 := by nlinarith
  split_ifs <;> first | omega | ring

lemma sum_inv_sqrt_Icc_sq_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 (N ^ 2), (1 / Real.sqrt (k : ℝ)) ≤ 2 * (N : ℝ) := by
  have hterm : ∀ k ∈ Finset.Icc 1 (N ^ 2),
      1 / Real.sqrt (k : ℝ) ≤ 2 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have hk_pos : (0 : ℝ) < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < k))
    have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := by positivity
    have hdiff_sq : (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) = 1 := by
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_sub hk1]; ring
    have hsum_le : Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
      have : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k - 1 ≤ k))
      linarith
    rw [div_le_iff₀ hk_pos]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) by
      linarith [Real.sqrt_le_sqrt (show ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) by exact_mod_cast (by omega : k - 1 ≤ k))])
    linarith
  calc ∑ k ∈ Finset.Icc 1 (N ^ 2), (1 / Real.sqrt (k : ℝ))
      ≤ ∑ k ∈ Finset.Icc 1 (N ^ 2), 2 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 2 * ∑ j ∈ Finset.range (N ^ 2), (Real.sqrt (((j + 1 : ℕ) : ℝ)) - Real.sqrt (j : ℝ)) := by
        rw [← Finset.mul_sum]; congr 1
        refine Finset.sum_bij (fun k _ => k - 1) (fun k hk => Finset.mem_range.2 (by have := Finset.mem_Icc.1 hk; omega))
          (fun k₁ h₁ k₂ h₂ h => by have := Finset.mem_Icc.1 h₁; have := Finset.mem_Icc.1 h₂; omega)
          (fun j hj => ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hj; omega⟩, by omega⟩)
          (fun k hk => by have := (Finset.mem_Icc.1 hk).1; rw [Nat.sub_add_cancel this])
    _ = 2 * (Real.sqrt (((N ^ 2 : ℕ) : ℝ)) - Real.sqrt (0 : ℝ)) := by
        rw [Finset.sum_range_sub (fun j => Real.sqrt (j : ℝ)) (N ^ 2), Nat.cast_zero]
    _ = 2 * (N : ℝ) := by rw [Real.sqrt_zero, sub_zero, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]

lemma arcsin_sub_bounds_mvt {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v < 1) :
    (v - u) / Real.sqrt (1 - u ^ 2) ≤ Real.arcsin v - Real.arcsin u ∧
    Real.arcsin v - Real.arcsin u ≤ (v - u) / Real.sqrt (1 - v ^ 2) := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · have hcont : ContinuousOn Real.arcsin (Set.Icc u v) := Real.continuous_arcsin.continuousOn
    have hderiv : ∀ x ∈ Set.Ioo u v, HasDerivAt Real.arcsin (1 / Real.sqrt (1 - x ^ 2)) x := fun x hx =>
      Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.arcsin (fun x => 1 / Real.sqrt (1 - x ^ 2)) hlt hcont hderiv
    have hdiff : Real.arcsin v - Real.arcsin u = (v - u) / Real.sqrt (1 - ξ ^ 2) := by
      have hv_sub : v - u ≠ 0 := by linarith
      rw [eq_div_iff hv_sub] at hslope
      linarith [show (1 / Real.sqrt (1 - ξ ^ 2)) * (v - u) = (v - u) / Real.sqrt (1 - ξ ^ 2) by ring]
    rw [hdiff]
    have h1 : 0 < 1 - v ^ 2 := by nlinarith only [hu0, huv, hv1]
    have h2 : 1 - v ^ 2 ≤ 1 - ξ ^ 2 := by nlinarith only [hu0, hξ.1, hξ.2, hv1]
    have h3 : 1 - ξ ^ 2 ≤ 1 - u ^ 2 := by nlinarith only [hu0, hξ.1, hξ.2, hv1]
    exact ⟨div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt h3),
      div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.2 h1) (Real.sqrt_le_sqrt h2)⟩


lemma card_divisors_le_two_pow_of_rough {X z₁ R m : ℕ}
    (hm1 : 1 ≤ m) (hmX : m ≤ X) (hz1 : 3 ≤ z₁) (hX_lt : X < z₁ ^ R)
    (hrough : ∀ p : ℕ, Nat.Prime p → p < z₁ → ¬ p ∣ m) :
    m.divisors.card ≤ 2 ^ R := by
  have hm0 : m ≠ 0 := by omega
  have hsum_le : ∑ p ∈ m.primeFactors, m.factorization p ≤ R := by
    by_contra hgt; push Not at hgt
    have hpow : z₁ ^ (∑ p ∈ m.primeFactors, m.factorization p) ≤ m := by
      calc z₁ ^ (∑ p ∈ m.primeFactors, m.factorization p)
          = ∏ p ∈ m.primeFactors, z₁ ^ (m.factorization p) := (Finset.prod_pow_eq_pow_sum _ _ _).symm
        _ ≤ ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := Finset.prod_le_prod fun p hp => by
            have hpr := (Nat.mem_primeFactors.1 hp).1
            have hpd := (Nat.mem_primeFactors.1 hp).2.1
            have hp_ge : z₁ ≤ p := by by_contra hlt; push Not at hlt; exact hrough p hpr hlt hpd
            exact Nat.pow_le_pow_left hp_ge _
        _ = m := by
            have hfac := Nat.prod_factorization_pow_eq_self hm0
            simpa only [Finsupp.prod, Nat.support_factorization] using hfac
    have hR : z₁ ^ R ≤ z₁ ^ (∑ p ∈ m.primeFactors, m.factorization p) := Nat.pow_le_pow_right (by omega) hgt.le
    omega
  have hcard_eq : m.divisors.card = ∏ p ∈ m.primeFactors, (m.factorization p + 1) := by
    rw [Nat.card_divisors hm0]
  rw [hcard_eq]
  calc ∏ p ∈ m.primeFactors, (m.factorization p + 1)
      ≤ ∏ p ∈ m.primeFactors, 2 ^ (m.factorization p) := Finset.prod_le_prod fun p _ => Nat.lt_two_pow_self
    _ = 2 ^ (∑ p ∈ m.primeFactors, m.factorization p) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hsum_le


lemma card_nonSqf_rough_Icc_le {N z₁ : ℕ} (hz1 : 3 ≤ z₁) :
    (((Finset.Icc 1 N).filter (fun m => ¬ Squarefree m ∧ ∀ p : ℕ, Nat.Prime p → p < z₁ → ¬ p ∣ m)).card : ℝ) ≤
      2 * (N : ℝ) / (z₁ : ℝ) := by
  set Bad := (Finset.Icc 1 N).filter (fun m => ¬ Squarefree m ∧ ∀ p : ℕ, Nat.Prime p → p < z₁ → ¬ p ∣ m)
  set P := (Finset.Icc z₁ (Nat.sqrt N)).filter Nat.Prime
  have hsub : Bad ⊆ P.biUnion (fun p => (Finset.Icc 1 (N / p ^ 2)).image (fun q => p ^ 2 * q)) := by
    intro m hm
    rcases Finset.mem_filter.1 hm with ⟨hmI, hnsqf, hrough⟩
    rcases Finset.mem_Icc.1 hmI with ⟨hm1, hmN⟩
    have hex : ∃ p : ℕ, Nat.Prime p ∧ p ^ 2 ∣ m := by
      rw [Nat.squarefree_iff_prime_squarefree] at hnsqf; push Not at hnsqf
      rcases hnsqf with ⟨p, hp, hpp⟩; exact ⟨p, hp, by simpa [sq] using hpp⟩
    rcases hex with ⟨p, hp, hp2⟩
    have hp_ge : z₁ ≤ p := by
      by_contra hlt; push Not at hlt
      exact hrough p hp hlt (dvd_trans (dvd_pow_self p (by norm_num)) hp2)
    have hp2_le : p ^ 2 ≤ N := (Nat.le_of_dvd (by omega) hp2).trans hmN
    have hp_le : p ≤ Nat.sqrt N := Nat.le_sqrt.2 (by simpa [sq] using hp2_le)
    rcases hp2 with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by rcases Nat.eq_zero_or_pos q with rfl | h; simp at hq; omega; exact h
    have hq_le : q ≤ N / p ^ 2 := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (pow_ne_zero 2 hp.ne_zero))).2 (by rw [mul_comm, ← hq]; exact hmN)
    exact Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp_ge, hp_le⟩, hp⟩,
      Finset.mem_image.2 ⟨q, Finset.mem_Icc.2 ⟨hq1, hq_le⟩, hq.symm⟩⟩
  have hcard : Bad.card ≤ ∑ p ∈ Finset.Icc z₁ (Nat.sqrt N), N / p ^ 2 := by
    calc Bad.card ≤ (P.biUnion (fun p => (Finset.Icc 1 (N / p ^ 2)).image (fun q => p ^ 2 * q))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ P, ((Finset.Icc 1 (N / p ^ 2)).image (fun q => p ^ 2 * q)).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ P, (Finset.Icc 1 (N / p ^ 2)).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = ∑ p ∈ P, (N / p ^ 2) := Finset.sum_congr rfl fun p _ => by rw [Nat.card_Icc]; simp
      _ ≤ ∑ p ∈ Finset.Icc z₁ (Nat.sqrt N), N / p ^ 2 := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsum_inv : ∑ p ∈ Finset.Icc z₁ (Nat.sqrt N), (1 / (p : ℝ) ^ 2) ≤ 2 / (z₁ : ℝ) := by
    by_cases hem : Nat.sqrt N < z₁
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    · push Not at hem
      have hterm : ∀ p ∈ Finset.Icc z₁ (Nat.sqrt N),
          1 / (p : ℝ) ^ 2 ≤ 1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ) := fun p hp => by
        have hp3 : 3 ≤ p := le_trans hz1 (Finset.mem_Icc.1 hp).1
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
        have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
        have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
        have hsub : 1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ) = 1 / (((p - 1 : ℕ) : ℝ) * (p : ℝ)) := by
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
          field_simp [hp_pos.ne', (by linarith only [hp_gt1] : (p : ℝ) - 1 ≠ 0)]; ring
        rw [hsub]
        exact one_div_le_one_div_of_le (by positivity) (by
          rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : p - 1 ≤ p)) hp_pos.le)
      have htel : ∑ p ∈ Finset.Icc z₁ (Nat.sqrt N), (1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ)) =
          1 / ((z₁ - 1 : ℕ) : ℝ) - 1 / ((Nat.sqrt N : ℕ) : ℝ) := by
        set K := Nat.sqrt N - z₁ + 1
        have hbij : ∑ p ∈ Finset.Icc z₁ (Nat.sqrt N), (1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ)) =
            ∑ i ∈ Finset.range K, (1 / (((z₁ - 1 + i : ℕ) : ℝ)) - 1 / (((z₁ - 1 + (i + 1) : ℕ) : ℝ))) := by
          refine Finset.sum_bij (fun p _ => p - z₁)
            (fun p hp => Finset.mem_range.2 (by rcases Finset.mem_Icc.1 hp with ⟨h1, h2⟩; omega))
            (fun p₁ h1 p₂ h2 heq => by rcases Finset.mem_Icc.1 h1 with ⟨a1, _⟩; rcases Finset.mem_Icc.1 h2 with ⟨a2, _⟩; omega)
            (fun i hi => ⟨z₁ + i, Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hi; omega⟩, by omega⟩)
            (fun p hp => by
              rcases Finset.mem_Icc.1 hp with ⟨h1, _⟩
              have e1 : z₁ - 1 + (p - z₁) = p - 1 := by omega
              have e2 : z₁ - 1 + (p - z₁ + 1) = p := by omega
              rw [e1, e2])
        rw [hbij]
        have hsub := Finset.sum_range_sub' (fun i => 1 / (((z₁ - 1 + i : ℕ) : ℝ))) K
        have e0 : z₁ - 1 + 0 = z₁ - 1 := by omega
        have eK : z₁ - 1 + K = Nat.sqrt N := by omega
        rw [hsub, e0, eK]
      have h2z : 1 / ((z₁ - 1 : ℕ) : ℝ) ≤ 2 / (z₁ : ℝ) := by
        have h1 : (z₁ : ℝ) ≤ 2 * ((z₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : z₁ ≤ 2 * (z₁ - 1))
        rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < z₁ - 1)) (by exact_mod_cast (by omega : 0 < z₁))]
        linarith
      calc ∑ p ∈ Finset.Icc z₁ (Nat.sqrt N), (1 / (p : ℝ) ^ 2)
          ≤ ∑ p ∈ Finset.Icc z₁ (Nat.sqrt N), (1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ)) := Finset.sum_le_sum hterm
        _ = 1 / ((z₁ - 1 : ℕ) : ℝ) - 1 / ((Nat.sqrt N : ℕ) : ℝ) := htel
        _ ≤ 1 / ((z₁ - 1 : ℕ) : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / ((Nat.sqrt N : ℕ) : ℝ) by positivity]
        _ ≤ 2 / (z₁ : ℝ) := h2z
  calc (Bad.card : ℝ) ≤ ((∑ p ∈ Finset.Icc z₁ (Nat.sqrt N), N / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = ∑ p ∈ Finset.Icc z₁ (Nat.sqrt N), ((N / p ^ 2 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∑ p ∈ Finset.Icc z₁ (Nat.sqrt N), (N : ℝ) * (1 / (p : ℝ) ^ 2) := Finset.sum_le_sum fun p _ => by
        have h1 : ((N / p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
        simpa [Nat.cast_pow, div_eq_mul_inv] using h1
    _ = (N : ℝ) * ∑ p ∈ Finset.Icc z₁ (Nat.sqrt N), (1 / (p : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ (N : ℝ) * (2 / (z₁ : ℝ)) := mul_le_mul_of_nonneg_left hsum_inv (Nat.cast_nonneg _)
    _ = 2 * (N : ℝ) / (z₁ : ℝ) := by ring


end CoarseAngleVsBoxProfile

end

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
