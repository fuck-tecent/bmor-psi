import Mathlib
import Conjectures.TriangleLogSaving.Lc1.BuchstabNumeric
import Conjectures.TriangleLogSaving.Lc1.RoughDensity

namespace Conjectures.TriangleLogSaving.Lc1Aux

open Filter Finset MeasureTheory Set
open scoped Topology

noncomputable section

private lemma integral_inv_add_one {a b : ℝ} (ha : 0 < a + 1) (hab : a ≤ b) :
    (∫ t in a..b, (1 : ℝ) / (t + 1)) = Real.log ((b + 1) / (a + 1)) := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x : ℝ => Real.log (x + 1)) ((1 : ℝ) / (t + 1)) t := by
    intro t ht
    have ht1 : 0 < t + 1 := by
      rw [Set.uIcc_of_le hab] at ht; linarith [ht.1]
    have hadd : HasDerivAt (fun x : ℝ => x + 1) 1 t := (hasDerivAt_id t).add_const (1 : ℝ)
    have h1 := (Real.hasDerivAt_log ht1.ne').comp t hadd
    have heq : (t + 1)⁻¹ * 1 = (1 : ℝ) / (t + 1) := by simp [one_div]
    exact heq ▸ h1
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (t + 1)) volume a b := by
    have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (t + 1)) (Icc a b) :=
      continuousOn_const.div (continuousOn_id.add continuousOn_const)
        (fun t ht => (by linarith [ht.1] : (0 : ℝ) < t + 1).ne')
    exact hcont.intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      ← Real.log_div (by linarith) ha.ne']

private lemma cell_riemann_bounds {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    let Lab := Real.log ((b + 1) / (a + 1))
    let Iab := ∫ t in a..b, Fbuch t / t
    0 ≤ Lab ∧ Lab ≤ (b - a) / 2 ∧
    Fbuch a * ((b + 1) / b) * Lab ≤ Iab ∧
    Iab ≤ Fbuch b * ((a + 1) / a) * Lab ∧
    Fbuch b * ((a + 1) / a) - Fbuch a * ((b + 1) / b) ≤ 3 * (b - a) := by
  intro Lab Iab
  have hI_log : Lab = ∫ t in a..b, (1 : ℝ) / (t + 1) := (integral_inv_add_one (by linarith) hab).symm
  have hint_inv : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (t + 1)) volume a b := by
    have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (t + 1)) (Icc a b) :=
      continuousOn_const.div (continuousOn_id.add continuousOn_const)
        (fun t ht => (by linarith [ht.1] : (0 : ℝ) < t + 1).ne')
    exact hcont.intervalIntegrable_of_Icc hab
  have hLab_nn : 0 ≤ Lab := by
    rw [hI_log]
    exact intervalIntegral.integral_nonneg hab fun t ht => by
      have htp : (0 : ℝ) < t + 1 := by linarith [ht.1]
      positivity
  have hLab_le : Lab ≤ (b - a) / 2 := by
    rw [hI_log]
    have hpt : ∀ t ∈ Icc a b, (1 : ℝ) / (t + 1) ≤ 1 / 2 := fun t ht =>
      one_div_le_one_div_of_le (by norm_num) (by linarith [ht.1])
    have hm := intervalIntegral.integral_mono_on hab hint_inv intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have hlo : Fbuch a * ((b + 1) / b) * Lab ≤ Iab := by
    dsimp only [Iab]
    rw [hI_log, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (hint_inv.const_mul _)
      (Fbuch_div_intervalIntegrable ha (ha.trans hab)) fun t ht => ?_
    have hFa_le : Fbuch a ≤ Fbuch t := Fbuch_mono ha (ha.trans ht.1) ht.1
    have hrat : (b + 1) / b ≤ (t + 1) / t := by
      have h1 : (b + 1) / b = 1 + 1 / b := by field_simp [(by linarith : b ≠ 0)]
      have h2 : (t + 1) / t = 1 + 1 / t := by field_simp [(by linarith [ht.1] : t ≠ 0)]
      rw [h1, h2]
      linarith [one_div_le_one_div_of_le (by linarith [ht.1] : 0 < t) ht.2]
    have hmul : Fbuch a * ((b + 1) / b) ≤ Fbuch t * ((t + 1) / t) :=
      mul_le_mul hFa_le hrat (div_nonneg (by linarith) (by linarith)) (by linarith [(Fbuch_bounds (ha.trans ht.1)).1])
    have heq : Fbuch t * ((t + 1) / t) * ((1 : ℝ) / (t + 1)) = Fbuch t / t := by
      field_simp [(by linarith [ht.1] : t ≠ 0), (by linarith [ht.1] : t + 1 ≠ 0)]
    calc
      Fbuch a * ((b + 1) / b) * ((1 : ℝ) / (t + 1))
        ≤ Fbuch t * ((t + 1) / t) * ((1 : ℝ) / (t + 1)) :=
          mul_le_mul_of_nonneg_right hmul (div_nonneg zero_le_one (by linarith [ht.1]))
      _ = Fbuch t / t := heq
  have hhi : Iab ≤ Fbuch b * ((a + 1) / a) * Lab := by
    dsimp only [Iab]
    rw [hI_log, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab
      (Fbuch_div_intervalIntegrable ha (ha.trans hab)) (hint_inv.const_mul _) fun t ht => ?_
    have hFt_le : Fbuch t ≤ Fbuch b := Fbuch_mono (ha.trans ht.1) (ha.trans hab) ht.2
    have hrat : (t + 1) / t ≤ (a + 1) / a := by
      have h1 : (t + 1) / t = 1 + 1 / t := by field_simp [(by linarith [ht.1] : t ≠ 0)]
      have h2 : (a + 1) / a = 1 + 1 / a := by field_simp [(by linarith : a ≠ 0)]
      rw [h1, h2]
      linarith [one_div_le_one_div_of_le (by linarith : 0 < a) ht.1]
    have hmul : Fbuch t * ((t + 1) / t) ≤ Fbuch b * ((a + 1) / a) :=
      mul_le_mul hFt_le hrat (div_nonneg (by linarith [ht.1]) (by linarith [ht.1])) (by linarith [(Fbuch_bounds (ha.trans hab)).1])
    have heq : Fbuch t * ((t + 1) / t) * ((1 : ℝ) / (t + 1)) = Fbuch t / t := by
      field_simp [(by linarith [ht.1] : t ≠ 0), (by linarith [ht.1] : t + 1 ≠ 0)]
    calc
      Fbuch t / t = Fbuch t * ((t + 1) / t) * ((1 : ℝ) / (t + 1)) := heq.symm
      _ ≤ Fbuch b * ((a + 1) / a) * ((1 : ℝ) / (t + 1)) :=
          mul_le_mul_of_nonneg_right hmul (div_nonneg zero_le_one (by linarith [ht.1]))
  have hgap : Fbuch b * ((a + 1) / a) - Fbuch a * ((b + 1) / b) ≤ 3 * (b - a) := by
    have hlip := (Fbuch_lipschitz ha hab).2
    have hFa := Fbuch_bounds ha
    have ha1 : (a + 1) / a ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hdiff_rat : (a + 1) / a - (b + 1) / b = (b - a) / (a * b) := by
      field_simp [(by linarith : a ≠ 0), (by linarith : b ≠ 0)]; ring
    have hterm1 : (Fbuch b - Fbuch a) * ((a + 1) / a) ≤ 2 * (b - a) := by
      have h1 : (Fbuch b - Fbuch a) * ((a + 1) / a) ≤ (b - a) * 2 :=
        mul_le_mul hlip ha1 (div_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    have hterm2 : Fbuch a * ((a + 1) / a - (b + 1) / b) ≤ b - a := by
      rw [hdiff_rat]
      have h1 : Fbuch a * ((b - a) / (a * b)) ≤ a * ((b - a) / (a * b)) :=
        mul_le_mul_of_nonneg_right hFa.2 (div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
      have h2 : a * ((b - a) / (a * b)) = (b - a) / b := by
        field_simp [(by linarith : a ≠ 0), (by linarith : b ≠ 0)]
      have h3 : (b - a) / b ≤ b - a := div_le_self (by linarith) (by linarith)
      linarith
    linarith
  exact ⟨hLab_nn, hLab_le, hlo, hhi, hgap⟩

private lemma primeBand_split {A B C : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hBC : B ≤ C) :
    primeBand A C = primeBand A B ∪ primeBand B C ∧ Disjoint (primeBand A B) (primeBand B C) := by
  have hB : 0 ≤ B := hA.trans hAB
  have hC : 0 ≤ C := hB.trans hBC
  constructor
  · ext p
    rw [Finset.mem_union, mem_primeBand hA hC, mem_primeBand hA hB, mem_primeBand hB hC]
    constructor
    · rintro ⟨hp, h1, h2⟩
      by_cases hle : (p : ℝ) ≤ B
      · exact Or.inl ⟨hp, h1, hle⟩
      · exact Or.inr ⟨hp, lt_of_not_ge hle, h2⟩
    · rintro (⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩)
      · exact ⟨hp, h1, h2.trans hBC⟩
      · exact ⟨hp, hAB.trans_lt h1, h2⟩
  · refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    have hp1 := ((mem_primeBand hA hB).mp h1).2.2
    have hp2 := ((mem_primeBand hB hC).mp h2).2.1
    linarith

private lemma sum_primeBand_grid {X : ℝ} (hX : 1 ≤ X) (s : ℕ → ℝ) (g : ℕ → ℝ) :
    ∀ n : ℕ, (∀ j ≤ n, 0 < s j) → (∀ j < n, s j ≤ s (j + 1)) →
      ∑ p ∈ primeBand (X ^ (1 / (s n + 1))) (X ^ (1 / (s 0 + 1))), g p =
        ∑ j ∈ Finset.range n,
          ∑ p ∈ primeBand (X ^ (1 / (s (j + 1) + 1))) (X ^ (1 / (s j + 1))), g p := by
  intro n
  induction n with
  | zero =>
    intro _ _
    simp only [Finset.range_zero, Finset.sum_empty]
    have hempty : primeBand (X ^ (1 / (s 0 + 1))) (X ^ (1 / (s 0 + 1))) = ∅ := by
      ext p
      rw [mem_primeBand (by positivity) (by positivity)]
      simp only [Finset.notMem_empty, iff_false]
      rintro ⟨_, h1, h2⟩; linarith
    rw [hempty, Finset.sum_empty]
  | succ n ih =>
    intro hpos hmono
    have hsn : 0 < s n := hpos n (Nat.le_succ n)
    have hsn1 : 0 < s (n + 1) := hpos (n + 1) le_rfl
    have hs0 : 0 < s 0 := hpos 0 (Nat.zero_le _)
    have hs0n : s 0 ≤ s n := by
      have : ∀ m ≤ n, s 0 ≤ s m := by
        intro m
        induction m with
        | zero => intro _; exact le_rfl
        | succ m ihm => intro hm; exact (ihm (by omega)).trans (hmono m (by omega))
      exact this n le_rfl
    have hA_le_B : X ^ (1 / (s (n + 1) + 1)) ≤ X ^ (1 / (s n + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hX
        (one_div_le_one_div_of_le (by linarith) (by linarith [hmono n (Nat.lt_succ_self n)]))
    have hB_le_C : X ^ (1 / (s n + 1)) ≤ X ^ (1 / (s 0 + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hX
        (one_div_le_one_div_of_le (by linarith) (by linarith))
    obtain ⟨hunion, hdisj⟩ := primeBand_split (by positivity) hA_le_B hB_le_C
    rw [hunion, Finset.sum_union hdisj, Finset.sum_range_succ,
        ih (fun j hj => hpos j (hj.trans (Nat.le_succ n))) (fun j hj => hmono j (hj.trans (Nat.lt_succ_self n)))]
    rw [add_comm]

private lemma PhiOdd_high_prime_bound {X X₁ δ₁ : ℝ} (hX : 16 ≤ X) (hX₁ : X₁ ≤ X ^ (1 / 2 : ℝ))
    (hPnt : ∀ y : ℝ, X₁ ≤ y → (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ 2 * y / Real.log y)
    (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1 / 10) {p : ℕ}
    (hp : p ∈ primeBand (X ^ (1 / (2 + δ₁))) (X ^ (1 / 2 : ℝ))) :
    (PhiOdd (X / (p : ℝ)) (Real.log (X / (p : ℝ)) / Real.log (p : ℝ)) : ℝ) ≤
      4 * (X / Real.log X) * (1 / (p : ℝ)) := by
  obtain ⟨hpr, hplo, hphi⟩ := (mem_primeBand (by positivity) (by positivity)).mp hp
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
  have hXp_ge_sq : X ^ (1 / 2 : ℝ) ≤ X / (p : ℝ) := by
    have hsq : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    rw [le_div_iff₀ hp_pos]
    calc
      X ^ (1 / 2 : ℝ) * (p : ℝ) ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hphi (by positivity)
      _ = X := hsq
  have hXp_ge4 : 4 ≤ X / (p : ℝ) := by
    have h4 : (4 : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by norm_num) hX (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h2 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    exact h4.trans hXp_ge_sq
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := lt_of_le_of_lt (Real.one_le_rpow (by linarith) (by positivity)) hplo
  have hrp : (X / (p : ℝ)) ^ (1 / (Real.log (X / (p : ℝ)) / Real.log (p : ℝ))) = (p : ℝ) := by
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
    have hlogXp : 0 < Real.log (X / (p : ℝ)) := Real.log_pos (by linarith)
    rw [Real.rpow_def_of_pos (by linarith), one_div_div,
        mul_div_cancel₀ _ hlogXp.ne', Real.exp_log hp_pos]
  have hXp_lt_p2 : X / (p : ℝ) < (p : ℝ) ^ 2 := by
    have hp3 : X < (p : ℝ) ^ 3 := by
      have h1 : (X ^ (1 / (2 + δ₁))) ^ 3 < (p : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hplo (by positivity) (by norm_num : 3 ≠ 0)
      have h2 : X ≤ (X ^ (1 / (2 + δ₁))) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        have hexp : (1 : ℝ) ≤ 1 / (2 + δ₁) * 3 := by
          rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X) hexp
      exact lt_of_le_of_lt h2 h1
    rw [div_lt_iff₀ hp_pos]
    linarith [show (p : ℝ) ^ 2 * (p : ℝ) = (p : ℝ) ^ 3 by ring]
  have hsub : oddRough (X / (p : ℝ)) (Real.log (X / (p : ℝ)) / Real.log (p : ℝ)) ⊆
      Nat.primesLE ⌊X / (p : ℝ)⌋₊ := by
    intro m hm
    obtain ⟨hmlo, hmhi, _, hmf⟩ := (mem_oddRough (by linarith)).mp hm
    rw [hrp] at hmf
    rw [Nat.mem_primesLE, Nat.le_floor_iff (by linarith)]
    refine ⟨hmhi, ?_⟩
    by_contra hnp
    have hm2 : 2 ≤ m := by
      have : (2 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this.le
    have hsq : (m.minFac : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast Nat.minFac_sq_le_self (by omega) hnp
    have hsq_gt : (p : ℝ) ^ 2 < (m.minFac : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hmf hp_pos.le (by norm_num : 2 ≠ 0)
    linarith
  have hcard : (PhiOdd (X / (p : ℝ)) (Real.log (X / (p : ℝ)) / Real.log (p : ℝ)) : ℝ) ≤
      (Nat.primeCounting ⌊X / (p : ℝ)⌋₊ : ℝ) := by
    unfold PhiOdd
    have hc := (Finset.card_le_card hsub).trans_eq (Nat.primesLE_card_eq_primeCounting _)
    exact_mod_cast hc
  have hpi := hPnt (X / (p : ℝ)) (hX₁.trans hXp_ge_sq)
  have hlogXp_ge : (1 / 2 : ℝ) * Real.log X ≤ Real.log (X / (p : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hXp_ge_sq
    rw [Real.log_rpow (by linarith)] at h1
    exact h1
  calc
    (PhiOdd (X / (p : ℝ)) (Real.log (X / (p : ℝ)) / Real.log (p : ℝ)) : ℝ)
      ≤ 2 * (X / (p : ℝ)) / Real.log (X / (p : ℝ)) := hcard.trans hpi
    _ ≤ 2 * (X / (p : ℝ)) / ((1 / 2 : ℝ) * Real.log X) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlogXp_ge
    _ = 4 * (X / Real.log X) * (1 / (p : ℝ)) := by
        field_simp [hlogX.ne', hp_pos.ne']
        norm_num

private lemma exists_uniform_grid_X0 (K : ℕ) (s : ℕ → ℝ) (η : ℝ) (hη : 0 < η)
    (hpos : ∀ j ≤ K, 0 < s j) (hlt : ∀ j < K, s j < s (j + 1)) :
    ∃ Xc : ℝ, 16 ≤ Xc ∧ ∀ X : ℝ, Xc ≤ X → ∀ j < K,
      |(∑ p ∈ primeBand (X ^ (1 / (s (j + 1) + 1))) (X ^ (1 / (s j + 1))), (1 : ℝ) / (p : ℝ)) -
        Real.log ((s (j + 1) + 1) / (s j + 1))| ≤ η := by
  induction K with
  | zero => exact ⟨16, le_rfl, fun _ _ j hj => by omega⟩
  | succ K ih =>
    obtain ⟨Xc1, hXc1, h1⟩ := ih (fun j hj => hpos j (hj.trans (Nat.le_succ K)))
      (fun j hj => hlt j (hj.trans (Nat.lt_succ_self K)))
    have hα : 0 < 1 / (s (K + 1) + 1) := by have := hpos (K + 1) le_rfl; positivity
    have hαβ : 1 / (s (K + 1) + 1) < 1 / (s K + 1) :=
      one_div_lt_one_div_of_lt (by linarith [hpos K (Nat.le_succ K)]) (by linarith [hlt K (Nat.lt_succ_self K)])
    have ht := (Metric.tendsto_atTop.mp (sum_inv_primes_pow_tendsto hα hαβ)) η hη
    obtain ⟨Xc2, hXc2⟩ := ht
    refine ⟨max Xc1 Xc2, hXc1.trans (le_max_left _ _), fun X hX j hj => ?_⟩
    by_cases hjK : j < K
    · exact h1 X ((le_max_left _ _).trans hX) j hjK
    · have rflj : j = K := by omega
      subst rflj
      have hdist := hXc2 X ((le_max_right _ _).trans hX)
      rw [Real.dist_eq] at hdist
      have hrat : (1 / (s j + 1)) / (1 / (s (j + 1) + 1)) = (s (j + 1) + 1) / (s j + 1) := by
        field_simp [(by linarith [hpos j (Nat.le_succ j)] : s j + 1 ≠ 0),
          (by linarith [hpos (j + 1) le_rfl] : s (j + 1) + 1 ≠ 0)]
      rw [hrat] at hdist
      exact hdist.le

private lemma log_div_rpow_small {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → 4 * Real.log X / X ^ α ≤ ε := by
  have ht : Tendsto (fun X : ℝ => 4 * Real.log X / X ^ α) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
    have h2 := h1.const_mul (4 : ℝ)
    simp only [mul_zero] at h2
    refine h2.congr fun X => by ring
  obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp ht) ε hε
  refine ⟨max 16 X₀, le_max_left _ _, fun X hX => ?_⟩
  have h1 := hX₀ X ((le_max_right _ _).trans hX)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    have : 16 ≤ X := (le_max_left _ _).trans hX
    have : 0 < Real.log X := Real.log_pos (by linarith)
    positivity)] at h1
  exact h1.le

private lemma cell_prime_ratio_bounds {X a b ε₁ : ℝ} (hX : 16 ≤ X) (ha : 1 ≤ a) (hab : a ≤ b)
    (_hε₁ : 0 < ε₁) {p : ℕ} (hp : p ∈ primeBand (X ^ (1 / (b + 1))) (X ^ (1 / (a + 1))))
    (hIH : |(PhiOdd (X / (p : ℝ)) (Real.log (X / (p : ℝ)) / Real.log (p : ℝ)) : ℝ) /
              ((X / (p : ℝ)) / (2 * Real.log (X / (p : ℝ)))) -
            Fbuch (Real.log (X / (p : ℝ)) / Real.log (p : ℝ))| ≤ ε₁) :
    (Fbuch a - ε₁) * ((b + 1) / b) * (1 / (p : ℝ)) ≤
      (PhiOdd (X / (p : ℝ)) (Real.log (X / (p : ℝ)) / Real.log (p : ℝ)) : ℝ) /
        (X / (2 * Real.log X)) ∧
    (PhiOdd (X / (p : ℝ)) (Real.log (X / (p : ℝ)) / Real.log (p : ℝ)) : ℝ) /
        (X / (2 * Real.log X)) ≤
      (Fbuch b + ε₁) * ((a + 1) / a) * (1 / (p : ℝ)) := by
  obtain ⟨_, hplo, hphi⟩ := (mem_primeBand (by positivity) (by positivity)).mp hp
  have hp_gt1 : (1 : ℝ) < (p : ℝ) :=
    lt_of_le_of_lt (Real.one_le_rpow (by linarith) (div_nonneg zero_le_one (by linarith))) hplo
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hlog_lo : Real.log X / (b + 1) < Real.log (p : ℝ) := by
    have h1 := Real.log_lt_log (by positivity) hplo
    rw [Real.log_rpow (by linarith), one_div_mul_eq_div] at h1
    exact h1
  have hlog_hi : Real.log (p : ℝ) ≤ Real.log X / (a + 1) := by
    have h1 := Real.log_le_log hp_pos hphi
    rw [Real.log_rpow (by linarith), one_div_mul_eq_div] at h1
    exact h1
  set t := Real.log (X / (p : ℝ)) / Real.log (p : ℝ)
  have ht_eq : t = Real.log X / Real.log (p : ℝ) - 1 := by
    dsimp only [t]
    rw [Real.log_div (by linarith) hp_pos.ne', sub_div, div_self hlogp.ne']
  have hta : a ≤ t := by
    rw [ht_eq]
    have h1 : a + 1 ≤ Real.log X / Real.log (p : ℝ) := by
      rw [le_div_iff₀ hlogp]
      have h2 := (le_div_iff₀ (by linarith : 0 < a + 1)).mp hlog_hi
      linarith
    linarith
  have htb : t ≤ b := by
    rw [ht_eq]
    have h1 : Real.log X / Real.log (p : ℝ) < b + 1 := by
      rw [div_lt_iff₀ hlogp]
      have h2 := (div_lt_iff₀ (by linarith : 0 < b + 1)).mp hlog_lo
      linarith
    linarith
  have hlogXp_pos : 0 < Real.log (X / (p : ℝ)) := by
    have : 0 < t * Real.log (p : ℝ) := mul_pos (by linarith) hlogp
    dsimp only [t] at this
    rwa [div_mul_cancel₀ _ hlogp.ne'] at this
  have hlog_ratio : Real.log X / Real.log (X / (p : ℝ)) = (t + 1) / t := by
    have h1 : Real.log X = (t + 1) * Real.log (p : ℝ) := by
      rw [ht_eq]; field_simp [hlogp.ne']; ring
    have h2 : Real.log (X / (p : ℝ)) = t * Real.log (p : ℝ) := by
      dsimp only [t]; rw [div_mul_cancel₀ _ hlogp.ne']
    rw [h1, h2, mul_div_mul_right _ _ hlogp.ne']
  have hrew : (PhiOdd (X / (p : ℝ)) t : ℝ) / (X / (2 * Real.log X)) =
      ((PhiOdd (X / (p : ℝ)) t : ℝ) / ((X / (p : ℝ)) / (2 * Real.log (X / (p : ℝ))))) *
        ((t + 1) / t) * (1 / (p : ℝ)) := by
    rw [← hlog_ratio]
    field_simp [(by linarith : X ≠ 0), hp_pos.ne', hlogX.ne', hlogXp_pos.ne']
  rw [hrew]
  rw [abs_le] at hIH
  have hF_lo : Fbuch a ≤ Fbuch t := Fbuch_mono ha (ha.trans hta) hta
  have hF_hi : Fbuch t ≤ Fbuch b := Fbuch_mono (ha.trans hta) (ha.trans hab) htb
  have hrat_lo : (b + 1) / b ≤ (t + 1) / t := by
    have h1 : (b + 1) / b = 1 + 1 / b := by field_simp [(by linarith : b ≠ 0)]
    have h2 : (t + 1) / t = 1 + 1 / t := by field_simp [(by linarith : t ≠ 0)]
    rw [h1, h2]; linarith [one_div_le_one_div_of_le (by linarith : 0 < t) htb]
  have hrat_hi : (t + 1) / t ≤ (a + 1) / a := by
    have h1 : (t + 1) / t = 1 + 1 / t := by field_simp [(by linarith : t ≠ 0)]
    have h2 : (a + 1) / a = 1 + 1 / a := by field_simp [(by linarith : a ≠ 0)]
    rw [h1, h2]; linarith [one_div_le_one_div_of_le (by linarith : 0 < a) hta]
  have hnn : 0 ≤ (PhiOdd (X / (p : ℝ)) t : ℝ) / ((X / (p : ℝ)) / (2 * Real.log (X / (p : ℝ)))) := by
    positivity
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    by_cases hneg : Fbuch a - ε₁ ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg (div_nonneg (by linarith) (by linarith))).trans
        (mul_nonneg hnn (div_nonneg (by linarith) (by linarith)))
    · exact mul_le_mul (by linarith) hrat_lo (div_nonneg (by linarith) (by linarith)) (by linarith)
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul (by linarith) hrat_hi (div_nonneg (by linarith) (by linarith))
      (by linarith [(Fbuch_bounds (ha.trans hab)).1])

private lemma integral_Fbuch_div_grid (s : ℕ → ℝ) (n : ℕ) (hge : ∀ j ≤ n, 1 ≤ s j) :
    (∫ t in s 0..s n, Fbuch t / t) =
      ∑ j ∈ Finset.range n, ∫ t in s j..s (j + 1), Fbuch t / t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih (fun j hj => hge j (hj.trans (Nat.le_succ n)))]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (Fbuch_div_intervalIntegrable (hge 0 (Nat.zero_le _)) (hge n (Nat.le_succ n)))
      (Fbuch_div_intervalIntegrable (hge n (Nat.le_succ n)) (hge (n + 1) le_rfl))).symm

private lemma cell_IH_bounds {X X_ih δ₁ ε₁ a b Bmax : ℝ}
    (hX16 : 16 ≤ X) (hXih_sqrt : X_ih ≤ X ^ (1 / 2 : ℝ))
    (hδ₁_pos : 0 < δ₁) (hε₁_pos : 0 < ε₁)
    (ha : 1 + δ₁ ≤ a) (hab : a ≤ b) (hb_le : b ≤ Bmax)
    (hIH : ∀ Y : ℝ, X_ih ≤ Y → ∀ t : ℝ, 1 + δ₁ ≤ t → t ≤ Bmax →
      |(PhiOdd Y t : ℝ) / (Y / (2 * Real.log Y)) - Fbuch t| ≤ ε₁)
    {p : ℕ} (hp : p ∈ primeBand (X ^ (1 / (b + 1))) (X ^ (1 / (a + 1)))) :
    (Fbuch a - ε₁) * ((b + 1) / b) * (1 / (p : ℝ)) ≤
      (PhiOdd (X / (p : ℝ)) (Real.log (X / (p : ℝ)) / Real.log (p : ℝ)) : ℝ) /
        (X / (2 * Real.log X)) ∧
    (PhiOdd (X / (p : ℝ)) (Real.log (X / (p : ℝ)) / Real.log (p : ℝ)) : ℝ) /
        (X / (2 * Real.log X)) ≤
      (Fbuch b + ε₁) * ((a + 1) / a) * (1 / (p : ℝ)) := by
  obtain ⟨_, hplo, hphi⟩ := (mem_primeBand (by positivity) (by positivity)).mp hp
  have h1 : (p : ℝ) ≤ X ^ (1 / 2 : ℝ) := hphi.trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (one_div_le_one_div_of_le zero_lt_two (by linarith)))
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_le_of_lt (by positivity) hplo
  have hXp_ge_ih : X_ih ≤ X / (p : ℝ) := by
    have hsq : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have h2 : X ^ (1 / 2 : ℝ) ≤ X / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      have hnn : 0 ≤ X ^ (1 / 2 : ℝ) := by positivity
      nlinarith only [hsq, h1, hnn]
    exact hXih_sqrt.trans h2
  have hp_gt1 : (1 : ℝ) < (p : ℝ) :=
    lt_of_le_of_lt (Real.one_le_rpow (by linarith) (div_nonneg zero_le_one (by linarith))) hplo
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  set tp := Real.log (X / (p : ℝ)) / Real.log (p : ℝ)
  have htp_eq : tp = Real.log X / Real.log (p : ℝ) - 1 := by
    dsimp only [tp]; rw [Real.log_div (by linarith) hp_pos.ne', sub_div, div_self hlogp.ne']
  have htp_lo : a ≤ tp := by
    rw [htp_eq]
    have hlg := Real.log_le_log hp_pos hphi
    rw [Real.log_rpow (by linarith), one_div_mul_eq_div, le_div_iff₀ (by linarith)] at hlg
    have hle' := (le_div_iff₀ hlogp).mpr (by linarith : (a + 1) * Real.log (p : ℝ) ≤ Real.log X)
    linarith
  have htp_hi : tp ≤ b := by
    rw [htp_eq]
    have hlg := Real.log_lt_log (by positivity) hplo
    rw [Real.log_rpow (by linarith), one_div_mul_eq_div, div_lt_iff₀ (by linarith)] at hlg
    have hlt' := (div_lt_iff₀ hlogp).mpr (by linarith : Real.log X < (b + 1) * Real.log (p : ℝ))
    linarith
  exact cell_prime_ratio_bounds hX16 (by linarith) hab hε₁_pos hp
    (hIH (X / (p : ℝ)) hXp_ge_ih tp (ha.trans htp_lo) (htp_hi.trans hb_le))

private lemma single_cell_integral_approx {a b h U ε₁ η_cell Pj Cj : ℝ}
    (ha1 : 1 ≤ a) (hba : b - a = h) (hh_pos : 0 < h) (hb_leU : b ≤ U)
    (hε₁_pos : 0 < ε₁) (hε₁_le1 : ε₁ ≤ 1) (hη_pos : 0 < η_cell)
    (hCj_lo : (Fbuch a - ε₁) * ((b + 1) / b) * Pj ≤ Cj)
    (hCj_hi : Cj ≤ (Fbuch b + ε₁) * ((a + 1) / a) * Pj)
    (hP_bd : |Pj - Real.log ((b + 1) / (a + 1))| ≤ η_cell) :
    |Cj - (∫ t in a..b, Fbuch t / t)| ≤ (3 / 2 : ℝ) * h ^ 2 + ε₁ * h + 2 * (U + 1) * η_cell := by
  have hab : a ≤ b := by linarith
  have hFb_leU : Fbuch b ≤ U := (Fbuch_bounds (ha1.trans hab)).2.trans hb_leU
  have hFa_ge1 : 1 ≤ Fbuch a := (Fbuch_bounds ha1).1
  have hFa_leU : Fbuch a ≤ U := (Fbuch_bounds ha1).2.trans (hab.trans hb_leU)
  have hra_nn : 0 ≤ (a + 1) / a := div_nonneg (by linarith) (by linarith)
  have hrb_nn : 0 ≤ (b + 1) / b := div_nonneg (by linarith) (by linarith)
  have hra_le2 : (a + 1) / a ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hrb_le2 : (b + 1) / b ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  set Lj := Real.log ((b + 1) / (a + 1))
  set Ij := ∫ t in a..b, Fbuch t / t
  have hP_lo : Lj - η_cell ≤ Pj := by linarith [(abs_le.mp hP_bd).1]
  have hP_hi : Pj ≤ Lj + η_cell := by linarith [(abs_le.mp hP_bd).2]
  obtain ⟨hLj_nn, hLj_le, hI_lo, hI_hi, hgap⟩ := cell_riemann_bounds ha1 hab
  rw [hba] at hLj_le hgap
  have hgapL : (Fbuch b * ((a + 1) / a) - Fbuch a * ((b + 1) / b)) * Lj ≤ (3 / 2 : ℝ) * h ^ 2 := by
    have h1 : (Fbuch b * ((a + 1) / a) - Fbuch a * ((b + 1) / b)) * Lj ≤ (3 * h) * (h / 2) :=
      mul_le_mul hgap hLj_le hLj_nn (by linarith)
    linarith [show (3 * h) * (h / 2) = (3 / 2 : ℝ) * h ^ 2 by ring]
  have h_eps_aL : ε₁ * ((a + 1) / a) * Lj ≤ ε₁ * h := by
    have h1 : ε₁ * ((a + 1) / a) * Lj ≤ ε₁ * 2 * (h / 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hra_le2 hε₁_pos.le) hLj_le hLj_nn (by linarith)
    linarith
  have h_eps_bL : ε₁ * ((b + 1) / b) * Lj ≤ ε₁ * h := by
    have h1 : ε₁ * ((b + 1) / b) * Lj ≤ ε₁ * 2 * (h / 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hrb_le2 hε₁_pos.le) hLj_le hLj_nn (by linarith)
    linarith
  have hFb_nn : 0 ≤ Fbuch b + ε₁ := by linarith [(Fbuch_bounds (ha1.trans hab)).1]
  have hcoef_hi_nn : 0 ≤ (Fbuch b + ε₁) * ((a + 1) / a) := mul_nonneg hFb_nn hra_nn
  have hcoef_hi_le : (Fbuch b + ε₁) * ((a + 1) / a) ≤ 2 * (U + 1) := by
    have h1 : (Fbuch b + ε₁) * ((a + 1) / a) ≤ (U + 1) * 2 :=
      mul_le_mul (by linarith) hra_le2 hra_nn (by linarith)
    linarith
  have hcoef_lo_nn : 0 ≤ (Fbuch a - ε₁) * ((b + 1) / b) := mul_nonneg (by linarith) hrb_nn
  have hcoef_lo_le : (Fbuch a - ε₁) * ((b + 1) / b) ≤ 2 * (U + 1) := by
    have h1 : (Fbuch a - ε₁) * ((b + 1) / b) ≤ (U + 1) * 2 :=
      mul_le_mul (by linarith) hrb_le2 hrb_nn (by linarith)
    linarith
  have hup : Cj - Ij ≤ (3 / 2 : ℝ) * h ^ 2 + ε₁ * h + 2 * (U + 1) * η_cell := by
    have h1 : Cj ≤ (Fbuch b + ε₁) * ((a + 1) / a) * (Lj + η_cell) :=
      hCj_hi.trans (mul_le_mul_of_nonneg_left hP_hi hcoef_hi_nn)
    have h2 : (Fbuch b + ε₁) * ((a + 1) / a) * η_cell ≤ 2 * (U + 1) * η_cell :=
      mul_le_mul_of_nonneg_right hcoef_hi_le hη_pos.le
    have hexp : (Fbuch b + ε₁) * ((a + 1) / a) * (Lj + η_cell) =
        Fbuch b * ((a + 1) / a) * Lj + ε₁ * ((a + 1) / a) * Lj +
        (Fbuch b + ε₁) * ((a + 1) / a) * η_cell := by ring
    have hdiff : Fbuch b * ((a + 1) / a) * Lj - Fbuch a * ((b + 1) / b) * Lj =
        (Fbuch b * ((a + 1) / a) - Fbuch a * ((b + 1) / b)) * Lj := by ring
    linarith
  have hdn : Ij - Cj ≤ (3 / 2 : ℝ) * h ^ 2 + ε₁ * h + 2 * (U + 1) * η_cell := by
    have h1 : (Fbuch a - ε₁) * ((b + 1) / b) * (Lj - η_cell) ≤ Cj :=
      (mul_le_mul_of_nonneg_left hP_lo hcoef_lo_nn).trans hCj_lo
    have h2 : (Fbuch a - ε₁) * ((b + 1) / b) * η_cell ≤ 2 * (U + 1) * η_cell :=
      mul_le_mul_of_nonneg_right hcoef_lo_le hη_pos.le
    have hexp : (Fbuch a - ε₁) * ((b + 1) / b) * (Lj - η_cell) =
        Fbuch a * ((b + 1) / b) * Lj - ε₁ * ((b + 1) / b) * Lj -
        (Fbuch a - ε₁) * ((b + 1) / b) * η_cell := by ring
    have hdiff : Fbuch b * ((a + 1) / a) * Lj - Fbuch a * ((b + 1) / b) * Lj =
        (Fbuch b * ((a + 1) / a) - Fbuch a * ((b + 1) / b)) * Lj := by ring
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma rem_cell_upper_bound {X u a b h U ε ε₁ η_cell : ℝ} {K : ℕ}
    (hX16 : 16 ≤ X) (ha1 : 1 ≤ a) (hba : b - a = h) (hh_pos : 0 < h)
    (hu_pos : 0 < u) (hu_le_b1 : u ≤ b + 1) (hb_leU : b ≤ U) (hU3 : 3 ≤ U) (hK1 : 1 ≤ K)
    (hε : 0 < ε) (_hε₁_pos : 0 < ε₁) (hε₁_le1 : ε₁ ≤ 1)
    (hUh : U * h ≤ ε / 256) (hη_def : η_cell = ε / (128 * (K : ℝ) * (U + 2)))
    (phiTerm : ℕ → ℝ) (hphi_nn : ∀ p, 0 ≤ phiTerm p)
    (hIH_hi : ∀ p ∈ primeBand (X ^ (1 / (b + 1))) (X ^ (1 / (a + 1))),
      phiTerm p ≤ (Fbuch b + ε₁) * ((a + 1) / a) * (1 / (p : ℝ)))
    (hcell_bd : |(∑ p ∈ primeBand (X ^ (1 / (b + 1))) (X ^ (1 / (a + 1))), (1 : ℝ) / (p : ℝ)) -
      Real.log ((b + 1) / (a + 1))| ≤ η_cell) :
    (∑ p ∈ primeBand (X ^ (1 / u)) (X ^ (1 / (a + 1))), phiTerm p) ≤ ε / 16 := by
  have hab : a ≤ b := by linarith
  have hsub_rem : primeBand (X ^ (1 / u)) (X ^ (1 / (a + 1))) ⊆
      primeBand (X ^ (1 / (b + 1))) (X ^ (1 / (a + 1))) := by
    intro p hp
    obtain ⟨hpr, h1, h2⟩ := (mem_primeBand (by positivity) (by positivity)).mp hp
    refine (mem_primeBand (by positivity) (by positivity)).mpr ⟨hpr, ?_, h2⟩
    exact lt_of_le_of_lt
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (one_div_le_one_div_of_le hu_pos hu_le_b1)) h1
  have hsum_le : (∑ p ∈ primeBand (X ^ (1 / u)) (X ^ (1 / (a + 1))), phiTerm p) ≤
      (Fbuch b + ε₁) * ((a + 1) / a) *
        (∑ p ∈ primeBand (X ^ (1 / (b + 1))) (X ^ (1 / (a + 1))), (1 : ℝ) / (p : ℝ)) := by
    calc
      ∑ p ∈ primeBand (X ^ (1 / u)) (X ^ (1 / (a + 1))), phiTerm p
        ≤ ∑ p ∈ primeBand (X ^ (1 / (b + 1))) (X ^ (1 / (a + 1))), phiTerm p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_rem fun p _ _ => hphi_nn p
      _ ≤ ∑ p ∈ primeBand (X ^ (1 / (b + 1))) (X ^ (1 / (a + 1))),
            (Fbuch b + ε₁) * ((a + 1) / a) * (1 / (p : ℝ)) :=
          Finset.sum_le_sum fun p hp => hIH_hi p hp
      _ = _ := by rw [Finset.mul_sum]
  have hcell := (abs_le.mp hcell_bd).2
  have hriem := cell_riemann_bounds ha1 hab
  have hF_le : Fbuch b ≤ U := (Fbuch_bounds (ha1.trans hab)).2.trans hb_leU
  have hra_nn : 0 ≤ (a + 1) / a := div_nonneg (by linarith) (by linarith)
  have hrat_le : (a + 1) / a ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hcoef : (Fbuch b + ε₁) * ((a + 1) / a) ≤ 2 * (U + 1) := by
    have h1 : (Fbuch b + ε₁) * ((a + 1) / a) ≤ (U + 1) * 2 :=
      mul_le_mul (by linarith) hrat_le hra_nn (by linarith)
    linarith
  have hsum_bd : (∑ p ∈ primeBand (X ^ (1 / (b + 1))) (X ^ (1 / (a + 1))), (1 : ℝ) / (p : ℝ)) ≤
      h / 2 + η_cell := by linarith [hriem.2.1]
  have hsum_nn : 0 ≤ ∑ p ∈ primeBand (X ^ (1 / (b + 1))) (X ^ (1 / (a + 1))), (1 : ℝ) / (p : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hprod : (Fbuch b + ε₁) * ((a + 1) / a) *
      (∑ p ∈ primeBand (X ^ (1 / (b + 1))) (X ^ (1 / (a + 1))), (1 : ℝ) / (p : ℝ)) ≤
      2 * (U + 1) * (h / 2 + η_cell) :=
    mul_le_mul hcoef hsum_bd hsum_nn (by linarith)
  have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hUh' : (U + 1) * h ≤ ε / 128 := by
    have h1 : h ≤ U * h := le_mul_of_one_le_left hh_pos.le (by linarith)
    linarith
  have hη1 : (U + 1) * η_cell ≤ ε / 128 := by
    rw [hη_def, mul_div_assoc', div_le_iff₀ (by positivity)]
    have h2 : (U + 1) * ε ≤ (K : ℝ) * (U + 2) * ε :=
      mul_le_mul_of_nonneg_right (by nlinarith) hε.le
    linarith
  linarith

private lemma Fbuch_tail_splits {u s0 sj h δ₁ ε : ℝ}
    (hu_gt2 : 2 < u) (hδ₁_pos : 0 < δ₁) (hδ₁_eps : δ₁ ≤ ε / 128)
    (hs0_eq : s0 = 1 + δ₁) (hs0_le_sj : s0 ≤ sj) (hsj_le : sj ≤ u - 1)
    (hrem_gap : u - 1 - sj ≤ h) (hh_le : h ≤ ε / 256) :
    0 ≤ Fbuch u - (1 + ∫ t in s0..sj, Fbuch t / t) ∧
    Fbuch u - (1 + ∫ t in s0..sj, Fbuch t / t) ≤ ε / 128 + ε / 256 := by
  have hs0_ge1 : 1 ≤ s0 := by linarith
  have hsj_ge1 : 1 ≤ sj := by linarith
  have hu1_ge1 : 1 ≤ u - 1 := by linarith
  have hF_split : Fbuch u = 1 + (∫ t in (1 : ℝ)..s0, Fbuch t / t) +
      (∫ t in s0..sj, Fbuch t / t) + (∫ t in sj..(u - 1), Fbuch t / t) := by
    rw [Fbuch_of_two_lt hu_gt2]
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      (Fbuch_div_intervalIntegrable (a := 1) (b := s0) le_rfl hs0_ge1)
      (Fbuch_div_intervalIntegrable (a := s0) (b := sj) hs0_ge1 hsj_ge1)
    have h123 := intervalIntegral.integral_add_adjacent_intervals
      (Fbuch_div_intervalIntegrable (a := 1) (b := sj) le_rfl hsj_ge1)
      (Fbuch_div_intervalIntegrable (a := sj) (b := u - 1) hsj_ge1 hu1_ge1)
    linarith
  have hI_left : 0 ≤ (∫ t in (1 : ℝ)..s0, Fbuch t / t) ∧
      (∫ t in (1 : ℝ)..s0, Fbuch t / t) ≤ ε / 128 := by
    constructor
    · exact intervalIntegral.integral_nonneg hs0_ge1 fun t ht =>
        div_nonneg (by linarith [(Fbuch_bounds ht.1).1]) (by linarith [ht.1])
    · have hm := intervalIntegral.integral_mono_on hs0_ge1
        (Fbuch_div_intervalIntegrable (a := 1) (b := s0) le_rfl hs0_ge1) intervalIntegrable_const
        fun t ht => (div_le_one (by linarith [ht.1])).mpr (Fbuch_bounds ht.1).2
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hm
      linarith
  have hI_right : 0 ≤ (∫ t in sj..(u - 1), Fbuch t / t) ∧
      (∫ t in sj..(u - 1), Fbuch t / t) ≤ ε / 256 := by
    constructor
    · exact intervalIntegral.integral_nonneg hsj_le fun t ht =>
        div_nonneg (by linarith [(Fbuch_bounds (hsj_ge1.trans ht.1)).1]) (by linarith [hsj_ge1, ht.1])
    · have hm := intervalIntegral.integral_mono_on hsj_le
        (Fbuch_div_intervalIntegrable (a := sj) (b := u - 1) hsj_ge1 hu1_ge1)
        intervalIntegrable_const fun t ht =>
          (div_le_one (by linarith [hsj_ge1, ht.1])).mpr (Fbuch_bounds (hsj_ge1.trans ht.1)).2
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hm
      linarith
  constructor <;> linarith

private lemma grid_err_bound {K jStar : ℕ} {U h ε ε₁ η_cell : ℝ} {s : ℕ → ℝ} {Cval : ℕ → ℝ}
    (hjStar_leK : jStar ≤ K) (hK_pos : (0 : ℝ) < (K : ℝ)) (hU3 : 3 ≤ U)
    (hh_pos : 0 < h) (hKh_leU : (K : ℝ) * h ≤ U) (hUh : U * h ≤ ε / 256)
    (hε : 0 < ε) (hε₁_pos : 0 < ε₁) (hε₁_def : ε₁ = ε / (64 * (U + 1)))
    (hη_pos : 0 < η_cell) (hη_def : η_cell = ε / (128 * (K : ℝ) * (U + 2)))
    (hs_ge1 : ∀ j ≤ jStar, 1 ≤ s j)
    (hcell_err : ∀ j ∈ Finset.range jStar,
      |Cval j - (∫ t in s j..s (j + 1), Fbuch t / t)| ≤
        (3 / 2 : ℝ) * h ^ 2 + ε₁ * h + 2 * (U + 1) * η_cell) :
    |(∑ j ∈ Finset.range jStar, Cval j) - (∫ t in s 0..s jStar, Fbuch t / t)| ≤ ε / 16 := by
  let E_cell : ℝ := (3 / 2 : ℝ) * h ^ 2 + ε₁ * h + 2 * (U + 1) * η_cell
  rw [integral_Fbuch_div_grid s jStar hs_ge1, ← Finset.sum_sub_distrib]
  have h1 : |∑ j ∈ Finset.range jStar, (Cval j - (∫ t in s j..s (j + 1), Fbuch t / t))| ≤
      (jStar : ℝ) * E_cell := by
    calc
      |∑ j ∈ Finset.range jStar, (Cval j - (∫ t in s j..s (j + 1), Fbuch t / t))|
        ≤ ∑ j ∈ Finset.range jStar, |Cval j - (∫ t in s j..s (j + 1), Fbuch t / t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range jStar, E_cell := Finset.sum_le_sum hcell_err
      _ = (jStar : ℝ) * E_cell := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hE_nn : 0 ≤ E_cell := by dsimp only [E_cell]; positivity
  have hjK_R : (jStar : ℝ) ≤ (K : ℝ) := by exact_mod_cast hjStar_leK
  have hK_E : (K : ℝ) * E_cell ≤ ε / 16 := by
    have ht1 : (3 / 2 : ℝ) * ((K : ℝ) * h) * h ≤ ε / 128 := by
      have h1' : (K : ℝ) * h * h ≤ U * h := mul_le_mul_of_nonneg_right hKh_leU hh_pos.le
      have h2' : (3 / 2 : ℝ) * ((K : ℝ) * h) * h = (3 / 2 : ℝ) * ((K : ℝ) * h * h) := by ring
      linarith
    have ht2 : ε₁ * ((K : ℝ) * h) ≤ ε / 64 := by
      have h1' : ε₁ * ((K : ℝ) * h) ≤ ε₁ * U := mul_le_mul_of_nonneg_left hKh_leU hε₁_pos.le
      have h2' : ε₁ * U ≤ ε / 64 := by
        rw [hε₁_def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      exact h1'.trans h2'
    have ht3 : 2 * (K : ℝ) * (U + 1) * η_cell ≤ ε / 64 := by
      rw [hη_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have hdiff : ε * (128 * (K : ℝ) * (U + 2)) - 2 * (K : ℝ) * (U + 1) * ε * 64 =
          128 * (K : ℝ) * ε := by ring
      have hnn : 0 ≤ 128 * (K : ℝ) * ε := by positivity
      linarith
    have hexp : (K : ℝ) * E_cell =
        (3 / 2 : ℝ) * ((K : ℝ) * h) * h + ε₁ * ((K : ℝ) * h) + 2 * (K : ℝ) * (U + 1) * η_cell := by
      dsimp only [E_cell]; ring
    linarith
  exact h1.trans ((mul_le_mul_of_nonneg_right hjK_R hE_nn).trans hK_E)

private lemma PhiOdd_uniform_step_large {k K : ℕ} {X u U δ₁ h ε ε₁ η_cell X_ih : ℝ}
    {s : ℕ → ℝ} {phiTerm : ℕ → ℝ}
    (hX16 : 16 ≤ X) (hXih_sqrt : X_ih ≤ X ^ (1 / 2 : ℝ))
    (hU_def : U = (k : ℝ) + 3) (hU3 : 3 ≤ U) (hK1 : 1 ≤ K)
    (hδ₁_pos : 0 < δ₁) (hδ₁_eps : δ₁ ≤ ε / 128)
    (hh_pos : 0 < h) (hKh_eq : (K : ℝ) * h = (k : ℝ) + 2 - (1 + δ₁)) (hUh : U * h ≤ ε / 256)
    (hs_def : ∀ j : ℕ, s j = (1 + δ₁) + (j : ℝ) * h)
    (hε : 0 < ε) (hε_le1 : ε ≤ 1)
    (hε₁_def : ε₁ = ε / (64 * (U + 1)))
    (hη_def : η_cell = ε / (128 * (K : ℝ) * (U + 2)))
    (hu_big : 2 + δ₁ < u) (hu_leU : u ≤ U)
    (hphi_def : ∀ p, phiTerm p =
      (PhiOdd (X / (p : ℝ)) (Real.log (X / (p : ℝ)) / Real.log (p : ℝ)) : ℝ) / (X / (2 * Real.log X)))
    (hphi_nn : ∀ p, 0 ≤ phiTerm p)
    (hBuch_lo' : ((primeBand (X / 2) X).card : ℝ) / (X / (2 * Real.log X)) +
      ∑ p ∈ primeBand (X ^ (1 / u)) (X ^ (1 / 2 : ℝ)), phiTerm p ≤
      (PhiOdd X u : ℝ) / (X / (2 * Real.log X)))
    (hBuch_hi' : (PhiOdd X u : ℝ) / (X / (2 * Real.log X)) ≤
      ((primeBand (X / 2) X).card : ℝ) / (X / (2 * Real.log X)) +
      (∑ p ∈ primeBand (X ^ (1 / u)) (X ^ (1 / 2 : ℝ)), phiTerm p) + ε / 16)
    (hPr_err : |((primeBand (X / 2) X).card : ℝ) / (X / (2 * Real.log X)) - 1| ≤ ε / 16)
    (htail_phi : (∑ p ∈ primeBand (X ^ (1 / (2 + δ₁))) (X ^ (1 / 2 : ℝ)), phiTerm p) ≤ ε / 16)
    (hIH : ∀ Y : ℝ, X_ih ≤ Y → ∀ t : ℝ, 1 + δ₁ ≤ t → t ≤ (k : ℝ) + 2 →
      |(PhiOdd Y t : ℝ) / (Y / (2 * Real.log Y)) - Fbuch t| ≤ ε₁)
    (hCells : ∀ j < K,
      |(∑ p ∈ primeBand (X ^ (1 / (s (j + 1) + 1))) (X ^ (1 / (s j + 1))), (1 : ℝ) / (p : ℝ)) -
        Real.log ((s (j + 1) + 1) / (s j + 1))| ≤ η_cell) :
    |(PhiOdd X u : ℝ) / (X / (2 * Real.log X)) - Fbuch u| ≤ ε := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hs0 : s 0 = 1 + δ₁ := by rw [hs_def]; simp
  have hsK : s K = (k : ℝ) + 2 := by rw [hs_def, hKh_eq]; ring
  have hs_step : ∀ j : ℕ, s (j + 1) - s j = h := fun j => by rw [hs_def, hs_def]; push_cast; ring
  have hs_ge1 : ∀ j : ℕ, 1 + δ₁ ≤ s j := fun j => by
    rw [hs_def]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hh_pos.le]
  have hs_le_k2 : ∀ j < K, s (j + 1) ≤ (k : ℝ) + 2 := fun j hj => by
    rw [← hsK, hs_def, hs_def]
    have hle : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ K)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hle hh_pos.le)
  have hε₁_pos : 0 < ε₁ := by rw [hε₁_def]; positivity
  have hε₁_le1 : ε₁ ≤ 1 := by rw [hε₁_def]; exact (div_le_one (by positivity)).mpr (by linarith)
  have hη_pos : 0 < η_cell := by rw [hη_def]; positivity
  have hu_gt2 : 2 < u := by linarith
  -- Split primeBand (X^(1/u)) (X^(1/2)) at X^(1/(2+δ₁))
  have hA_le_B : X ^ (1 / u) ≤ X ^ (1 / (2 + δ₁)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (one_div_le_one_div_of_le (by linarith) hu_big.le)
  have hB_le_C : X ^ (1 / (2 + δ₁)) ≤ X ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (one_div_le_one_div_of_le zero_lt_two (by linarith))
  obtain ⟨hsplit_u, hdisj_u⟩ := primeBand_split (by positivity) hA_le_B hB_le_C
  have hsum_split : (∑ p ∈ primeBand (X ^ (1 / u)) (X ^ (1 / 2 : ℝ)), phiTerm p) =
      (∑ p ∈ primeBand (X ^ (1 / u)) (X ^ (1 / (2 + δ₁))), phiTerm p) +
      (∑ p ∈ primeBand (X ^ (1 / (2 + δ₁))) (X ^ (1 / 2 : ℝ)), phiTerm p) := by
    rw [hsplit_u, Finset.sum_union hdisj_u]
  have htail_nn : 0 ≤ ∑ p ∈ primeBand (X ^ (1 / (2 + δ₁))) (X ^ (1 / 2 : ℝ)), phiTerm p :=
    Finset.sum_nonneg fun p _ => hphi_nn p
  -- Grid index jStar
  have hu_sub_nn : 0 ≤ (u - 1 - (1 + δ₁)) / h := div_nonneg (by linarith) hh_pos.le
  let jStar : ℕ := min K ⌊(u - 1 - (1 + δ₁)) / h⌋₊
  have hjStar_leK : jStar ≤ K := min_le_left _ _
  have hsj_le : s jStar ≤ u - 1 := by
    dsimp only [jStar]
    by_cases hm : K ≤ ⌊(u - 1 - (1 + δ₁)) / h⌋₊
    · rw [min_eq_left hm, hsK]
      have h1 : (K : ℝ) ≤ (u - 1 - (1 + δ₁)) / h :=
        (by exact_mod_cast hm : (K : ℝ) ≤ (⌊(u - 1 - (1 + δ₁)) / h⌋₊ : ℝ)).trans (Nat.floor_le hu_sub_nn)
      have h2 := (le_div_iff₀ hh_pos).mp h1
      linarith
    · rw [min_eq_right (le_of_not_ge hm), hs_def]
      have h2 := mul_le_mul_of_nonneg_right (Nat.floor_le hu_sub_nn) hh_pos.le
      rw [div_mul_cancel₀ _ hh_pos.ne'] at h2
      linarith
  have hrem_gap : u - 1 - s jStar ≤ h := by
    dsimp only [jStar]
    by_cases hm : K ≤ ⌊(u - 1 - (1 + δ₁)) / h⌋₊
    · rw [min_eq_left hm, hsK]; linarith
    · rw [min_eq_right (le_of_not_ge hm), hs_def]
      have h2 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((u - 1 - (1 + δ₁)) / h)) hh_pos
      rw [div_mul_cancel₀ _ hh_pos.ne'] at h2
      linarith
  have hIH_cell : ∀ j < K, ∀ p ∈ primeBand (X ^ (1 / (s (j + 1) + 1))) (X ^ (1 / (s j + 1))),
      (Fbuch (s j) - ε₁) * ((s (j + 1) + 1) / s (j + 1)) * (1 / (p : ℝ)) ≤ phiTerm p ∧
      phiTerm p ≤ (Fbuch (s (j + 1)) + ε₁) * ((s j + 1) / s j) * (1 / (p : ℝ)) := by
    intro j hj p hp
    rw [hphi_def p]
    exact cell_IH_bounds hX16 hXih_sqrt hδ₁_pos hε₁_pos (hs_ge1 j)
      (by linarith [hs_step j]) (hs_le_k2 j hj) hIH hp
  have hu_le_s : X ^ (1 / u) ≤ X ^ (1 / (s jStar + 1)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith)
      (one_div_le_one_div_of_le (by linarith [hs_ge1 jStar]) (by linarith))
  have hs_le_s0 : X ^ (1 / (s jStar + 1)) ≤ X ^ (1 / (s 0 + 1)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith)
      (one_div_le_one_div_of_le (by linarith [hs0]) (by linarith [hs_ge1 jStar, hs0]))
  have h2d_eq : (2 : ℝ) + δ₁ = s 0 + 1 := by rw [hs0]; ring
  obtain ⟨hsplit_j, hdisj_j⟩ := primeBand_split (by positivity) hu_le_s hs_le_s0
  have hmain_split : (∑ p ∈ primeBand (X ^ (1 / u)) (X ^ (1 / (2 + δ₁))), phiTerm p) =
      (∑ p ∈ primeBand (X ^ (1 / u)) (X ^ (1 / (s jStar + 1))), phiTerm p) +
      (∑ j ∈ Finset.range jStar,
        ∑ p ∈ primeBand (X ^ (1 / (s (j + 1) + 1))) (X ^ (1 / (s j + 1))), phiTerm p) := by
    rw [h2d_eq, hsplit_j, Finset.sum_union hdisj_j,
        sum_primeBand_grid (by linarith) s phiTerm jStar
          (fun j _ => by linarith [hs_ge1 j]) (fun j _ => by linarith [hs_step j])]
  have hrem_nn : 0 ≤ ∑ p ∈ primeBand (X ^ (1 / u)) (X ^ (1 / (s jStar + 1))), phiTerm p :=
    Finset.sum_nonneg fun p _ => hphi_nn p
  have hrem_ub : (∑ p ∈ primeBand (X ^ (1 / u)) (X ^ (1 / (s jStar + 1))), phiTerm p) ≤ ε / 16 := by
    by_cases hjK : jStar < K
    · exact rem_cell_upper_bound hX16 (by linarith [hs_ge1 jStar])
        (hs_step jStar) hh_pos (by linarith) (by linarith [hs_step jStar])
        ((hs_le_k2 jStar hjK).trans (by linarith)) hU3 hK1 hε hε₁_pos hε₁_le1 hUh hη_def
        phiTerm hphi_nn (fun p hp => (hIH_cell jStar hjK p hp).2) (hCells jStar hjK)
    · have hjEq : jStar = K := by omega
      have hsj_eq : s jStar = (k : ℝ) + 2 := by rw [hjEq, hsK]
      have huEq : u - 1 = s jStar := by linarith only [hsj_eq, hsj_le, hu_leU, hU_def]
      have hempty : primeBand (X ^ (1 / u)) (X ^ (1 / (s jStar + 1))) = ∅ := by
        have hsame : u = s jStar + 1 := by linarith
        rw [hsame]; ext p
        rw [mem_primeBand (by positivity) (by positivity)]
        simp only [Finset.notMem_empty, iff_false]
        rintro ⟨_, h1, h2⟩; linarith
      rw [hempty, Finset.sum_empty]; positivity
  let E_cell : ℝ := (3 / 2 : ℝ) * h ^ 2 + ε₁ * h + 2 * (U + 1) * η_cell
  have hcell_err : ∀ j ∈ Finset.range jStar,
      |(∑ p ∈ primeBand (X ^ (1 / (s (j + 1) + 1))) (X ^ (1 / (s j + 1))), phiTerm p) -
        (∫ t in s j..s (j + 1), Fbuch t / t)| ≤ E_cell := by
    intro j hj_mem
    have hjK : j < K := lt_of_lt_of_le (Finset.mem_range.mp hj_mem) hjStar_leK
    refine single_cell_integral_approx (by linarith [hs_ge1 j])
      (hs_step j) hh_pos ((hs_le_k2 j hjK).trans (by linarith))
      hε₁_pos hε₁_le1 hη_pos ?_ ?_ (hCells j hjK)
    · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun p hp => (hIH_cell j hjK p hp).1
    · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun p hp => (hIH_cell j hjK p hp).2
  have hgrid_err : |(∑ j ∈ Finset.range jStar,
        ∑ p ∈ primeBand (X ^ (1 / (s (j + 1) + 1))) (X ^ (1 / (s j + 1))), phiTerm p) -
      (∫ t in s 0..s jStar, Fbuch t / t)| ≤ ε / 16 :=
    grid_err_bound hjStar_leK hK_pos hU3 hh_pos (by linarith) hUh hε hε₁_pos hε₁_def hη_pos hη_def
      (fun j _ => by linarith [hs_ge1 j]) hcell_err
  have hh_le : h ≤ ε / 256 := (le_mul_of_one_le_left hh_pos.le (by linarith)).trans hUh
  have hF_tail := Fbuch_tail_splits hu_gt2 hδ₁_pos hδ₁_eps hs0 (by linarith [hs_ge1 jStar, hs0])
    hsj_le hrem_gap hh_le
  rw [abs_le] at hPr_err hgrid_err ⊢
  constructor <;> linarith

lemma PhiOdd_uniform_asymptotic :
    ∀ k : ℕ, ∀ δ ε : ℝ, 0 < δ → 0 < ε →
      ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ u : ℝ,
        1 + δ ≤ u → u ≤ (k : ℝ) + 2 →
          |(PhiOdd X u : ℝ) / (X / (2 * Real.log X)) - Fbuch u| ≤ ε := by
  intro k
  induction k with
  | zero =>
    intro δ ε hδ hε
    obtain ⟨X₀, hX₀, h⟩ := PhiOdd_base_case δ ε hδ hε
    exact ⟨X₀, hX₀, fun X hX u hu1 hu2 => h X hX u hu1 (by simpa using hu2)⟩
  | succ k ih =>
    intro δ ε_orig hδ hε_orig
    suffices hsmall : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ u : ℝ,
          1 + δ ≤ u → u ≤ ((k + 1 : ℕ) : ℝ) + 2 →
            |(PhiOdd X u : ℝ) / (X / (2 * Real.log X)) - Fbuch u| ≤ ε by
      obtain ⟨X₀, hX₀, h⟩ := hsmall (min ε_orig 1) (lt_min hε_orig zero_lt_one) (min_le_right _ _)
      exact ⟨X₀, hX₀, fun X hX u hu1 hu2 => (h X hX u hu1 hu2).trans (min_le_left _ _)⟩
    intro ε hε hε_le1
    obtain ⟨X_base, hX_base16, hBase⟩ := PhiOdd_base_case δ ε hδ hε
    obtain ⟨X₁, hX₁_16, hPnt_ub⟩ := primeCounting_upper_eventually
    let U : ℝ := (k : ℝ) + 3
    have hU3 : 3 ≤ U := by dsimp only [U]; linarith [Nat.cast_nonneg (α := ℝ) k]
    let δ₁ : ℝ := min (1 / 10) (ε / 128)
    have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (by positivity)
    have hδ₁_le10 : δ₁ ≤ 1 / 10 := min_le_left _ _
    have hδ₁_eps : δ₁ ≤ ε / 128 := min_le_right _ _
    let K : ℕ := ⌈256 * U ^ 2 / ε⌉₊ + 1
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    let h : ℝ := ((k : ℝ) + 2 - (1 + δ₁)) / (K : ℝ)
    have hh_pos : 0 < h := by
      dsimp only [h]
      have : (0 : ℝ) < (k : ℝ) + 2 - (1 + δ₁) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      positivity
    have hUh : U * h ≤ ε / 256 := by
      have hK_ge : 256 * U ^ 2 / ε ≤ (K : ℝ) := by
        dsimp only [K]; push_cast; linarith [Nat.le_ceil (256 * U ^ 2 / ε)]
      have hnum : (k : ℝ) + 2 - (1 + δ₁) ≤ U := by dsimp only [U]; linarith
      have h1 : h ≤ U / (K : ℝ) := div_le_div_of_nonneg_right hnum hK_pos.le
      have h2 : U * (U / (K : ℝ)) ≤ ε / 256 := by
        rw [mul_div_assoc', div_le_iff₀ hK_pos]
        have h3 := (div_le_iff₀ hε).mp hK_ge
        nlinarith [show U * U = U ^ 2 by ring]
      exact (mul_le_mul_of_nonneg_left h1 (by linarith)).trans h2
    let s : ℕ → ℝ := fun j => (1 + δ₁) + (j : ℝ) * h
    have hs0 : s 0 = 1 + δ₁ := by simp [s]
    have hsK : s K = (k : ℝ) + 2 := by
      dsimp only [s, h]; field_simp [hK_pos.ne']; ring
    have hs_step : ∀ j : ℕ, s (j + 1) - s j = h := fun j => by dsimp only [s]; push_cast; ring
    have hs_ge1 : ∀ j : ℕ, 1 + δ₁ ≤ s j := fun j => by
      dsimp only [s]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hh_pos.le]
    let ε₁ : ℝ := ε / (64 * (U + 1))
    obtain ⟨X_ih, hX_ih16, hIH⟩ := ih δ₁ ε₁ hδ₁_pos (by positivity)
    let η_cell : ℝ := ε / (128 * (K : ℝ) * (U + 2))
    obtain ⟨X_cells, hX_cells16, hCells⟩ := exists_uniform_grid_X0 K s η_cell (by positivity)
      (fun j _ => by linarith [hs_ge1 j]) (fun j _ => by linarith [hs_step j])
    obtain ⟨X_tail, hX_tail⟩ := (Metric.tendsto_atTop.mp
      (sum_inv_primes_pow_tendsto (α := 1 / (2 + δ₁)) (β := 1 / 2) (by positivity)
        (one_div_lt_one_div_of_lt zero_lt_two (by linarith)))) (δ₁ / 2) (by positivity)
    obtain ⟨X_p2, hX_p216, hP2⟩ := log_div_rpow_small (α := 1 / U) (ε := ε / 16)
      (by positivity) (by positivity)
    obtain ⟨X_pr, hX_pr⟩ := (Metric.tendsto_atTop.mp primeBand_half_tendsto) (ε / 16) (by positivity)
    let X₀ : ℝ := max (max (max X_base (X₁ ^ 2)) (max (X_ih ^ 2) X_cells))
      (max (max X_tail X_p2) (max X_pr (2 ^ U)))
    refine ⟨X₀, le_trans hX_base16 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
      fun X hX u hu1 hu2 => ?_⟩
    have hX_base : X_base ≤ X := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hX
    have hX16 : 16 ≤ X := hX_base16.trans hX_base
    have hX_X1sq : X₁ ^ 2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hX
    have hX_ihsq : X_ih ^ 2 ≤ X := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hX
    have hX_cells : X_cells ≤ X := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hX
    have hX_tail' : X_tail ≤ X := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hX
    have hX_p2' : X_p2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hX
    have hX_pr' : X_pr ≤ X := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX
    have hX_2U : 2 ^ U ≤ X := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX
    have hX1_sqrt : X₁ ≤ X ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hX_X1sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1; norm_num at h1; exact h1
    have hXih_sqrt : X_ih ≤ X ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hX_ihsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1; norm_num at h1; exact h1
    by_cases hu_le2 : u ≤ 2
    · exact hBase X hX_base u hu1 hu_le2
    · have hu_gt2 : 2 < u := lt_of_not_ge hu_le2
      have hu_leU : u ≤ U := by dsimp only [U]; push_cast at hu2; linarith
      have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
      have hden_pos : 0 < X / (2 * Real.log X) := by positivity
      have hcut_lo : 2 ≤ X ^ (1 / u) := by
        have h1 : 2 ≤ X ^ (1 / U) := by
          have hp := Real.rpow_le_rpow (by positivity) hX_2U (by positivity : 0 ≤ 1 / U)
          rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel (by linarith : U ≠ 0), Real.rpow_one] at hp
          exact hp
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (one_div_le_one_div_of_le (by linarith) hu_leU))
      have hcut_hi : X ^ (1 / u) ≤ X / 2 := by
        have h1 : X ^ (1 / u) ≤ X ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (one_div_le_one_div_of_le zero_lt_two hu_gt2.le)
        have hsq : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
          rw [← Real.rpow_add (by linarith)]; norm_num
        have h4 : (4 : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
          have ha := Real.rpow_le_rpow (by norm_num) hX16 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have hb : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          linarith
        nlinarith
      obtain ⟨hBuch_lo, hBuch_hi⟩ := PhiOdd_buchstab_bounds hX16 hu_gt2 hcut_lo hcut_hi
      have hPr_err : |((primeBand (X / 2) X).card : ℝ) / (X / (2 * Real.log X)) - 1| ≤ ε / 16 := by
        have h1 := hX_pr X hX_pr'; rw [Real.dist_eq] at h1; exact h1.le
      have hP2_err : (∑ p ∈ primeBand (X ^ (1 / u)) (X ^ (1 / 2 : ℝ)), X / (p : ℝ) ^ 2) /
          (X / (2 * Real.log X)) ≤ ε / 16 := by
        have hsum_le : (∑ p ∈ primeBand (X ^ (1 / u)) (X ^ (1 / 2 : ℝ)), X / (p : ℝ) ^ 2) ≤
            X * (2 / X ^ (1 / U)) := by
          have h1 : (∑ p ∈ primeBand (X ^ (1 / u)) (X ^ (1 / 2 : ℝ)), X / (p : ℝ) ^ 2) =
              X * ∑ p ∈ primeBand (X ^ (1 / u)) (X ^ (1 / 2 : ℝ)), (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
          rw [h1]
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          have h2 := sum_inv_sq_primeBand_le hcut_lo
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (one_div_le_one_div_of_le zero_lt_two hu_gt2.le))
          have h3 : 2 / X ^ (1 / u) ≤ 2 / X ^ (1 / U) :=
            div_le_div_of_nonneg_left zero_le_two (by positivity)
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (one_div_le_one_div_of_le (by linarith) hu_leU))
          exact h2.trans h3
        have hdiv := div_le_div_of_nonneg_right hsum_le hden_pos.le
        have heq : X * (2 / X ^ (1 / U)) / (X / (2 * Real.log X)) = 4 * Real.log X / X ^ (1 / U) := by
          field_simp [(by linarith : X ≠ 0), hlogX.ne', (show (0 : ℝ) < X ^ (1 / U) by positivity).ne']
          ring
        rw [heq] at hdiv
        exact hdiv.trans (hP2 X hX_p2')
      have hTail_sum : (∑ p ∈ primeBand (X ^ (1 / (2 + δ₁))) (X ^ (1 / 2 : ℝ)),
          (PhiOdd (X / (p : ℝ)) (Real.log (X / (p : ℝ)) / Real.log (p : ℝ)) : ℝ)) /
          (X / (2 * Real.log X)) ≤ ε / 16 := by
        have h1 : (∑ p ∈ primeBand (X ^ (1 / (2 + δ₁))) (X ^ (1 / 2 : ℝ)),
            (PhiOdd (X / (p : ℝ)) (Real.log (X / (p : ℝ)) / Real.log (p : ℝ)) : ℝ)) ≤
            4 * (X / Real.log X) *
              ∑ p ∈ primeBand (X ^ (1 / (2 + δ₁))) (X ^ (1 / 2 : ℝ)), (1 : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun p hp => PhiOdd_high_prime_bound hX16 hX1_sqrt hPnt_ub hδ₁_pos hδ₁_le10 hp
        have h2 : (∑ p ∈ primeBand (X ^ (1 / (2 + δ₁))) (X ^ (1 / 2 : ℝ)), (1 : ℝ) / (p : ℝ)) ≤ δ₁ := by
          have hd := hX_tail X hX_tail'
          rw [Real.dist_eq, abs_lt] at hd
          have hlog_le : Real.log ((1 / 2 : ℝ) / (1 / (2 + δ₁))) ≤ δ₁ / 2 := by
            have hr : (1 / 2 : ℝ) / (1 / (2 + δ₁)) = 1 + δ₁ / 2 := by field_simp [(by linarith : 2 + δ₁ ≠ 0)]
            rw [hr]
            linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + δ₁ / 2)]
          linarith
        have h3 := div_le_div_of_nonneg_right
          (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hden_pos.le
        have heq : 4 * (X / Real.log X) * δ₁ / (X / (2 * Real.log X)) = 8 * δ₁ := by
          field_simp [(by linarith : X ≠ 0), hlogX.ne']; ring
        rw [heq] at h3
        linarith
      let phiTerm : ℕ → ℝ := fun p =>
        (PhiOdd (X / (p : ℝ)) (Real.log (X / (p : ℝ)) / Real.log (p : ℝ)) : ℝ) / (X / (2 * Real.log X))
      have hphi_nn : ∀ p, 0 ≤ phiTerm p := fun _ => by dsimp only [phiTerm]; positivity
      have htail_phi : (∑ p ∈ primeBand (X ^ (1 / (2 + δ₁))) (X ^ (1 / 2 : ℝ)), phiTerm p) ≤ ε / 16 := by
        dsimp only [phiTerm]; rw [← Finset.sum_div]; exact hTail_sum
      have hBuch_lo' : ((primeBand (X / 2) X).card : ℝ) / (X / (2 * Real.log X)) +
          ∑ p ∈ primeBand (X ^ (1 / u)) (X ^ (1 / 2 : ℝ)), phiTerm p ≤
          (PhiOdd X u : ℝ) / (X / (2 * Real.log X)) := by
        have h1 := div_le_div_of_nonneg_right hBuch_lo hden_pos.le
        rwa [add_div, Finset.sum_div] at h1
      have hBuch_hi' : (PhiOdd X u : ℝ) / (X / (2 * Real.log X)) ≤
          ((primeBand (X / 2) X).card : ℝ) / (X / (2 * Real.log X)) +
          (∑ p ∈ primeBand (X ^ (1 / u)) (X ^ (1 / 2 : ℝ)), phiTerm p) + ε / 16 := by
        have h1 := div_le_div_of_nonneg_right hBuch_hi hden_pos.le
        rw [add_div, Finset.sum_add_distrib, add_div, Finset.sum_div] at h1
        dsimp only [phiTerm]
        linarith
      -- Split depending on whether u ≤ 2 + δ₁ or 2 + δ₁ < u
      by_cases hu_small : u ≤ 2 + δ₁
      · have hsub : primeBand (X ^ (1 / u)) (X ^ (1 / 2 : ℝ)) ⊆
            primeBand (X ^ (1 / (2 + δ₁))) (X ^ (1 / 2 : ℝ)) := by
          intro p hp
          obtain ⟨hpr, h1, h2⟩ := (mem_primeBand (by positivity) (by positivity)).mp hp
          refine (mem_primeBand (by positivity) (by positivity)).mpr ⟨hpr, ?_, h2⟩
          exact lt_of_le_of_lt
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (one_div_le_one_div_of_le (by linarith) hu_small)) h1
        have hsum_ub : (∑ p ∈ primeBand (X ^ (1 / u)) (X ^ (1 / 2 : ℝ)), phiTerm p) ≤ ε / 16 :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hphi_nn p).trans htail_phi
        have hsum_nn : 0 ≤ ∑ p ∈ primeBand (X ^ (1 / u)) (X ^ (1 / 2 : ℝ)), phiTerm p :=
          Finset.sum_nonneg fun p _ => hphi_nn p
        have hF_close : 1 ≤ Fbuch u ∧ Fbuch u ≤ 1 + δ₁ := by
          have h1 := Fbuch_lipschitz (a := 2) (b := u) (by norm_num) hu_gt2.le
          rw [Fbuch_of_le_two le_rfl] at h1
          exact ⟨by linarith, by linarith⟩
        rw [abs_le] at hPr_err ⊢
        constructor <;> linarith
      · have hu_big : 2 + δ₁ < u := lt_of_not_ge hu_small
        have hKh_eq : (K : ℝ) * h = (k : ℝ) + 2 - (1 + δ₁) := by dsimp only [h]; field_simp [hK_pos.ne']
        exact PhiOdd_uniform_step_large hX16 hXih_sqrt rfl hU3 (by dsimp only [K]; omega)
          hδ₁_pos hδ₁_eps hh_pos hKh_eq hUh (fun _ => rfl) hε hε_le1 rfl rfl hu_big hu_leU
          (fun _ => rfl) hphi_nn hBuch_lo' hBuch_hi' hPr_err htail_phi hIH (hCells X hX_cells)

lemma PhiOdd_tendsto {u : ℝ} (hu : 1 < u) :
    Tendsto (fun X : ℝ => (PhiOdd X u : ℝ) / (X / (2 * Real.log X))) atTop (𝓝 (Fbuch u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := (u - 1) / 2
  let k : ℕ := ⌈u⌉₊
  obtain ⟨X₀, _, h⟩ := PhiOdd_uniform_asymptotic k δ (ε / 2) (by dsimp only [δ]; linarith) (by positivity)
  refine ⟨X₀, fun X hX => ?_⟩
  rw [Real.dist_eq]
  exact (h X hX u (by dsimp only [δ]; linarith) (by dsimp only [k]; linarith [Nat.le_ceil u])).trans_lt (by linarith)

private lemma card_filter_n_eq (H : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ((Finset.range H).filter (fun x => Q (4 * H / 2 + 2 * x + 1))).card =
      ((Finset.Ioc ⌊((4 * H : ℕ) : ℝ) / 2⌋₊ ⌊((4 * H : ℕ) : ℝ)⌋₊).filter fun k => Odd k ∧ Q k).card := by
  have hfl1 : ⌊((4 * H : ℕ) : ℝ) / 2⌋₊ = 2 * H := by
    have : ((4 * H : ℕ) : ℝ) / 2 = ((2 * H : ℕ) : ℝ) := by push_cast; ring
    rw [this, Nat.floor_natCast]
  have hfl2 : ⌊((4 * H : ℕ) : ℝ)⌋₊ = 4 * H := Nat.floor_natCast _
  rw [hfl1, hfl2]
  refine Finset.card_bij (fun x _ => 4 * H / 2 + 2 * x + 1) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxH, hQx⟩ := Finset.mem_filter.mp hx
    have hxlt : x < H := Finset.mem_range.mp hxH
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ⟨H + x, by omega⟩, hQx⟩
  · intro x₁ _ x₂ _ heq; omega
  · intro k hk
    obtain ⟨hkIoc, hodd, hQk⟩ := Finset.mem_filter.mp hk
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hkIoc
    rcases hodd with ⟨r, hr⟩
    refine ⟨r - H, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    have heq : 4 * H / 2 + 2 * (r - H) + 1 = k := by omega
    rwa [heq]

lemma lc1_set_cards {a : ℝ} (_ha0 : 0 < a) (ha4 : a < 1 / 4) {M : ℕ} (hM : 1 ≤ M) :
    let H : ℕ := 2 ^ M
    let N := 4 * H
    let G := Finset.range H
    let n := fun x : ℕ => N / 2 + 2 * x + 1
    let P := G.filter fun x => (n x).Prime
    let R := G.filter fun x => N < (n x).minFac ^ 4
    let C := (G.filter fun x => (N : ℝ) ^ a < ((n x).minFac : ℝ)) \ (R \ P)
    P.card = (primeBand ((N : ℝ) / 2) (N : ℝ)).card ∧
    (C.card : ℝ) = (PhiOdd (N : ℝ) (1 / a) : ℝ) - (PhiOdd (N : ℝ) 4 : ℝ) +
      ((primeBand ((N : ℝ) / 2) (N : ℝ)).card : ℝ) := by
  intro H N G n P R C
  have hH2 : 2 ≤ H := by
    dsimp only [H]
    exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hM)
  have hN8 : 8 ≤ N := by dsimp only [N]; omega
  have hP_card : P.card = (primeBand ((N : ℝ) / 2) (N : ℝ)).card := by
    have h1 := card_filter_n_eq H Nat.Prime
    change P.card = _ at h1
    rw [h1]
    unfold primeBand
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hk, _, hp⟩; exact ⟨hk, hp⟩
    · rintro ⟨hk, hp⟩
      refine ⟨hk, ?_, hp⟩
      have hfl : ⌊((4 * H : ℕ) : ℝ) / 2⌋₊ = 2 * H := by
        have : ((4 * H : ℕ) : ℝ) / 2 = ((2 * H : ℕ) : ℝ) := by push_cast; ring
        rw [this, Nat.floor_natCast]
      rw [hfl] at hk
      rcases hp.eq_two_or_odd with rfl | hodd
      · omega
      · exact Nat.odd_iff.mpr hodd
  have hR_card : R.card = PhiOdd (N : ℝ) 4 := by
    have h1 := card_filter_n_eq H (fun k => N < k.minFac ^ 4)
    change R.card = _ at h1
    rw [h1]
    unfold PhiOdd oddRough
    congr 1
    ext k
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hk, hodd, hlt⟩
      refine ⟨hk, hodd, ?_⟩
      have hltR : (N : ℝ) < (k.minFac : ℝ) ^ 4 := by exact_mod_cast hlt
      have hp := Real.rpow_lt_rpow (by positivity) hltR (by norm_num : (0 : ℝ) < 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hp
      norm_num at hp
      exact hp
    · rintro ⟨hk, hodd, hlt⟩
      refine ⟨hk, hodd, ?_⟩
      have hp := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hp
      norm_num at hp
      exact_mod_cast hp
  let Aa := G.filter fun x => (N : ℝ) ^ a < ((n x).minFac : ℝ)
  have hAa_card : Aa.card = PhiOdd (N : ℝ) (1 / a) := by
    have h1 := card_filter_n_eq H (fun k => (N : ℝ) ^ a < (k.minFac : ℝ))
    change Aa.card = _ at h1
    rw [h1]
    unfold PhiOdd oddRough
    rw [one_div_one_div]
  have hPR : P ⊆ R := by
    intro x hx
    obtain ⟨hxG, hp⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxG, ?_⟩
    rw [hp.minFac_eq]
    have hnx : 2 * H < n x := by dsimp only [n, N]; omega
    have h4 : 4 * H < (2 * H) ^ 4 := by
      have h1 : H ≤ H * H := Nat.le_mul_self H
      have h2 : H * H ≤ (H * H) * (H * H) := Nat.le_mul_self (H * H)
      have h3 : (2 * H) ^ 4 = 16 * ((H * H) * (H * H)) := by ring
      omega
    have hpow : (2 * H) ^ 4 ≤ (n x) ^ 4 := Nat.pow_le_pow_left hnx.le 4
    dsimp only [N]; omega
  have hRA : R ⊆ Aa := by
    intro x hx
    obtain ⟨hxG, hlt⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxG, ?_⟩
    have hltR : (N : ℝ) < ((n x).minFac : ℝ) ^ 4 := by exact_mod_cast hlt
    have hp := Real.rpow_lt_rpow (by positivity) hltR (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hp
    norm_num at hp
    have hpow_le : (N : ℝ) ^ a ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) ha4.le
    exact lt_of_le_of_lt hpow_le hp
  have hRP_sub : R \ P ⊆ Aa := Finset.sdiff_subset.trans hRA
  have hC_nat : C.card = Aa.card - (R.card - P.card) := by
    change (Aa \ (R \ P)).card = _
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hRP_sub,
        Finset.card_sdiff, Finset.inter_eq_left.mpr hPR]
  have hPR_le : P.card ≤ R.card := Finset.card_le_card hPR
  have hRA_le : R.card ≤ Aa.card := Finset.card_le_card hRA
  have hC_real : (C.card : ℝ) = (Aa.card : ℝ) - (R.card : ℝ) + (P.card : ℝ) := by
    rw [hC_nat, Nat.cast_sub (by omega), Nat.cast_sub hPR_le]
    ring
  exact ⟨hP_card, by rw [hC_real, hAa_card, hR_card, hP_card]⟩

lemma lc1_density_tendsto {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4) :
    Tendsto (fun M : ℕ =>
      let H : ℕ := 2 ^ M
      let N := 4 * H
      let G := Finset.range H
      let n := fun x : ℕ => N / 2 + 2 * x + 1
      let P := G.filter fun x => (n x).Prime
      let R := G.filter fun x => N < (n x).minFac ^ 4
      let C := (G.filter fun x => (N : ℝ) ^ a < ((n x).minFac : ℝ)) \ (R \ P)
      (3 / 73 : ℝ) * (C.card : ℝ) / (P.card : ℝ)) atTop (𝓝 (vFunc a)) := by
  let X : ℕ → ℝ := fun M => ((4 * 2 ^ M : ℕ) : ℝ)
  have hX_top : Tendsto X atTop atTop := by
    have h2 : Tendsto (fun M : ℕ => (2 : ℝ) ^ M) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have h4 := h2.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
    refine h4.congr fun M => by dsimp only [X]; push_cast; ring
  have hA := (PhiOdd_tendsto (u := 1 / a) (by rw [one_lt_div ha0]; linarith)).comp hX_top
  have hR := (PhiOdd_tendsto (u := 4) (by norm_num)).comp hX_top
  have hP := primeBand_half_tendsto.comp hX_top
  have hratio := (((hA.sub hR).add hP).div hP one_ne_zero).const_mul (3 / 73 : ℝ)
  have hlim : (3 / 73 : ℝ) * ((Fbuch (1 / a) - Fbuch 4 + 1) / 1) = vFunc a := by
    dsimp only [vFunc]; ring
  rw [hlim] at hratio
  refine hratio.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hX_top.eventually_gt_atTop 2] with M hM hX2
  obtain ⟨hP_eq, hC_eq⟩ := lc1_set_cards ha0 ha4 hM
  change (3 / 73 : ℝ) *
      (((PhiOdd (X M) (1 / a) : ℝ) / (X M / (2 * Real.log (X M))) -
        (PhiOdd (X M) 4 : ℝ) / (X M / (2 * Real.log (X M))) +
        ((primeBand (X M / 2) (X M)).card : ℝ) / (X M / (2 * Real.log (X M)))) /
      (((primeBand (X M / 2) (X M)).card : ℝ) / (X M / (2 * Real.log (X M))))) = _
  dsimp only
  rw [hP_eq, hC_eq]
  have hD : X M / (2 * Real.log (X M)) ≠ 0 :=
    div_ne_zero (by linarith) (mul_ne_zero two_ne_zero (Real.log_pos (by linarith)).ne')
  have hnum : (PhiOdd (X M) (1 / a) : ℝ) / (X M / (2 * Real.log (X M))) -
      (PhiOdd (X M) 4 : ℝ) / (X M / (2 * Real.log (X M))) +
      ((primeBand (X M / 2) (X M)).card : ℝ) / (X M / (2 * Real.log (X M))) =
      ((PhiOdd (X M) (1 / a) : ℝ) - (PhiOdd (X M) 4 : ℝ) +
        ((primeBand (X M / 2) (X M)).card : ℝ)) / (X M / (2 * Real.log (X M))) := by
    ring
  rw [hnum, div_div_div_cancel_right₀ hD]
  ring

end

end Conjectures.TriangleLogSaving.Lc1Aux
