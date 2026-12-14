import Conjectures.Erdos.EpsMrtL2ShortVariance.Pretentious
import Conjectures.Goldbach.DyadicCellShortPrimeFloor

namespace MrtShortVariance

open Complex Filter Finset OAI.JointDickman
open scoped Classical Topology

noncomputable section

private theorem rpow_exp_decay (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun x : ℝ => x ^ a * Real.exp (-c * x ^ b)) atTop (𝓝 0) := by
  apply ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a / b) c hc).comp
    (tendsto_rpow_atTop hb)).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, ← Real.rpow_mul hx, show b * (a / b) = a by field_simp]

private theorem eventual_block_budget (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ u : ℝ, L ^ (67 / 100 : ℝ) ≤ u → 1 ≤ u →
      C * (L / u + 1) ^ 6 * Real.exp (-(u ^ 3) / ((10 ^ 15 : ℝ) * L ^ 2)) +
        4 * Real.exp (-u / 3) ≤ 1 / L := by
  let F := fun L : ℝ =>
    (64 * C) * (L ^ (7 : ℝ) * Real.exp (-(1 / (10 ^ 15 : ℝ)) * L ^ (1 / 100 : ℝ))) +
    4 * (L ^ (1 : ℝ) * Real.exp (-(1 / 3 : ℝ) * L ^ (67 / 100 : ℝ)))
  have hF : Tendsto F atTop (𝓝 0) := by
    have h₁ := (rpow_exp_decay 7 (by norm_num : 0 < (1 / 100 : ℝ))
      (by norm_num : 0 < 1 / (10 ^ 15 : ℝ))).const_mul (64 * C)
    have h₂ := (rpow_exp_decay 1 (by norm_num : 0 < (67 / 100 : ℝ))
      (by norm_num : 0 < (1 / 3 : ℝ))).const_mul 4
    simpa only [F, mul_zero, add_zero] using h₁.add h₂
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hF.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))]
    with L hL hF
  intro u hu hu1
  have hL0 : 0 < L := by linarith
  have hu0 : 0 < u := by linarith
  have hdiv : L / u + 1 ≤ 2 * L := by linarith [div_le_self hL0.le hu1]
  have hpow : L ^ (201 / 100 : ℝ) ≤ u ^ 3 := by
    rw [show (201 / 100 : ℝ) = (67 / 100 : ℝ) * (3 : ℕ) by norm_num,
      Real.rpow_mul_natCast hL0.le]
    exact pow_le_pow_left₀ (by positivity) hu 3
  have hpow' : L ^ (1 / 100 : ℝ) * L ^ 2 = L ^ (201 / 100 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL0]
    norm_num
  have hexp : -(u ^ 3) / ((10 ^ 15 : ℝ) * L ^ 2) ≤
      -(1 / (10 ^ 15 : ℝ)) * L ^ (1 / 100 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < (10 ^ 15 : ℝ) * L ^ 2)).mpr
    calc
      -u ^ 3 ≤ -(L ^ (201 / 100 : ℝ)) := neg_le_neg hpow
      _ = _ := by rw [← hpow']; ring
  have hfirst := mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv 6) hC)
    (Real.exp_le_exp.mpr hexp) (by positivity) (by positivity)
  have hsecond : 4 * Real.exp (-u / 3) ≤
      4 * Real.exp (-(1 / 3 : ℝ) * L ^ (67 / 100 : ℝ)) := by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    linarith
  have he :
      (C * (2 * L) ^ 6 * Real.exp (-(1 / (10 ^ 15 : ℝ)) * L ^ (1 / 100 : ℝ)) +
        4 * Real.exp (-(1 / 3 : ℝ) * L ^ (67 / 100 : ℝ))) * L = F L := by
    dsimp only [F]
    rw [Real.rpow_one, Real.rpow_ofNat]
    ring
  apply (le_div_iff₀ hL0).mpr
  exact (mul_le_mul_of_nonneg_right (add_le_add hfirst hsecond) hL0.le).trans (he.trans_le hF)

private theorem sum_dyadic_blocks (f : ℕ → ℂ) (hf : f 0 = 0) (K : ℕ) :
    (∑ n ∈ range (2 ^ K), f n) =
      ∑ k ∈ range K, ∑ j ∈ range (2 ^ k), f (2 ^ k + j) := by
  induction K with
  | zero => simp [hf]
  | succ k ih => rw [pow_succ, Nat.mul_two, sum_range_add, ih, sum_range_succ]

private theorem norm_dyadic_block_le_one (s : ℂ) (hs : 1 ≤ s.re) (k : ℕ) :
    ‖∑ j ∈ range (2 ^ k), ((2 ^ k + j : ℕ) : ℂ) ^ (-s)‖ ≤ 1 := by
  let M : ℕ := 2 ^ k
  have hm : 0 < M := by dsimp [M]; positivity
  have hmR : (0 : ℝ) < M := by exact_mod_cast hm
  change ‖∑ j ∈ range M, ((M + j : ℕ) : ℂ) ^ (-s)‖ ≤ 1
  calc
    _ ≤ ∑ j ∈ range M, (1 / (M : ℝ)) := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro j _
      have hp : (0 : ℝ) < (M + j : ℕ) := by positivity
      have h₁ : (1 : ℝ) ≤ (M + j : ℕ) := by exact_mod_cast (show 1 ≤ M + j by omega)
      rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hp, neg_re]
      apply (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith : -s.re ≤ -1)).trans
      rw [Real.rpow_neg_one, ← one_div]
      apply one_div_le_one_div_of_le hmR
      exact_mod_cast Nat.le_add_right M j
    _ = 1 := by
      rw [sum_const, card_range, nsmul_eq_mul]
      field_simp

private theorem dyadic_block_decay :
    ∀ᶠ L : ℝ in atTop, ∀ (k : ℕ) (s : ℂ),
      L ^ (67 / 100 : ℝ) ≤ (k : ℝ) * Real.log 2 →
      (k : ℝ) * Real.log 2 ≤ (100 / 49 : ℝ) * L →
      1 ≤ s.re → |s.im| = Real.exp L →
      ‖∑ j ∈ range (2 ^ k), ((2 ^ k + j : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / L := by
  obtain ⟨C, hC, hlogPhase⟩ := OAI.V2.V1ro
  filter_upwards [eventual_block_budget C (by linarith), eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 67 / 100)).eventually_ge_atTop 3]
    with L hbudget hL hlarge
  intro k s hklo hkhi hs ht
  let M : ℕ := 2 ^ k
  let u : ℝ := Real.log M
  let lam : ℝ := L / u
  have hM : 1 ≤ M := Nat.one_le_pow k 2 (by norm_num)
  have hMp : (0 : ℝ) < M := by exact_mod_cast (zero_lt_one.trans_le hM)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hu : u = (k : ℝ) * Real.log 2 := OAI.V2.V1ox k
  have hu3 : 3 ≤ u := hlarge.trans (by rwa [hu])
  have hu0 : 0 < u := by linarith
  have hk3 : 3 ≤ k := by
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans_eq
      (by norm_num)
    have hku : u ≤ k := by
      rw [hu]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    exact_mod_cast hu3.trans hku
  have hlam : 49 / 100 ≤ lam := by
    apply (le_div_iff₀ hu0).mpr
    rw [hu]
    linarith
  have ht' : |-s.im| = (M : ℝ) ^ lam := by
    rw [abs_neg, ht, Real.rpow_def_of_pos hMp]
    congr 1
    change L = u * (L / u)
    field_simp
  let W := C * (lam + 1) ^ 6 * (M : ℝ) ^ (-1 / ((10 ^ 15 : ℝ) * lam ^ 2))
  have hphase (j : ℕ) (hj : j ≤ M) :
      ‖∑ i ∈ range j, Complex.exp (I * ((-s.im * Real.log ((M : ℝ) + i) : ℝ) : ℂ))‖ ≤
        (M : ℝ) * W + 4 * (M : ℝ) ^ (2 / 3 : ℝ) := by
    simpa only [add_zero] using hlogPhase M j hM hj 0 (-s.im) lam (by simp) hlam
      (OAI.V2.V1yc hk3).2 ht'
  have hj := OAI.V2.V1i7 hMp s (by linarith) M _ hphase
  have hj' : ‖∑ j ∈ range M, ((M + j : ℕ) : ℂ) ^ (-s)‖ ≤
      (M : ℝ) ^ (-s.re) * ((M : ℝ) * W + 4 * (M : ℝ) ^ (2 / 3 : ℝ)) := by
    simpa only [Nat.cast_add, ofReal_add, ofReal_natCast] using hj
  have hw : 0 ≤ W := by unfold W; positivity
  have hminor : (M : ℝ) ^ (-s.re) ≤ (M : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  apply hj'.trans
  apply (mul_le_mul_of_nonneg_right hminor (by positivity)).trans
  have hwEq : W = C * (L / u + 1) ^ 6 * Real.exp (-(u ^ 3) / ((10 ^ 15 : ℝ) * L ^ 2)) := by
    dsimp only [W, lam]
    rw [Real.rpow_def_of_pos hMp]
    change C * (L / u + 1) ^ 6 * Real.exp (u * (-1 / ((10 ^ 15 : ℝ) * (L / u) ^ 2))) = _
    congr 2
    field_simp
  have he :
      (M : ℝ) ^ (-1 : ℝ) * ((M : ℝ) * W + 4 * (M : ℝ) ^ (2 / 3 : ℝ)) =
        W + 4 * Real.exp (-u / 3) := by
    rw [mul_add, ← mul_assoc, Real.rpow_neg_one, inv_mul_cancel₀ hMp.ne', one_mul]
    rw [show (M : ℝ)⁻¹ = (M : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]]
    rw [mul_left_comm, ← Real.rpow_add hMp, Real.rpow_def_of_pos hMp]
    congr 2
    exact congrArg Real.exp (by change u * (-1 + 2 / 3) = -u / 3; ring)
  rw [he, hwEq]
  exact hbudget u (by rwa [hu]) (by linarith)

private theorem zeta_saving_large :
    ∀ᶠ L : ℝ in atTop, ∀ s : ℂ,
      1 < s.re → s.re ≤ 2 → |s.im| = Real.exp L →
      ‖riemannZeta s‖ ≤ 16 * L ^ (67 / 100 : ℝ) := by
  filter_upwards [dyadic_block_decay, eventually_ge_atTop (100 : ℝ)] with L hblocks hL
  intro s hs hs2 ht
  let K := OAI.V2.Vce L
  let K₀ := ⌈2 * L ^ (67 / 100 : ℝ)⌉₊
  obtain ⟨hK, hKlog, hKlin, hNlo, _⟩ := OAI.V2.V1fu hL
  change 1 ≤ 2 ^ K - 1 at hK
  change (K : ℝ) * Real.log 2 ≤ (100 / 49 : ℝ) * L at hKlog
  change (K : ℝ) ≤ 4 * L + 2 at hKlin
  change (Real.exp L) ^ 2 ≤ ((2 ^ K - 1 : ℕ) : ℝ) at hNlo
  have hL0 : 0 < L := by linarith
  have hLp : 1 ≤ L ^ (67 / 100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have he : 1 ≤ Real.exp L := Real.one_le_exp (by linarith)
  have hcut := zeta_cutoff_bound hs hs2 hK (by rwa [ht])
    (by rw [ht]; exact (le_self_pow₀ he (by norm_num : 2 ≠ 0)).trans hNlo)
  let f := fun n : ℕ => if n = 0 then (0 : ℂ) else (n : ℂ) ^ (-s)
  have heq : (∑ n ∈ Icc (1 : ℕ) (2 ^ K - 1), (n : ℂ) ^ (-s)) =
      ∑ n ∈ range (2 ^ K), f n := by
    have hsubset : Icc 1 (2 ^ K - 1) ⊆ range (2 ^ K) := by
      intro n hn
      have := (mem_Icc.mp hn).2
      have : 0 < (2 ^ K : ℕ) := by positivity
      exact mem_range.mpr (by omega)
    calc
      _ = ∑ n ∈ Icc (1 : ℕ) (2 ^ K - 1), f n := by
        apply sum_congr rfl
        intro n hn
        simp [f, Nat.ne_of_gt (mem_Icc.mp hn).1]
      _ = _ := by
        apply sum_subset hsubset
        intro n hn hn'
        simp only [mem_range, mem_Icc, not_and_or, not_le] at hn hn'
        have hzero : n = 0 := by omega
        simp [f, hzero]
  rw [heq, sum_dyadic_blocks f (by simp [f])] at hcut
  have hlog2lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    simpa only [show 1 - (2 : ℝ)⁻¹ = 1 / 2 by norm_num] using
      (Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2))
  have hblock (k : ℕ) (hk : k ∈ range K) :
      ‖∑ j ∈ range (2 ^ k), f (2 ^ k + j)‖ ≤
        (if k < K₀ then 1 else 0) + 1 / L := by
    have hid : (∑ j ∈ range (2 ^ k), f (2 ^ k + j)) =
        ∑ j ∈ range (2 ^ k), ((2 ^ k + j : ℕ) : ℂ) ^ (-s) := by
      apply sum_congr rfl
      intro j _
      have hp : 0 < (2 ^ k + j : ℕ) := by positivity
      exact ite_eq_right hp.ne'
    rw [hid]
    by_cases hk₀ : k < K₀
    · simp only [hk₀, ite_true]
      exact (norm_dyadic_block_le_one s hs.le k).trans (le_add_of_nonneg_right (by positivity))
    · simp only [hk₀, ite_false, zero_add]
      apply hblocks k s _ _ hs.le ht
      · have h₁ : (K₀ : ℝ) ≤ k := by exact_mod_cast le_of_not_gt hk₀
        have h₂ : 2 * L ^ (67 / 100 : ℝ) ≤ (K₀ : ℝ) := Nat.le_ceil _
        have h₃ := mul_le_mul_of_nonneg_right (h₂.trans h₁) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have h₄ := mul_le_mul_of_nonneg_left hlog2lo (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
        linarith
      · have hkR : (k : ℝ) ≤ K := by exact_mod_cast (mem_range.mp hk).le
        exact (mul_le_mul_of_nonneg_right hkR (by linarith)).trans hKlog
  have hfilter : (range K).filter (fun k => k < K₀) ⊆ range K₀ := by
    intro k hk
    exact mem_range.mpr (mem_filter.mp hk).2
  have hsum : (∑ k ∈ range K, (if k < K₀ then 1 else 0 : ℝ)) ≤ K₀ := by
    rw [← sum_filter]
    have hcard : (((range K).filter (fun k => k < K₀)).card : ℝ) ≤ ((range K₀).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card hfilter)
    simpa only [sum_const, nsmul_eq_mul, mul_one, card_range] using
      hcard
  have hK₀ : (K₀ : ℝ) ≤ 2 * L ^ (67 / 100 : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (show 0 ≤ 2 * L ^ (67 / 100 : ℝ) by positivity)).le
  have hKdiv : (K : ℝ) * (1 / L) ≤ 6 := by
    rw [mul_one_div]
    exact (div_le_iff₀ hL0).mpr (by linarith)
  let S := ∑ k ∈ range K, ∑ j ∈ range (2 ^ k), f (2 ^ k + j)
  have hS : ‖S‖ ≤ (K₀ : ℝ) + (K : ℝ) * (1 / L) := by
    apply (norm_sum_le _ _).trans ((sum_le_sum hblock).trans _)
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    exact add_le_add hsum le_rfl
  have htotal : ‖riemannZeta s‖ ≤ ‖riemannZeta s - S‖ + ‖S‖ := by
    simpa only [sub_add_cancel] using norm_add_le (riemannZeta s - S) S
  change ‖riemannZeta s - S‖ ≤ 5 at hcut
  linarith

theorem zeta_log_saving {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ t : ℝ, 1 ≤ |t| → |t| ≤ X ^ A →
        ‖riemannZeta (((1 + 1 / Real.log X : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
          C * (Real.log X) ^ (67 / 100 : ℝ) := by
  obtain ⟨D, hD, hsmall⟩ := zeta_log_frequency_norm (A := 1) (by norm_num)
  obtain ⟨L₀, hlarge⟩ := eventually_atTop.mp zeta_saving_large
  let C := max D (16 * A ^ (67 / 100 : ℝ))
  refine ⟨C, hD.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop L₀]
    with X hX hL
  intro t h₁ h₂
  have hXp : 0 < X := (Real.exp_pos _).trans_le hX
  have hlog : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hXp).mpr hX
  have hlogp : 0 < Real.log X := by linarith
  let s : ℂ := ((1 + 1 / Real.log X : ℝ) : ℂ) + (t : ℂ) * I
  have hsr : s.re = 1 + 1 / Real.log X := by simp [s, mul_re]
  have hsi : s.im = t := by simp [s, mul_im]
  change ‖riemannZeta s‖ ≤ _
  by_cases ht : |t| ≤ Real.log X
  · have h := hsmall X hX t h₁ (by simpa only [Real.rpow_one] using ht)
    apply h.trans
    exact mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)) (by positivity) (by positivity)
  · have ht0 : 0 < |t| := by linarith
    have hLL : L₀ ≤ Real.log |t| :=
      (show L₀ ≤ Real.log (Real.log X) from hL).trans
        (Real.log_le_log hlogp (le_of_not_ge ht))
    have h := hlarge _ hLL s (by rw [hsr]; linarith [one_div_pos.mpr hlogp])
      (by rw [hsr]; linarith [(div_le_one hlogp).mpr hlog])
      (by rw [hsi, Real.exp_log ht0])
    have hlogt := Real.log_le_log ht0 h₂
    rw [Real.log_rpow hXp] at hlogt
    refine h.trans ?_
    calc
      _ ≤ 16 * (A * Real.log X) ^ (67 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Real.log_nonneg h₁) hlogt (by norm_num)) (by norm_num)
      _ = (16 * A ^ (67 / 100 : ℝ)) * (Real.log X) ^ (67 / 100 : ℝ) := by
        rw [Real.mul_rpow (by linarith : 0 ≤ A) hlogp.le, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem logarithmic_repulsion :
    ∀ᶠ X : ℝ in atTop, ∀ (f : ℕ → ℂ), OAI.TwoPointCorrelations.OneBounded f →
      ∀ t₀ t : ℝ, distanceSquared f ⌊X⌋₊ t₀ ≤ distanceSquared f ⌊X⌋₊ t →
      1 ≤ |t - t₀| → |t - t₀| ≤ X ^ (2 : ℝ) →
        (41 / 500 : ℝ) * Real.log (Real.log X) ≤ distanceSquared f ⌊X⌋₊ t := by
  filter_upwards [eventual_cosineDistance_of_zeta_bound
    (A := 2) (a := 67 / 100) (b := 41 / 125) (by norm_num)
    (zeta_log_saving (by norm_num : (1 : ℝ) ≤ 2))]
    with X hX
  intro f hf t₀ t hmin h₁ h₂
  linarith only [hX (t - t₀) h₁ h₂, cosineDistance_le_of_minimizer f hf ⌊X⌋₊ hmin]

end

end MrtShortVariance
