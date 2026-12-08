import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.DigitSetIntrinsicSquareRoot
import Conjectures.Goldbach.KcDeviationSquaresCount
import Conjectures.Goldbach.SingleNPrimeKthPowerGrh
import Conjectures.Goldbach.KcDeviationNearPointBoundsShift.B

/-!
Near-point two-sided bounds along the sparse family M - 2 r^d (frozen statement
KcDeviationNearPointBoundsShift).

Route.  For delta at most 21/40 the hypotheses on h are contradictory.  Otherwise every
admissible interval contains the integers of ((1-delta) h, delta h) and lies in [1, h], so it
suffices that for all but few primes r both initial-segment sums R^-(n, X), R^+(n, X) with
n = M - 2 r^d are within theta h of X S(n) for three values of X (CoreK).

CoreK is proved by a circle method on the thin set: P = prime sum of length X (sign s),
W = prime sum over the window [M - 2H, M + 2H], with major-arc models Pmod, Qmod at
Q0 = floor(M^(1/200)) and width tau0 = M^(1/200)/h.  D = P W - Pmod Qmod has
sup norm at most h^2 M^(-1/300) and L1 norm at most C h (log M)^2; the model coefficient is
X S(n) up to h M^(-1/1000).  Dualising against K = sum over bad r of e(-n_r alpha), a
pointwise Young inequality and the 2j-th moment bound for d-th powers give a power saving.
-/

namespace KcNPS
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase primeSum kernel unitMean coefficient)

-- @@ assembly
theorem assembly_phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

theorem assembly_ii_bdd (f : ℝ → ℂ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C)
    (a b : ℝ) : IntervalIntegrable f MeasureTheory.volume a b := by
  constructor
  · exact (MeasureTheory.integrable_const C).mono' hf.aestronglyMeasurable
      (MeasureTheory.ae_of_all _ hC)
  · exact (MeasureTheory.integrable_const C).mono' hf.aestronglyMeasurable
      (MeasureTheory.ae_of_all _ hC)

theorem assembly_arcSum_bdd (Q : ℕ) (τ : ℝ) (f : ℝ → ℂ) (Bf : ℝ) (hf : ∀ x, ‖f x‖ ≤ Bf) :
    ∃ C : ℝ, ∀ α, ‖arcSum Q τ α f‖ ≤ C := by
  refine ⟨∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    ‖unitMean q a‖ * Bf, fun α => ?_⟩
  unfold arcSum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_))
  split_ifs
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)
  · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (le_trans (norm_nonneg _) (hf 0))

theorem assembly_kernel_bdd (X : ℕ) (β : ℝ) : ‖kernel X β‖ ≤ (X : ℝ) + 1 := by
  unfold kernel
  calc ‖∑ k ∈ Finset.range (X + 1), phase ((k : ℝ) * β)‖
      ≤ ∑ k ∈ Finset.range (X + 1), ‖phase ((k : ℝ) * β)‖ := norm_sum_le _ _
    _ = (X : ℝ) + 1 := by simp [assembly_phase_norm]

theorem assembly_vW_bdd (A B : ℕ) (β : ℝ) : ‖vW A B β‖ ≤ ((Finset.Icc A B).card : ℝ) := by
  unfold vW
  calc _ ≤ ∑ m ∈ Finset.Icc A B, ‖phase ((m : ℝ) * β)‖ := norm_sum_le _ _
    _ = _ := by simp [assembly_phase_norm]

theorem assembly_PW_cont (s : Bool) (X A B : ℕ) :
    Continuous (fun α => Psum s X α * Wsum A B α) := by
  unfold Psum Wsum primeSum phase
  fun_prop

theorem assembly_K_cont (M d : ℕ) (B : Finset ℕ) : Continuous (Kfun M d B) := by
  unfold Kfun phase
  fun_prop

theorem assembly_phi_cont (c : ℝ) : Continuous (fun α : ℝ => phase (-(c * α))) := by
  unfold phase
  fun_prop

theorem assembly_model_ii (s : Bool) (X M : ℕ) (h : ℝ) :
    IntervalIntegrable (fun α => Pmod s X (Q0 M) (τ0 M h) α *
      Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α) MeasureTheory.volume 0 1 := by
  have he : (fun α => Pmod s X (Q0 M) (τ0 M h) α *
      Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α) =
      fun α => Psum s X α * Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α - Dfun s X M h α := by
    funext α; unfold Dfun; ring
  have hm : Measurable (fun α => Pmod s X (Q0 M) (τ0 M h) α *
      Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α) := by
    rw [he]
    exact (assembly_PW_cont s X _ _).measurable.sub (Dfun_measurable s X M h)
  obtain ⟨C1, hC1⟩ := assembly_arcSum_bdd (Q0 M) (τ0 M h) (kernel X) _ (assembly_kernel_bdd X)
  obtain ⟨C2, hC2⟩ := assembly_arcSum_bdd (Q0 M) (τ0 M h)
    (vW (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊)) _ (assembly_vW_bdd _ _)
  refine assembly_ii_bdd _ hm (C1 * C2) (fun α => ?_) 0 1
  rw [norm_mul]
  exact mul_le_mul (hC1 _) (hC2 _) (norm_nonneg _) ((norm_nonneg _).trans (hC1 0))

theorem assembly_young_pt (n : ℕ) (hn : n ≠ 0) (y l : ℝ) (hy : 0 ≤ y) (hl : 0 < l) :
    y * l ^ (n - 1) ≤ l ^ n + y ^ n := by
  rcases le_or_gt y l with hyl | hyl
  · have : y * l ^ (n - 1) ≤ l * l ^ (n - 1) :=
      mul_le_mul_of_nonneg_right hyl (pow_nonneg hl.le _)
    rw [mul_pow_sub_one hn] at this
    linarith [pow_nonneg hy n]
  · have : y * l ^ (n - 1) ≤ y * y ^ (n - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hyl.le _) hy
    rw [mul_pow_sub_one hn] at this
    linarith [pow_nonneg hl.le n]

theorem assembly_Ypow (d : ℕ) (hd : 1 ≤ d) (h : ℝ) (hh : 0 ≤ h) :
    Yof d h ^ d * 2 ^ (d + 3) = h ∧ 0 ≤ Yof d h := by
  unfold Yof
  have hc : (2 : ℝ) ^ (-(d : ℝ) - 3) * 2 ^ (d + 3) = 1 := by
    have : (-(d : ℝ) - 3) = -((d + 3 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    exact inv_mul_cancel₀ (by positivity)
  have hc0 : 0 ≤ (2 : ℝ) ^ (-(d : ℝ) - 3) * h := by positivity
  refine ⟨?_, Real.rpow_nonneg hc0 _⟩
  rw [one_div, Real.rpow_inv_natCast_pow hc0 (by omega)]
  calc (2 : ℝ) ^ (-(d : ℝ) - 3) * h * 2 ^ (d + 3)
      = ((2 : ℝ) ^ (-(d : ℝ) - 3) * 2 ^ (d + 3)) * h := by ring
    _ = h := by rw [hc, one_mul]

/-- Absorption form of the pointwise Young inequality. -/
theorem young_absorb (j : ℕ) (hj : 1 ≤ j) (b a E : ℝ) (hb : 0 ≤ b) (ha : 0 < a) (hE : 0 ≤ E)
    (H : ∀ l : ℝ, 0 < l → b * l ^ (2 * j - 1) ≤ l ^ (2 * j) * a + E) :
    b ^ (2 * j) ≤ 2 * (2 * a) ^ (2 * j - 1) * E := by
  rcases hb.eq_or_lt with hb0 | hbpos
  · rw [← hb0, zero_pow (by omega)]
    have : 0 ≤ (2 * a) ^ (2 * j - 1) := by positivity
    positivity
  · obtain ⟨l, hl_def⟩ : ∃ l : ℝ, l = b / (2 * a) := ⟨_, rfl⟩
    have hl : 0 < l := by rw [hl_def]; positivity
    have H1 := H l hl
    have hbl : b = 2 * a * l := by rw [hl_def]; field_simp
    obtain ⟨p, hp⟩ : ∃ p, p = 2 * j - 1 := ⟨_, rfl⟩
    have hp2 : 2 * j = p + 1 := by omega
    rw [← hp, hp2] at H1
    rw [← hp, hp2]
    have h3 : b * l ^ p = 2 * a * l ^ (p + 1) := by rw [hbl, pow_succ]; ring
    have h2 : a * l ^ (p + 1) ≤ E := by linarith
    calc b ^ (p + 1) = 2 * (2 * a) ^ p * (a * l ^ (p + 1)) := by
          rw [hbl, mul_pow, pow_succ (2 * a)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Duality: deviations from the model coefficient summed over B. -/
theorem sum_dev_eq_integral (s : Bool) (X M d : ℕ) (h : ℝ) (B : Finset ℕ)
    (hB : ∀ r ∈ B, (M - 2 * ⌊h⌋₊) + X ≤ M - 2 * r ^ d ∧ (M - 2 * r ^ d) + X ≤ M + 2 * ⌊h⌋₊) :
    (∫ α in (0:ℝ)..1, Dfun s X M h α * Kfun M d B α) =
      ∑ r ∈ B, (((Rs s (M - 2 * r ^ d) X : ℝ) : ℂ) -
        ∫ α in (0:ℝ)..1, Pmod s X (Q0 M) (τ0 M h) α *
          Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α *
            phase (-(((M - 2 * r ^ d : ℕ) : ℝ) * α))) := by
  classical
  have expand : ∀ α, Dfun s X M h α * Kfun M d B α =
      ∑ r ∈ B, (Psum s X α * Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α *
          phase (-(((M - 2 * r ^ d : ℕ) : ℝ) * α)) -
        Pmod s X (Q0 M) (τ0 M h) α *
          Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α *
            phase (-(((M - 2 * r ^ d : ℕ) : ℝ) * α))) := by
    intro α
    unfold Kfun
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    unfold Dfun
    ring
  have i1 : ∀ r : ℕ, IntervalIntegrable (fun α => Psum s X α *
      Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α * phase (-(((M - 2 * r ^ d : ℕ) : ℝ) * α)))
      MeasureTheory.volume 0 1 := fun r =>
    ((assembly_PW_cont s X _ _).mul (assembly_phi_cont _)).intervalIntegrable 0 1
  have i2 : ∀ r : ℕ, IntervalIntegrable (fun α => Pmod s X (Q0 M) (τ0 M h) α *
          Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α *
            phase (-(((M - 2 * r ^ d : ℕ) : ℝ) * α))) MeasureTheory.volume 0 1 := fun r =>
    (assembly_model_ii s X M h).mul_continuousOn (assembly_phi_cont _).continuousOn
  rw [intervalIntegral.integral_congr (fun α _ => expand α)]
  rw [intervalIntegral.integral_finsetSum (fun r _ => (i1 r).sub (i2 r))]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  rw [intervalIntegral.integral_sub (i1 r) (i2 r), coef_R s X _ _ _ (hB r hr).1 (hB r hr).2]

theorem core_K : CoreK := by
  intro d hd ϑ hϑ
  obtain ⟨j, hj, hEj⟩ := energyK d hd
  obtain ⟨Cu, hCu, hEu⟩ := hEj (1/1000) (by norm_num)
  obtain ⟨CL, ML, hCL, hL1⟩ := L1D
  obtain ⟨MD, hsupD⟩ := supD
  obtain ⟨Mm, hmain⟩ := mainterm_close
  obtain ⟨p, hp⟩ : ∃ p, p = 2 * j - 1 := ⟨_, rfl⟩
  have hp2 : 2 * j = p + 1 := by omega
  have hpj : ((p + 1 : ℕ) : ℝ) = 2 * (j : ℝ) := by rw [← hp2]; push_cast; ring
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * (2 * CL) ^ p * Cu * 2 ^ (d + 3) * 3 ^ (p + 1) *
      (3 : ℝ) ^ (1/1000 : ℝ) := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; positivity
  have ev1 : ∀ᶠ x : ℝ in Filter.atTop, x ^ (-(1/1000 : ℝ)) < ϑ / 2 :=
    (tendsto_order.1 (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/1000))).2 _
      (by positivity)
  have ev2 : ∀ᶠ x : ℝ in Filter.atTop,
      K * Real.log x ^ (2 * p) ≤ (ϑ / 4) ^ (p + 1) * x ^ (1/3000 : ℝ) := by
    have lo := (isLittleO_log_rpow_rpow_atTop ((2 * p : ℕ) : ℝ)
      (by norm_num : (0:ℝ) < 1/3000)).bound (c := (ϑ / 4) ^ (p + 1) / K) (by positivity)
    filter_upwards [lo, Filter.eventually_ge_atTop (1:ℝ)] with x hx hx1
    rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (Real.log_nonneg hx1) _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    calc K * Real.log x ^ (2 * p) ≤ K * ((ϑ / 4) ^ (p + 1) / K * x ^ (1/3000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hx hKpos.le
      _ = _ := by field_simp
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (ev1.and ev2)
  refine ⟨1 / (1000 * (j : ℝ)), by positivity, max (max T 2) (max ML (max MD Mm)), ?_⟩
  intro M h X s hMC hMeven hh1 hh2 hX
  have hMT : T ≤ (M : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hMC
  have hM2 : (2 : ℝ) ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hMC
  have hML : ML ≤ (M : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hMC
  have hMD : MD ≤ (M : ℝ) := le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_right _ _)) hMC
  have hMm : Mm ≤ (M : ℝ) := le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) (le_max_right _ _)) hMC
  obtain ⟨hT1, hT2⟩ := hT M hMT
  have hMpos : (0 : ℝ) < M := by linarith
  have hLpos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hhpos : 0 < h := lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) hh1
  obtain ⟨hYd, hY0⟩ := assembly_Ypow d (by omega) h hhpos.le
  have h_eq : h = 8 * (2 ^ d * Yof d h ^ d) := by
    conv_lhs => rw [← hYd]
    rw [pow_add]; ring
  have hXF : X ≤ ⌊h⌋₊ := Nat.le_floor hX
  have hFM : 2 * ⌊h⌋₊ ≤ M := by
    have h1 := Nat.floor_le hhpos.le
    have : ((2 * ⌊h⌋₊ : ℕ) : ℝ) ≤ M := by push_cast; linarith
    exact_mod_cast this
  have key : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      (((prs (Yof d h)).filter (fun r => ϑ * h < ε * (Rs s (M - 2 * r ^ d) X -
        (X : ℝ) * S (M - 2 * r ^ d)))).card : ℝ) ≤
        Yof d h * (M : ℝ) ^ (-(1 / (1000 * (j : ℝ)))) / 2 := by
    intro ε hε
    have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    obtain ⟨Bε, hBε⟩ : ∃ Bε : Finset ℕ, Bε = (prs (Yof d h)).filter (fun r => ϑ * h <
        ε * (Rs s (M - 2 * r ^ d) X - (X : ℝ) * S (M - 2 * r ^ d))) := ⟨_, rfl⟩
    rw [← hBε]
    by_contra hN
    rw [not_le] at hN
    have hYM0 : 0 ≤ Yof d h * (M : ℝ) ^ (-(1 / (1000 * (j : ℝ)))) / 2 := by positivity
    have hmemB : ∀ r ∈ Bε, r ∈ Finset.Icc 1 ⌊2 * Yof d h⌋₊ ∧ (r : ℝ) ≤ 2 * Yof d h ∧
        r.Prime ∧ ϑ * h < ε * (Rs s (M - 2 * r ^ d) X - (X : ℝ) * S (M - 2 * r ^ d)) := by
      intro r hr
      rw [hBε, Finset.mem_filter] at hr
      unfold prs at hr
      rw [Finset.mem_filter] at hr
      exact ⟨hr.1.1, hr.1.2.2.1, hr.1.2.2.2, hr.2⟩
    have hne : Bε.Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < Bε.card := lt_of_le_of_lt hYM0 hN
      exact_mod_cast this
    obtain ⟨r0, hr0⟩ := hne
    have hY1 : 1 ≤ Yof d h := by
      obtain ⟨_, h2, hpr, _⟩ := hmemB r0 hr0
      have : (2 : ℝ) ≤ r0 := by exact_mod_cast hpr.two_le
      linarith
    have hYM : Yof d h ≤ M := by
      have a1 : Yof d h ≤ Yof d h ^ d := le_self_pow₀ hY1 (by omega)
      have a2 : (1 : ℝ) ≤ 2 ^ (d + 3) := one_le_pow₀ (by norm_num)
      have a3 : Yof d h ^ d ≤ Yof d h ^ d * 2 ^ (d + 3) :=
        le_mul_of_one_le_right (by positivity) a2
      have : h ≤ M := by linarith
      linarith
    have hfacts : ∀ r ∈ Bε, 2 * r ^ d ≤ ⌊h⌋₊ ∧ 2 * (r : ℝ) ^ d ≤ h / 4 := by
      intro r hr
      obtain ⟨_, hrY, _, _⟩ := hmemB r hr
      have hrd : (r : ℝ) ^ d ≤ 2 ^ d * Yof d h ^ d := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hrY d
      have h4 : 2 * (r : ℝ) ^ d ≤ h / 4 := by rw [h_eq]; linarith
      refine ⟨Nat.le_floor (by push_cast; linarith), h4⟩
    have hBint : ∀ r ∈ Bε, (M - 2 * ⌊h⌋₊) + X ≤ M - 2 * r ^ d ∧
        (M - 2 * r ^ d) + X ≤ M + 2 * ⌊h⌋₊ := by
      intro r hr
      have h1 := (hfacts r hr).1
      generalize r ^ d = z at h1 ⊢
      omega
    have hrM : ∀ r ∈ Bε, 2 * r ^ d ≤ M := fun r hr => by
      have h1 := (hfacts r hr).1
      omega
    -- per-r lower bound
    have hlow : ∀ r ∈ Bε, ϑ * h / 2 ≤ ε * (Rs s (M - 2 * r ^ d) X -
        (∫ α in (0:ℝ)..1, Pmod s X (Q0 M) (τ0 M h) α *
          Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α *
            phase (-(((M - 2 * r ^ d : ℕ) : ℝ) * α))).re) := by
      intro r hr
      have hdev := (hmemB r hr).2.2.2
      have hlo : (M : ℝ) - h / 4 ≤ ((M - 2 * r ^ d : ℕ) : ℝ) := by
        rw [Nat.cast_sub (hrM r hr)]; push_cast; linarith [(hfacts r hr).2]
      have hev : Even (M - 2 * r ^ d) :=
        (Nat.even_sub (hrM r hr)).2 (iff_of_true hMeven (even_two_mul _))
      have hm := hmain M h X s (M - 2 * r ^ d) hMm hh1 hh2 hX hlo (Nat.sub_le _ _) hev
      have hre := (Complex.abs_re_le_norm _).trans hm
      have hre2 : ((∫ α in (0:ℝ)..1, Pmod s X (Q0 M) (τ0 M h) α *
          Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α *
            phase (-(((M - 2 * r ^ d : ℕ) : ℝ) * α))) -
          (X : ℂ) * ((S (M - 2 * r ^ d) : ℝ) : ℂ)).re =
          (∫ α in (0:ℝ)..1, Pmod s X (Q0 M) (τ0 M h) α *
          Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α *
            phase (-(((M - 2 * r ^ d : ℕ) : ℝ) * α))).re - (X : ℝ) * S (M - 2 * r ^ d) := by
        simp [Complex.sub_re, Complex.mul_re]
      rw [hre2] at hre
      have hsm : h * (M : ℝ) ^ (-(1/1000 : ℝ)) ≤ h * (ϑ / 2) :=
        mul_le_mul_of_nonneg_left hT1.le hhpos.le
      have hab := abs_le.1 (hre.trans hsm)
      rcases hε with rfl | rfl
      · linarith
      · linarith
    have hsum1 := Finset.card_nsmul_le_sum Bε _ (ϑ * h / 2) hlow
    rw [nsmul_eq_mul] at hsum1
    have hre_sum : (∑ r ∈ Bε, ε * (Rs s (M - 2 * r ^ d) X -
        (∫ α in (0:ℝ)..1, Pmod s X (Q0 M) (τ0 M h) α *
          Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α *
            phase (-(((M - 2 * r ^ d : ℕ) : ℝ) * α))).re)) =
        ((ε : ℂ) * ∫ α in (0:ℝ)..1, Dfun s X M h α * Kfun M d Bε α).re := by
      rw [sum_dev_eq_integral s X M d h Bε hBint, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      simp [Complex.mul_re]
    have hnorm : ((ε : ℂ) * ∫ α in (0:ℝ)..1, Dfun s X M h α * Kfun M d Bε α).re ≤
        ∫ α in (0:ℝ)..1, ‖Dfun s X M h α‖ * ‖Kfun M d Bε α‖ := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hε1, one_mul]
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_of_eq ?_)
      simp only [norm_mul]
    have hb_le : (Bε.card : ℝ) * (ϑ * h / 2) ≤
        ∫ α in (0:ℝ)..1, ‖Dfun s X M h α‖ * ‖Kfun M d Bε α‖ := by linarith
    -- integrability
    have hDii : IntervalIntegrable (Dfun s X M h) MeasureTheory.volume 0 1 :=
      assembly_ii_bdd _ (Dfun_measurable s X M h) _ (fun α => hsupD M h X s α hMD hh1 hh2 hX) 0 1
    have hDn : IntervalIntegrable (fun α => ‖Dfun s X M h α‖) MeasureTheory.volume 0 1 :=
      hDii.norm
    have hDK : IntervalIntegrable (fun α => ‖Dfun s X M h α‖ * ‖Kfun M d Bε α‖)
        MeasureTheory.volume 0 1 :=
      hDn.mul_continuousOn (assembly_K_cont M d Bε).norm.continuousOn
    have hKp : IntervalIntegrable (fun α => ‖Kfun M d Bε α‖ ^ (p + 1))
        MeasureTheory.volume 0 1 :=
      ((assembly_K_cont M d Bε).norm.pow _).intervalIntegrable 0 1
    have hpt : ∀ l : ℝ, 0 < l →
        (∫ α in (0:ℝ)..1, ‖Dfun s X M h α‖ * ‖Kfun M d Bε α‖) * l ^ p ≤
          l ^ (p + 1) * (∫ α in (0:ℝ)..1, ‖Dfun s X M h α‖) +
            h ^ 2 * (M : ℝ) ^ (-(1/300 : ℝ)) *
              ∫ α in (0:ℝ)..1, ‖Kfun M d Bε α‖ ^ (p + 1) := by
      intro l hl
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hDn.const_mul _) (hKp.const_mul _)]
      refine intervalIntegral.integral_mono_on zero_le_one (hDK.mul_const _)
        ((hDn.const_mul _).add (hKp.const_mul _)) (fun α _ => ?_)
      have y := assembly_young_pt (p + 1) (by omega) ‖Kfun M d Bε α‖ l (norm_nonneg _) hl
      rw [Nat.add_sub_cancel] at y
      have hD := hsupD M h X s α hMD hh1 hh2 hX
      have hK0 : 0 ≤ ‖Kfun M d Bε α‖ ^ (p + 1) := pow_nonneg (norm_nonneg _) _
      calc ‖Dfun s X M h α‖ * ‖Kfun M d Bε α‖ * l ^ p
          = ‖Dfun s X M h α‖ * (‖Kfun M d Bε α‖ * l ^ p) := by ring
        _ ≤ ‖Dfun s X M h α‖ * (l ^ (p + 1) + ‖Kfun M d Bε α‖ ^ (p + 1)) :=
          mul_le_mul_of_nonneg_left y (norm_nonneg _)
        _ = l ^ (p + 1) * ‖Dfun s X M h α‖ + ‖Dfun s X M h α‖ * ‖Kfun M d Bε α‖ ^ (p + 1) := by
          ring
        _ ≤ l ^ (p + 1) * ‖Dfun s X M h α‖ +
            h ^ 2 * (M : ℝ) ^ (-(1/300 : ℝ)) * ‖Kfun M d Bε α‖ ^ (p + 1) := by
          have := mul_le_mul_of_nonneg_right hD hK0
          linarith
    have hL1b := hL1 M h X s hML hh1 hh2 hX
    have hsubI : Bε ⊆ Finset.Icc 1 ⌊2 * Yof d h⌋₊ := fun r hr => (hmemB r hr).1
    have hEb := hEu M ⌊2 * Yof d h⌋₊ Bε hsubI hrM
    rw [hp2] at hEb
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (⌊2 * Yof d h⌋₊ : ℝ) + 1 := ⟨_, rfl⟩
    rw [← hZ] at hEb
    have hZpos : 0 < Z := by rw [hZ]; positivity
    have hSD0 : 0 ≤ h ^ 2 * (M : ℝ) ^ (-(1/300 : ℝ)) := by positivity
    have hapos : 0 < CL * h * Real.log (M : ℝ) ^ 2 :=
      mul_pos (mul_pos hCL hhpos) (pow_pos hLpos 2)
    have hyg := young_absorb j hj ((Bε.card : ℝ) * (ϑ * h / 2)) (CL * h * Real.log (M : ℝ) ^ 2)
      (h ^ 2 * (M : ℝ) ^ (-(1/300 : ℝ)) * (Cu * Z ^ ((2 * (j : ℝ)) - d + 1/1000)))
      (mul_nonneg (Nat.cast_nonneg _) (by positivity)) hapos
      (mul_nonneg hSD0 (mul_nonneg hCu.le (Real.rpow_nonneg hZpos.le _))) (fun l hl => by
        rw [← hp, hp2]
        calc (Bε.card : ℝ) * (ϑ * h / 2) * l ^ p
            ≤ (∫ α in (0:ℝ)..1, ‖Dfun s X M h α‖ * ‖Kfun M d Bε α‖) * l ^ p :=
              mul_le_mul_of_nonneg_right hb_le (pow_nonneg hl.le _)
          _ ≤ _ := hpt l hl
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hL1b (pow_nonneg hl.le _))
              (mul_le_mul_of_nonneg_left hEb hSD0))
    rw [← hp, hp2] at hyg
    obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = (Bε.card : ℝ) := ⟨_, rfl⟩
    rw [← hNdef] at hyg hN
    have hN0 : 0 ≤ N := by rw [hNdef]; exact Nat.cast_nonneg _
    obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log (M : ℝ) := ⟨_, rfl⟩
    rw [← hLdef] at hyg hT2
    obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = Yof d h := ⟨_, rfl⟩
    rw [← hYdef] at hN hY1 hYM hZ hYd
    obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = (2 * (j : ℝ)) - d + 1/1000 := ⟨_, rfl⟩
    rw [← hedef] at hyg
    obtain ⟨Mr, hMrdef⟩ : ∃ Mr : ℝ, Mr = (M : ℝ) ^ (-(1/300 : ℝ)) := ⟨_, rfl⟩
    rw [← hMrdef] at hyg
    have hMr0 : 0 ≤ Mr := by rw [hMrdef]; positivity
    have hL0 : 0 ≤ L := by rw [hLdef]; exact hLpos.le
    -- step 1
    have st1 : (N * ϑ / 2) ^ (p + 1) * h ^ (p + 1) ≤
        (2 * (2 * CL) ^ p * (L ^ 2) ^ p * Cu * Mr * (h * Z ^ e)) * h ^ (p + 1) := by
      calc (N * ϑ / 2) ^ (p + 1) * h ^ (p + 1) = (N * (ϑ * h / 2)) ^ (p + 1) := by ring
        _ ≤ _ := hyg
        _ = _ := by ring
    have st1' := le_of_mul_le_mul_right st1 (pow_pos hhpos _)
    -- step 2
    have hZ3 : Z ≤ 3 * Y := by
      have := Nat.floor_le (by linarith : (0:ℝ) ≤ 2 * Y)
      rw [hZ]; linarith
    have hYZ : Y ^ d ≤ Z ^ d := by
      have := Nat.lt_floor_add_one (2 * Y)
      exact pow_le_pow_left₀ (by linarith) (by rw [hZ]; linarith) d
    have hZde : Z ^ d * Z ^ e = Z ^ (p + 1) * Z ^ (1/1000 : ℝ) := by
      rw [← Real.rpow_natCast Z d, ← Real.rpow_add hZpos, ← Real.rpow_natCast Z (p + 1),
        ← Real.rpow_add hZpos, hpj, hedef]
      congr 1
      ring
    have hZu : Z ^ (1/1000 : ℝ) ≤ (3 : ℝ) ^ (1/1000 : ℝ) * (M : ℝ) ^ (1/1000 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow hZpos.le (by linarith) (by norm_num)
    have hZp : Z ^ (p + 1) ≤ (3 * Y) ^ (p + 1) := pow_le_pow_left₀ hZpos.le hZ3 _
    have st2 : h * Z ^ e ≤ 2 ^ (d + 3) * ((3 * Y) ^ (p + 1) *
        ((3 : ℝ) ^ (1/1000 : ℝ) * (M : ℝ) ^ (1/1000 : ℝ))) := by
      have hZe0 : 0 ≤ Z ^ e := Real.rpow_nonneg hZpos.le _
      calc h * Z ^ e = 2 ^ (d + 3) * (Y ^ d * Z ^ e) := by rw [← hYd]; ring
        _ ≤ 2 ^ (d + 3) * (Z ^ d * Z ^ e) := by gcongr
        _ = 2 ^ (d + 3) * (Z ^ (p + 1) * Z ^ (1/1000 : ℝ)) := by rw [hZde]
        _ ≤ _ := by gcongr
    have st3 : (N * ϑ / 2) ^ (p + 1) ≤
        K * L ^ (2 * p) * (Mr * (M : ℝ) ^ (1/1000 : ℝ) * Y ^ (p + 1)) := by
      calc (N * ϑ / 2) ^ (p + 1) ≤ 2 * (2 * CL) ^ p * (L ^ 2) ^ p * Cu * Mr * (h * Z ^ e) := st1'
        _ ≤ 2 * (2 * CL) ^ p * (L ^ 2) ^ p * Cu * Mr * (2 ^ (d + 3) * ((3 * Y) ^ (p + 1) *
            ((3 : ℝ) ^ (1/1000 : ℝ) * (M : ℝ) ^ (1/1000 : ℝ)))) :=
          mul_le_mul_of_nonneg_left st2 (by positivity)
        _ = _ := by rw [hK, mul_pow, ← pow_mul]; ring
    have hA0 : 0 ≤ Mr * (M : ℝ) ^ (1/1000 : ℝ) * Y ^ (p + 1) := by positivity
    have st4 := mul_le_mul_of_nonneg_right hT2 hA0
    have hid : (M : ℝ) ^ (1/3000 : ℝ) * (Mr * (M : ℝ) ^ (1/1000 : ℝ)) =
        (M : ℝ) ^ (-(1/500 : ℝ)) := by
      rw [hMrdef, ← Real.rpow_add hMpos, ← Real.rpow_add hMpos]; norm_num
    have st5 : (ϑ / 4) ^ (p + 1) * (M : ℝ) ^ (1/3000 : ℝ) *
        (Mr * (M : ℝ) ^ (1/1000 : ℝ) * Y ^ (p + 1)) =
        (ϑ / 4) ^ (p + 1) * Y ^ (p + 1) * (M : ℝ) ^ (-(1/500 : ℝ)) := by
      rw [← hid]; ring
    have hkp : ((M : ℝ) ^ (-(1 / (1000 * (j : ℝ))))) ^ (p + 1) = (M : ℝ) ^ (-(1/500 : ℝ)) := by
      rw [← Real.rpow_mul_natCast hMpos.le, hpj]
      congr 1
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have : (j : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    have hlt : (ϑ * (Y * (M : ℝ) ^ (-(1 / (1000 * (j : ℝ)))) / 2) / 2) ^ (p + 1) <
        (N * ϑ / 2) ^ (p + 1) := by
      refine pow_lt_pow_left₀ ?_ (by positivity) (by omega)
      have := mul_lt_mul_of_pos_left hN hϑ
      linarith
    have st6 : (ϑ * (Y * (M : ℝ) ^ (-(1 / (1000 * (j : ℝ)))) / 2) / 2) ^ (p + 1) =
        (ϑ / 4) ^ (p + 1) * Y ^ (p + 1) * (M : ℝ) ^ (-(1/500 : ℝ)) := by
      rw [← hkp]; ring
    linarith
  have hsub : (prs (Yof d h)).filter (fun r => ϑ * h <
        |Rs s (M - 2 * r ^ d) X - (X : ℝ) * S (M - 2 * r ^ d)|) ⊆
      (prs (Yof d h)).filter (fun r => ϑ * h < 1 * (Rs s (M - 2 * r ^ d) X -
        (X : ℝ) * S (M - 2 * r ^ d))) ∪
      (prs (Yof d h)).filter (fun r => ϑ * h < (-1) * (Rs s (M - 2 * r ^ d) X -
        (X : ℝ) * S (M - 2 * r ^ d))) := by
    intro r hr
    rw [Finset.mem_filter] at hr
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases lt_abs.1 hr.2 with h1 | h1
    · left; exact ⟨hr.1, by linarith⟩
    · right; exact ⟨hr.1, by linarith⟩
  have k1 := key 1 (Or.inl rfl)
  have k2 := key (-1) (Or.inr rfl)
  have c1 := Finset.card_le_card hsub
  have c2 := Finset.card_union_le ((prs (Yof d h)).filter (fun r => ϑ * h <
      1 * (Rs s (M - 2 * r ^ d) X - (X : ℝ) * S (M - 2 * r ^ d))))
    ((prs (Yof d h)).filter (fun r => ϑ * h < (-1) * (Rs s (M - 2 * r ^ d) X -
        (X : ℝ) * S (M - 2 * r ^ d))))
  have c3 : (((prs (Yof d h)).filter (fun r => ϑ * h <
        |Rs s (M - 2 * r ^ d) X - (X : ℝ) * S (M - 2 * r ^ d)|)).card : ℝ) ≤
      (((prs (Yof d h)).filter (fun r => ϑ * h < 1 * (Rs s (M - 2 * r ^ d) X -
        (X : ℝ) * S (M - 2 * r ^ d)))).card : ℝ) +
      (((prs (Yof d h)).filter (fun r => ϑ * h < (-1) * (Rs s (M - 2 * r ^ d) X -
        (X : ℝ) * S (M - 2 * r ^ d)))).card : ℝ) := by
    exact_mod_cast c1.trans c2
  linarith

-- @@ reduce
theorem reduce_vacuous (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 21/40) (M : ℕ) (h : ℝ)
    (hM : (1 : ℝ) ≤ (M : ℝ))
    (h1 : (2 * (M : ℝ)) ^ ((21/40 : ℝ) / δ) ≤ h) (h2 : h ≤ (M : ℝ) / 10) : False := by
  have hexp : (1 : ℝ) ≤ (21/40 : ℝ) / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have hbase : (1 : ℝ) ≤ 2 * (M : ℝ) := by linarith
  have hpow : 2 * (M : ℝ) ≤ (2 * (M : ℝ)) ^ ((21/40 : ℝ) / δ) := by
    have := Real.rpow_le_rpow_of_exponent_le hbase hexp
    rwa [Real.rpow_one] at this
  linarith

theorem reduce_sandwich (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) (δ h lo hi : ℝ) (lc rc : Bool)
    (h0 : 0 ≤ lo) (h2 : hi ≤ h) (h3 : δ * h ≤ hi - lo) :
    (∑ t ∈ Finset.Icc 1 (⌊δ * h⌋₊ - 1), f t) - (∑ t ∈ Finset.Icc 1 ⌊(1 - δ) * h⌋₊, f t) ≤
        ∑ t ∈ (Finset.Icc 1 ⌊h⌋₊).filter (fun t : ℕ =>
          ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
            (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))), f t ∧
      ∑ t ∈ (Finset.Icc 1 ⌊h⌋₊).filter (fun t : ℕ =>
          ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
            (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))), f t ≤
        ∑ t ∈ Finset.Icc 1 ⌊h⌋₊, f t := by
  have hlo : lo ≤ (1 - δ) * h := by linarith
  have hhi : δ * h ≤ hi := by linarith
  have hnn : 0 ≤ (1 - δ) * h := le_trans h0 hlo
  refine ⟨?_, Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => hf _)⟩
  set TS := (Finset.Icc 1 ⌊h⌋₊).filter (fun t : ℕ =>
          ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
            (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))) with hTS
  have hsub : Finset.Icc 1 (⌊δ * h⌋₊ - 1) ⊆ Finset.Icc 1 ⌊(1 - δ) * h⌋₊ ∪ TS := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [Finset.mem_union]
    by_cases hb : t ≤ ⌊(1 - δ) * h⌋₊
    · left
      exact Finset.mem_Icc.2 ⟨ht.1, hb⟩
    · right
      replace hb := not_le.mp hb
      have hl : (1 - δ) * h < (t : ℝ) := (Nat.floor_lt hnn).1 hb
      have hpos : 0 < ⌊δ * h⌋₊ := by omega
      have hδh : 1 ≤ δ * h := Nat.floor_pos.mp hpos
      have ht1 : t + 1 ≤ ⌊δ * h⌋₊ := by omega
      have ht1' : ((t + 1 : ℕ) : ℝ) ≤ (⌊δ * h⌋₊ : ℝ) := by exact_mod_cast ht1
      have hfl : (⌊δ * h⌋₊ : ℝ) ≤ δ * h := Nat.floor_le (by linarith)
      push_cast at ht1'
      have hr : (t : ℝ) < hi := by linarith
      have hl' : lo < (t : ℝ) := by linarith
      rw [hTS, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨ht.1, Nat.le_floor (by linarith)⟩, ?_, ?_⟩
      · split_ifs <;> linarith
      · split_ifs <;> linarith
  have h1 : ∑ t ∈ Finset.Icc 1 (⌊δ * h⌋₊ - 1), f t ≤
      ∑ t ∈ Finset.Icc 1 ⌊(1 - δ) * h⌋₊ ∪ TS, f t :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf _)
  have h2 := Finset.sum_union_inter (s₁ := Finset.Icc 1 ⌊(1 - δ) * h⌋₊) (s₂ := TS) (f := f)
  have h3 : 0 ≤ ∑ t ∈ Finset.Icc 1 ⌊(1 - δ) * h⌋₊ ∩ TS, f t :=
    Finset.sum_nonneg (fun _ _ => hf _)
  linarith

theorem reduce_bounds (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) (δ h lo hi Sn C2' ϑ : ℝ) (lc rc : Bool)
    (hδ : 21/40 < δ) (hδ1 : δ ≤ 1) (hh : 0 < h) (h4 : 4 ≤ (2 * δ - 1) * h)
    (hC : 0 < C2') (hSn : 2 * C2' ≤ Sn) (hϑ : ϑ = (2 * δ - 1) * C2' / 4)
    (h0 : 0 ≤ lo) (h2 : hi ≤ h) (h3 : δ * h ≤ hi - lo)
    (e1 : |∑ t ∈ Finset.Icc 1 (⌊δ * h⌋₊ - 1), f t - ((⌊δ * h⌋₊ - 1 : ℕ) : ℝ) * Sn| ≤ ϑ * h)
    (e2 : |∑ t ∈ Finset.Icc 1 ⌊(1 - δ) * h⌋₊, f t - (⌊(1 - δ) * h⌋₊ : ℝ) * Sn| ≤ ϑ * h)
    (e3 : |∑ t ∈ Finset.Icc 1 ⌊h⌋₊, f t - (⌊h⌋₊ : ℝ) * Sn| ≤ ϑ * h) :
    (2 * δ - 1) / 4 * (hi - lo) * Sn ≤ ∑ t ∈ (Finset.Icc 1 ⌊h⌋₊).filter (fun t : ℕ =>
          ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
            (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))), f t ∧
    ∑ t ∈ (Finset.Icc 1 ⌊h⌋₊).filter (fun t : ℕ =>
          ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
            (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))), f t ≤
      30 * (hi - lo) * Sn := by
  obtain ⟨s1, s2⟩ := reduce_sandwich f hf δ h lo hi lc rc h0 h2 h3
  rw [abs_le] at e1 e2 e3
  have hSn0 : 0 ≤ Sn := by linarith
  have hX1 : δ * h - 2 ≤ ((⌊δ * h⌋₊ - 1 : ℕ) : ℝ) := by
    have a := Nat.lt_floor_add_one (δ * h)
    have b : ⌊δ * h⌋₊ ≤ (⌊δ * h⌋₊ - 1) + 1 := by omega
    have b' : (⌊δ * h⌋₊ : ℝ) ≤ ((⌊δ * h⌋₊ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast b
    linarith
  have hX2 : (⌊(1 - δ) * h⌋₊ : ℝ) ≤ (1 - δ) * h := Nat.floor_le (by nlinarith)
  have hX3 : (⌊h⌋₊ : ℝ) ≤ h := Nat.floor_le hh.le
  have k1 : ((2 * δ - 1) * h - 2) * Sn ≤
      (((⌊δ * h⌋₊ - 1 : ℕ) : ℝ) - (⌊(1 - δ) * h⌋₊ : ℝ)) * Sn :=
    mul_le_mul_of_nonneg_right (by linarith) hSn0
  have k2 : (2 * δ - 1) * h / 2 * Sn ≤ ((2 * δ - 1) * h - 2) * Sn :=
    mul_le_mul_of_nonneg_right (by linarith) hSn0
  have k3 : (2 * δ - 1) * h * C2' ≤ (2 * δ - 1) * h * (Sn / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
  have k4 : (hi - lo) * Sn ≤ h * Sn := mul_le_mul_of_nonneg_right (by linarith) hSn0
  have k4' : (2 * δ - 1) / 4 * ((hi - lo) * Sn) ≤ (2 * δ - 1) / 4 * (h * Sn) :=
    mul_le_mul_of_nonneg_left k4 (by linarith)
  have k5 : (⌊h⌋₊ : ℝ) * Sn ≤ h * Sn := mul_le_mul_of_nonneg_right hX3 hSn0
  have k6 : ϑ * h ≤ Sn / 8 * h := by
    apply mul_le_mul_of_nonneg_right _ hh.le
    rw [hϑ]
    nlinarith
  have k7 : δ * h * Sn ≤ (hi - lo) * Sn := mul_le_mul_of_nonneg_right h3 hSn0
  have k8 : (21/40 : ℝ) * (h * Sn) ≤ δ * (h * Sn) :=
    mul_le_mul_of_nonneg_right hδ.le (by positivity)
  subst hϑ
  constructor
  · nlinarith
  · nlinarith

theorem reduce_log_le (δ κ : ℝ) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ A : ℝ, ∀ x : ℝ, A ≤ x → 6 * Real.log x ≤ δ * x ^ κ := by
  have h := (isLittleO_log_rpow_atTop hκ).bound (show 0 < δ / 6 by positivity)
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.1 h
  refine ⟨max A 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have := hA x (le_trans (le_max_left _ _) hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at this
  linarith

theorem reduce_final (c Y M κ δ : ℝ) (hc : c ≤ 6 * (Y * M ^ (-κ))) (hY : 1 < Y) (hYM : Y ≤ M)
    (hlog : 6 * Real.log M ≤ δ * M ^ κ) : c ≤ δ * Y / Real.log Y := by
  have hM : 0 < M := by linarith
  have hlY := Real.log_pos hY
  have hlYM := Real.log_le_log (by linarith) hYM
  rw [le_div_iff₀ hlY]
  rw [Real.rpow_neg hM.le] at hc
  have hMk : 0 < M ^ κ := Real.rpow_pos_of_pos hM κ
  have hYp : 0 < Y := by linarith
  calc c * Real.log Y ≤ 6 * (Y * (M ^ κ)⁻¹) * Real.log Y :=
        mul_le_mul_of_nonneg_right hc hlY.le
    _ ≤ 6 * (Y * (M ^ κ)⁻¹) * Real.log M :=
        mul_le_mul_of_nonneg_left hlYM (by positivity)
    _ = Y * (M ^ κ)⁻¹ * (6 * Real.log M) := by ring
    _ ≤ Y * (M ^ κ)⁻¹ * (δ * M ^ κ) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = δ * Y := by field_simp

theorem reduce_Y (d : ℕ) (hd : 2 ≤ d) (h M : ℝ) (hh : (2 : ℝ) ^ (d + 3) < h) (hhM : h ≤ M) :
    1 < Yof d h ∧ Yof d h ≤ M := by
  have e : (2 : ℝ) ^ (-(d : ℝ) - 3) = 1 / (2 : ℝ) ^ (d + 3) := by
    rw [show -(d : ℝ) - 3 = -((d + 3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg (by norm_num),
      Real.rpow_natCast, one_div]
  have hp : (0 : ℝ) < 2 ^ (d + 3) := by positivity
  have hp1 : (1 : ℝ) ≤ 2 ^ (d + 3) := one_le_pow₀ (by norm_num)
  have hb : 1 < (2 : ℝ) ^ (-(d : ℝ) - 3) * h := by
    rw [e, one_div, inv_mul_eq_div, one_lt_div hp]; exact hh
  have hb2 : (2 : ℝ) ^ (-(d : ℝ) - 3) * h ≤ h := by
    rw [e, one_div, inv_mul_eq_div, div_le_iff₀ hp]; nlinarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : 1 / (d : ℝ) ≤ 1 := by
    rw [div_le_one hd0]; exact_mod_cast (show 1 ≤ d by omega)
  refine ⟨Real.one_lt_rpow hb (by positivity), ?_⟩
  unfold Yof
  have := Real.rpow_le_rpow_of_exponent_le hb.le hd1
  rw [Real.rpow_one] at this
  linarith

theorem reduce_h_large (M h K0 δ : ℝ) (hM : 1 ≤ M) (_hK0 : 0 ≤ K0) (hMK : K0 ^ 2 ≤ M)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hh : (2 * M) ^ ((21/40 : ℝ) / δ) ≤ h) :
    (2 * M) ^ (21/40 : ℝ) ≤ h ∧ K0 ≤ h := by
  have e : (21/40 : ℝ) ≤ (21/40) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
  have h2M : (1 : ℝ) ≤ 2 * M := by linarith
  have a := Real.rpow_le_rpow_of_exponent_le h2M e
  have b := Real.rpow_le_rpow_of_exponent_le h2M (show (1/2 : ℝ) ≤ 21/40 by norm_num)
  have c : K0 ≤ (2 * M) ^ (1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt (by linarith))
  exact ⟨by linarith, by linarith⟩

theorem reduce_card6 (a b c d e f : Finset ℕ) :
    ((a ∪ b ∪ c ∪ (d ∪ e ∪ f)).card : ℝ) ≤
      (a.card : ℝ) + b.card + c.card + d.card + e.card + f.card := by
  have h1 := Finset.card_union_le (a ∪ b ∪ c) (d ∪ e ∪ f)
  have h2 := Finset.card_union_le (a ∪ b) c
  have h3 := Finset.card_union_le a b
  have h4 := Finset.card_union_le (d ∪ e) f
  have h5 := Finset.card_union_le d e
  have : (a ∪ b ∪ c ∪ (d ∪ e ∪ f)).card ≤ a.card + b.card + c.card + d.card + e.card + f.card := by
    omega
  exact_mod_cast this

theorem reduce_w_nonneg (p : ℕ) : 0 ≤ w p := by
  unfold w
  split_ifs
  · exact Real.log_natCast_nonneg p
  · exact le_rfl

/-- Every admissible interval contains the integers of ((1-delta) h, delta h) and lies in [1, h]. -/
theorem ts_sandwich (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) (δ h lo hi : ℝ) (lc rc : Bool)
    (h0 : 0 ≤ lo) (h2 : hi ≤ h) (h3 : δ * h ≤ hi - lo) :
    (∑ t ∈ Finset.Icc 1 (⌊δ * h⌋₊ - 1), f t) - (∑ t ∈ Finset.Icc 1 ⌊(1 - δ) * h⌋₊, f t) ≤
        ∑ t ∈ (Finset.Icc 1 ⌊h⌋₊).filter (fun t : ℕ =>
          ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
            (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))), f t ∧
      ∑ t ∈ (Finset.Icc 1 ⌊h⌋₊).filter (fun t : ℕ =>
          ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
            (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))), f t ≤
        ∑ t ∈ Finset.Icc 1 ⌊h⌋₊, f t := by
  exact reduce_sandwich f hf δ h lo hi lc rc h0 h2 h3

end KcNPS

theorem KcNPS.reduction (hK : KcNPS.CoreK) : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ d : ℕ, 2 ≤ d → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ (c0 C : ℝ), 0 < c0 ∧ 1 ≤ C ∧ ∀ (M : ℕ) (h : ℝ), C ≤ (M : ℝ) → Even M → (2 * (M : ℝ)) ^ ((21/40 : ℝ) / δ) ≤ h → h ≤ (M : ℝ) / 10 → let Y := ((2 : ℝ) ^ (-(d : ℝ) - 3) * h) ^ (1 / (d : ℝ)); let prs := (Finset.Icc 1 (Nat.floor (2 * Y))).filter (fun r : ℕ => Y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y ∧ Nat.Prime r); ((prs.filter (fun r : ℕ => ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧ δ * h ≤ hi - lo ∧ ¬ ((let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); let n : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ d; c0 * (hi - lo) * S n.toNat ≤ (∑ t ∈ TS, w t * w (n.toNat - t)) ∧ (∑ t ∈ TS, w t * w (n.toNat - t)) ≤ 30 * (hi - lo) * S n.toNat ∧ c0 * (hi - lo) * S n.toNat ≤ (∑ t ∈ TS, w t * w (n.toNat + t)) ∧ (∑ t ∈ TS, w t * w (n.toNat + t)) ≤ 30 * (hi - lo) * S n.toNat) ∨ (let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); let n : ℤ := (M : ℤ) + 2 * (r : ℤ) ^ d; c0 * (hi - lo) * S n.toNat ≤ (∑ t ∈ TS, w t * w (n.toNat - t)) ∧ (∑ t ∈ TS, w t * w (n.toNat - t)) ≤ 30 * (hi - lo) * S n.toNat ∧ c0 * (hi - lo) * S n.toNat ≤ (∑ t ∈ TS, w t * w (n.toNat + t)) ∧ (∑ t ∈ TS, w t * w (n.toNat + t)) ≤ 30 * (hi - lo) * S n.toNat)))).card : ℝ) ≤ δ * Y / Real.log Y) := by
  intro w twin C2 S d hd δ hδ0 hδ1
  by_cases hδ : δ ≤ 21/40
  · refine ⟨1, 1, one_pos, le_rfl, ?_⟩
    intro M h hM _ h1 h2
    exact (KcNPS.reduce_vacuous δ hδ0 hδ M h hM h1 h2).elim
  replace hδ : 21/40 < δ := not_le.mp hδ
  have hC2 := KcNPS.C2_pos
  have h2δ : 0 < 2 * δ - 1 := by linarith
  obtain ⟨ϑ, hϑdef⟩ : ∃ ϑ : ℝ, ϑ = (2 * δ - 1) * KcNPS.C2 / 4 := ⟨_, rfl⟩
  have hϑ : 0 < ϑ := by rw [hϑdef]; positivity
  obtain ⟨κ, hκ, C, hC⟩ := hK d hd ϑ hϑ
  obtain ⟨A, hA⟩ := KcNPS.reduce_log_le δ κ hδ0 hκ
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = max (4 / (2 * δ - 1)) ((2 : ℝ) ^ (d + 3) + 1) := ⟨_, rfl⟩
  have hK0a : 4 / (2 * δ - 1) ≤ K0 := hK0 ▸ le_max_left _ _
  have hK0b : (2 : ℝ) ^ (d + 3) + 1 ≤ K0 := hK0 ▸ le_max_right _ _
  have hK0p : 0 ≤ K0 := le_trans (by positivity) hK0b
  refine ⟨(2 * δ - 1) / 4, max C (max 1 (max A (K0 ^ 2))), by positivity,
    le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  intro M h hMC' hMe hh hhM Y prs
  have hMC : C ≤ (M : ℝ) := le_trans (le_max_left _ _) hMC'
  have hM1 : (1 : ℝ) ≤ M :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hMC'
  have hMA : A ≤ (M : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hMC'
  have hMK : K0 ^ 2 ≤ (M : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hMC'
  obtain ⟨hh21, hhK⟩ := KcNPS.reduce_h_large (M : ℝ) h K0 δ hM1 hK0p hMK hδ0 hδ1 hh
  have hpow : (0 : ℝ) < 2 ^ (d + 3) := by positivity
  have hhpos : 0 < h := by linarith
  have h4 : 4 ≤ (2 * δ - 1) * h := by
    have := (div_le_iff₀ h2δ).1 (hK0a.trans hhK); linarith
  obtain ⟨hY1, hYM⟩ := KcNPS.reduce_Y d hd h M (by linarith) (by linarith)
  obtain ⟨B, hBdef⟩ : ∃ B : Bool → ℕ → Finset ℕ, B = fun s X =>
      (KcNPS.prs (KcNPS.Yof d h)).filter (fun r =>
        ϑ * h < |KcNPS.Rs s (M - 2 * r ^ d) X - (X : ℝ) * KcNPS.S (M - 2 * r ^ d)|) := ⟨_, rfl⟩
  have hB : ∀ (s : Bool) (X : ℕ), (X : ℝ) ≤ h →
      ((B s X).card : ℝ) ≤ KcNPS.Yof d h * (M : ℝ) ^ (-κ) := by
    intro s X hX
    rw [hBdef]
    exact hC M h X s hMC hMe hh21 hhM hX
  have hX1 : ((⌊δ * h⌋₊ - 1 : ℕ) : ℝ) ≤ h := by
    have a : ((⌊δ * h⌋₊ - 1 : ℕ) : ℝ) ≤ (⌊δ * h⌋₊ : ℝ) := by exact_mod_cast Nat.sub_le _ _
    have b : (⌊δ * h⌋₊ : ℝ) ≤ δ * h := Nat.floor_le (by positivity)
    nlinarith
  have hX2 : (⌊(1 - δ) * h⌋₊ : ℝ) ≤ h := by
    have b : (⌊(1 - δ) * h⌋₊ : ℝ) ≤ (1 - δ) * h := Nat.floor_le (by nlinarith)
    nlinarith
  have hX3 : (⌊h⌋₊ : ℝ) ≤ h := Nat.floor_le hhpos.le
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card
    (t := B false (⌊δ * h⌋₊ - 1) ∪ B false ⌊(1 - δ) * h⌋₊ ∪ B false ⌊h⌋₊ ∪
      (B true (⌊δ * h⌋₊ - 1) ∪ B true ⌊(1 - δ) * h⌋₊ ∪ B true ⌊h⌋₊)) ?_)) ?_
  · classical
    intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨hrp, lo, hi, lc, rc, h0, h1, h2, h3, hnot⟩ := hr
    have hrp' : r ∈ KcNPS.prs (KcNPS.Yof d h) := by
      unfold KcNPS.prs
      rw [Finset.mem_filter]
      exact Finset.mem_filter.1 hrp
    by_contra hU
    simp only [Finset.mem_union, not_or] at hU
    have good : ∀ s X, r ∉ B s X →
        |KcNPS.Rs s (M - 2 * r ^ d) X - (X : ℝ) * KcNPS.S (M - 2 * r ^ d)| ≤ ϑ * h := by
      intro s X hn
      rw [hBdef] at hn
      simp only [Finset.mem_filter, not_and, not_lt] at hn
      exact hn hrp'
    have hS2 := KcNPS.S_ge (M - 2 * r ^ d)
    obtain ⟨a1, a2⟩ := KcNPS.reduce_bounds (fun t => KcNPS.w t * KcNPS.w (M - 2 * r ^ d - t))
      (fun t => mul_nonneg (KcNPS.reduce_w_nonneg _) (KcNPS.reduce_w_nonneg _))
      δ h lo hi (KcNPS.S (M - 2 * r ^ d)) KcNPS.C2 ϑ lc rc hδ hδ1 hhpos h4 hC2 hS2 hϑdef
      h0 h2 h3 (good false _ hU.1.1.1) (good false _ hU.1.1.2) (good false _ hU.1.2)
    obtain ⟨b1, b2⟩ := KcNPS.reduce_bounds (fun t => KcNPS.w t * KcNPS.w (M - 2 * r ^ d + t))
      (fun t => mul_nonneg (KcNPS.reduce_w_nonneg _) (KcNPS.reduce_w_nonneg _))
      δ h lo hi (KcNPS.S (M - 2 * r ^ d)) KcNPS.C2 ϑ lc rc hδ hδ1 hhpos h4 hC2 hS2 hϑdef
      h0 h2 h3 (good true _ hU.2.1.1) (good true _ hU.2.1.2) (good true _ hU.2.2)
    apply hnot
    left
    intro TS n
    have hn : n.toNat = M - 2 * r ^ d := by
      show ((M : ℤ) - 2 * (r : ℤ) ^ d).toNat = M - 2 * r ^ d
      have e : (r : ℤ) ^ d = ((r ^ d : ℕ) : ℤ) := by push_cast; rfl
      rw [e]
      generalize r ^ d = K
      omega
    rw [hn]
    exact ⟨a1, a2, b1, b2⟩
  · have hc := KcNPS.reduce_card6 (B false (⌊δ * h⌋₊ - 1)) (B false ⌊(1 - δ) * h⌋₊)
      (B false ⌊h⌋₊) (B true (⌊δ * h⌋₊ - 1)) (B true ⌊(1 - δ) * h⌋₊) (B true ⌊h⌋₊)
    have := hB false _ hX1
    have := hB false _ hX2
    have := hB false _ hX3
    have := hB true _ hX1
    have := hB true _ hX2
    have := hB true _ hX3
    exact KcNPS.reduce_final _ (KcNPS.Yof d h) M κ δ (by linarith) hY1 hYM (hA M hMA)

-- @@ main
theorem Conjectures.Goldbach.KcDeviationNearPointBoundsShift : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ d : ℕ, 2 ≤ d → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ (c0 C : ℝ), 0 < c0 ∧ 1 ≤ C ∧ ∀ (M : ℕ) (h : ℝ), C ≤ (M : ℝ) → Even M → (2 * (M : ℝ)) ^ ((21/40 : ℝ) / δ) ≤ h → h ≤ (M : ℝ) / 10 → let Y := ((2 : ℝ) ^ (-(d : ℝ) - 3) * h) ^ (1 / (d : ℝ)); let prs := (Finset.Icc 1 (Nat.floor (2 * Y))).filter (fun r : ℕ => Y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y ∧ Nat.Prime r); ((prs.filter (fun r : ℕ => ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧ δ * h ≤ hi - lo ∧ ¬ ((let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); let n : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ d; c0 * (hi - lo) * S n.toNat ≤ (∑ t ∈ TS, w t * w (n.toNat - t)) ∧ (∑ t ∈ TS, w t * w (n.toNat - t)) ≤ 30 * (hi - lo) * S n.toNat ∧ c0 * (hi - lo) * S n.toNat ≤ (∑ t ∈ TS, w t * w (n.toNat + t)) ∧ (∑ t ∈ TS, w t * w (n.toNat + t)) ≤ 30 * (hi - lo) * S n.toNat) ∨ (let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); let n : ℤ := (M : ℤ) + 2 * (r : ℤ) ^ d; c0 * (hi - lo) * S n.toNat ≤ (∑ t ∈ TS, w t * w (n.toNat - t)) ∧ (∑ t ∈ TS, w t * w (n.toNat - t)) ≤ 30 * (hi - lo) * S n.toNat ∧ c0 * (hi - lo) * S n.toNat ≤ (∑ t ∈ TS, w t * w (n.toNat + t)) ∧ (∑ t ∈ TS, w t * w (n.toNat + t)) ≤ 30 * (hi - lo) * S n.toNat)))).card : ℝ) ≤ δ * Y / Real.log Y) :=
  KcNPS.reduction KcNPS.core_K
