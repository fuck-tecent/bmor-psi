import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSameConductorSymmetricZeroCount.GaussianKernel

open Real MeasureTheory Filter Set
open scoped Topology BigOperators Interval

namespace AlpogeSameConductorSymZeroCountAux

noncomputable section

lemma cG_le_seven_div_fifty : cG ≤ 7 / 50 := by
  unfold cG
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

def primeEnv (x : ℝ) : ℝ :=
  (2 / Real.sqrt x + (7 / 25) * (Real.log x / Real.sqrt x)) * Real.exp (-bG * (Real.log x) ^ 2)

def primeTerm (n : ℕ) : ℝ :=
  if n < 2 then 0
  else (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) *
    (2 / Real.log (n : ℝ) + 2 * (7 / 50)) * Real.exp (-bG * (Real.log (n : ℝ)) ^ 2)

lemma primeEnv_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ primeEnv x := by
  unfold primeEnv
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  positivity

lemma primeTerm_nonneg (n : ℕ) : 0 ≤ primeTerm n := by
  unfold primeTerm
  split_ifs with h
  · exact le_rfl
  · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast not_lt.mp h
    have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have hvm : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    positivity

lemma vonMangoldt_le_log_self (n : ℕ) : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  split_ifs with h
  · have hpos : 0 < n := h.pos
    have hmf_pos : 0 < n.minFac := Nat.minFac_pos n
    have hmf_le : n.minFac ≤ n := Nat.minFac_le hpos
    exact Real.log_le_log (by exact_mod_cast hmf_pos) (by exact_mod_cast hmf_le)
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn0)

lemma primeTerm_le_primeEnv {n : ℕ} (hn : 2 ≤ n) : primeTerm n ≤ primeEnv (n : ℝ) := by
  unfold primeTerm primeEnv
  simp only [not_lt.mpr hn, ↓reduceIte]
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le one_lt_two hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hvm := vonMangoldt_le_log_self n
  have h1 : (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (2 / Real.log (n : ℝ) + 2 * (7 / 50)) ≤
      (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) * (2 / Real.log (n : ℝ) + 2 * (7 / 50)) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hvm hrt_pos.le) (by positivity)
  have h2 : (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) * (2 / Real.log (n : ℝ) + 2 * (7 / 50)) =
      2 / Real.sqrt (n : ℝ) + (7 / 25) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
    field_simp [hlog_pos.ne', hrt_pos.ne']
    ring
  rw [h2] at h1
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

lemma vonMangoldt_eq_zero_of_mod6 {n : ℕ} (hn : 5 ≤ n)
    (h1 : n % 6 ≠ 1) (h5 : n % 6 ≠ 5)
    (h2 : ∀ k : ℕ, n ≠ 2 ^ k) (h3 : ∀ k : ℕ, n ≠ 3 ^ k) :
    ArithmeticFunction.vonMangoldt n = 0 := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  split_ifs with hp
  · exfalso
    rw [isPrimePow_nat_iff] at hp
    obtain ⟨p, k, hp_prime, _, rfl⟩ := hp
    have hp2 : p ≠ 2 := fun h => by subst h; exact h2 k rfl
    have hp3 : p ≠ 3 := fun h => by subst h; exact h3 k rfl
    have hp_mod : p % 6 = 1 ∨ p % 6 = 5 := by
      have hd2 : ¬ 2 ∣ p := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp h).symm
      have hd3 : ¬ 3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_prime).mp h).symm
      omega
    have hpow_mod : ∀ m : ℕ, (p ^ m) % 6 = 1 ∨ (p ^ m) % 6 = 5 := by
      intro m
      induction m with
      | zero => left; norm_num
      | succ m ih =>
        rw [pow_succ, Nat.mul_mod]
        rcases ih with hm | hm <;> rcases hp_mod with hp' | hp' <;> rw [hm, hp'] <;> omega
    rcases hpow_mod k with hk | hk
    · exact h1 hk
    · exact h5 hk
  · rfl

lemma primeTerm_eq_zero_of_mod6 {n : ℕ} (hn : 5 ≤ n)
    (h1 : n % 6 ≠ 1) (h5 : n % 6 ≠ 5)
    (h2 : ∀ k : ℕ, n ≠ 2 ^ k) (h3 : ∀ k : ℕ, n ≠ 3 ^ k) :
    primeTerm n = 0 := by
  unfold primeTerm
  have hnotlt : ¬ n < 2 := by omega
  simp only [hnotlt, ↓reduceIte, vonMangoldt_eq_zero_of_mod6 hn h1 h5 h2 h3, zero_div, zero_mul]

-- Integer-power certification helpers for log and exp
lemma log_two_lower : (693 / 1000 : ℝ) ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

lemma log_two_upper : Real.log 2 ≤ (694 / 1000 : ℝ) := by
  linarith [Real.log_two_lt_d9]

lemma log_lower_of_pow {n a b : ℕ} (_hn : 0 < n) (hb : 0 < b) (h : 2 ^ a ≤ n ^ b) :
    ((a : ℝ) / (b : ℝ)) * (693 / 1000) ≤ Real.log (n : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hlog : Real.log ((2 ^ a : ℕ) : ℝ) ≤ Real.log ((n ^ b : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  push_cast at hlog
  rw [Real.log_pow, Real.log_pow] at hlog
  have h1 : ((a : ℝ) / (b : ℝ)) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hb_pos]
    linarith
  have h2 : ((a : ℝ) / (b : ℝ)) * (693 / 1000) ≤ ((a : ℝ) / (b : ℝ)) * Real.log 2 :=
    mul_le_mul_of_nonneg_left log_two_lower (by positivity)
  linarith

lemma log_upper_of_pow {n a b : ℕ} (hn : 0 < n) (hb : 0 < b) (h : n ^ b ≤ 2 ^ a) :
    Real.log (n : ℝ) ≤ ((a : ℝ) / (b : ℝ)) * (694 / 1000) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hlog : Real.log ((n ^ b : ℕ) : ℝ) ≤ Real.log ((2 ^ a : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  push_cast at hlog
  rw [Real.log_pow, Real.log_pow] at hlog
  have h1 : Real.log (n : ℝ) ≤ ((a : ℝ) / (b : ℝ)) * Real.log 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb_pos]
    linarith
  have h2 : ((a : ℝ) / (b : ℝ)) * Real.log 2 ≤ ((a : ℝ) / (b : ℝ)) * (694 / 1000) :=
    mul_le_mul_of_nonneg_left log_two_upper (by positivity)
  linarith

lemma exp_neg_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)⁻¹ := by
  rw [Real.exp_neg]
  have hs := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
  norm_num at hs
  have hden : 0 < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by positivity
  exact inv_anti₀ hden (by linarith)

lemma exp_neg_le_taylor3 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6)⁻¹ := by
  rw [Real.exp_neg]
  have hs := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
  norm_num at hs
  have hden : 0 < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by positivity
  exact inv_anti₀ hden (by linarith)

lemma log_25_lower : (3205 / 1000 : ℝ) ≤ Real.log 25 := by
  have h := log_lower_of_pow (n := 25) (a := 37) (b := 8) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith

-- Monotonicity of primeEnv on [25, ∞)
lemma primeEnv_antitoneOn : AntitoneOn primeEnv (Set.Ici 25) := by
  have hlog2 : ∀ x ∈ Set.Ici (25 : ℝ), (2 : ℝ) ≤ Real.log x := fun x hx => by
    have h25 := log_25_lower
    have hle : Real.log 25 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    linarith
  have hpref_anti : AntitoneOn (fun x : ℝ => 2 / Real.sqrt x + (7 / 25) * (Real.log x / Real.sqrt x)) (Set.Ici 25) := by
    have h1 : AntitoneOn (fun x : ℝ => 2 / Real.sqrt x) (Set.Ici 25) := fun x hx y hy hxy =>
      div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith [Set.mem_Ici.mp hx]))
        (Real.sqrt_le_sqrt hxy)
    have h2 : AntitoneOn (fun x : ℝ => Real.log x / Real.sqrt x) (Set.Ici 25) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 25) ?_ ?_ ?_
      · exact ContinuousOn.div (Real.continuousOn_log.mono fun x hx =>
            (by linarith [Set.mem_Ici.mp hx] : (0 : ℝ) < x).ne')
          Real.continuous_sqrt.continuousOn fun x hx =>
            (Real.sqrt_pos.mpr (by linarith [Set.mem_Ici.mp hx])).ne'
      · intro x hx
        have hx25 : 25 < x := by simpa [interior_Ici] using hx
        have hx0 : 0 < x := by linarith
        have hd1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
        have hd2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx0.ne'
        exact (hd1.div hd2 (Real.sqrt_pos.mpr hx0).ne').differentiableAt.differentiableWithinAt
      · intro x hx
        have hx25 : 25 < x := by simpa [interior_Ici] using hx
        have hx0 : 0 < x := by linarith
        have hrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
        have hd1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
        have hd2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx0.ne'
        have hder : deriv (fun t : ℝ => Real.log t / Real.sqrt t) x =
            (x⁻¹ * Real.sqrt x - Real.log x * (1 / (2 * Real.sqrt x))) / (Real.sqrt x) ^ 2 :=
          (hd1.div hd2 hrt.ne').deriv
        rw [hder]
        have hlogx : 2 ≤ Real.log x := hlog2 x hx25.le
        have heq : (x⁻¹ * Real.sqrt x - Real.log x * (1 / (2 * Real.sqrt x))) / (Real.sqrt x) ^ 2 =
            (2 - Real.log x) / (2 * x * Real.sqrt x) := by
          rw [Real.sq_sqrt hx0.le]
          have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
          field_simp [hx0.ne', hrt.ne']
          nlinarith [hsq]
        rw [heq]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    intro x hx y hy hxy
    have ha := h1 hx hy hxy
    have hb := h2 hx hy hxy
    linarith
  have hexp_anti : AntitoneOn (fun x : ℝ => Real.exp (-bG * (Real.log x) ^ 2)) (Set.Ici 25) := by
    intro x hx y hy hxy
    apply Real.exp_le_exp.mpr
    have hx1 : 1 ≤ x := by linarith [Set.mem_Ici.mp hx]
    have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hlxy : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
    have hsq : (Real.log x) ^ 2 ≤ (Real.log y) ^ 2 := by nlinarith
    have hb : 0 < bG := bG_pos
    nlinarith
  intro x hx y hy hxy
  unfold primeEnv
  have hx1 : 1 ≤ x := by linarith [Set.mem_Ici.mp hx]
  have hy1 : 1 ≤ y := by linarith [Set.mem_Ici.mp hy]
  have hp_nn : 0 ≤ 2 / Real.sqrt y + (7 / 25) * (Real.log y / Real.sqrt y) := by
    have := Real.log_nonneg hy1; positivity
  exact mul_le_mul (hpref_anti hx hy hxy) (hexp_anti hx hy hxy) (Real.exp_pos _).le
    (le_trans hp_nn (hpref_anti hx hy hxy))

-- Tail integral bound for primeEnv on (25, ∞)
lemma integral_primeEnv_Ioi_25 :
    IntegrableOn primeEnv (Set.Ioi 25) ∧
    ∫ x in Set.Ioi (25 : ℝ), primeEnv x ≤ (73 / 2) * Real.exp (-bG * (Real.log 25) ^ 2) := by
  let F : ℝ → ℝ := fun x => -(73 / 10) * Real.exp ((1 / 2) * Real.log x - bG * (Real.log x) ^ 2)
  let G : ℝ → ℝ := fun x =>
    (73 / 10) * ((2 * bG * Real.log x - 1 / 2) / Real.sqrt x) * Real.exp (-bG * (Real.log x) ^ 2)
  have hG_deriv : ∀ x ∈ Set.Ici (25 : ℝ), HasDerivAt F (G x) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [Set.mem_Ici.mp hx]
    have hd_log : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
    have hd_arg : HasDerivAt (fun t : ℝ => (1 / 2) * Real.log t - bG * (Real.log t) ^ 2)
        ((1 / 2) * x⁻¹ - bG * (2 * Real.log x * x⁻¹)) x := by
      have h1 : HasDerivAt (fun t : ℝ => (1 / 2) * Real.log t) ((1 / 2) * x⁻¹) x :=
        hd_log.const_mul (1 / 2)
      have h2 : HasDerivAt (fun t : ℝ => bG * (Real.log t) ^ 2) (bG * (2 * Real.log x * x⁻¹)) x :=
        ((hd_log.pow 2).const_mul bG).congr_deriv (by ring)
      exact h1.sub h2
    have hF := (hd_arg.exp).const_mul (-(73 / 10))
    refine hF.congr_deriv ?_
    dsimp [G]
    have hhalf : Real.exp ((1 / 2) * Real.log x - bG * (Real.log x) ^ 2) =
        Real.sqrt x * Real.exp (-bG * (Real.log x) ^ 2) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]
      congr 1
      · congr 1; ring
      · congr 1; ring
    rw [hhalf]
    have hrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    field_simp [hx0.ne', hrt.ne']
    rw [Real.sq_sqrt hx0.le]
    ring
  have hG_int : IntegrableOn G (Set.Ioi 25) := by
    have hr := integrableOn_Ioi_rpow_of_lt (a := -(2 : ℝ)) (by norm_num) (c := 25) (by norm_num)
    have hcont_G : ContinuousOn G (Set.Ioi 25) := by
      dsimp [G]
      refine ((continuousOn_const.mul ((continuousOn_const.mul (Real.continuousOn_log.mono
        fun x hx => (by linarith [Set.mem_Ioi.mp hx] : (0 : ℝ) < x).ne') |>.sub continuousOn_const).div
        Real.continuous_sqrt.continuousOn fun x hx => (Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp hx])).ne')).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
          ((Real.continuousOn_log.mono fun x hx => (by linarith [Set.mem_Ioi.mp hx] : (0 : ℝ) < x).ne').pow 2))))
    let C : ℝ := (73 / 10) * (2 * bG) * Real.exp (25 / (4 * bG))
    refine (hr.const_mul C).mono' (hcont_G.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx25 : 25 < x := hx
    have hx0 : 0 < x := by linarith
    have hl_ge : 3205 / 1000 ≤ Real.log x := log_25_lower.trans (Real.log_le_log (by norm_num) hx25.le)
    have hpos_num : 0 ≤ 2 * bG * Real.log x - 1 / 2 := by unfold bG; linarith
    rw [Real.norm_of_nonneg (by dsimp [G]; positivity)]
    dsimp [G]
    have hnum_le : 2 * bG * Real.log x - 1 / 2 ≤ 2 * bG * Real.log x := by linarith
    have hlog_le_x : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have hexp_le : Real.exp (-bG * (Real.log x) ^ 2) ≤ Real.exp (25 / (4 * bG)) * x ^ (-(5 / 2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hx0, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : 0 ≤ bG * (Real.log x - 5 / (2 * bG)) ^ 2 := mul_nonneg bG_pos.le (sq_nonneg _)
      have hb0 : bG ≠ 0 := bG_pos.ne'
      have hexp : bG * (Real.log x - 5 / (2 * bG)) ^ 2 =
          bG * (Real.log x) ^ 2 - 5 * Real.log x + 25 / (4 * bG) := by
        rw [sub_sq]; field_simp [hb0]; ring
      linarith
    have hpow : x / Real.sqrt x * x ^ (-(5 / 2 : ℝ)) = x ^ (-(2 : ℝ)) := by
      calc x / Real.sqrt x * x ^ (-(5 / 2 : ℝ))
          = x ^ (1 : ℝ) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(5 / 2 : ℝ)) := by
            rw [Real.rpow_one, Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hx0.le]
        _ = x ^ ((1 : ℝ) + -(1 / 2 : ℝ) + -(5 / 2 : ℝ)) := by
            rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        _ = x ^ (-(2 : ℝ)) := by norm_num
    have h1 : (2 * bG * Real.log x - 1 / 2) / Real.sqrt x ≤ (2 * bG) * (x / Real.sqrt x) := by
      have hrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
      rw [div_le_iff₀ hrt]
      have hmul : (2 * bG) * (x / Real.sqrt x) * Real.sqrt x = 2 * bG * x := by
        field_simp [hrt.ne']
      rw [hmul]
      nlinarith [bG_pos]
    calc (73 / 10) * ((2 * bG * Real.log x - 1 / 2) / Real.sqrt x) * Real.exp (-bG * (Real.log x) ^ 2)
        ≤ (73 / 10) * ((2 * bG) * (x / Real.sqrt x)) * (Real.exp (25 / (4 * bG)) * x ^ (-(5 / 2 : ℝ))) := by
          have hb : 0 < bG := bG_pos
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hexp_le
            (Real.exp_pos _).le (by positivity)
      _ = C * (x / Real.sqrt x * x ^ (-(5 / 2 : ℝ))) := by dsimp [C]; ring
      _ = C * x ^ (-(2 : ℝ)) := by rw [hpow]
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => (1 / 2) * u - bG * u ^ 2) atTop atBot := by
      have hlin : Tendsto (fun u : ℝ => (-(bG / 2)) * u) atTop atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by unfold bG; norm_num) tendsto_id
      refine Filter.tendsto_atBot_mono' atTop ?_ hlin
      filter_upwards [Filter.eventually_ge_atTop (1 / bG)] with u hu
      have hb0 : 0 < bG := bG_pos
      have hb1 : bG ≤ 1 := by unfold bG; norm_num
      have hbu : 1 ≤ bG * u := (div_le_iff₀ hb0).mp hu |>.trans_eq (mul_comm u bG)
      have hu0 : 0 ≤ u := le_trans (by positivity) hu
      nlinarith
    have h2 : Tendsto (fun x : ℝ => Real.exp ((1 / 2) * Real.log x - bG * (Real.log x) ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (h1.comp Real.tendsto_log_atTop)
    simpa [F] using h2.const_mul (-(73 / 10))
  have hG_eval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv hG_int hF_lim
  have hF25 : -F 25 = (73 / 2) * Real.exp (-bG * (Real.log 25) ^ 2) := by
    dsimp [F]
    have hhalf : Real.exp ((1 / 2) * Real.log 25 - bG * (Real.log 25) ^ 2) =
        5 * Real.exp (-bG * (Real.log 25) ^ 2) := by
      rw [sub_eq_add_neg, Real.exp_add, show (1 / 2) * Real.log (25 : ℝ) = Real.log 5 by
        rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]; norm_num; ring,
        Real.exp_log (by norm_num)]
      congr 2; ring
    rw [hhalf]; ring
  have hle_pt : ∀ x ∈ Set.Ioi (25 : ℝ), primeEnv x ≤ G x := by
    intro x hx
    have hx25 : 25 < x := hx
    have hx0 : 0 < x := by linarith
    have hrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hl : 3205 / 1000 ≤ Real.log x := log_25_lower.trans (Real.log_le_log (by norm_num) hx25.le)
    unfold primeEnv
    dsimp [G]
    rw [show 2 / Real.sqrt x + (7 / 25) * (Real.log x / Real.sqrt x) =
      (2 + (7 / 25) * Real.log x) / Real.sqrt x by ring]
    have hlin : 2 + (7 / 25) * Real.log x ≤ (73 / 10) * (2 * bG * Real.log x - 1 / 2) := by
      unfold bG; linarith
    have hdiv : (2 + (7 / 25) * Real.log x) / Real.sqrt x ≤
        (73 / 10) * ((2 * bG * Real.log x - 1 / 2) / Real.sqrt x) := by
      rw [show (73 / 10) * ((2 * bG * Real.log x - 1 / 2) / Real.sqrt x) =
        ((73 / 10) * (2 * bG * Real.log x - 1 / 2)) / Real.sqrt x by ring]
      exact div_le_div_of_nonneg_right hlin hrt.le
    exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
  have hcont_env : ContinuousOn primeEnv (Set.Ioi 25) := by
    unfold primeEnv
    refine (((continuousOn_const.div Real.continuous_sqrt.continuousOn
      fun x hx => (Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp hx])).ne').add
      (continuousOn_const.mul ((Real.continuousOn_log.mono fun x hx =>
        (by linarith [Set.mem_Ioi.mp hx] : (0 : ℝ) < x).ne').div
        Real.continuous_sqrt.continuousOn fun x hx => (Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp hx])).ne'))).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        ((Real.continuousOn_log.mono fun x hx => (by linarith [Set.mem_Ioi.mp hx] : (0 : ℝ) < x).ne').pow 2))))
  have hE_int : IntegrableOn primeEnv (Set.Ioi 25) :=
    hG_int.mono' (hcont_env.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
        rw [Real.norm_of_nonneg (primeEnv_nonneg (by linarith [Set.mem_Ioi.mp hx]))]
        exact hle_pt x hx))
  refine ⟨hE_int, ?_⟩
  have hmono := MeasureTheory.setIntegral_mono_on hE_int hG_int measurableSet_Ioi hle_pt
  linarith [hG_eval, hF25]

-- Geometric decay for primeEnv(2 * x) when x ≥ 32
lemma primeEnv_two_mul_le {x : ℝ} (hx : 32 ≤ x) :
    primeEnv (2 * x) ≤ (1 / 2) * primeEnv x := by
  have hx0 : 0 < x := by linarith
  have hlog2 : (693 / 1000 : ℝ) ≤ Real.log 2 := log_two_lower
  have hlogx : 5 * (693 / 1000 : ℝ) ≤ Real.log x := by
    have h32 : Real.log 32 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow] at h32
    push_cast at h32
    linarith
  have hpref : 2 / Real.sqrt (2 * x) + (7 / 25) * (Real.log (2 * x) / Real.sqrt (2 * x)) ≤
      2 / Real.sqrt x + (7 / 25) * (Real.log x / Real.sqrt x) := by
    -- We already proved primeEnv's prefactor is decreasing? Even simpler: check directly!
    have hrt2 : Real.sqrt (2 * x) = Real.sqrt 2 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
    have hrt2_ge : (14 / 10 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hlog2x : Real.log (2 * x) = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
    have hlog2_hi : Real.log 2 ≤ 7 / 10 := by linarith [log_two_upper]
    have hrtx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    rw [hrt2, hlog2x]
    rw [show 2 / (Real.sqrt 2 * Real.sqrt x) + (7 / 25) * ((Real.log 2 + Real.log x) / (Real.sqrt 2 * Real.sqrt x)) =
      ((2 + (7 / 25) * (Real.log 2 + Real.log x)) / Real.sqrt 2) / Real.sqrt x by ring,
      show 2 / Real.sqrt x + (7 / 25) * (Real.log x / Real.sqrt x) =
      (2 + (7 / 25) * Real.log x) / Real.sqrt x by ring]
    apply div_le_div_of_nonneg_right _ hrtx.le
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hexp : Real.exp (-bG * (Real.log (2 * x)) ^ 2) ≤ (1 / 2) * Real.exp (-bG * (Real.log x) ^ 2) := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    have hdiff : -bG * (Real.log 2 + Real.log x) ^ 2 =
        -bG * (Real.log x) ^ 2 + (-(bG * (2 * Real.log 2 * Real.log x + (Real.log 2) ^ 2))) := by ring
    rw [hdiff, Real.exp_add]
    have harg : (74 / 100 : ℝ) ≤ bG * (2 * Real.log 2 * Real.log x + (Real.log 2) ^ 2) := by
      unfold bG; nlinarith
    have hexp_half : Real.exp (-(bG * (2 * Real.log 2 * Real.log x + (Real.log 2) ^ 2))) ≤ 1 / 2 := by
      refine (Real.exp_le_exp.mpr (neg_le_neg harg)).trans ?_
      refine (exp_neg_le_taylor3 (by norm_num)).trans ?_
      norm_num
    nlinarith [Real.exp_pos (-bG * (Real.log x) ^ 2)]
  unfold primeEnv
  have hp_nn : 0 ≤ 2 / Real.sqrt (2 * x) + (7 / 25) * (Real.log (2 * x) / Real.sqrt (2 * x)) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * x); positivity
  calc (2 / Real.sqrt (2 * x) + (7 / 25) * (Real.log (2 * x) / Real.sqrt (2 * x))) *
        Real.exp (-bG * (Real.log (2 * x)) ^ 2)
      ≤ (2 / Real.sqrt x + (7 / 25) * (Real.log x / Real.sqrt x)) *
        ((1 / 2) * Real.exp (-bG * (Real.log x) ^ 2)) :=
        mul_le_mul hpref hexp (Real.exp_pos _).le (le_trans hp_nn hpref)
    _ = (1 / 2) * ((2 / Real.sqrt x + (7 / 25) * (Real.log x / Real.sqrt x)) *
        Real.exp (-bG * (Real.log x) ^ 2)) := by ring

lemma primeEnv_pow2_tail (k : ℕ) :
    primeEnv ((32 * 2 ^ k : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ k * primeEnv 32 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcast : ((32 * 2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((32 * 2 ^ k : ℕ) : ℝ) := by
      push_cast; rw [pow_succ]; ring
    rw [hcast]
    have h32 : (32 : ℝ) ≤ ((32 * 2 ^ k : ℕ) : ℝ) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      exact_mod_cast (show 32 ≤ 32 * 2 ^ k by nlinarith)
    calc primeEnv (2 * ((32 * 2 ^ k : ℕ) : ℝ))
        ≤ (1 / 2) * primeEnv ((32 * 2 ^ k : ℕ) : ℝ) := primeEnv_two_mul_le h32
      _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ k * primeEnv 32) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (k + 1) * primeEnv 32 := by rw [pow_succ]; ring

lemma primeEnv_pow3_tail (k : ℕ) :
    primeEnv ((81 * 3 ^ k : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ k * primeEnv 81 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcast : ((81 * 3 ^ (k + 1) : ℕ) : ℝ) = 3 * ((81 * 3 ^ k : ℕ) : ℝ) := by
      push_cast; rw [pow_succ]; ring
    rw [hcast]
    have h81 : (81 : ℝ) ≤ ((81 * 3 ^ k : ℕ) : ℝ) := by
      have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
      exact_mod_cast (show 81 ≤ 81 * 3 ^ k by nlinarith)
    have hstep1 : primeEnv (3 * ((81 * 3 ^ k : ℕ) : ℝ)) ≤ primeEnv (2 * ((81 * 3 ^ k : ℕ) : ℝ)) :=
      primeEnv_antitoneOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    calc primeEnv (3 * ((81 * 3 ^ k : ℕ) : ℝ))
        ≤ primeEnv (2 * ((81 * 3 ^ k : ℕ) : ℝ)) := hstep1
      _ ≤ (1 / 2) * primeEnv ((81 * 3 ^ k : ℕ) : ℝ) := primeEnv_two_mul_le (by linarith)
      _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ k * primeEnv 81) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (k + 1) * primeEnv 81 := by rw [pow_succ]; ring

lemma sum_geom_half (N : ℕ) : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h := geom_sum_eq (x := (1 / 2 : ℝ)) (by norm_num) N
  rw [h, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
  have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

-- Generic upper bound for primeTerm(p^k) or primeEnv(n) using rational certificates
lemma primeEnv_cert {n : ℕ} {al bl ah bh : ℕ} {slo ub : ℝ}
    (hn : 2 ≤ n) (hbl : 0 < bl) (hbh : 0 < bh)
    (hpow_lo : 2 ^ al ≤ n ^ bl) (hpow_hi : n ^ bh ≤ 2 ^ ah)
    (hslo_pos : 0 < slo) (hslo_sq : slo ^ 2 ≤ (n : ℝ))
    (hub : let llo := ((al : ℝ) / (bl : ℝ)) * (693 / 1000)
           let lhi := ((ah : ℝ) / (bh : ℝ)) * (694 / 1000)
           let x := bG * llo ^ 2
           (2 + (7 / 25) * lhi) / (slo * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)) ≤ ub) :
    primeEnv (n : ℝ) ≤ ub := by
  have hn_pos : 0 < n := by omega
  have hllo : ((al : ℝ) / (bl : ℝ)) * (693 / 1000) ≤ Real.log (n : ℝ) :=
    log_lower_of_pow hn_pos hbl hpow_lo
  have hlhi : Real.log (n : ℝ) ≤ ((ah : ℝ) / (bh : ℝ)) * (694 / 1000) :=
    log_upper_of_pow hn_pos hbh hpow_hi
  have hrt : slo ≤ Real.sqrt (n : ℝ) := (Real.le_sqrt hslo_pos.le (by positivity)).mpr hslo_sq
  set llo : ℝ := ((al : ℝ) / (bl : ℝ)) * (693 / 1000)
  set lhi : ℝ := ((ah : ℝ) / (bh : ℝ)) * (694 / 1000)
  set x : ℝ := bG * llo ^ 2
  have hllo_nn : 0 ≤ llo := by positivity
  have hx_nn : 0 ≤ x := by dsimp [x]; have := bG_pos; positivity
  have hexp : Real.exp (-bG * (Real.log (n : ℝ)) ^ 2) ≤
      (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)⁻¹ := by
    have hsq : llo ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have hle : -bG * (Real.log (n : ℝ)) ^ 2 ≤ -x := by dsimp [x]; have := bG_pos; nlinarith
    exact (Real.exp_le_exp.mpr hle).trans (exp_neg_le_taylor4 hx_nn)
  unfold primeEnv
  have hpref : 2 / Real.sqrt (n : ℝ) + (7 / 25) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) ≤
      (2 + (7 / 25) * lhi) / slo := by
    rw [show 2 / Real.sqrt (n : ℝ) + (7 / 25) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) =
      (2 + (7 / 25) * Real.log (n : ℝ)) / Real.sqrt (n : ℝ) by ring]
    have hnum_le : 2 + (7 / 25) * Real.log (n : ℝ) ≤ 2 + (7 / 25) * lhi := by linarith
    have hnum_nn : 0 ≤ 2 + (7 / 25) * Real.log (n : ℝ) := by
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have := Real.log_nonneg h1n; positivity
    exact (div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left (by linarith) hslo_pos hrt)
  have hcomb : (2 / Real.sqrt (n : ℝ) + (7 / 25) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) *
      Real.exp (-bG * (Real.log (n : ℝ)) ^ 2) ≤
      ((2 + (7 / 25) * lhi) / slo) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)⁻¹ := by
    have hnn : 0 ≤ 2 / Real.sqrt (n : ℝ) + (7 / 25) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have := Real.log_nonneg h1n; positivity
    exact mul_le_mul hpref hexp (Real.exp_pos _).le (le_trans hnn hpref)
  refine hcomb.trans ?_
  rw [← div_eq_mul_inv, div_div]
  exact hub

lemma primeTerm_pow_eq {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    primeTerm (p ^ k) = (1 / (k : ℝ)) * primeEnv ((p ^ k : ℕ) : ℝ) := by
  have hge2 : 2 ≤ p ^ k := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  unfold primeTerm primeEnv
  simp only [not_lt.mpr hge2, ↓reduceIte, ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlogpk : Real.log ((p ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log (p : ℝ) := by
    push_cast; rw [Real.log_pow]
  have hrt_pos : 0 < Real.sqrt ((p ^ k : ℕ) : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < p ^ k))
  rw [hlogpk]
  field_simp [hlogp_pos.ne', hk_pos.ne', hrt_pos.ne']
  ring

lemma primeTerm_cert_prime {n al bl ah bh : ℕ} {slo ub : ℝ}
    (hn : 2 ≤ n) (hbl : 0 < bl) (hbh : 0 < bh)
    (hpow_lo : 2 ^ al ≤ n ^ bl) (hpow_hi : n ^ bh ≤ 2 ^ ah)
    (hslo_pos : 0 < slo) (hslo_sq : slo ^ 2 ≤ (n : ℝ))
    (hub : let llo := ((al : ℝ) / (bl : ℝ)) * (693 / 1000)
           let lhi := ((ah : ℝ) / (bh : ℝ)) * (694 / 1000)
           let x := bG * llo ^ 2
           (2 + (7 / 25) * lhi) / (slo * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)) ≤ ub) :
    primeTerm n ≤ ub :=
  (primeTerm_le_primeEnv hn).trans (primeEnv_cert hn hbl hbh hpow_lo hpow_hi hslo_pos hslo_sq hub)

lemma primeTerm_cert_pow {p k al bl ah bh : ℕ} {slo ub : ℝ}
    (hp : p.Prime) (hk : 0 < k) (hbl : 0 < bl) (hbh : 0 < bh)
    (hpow_lo : 2 ^ al ≤ (p ^ k) ^ bl) (hpow_hi : (p ^ k) ^ bh ≤ 2 ^ ah)
    (hslo_pos : 0 < slo) (hslo_sq : slo ^ 2 ≤ ((p ^ k : ℕ) : ℝ))
    (hub : let llo := ((al : ℝ) / (bl : ℝ)) * (693 / 1000)
           let lhi := ((ah : ℝ) / (bh : ℝ)) * (694 / 1000)
           let x := bG * llo ^ 2
           (2 + (7 / 25) * lhi) / (slo * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)) ≤ (k : ℝ) * ub) :
    primeTerm (p ^ k) ≤ ub := by
  have hge2 : 2 ≤ p ^ k := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  rw [primeTerm_pow_eq hp hk]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have he := primeEnv_cert hge2 hbl hbh hpow_lo hpow_hi hslo_pos hslo_sq hub
  rw [one_div_mul_eq_div, div_le_iff₀ hk_pos]
  linarith

lemma primeTerm_zero_of_not_primePow {n : ℕ} (h : ¬ IsPrimePow n) : primeTerm n = 0 := by
  unfold primeTerm
  split_ifs with hlt
  · rfl
  · rw [ArithmeticFunction.vonMangoldt_apply]; simp [h]

lemma not_isPrimePow_of_two_primes {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) : ¬ IsPrimePow n := by
  rw [isPrimePow_nat_iff]
  rintro ⟨r, k, hr, _, rfl⟩
  have h1 : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpn)
  have h2 : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hqn)
  exact hne (h1.trans h2.symm)

lemma head_sum_bound : ∑ n ∈ Finset.range 31, primeTerm n ≤ 6420 / 1000 := by
  have h0 : primeTerm 0 = 0 := by simp [primeTerm]
  have h1 : primeTerm 1 = 0 := by simp [primeTerm]
  have h6 : primeTerm 6 = 0 := primeTerm_zero_of_not_primePow
    (not_isPrimePow_of_two_primes Nat.prime_two Nat.prime_three (by norm_num) (by norm_num) (by norm_num))
  have h10 : primeTerm 10 = 0 := primeTerm_zero_of_not_primePow
    (not_isPrimePow_of_two_primes Nat.prime_two (by norm_num : Nat.Prime 5) (by norm_num) (by norm_num) (by norm_num))
  have h12 : primeTerm 12 = 0 := primeTerm_zero_of_not_primePow
    (not_isPrimePow_of_two_primes Nat.prime_two Nat.prime_three (by norm_num) (by norm_num) (by norm_num))
  have h14 : primeTerm 14 = 0 := primeTerm_zero_of_not_primePow
    (not_isPrimePow_of_two_primes Nat.prime_two (by norm_num : Nat.Prime 7) (by norm_num) (by norm_num) (by norm_num))
  have h15 : primeTerm 15 = 0 := primeTerm_zero_of_not_primePow
    (not_isPrimePow_of_two_primes Nat.prime_three (by norm_num : Nat.Prime 5) (by norm_num) (by norm_num) (by norm_num))
  have h18 : primeTerm 18 = 0 := primeTerm_zero_of_not_primePow
    (not_isPrimePow_of_two_primes Nat.prime_two Nat.prime_three (by norm_num) (by norm_num) (by norm_num))
  have h20 : primeTerm 20 = 0 := primeTerm_zero_of_not_primePow
    (not_isPrimePow_of_two_primes Nat.prime_two (by norm_num : Nat.Prime 5) (by norm_num) (by norm_num) (by norm_num))
  have h21 : primeTerm 21 = 0 := primeTerm_zero_of_not_primePow
    (not_isPrimePow_of_two_primes Nat.prime_three (by norm_num : Nat.Prime 7) (by norm_num) (by norm_num) (by norm_num))
  have h22 : primeTerm 22 = 0 := primeTerm_zero_of_not_primePow
    (not_isPrimePow_of_two_primes Nat.prime_two (by norm_num : Nat.Prime 11) (by norm_num) (by norm_num) (by norm_num))
  have h24 : primeTerm 24 = 0 := primeTerm_zero_of_not_primePow
    (not_isPrimePow_of_two_primes Nat.prime_two Nat.prime_three (by norm_num) (by norm_num) (by norm_num))
  have h26 : primeTerm 26 = 0 := primeTerm_zero_of_not_primePow
    (not_isPrimePow_of_two_primes Nat.prime_two (by norm_num : Nat.Prime 13) (by norm_num) (by norm_num) (by norm_num))
  have h28 : primeTerm 28 = 0 := primeTerm_zero_of_not_primePow
    (not_isPrimePow_of_two_primes Nat.prime_two (by norm_num : Nat.Prime 7) (by norm_num) (by norm_num) (by norm_num))
  have h30 : primeTerm 30 = 0 := primeTerm_zero_of_not_primePow
    (not_isPrimePow_of_two_primes Nat.prime_two Nat.prime_three (by norm_num) (by norm_num) (by norm_num))
  have h2 : primeTerm 2 ≤ 1466 / 1000 :=
    primeTerm_cert_prime (n := 2) (al := 1) (bl := 1) (ah := 1) (bh := 1) (slo := 7 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold bG; norm_num)
  have h3 : primeTerm 3 ≤ 1151 / 1000 :=
    primeTerm_cert_prime (n := 3) (al := 11) (bl := 7) (ah := 8) (bh := 5) (slo := 17 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold bG; norm_num)
  have h4 : primeTerm 4 ≤ 456 / 1000 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact primeTerm_cert_pow (p := 2) (k := 2) (al := 2) (bl := 1) (ah := 2) (bh := 1) (slo := 2)
      Nat.prime_two (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by unfold bG; norm_num)
  have h5 : primeTerm 5 ≤ 785 / 1000 :=
    primeTerm_cert_prime (n := 5) (al := 16) (bl := 7) (ah := 7) (bh := 3) (slo := 11 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold bG; norm_num)
  have h7 : primeTerm 7 ≤ 579 / 1000 :=
    primeTerm_cert_prime (n := 7) (al := 14) (bl := 5) (ah := 17) (bh := 6) (slo := 13 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold bG; norm_num)
  have h8 : primeTerm 8 ≤ 169 / 1000 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
    exact primeTerm_cert_pow (p := 2) (k := 3) (al := 3) (bl := 1) (ah := 3) (bh := 1) (slo := 14 / 5)
      Nat.prime_two (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by unfold bG; norm_num)
  have h9 : primeTerm 9 ≤ 224 / 1000 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num]
    exact primeTerm_cert_pow (p := 3) (k := 2) (al := 19) (bl := 6) (ah := 16) (bh := 5) (slo := 3)
      Nat.prime_three (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by unfold bG; norm_num)
  have h11 : primeTerm 11 ≤ 371 / 1000 :=
    primeTerm_cert_prime (n := 11) (al := 24) (bl := 7) (ah := 7) (bh := 2) (slo := 33 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold bG; norm_num)
  have h13 : primeTerm 13 ≤ 310 / 1000 :=
    primeTerm_cert_prime (n := 13) (al := 11) (bl := 3) (ah := 26) (bh := 7) (slo := 18 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold bG; norm_num)
  have h16 : primeTerm 16 ≤ 61 / 1000 := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
    exact primeTerm_cert_pow (p := 2) (k := 4) (al := 4) (bl := 1) (ah := 4) (bh := 1) (slo := 4)
      Nat.prime_two (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by unfold bG; norm_num)
  have h17 : primeTerm 17 ≤ 238 / 1000 :=
    primeTerm_cert_prime (n := 17) (al := 4) (bl := 1) (ah := 33) (bh := 8) (slo := 41 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold bG; norm_num)
  have h19 : primeTerm 19 ≤ 205 / 1000 :=
    primeTerm_cert_prime (n := 19) (al := 21) (bl := 5) (ah := 17) (bh := 4) (slo := 87 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold bG; norm_num)
  have h23 : primeTerm 23 ≤ 164 / 1000 :=
    primeTerm_cert_prime (n := 23) (al := 9) (bl := 2) (ah := 32) (bh := 7) (slo := 19 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold bG; norm_num)
  have h25 : primeTerm 25 ≤ 73 / 1000 := by
    rw [show (25 : ℕ) = 5 ^ 2 by norm_num]
    exact primeTerm_cert_pow (p := 5) (k := 2) (al := 37) (bl := 8) (ah := 14) (bh := 3) (slo := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by unfold bG; norm_num)
  have h27 : primeTerm 27 ≤ 45 / 1000 := by
    rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
    exact primeTerm_cert_pow (p := 3) (k := 3) (al := 19) (bl := 4) (ah := 24) (bh := 5) (slo := 103 / 20)
      Nat.prime_three (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by unfold bG; norm_num)
  have h29 : primeTerm 29 ≤ 122 / 1000 :=
    primeTerm_cert_prime (n := 29) (al := 34) (bl := 7) (ah := 39) (bh := 8) (slo := 107 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold bG; norm_num)
  have hexp : ∑ n ∈ Finset.range 31, primeTerm n =
      primeTerm 2 + primeTerm 3 + primeTerm 4 + primeTerm 5 + primeTerm 7 + primeTerm 8 +
      primeTerm 9 + primeTerm 11 + primeTerm 13 + primeTerm 16 + primeTerm 17 + primeTerm 19 +
      primeTerm 23 + primeTerm 25 + primeTerm 27 + primeTerm 29 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,
      h0, h1, h6, h10, h12, h14, h15, h18, h20, h21, h22, h24, h26, h28, h30]
    ring
  linarith

lemma tail_mod6_num_bound : (1 / 3 : ℝ) * ((73 / 2) * Real.exp (-bG * (Real.log 25) ^ 2)) ≤ 292 / 100 := by
  have hl := log_25_lower
  set x : ℝ := bG * (3205 / 1000 : ℝ) ^ 2
  have hx_nn : 0 ≤ x := by dsimp [x]; have := bG_pos; positivity
  have hsq : (3205 / 1000 : ℝ) ^ 2 ≤ (Real.log 25) ^ 2 := by nlinarith
  have hexp : Real.exp (-bG * (Real.log 25) ^ 2) ≤
      (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)⁻¹ := by
    refine (Real.exp_le_exp.mpr ?_).trans (exp_neg_le_taylor4 hx_nn)
    dsimp [x]; have := bG_pos; nlinarith
  have hnum : (1 / 3 : ℝ) * ((73 / 2) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)⁻¹) ≤ 292 / 100 := by
    dsimp [x]; unfold bG; norm_num
  linarith

lemma tail_pow2_num_bound : 2 * primeEnv 32 ≤ 21 / 100 := by
  have h32 : primeEnv (32 : ℝ) ≤ 105 / 1000 :=
    primeEnv_cert (n := 32) (al := 5) (bl := 1) (ah := 5) (bh := 1) (slo := 56 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold bG; norm_num)
  linarith

lemma tail_pow3_num_bound : 2 * primeEnv 81 ≤ 6 / 100 := by
  have h81 : primeEnv (81 : ℝ) ≤ 30 / 1000 :=
    primeEnv_cert (n := 81) (al := 19) (bl := 3) (ah := 32) (bh := 5) (slo := 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold bG; norm_num)
  linarith

lemma mod6_partial_sum_bound (N : ℕ) :
    ∑ k ∈ Finset.range N, (primeEnv ((6 * (k + 5) + 1 : ℕ) : ℝ) + primeEnv ((6 * (k + 5) + 5 : ℕ) : ℝ)) ≤
      (1 / 3) * ∫ x in Set.Ioi (25 : ℝ), primeEnv x := by
  have hI_int := integral_primeEnv_Ioi_25.1
  have hstep : ∀ k : ℕ,
      primeEnv ((6 * (k + 5) + 1 : ℕ) : ℝ) + primeEnv ((6 * (k + 5) + 5 : ℕ) : ℝ) ≤
        (1 / 3) * ∫ x in (25 + 6 * (k : ℝ))..(25 + 6 * ((k + 1 : ℕ) : ℝ)), primeEnv x := by
    intro k
    set a : ℝ := 25 + 6 * (k : ℝ)
    set b : ℝ := 25 + 6 * ((k + 1 : ℕ) : ℝ)
    have hab : a ≤ b := by dsimp [a, b]; push_cast; linarith
    have hb_eq : b = ((6 * (k + 5) + 1 : ℕ) : ℝ) := by dsimp [b]; push_cast; ring
    have ha25 : 25 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hcont : ContinuousOn primeEnv (Set.Icc a b) := by
      unfold primeEnv
      refine (((continuousOn_const.div Real.continuous_sqrt.continuousOn
        fun x hx => (Real.sqrt_pos.mpr (by linarith [hx.1])).ne').add
        (continuousOn_const.mul ((Real.continuousOn_log.mono fun x hx =>
          (by linarith [hx.1] : (0 : ℝ) < x).ne').div
          Real.continuous_sqrt.continuousOn fun x hx => (Real.sqrt_pos.mpr (by linarith [hx.1])).ne'))).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
          ((Real.continuousOn_log.mono fun x hx => (by linarith [hx.1] : (0 : ℝ) < x).ne').pow 2))))
    have hint_ab : IntervalIntegrable primeEnv volume a b := hcont.intervalIntegrable_of_Icc hab
    have hle_b : ∀ x ∈ Set.Icc a b, primeEnv b ≤ primeEnv x := fun x hx =>
      primeEnv_antitoneOn (Set.mem_Ici.mpr (by linarith [hx.1])) (Set.mem_Ici.mpr (by linarith)) hx.2
    have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint_ab hle_b
    rw [intervalIntegral.integral_const, smul_eq_mul, show b - a = 6 by dsimp [a, b]; push_cast; ring] at hmono
    have h5_le_1 : primeEnv ((6 * (k + 5) + 5 : ℕ) : ℝ) ≤ primeEnv b := by
      rw [hb_eq]
      exact primeEnv_antitoneOn (Set.mem_Ici.mpr (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]))
        (Set.mem_Ici.mpr (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])) (by push_cast; linarith)
    rw [← hb_eq]
    linarith
  have hsum_le : ∑ k ∈ Finset.range N,
        (primeEnv ((6 * (k + 5) + 1 : ℕ) : ℝ) + primeEnv ((6 * (k + 5) + 5 : ℕ) : ℝ)) ≤
      (1 / 3) * ∑ k ∈ Finset.range N, ∫ x in (25 + 6 * (k : ℝ))..(25 + 6 * ((k + 1 : ℕ) : ℝ)), primeEnv x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hstep k
  have htele : ∑ k ∈ Finset.range N, ∫ x in (25 + 6 * (k : ℝ))..(25 + 6 * ((k + 1 : ℕ) : ℝ)), primeEnv x =
      ∫ x in (25 : ℝ)..(25 + 6 * (N : ℝ)), primeEnv x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := primeEnv) (a := fun k : ℕ => (25 : ℝ) + 6 * (k : ℝ)) (n := N)
      (fun k _ => by
        have hab : (25 : ℝ) + 6 * (k : ℝ) ≤ 25 + 6 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hcont : ContinuousOn primeEnv (Set.Icc (25 + 6 * (k : ℝ)) (25 + 6 * ((k + 1 : ℕ) : ℝ))) := by
          unfold primeEnv
          refine (((continuousOn_const.div Real.continuous_sqrt.continuousOn
            fun x hx => (Real.sqrt_pos.mpr (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k])).ne').add
            (continuousOn_const.mul ((Real.continuousOn_log.mono fun x hx =>
              (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k] : (0 : ℝ) < x).ne').div Real.continuous_sqrt.continuousOn
              fun x hx => (Real.sqrt_pos.mpr (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k])).ne'))).mul
            (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
              ((Real.continuousOn_log.mono fun x hx =>
                (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k] : (0 : ℝ) < x).ne').pow 2))))
        exact hcont.intervalIntegrable_of_Icc hab)
    simpa using h
  rw [htele] at hsum_le
  have hle_Ioi : ∫ x in (25 : ℝ)..(25 + 6 * (N : ℝ)), primeEnv x ≤ ∫ x in Set.Ioi (25 : ℝ), primeEnv x := by
    rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N])]
    exact MeasureTheory.setIntegral_mono_set hI_int
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx =>
        primeEnv_nonneg (by linarith [Set.mem_Ioi.mp hx])))
      (Eventually.of_forall fun x hx => hx.1)
  linarith

lemma primeTerm_partial_sum_bound (N : ℕ) :
    ∑ n ∈ Finset.range N, primeTerm n ≤ 961 / 100 := by
  have hpart : ∑ n ∈ Finset.range N, primeTerm n ≤
      (∑ n ∈ Finset.range 31, primeTerm n) +
      (∑ k ∈ Finset.range N, (primeEnv ((6 * (k + 5) + 1 : ℕ) : ℝ) + primeEnv ((6 * (k + 5) + 5 : ℕ) : ℝ))) +
      (∑ k ∈ Finset.range N, primeEnv ((32 * 2 ^ k : ℕ) : ℝ)) +
      (∑ k ∈ Finset.range N, primeEnv ((81 * 3 ^ k : ℕ) : ℝ)) := by
    let S0 := Finset.range 31
    let S1 := (Finset.range N).image (fun k => 6 * (k + 5) + 1)
    let S5 := (Finset.range N).image (fun k => 6 * (k + 5) + 5)
    let S2 := (Finset.range N).image (fun k => 32 * 2 ^ k)
    let S3 := (Finset.range N).image (fun k => 81 * 3 ^ k)
    have hcov : ∀ n ∈ Finset.range N, primeTerm n ≠ 0 → n ∈ S0 ∪ S1 ∪ S5 ∪ S2 ∪ S3 := by
      intro n hn hnz
      by_cases hlt : n < 31
      · simp only [Finset.mem_union, S0, Finset.mem_range]
        exact Or.inl (Or.inl (Or.inl (Or.inl hlt)))
      · have hge31 : 31 ≤ n := not_lt.mp hlt
        have hnN : n < N := Finset.mem_range.mp hn
        by_cases hm1 : n % 6 = 1
        · have hk : 6 * (n / 6 - 5 + 5) + 1 = n := by omega
          have hkN : n / 6 - 5 < N := by omega
          simp only [Finset.mem_union, S1, Finset.mem_image, Finset.mem_range]
          exact Or.inl (Or.inl (Or.inl (Or.inr ⟨n / 6 - 5, hkN, hk⟩)))
        · by_cases hm5 : n % 6 = 5
          · have hk : 6 * (n / 6 - 5 + 5) + 5 = n := by omega
            have hkN : n / 6 - 5 < N := by omega
            simp only [Finset.mem_union, S5, Finset.mem_image, Finset.mem_range]
            exact Or.inl (Or.inl (Or.inr ⟨n / 6 - 5, hkN, hk⟩))
          · by_cases hp2 : ∃ m : ℕ, n = 2 ^ m
            · obtain ⟨m, hm⟩ := hp2
              have hm5' : 5 ≤ m := by
                by_contra hlt5
                have : 2 ^ m ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
                omega
              have heq : 32 * 2 ^ (m - 5) = n := by
                rw [hm, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add, Nat.add_sub_cancel' hm5']
              have hkN : m - 5 < N := by
                have : m - 5 < 2 ^ m := by
                  have hlt_pow : m < 2 ^ m := Nat.lt_two_pow_self
                  omega
                omega
              simp only [Finset.mem_union, S2, Finset.mem_image, Finset.mem_range]
              exact Or.inl (Or.inr ⟨m - 5, hkN, heq⟩)
            · by_cases hp3 : ∃ m : ℕ, n = 3 ^ m
              · obtain ⟨m, hm⟩ := hp3
                have hm4 : 4 ≤ m := by
                  by_contra hlt4
                  have : 3 ^ m ≤ 3 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
                  omega
                have heq : 81 * 3 ^ (m - 4) = n := by
                  rw [hm, show (81 : ℕ) = 3 ^ 4 by norm_num, ← pow_add, Nat.add_sub_cancel' hm4]
                have hkN : m - 4 < N := by
                  have hlt_pow : m < 3 ^ m := lt_trans Nat.lt_two_pow_self
                    (Nat.pow_lt_pow_left (by norm_num) (by omega))
                  omega
                simp only [Finset.mem_union, S3, Finset.mem_image, Finset.mem_range]
                exact Or.inr ⟨m - 4, hkN, heq⟩
              · exfalso
                push Not at hp2 hp3
                exact hnz (primeTerm_eq_zero_of_mod6 (by omega) hm1 hm5 hp2 hp3)
    have hsub : ∑ n ∈ Finset.range N, primeTerm n ≤
        ∑ n ∈ S0 ∪ S1 ∪ S5 ∪ S2 ∪ S3, primeTerm n := by
      have h1 : ∑ n ∈ Finset.range N, primeTerm n =
          ∑ n ∈ (Finset.range N).filter (fun n => primeTerm n ≠ 0), primeTerm n := by
        rw [Finset.sum_filter_ne_zero]
      rw [h1]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n _ _ => primeTerm_nonneg n)
      rw [Finset.mem_filter] at hn
      exact hcov n hn.1 hn.2
    have hunion_le : ∀ A B : Finset ℕ,
        ∑ n ∈ A ∪ B, primeTerm n ≤ (∑ n ∈ A, primeTerm n) + (∑ n ∈ B, primeTerm n) := fun A B => by
      have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := primeTerm)
      have hnn : 0 ≤ ∑ n ∈ A ∩ B, primeTerm n := Finset.sum_nonneg fun _ _ => primeTerm_nonneg _
      linarith
    have hu : ∑ n ∈ S0 ∪ S1 ∪ S5 ∪ S2 ∪ S3, primeTerm n ≤
        (∑ n ∈ S0, primeTerm n) + (∑ n ∈ S1, primeTerm n) + (∑ n ∈ S5, primeTerm n) +
        (∑ n ∈ S2, primeTerm n) + (∑ n ∈ S3, primeTerm n) := by
      have hu1 := hunion_le (S0 ∪ S1 ∪ S5 ∪ S2) S3
      have hu2 := hunion_le (S0 ∪ S1 ∪ S5) S2
      have hu3 := hunion_le (S0 ∪ S1) S5
      have hu4 := hunion_le S0 S1
      linarith
    have hS1 : ∑ n ∈ S1, primeTerm n ≤ ∑ k ∈ Finset.range N, primeEnv ((6 * (k + 5) + 1 : ℕ) : ℝ) := by
      refine (Finset.sum_image_le_of_nonneg (fun _ _ => primeTerm_nonneg _)).trans ?_
      exact Finset.sum_le_sum fun k _ => primeTerm_le_primeEnv (by omega)
    have hS5 : ∑ n ∈ S5, primeTerm n ≤ ∑ k ∈ Finset.range N, primeEnv ((6 * (k + 5) + 5 : ℕ) : ℝ) := by
      refine (Finset.sum_image_le_of_nonneg (fun _ _ => primeTerm_nonneg _)).trans ?_
      exact Finset.sum_le_sum fun k _ => primeTerm_le_primeEnv (by omega)
    have hS2 : ∑ n ∈ S2, primeTerm n ≤ ∑ k ∈ Finset.range N, primeEnv ((32 * 2 ^ k : ℕ) : ℝ) := by
      refine (Finset.sum_image_le_of_nonneg (fun _ _ => primeTerm_nonneg _)).trans ?_
      exact Finset.sum_le_sum fun k _ => primeTerm_le_primeEnv (by
        have := Nat.one_le_pow k 2 (by norm_num); omega)
    have hS3 : ∑ n ∈ S3, primeTerm n ≤ ∑ k ∈ Finset.range N, primeEnv ((81 * 3 ^ k : ℕ) : ℝ) := by
      refine (Finset.sum_image_le_of_nonneg (fun _ _ => primeTerm_nonneg _)).trans ?_
      exact Finset.sum_le_sum fun k _ => primeTerm_le_primeEnv (by
        have := Nat.one_le_pow k 3 (by norm_num); omega)
    rw [Finset.sum_add_distrib]
    linarith
  have hhead := head_sum_bound
  have hmod6 := (mod6_partial_sum_bound N).trans
    ((mul_le_mul_of_nonneg_left integral_primeEnv_Ioi_25.2 (by norm_num)).trans tail_mod6_num_bound)
  have hpow2 : ∑ k ∈ Finset.range N, primeEnv ((32 * 2 ^ k : ℕ) : ℝ) ≤ 21 / 100 := by
    calc ∑ k ∈ Finset.range N, primeEnv ((32 * 2 ^ k : ℕ) : ℝ)
        ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * primeEnv 32 :=
          Finset.sum_le_sum fun k _ => primeEnv_pow2_tail k
      _ = (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k) * primeEnv 32 := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * primeEnv 32 := mul_le_mul_of_nonneg_right (sum_geom_half N) (primeEnv_nonneg (by norm_num))
      _ ≤ 21 / 100 := tail_pow2_num_bound
  have hpow3 : ∑ k ∈ Finset.range N, primeEnv ((81 * 3 ^ k : ℕ) : ℝ) ≤ 6 / 100 := by
    calc ∑ k ∈ Finset.range N, primeEnv ((81 * 3 ^ k : ℕ) : ℝ)
        ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * primeEnv 81 :=
          Finset.sum_le_sum fun k _ => primeEnv_pow3_tail k
      _ = (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k) * primeEnv 81 := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * primeEnv 81 := mul_le_mul_of_nonneg_right (sum_geom_half N) (primeEnv_nonneg (by norm_num))
      _ ≤ 6 / 100 := tail_pow3_num_bound
  linarith

lemma primeTerm_summable_and_bound :
    Summable primeTerm ∧ (2 / Real.pi) * (∑' n : ℕ, primeTerm n) ≤ 62 / 10 := by
  have hs : Summable primeTerm :=
    summable_of_sum_range_le primeTerm_nonneg primeTerm_partial_sum_bound
  have hts : ∑' n : ℕ, primeTerm n ≤ 961 / 100 :=
    Real.tsum_le_of_sum_range_le primeTerm_nonneg primeTerm_partial_sum_bound
  refine ⟨hs, ?_⟩
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have h2pi : 2 / Real.pi ≤ 2 / (3.1415 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
  have hnn : 0 ≤ ∑' n : ℕ, primeTerm n := tsum_nonneg primeTerm_nonneg
  calc (2 / Real.pi) * (∑' n : ℕ, primeTerm n)
      ≤ (2 / (3.1415 : ℝ)) * (961 / 100) := mul_le_mul h2pi hts hnn (by norm_num)
    _ ≤ 62 / 10 := by norm_num

end

end AlpogeSameConductorSymZeroCountAux
