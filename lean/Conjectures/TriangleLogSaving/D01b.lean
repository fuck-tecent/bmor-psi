import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Topology

theorem Conjectures.TriangleLogSaving.D01b : (∀ (φ : ℝ → ℝ),
  ContDiff ℝ ⊤ φ →
  (∀ x : ℝ, x < 1 ∨ 2 < x → φ x = 0) →
  (∀ x : ℝ, 0 ≤ φ x ∧ φ x ≤ 1) →
  ∃ C : ℝ, 0 < C ∧
    ∀ (Y t Nt : ℝ) (F : ℝ → ℝ),
      2 ≤ Y → 2 ≤ t → 0 ≤ Nt →
      (∀ u ∈ Set.Icc Y (Y ^ 2), |F u| ≤ Nt * Real.log (2 * t)) →
      (∀ u ∈ Set.Icc Y (Y ^ 2),
        DifferentiableAt ℝ F u ∧ |deriv F u| ≤ Nt * (Real.log (2 * t)) ^ 2 / u) →
      |(∑' n : ℕ,
          φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
            F ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) -
        (∫ u in Y..(Y ^ 2), φ (Real.log u / Real.log Y) * F u / u)|
        ≤ C * Nt * (Real.log (2 * t)) ^ 2 / Y) := by
  intro φ hφ supp rangeφ
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (hφ.continuous_deriv (by simp)).continuousOn
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let K := |b| / L / L + 1 + 1/L
  have kpos : 0 < K := by unfold K; positivity
  refine ⟨4*K, by positivity, ?_⟩
  intro Y t N F hY ht hN hf hd
  have yp : 0 < Y := by linarith
  have yl : L ≤ Real.log Y := Real.log_le_log (by norm_num) hY
  have yl' := hL.trans_le yl
  have tl : L ≤ Real.log (2*t) := Real.log_le_log (by norm_num) (by linarith)
  have tl' := hL.trans_le tl
  let M := N * Real.log (2*t)^2
  have mp : 0 ≤ M := by unfold M; positivity
  let z := fun u => Real.log u / Real.log Y
  let G := fun u => φ (z u) * F u / u
  have zlo (u : ℝ) (hu : 0 < u) (h : u < Y) : G u = 0 := by
    have hz : z u < 1 := (div_lt_one yl').mpr (Real.log_lt_log hu h)
    simp [G, supp _ (.inl hz)]
  have zhi (u : ℝ) (h : Y^2 < u) : G u = 0 := by
    have he := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Nat.cast_ofNat] at he
    have hz : 2 < z u := (lt_div_iff₀ yl').mpr he
    simp [G, supp _ (.inr hz)]
  have diff (u : ℝ) (hu : 0 < u) :
      DifferentiableAt ℝ G u ∧ |deriv G u| * u^2 ≤ K * M := by
    by_cases hi : u ∈ Set.Icc Y (Y^2)
    · have hz : z u ∈ Set.Icc 1 2 := by
        have he := Real.log_le_log hu hi.2
        rw [Real.log_pow, Nat.cast_ofNat] at he
        exact ⟨(one_le_div yl').mpr (Real.log_le_log yp hi.1), (div_le_iff₀ yl').mpr he⟩
      have hz' : HasDerivAt z (u⁻¹ / Real.log Y) u := (Real.hasDerivAt_log hu.ne').div_const _
      have hp := ((hφ.differentiable (by simp)) (z u)).hasDerivAt.comp u hz'
      have hv := (hp.mul (hd u hi).1.hasDerivAt).div (hasDerivAt_id' u) hu.ne'
      refine ⟨hv.differentiableAt, ?_⟩
      have eq : deriv G u * u^2 = deriv φ (z u) / Real.log Y * F u +
          φ (z u) * (deriv F u * u) - φ (z u) * F u := by
        have eq' : deriv G u = _ := hv.deriv
        rw [eq']
        simp only [Pi.mul_apply, Function.comp_apply]
        field_simp
        <;> ring
      have hh : |φ (z u)| ≤ 1 := by rw [abs_of_nonneg (rangeφ _).1]; exact (rangeφ _).2
      have h1 : |F u| ≤ M/L := by
        refine (hf u hi).trans ((le_div_iff₀ hL).mpr ?_)
        unfold M
        nlinarith only [mul_le_mul_of_nonneg_left tl (mul_nonneg hN tl'.le)]
      have h2 : |deriv F u * u| ≤ M := by
        rw [abs_mul, abs_of_pos hu]
        exact (le_div_iff₀ hu).mp (hd u hi).2
      have h3 : |deriv φ (z u) / Real.log Y| ≤ |b| / L := by
        rw [abs_div, abs_of_pos yl']
        exact div_le_div₀ (abs_nonneg _) ((show |deriv φ (z u)| ≤ b by simpa using hb _ hz).trans
          (le_abs_self _)) hL yl
      rw [← abs_of_nonneg (sq_nonneg u), ← abs_mul, eq]
      refine (abs_sub _ _).trans ?_
      refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
      rw [abs_mul, abs_mul (φ _), abs_mul (φ _)]
      exact (add_le_add (add_le_add (mul_le_mul h3 h1 (abs_nonneg _) (by positivity))
        (mul_le_mul hh h2 (abs_nonneg _) zero_le_one))
        (mul_le_mul hh h1 (abs_nonneg _) zero_le_one)).trans_eq (by unfold K; ring)
    · have he : G =ᶠ[𝓝 u] fun _ => (0:ℝ) := by
        by_cases hl : u < Y
        · filter_upwards [lt_mem_nhds hu, gt_mem_nhds hl] with x hx hx'
          exact zlo x hx hx'
        have hh : Y^2 < u := lt_of_not_ge fun h => hi ⟨le_of_not_gt hl,h⟩
        filter_upwards [lt_mem_nhds hh] with x hx
        exact zhi x hx
      have hv := (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq he
      exact ⟨hv.differentiableAt, by rw [hv.deriv, abs_zero, zero_mul]; exact mul_nonneg kpos.le mp⟩
  have cont (a d : ℝ) (ha : 0 < a) : ContinuousOn G (Set.Icc a d) :=
    fun u hu => (diff u (ha.trans_le hu.1)).1.continuousAt.continuousWithinAt
  have integ (a d : ℝ) (ha : 0 < a) (had : a ≤ d) :
      IntervalIntegrable G MeasureTheory.volume a d :=
    (cont a d ha).intervalIntegrable_of_Icc had
  let a := fun n : ℕ => ((n+1 : ℕ) : ℝ)
  have ap (n : ℕ) : 0 < a n := by unfold a; positivity
  have a1 (n : ℕ) : 1 ≤ a n := by unfold a; push_cast; simp
  have succ (n : ℕ) : a (n+1) = a n + 1 := by unfold a; push_cast; ring
  have am (n : ℕ) : a n ≤ a (n+1) := by rw [succ]; linarith
  let V := fun n : ℕ => -(2*K*M) / a n
  have cell (n : ℕ) : |G (a n) - ∫ x in a n..a (n+1), G x| ≤ V (n+1) - V n := by
    have ha := ap n
    have eq : (∫ x in a n..a (n+1), G (a n) - G x) =
        G (a n) - ∫ x in a n..a (n+1), G x := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (integ _ _ ha (am n)),
        intervalIntegral.integral_const, succ, smul_eq_mul]
      ring
    rw [← eq, ← Real.norm_eq_abs]
    have localBound (x : ℝ) (hx : x ∈ Set.uIoc (a n) (a (n+1))) :
        ‖G (a n) - G x‖ ≤ K*M / (a n)^2 := by
      rw [Set.uIoc_of_le (am n)] at hx
      obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope G hx.1 (cont _ _ ha)
        (fun u hu => (diff u (ha.trans hu.1)).1.differentiableWithinAt)
      have hd' := (diff c (ha.trans hc.1)).2
      have hle : |deriv G c| ≤ K*M/(a n)^2 := by
        apply (le_div_iff₀ (by positivity : 0 < (a n)^2)).mpr
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hc.1.le 2) (abs_nonneg _)).trans hd'
      rw [Real.norm_eq_abs, abs_sub_comm, ← (eq_div_iff (sub_pos.mpr hx.1).ne').mp he, abs_mul,
        abs_of_pos (sub_pos.mpr hx.1)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [hx.2, succ n] : x-a n ≤ 1)).trans hle
    refine (intervalIntegral.norm_integral_le_of_norm_le_const localBound).trans ?_
    unfold V
    rw [succ, add_sub_cancel_left, abs_one, mul_one]
    field_simp
    nlinarith only [mul_nonneg mp (sub_nonneg.mpr (a1 n))]
  let p := ⌊Y/2⌋₊
  let q := ⌈Y^2⌉₊
  have hp : (p : ℝ) ≤ Y/2 := Nat.floor_le (by positivity)
  have hpa : Y/2 < a p := by simpa [a, p] using Nat.lt_floor_add_one (Y/2)
  have hpy : a p ≤ Y := by simp only [a, Nat.cast_add, Nat.cast_one]; linarith
  have hq : Y^2 ≤ (q : ℝ) := Nat.le_ceil _
  have hyq : Y^2 ≤ a q := by simp only [a, Nat.cast_add, Nat.cast_one]; linarith
  have yy : Y ≤ Y^2 := by nlinarith
  have hpq : p ≤ q := by exact_mod_cast (show (p : ℝ) ≤ q by linarith)
  have tail : (∑' n : ℕ, G (a n)) = ∑ n ∈ Finset.Ico p q, G (a n) := by
    apply tsum_eq_sum
    intro n hn
    by_cases h : n < p
    · have h' : a n ≤ p := by unfold a; exact_mod_cast h
      exact zlo _ (ap _) (by linarith)
    · have h' : q ≤ n := le_of_not_gt (fun hq' => hn (Finset.mem_Ico.mpr ⟨le_of_not_gt h, hq'⟩))
      have h'' : (q : ℝ) < a n := by unfold a; exact_mod_cast Nat.lt_succ_of_le h'
      exact zhi _ (hq.trans_lt h'')
  have lower : (∫ x in a p..Y, G x) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => (0:ℝ)) hpy
      (fun x hx => zlo x ((ap _).trans hx.1) hx.2)]
    simp
  have upper : (∫ x in Y^2..a q, G x) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => (0:ℝ)) hyq
      (fun x hx => zhi x hx.1)]
    simp
  have ieq : (∫ u in Y..Y^2, G u) = ∑ n ∈ Finset.Ico p q, ∫ u in a n..a (n+1), G u := by
    rw [intervalIntegral.sum_integral_adjacent_intervals_Ico hpq (a := a)
        (fun n _ => integ _ _ (ap n) (am n)),
      ← intervalIntegral.integral_add_adjacent_intervals (integ _ _ (ap p) hpy)
        (integ _ _ yp (yy.trans hyq)),
      ← intervalIntegral.integral_add_adjacent_intervals (integ _ _ yp yy)
        (integ _ _ (by positivity) hyq), lower, upper, zero_add, add_zero]
  change |(∑' n : ℕ, G (a n)) - (∫ u in Y..Y^2, G u)| ≤ _
  rw [tail, ieq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => cell i)).trans ?_)
  rw [Finset.sum_Ico_sub V hpq]
  have vq : V q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity)) (ap _).le
  refine (sub_le_sub vq (le_refl (V p))).trans ?_
  unfold V
  rw [zero_sub, neg_div, neg_neg]
  have hp' := ap p
  change 2*K*M/a p ≤ 4*K*N*Real.log (2*t)^2/Y
  rw [show 4*K*N*Real.log (2*t)^2/Y = 2*K*M/(Y/2) by unfold M; ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpa.le
