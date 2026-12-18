import Mathlib

open Filter MeasureTheory

namespace TriangleD01bWindow

private theorem cell_integrable {g : ℝ → ℝ}
    (h : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ g x)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable g volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact fun x hx => (h x (ha.trans_le hx.1)).continuousAt.continuousWithinAt

private theorem cell_error {g : ℝ → ℝ} {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ g x)
    (hb : ∀ x : ℝ, 0 < x → |deriv g x| ≤ D / x^2)
    (a : ℝ) (ha : 1 ≤ a) :
    |g a - ∫ x in a..a+1, g x| ≤ - (2*D/(a+1)) - -(2*D/a) := by
  have h0 : 0 < a := by linarith
  have h1 : a ≤ a+1 := by linarith
  have hi := cell_integrable h h0 h1
  have hdiff : ∀ x ∈ Set.Icc a (a+1), DifferentiableAt ℝ g x :=
    fun x hx => h x (h0.trans_le hx.1)
  have hb' : ∀ x ∈ Set.Icc a (a+1), ‖deriv g x‖ ≤ D / a^2 := by
    intro x hx
    rw [Real.norm_eq_abs]
    refine (hb x (h0.trans_le hx.1)).trans ?_
    exact div_le_div_of_nonneg_left hd (by positivity) (pow_le_pow_left₀ h0.le hx.1 2)
  have he : ‖∫ x in a..a+1, g a - g x‖ ≤ D / a^2 * |(a+1)-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le h1] at hx
    have hxx : x ∈ Set.Icc a (a+1) := ⟨hx.1.le,hx.2⟩
    rw [norm_sub_rev]
    apply ((convex_Icc a (a+1)).norm_image_sub_le_of_norm_deriv_le hdiff hb'
      (Set.left_mem_Icc.mpr h1) hxx).trans
    have hh : ‖x-a‖ ≤ (1 : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
      linarith [hx.2]
    exact mul_le_of_le_one_right (by positivity) hh
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, add_sub_cancel_left, one_smul, Real.norm_eq_abs,
    abs_one, mul_one] at he
  refine he.trans ?_
  have hap : 0 < a + 1 := by linarith
  field_simp
  nlinarith [mul_nonneg hd (sub_nonneg.mpr ha)]

private theorem discretize {g : ℝ → ℝ} {D Y : ℝ}
    (hd : 0 ≤ D) (hY : 2 ≤ Y)
    (h : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ g x)
    (hb : ∀ x : ℝ, 0 < x → |deriv g x| ≤ D / x^2)
    (hz : ∀ x : ℝ, 0 < x → (x < Y ∨ Y^2 < x) → g x = 0) :
    |(∑' n : ℕ, g ((n+1:ℕ):ℝ)) - (∫ x in Y..Y^2, g x)| ≤ 4*D/Y := by
  let m := ⌊Y⌋₊
  let M := ⌊Y^2⌋₊ + 1
  have hy : 0 < Y := by linarith
  have hyy : Y ≤ Y^2 := by nlinarith
  have hm : 2 ≤ m := Nat.le_floor (by norm_num; exact hY)
  have hmp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hml : (m:ℝ) ≤ Y := Nat.floor_le hy.le
  have hmu : Y < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hMu : Y^2 < (M:ℝ) := by
    dsimp [M]
    push_cast
    exact Nat.lt_floor_add_one _
  have hmn : m ≤ M := by exact_mod_cast hml.trans (hyy.trans hMu.le)
  have hsum : (∑' n : ℕ, g ((n+1:ℕ):ℝ)) = ∑ n ∈ Finset.Ico m M, g n := by
    rw [tsum_eq_sum (s := Finset.Ico (m-1) (M-1))]
    · convert Finset.sum_Ico_add' (fun n : ℕ => g n) (m-1) (M-1) 1 using 2
      congr 1
      omega
    · intro i hi
      apply hz _ (by positivity)
      rw [Finset.mem_Ico] at hi
      by_cases hil : i < m-1
      · left
        exact lt_of_lt_of_le (by exact_mod_cast (show i+1 < m by omega)) hml
      · right
        exact hMu.trans_le (by exact_mod_cast (show M ≤ i+1 by omega))
  have il := cell_integrable h hmp hml
  have ic := cell_integrable h hy hyy
  have ir := cell_integrable h (by positivity : 0 < Y^2) hMu.le
  have hl : (∫ x in (m:ℝ)..Y, g x) = 0 := by
    rw [intervalIntegral.integral_of_le hml, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
      hz x (hmp.trans hx.1) (Or.inl hx.2)
  have hr : (∫ x in Y^2..(M:ℝ), g x) = 0 := by
    rw [intervalIntegral.integral_of_le hMu.le]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
      hz x (lt_trans (by positivity) hx.1) (Or.inr hx.1)
  have heq : (∫ x in (m:ℝ)..(M:ℝ), g x) = ∫ x in Y..Y^2, g x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (il.trans ic) ir,
      ← intervalIntegral.integral_add_adjacent_intervals il ic, hl, hr, zero_add, add_zero]
  have hpart := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a := fun n : ℕ => (n:ℝ)) (f:=g) (μ:=volume) hmn (fun i hi =>
        cell_integrable h (hmp.trans_le (by exact_mod_cast hi.1)) (by simp))
  rw [hsum, ← heq, ← hpart, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let G := fun n : ℕ => -(2*D/(n:ℝ))
  calc
    _ ≤ ∑ i ∈ Finset.Ico m M, (G (i+1)-G i) := by
      apply Finset.sum_le_sum
      intro i hi
      have h1 : 1 ≤ (i:ℝ) := by
        exact_mod_cast (show 1 ≤ i from le_trans (by omega : 1 ≤ m) (Finset.mem_Ico.mp hi).1)
      simpa only [G, Nat.cast_add, Nat.cast_one] using cell_error hd h hb (i:ℝ) h1
    _ = G M - G m := Finset.sum_Ico_sub G hmn
    _ ≤ 2*D/m := by
      dsimp [G]
      linarith [show 0 ≤ 2*D/(M:ℝ) by positivity]
    _ ≤ 4*D/Y := by
      rw [div_le_div_iff₀ hmp hy]
      nlinarith [mul_nonneg hd (show 0 ≤ 2*(m:ℝ)-Y by linarith [show (2:ℝ) ≤ m by exact_mod_cast hm])]

end TriangleD01bWindow

theorem Conjectures.TriangleLogSaving.D01bV2 : (∀ (φ : ℝ → ℝ),
  (∀ order : ℕ, ContDiff ℝ order φ) →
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
  intro φ hφ hsup hb
  have hc : Continuous (deriv φ) := (hφ 1).continuous_deriv (by simp)
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Set.Icc (1:ℝ) 2)).exists_bound_of_continuousOn
    hc.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 (by norm_num))
  refine ⟨4 * (2*B+2), by positivity, ?_⟩
  intro Y t Nt F hY ht hn hF hder
  let L := Real.log Y
  let H := Real.log (2*t)
  let g := fun x : ℝ => φ (Real.log x / L) * F x / x
  have hYp : 0 < Y := by linarith
  have hL : 1/2 ≤ L := by
    dsimp [L]
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0:ℝ)<2) hY]
  have hLp : 0 < L := by linarith
  have hH : 1 ≤ H := by
    have h0 := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (show (2:ℝ)^2 ≤ 2*t by linarith)
    rw [Real.log_pow] at h0
    norm_num at h0
    dsimp [H]
    linarith [Real.log_two_gt_d9]
  have hz : ∀ x : ℝ, 0 < x → (x < Y ∨ Y^2 < x) → g x = 0 := by
    intro x hx hu
    have hh : Real.log x/L < 1 ∨ 2 < Real.log x/L := by
      rcases hu with hu|hu
      · left
        rw [div_lt_iff₀ hLp,one_mul]
        exact Real.log_lt_log hx hu
      · right
        rw [lt_div_iff₀ hLp]
        have h0 := Real.log_lt_log (by positivity : 0 < Y^2) hu
        rw [Real.log_pow] at h0
        norm_num at h0
        exact h0
    dsimp [g]
    rw [hsup _ hh, zero_mul, zero_div]
  let D := (2*B+2)*Nt*H^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hg : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ g x ∧ |deriv g x| ≤ D/x^2 := by
    intro x hx
    by_cases xin : x ∈ Set.Icc Y (Y^2)
    · let z := Real.log x/L
      have hz' : z ∈ Set.Icc (1:ℝ) 2 := by
        constructor
        · dsimp [z]
          rw [le_div_iff₀ hLp,one_mul]
          exact Real.log_le_log hYp xin.1
        · dsimp [z]
          rw [div_le_iff₀ hLp]
          have ht' := Real.log_le_log hx xin.2
          rw [Real.log_pow] at ht'
          norm_num at ht'
          exact ht'
      have hp : |φ z| ≤ 1 := by rw [abs_of_nonneg (hb z).1]; exact (hb z).2
      have hφd := ((hφ 1).differentiable (by simp) z).hasDerivAt
      have hzd : HasDerivAt (fun u : ℝ => Real.log u/L) (x⁻¹/L) x :=
        (Real.hasDerivAt_log hx.ne').div_const L
      have hcomp : HasDerivAt (fun u : ℝ => φ (Real.log u / L))
          (deriv φ z * (x⁻¹/L)) x := hφd.comp x hzd
      have hff := (hder x xin).1.hasDerivAt
      have hh : HasDerivAt g
          (((deriv φ z * (x⁻¹/L) * F x + φ z * deriv F x) * x - φ z * F x * 1) / x^2) x :=
        (hcomp.mul hff).div (hasDerivAt_id' x) hx.ne'
      refine ⟨hh.differentiableAt, ?_⟩
      have he : deriv g x * x^2 =
          (deriv φ z / L) * F x + φ z * (deriv F x*x) - φ z * F x := by
        rw [hh.deriv]
        field_simp
      have hp' : |deriv φ z / L| ≤ 2*B := by
        rw [abs_div,abs_of_pos hLp, div_le_iff₀ hLp]
        have h00 := hB z hz'
        rw [Real.norm_eq_abs] at h00
        nlinarith
      have hf0 : |F x| ≤ Nt*H^2 :=
        (hF x xin).trans (mul_le_mul_of_nonneg_left (show H ≤ H^2 by nlinarith) hn)
      have hf1 : |deriv F x*x| ≤ Nt*H^2 := by
        rw [abs_mul, abs_of_pos hx]
        exact (le_div_iff₀ hx).mp (hder x xin).2
      rw [le_div_iff₀ (by positivity : 0 < x^2), ← abs_of_nonneg (sq_nonneg x), ← abs_mul, he]
      refine (abs_sub _ _).trans ?_
      refine (add_le_add (abs_add_le _ _) (le_refl _)).trans ?_
      rw [abs_mul (deriv φ z/L), abs_mul (φ z), abs_mul (φ z)]
      have h₁ := mul_le_mul hp' hf0 (abs_nonneg _) (by positivity : 0 ≤ 2*B)
      have h₂ := mul_le_mul hp hf1 (abs_nonneg _) (by norm_num)
      have h₃ := mul_le_mul hp hf0 (abs_nonneg _) (by norm_num)
      calc
        _ ≤ 2*B*(Nt*H^2) + 1*(Nt*H^2) + 1*(Nt*H^2) := add_le_add (add_le_add h₁ h₂) h₃
        _ = D := by dsimp [D]; ring
    · have hloc : g =ᶠ[nhds x] (fun _ => (0:ℝ)) := by
        filter_upwards [Ioi_mem_nhds hx, (show IsClosed (Set.Icc Y (Y^2)) from isClosed_Icc).isOpen_compl.mem_nhds (show x ∈ (Set.Icc Y (Y^2))ᶜ from xin)] with y hy hyo
        apply hz y hy
        rcases lt_or_ge y Y with hl|hl
        · exact Or.inl hl
        · exact Or.inr (lt_of_not_ge (fun he => hyo ⟨hl,he⟩))
      have hh : HasDerivAt g 0 x := (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hloc
      exact ⟨hh.differentiableAt, by rw [hh.deriv,abs_zero]; positivity⟩
  have he := TriangleD01bWindow.discretize hD hY (fun x hx => (hg x hx).1)
    (fun x hx => (hg x hx).2) hz
  have hd : 4*D/Y = 4*(2*B+2)*Nt*H^2/Y := by dsimp [D]; ring
  rw [hd] at he
  exact he

