import Mathlib

open scoped ComplexConjugate
open MeasureTheory intervalIntegral Finset

private noncomputable def ee (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private def coeffSupport (d H : ℕ) (a : ℤ →₀ ℂ) : Finset ℤ :=
  a.support.biUnion fun n => (range H).image fun j : ℕ => n + (d : ℤ) * (j : ℤ)

private def stepCoeff (d H : ℕ) (a : ℤ →₀ ℂ) (m : ℤ) : ℂ :=
  ∑ j ∈ range H, a (m - (d : ℤ) * (j : ℤ))

private lemma ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  simp only [ee]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ee_zero : ee 0 = 1 := by
  simp [ee]

private lemma ee_conj (t : ℝ) : conj (ee t) = ee (-t) := by
  simp only [ee]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma continuous_ee : Continuous ee := by
  unfold ee
  fun_prop

private lemma mem_coeffSupport {d H : ℕ} {a : ℤ →₀ ℂ} {n : ℤ} {j : ℕ}
    (hn : n ∈ a.support) (hj : j ∈ range H) :
    n + (d : ℤ) * (j : ℤ) ∈ coeffSupport d H a :=
  mem_biUnion.mpr ⟨n, hn, mem_image.mpr ⟨j, hj, rfl⟩⟩

private lemma finsupp_eq_sum_ite (a : ℤ →₀ ℂ) (k : ℤ) :
    a k = ∑ n ∈ a.support, if n = k then a n else 0 := by
  by_cases hk : k ∈ a.support
  · rw [sum_eq_single k]
    · simp
    · intro n _hn hne
      simp [hne]
    · intro h
      exact (h hk).elim
  · rw [Finsupp.notMem_support_iff.mp hk]
    symm
    apply sum_eq_zero
    intro n hn
    have hne : n ≠ k := by
      intro h
      exact hk (h ▸ hn)
    simp [hne]

private lemma stepCoeff_eq_ite (d H : ℕ) (a : ℤ →₀ ℂ) (m : ℤ) :
    stepCoeff d H a m =
      ∑ n ∈ a.support, ∑ j ∈ range H,
        if n + (d : ℤ) * (j : ℤ) = m then a n else 0 := by
  simp only [stepCoeff]
  calc
    ∑ j ∈ range H, a (m - (d : ℤ) * (j : ℤ))
        = ∑ j ∈ range H, ∑ n ∈ a.support,
            if n = m - (d : ℤ) * (j : ℤ) then a n else 0 := by
          refine sum_congr rfl fun j _ => ?_
          exact finsupp_eq_sum_ite a _
    _ = ∑ n ∈ a.support, ∑ j ∈ range H,
            if n = m - (d : ℤ) * (j : ℤ) then a n else 0 := sum_comm
    _ = ∑ n ∈ a.support, ∑ j ∈ range H,
            if n + (d : ℤ) * (j : ℤ) = m then a n else 0 := by
          refine sum_congr rfl fun n _ => sum_congr rfl fun j _ => ?_
          have hiff : n = m - (d : ℤ) * (j : ℤ) ↔ n + (d : ℤ) * (j : ℤ) = m := by
            constructor <;> intro h <;> linarith
          simp [hiff]

private lemma stepCoeff_eq_zero_of_notMem (d H : ℕ) (a : ℤ →₀ ℂ) {m : ℤ}
    (hm : m ∉ coeffSupport d H a) : stepCoeff d H a m = 0 := by
  rw [stepCoeff_eq_ite]
  apply sum_eq_zero
  intro n hn
  apply sum_eq_zero
  intro j hj
  have hne : n + (d : ℤ) * (j : ℤ) ≠ m := by
    intro h
    exact hm (h ▸ mem_coeffSupport hn hj)
  simp [hne]

private lemma sum_indicator_char (S : Finset ℤ) (k : ℤ) (hk : k ∈ S) (c : ℂ) (α : ℝ) :
    ∑ m ∈ S, (if k = m then c else 0) * ee ((m : ℝ) * α) =
      c * ee ((k : ℝ) * α) := by
  rw [sum_eq_single k]
  · simp
  · intro m _hm hne
    have : ¬ k = m := fun h => hne h.symm
    simp [this]
  · intro h
    exact (h hk).elim

private lemma product_eq_trig (d H : ℕ) (a : ℤ →₀ ℂ) (α : ℝ) :
    (∑ n ∈ a.support, a n * ee ((n : ℝ) * α)) *
        ∑ j ∈ range H, ee ((d : ℝ) * (j : ℝ) * α) =
      ∑ m ∈ coeffSupport d H a, stepCoeff d H a m * ee ((m : ℝ) * α) := by
  rw [sum_mul_sum]
  have hexp :
      ∑ n ∈ a.support, ∑ j ∈ range H,
          a n * ee ((n : ℝ) * α) * ee ((d : ℝ) * (j : ℝ) * α) =
        ∑ n ∈ a.support, ∑ j ∈ range H,
          a n * ee (((n : ℝ) + (d : ℝ) * (j : ℝ)) * α) := by
    refine sum_congr rfl fun n _ => sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← ee_add]
    refine congrArg (fun z => a n * z) ?_
    refine congrArg ee ?_
    ring
  rw [hexp]
  have hsingle :
      ∑ n ∈ a.support, ∑ j ∈ range H,
          a n * ee (((n : ℝ) + (d : ℝ) * (j : ℝ)) * α) =
        ∑ n ∈ a.support, ∑ j ∈ range H, ∑ m ∈ coeffSupport d H a,
          (if n + (d : ℤ) * (j : ℤ) = m then a n else 0) * ee ((m : ℝ) * α) := by
    refine sum_congr rfl fun n hn => sum_congr rfl fun j hj => ?_
    have hk : n + (d : ℤ) * (j : ℤ) ∈ coeffSupport d H a := mem_coeffSupport hn hj
    have hcast :
        ((n + (d : ℤ) * (j : ℤ) : ℤ) : ℝ) = (n : ℝ) + (d : ℝ) * (j : ℝ) := by
      push_cast
      ring
    have hsum := sum_indicator_char (coeffSupport d H a)
      (n + (d : ℤ) * (j : ℤ)) hk (a n) α
    rw [hcast.symm, ← hsum]
  rw [hsingle]
  have hswap :
      ∑ n ∈ a.support, ∑ j ∈ range H, ∑ m ∈ coeffSupport d H a,
          (if n + (d : ℤ) * (j : ℤ) = m then a n else 0) * ee ((m : ℝ) * α) =
        ∑ m ∈ coeffSupport d H a, ∑ n ∈ a.support, ∑ j ∈ range H,
          (if n + (d : ℤ) * (j : ℤ) = m then a n else 0) * ee ((m : ℝ) * α) := by
    calc
      ∑ n ∈ a.support, ∑ j ∈ range H, ∑ m ∈ coeffSupport d H a,
          (if n + (d : ℤ) * (j : ℤ) = m then a n else 0) * ee ((m : ℝ) * α)
          = ∑ n ∈ a.support, ∑ m ∈ coeffSupport d H a, ∑ j ∈ range H,
              (if n + (d : ℤ) * (j : ℤ) = m then a n else 0) * ee ((m : ℝ) * α) := by
            refine sum_congr rfl fun n _ => ?_
            exact sum_comm
      _ = ∑ m ∈ coeffSupport d H a, ∑ n ∈ a.support, ∑ j ∈ range H,
              (if n + (d : ℤ) * (j : ℤ) = m then a n else 0) * ee ((m : ℝ) * α) :=
            sum_comm
  rw [hswap]
  refine sum_congr rfl fun m _ => ?_
  have hfactor :
      ∑ n ∈ a.support, ∑ j ∈ range H,
          (if n + (d : ℤ) * (j : ℤ) = m then a n else 0) * ee ((m : ℝ) * α) =
        (∑ n ∈ a.support, ∑ j ∈ range H,
          if n + (d : ℤ) * (j : ℤ) = m then a n else 0) * ee ((m : ℝ) * α) := by
    rw [sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_mul]
  rw [hfactor, ← stepCoeff_eq_ite]

private lemma ee_int (k : ℤ) : ee (k : ℝ) = 1 := by
  simp only [ee]
  refine Complex.exp_eq_one_iff.mpr ⟨k, ?_⟩
  push_cast
  ring

private lemma ee_int_mul (k : ℤ) (α : ℝ) :
    ee ((k : ℝ) * α) = Complex.exp ((((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) * α) := by
  simp only [ee]
  congr 1
  push_cast
  ring

private lemma integral_ee_int (k : ℤ) :
    ∫ α in (0 : ℝ)..1, ee ((k : ℝ) * α) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [ee_zero]
  · rw [ite_eq_right hk]
    have hc : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
      have h2 : (2 : ℝ) ≠ 0 := by norm_num
      have : (2 * Real.pi * (k : ℝ) : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero h2 hpi) hk'
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr this) Complex.I_ne_zero
    simp_rw [ee_int_mul]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) * (1 : ℝ)) = 1 := by
      have := ee_int k
      simp only [ee] at this
      convert this using 2
      push_cast
      ring
    have h0 : Complex.exp ((((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) * (0 : ℝ)) = 1 := by
      simp
    rw [h1, h0, sub_self, zero_div]

private lemma continuous_ee_mul (k : ℤ) : Continuous fun α : ℝ => ee ((k : ℝ) * α) :=
  continuous_ee.comp (continuous_const.mul continuous_id)

private lemma continuous_trig (d H : ℕ) (a : ℤ →₀ ℂ) :
    Continuous fun α : ℝ =>
      ∑ m ∈ coeffSupport d H a, stepCoeff d H a m * ee ((m : ℝ) * α) := by
  refine continuous_finsetSum _ fun m _ => ?_
  exact continuous_const.mul (continuous_ee_mul m)

private lemma norm_sq_eq_mul_conj (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [RCLike.mul_conj]
  simp

private lemma conj_trig (S : Finset ℤ) (c : ℤ → ℂ) (α : ℝ) :
    conj (∑ m ∈ S, c m * ee ((m : ℝ) * α)) =
      ∑ m ∈ S, conj (c m) * ee (-((m : ℝ) * α)) := by
  rw [map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [map_mul, ee_conj]

private lemma trig_mul_conj (S : Finset ℤ) (c : ℤ → ℂ) (α : ℝ) :
    (∑ m ∈ S, c m * ee ((m : ℝ) * α)) * conj (∑ n ∈ S, c n * ee ((n : ℝ) * α)) =
      ∑ m ∈ S, ∑ n ∈ S, c m * conj (c n) * ee (((m - n : ℤ) : ℝ) * α) := by
  rw [conj_trig, sum_mul_sum]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  have hchar :
      ee ((m : ℝ) * α) * ee (-((n : ℝ) * α)) = ee (((m - n : ℤ) : ℝ) * α) := by
    rw [← ee_add]
    congr 1
    push_cast
    ring
  calc
    c m * ee ((m : ℝ) * α) * (conj (c n) * ee (-((n : ℝ) * α)))
        = c m * conj (c n) * (ee ((m : ℝ) * α) * ee (-((n : ℝ) * α))) := by ring
    _ = c m * conj (c n) * ee (((m - n : ℤ) : ℝ) * α) := by rw [hchar]

private lemma intervalIntegrable_ee_mul (k : ℤ) (z : ℂ) :
    IntervalIntegrable (fun α : ℝ => z * ee ((k : ℝ) * α)) volume 0 1 :=
  (continuous_const.mul (continuous_ee_mul k)).intervalIntegrable (μ := volume) 0 1

private lemma integral_trig_sq (S : Finset ℤ) (c : ℤ → ℂ) :
    ∫ α in (0 : ℝ)..1, ‖∑ m ∈ S, c m * ee ((m : ℝ) * α)‖ ^ 2 =
      ∑ m ∈ S, ‖c m‖ ^ 2 := by
  have hcont : Continuous fun α : ℝ => ∑ m ∈ S, c m * ee ((m : ℝ) * α) := by
    refine continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_ee_mul m)
  have hL :
      ((∫ α in (0 : ℝ)..1, ‖∑ m ∈ S, c m * ee ((m : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) =
        ∫ α in (0 : ℝ)..1,
          (∑ m ∈ S, c m * ee ((m : ℝ) * α)) *
            conj (∑ n ∈ S, c n * ee ((n : ℝ) * α)) := by
    rw [← integral_ofReal]
    refine integral_congr fun α _ => ?_
    exact norm_sq_eq_mul_conj _
  have hR :
      ∫ α in (0 : ℝ)..1,
          (∑ m ∈ S, c m * ee ((m : ℝ) * α)) *
            conj (∑ n ∈ S, c n * ee ((n : ℝ) * α)) =
        ∑ m ∈ S, ∑ n ∈ S, c m * conj (c n) *
          ∫ α in (0 : ℝ)..1, ee (((m - n : ℤ) : ℝ) * α) := by
    simp_rw [trig_mul_conj]
    rw [intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine sum_congr rfl fun n _ => ?_
        rw [intervalIntegral.integral_const_mul]
      · intro n _hn
        exact intervalIntegrable_ee_mul (m - n) (c m * conj (c n))
    · intro m _hm
      refine (continuous_finsetSum _ fun n _ => ?_).intervalIntegrable (μ := volume) 0 1
      exact continuous_const.mul (continuous_ee_mul (m - n))
  have hdiag :
      ∑ m ∈ S, ∑ n ∈ S, c m * conj (c n) *
          ∫ α in (0 : ℝ)..1, ee (((m - n : ℤ) : ℝ) * α) =
        ∑ m ∈ S, c m * conj (c m) := by
    refine sum_congr rfl fun m hm => ?_
    have hinner :
        ∑ n ∈ S, c m * conj (c n) * ∫ α in (0 : ℝ)..1, ee (((m - n : ℤ) : ℝ) * α) =
          ∑ n ∈ S, if m = n then c m * conj (c n) else 0 := by
      refine sum_congr rfl fun n _ => ?_
      rw [integral_ee_int]
      by_cases hmn : m = n
      · subst hmn
        simp
      · have hne : m - n ≠ 0 := sub_ne_zero.mpr hmn
        simp [hne, hmn]
    rw [hinner, sum_ite_eq, ite_eq_left hm]
  have hsum :
      ∑ m ∈ S, c m * conj (c m) = ∑ m ∈ S, ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
    refine sum_congr rfl fun m _ => ?_
    exact (norm_sq_eq_mul_conj (c m)).symm
  have hcast :
      ((∑ m ∈ S, ‖c m‖ ^ 2 : ℝ) : ℂ) = ∑ m ∈ S, ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
    exact map_sum Complex.ofRealHom _ _
  apply Complex.ofReal_injective
  rw [hL, hR, hdiag, hsum, ← hcast]

private lemma stepSum_eq_stepCoeff (d H : ℕ) (hH : 1 ≤ H) (a : ℤ →₀ ℂ) (s : ℤ) :
    ∑ j ∈ range H, a (s + (d : ℤ) * (j : ℤ)) =
      stepCoeff d H a (s + (d : ℤ) * ((H : ℤ) - 1)) := by
  simp only [stepCoeff]
  have href :=
    (sum_range_reflect (fun j : ℕ => a (s + (d : ℤ) * (j : ℤ))) H).symm
  rw [href]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ H - 1 := Nat.le_pred_of_lt (mem_range.mp hj)
  have hcast :
      ((H - 1 - j : ℕ) : ℤ) = (H : ℤ) - 1 - (j : ℤ) := by
    rw [Nat.cast_sub hj', Nat.cast_sub hH]
    simp
  congr 1
  rw [hcast]
  ring

private lemma tsum_step_eq (d H : ℕ) (a : ℤ →₀ ℂ) :
    ∑' s : ℤ, ‖∑ j ∈ range H, a (s + (d : ℤ) * (j : ℤ))‖ ^ 2 =
      ∑ m ∈ coeffSupport d H a, ‖stepCoeff d H a m‖ ^ 2 := by
  by_cases hH : H = 0
  · subst hH
    have hL : ∑' s : ℤ, ‖∑ j ∈ range (0 : ℕ), a (s + (d : ℤ) * (j : ℤ))‖ ^ 2 = 0 := by
      simp
    have hR : ∑ m ∈ coeffSupport d 0 a, ‖stepCoeff d 0 a m‖ ^ 2 = 0 := by
      apply sum_eq_zero
      intro m _
      simp [stepCoeff]
    rw [hL, hR]
  · have hpos : 1 ≤ H := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hH)
    let shift : ℤ := (d : ℤ) * ((H : ℤ) - 1)
    have hpt : ∀ s : ℤ,
        ‖∑ j ∈ range H, a (s + (d : ℤ) * (j : ℤ))‖ ^ 2 =
          ‖stepCoeff d H a (s + shift)‖ ^ 2 := by
      intro s
      rw [stepSum_eq_stepCoeff d H hpos a s]
    rw [tsum_congr hpt]
    have hre : ∑' s : ℤ, ‖stepCoeff d H a (s + shift)‖ ^ 2 =
        ∑' m : ℤ, ‖stepCoeff d H a m‖ ^ 2 :=
      (Equiv.addRight shift).tsum_eq fun m => ‖stepCoeff d H a m‖ ^ 2
    rw [hre]
    refine tsum_eq_sum fun m hm => ?_
    rw [stepCoeff_eq_zero_of_notMem d H a hm, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowFourierParseval : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let Fhat := fun (a : ℤ →₀ ℂ) (α : ℝ) => ∑ n ∈ a.support, a n*e ((n : ℝ)*α)
    let tube := fun (d : ℕ) (w : ℝ) =>
      {α ∈ Set.Ico (0 : ℝ) 1 | ∃ j : ℤ, |(d : ℝ)*α-(j : ℝ)| ≤ w}
    ∀ (d H : ℕ) (a : ℤ →₀ ℂ),
      (∑' s : ℤ, ‖∑ j ∈ Finset.range H, a (s+(d : ℤ)*(j : ℤ))‖^2) =
        ∫ α in Set.Ico (0 : ℝ) 1,
          ‖Fhat a α * ∑ j ∈ Finset.range H, e ((d : ℝ)*(j : ℝ)*α)‖^2) := by
  classical
  dsimp only
  intro d H a
  change
    (∑' s : ℤ, ‖∑ j ∈ range H, a (s + (d : ℤ) * (j : ℤ))‖ ^ 2) =
      ∫ α in Set.Ico (0 : ℝ) 1,
        ‖(∑ n ∈ a.support, a n * ee ((n : ℝ) * α)) *
          ∑ j ∈ range H, ee ((d : ℝ) * (j : ℝ) * α)‖ ^ 2
  rw [tsum_step_eq]
  have hpt : ∀ α : ℝ,
      ‖(∑ n ∈ a.support, a n * ee ((n : ℝ) * α)) *
          ∑ j ∈ range H, ee ((d : ℝ) * (j : ℝ) * α)‖ ^ 2 =
        ‖∑ m ∈ coeffSupport d H a, stepCoeff d H a m * ee ((m : ℝ) * α)‖ ^ 2 := by
    intro α
    rw [product_eq_trig]
  simp_rw [hpt]
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact (integral_trig_sq (coeffSupport d H a) (stepCoeff d H a)).symm
