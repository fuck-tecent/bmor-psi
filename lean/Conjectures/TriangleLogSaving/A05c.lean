import Mathlib
open Finset

lemma a05cTail (h : ℝ) (hh : 0 < h) :
    Summable (fun k : ℕ => if h < (2 : ℝ)^(k+2) then h/(8*(4 : ℝ)^k) else 0) ∧
    (∑' k : ℕ, if h < (2 : ℝ)^(k+2) then h/(8*(4 : ℝ)^k) else 0) ≤ 3/h := by
  classical
  let f := fun k : ℕ => if h < (2 : ℝ)^(k+2) then h/(8*(4 : ℝ)^k) else 0
  have hform (k : ℕ) : h/(8*(4 : ℝ)^k) = (h/8)*(1/4 : ℝ)^k := by
    rw [div_pow,one_pow]
    ring
  have hg : Summable (fun k : ℕ => (h/8)*(1/4 : ℝ)^k) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)).mul_left _
  have hs : Summable f := by
    have hd := hg.indicator {k : ℕ | h < (2 : ℝ)^(k+2)}
    apply hd.congr
    intro k
    by_cases hk : h < (2 : ℝ)^(k+2)
    · simp [f,hk,hform]
    · simp [f,hk]
  have hp : ∃ n : ℕ, h < (2 : ℝ)^(n+2) := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt h (by norm_num : (1 : ℝ) < 2)
    exact ⟨n,hn.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))⟩
  let n := Nat.find hp
  have hn : h < (2 : ℝ)^(n+2) := Nat.find_spec hp
  have hbefore (k : ℕ) (hk : k < n) : f k = 0 := by
    exact if_neg (Nat.find_min hp hk)
  have hafter (k : ℕ) : h < (2 : ℝ)^(k+n+2) :=
    hn.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have ht (k : ℕ) : f (k+n) = (h/(8*(4 : ℝ)^n))*(1/4 : ℝ)^k := by
    dsimp only [f]
    rw [if_pos (hafter k),pow_add,div_pow,one_pow]
    ring
  have hsum : (∑' k : ℕ, f k) = (h/(8*(4 : ℝ)^n))*(4/3 : ℝ) := by
    rw [← hs.sum_add_tsum_nat_add n]
    rw [sum_eq_zero (fun k hk => hbefore k (mem_range.mp hk)),zero_add]
    simp_rw [ht]
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)]
    norm_num
  have hbound : h/(8*(4 : ℝ)^n) ≤ 2/h := by
    have hpow : (2 : ℝ)^(n+2) = 4*(2 : ℝ)^n := by rw [pow_add]; norm_num; ring
    have hsquare : ((2 : ℝ)^n)^2 = (4 : ℝ)^n := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
    have hsq := pow_le_pow_left₀ hh.le hn.le 2
    rw [hpow] at hsq
    apply (div_le_div_iff₀ (by positivity) hh).mpr
    nlinarith
  refine ⟨hs,?_⟩
  change (∑' k : ℕ, f k) ≤ _
  rw [hsum]
  calc
    _ ≤ (2/h)*(4/3 : ℝ) := mul_le_mul_of_nonneg_right hbound (by norm_num)
    _ ≤ 3/h := by rw [div_mul_eq_mul_div]; apply div_le_div_of_nonneg_right (by norm_num) hh.le

theorem Conjectures.TriangleLogSaving.A05c : (∀ (h : ℕ) (B : ℝ) (E : ℝ → ℝ) (K : ℝ → ℂ),
  0 < h → 0 ≤ B →
  (∀ α : ℝ, 0 ≤ E α) →
  IntervalIntegrable E MeasureTheory.volume 0 1 →
  (∫ α in (0 : ℝ)..1, E α) ≤ B →
  IntervalIntegrable (fun α : ℝ => E α * ‖K α‖) MeasureTheory.volume 0 1 →
  IntervalIntegrable (fun α : ℝ =>
    if (1 / 4 : ℝ) < |α - (round α : ℝ)| then E α * ‖K α‖ else 0) MeasureTheory.volume 0 1 →
  (∀ α : ℝ, ‖K α‖ ≤ (h : ℝ) / 2) →
  (∀ α : ℝ, (¬ ∃ n : ℤ, α = (n : ℝ)) →
    ‖K α‖ ≤ 1 / (8 * (h : ℝ) * |α - (round α : ℝ)| ^ 2)) →
  Summable (fun k : ℕ =>
    if (h : ℝ) < (2 : ℝ) ^ (k + 2) then (h : ℝ) / (8 * (4 : ℝ) ^ k) else 0) ∧
  (∑' k : ℕ,
    if (h : ℝ) < (2 : ℝ) ^ (k + 2) then (h : ℝ) / (8 * (4 : ℝ) ^ k) else 0) ≤ 3 / (h : ℝ) ∧
  (h = 1 → (∫ α in (0 : ℝ)..1, E α * ‖K α‖) ≤ B / 2) ∧
  (∫ α in (0 : ℝ)..1,
    if (1 / 4 : ℝ) < |α - (round α : ℝ)| then E α * ‖K α‖ else 0) ≤ 2 * B / (h : ℝ)) := by
  intro h B E K hh hB hE hintE hEB hintEK hintfar hK hKd
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have htail := a05cTail (h : ℝ) hhr
  refine ⟨htail.1,htail.2,?_,?_⟩
  · intro h1
    subst h
    have hb : (∫ α in (0 : ℝ)..1, E α*‖K α‖) ≤
        ∫ α in (0 : ℝ)..1, E α*(1/2 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num) hintEK (hintE.mul_const _)
      intro α hα
      exact mul_le_mul_of_nonneg_left (by simpa using hK α) (hE α)
    calc
      _ ≤ _ := hb
      _ = (∫ α in (0 : ℝ)..1, E α)/2 := by rw [intervalIntegral.integral_mul_const]; ring
      _ ≤ _ := div_le_div_of_nonneg_right hEB (by norm_num)
  · have hkfar (α : ℝ) (hd : (1/4 : ℝ) < |α-(round α : ℝ)|) : ‖K α‖ ≤ 2/(h : ℝ) := by
      have hni : ¬ ∃ n : ℤ, α = (n : ℝ) := by
        rintro ⟨n,rfl⟩
        norm_num [round_intCast] at hd
      refine (hKd α hni).trans ?_
      have hd0 : 0 < |α-(round α : ℝ)| := by linarith
      apply (div_le_div_iff₀ (by positivity) hhr).mpr
      have hs : (1/16 : ℝ) ≤ |α-(round α : ℝ)|^2 := by nlinarith
      nlinarith [mul_nonneg hhr.le (sub_nonneg.mpr hs)]
    have hi : (∫ α in (0 : ℝ)..1,
        if (1/4 : ℝ) < |α-(round α : ℝ)| then E α*‖K α‖ else 0) ≤
        ∫ α in (0 : ℝ)..1, (2/(h : ℝ))*E α := by
      apply intervalIntegral.integral_mono_on (by norm_num) hintfar (hintE.const_mul _)
      intro α hα
      split_ifs with hd
      · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hkfar α hd) (hE α)
      · exact mul_nonneg (by positivity) (hE α)
    calc
      _ ≤ _ := hi
      _ = (2/(h : ℝ))*(∫ α in (0 : ℝ)..1, E α) := intervalIntegral.integral_const_mul _ _
      _ ≤ (2/(h : ℝ))*B := mul_le_mul_of_nonneg_left hEB (by positivity)
      _ = _ := by ring
