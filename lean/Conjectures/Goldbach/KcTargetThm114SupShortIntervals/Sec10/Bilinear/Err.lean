import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.Tools

/-! Block (b), KTb: the error term of the truncated Perron formula, without divisor moments.
A triple `(m, n, a)` with `a ∣ N - m n` carries the error
`min D (1/(π T |log (mn/α_a)|) + 1/(π T |log (mn/β_a)|))`.  It is at most `τ = T^(-1/2)`
unless `mn` lies within a factor `e^τ` of `α_a` or `β_a`; for fixed `a` and `m` such `n` lie
in one residue class modulo `a` (`(a, m) = 1`) in an interval of length `≤ 3 τ N / m`. -/

namespace KcSec10.Bil

open Finset
open scoped Real

theorem coprime_of_dvd_sub {a N m n : ℕ} (haN : Nat.Coprime a N) (hlt : m * n < N)
    (hdiv : a ∣ N - m * n) : Nat.Coprime a m := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd a m with hg
  have h1 : g ∣ N := by
    have := Nat.dvd_add (dvd_trans (Nat.gcd_dvd_left a m) hdiv)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a m) n)
    rwa [Nat.sub_add_cancel hlt.le] at this
  have h2 : g ∣ Nat.gcd a N := Nat.dvd_gcd (Nat.gcd_dvd_left a m) h1
  rw [haN] at h2
  exact Nat.dvd_one.mp h2

theorem int_dvd_sub_of {a N m n n' : ℕ} (hcop : Nat.Coprime a m) (hlt : m * n < N)
    (hlt' : m * n' < N) (hd : a ∣ N - m * n) (hd' : a ∣ N - m * n') :
    (a : ℤ) ∣ (n : ℤ) - (n' : ℤ) := by
  have e1 : ((N - m * n : ℕ) : ℤ) = (N : ℤ) - (m : ℤ) * (n : ℤ) := by
    rw [Nat.cast_sub hlt.le]; push_cast; ring
  have e2 : ((N - m * n' : ℕ) : ℤ) = (N : ℤ) - (m : ℤ) * (n' : ℤ) := by
    rw [Nat.cast_sub hlt'.le]; push_cast; ring
  have h1 : (a : ℤ) ∣ (N : ℤ) - (m : ℤ) * (n : ℤ) := by rw [← e1]; exact_mod_cast hd
  have h2 : (a : ℤ) ∣ (N : ℤ) - (m : ℤ) * (n' : ℤ) := by rw [← e2]; exact_mod_cast hd'
  have h3 : (a : ℤ) ∣ (m : ℤ) * ((n : ℤ) - (n' : ℤ)) := by
    have := dvd_sub h2 h1
    have e : (N : ℤ) - (m : ℤ) * (n' : ℤ) - ((N : ℤ) - (m : ℤ) * (n : ℤ)) =
        (m : ℤ) * ((n : ℤ) - (n' : ℤ)) := by ring
    rwa [e] at this
  have hc : IsCoprime (a : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  exact hc.dvd_of_dvd_mul_left h3

/-- All `n`: `#{n ∈ (y₁, y₂] : a ∣ N - m n} ≤ (y₂ - y₁)/a + 1`. -/
theorem count_all (N a m y₁ y₂ : ℕ) (ha : 0 < a) (haN : Nat.Coprime a N) :
    ((((Finset.Ioc y₁ y₂).filter (fun n => m * n < N ∧ a ∣ N - m * n)).card : ℕ) : ℝ) ≤
      ((y₂ - y₁ : ℕ) : ℝ) / (a : ℝ) + 1 := by
  set S := (Finset.Ioc y₁ y₂).filter (fun n => m * n < N ∧ a ∣ N - m * n) with hSdef
  have h := card_le_of_ap a ha (y₁ : ℝ) ((y₁ : ℝ) + ((y₂ - y₁ : ℕ) : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) (y₂ - y₁)]) S
    (fun n hn => by
      have hn' := (Finset.mem_filter.mp hn).1
      have h1 := (Finset.mem_Ioc.mp hn').1
      have h2 := (Finset.mem_Ioc.mp hn').2
      constructor
      · exact_mod_cast h1.le
      · have : n ≤ y₁ + (y₂ - y₁) := by omega
        exact_mod_cast this)
    (fun n hn n' hn' => by
      have h := (Finset.mem_filter.mp hn).2
      have h' := (Finset.mem_filter.mp hn').2
      exact int_dvd_sub_of (coprime_of_dvd_sub haN h.1 h.2) h.1 h'.1 h.2 h'.2)
  simpa using h

theorem exp_sub_exp_neg_le {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    Real.exp τ - Real.exp (-τ) ≤ 3 * τ := by
  have ha := Real.abs_exp_sub_one_sub_id_le (x := τ) (by rw [abs_of_nonneg h0]; exact h1)
  have hb := Real.add_one_le_exp (-τ)
  rw [abs_le] at ha
  nlinarith [ha.2]

/-- Near `γ`: `#{n : a ∣ N - m n, |log (m n / γ)| < τ} ≤ 3 τ γ / (m a) + 1`. -/
theorem count_near (N a m y₁ y₂ : ℕ) (ha : 0 < a) (hm : 0 < m) (haN : Nat.Coprime a N)
    (γ τ : ℝ) (hγ : 0 < γ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ((((Finset.Ioc y₁ y₂).filter (fun n => (m * n < N ∧ a ∣ N - m * n) ∧
        |Real.log (((m * n : ℕ) : ℝ) / γ)| < τ)).card : ℕ) : ℝ) ≤
      3 * τ * γ / ((m : ℝ) * (a : ℝ)) + 1 := by
  set S := (Finset.Ioc y₁ y₂).filter (fun n => (m * n < N ∧ a ∣ N - m * n) ∧
        |Real.log (((m * n : ℕ) : ℝ) / γ)| < τ) with hSdef
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hu : γ * Real.exp (-τ) / m ≤ γ * Real.exp τ / m := by
    apply div_le_div_of_nonneg_right _ hmr.le
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hγ.le
  have h := card_le_of_ap a ha (γ * Real.exp (-τ) / m) (γ * Real.exp τ / m) hu S
    (fun n hn => by
      have hn2 := (Finset.mem_filter.mp hn).2.2
      have hn1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hmn : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by
        push_cast; exact mul_pos hmr hnpos
      have hpos : 0 < ((m * n : ℕ) : ℝ) / γ := div_pos hmn hγ
      rw [abs_lt] at hn2
      have hlo : Real.exp (-τ) < ((m * n : ℕ) : ℝ) / γ := by
        rw [← Real.exp_log hpos]; exact Real.exp_lt_exp.mpr hn2.1
      have hhi : ((m * n : ℕ) : ℝ) / γ < Real.exp τ := by
        rw [← Real.exp_log hpos]; exact Real.exp_lt_exp.mpr hn2.2
      push_cast at hlo hhi
      rw [lt_div_iff₀ hγ] at hlo
      rw [div_lt_iff₀ hγ] at hhi
      constructor
      · rw [div_le_iff₀ hmr]; nlinarith
      · rw [le_div_iff₀ hmr]; nlinarith)
    (fun n hn n' hn' => by
      have h := (Finset.mem_filter.mp hn).2.1
      have h' := (Finset.mem_filter.mp hn').2.1
      exact int_dvd_sub_of (coprime_of_dvd_sub haN h.1 h.2) h.1 h'.1 h.2 h'.2)
  refine h.trans ?_
  have hE := exp_sub_exp_neg_le hτ0 hτ1
  have e : (γ * Real.exp τ / m - γ * Real.exp (-τ) / m) / (a : ℝ) =
      γ * (Real.exp τ - Real.exp (-τ)) / ((m : ℝ) * (a : ℝ)) := by
    field_simp
  rw [e]
  have : γ * (Real.exp τ - Real.exp (-τ)) / ((m : ℝ) * (a : ℝ)) ≤
      3 * τ * γ / ((m : ℝ) * (a : ℝ)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  linarith

/-- The pointwise split of the error. -/
theorem min_err_le (D T τ x y : ℝ) (hD : 0 ≤ D) (hT : 0 < T) (hτ : τ * τ * T = 1) (hτ0 : 0 < τ) :
    min D (1 / (π * T * |x|) + 1 / (π * T * |y|)) ≤
      τ + D * ((if |x| < τ then 1 else 0) + (if |y| < τ then 1 else 0)) := by
  by_cases hx : |x| < τ
  · rw [if_pos hx]
    have : 0 ≤ D * (1 + (if |y| < τ then (1 : ℝ) else 0)) := by
      apply mul_nonneg hD; split_ifs <;> norm_num
    calc min D _ ≤ D := min_le_left _ _
      _ ≤ τ + D * (1 + (if |y| < τ then (1 : ℝ) else 0)) := by
        split_ifs <;> nlinarith
  by_cases hy : |y| < τ
  · rw [if_neg hx, if_pos hy]
    calc min D _ ≤ D := min_le_left _ _
      _ ≤ τ + D * (0 + 1) := by linarith
  rw [if_neg hx, if_neg hy]
  push Not at hx hy
  have hpi := Real.pi_gt_three
  have hb : ∀ z : ℝ, τ ≤ |z| → 1 / (π * T * |z|) ≤ τ / 3 := by
    intro z hz
    have hzp : 0 < |z| := lt_of_lt_of_le hτ0 hz
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : τ * (π * T * τ) ≤ τ * (π * T * |z|) := by
      apply mul_le_mul_of_nonneg_left _ hτ0.le
      exact mul_le_mul_of_nonneg_left hz (by positivity)
    have h2 : τ * (π * T * τ) = π := by
      have : τ * (π * T * τ) = π * (τ * τ * T) := by ring
      rw [this, hτ, mul_one]
    nlinarith
  calc min D _ ≤ 1 / (π * T * |x|) + 1 / (π * T * |y|) := min_le_right _ _
    _ ≤ τ / 3 + τ / 3 := add_le_add (hb x hx) (hb y hy)
    _ ≤ τ + D * (0 + 0) := by nlinarith

/-- Sum over `n` of an indicator: the count. -/
theorem sum_ite_one_eq_card {s : Finset ℕ} (P : ℕ → Prop) [DecidablePred P] :
    ∑ n ∈ s, (if P n then (1 : ℝ) else 0) = ((s.filter P).card : ℝ) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The whole error over the triples `(m, n, a)`. -/
theorem err_triple_bound (N : ℕ) (As : Finset ℕ) (hAs : ∀ a ∈ As, 1 ≤ a ∧ Nat.Coprime a N)
    (W : ℝ) (hW : ∑ a ∈ As, (1 : ℝ) / (a : ℝ) ≤ W)
    (M₁ M₂ x₁ x₂ y₁ y₂ : ℕ) (hM₁ : 1 ≤ M₁) (hx₁ : M₁ ≤ x₁) (hx₂ : x₂ ≤ 2 * M₁)
    (hy₁ : M₂ ≤ y₁) (hy₂ : y₂ ≤ 2 * M₂)
    (α β : ℕ → ℝ) (hα : ∀ a, 0 < α a ∧ α a ≤ N) (hβ : ∀ a, 0 < β a ∧ β a ≤ N)
    (T τ D : ℝ) (hT : 0 < T) (hτ : τ * τ * T = 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hD : 0 ≤ D) :
    ∑ m ∈ (Finset.Ioc x₁ x₂).filter (fun m => Nat.Coprime m N), ∑ n ∈ Finset.Ioc y₁ y₂,
      ∑ a ∈ As, (if m * n < N ∧ a ∣ N - m * n then
        min D (1 / (π * T * |Real.log (((m * n : ℕ) : ℝ) / α a)|) +
          1 / (π * T * |Real.log (((m * n : ℕ) : ℝ) / β a)|)) else 0) ≤
      D * (6 * τ * N * W + 2 * M₁ * As.card) + τ * (M₁ * M₂ * W + M₁ * As.card) := by
  set Ms := (Finset.Ioc x₁ x₂).filter (fun m => Nat.Coprime m N) with hMs
  have hMcard : (Ms.card : ℝ) ≤ M₁ := by
    have h1 : Ms.card ≤ (Finset.Ioc x₁ x₂).card := Finset.card_filter_le _ _
    rw [Nat.card_Ioc] at h1
    have : Ms.card ≤ M₁ := by omega
    exact_mod_cast this
  have hW0 : 0 ≤ W := le_trans (Finset.sum_nonneg (fun a _ => by positivity)) hW
  -- pointwise split
  have hpt : ∀ m ∈ Ms, ∀ n ∈ Finset.Ioc y₁ y₂, ∀ a ∈ As,
      (if m * n < N ∧ a ∣ N - m * n then
        min D (1 / (π * T * |Real.log (((m * n : ℕ) : ℝ) / α a)|) +
          1 / (π * T * |Real.log (((m * n : ℕ) : ℝ) / β a)|)) else 0) ≤
      τ * (if m * n < N ∧ a ∣ N - m * n then 1 else 0) +
      D * (if (m * n < N ∧ a ∣ N - m * n) ∧ |Real.log (((m * n : ℕ) : ℝ) / α a)| < τ then 1 else 0) +
      D * (if (m * n < N ∧ a ∣ N - m * n) ∧ |Real.log (((m * n : ℕ) : ℝ) / β a)| < τ then 1 else 0) := by
    intro m _ n _ a _
    by_cases hP : m * n < N ∧ a ∣ N - m * n
    · have h := min_err_le D T τ (Real.log (((m * n : ℕ) : ℝ) / α a))
        (Real.log (((m * n : ℕ) : ℝ) / β a)) hD hT hτ hτ0
      simp only [hP, true_and, if_true]
      split_ifs at h ⊢ <;> linarith
    · simp only [hP, false_and, if_false]
      linarith
  -- the three counts, per `(m, a)`
  have hall : ∀ m ∈ Ms, ∀ a ∈ As,
      ∑ n ∈ Finset.Ioc y₁ y₂, (if m * n < N ∧ a ∣ N - m * n then (1 : ℝ) else 0) ≤
        (M₂ : ℝ) / (a : ℝ) + 1 := by
    intro m _ a ha
    rw [sum_ite_one_eq_card]
    have ha1 := (hAs a ha).1
    refine (count_all N a m y₁ y₂ (by omega) (hAs a ha).2).trans ?_
    have : ((y₂ - y₁ : ℕ) : ℝ) ≤ M₂ := by
      have : y₂ - y₁ ≤ M₂ := by omega
      exact_mod_cast this
    have har : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have := div_le_div_of_nonneg_right this har.le
    linarith
  have hnear : ∀ (γ : ℕ → ℝ), (∀ a, 0 < γ a ∧ γ a ≤ N) → ∀ m ∈ Ms, ∀ a ∈ As,
      ∑ n ∈ Finset.Ioc y₁ y₂, (if (m * n < N ∧ a ∣ N - m * n) ∧
        |Real.log (((m * n : ℕ) : ℝ) / γ a)| < τ then (1 : ℝ) else 0) ≤
        3 * τ * (N : ℝ) / ((M₁ : ℝ) * (a : ℝ)) + 1 := by
    intro γ hγ m hm a ha
    rw [sum_ite_one_eq_card]
    have ha1 := (hAs a ha).1
    have hm1 : x₁ < m := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
    have hm0 : 0 < m := by omega
    refine (count_near N a m y₁ y₂ (by omega) hm0 (hAs a ha).2 (γ a) τ (hγ a).1 hτ0.le hτ1).trans ?_
    have hMm : (M₁ : ℝ) ≤ m := by exact_mod_cast (show M₁ ≤ m by omega)
    have hM1r : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
    have har : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have : 3 * τ * γ a / ((m : ℝ) * (a : ℝ)) ≤ 3 * τ * (N : ℝ) / ((M₁ : ℝ) * (a : ℝ)) := by
      apply div_le_div₀ (by positivity) _ (by positivity)
      · exact mul_le_mul_of_nonneg_right hMm har.le
      · exact mul_le_mul_of_nonneg_left (hγ a).2 (by positivity)
    linarith
  -- assemble
  have hsum_a : ∀ f : ℕ → ℝ, (∀ a ∈ As, f a ≤ (M₂ : ℝ) / (a : ℝ) + 1) →
      ∑ a ∈ As, f a ≤ M₂ * W + As.card := by
    intro f hf
    calc ∑ a ∈ As, f a ≤ ∑ a ∈ As, ((M₂ : ℝ) * ((1 : ℝ) / (a : ℝ)) + 1) :=
          Finset.sum_le_sum (fun a ha => by have := hf a ha; rw [mul_one_div]; exact this)
      _ = M₂ * ∑ a ∈ As, (1 : ℝ) / (a : ℝ) + As.card := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ M₂ * W + As.card := by
          have := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg (α := ℝ) M₂)
          linarith
  have hsum_a' : ∀ f : ℕ → ℝ, (∀ a ∈ As, f a ≤ 3 * τ * (N : ℝ) / ((M₁ : ℝ) * (a : ℝ)) + 1) →
      ∑ a ∈ As, f a ≤ 3 * τ * N * W / M₁ + As.card := by
    intro f hf
    have hM1r : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
    calc ∑ a ∈ As, f a ≤ ∑ a ∈ As, (3 * τ * (N : ℝ) / M₁ * ((1 : ℝ) / (a : ℝ)) + 1) :=
          Finset.sum_le_sum (fun a ha => by
            have := hf a ha
            have e : 3 * τ * (N : ℝ) / ((M₁ : ℝ) * (a : ℝ)) =
                3 * τ * (N : ℝ) / M₁ * ((1 : ℝ) / (a : ℝ)) := by
              rw [div_mul_div_comm, mul_one]
            linarith)
      _ = 3 * τ * (N : ℝ) / M₁ * ∑ a ∈ As, (1 : ℝ) / (a : ℝ) + As.card := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 3 * τ * (N : ℝ) / M₁ * W + As.card := by
          have := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ 3 * τ * (N : ℝ) / M₁)
          linarith
      _ = 3 * τ * N * W / M₁ + As.card := by ring
  -- the full bound
  calc _ ≤ ∑ m ∈ Ms, ∑ n ∈ Finset.Ioc y₁ y₂, ∑ a ∈ As,
        (τ * (if m * n < N ∧ a ∣ N - m * n then 1 else 0) +
        D * (if (m * n < N ∧ a ∣ N - m * n) ∧
          |Real.log (((m * n : ℕ) : ℝ) / α a)| < τ then 1 else 0) +
        D * (if (m * n < N ∧ a ∣ N - m * n) ∧
          |Real.log (((m * n : ℕ) : ℝ) / β a)| < τ then 1 else 0)) :=
        Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun n hn =>
          Finset.sum_le_sum (fun a ha => hpt m hm n hn a ha)))
    _ = ∑ m ∈ Ms, ∑ a ∈ As,
        (τ * ∑ n ∈ Finset.Ioc y₁ y₂, (if m * n < N ∧ a ∣ N - m * n then (1 : ℝ) else 0) +
        D * ∑ n ∈ Finset.Ioc y₁ y₂, (if (m * n < N ∧ a ∣ N - m * n) ∧
          |Real.log (((m * n : ℕ) : ℝ) / α a)| < τ then (1 : ℝ) else 0) +
        D * ∑ n ∈ Finset.Ioc y₁ y₂, (if (m * n < N ∧ a ∣ N - m * n) ∧
          |Real.log (((m * n : ℕ) : ℝ) / β a)| < τ then (1 : ℝ) else 0)) := by
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
    _ ≤ ∑ m ∈ Ms, (τ * (M₂ * W + As.card) + D * (3 * τ * N * W / M₁ + As.card) +
          D * (3 * τ * N * W / M₁ + As.card)) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]
        have h1 := hsum_a _ (fun a ha => hall m hm a ha)
        have h2 := hsum_a' _ (fun a ha => hnear α hα m hm a ha)
        have h3 := hsum_a' _ (fun a ha => hnear β hβ m hm a ha)
        have := mul_le_mul_of_nonneg_left h1 hτ0.le
        have := mul_le_mul_of_nonneg_left h2 hD
        have := mul_le_mul_of_nonneg_left h3 hD
        linarith
    _ = Ms.card * (τ * (M₂ * W + As.card) + D * (3 * τ * N * W / M₁ + As.card) +
          D * (3 * τ * N * W / M₁ + As.card)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ M₁ * (τ * (M₂ * W + As.card) + D * (3 * τ * N * W / M₁ + As.card) +
          D * (3 * τ * N * W / M₁ + As.card)) := by
        apply mul_le_mul_of_nonneg_right hMcard
        positivity
    _ = D * (6 * τ * N * W + 2 * M₁ * As.card) + τ * (M₁ * M₂ * W + M₁ * As.card) := by
        have hM1r : (M₁ : ℝ) ≠ 0 := by exact_mod_cast (show M₁ ≠ 0 by omega)
        field_simp
        ring

end KcSec10.Bil
