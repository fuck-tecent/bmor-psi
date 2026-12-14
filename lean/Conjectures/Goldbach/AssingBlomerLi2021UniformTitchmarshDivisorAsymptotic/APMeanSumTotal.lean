import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeanSumCount

/-! Sum the absolute period majorant. We keep the first modulus fixed and
count multiples of each surviving divisor among the second moduli. -/

namespace TDAP.MeanSum
open Finset

theorem ratio_bound {Q q r : ℕ} {T : ℝ}
    (hQ : 0 < Q) (hq : Q ≤ q) (hr : Q ≤ r)
    (hf : (q : ℝ) ≤ T * q.totient) (hg : (r : ℝ) ≤ T * r.totient) :
    1 / ((q.totient : ℝ) * r.totient) ≤ T ^ 2 / (Q : ℝ) ^ 2 := by
  have hp := Nat.totient_pos.mpr (hQ.trans_le hq)
  have hp' := Nat.totient_pos.mpr (hQ.trans_le hr)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h1 : (Q : ℝ) ≤ T * q.totient := (Nat.cast_le.mpr hq).trans hf
  have h2 : (Q : ℝ) ≤ T * r.totient := (Nat.cast_le.mpr hr).trans hg
  calc
    (Q : ℝ) ^ 2 = (Q : ℝ) * Q := sq _
    _ ≤ (T * q.totient) * (T * r.totient) :=
      mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
    _ = _ := by ring

private theorem short_bound {N e : ℕ} {A B : Finset ℕ} {T W : ℝ}
    (hA : A ⊆ Icc 1 N) (hB : B ⊆ Icc 1 N)
    (hW : 0 < W) (hn : W ≤ N) (he : W ≤ e) (ht : (e.divisors.card : ℝ) ≤ T) :
    (∑ n₁ ∈ A, ∑ n₂ ∈ B, ∑ h ∈ e.divisors,
      if (h : ℤ) ∣ (n₁ : ℤ) - n₂ then (h : ℝ) else 0) ≤
      (2 * T * (N : ℝ)^2 / W) * e := by
  have hep : 0 < e := by exact_mod_cast hW.trans_le he
  have hT : 0 ≤ T := le_trans (by positivity) ht
  refine (relation_sum hA hB hep).trans ?_
  calc
    _ ≤ (N : ℝ) * (T * ((N : ℝ) + e)) := by gcongr
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hW]
      have hw' : ((N : ℝ) + e) * W ≤ 2 * N * (e : ℝ) := by
        rw [add_mul]
        calc
          _ ≤ N * (e : ℝ) + e * (N : ℝ) := by gcongr
          _ = _ := by ring
      calc
        _ = (N : ℝ) * T * (((N : ℝ) + e) * W) := by ring
        _ ≤ (N : ℝ) * T * (2 * N * (e : ℝ)) := by gcongr
        _ = _ := by ring

private theorem pair_bound {N Q q r : ℕ} {A B : Finset ℕ} {T W : ℝ}
    (hA : A ⊆ Icc 1 N) (hB : B ⊆ Icc 1 N)
    (hW : 0 < W) (hn : W ≤ N) (hT : 0 ≤ T) (hQ : 0 < Q)
    (hq : Q ≤ q) (hr : Q ≤ r)
    (hf : (q : ℝ) ≤ T * q.totient) (hg : (r : ℝ) ≤ T * r.totient)
    (ht : ∀ e : ℕ, e ≤ q → (e.divisors.card : ℝ) ≤ T)
    (F : ℕ → ℕ → ℝ)
    (hF : ∀ n₁ ∈ A, ∀ n₂ ∈ B, F n₁ n₂ ≤
      1 / ((q.totient : ℝ) * r.totient) *
        ∑ e ∈ (q.gcd r).divisors with ⌊W⌋₊ < e,
          ∑ h ∈ e.divisors, if (h : ℤ) ∣ (n₁ : ℤ) - n₂ then (h : ℝ) else 0) :
    (∑ n₁ ∈ A, ∑ n₂ ∈ B, F n₁ n₂) ≤
      (T ^ 2 / (Q : ℝ)^2 * (2 * T * (N : ℝ)^2 / W)) *
        ∑ e ∈ (q.gcd r).divisors with ⌊W⌋₊ < e, (e : ℝ) := by
  let E := (q.gcd r).divisors.filter (fun e => ⌊W⌋₊ < e)
  let R := fun e n₁ n₂ : ℕ => ∑ h ∈ e.divisors,
    if (h : ℤ) ∣ (n₁ : ℤ) - n₂ then (h : ℝ) else 0
  calc
    _ ≤ ∑ n₁ ∈ A, ∑ n₂ ∈ B, 1 / ((q.totient : ℝ) * r.totient) *
        ∑ e ∈ E, R e n₁ n₂ := sum_le_sum fun n₁ h₁ => sum_le_sum fun n₂ h₂ => hF n₁ h₁ n₂ h₂
    _ = 1 / ((q.totient : ℝ) * r.totient) *
        ∑ e ∈ E, ∑ n₁ ∈ A, ∑ n₂ ∈ B, R e n₁ n₂ := by
      simp_rw [← mul_sum]
      congr 1
      rw [sum_comm (s := E)]
      exact sum_congr rfl fun n₁ _ => sum_comm
    _ ≤ 1 / ((q.totient : ℝ) * r.totient) *
        ∑ e ∈ E, (2 * T * (N : ℝ)^2 / W) * e := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun e he => ?_) (by positivity)
      obtain ⟨hed, hew⟩ := mem_filter.mp he
      have heq := (Nat.dvd_of_mem_divisors hed).trans (Nat.gcd_dvd_left q r)
      exact short_bound hA hB hW hn (Nat.lt_of_floor_lt hew).le
        (ht e (Nat.le_of_dvd (hQ.trans_le hq) heq))
    _ ≤ _ := by
      rw [← mul_sum, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (ratio_bound hQ hq hr hf hg) (by positivity)) (by positivity)

theorem total_bound {N Q : ℕ} {T W : ℝ} (V : Finset ℕ) (A : ℕ → Finset ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hW : 0 < W) (hn : W ≤ N) (hT : 0 ≤ T) (hQ : 0 < Q)
    (hV : V ⊆ Icc Q (2*Q)) (hA : ∀ q ∈ V, A q ⊆ Icc 1 N)
    (ht : ∀ q : ℕ, q ≤ 2*Q → (q.divisors.card : ℝ) ≤ T)
    (hf : ∀ q ∈ V, (q : ℝ) ≤ T * q.totient)
    (hF : ∀ q ∈ V, ∀ r ∈ V, ∀ n₁ ∈ A q, ∀ n₂ ∈ A r, F q r n₁ n₂ ≤
      1 / ((q.totient : ℝ) * r.totient) *
        ∑ e ∈ (q.gcd r).divisors with ⌊W⌋₊ < e,
          ∑ h ∈ e.divisors, if (h : ℤ) ∣ (n₁ : ℤ) - n₂ then (h : ℝ) else 0) :
    (∑ q ∈ V, ∑ r ∈ V, ∑ n₁ ∈ A q, ∑ n₂ ∈ A r, F q r n₁ n₂) ≤
      8 * T ^ 4 * (N : ℝ)^2 / W := by
  let R := T ^ 2 / (Q : ℝ)^2 * (2 * T * (N : ℝ)^2 / W)
  have hR : 0 ≤ R := by unfold R; positivity
  have hV' : V ⊆ Icc 1 (2*Q) := by
    intro q hq
    obtain ⟨hl, hh⟩ := mem_Icc.mp (hV hq)
    exact mem_Icc.mpr ⟨hQ.trans_le hl, hh⟩
  have hc : (V.card : ℝ) ≤ 2 * Q := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using card_bound hV'
  calc
    _ ≤ ∑ _q ∈ V, R * (T * (2 * (Q : ℝ))) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hql, hqh⟩ := mem_Icc.mp (hV hq)
      calc
        _ ≤ ∑ r ∈ V, R * ∑ e ∈ (q.gcd r).divisors with ⌊W⌋₊ < e, (e : ℝ) := by
          refine sum_le_sum fun r hr => ?_
          exact pair_bound (hA q hq) (hA r hr) hW hn hT hQ hql (mem_Icc.mp (hV hr)).1
            (hf q hq) (hf r hr) (fun e he => ht e (he.trans hqh)) (F q r) (hF q hq r hr)
        _ ≤ _ := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ hR
          have hh := common_sum hV' (hQ.trans_le hql) ⌊W⌋₊
          rw [Nat.cast_mul, Nat.cast_ofNat] at hh
          exact hh.trans (mul_le_mul_of_nonneg_right (ht q hqh) (by positivity))
    _ ≤ 2 * (Q : ℝ) * (R * (T * (2 * (Q : ℝ)))) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      unfold R
      field_simp
      ring

theorem absorb {T : ℝ} (ht : 8 ≤ T) (N : ℕ) :
    8 * T ^ 4 * (N : ℝ)^2 / T ^ 10000 ≤ (N : ℝ)^2 / T ^ 9000 := by
  have h1 : 1 ≤ T := le_trans (by norm_num) ht
  have hpos : 0 < T := zero_lt_one.trans_le h1
  have hP : 8 * T ^ 4 ≤ T ^ 1000 := by
    refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ T^4)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h1 (by decide)
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  calc
    _ ≤ T ^ 1000 * ((N : ℝ)^2 * T ^ 9000) :=
      mul_le_mul_of_nonneg_right hP (by positivity)
    _ = (N : ℝ) ^ 2 * T ^ 10000 := by
      rw [mul_left_comm, ← pow_add]

end TDAP.MeanSum
