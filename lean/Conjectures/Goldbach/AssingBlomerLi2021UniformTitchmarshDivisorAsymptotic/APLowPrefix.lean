import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APDefs

/-! Passage from the progression error under GRH to a signed integer class.
The prime-power deletion argument adapts OAI.LargePrimeGaps.vonMangoldt_noncoprime_sum_le
in Conjectures.Goldbach.ArcMajorFloor. The GRH input is Levent Alpöge's
LFunction_eq_zero_re via Main. -/

namespace TDAP.Low
noncomputable section
open Finset ArithmeticFunction
open scoped Classical

private theorem class_unit {a : ℤ} {q : ℕ} (ha : q.Coprime a.natAbs) :
    IsUnit (a : ZMod q) := by
  have hu := (ZMod.isUnit_iff_coprime a.natAbs q).mpr ha.symm
  rcases Int.natAbs_eq a with he | he
  · rw [he, Int.cast_natCast]
    exact hu
  · rw [he, Int.cast_neg, Int.cast_natCast]
    exact hu.neg

private theorem class_eq {a : ℤ} {q t : ℕ} :
    (q : ℤ) ∣ (t : ℤ) - a ↔ (a : ZMod q) = (t : ZMod q) := by
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast]

theorem full_atom {a : ℤ} {q : ℕ} (hq : 1 ≤ q) (ha : q.Coprime a.natAbs) (t : ℕ) :
    atom a q q t = hit a q t := by
  have hp : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  by_cases hc : t.Coprime q
  · simp [atom, hc, hp]
  have hn : ¬(q : ℤ) ∣ (t : ℤ) - a := by
    intro hd
    apply hc
    rw [← ZMod.isUnit_iff_coprime, ← class_eq.mp hd]
    exact class_unit ha
  simp [atom, hit, hn, hc]

private theorem log_two_low : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at h
  linarith

private theorem sqrt_log_ge {x : ℕ} (hx : 4 ≤ x) :
    1 ≤ Real.sqrt x ∧ 1 ≤ Real.log x := by
  have hx' : (4 : ℝ) ≤ x := by exact_mod_cast hx
  constructor
  · exact Real.one_le_sqrt.mpr (by linarith)
  · have h := Real.log_le_log (by norm_num) hx'
    rw [show (4:ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h
    linarith [log_two_low]

private theorem nonunits {x q N : ℕ} (hx : 4 ≤ x) (hN : N ≤ x)
    (hq : 1 ≤ q) (hqx : q ≤ x) :
    (∑ t ∈ (range (N + 1)).filter (fun t => ¬t.Coprime q), vonMangoldt t) ≤
      2 * Real.sqrt x * (Real.log x)^2 := by
  let r := Nat.log 2 x
  have hsub :
      ((range (N + 1)).filter (fun t => ¬t.Coprime q)).filter (fun t => vonMangoldt t ≠ 0)
      ⊆ (q^r).divisors := by
    intro t ht
    obtain ⟨h, hΛ⟩ := mem_filter.mp ht
    obtain ⟨hm, hc⟩ := mem_filter.mp h
    obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hΛ)
    have hd : p ∣ q := by
      by_contra h'
      exact hc ((hp.coprime_iff_not_dvd.mpr h').pow_left k)
    have hk : k ≤ r := by
      apply Nat.le_log_of_pow_le (by decide : 1 < 2)
      exact (Nat.pow_le_pow_left hp.two_le k).trans ((Nat.lt_succ_iff.mp (mem_range.mp hm)).trans hN)
    exact Nat.mem_divisors.mpr
      ⟨(pow_dvd_pow_of_dvd hd k).trans (pow_dvd_pow q hk), pow_ne_zero _ (by omega)⟩
  have hr : (r : ℝ) ≤ 2 * Real.log x := by
    have h2 : (2 : ℝ)^r ≤ x := by exact_mod_cast Nat.pow_log_le_self 2 (show x ≠ 0 by omega)
    have h := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h
    linarith only [h, mul_le_mul_of_nonneg_left log_two_low (Nat.cast_nonneg r)]
  have hl : Real.log q ≤ Real.log x :=
    Real.log_le_log (by positivity) (by exact_mod_cast hqx)
  calc
    _ = ∑ t ∈ ((range (N+1)).filter (fun t => ¬t.Coprime q)).filter
          (fun t => vonMangoldt t ≠ 0), vonMangoldt t := (sum_filter_ne_zero _).symm
    _ ≤ ∑ t ∈ (q^r).divisors, vonMangoldt t :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
    _ = (r : ℝ) * Real.log q := by rw [vonMangoldt_sum, Nat.cast_pow, Real.log_pow]
    _ ≤ 2 * Real.log x * Real.log x :=
      mul_le_mul hr hl (Real.log_natCast_nonneg q) ((Nat.cast_nonneg _).trans hr)
    _ = 2 * 1 * Real.log x ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_log_ge hx).1 (by norm_num)) (sq_nonneg _)

private theorem ap_prefix :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {x v N : ℕ} {a : ℤ}, 4 ≤ x → N ≤ x → 1 ≤ v → v ≤ x →
      v.Coprime a.natAbs →
      |(∑ t ∈ range (N + 1), vonMangoldt t * hit a v t) - (N : ℝ) / v.totient| ≤
        C * Real.sqrt x * (Real.log x)^2 := by
  obtain ⟨D, hD, hb⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨9 * D + 1, by linarith, ?_⟩
  intro x v N a hx hN hv hvx ha
  have hx' : (4 : ℝ) ≤ x := by exact_mod_cast hx
  by_cases hNt : 2 ≤ N
  · let _ : NeZero v := ⟨by omega⟩
    let b := (a : ZMod v).val
    have hb' : b.Coprime v := by
      rw [← ZMod.isUnit_iff_coprime]
      simpa only [b, ZMod.natCast_zmod_val] using class_unit ha
    have he : (∑ t ∈ range (N + 1), vonMangoldt t * hit a v t) =
        ∑ t ∈ (range (N + 1)).filter (fun t => t % v = b % v), vonMangoldt t := by
      rw [sum_filter]
      refine sum_congr rfl fun t _ => ?_
      have hc : t % v = b % v ↔ (v : ℤ) ∣ (t : ℤ) - a := by
        change t ≡ b [MOD v] ↔ _
        rw [← ZMod.natCast_eq_natCast_iff, class_eq]
        simp only [b, ZMod.natCast_zmod_val, eq_comm]
      simp [hit, hc]
    rw [he]
    have hhh : 0 < 2 * (v : ℝ) * N := by positivity
    have hbase : 1 ≤ 2 * (v : ℝ) * N := by exact_mod_cast
      (show 1 ≤ 2 * v * N from Nat.one_le_iff_ne_zero.mpr (by positivity))
    have hcl : 2 * (v : ℝ) * N ≤ (x : ℝ)^3 := by
      rw [pow_succ, pow_two]
      gcongr
      · linarith
    have hlog := Real.log_le_log hhh hcl
    rw [Real.log_pow] at hlog
    norm_num at hlog
    calc
      _ ≤ D * Real.sqrt N * Real.log (2 * (v : ℝ) * N)^2 := hb v b N hv hb' hNt
      _ ≤ D * Real.sqrt x * (3 * Real.log x)^2 := by
        have hn := Real.log_nonneg hbase
        gcongr
      _ = 9 * D * Real.sqrt x * (Real.log x)^2 := by ring
      _ ≤ _ := by gcongr; linarith
  · have he : ∑ t ∈ range (N + 1), vonMangoldt t * hit a v t = 0 := by
      refine sum_eq_zero fun t ht => ?_
      have : t = 0 ∨ t = 1 := by have := mem_range.mp ht; omega
      rcases this with rfl | rfl <;> simp
    rw [he, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have ht : (1 : ℝ) ≤ v.totient := by exact_mod_cast Nat.totient_pos.mpr hv
    calc
      _ ≤ 1 := (div_le_one (by linarith : (0 : ℝ) < v.totient)).mpr
        ((show (N : ℝ) ≤ 1 by exact_mod_cast (show N ≤ 1 by omega)).trans ht)
      _ ≤ _ := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith) (sqrt_log_ge hx).1)
        (one_le_pow₀ (sqrt_log_ge hx).2)


/-- Uniform initial sum estimate for a single atom with the extra unit condition
at the larger modulus. The main term is independent of the chosen divisor. -/
theorem prefix_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {x q v N : ℕ} {a : ℤ},
    4 ≤ x → N ≤ x → 1 ≤ q → q ≤ x → 1 ≤ v → v ∣ q → q.Coprime a.natAbs →
    |(∑ t ∈ range (N + 1), vonMangoldt t * atom a q v t) - (N : ℝ) / q.totient| ≤
      (v.totient : ℝ) / q.totient * (C * Real.sqrt x * (Real.log x)^2) := by
  obtain ⟨D, hD, hpr⟩ := ap_prefix
  refine ⟨D + 2, by linarith, ?_⟩
  intro x q v N a hx hN hq hqx hv hd ha
  let S := (range (N + 1)).filter (fun t => ¬t.Coprime q)
  let f (t : ℕ) := vonMangoldt t * hit a v t
  have hf (t : ℕ) : 0 ≤ f t ∧ f t ≤ vonMangoldt t := by
    unfold f hit
    split <;> simp [vonMangoldt_nonneg]
  have hs : |∑ t ∈ S, f t| ≤ 2 * Real.sqrt x * (Real.log x)^2 := by
    rw [abs_of_nonneg (sum_nonneg fun t _ => (hf t).1)]
    exact (sum_le_sum fun t _ => (hf t).2).trans (nonunits hx hN hq hqx)
  have hp : (v.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hv).ne'
  have he :
      (∑ t ∈ range (N + 1), vonMangoldt t * atom a q v t) - (N : ℝ) / q.totient =
      (v.totient : ℝ) / q.totient *
        (((∑ t ∈ range (N + 1), f t) - (N : ℝ) / v.totient) - ∑ t ∈ S, f t) := by
    rw [sub_right_comm (∑ t ∈ range (N + 1), f t), mul_sub,
      show (v.totient : ℝ) / q.totient * ((N : ℝ) / v.totient) = (N : ℝ) / q.totient
        by rw [div_mul_div_comm, mul_comm (q.totient : ℝ), mul_div_mul_left _ _ hp]]
    congr 1
    unfold S
    rw [sum_filter, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    by_cases hc : t.Coprime q
    · rw [atom, ite_eq_left hc, ite_eq_right (not_not.mpr hc), sub_zero]
      exact mul_left_comm _ _ _
    · rw [atom, ite_eq_right hc, ite_eq_left hc, sub_self, mul_zero, mul_zero]
  rw [he, abs_mul, abs_of_nonneg (show 0 ≤ (v.totient : ℝ) / q.totient by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr := hpr (a := a) hx hN hv ((Nat.le_of_dvd hq hd).trans hqx) (ha.of_dvd_left hd)
  refine (abs_sub _ _).trans ((add_le_add hr hs).trans ?_)
  exact le_of_eq (by ring)

end
end TDAP.Low
