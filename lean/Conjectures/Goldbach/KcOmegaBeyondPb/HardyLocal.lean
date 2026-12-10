import Mathlib
import Conjectures.Goldbach.KcOmegaSieveBeyondPb.Sieve
import Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB

/-!
# Hardy-Ramanujan induction on squarefree cofactors (via `MertensB`, zero `Erdos.P12` collision)

Adapts the Mertens key inequality and Hardy-Ramanujan sieve induction using
`KcOmegaMertensSmooth.MertensB` so it composes cleanly alongside `KcOmegaSatheShift`.
-/

namespace KcBeyondPb.Sieve

noncomputable section

open Finset

theorem inv_sq_shift (D t : ℝ) (hD : 0 < D) (ht0 : 0 ≤ t) (ht : 2 * t ≤ D) :
    1 / (D - t) ^ 2 ≤ (1 + 6 * t / D) / D ^ 2 := by
  have hDt : 0 < D - t := by linarith
  rw [div_le_div_iff₀ (pow_pos hDt 2) (pow_pos hD 2)]
  have h6 : (1 + 6 * t / D) = (D + 6 * t) / D := by field_simp
  rw [h6, div_mul_eq_mul_div, le_div_iff₀ hD]
  nlinarith [mul_nonneg (mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ D - 2 * t))
    (by linarith : (0 : ℝ) ≤ 4 * D - 3 * t)]

theorem log_sixteen_gt : (2 : ℝ) < Real.log 16 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos 1]

theorem key_ineq : ∃ c : ℝ, 1 ≤ c ∧ ∀ Y : ℕ,
    ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y),
      (1 + 1 / ((l : ℝ) - 2)) / (l : ℝ) / (Real.log (((Y / l : ℕ) : ℝ) + 16)) ^ 2
    ≤ (Real.log (Real.log ((Y : ℝ) + 16)) + c) / (Real.log ((Y : ℝ) + 16)) ^ 2 := by
  obtain ⟨C1, hC1, h1⟩ := Erdos12Proof.prime_reciprocal_error_bound
  obtain ⟨C2, hC2, h2⟩ := Erdos12Proof.prime_log_reciprocal_bound
  refine ⟨C1 + 6 + 12 * C2 + 1, by linarith, fun Y => ?_⟩
  have hYn : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg Y
  have hD2 : 2 < Real.log ((Y : ℝ) + 16) := by
    have h16 := log_sixteen_gt
    have : Real.log 16 ≤ Real.log ((Y : ℝ) + 16) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hD0 : 0 < Real.log ((Y : ℝ) + 16) := by linarith
  have hlogD : 0 ≤ Real.log (Real.log ((Y : ℝ) + 16)) := Real.log_nonneg (by linarith)
  have hterm : ∀ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y),
      (1 + 1 / ((l : ℝ) - 2)) / (l : ℝ) / (Real.log (((Y / l : ℕ) : ℝ) + 16)) ^ 2
      ≤ (1 / (l : ℝ) + 3 * (((l : ℝ) ^ 2)⁻¹) + 12 / Real.log ((Y : ℝ) + 16) * (Real.log l / l)) /
          (Real.log ((Y : ℝ) + 16)) ^ 2 := by
    intro l hl
    obtain ⟨_, hlP, hl2, hlY⟩ := Finset.mem_filter.mp hl
    have hl3 : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
    have hlpos : (0 : ℝ) < (l : ℝ) := by linarith
    have hlog_l0 : 0 ≤ Real.log (l : ℝ) := Real.log_nonneg (by linarith)
    have hlogl : 2 * Real.log (l : ℝ) ≤ Real.log ((Y : ℝ) + 16) := by
      have h3 : ((l : ℝ)) ^ 2 ≤ (Y : ℝ) + 16 := by
        have h4 : ((l * l : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hlY
        push_cast at h4; nlinarith
      calc 2 * Real.log (l : ℝ) = Real.log ((l : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log ((Y : ℝ) + 16) := Real.log_le_log (by positivity) h3
    have hfl : ((Y : ℝ) + 16) / (l : ℝ) ≤ ((Y / l : ℕ) : ℝ) + 16 := by
      rw [div_le_iff₀ hlpos]
      have h3 : Y < (Y / l + 1) * l := by
        have h4 := Nat.div_add_mod Y l; have h5 := Nat.mod_lt Y hlP.pos; nlinarith
      have h3r : (Y : ℝ) < (((Y / l : ℕ) : ℝ) + 1) * (l : ℝ) := by exact_mod_cast h3
      nlinarith
    have hlogfl : Real.log ((Y : ℝ) + 16) - Real.log (l : ℝ) ≤ Real.log (((Y / l : ℕ) : ℝ) + 16) := by
      calc Real.log ((Y : ℝ) + 16) - Real.log (l : ℝ) = Real.log (((Y : ℝ) + 16) / (l : ℝ)) := by
            rw [Real.log_div (by linarith) hlpos.ne']
        _ ≤ _ := Real.log_le_log (by positivity) hfl
    have hDt : 0 < Real.log ((Y : ℝ) + 16) - Real.log (l : ℝ) := by linarith
    have h3 : 1 / (Real.log (((Y / l : ℕ) : ℝ) + 16)) ^ 2 ≤
        1 / (Real.log ((Y : ℝ) + 16) - Real.log (l : ℝ)) ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hDt 2) (pow_le_pow_left₀ hDt.le hlogfl 2)
    have h4 := inv_sq_shift (Real.log ((Y : ℝ) + 16)) (Real.log l) hD0 hlog_l0 hlogl
    have hu3 : 1 / (l : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hl3
    have hu0 : 0 < 1 / (l : ℝ) := by positivity
    have h5 : (1 + 1 / ((l : ℝ) - 2)) / (l : ℝ) ≤ 1 / (l : ℝ) + 3 * (1 / (l : ℝ)) ^ 2 := by
      have h6 : 1 / ((l : ℝ) - 2) ≤ 3 / (l : ℝ) := by rw [div_le_div_iff₀ (by linarith) hlpos]; linarith
      have e : (1 + 1 / ((l : ℝ) - 2)) / (l : ℝ) = 1 / (l : ℝ) + (1 / ((l : ℝ) - 2)) / (l : ℝ) := by ring
      rw [e]
      have h7 : (1 / ((l : ℝ) - 2)) / (l : ℝ) ≤ (3 / (l : ℝ)) / (l : ℝ) :=
        div_le_div_of_nonneg_right h6 hlpos.le
      have e2 : (3 / (l : ℝ)) / (l : ℝ) = 3 * (1 / (l : ℝ)) ^ 2 := by field_simp
      linarith
    have hX0 : 0 ≤ (1 + 1 / ((l : ℝ) - 2)) / (l : ℝ) :=
      div_nonneg (by have : (0 : ℝ) ≤ 1 / ((l : ℝ) - 2) := div_nonneg zero_le_one (by linarith); linarith) hlpos.le
    have hDsq : 0 < (Real.log ((Y : ℝ) + 16)) ^ 2 := pow_pos hD0 2
    have ht6 : 0 ≤ 6 * Real.log (l : ℝ) / Real.log ((Y : ℝ) + 16) := by positivity
    calc (1 + 1 / ((l : ℝ) - 2)) / (l : ℝ) / (Real.log (((Y / l : ℕ) : ℝ) + 16)) ^ 2
        = (1 + 1 / ((l : ℝ) - 2)) / (l : ℝ) * (1 / (Real.log (((Y / l : ℕ) : ℝ) + 16)) ^ 2) := by ring
      _ ≤ (1 + 1 / ((l : ℝ) - 2)) / (l : ℝ) *
            ((1 + 6 * Real.log (l : ℝ) / Real.log ((Y : ℝ) + 16)) / (Real.log ((Y : ℝ) + 16)) ^ 2) :=
          mul_le_mul_of_nonneg_left (h3.trans h4) hX0
      _ ≤ (1 / (l : ℝ) + 3 * (1 / (l : ℝ)) ^ 2) *
            ((1 + 6 * Real.log (l : ℝ) / Real.log ((Y : ℝ) + 16)) / (Real.log ((Y : ℝ) + 16)) ^ 2) :=
          mul_le_mul_of_nonneg_right h5 (div_nonneg (by linarith) hDsq.le)
      _ = ((1 / (l : ℝ) + 3 * (1 / (l : ℝ)) ^ 2) *
            (1 + 6 * Real.log (l : ℝ) / Real.log ((Y : ℝ) + 16))) / (Real.log ((Y : ℝ) + 16)) ^ 2 := by ring
      _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ hDsq.le
          have e3 : 12 / Real.log ((Y : ℝ) + 16) * (Real.log l / l) =
              12 * (1 / (l : ℝ)) * (Real.log (l : ℝ) / Real.log ((Y : ℝ) + 16)) := by field_simp
          have e4 : ((l : ℝ) ^ 2)⁻¹ = (1 / (l : ℝ)) ^ 2 := by field_simp
          have e5 : 6 * Real.log (l : ℝ) / Real.log ((Y : ℝ) + 16) =
              6 * (Real.log (l : ℝ) / Real.log ((Y : ℝ) + 16)) := by ring
          rw [e3, e4, e5]
          have hw0 : 0 ≤ Real.log (l : ℝ) / Real.log ((Y : ℝ) + 16) := by positivity
          nlinarith [mul_nonneg hw0 hu0.le, mul_nonneg (mul_nonneg hw0 hu0.le)
            (by linarith : (0 : ℝ) ≤ 1 / 3 - 1 / (l : ℝ))]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_div] at hsum
  refine hsum.trans (div_le_div_of_nonneg_right ?_ (pow_pos hD0 2).le)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  by_cases hY2 : 2 ≤ Y
  · have hY2r : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY2
    have hlogY : 0 < Real.log (Y : ℝ) := Real.log_pos (by linarith)
    have hlogYD : Real.log (Y : ℝ) ≤ Real.log ((Y : ℝ) + 16) := Real.log_le_log (by linarith) (by linarith)
    have hA : ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y),
        1 / (l : ℝ) ≤ Real.log (Real.log ((Y : ℝ) + 16)) + C1 := by
      have hle : ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y),
          1 / (l : ℝ) ≤ Erdos12Proof.primeReciprocalSum (Y : ℝ) := by
        unfold Erdos12Proof.primeReciprocalSum
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro l hl
          obtain ⟨hlI, hlP, -, -⟩ := Finset.mem_filter.mp hl
          rw [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast]
          exact ⟨⟨hlP.pos, (Finset.mem_Icc.mp hlI).2⟩, hlP⟩
        · intro _ _ _; positivity
      have h3 := (abs_le.mp (h1 (Y : ℝ) hY2r)).2
      have h4 : Real.log (Real.log (Y : ℝ)) ≤ Real.log (Real.log ((Y : ℝ) + 16)) :=
        Real.log_le_log hlogY hlogYD
      linarith
    have hB : ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y),
        Real.log (l : ℝ) / (l : ℝ) ≤ C2 * Real.log ((Y : ℝ) + 16) := by
      have hle : ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y),
          Real.log (l : ℝ) / (l : ℝ) ≤ Erdos12Proof.primeLogReciprocalSum (Y : ℝ) := by
        unfold Erdos12Proof.primeLogReciprocalSum
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro l hl
          obtain ⟨hlI, hlP, -, -⟩ := Finset.mem_filter.mp hl
          rw [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast]
          exact ⟨⟨hlP.pos, (Finset.mem_Icc.mp hlI).2⟩, hlP⟩
        · intro l hl _
          have hlP := (Finset.mem_filter.mp hl).2
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast hlP.one_le)) (Nat.cast_nonneg l)
      have h3 := h2 (Y : ℝ) hY2r
      have h4 : C2 * Real.log (Y : ℝ) ≤ C2 * Real.log ((Y : ℝ) + 16) :=
        mul_le_mul_of_nonneg_left hlogYD hC2.le
      linarith
    have hS : ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y),
        (((l : ℝ) ^ 2)⁻¹) ≤ 2 := by
      have h3 := sum_Ioo_inv_sq_le (α := ℝ) 0 (Y + 1)
      have h4 : ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y),
          (((l : ℝ) ^ 2)⁻¹) ≤ ∑ i ∈ Finset.Ioo 0 (Y + 1), (((i : ℝ) ^ 2)⁻¹) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro l hl; have hlI := Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1; rw [Finset.mem_Ioo]; omega
        · intro _ _ _; positivity
      norm_num at h3; linarith
    have hB2 : 12 / Real.log ((Y : ℝ) + 16) *
        ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y),
          Real.log (l : ℝ) / (l : ℝ) ≤ 12 * C2 := by
      calc _ ≤ 12 / Real.log ((Y : ℝ) + 16) * (C2 * Real.log ((Y : ℝ) + 16)) :=
            mul_le_mul_of_nonneg_left hB (by positivity)
        _ = 12 * C2 := by field_simp
    linarith
  · have hempty : (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro l hl; have := (Finset.mem_Icc.mp hl).2; rintro ⟨-, h3, -⟩; omega
    rw [hempty]; simp only [Finset.sum_empty, mul_zero, add_zero]; linarith

/-- squarefree `m` up to `Y` with `k` prime factors, coprime to `b`, with `|a m + b|` prime -/
def Nf (b : ℤ) (a k Y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Y).filter (fun m : ℕ => Squarefree m ∧ m.primeFactors.card = k ∧
    Nat.Coprime m b.natAbs ∧ ((a : ℤ) * (m : ℤ) + b).natAbs.Prime)

theorem Nf_rec (b : ℤ) (a k Y : ℕ) :
    k * (Nf b a (k + 1) Y).card ≤
      ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ ¬ l ∣ b.natAbs ∧ l * l ≤ Y),
        (Nf b (a * l) k (Y / l)).card := by
  classical
  have h1 : ∀ m ∈ Nf b a (k + 1) Y, k ≤ (((Finset.Icc 1 Y).filter
      (fun l : ℕ => l.Prime ∧ ¬ l ∣ b.natAbs ∧ l * l ≤ Y)).filter (fun l => l ∣ m)).card := by
    intro m hm
    obtain ⟨hmI, _, hmk, hmcop, _⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmY⟩ := Finset.mem_Icc.mp hmI
    have hsub : m.primeFactors.filter (fun l => l * l ≤ Y) ⊆
        ((Finset.Icc 1 Y).filter
          (fun l : ℕ => l.Prime ∧ ¬ l ∣ b.natAbs ∧ l * l ≤ Y)).filter (fun l => l ∣ m) := by
      intro l hl
      obtain ⟨hlm, hlY⟩ := Finset.mem_filter.mp hl
      have hlP := Nat.prime_of_mem_primeFactors hlm
      have hld := Nat.dvd_of_mem_primeFactors hlm
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hlP.one_le, (Nat.le_of_dvd (by omega) hld).trans hmY⟩, hlP, ?_, hlY⟩, hld⟩
      intro hlb
      have h3 : l ∣ Nat.gcd m b.natAbs := Nat.dvd_gcd hld hlb
      rw [hmcop] at h3; exact hlP.one_lt.ne' (Nat.dvd_one.mp h3)
    have hbig : (m.primeFactors.filter (fun l => ¬ l * l ≤ Y)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro l1 hl1 l2 hl2
      obtain ⟨h1m, h1Y⟩ := Finset.mem_filter.mp hl1
      obtain ⟨h2m, h2Y⟩ := Finset.mem_filter.mp hl2
      by_contra hne
      have hP1 := Nat.prime_of_mem_primeFactors h1m
      have hP2 := Nat.prime_of_mem_primeFactors h2m
      have hcop : Nat.Coprime l1 l2 := (Nat.coprime_primes hP1 hP2).mpr hne
      have hd : l1 * l2 ∣ m := hcop.mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors h1m) (Nat.dvd_of_mem_primeFactors h2m)
      have hle : l1 * l2 ≤ Y := (Nat.le_of_dvd (by omega) hd).trans hmY
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have h4 : l1 * l1 ≤ l1 * l2 := Nat.mul_le_mul_left l1 h.le; omega
      · have h4 : l2 * l2 ≤ l1 * l2 := Nat.mul_le_mul_right l2 h.le; omega
    have hsplit := Finset.card_filter_add_card_filter_not (s := m.primeFactors) (fun l => l * l ≤ Y)
    have h5 := Finset.card_le_card hsub
    omega
  have h2 : ∑ m ∈ Nf b a (k + 1) Y, (((Finset.Icc 1 Y).filter
      (fun l : ℕ => l.Prime ∧ ¬ l ∣ b.natAbs ∧ l * l ≤ Y)).filter (fun l => l ∣ m)).card =
      ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ ¬ l ∣ b.natAbs ∧ l * l ≤ Y),
        ((Nf b a (k + 1) Y).filter (fun m => l ∣ m)).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have h3 : ∀ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ ¬ l ∣ b.natAbs ∧ l * l ≤ Y),
      ((Nf b a (k + 1) Y).filter (fun m => l ∣ m)).card ≤ (Nf b (a * l) k (Y / l)).card := by
    intro l hl
    obtain ⟨_, hlP, _, _⟩ := Finset.mem_filter.mp hl
    apply Finset.card_le_card_of_injOn (fun m => m / l)
    · intro m hm
      obtain ⟨hmS, hlm⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hm)
      obtain ⟨hmI, hmsq, hmk, hmcop, hmP⟩ := Finset.mem_filter.mp hmS
      obtain ⟨hm1, hmY⟩ := Finset.mem_Icc.mp hmI
      obtain ⟨m', rfl⟩ := hlm
      have hm'pos : 0 < m' := by
        rcases Nat.eq_zero_or_pos m' with h | h
        · subst h; simp at hm1
        · exact h
      have hdiv : l * m' / l = m' := Nat.mul_div_cancel_left m' hlP.pos
      rw [Finset.mem_coe]; change l * m' / l ∈ Nf b (a * l) k (Y / l); rw [hdiv]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm'pos, ?_⟩, ?_, ?_, ?_, ?_⟩
      · rw [Nat.le_div_iff_mul_le hlP.pos, Nat.mul_comm]; exact hmY
      · exact hmsq.squarefree_of_dvd (Dvd.intro_left l rfl)
      · have hlm' : ¬ l ∣ m' := by
          intro hd; obtain ⟨t, rfl⟩ := hd
          have h4 : l * l ∣ l * (l * t) := ⟨t, by ring⟩
          exact hlP.one_lt.ne' (Nat.isUnit_iff.mp (hmsq l h4))
        have hcop : Nat.Coprime l m' := (Nat.Prime.coprime_iff_not_dvd hlP).mpr hlm'
        rw [hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
          hlP.primeFactors, Finset.card_singleton] at hmk
        omega
      · exact Nat.Coprime.coprime_dvd_left (Dvd.intro_left l rfl) hmcop
      · have e : ((a * l : ℕ) : ℤ) * (m' : ℤ) + b = (a : ℤ) * ((l * m' : ℕ) : ℤ) + b := by push_cast; ring
        rw [e]; exact hmP
    · intro m1 hm1 m2 hm2 heq
      have hd1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hm1)).2
      have hd2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hm2)).2
      have heq' : m1 / l = m2 / l := heq
      calc m1 = m1 / l * l := (Nat.div_mul_cancel hd1).symm
        _ = m2 / l * l := by rw [heq']
        _ = m2 := Nat.div_mul_cancel hd2
  calc k * (Nf b a (k + 1) Y).card = ∑ _m ∈ Nf b a (k + 1) Y, k := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ m ∈ Nf b a (k + 1) Y, (((Finset.Icc 1 Y).filter
          (fun l : ℕ => l.Prime ∧ ¬ l ∣ b.natAbs ∧ l * l ≤ Y)).filter (fun l => l ∣ m)).card :=
        Finset.sum_le_sum h1
    _ = _ := h2
    _ ≤ _ := Finset.sum_le_sum h3

theorem Nf_one_le (b : ℤ) (a Y : ℕ) :
    (Nf b a 1 Y).card ≤ ((Finset.Icc 1 Y).filter
      (fun q : ℕ => q.Prime ∧ ((a : ℤ) * (q : ℤ) + b).natAbs.Prime)).card := by
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hmI, hmsq, hmk, _, hmP⟩ := Finset.mem_filter.mp hm
  refine Finset.mem_filter.mpr ⟨hmI, ?_, hmP⟩
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hmk
  have hm_eq : m = p := by
    have h3 := Nat.prod_primeFactors_of_squarefree hmsq
    rw [hp, Finset.prod_singleton] at h3; exact h3.symm
  have hpm : p ∈ m.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
  rw [hm_eq]; exact Nat.prime_of_mem_primeFactors hpm

theorem hardy (b : ℤ) (hb0 : b ≠ 0) (hbe : Even b) :
    ∃ K1 : ℝ, 0 < K1 ∧ ∃ c : ℝ, 1 ≤ c ∧ ∀ k a Y : ℕ, 1 ≤ a → Nat.Coprime a b.natAbs →
      ((Nf b a (k + 1) Y).card : ℝ) ≤ K1 * CentralSelberg.singular a * (Y : ℝ) /
        (Real.log ((Y : ℝ) + 16)) ^ 2 * (Real.log (Real.log ((Y : ℝ) + 16)) + c) ^ k /
          (k.factorial : ℝ) := by
  obtain ⟨K1, hK1, hS⟩ := KcSieve.two_linear_upper b hb0 hbe
  obtain ⟨c, hc, hKI⟩ := key_ineq
  have hpar2 : 2 ∣ b.natAbs := by obtain ⟨t, ht⟩ := hbe; exact ⟨t.natAbs, by omega⟩
  refine ⟨K1, hK1, c, hc, ?_⟩
  intro k
  induction k with
  | zero =>
    intro a Y ha hcop
    have h := hS a Y ha hcop
    have h1 : ((Nf b a 1 Y).card : ℝ) ≤ ((((Finset.Icc 1 Y).filter
        (fun q : ℕ => q.Prime ∧ ((a : ℤ) * (q : ℤ) + b).natAbs.Prime)).card : ℕ) : ℝ) := by
      exact_mod_cast Nf_one_le b a Y
    simp only [zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    exact h1.trans h
  | succ k ih =>
    intro a Y ha hcop
    have hYn : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg Y
    have h16 := log_sixteen_gt
    have hD2 : 2 < Real.log ((Y : ℝ) + 16) := by
      have : Real.log 16 ≤ Real.log ((Y : ℝ) + 16) := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hD0 : 0 < Real.log ((Y : ℝ) + 16) := by linarith
    have hLL0 : 0 ≤ Real.log (Real.log ((Y : ℝ) + 16)) := Real.log_nonneg (by linarith)
    have hsa := CentralSelberg.singular_one_le a
    have hW0 : 0 ≤ (Real.log (Real.log ((Y : ℝ) + 16)) + c) ^ k / (k.factorial : ℝ) :=
      div_nonneg (pow_nonneg (by linarith) k) (Nat.cast_nonneg _)
    have hrec : ((k + 1 : ℕ) : ℝ) * ((Nf b a (k + 1 + 1) Y).card : ℝ) ≤
        ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ ¬ l ∣ b.natAbs ∧ l * l ≤ Y),
          ((Nf b (a * l) (k + 1) (Y / l)).card : ℝ) := by
      exact_mod_cast Nf_rec b a (k + 1) Y
    have hterm : ∀ l ∈ (Finset.Icc 1 Y).filter
        (fun l : ℕ => l.Prime ∧ ¬ l ∣ b.natAbs ∧ l * l ≤ Y),
        ((Nf b (a * l) (k + 1) (Y / l)).card : ℝ) ≤
          K1 * CentralSelberg.singular a * (Y : ℝ) *
            ((Real.log (Real.log ((Y : ℝ) + 16)) + c) ^ k / (k.factorial : ℝ)) *
            ((1 + 1 / ((l : ℝ) - 2)) / (l : ℝ) / (Real.log (((Y / l : ℕ) : ℝ) + 16)) ^ 2) := by
      intro l hl
      obtain ⟨_, hlP, hlb, _⟩ := Finset.mem_filter.mp hl
      have hl2 : 2 < l := by
        rcases Nat.eq_or_lt_of_le hlP.two_le with h | h
        · exfalso; exact hlb (h ▸ hpar2)
        · exact h
      have hl3 : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
      have hcop' : Nat.Coprime (a * l) b.natAbs :=
        Nat.Coprime.mul_left hcop ((Nat.Prime.coprime_iff_not_dvd hlP).mpr hlb)
      have h1 := ih (a * l) (Y / l) (Nat.mul_pos ha hlP.pos) hcop'
      have hs1 := KcSieve.singular_mul_le a l (by omega) hlP.ne_zero
      rw [KcSieve.singular_prime l hlP hl2] at hs1
      have hg0 : (0 : ℝ) ≤ 1 + 1 / ((l : ℝ) - 2) := by
        have : (0 : ℝ) ≤ 1 / ((l : ℝ) - 2) := div_nonneg zero_le_one (by linarith)
        linarith
      have hcast : (((Y / l : ℕ) : ℝ)) ≤ (Y : ℝ) / (l : ℝ) := Nat.cast_div_le
      have hy'n : (0 : ℝ) ≤ ((Y / l : ℕ) : ℝ) := Nat.cast_nonneg _
      have hD'2 : 2 < Real.log (((Y / l : ℕ) : ℝ) + 16) := by
        have : Real.log 16 ≤ Real.log (((Y / l : ℕ) : ℝ) + 16) := Real.log_le_log (by norm_num) (by linarith)
        linarith
      have hD'0 : 0 < Real.log (((Y / l : ℕ) : ℝ) + 16) := by linarith
      have hyle : ((Y / l : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast Nat.div_le_self Y l
      have hDle : Real.log (((Y / l : ℕ) : ℝ) + 16) ≤ Real.log ((Y : ℝ) + 16) :=
        Real.log_le_log (by linarith) (by linarith)
      have hLLle : Real.log (Real.log (((Y / l : ℕ) : ℝ) + 16)) ≤
          Real.log (Real.log ((Y : ℝ) + 16)) := Real.log_le_log hD'0 hDle
      have hLL'0 : 0 ≤ Real.log (Real.log (((Y / l : ℕ) : ℝ) + 16)) := Real.log_nonneg (by linarith)
      have hpw : (Real.log (Real.log (((Y / l : ℕ) : ℝ) + 16)) + c) ^ k ≤
          (Real.log (Real.log ((Y : ℝ) + 16)) + c) ^ k :=
        pow_le_pow_left₀ (by linarith) (by linarith) k
      have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have hsal0 : (0 : ℝ) ≤ CentralSelberg.singular (a * l) := by
        have := CentralSelberg.singular_one_le (a * l); linarith
      calc ((Nf b (a * l) (k + 1) (Y / l)).card : ℝ)
          ≤ K1 * CentralSelberg.singular (a * l) * ((Y / l : ℕ) : ℝ) /
            (Real.log (((Y / l : ℕ) : ℝ) + 16)) ^ 2 *
            (Real.log (Real.log (((Y / l : ℕ) : ℝ) + 16)) + c) ^ k / (k.factorial : ℝ) := h1
        _ ≤ K1 * (CentralSelberg.singular a * (1 + 1 / ((l : ℝ) - 2))) * ((Y : ℝ) / (l : ℝ)) /
            (Real.log (((Y / l : ℕ) : ℝ) + 16)) ^ 2 *
            (Real.log (Real.log ((Y : ℝ) + 16)) + c) ^ k / (k.factorial : ℝ) := by gcongr
        _ = _ := by field_simp
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum
    have hsub : ∑ l ∈ (Finset.Icc 1 Y).filter
        (fun l : ℕ => l.Prime ∧ ¬ l ∣ b.natAbs ∧ l * l ≤ Y),
          ((1 + 1 / ((l : ℝ) - 2)) / (l : ℝ) / (Real.log (((Y / l : ℕ) : ℝ) + 16)) ^ 2) ≤
        ∑ l ∈ (Finset.Icc 1 Y).filter (fun l : ℕ => l.Prime ∧ 2 < l ∧ l * l ≤ Y),
          ((1 + 1 / ((l : ℝ) - 2)) / (l : ℝ) / (Real.log (((Y / l : ℕ) : ℝ) + 16)) ^ 2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro l hl
        obtain ⟨hlI, hlP, hlb, hlY⟩ := Finset.mem_filter.mp hl
        refine Finset.mem_filter.mpr ⟨hlI, hlP, ?_, hlY⟩
        rcases Nat.eq_or_lt_of_le hlP.two_le with h | h
        · exfalso; exact hlb (h ▸ hpar2)
        · exact h
      · intro l hl _
        obtain ⟨_, _, hl2, _⟩ := Finset.mem_filter.mp hl
        have hl3 : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
        have : (0 : ℝ) ≤ 1 / ((l : ℝ) - 2) := div_nonneg zero_le_one (by linarith)
        exact div_nonneg (div_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    have hKI' := hKI Y
    have hpre : (0 : ℝ) ≤ K1 * CentralSelberg.singular a * (Y : ℝ) *
        ((Real.log (Real.log ((Y : ℝ) + 16)) + c) ^ k / (k.factorial : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hK1.le (by linarith)) hYn) hW0
    have hkey : ((k + 1 : ℕ) : ℝ) * ((Nf b a (k + 1 + 1) Y).card : ℝ) ≤
        K1 * CentralSelberg.singular a * (Y : ℝ) *
          ((Real.log (Real.log ((Y : ℝ) + 16)) + c) ^ k / (k.factorial : ℝ)) *
          ((Real.log (Real.log ((Y : ℝ) + 16)) + c) / (Real.log ((Y : ℝ) + 16)) ^ 2) :=
      hrec.trans (hsum.trans (mul_le_mul_of_nonneg_left (hsub.trans hKI') hpre))
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hEq : K1 * CentralSelberg.singular a * (Y : ℝ) / (Real.log ((Y : ℝ) + 16)) ^ 2 *
        (Real.log (Real.log ((Y : ℝ) + 16)) + c) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ) =
        (K1 * CentralSelberg.singular a * (Y : ℝ) *
          ((Real.log (Real.log ((Y : ℝ) + 16)) + c) ^ k / (k.factorial : ℝ)) *
          ((Real.log (Real.log ((Y : ℝ) + 16)) + c) / (Real.log ((Y : ℝ) + 16)) ^ 2)) /
            ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    rw [hEq, le_div_iff₀ hk1]; linarith

end
end KcBeyondPb.Sieve
