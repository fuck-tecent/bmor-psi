import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.ModsB12
import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.ModsB22
import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.ModsB33

noncomputable section

namespace FinalAssembly64
open Finset

private theorem effMod64_upper {q a y : ℕ} (hq : ScanData64.EffMod64 q)
    (ha : a < q) (hc : a.Coprime q) (hy : 4000000000 ≤ y) :
    B6f45.Grid.psi q a y - (y : ℝ) / (q.totient : ℝ) ≤
      (y : ℝ) / (840 * Real.log ((2 * y + 1 : ℕ) : ℝ)) := by
  by_cases htail : AnalyticTail64.Xcut64 q ≤ y
  · exact AnalyticTail64.tail_upper_64 hq hc htail
  · have hle : y ≤ AnalyticTail64.Xcut64 q := by omega
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact GridCheck64.mod_ok_17 ha hc y hy hle
    · exact GridCheck64.mod_ok_19 ha hc y hy hle
    · exact GridCheck64.mod_ok_21 ha hc y hy hle
    · exact GridCheck64.mod_ok_23 ha hc y hy hle
    · exact GridCheck64.mod_ok_25 ha hc y hy hle
    · exact GridCheck64.mod_ok_27 ha hc y hy hle
    · exact GridCheck64.mod_ok_29 ha hc y hy hle
    · exact GridCheck64.mod_ok_31 ha hc y hy hle
    · exact GridCheck64.mod_ok_32 ha hc y hy hle
    · exact GridCheck64.mod_ok_33 ha hc y hy hle
    · exact GridCheck64.mod_ok_35 ha hc y hy hle
    · exact GridCheck64.mod_ok_36 ha hc y hy hle
    · exact GridCheck64.mod_ok_37 ha hc y hy hle
    · exact GridCheck64.mod_ok_39 ha hc y hy hle
    · exact GridCheck64.mod_ok_40 ha hc y hy hle
    · exact GridCheck64.mod_ok_41 ha hc y hy hle
    · exact GridCheck64.mod_ok_43 ha hc y hy hle
    · exact GridCheck64.mod_ok_44 ha hc y hy hle
    · exact GridCheck64.mod_ok_45 ha hc y hy hle
    · exact GridCheck64.mod_ok_47 ha hc y hy hle
    · exact GridCheck64.mod_ok_48 ha hc y hy hle
    · exact GridCheck64.mod_ok_49 ha hc y hy hle
    · exact GridCheck64.mod_ok_51 ha hc y hy hle
    · exact GridCheck64.mod_ok_52 ha hc y hy hle
    · exact GridCheck64.mod_ok_53 ha hc y hy hle
    · exact GridCheck64.mod_ok_55 ha hc y hy hle
    · exact GridCheck64.mod_ok_56 ha hc y hy hle
    · exact GridCheck64.mod_ok_57 ha hc y hy hle
    · exact GridCheck64.mod_ok_59 ha hc y hy hle
    · exact GridCheck64.mod_ok_60 ha hc y hy hle
    · exact GridCheck64.mod_ok_61 ha hc y hy hle
    · exact GridCheck64.mod_ok_63 ha hc y hy hle
    · exact GridCheck64.mod_ok_64 ha hc y hy hle
    · exact GridCheck64.mod_ok_65 ha hc y hy hle
    · exact GridCheck64.mod_ok_67 ha hc y hy hle
    · exact GridCheck64.mod_ok_68 ha hc y hy hle
    · exact GridCheck64.mod_ok_69 ha hc y hy hle
    · exact GridCheck64.mod_ok_71 ha hc y hy hle
    · exact GridCheck64.mod_ok_72 ha hc y hy hle
    · exact GridCheck64.mod_ok_73 ha hc y hy hle
    · exact GridCheck64.mod_ok_75 ha hc y hy hle
    · exact GridCheck64.mod_ok_76 ha hc y hy hle
    · exact GridCheck64.mod_ok_77 ha hc y hy hle
    · exact GridCheck64.mod_ok_79 ha hc y hy hle
    · exact GridCheck64.mod_ok_80 ha hc y hy hle
    · exact GridCheck64.mod_ok_81 ha hc y hy hle
    · exact GridCheck64.mod_ok_83 ha hc y hy hle
    · exact GridCheck64.mod_ok_84 ha hc y hy hle
    · exact GridCheck64.mod_ok_85 ha hc y hy hle
    · exact GridCheck64.mod_ok_87 ha hc y hy hle
    · exact GridCheck64.mod_ok_88 ha hc y hy hle
    · exact GridCheck64.mod_ok_89 ha hc y hy hle
    · exact GridCheck64.mod_ok_91 ha hc y hy hle
    · exact GridCheck64.mod_ok_92 ha hc y hy hle
    · exact GridCheck64.mod_ok_93 ha hc y hy hle
    · exact GridCheck64.mod_ok_95 ha hc y hy hle
    · exact GridCheck64.mod_ok_96 ha hc y hy hle
    · exact GridCheck64.mod_ok_97 ha hc y hy hle
    · exact GridCheck64.mod_ok_99 ha hc y hy hle
    · exact GridCheck64.mod_ok_100 ha hc y hy hle
    · exact GridCheck64.mod_ok_101 ha hc y hy hle
    · exact GridCheck64.mod_ok_103 ha hc y hy hle
    · exact GridCheck64.mod_ok_104 ha hc y hy hle
    · exact GridCheck64.mod_ok_105 ha hc y hy hle

private theorem psi_two_mul_odd_le {m a y : ℕ} :
    B6f45.Grid.psi (2 * m) a y ≤ B6f45.Grid.psi m (a % m) y := by
  unfold B6f45.Grid.psi
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
  refine ⟨hk.1, ?_⟩
  have h1 := congrArg (· % m) hk.2
  have hmod : ∀ n, (n % (2 * m)) % m = n % m := fun n => Nat.mod_mod_of_dvd n (dvd_mul_left m 2)
  rw [hmod, hmod] at h1
  rwa [Nat.mod_mod]

private theorem totient_two_mul_odd {m : ℕ} (hm : m % 2 = 1) :
    (2 * m).totient = m.totient := by
  have hcop : Nat.Coprime 2 m := by rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr hm
  rw [Nat.totient_mul hcop, Nat.totient_two, Nat.one_mul]

private theorem half_upper_to_x3 {x1 x2 x3 : ℕ} (hx1 : 1 ≤ x1) (hx3 : 8000000000 ≤ x3)
    (hb : B6f45.Grid.psi x1 x2 (x3 / 2) - ((x3 / 2 : ℕ) : ℝ) / (x1.totient : ℝ) ≤
      ((x3 / 2 : ℕ) : ℝ) / (840 * Real.log ((2 * (x3 / 2) + 1 : ℕ) : ℝ))) :
    ∑ x10 ∈ Finset.range (x3 / (2 : ℕ) + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 -
      ↑x3 / ((2 : ℝ) * ↑x1.totient) ≤ ↑x3 / ((1680 : ℝ) * Real.log ↑x3) := by
  set y := x3 / 2
  have h2y_le : (2 : ℝ) * (y : ℝ) ≤ (x3 : ℝ) := by exact_mod_cast (show 2 * y ≤ x3 by omega)
  have hx3_le : (x3 : ℝ) ≤ ((2 * y + 1 : ℕ) : ℝ) := by exact_mod_cast (show x3 ≤ 2 * y + 1 by omega)
  have hx3_gt1 : (1 : ℝ) < (x3 : ℝ) := by exact_mod_cast (show 1 < x3 by omega)
  have hlogx3_pos : (0 : ℝ) < Real.log (x3 : ℝ) := Real.log_pos hx3_gt1
  have hlog_le : Real.log (x3 : ℝ) ≤ Real.log ((2 * y + 1 : ℕ) : ℝ) := Real.log_le_log (by linarith) hx3_le
  have hlog2y1_pos : (0 : ℝ) < Real.log ((2 * y + 1 : ℕ) : ℝ) := lt_of_lt_of_le hlogx3_pos hlog_le
  have hphi_pos : (0 : ℝ) < (x1.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hmain : (y : ℝ) / (x1.totient : ℝ) ≤ (x3 : ℝ) / ((2 : ℝ) * (x1.totient : ℝ)) := by
    rw [div_le_div_iff₀ hphi_pos (by positivity)]; nlinarith
  have herr : (y : ℝ) / (840 * Real.log ((2 * y + 1 : ℕ) : ℝ)) ≤ (x3 : ℝ) / ((1680 : ℝ) * Real.log (x3 : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  unfold B6f45.Grid.psi at hb
  linarith

theorem main_proof : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (30 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → ∑ x10 ∈ Finset.range (x3 / (2 : ℕ) + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ((2 : ℝ) * ↑x1.totient) ≤ ↑x3 / ((1680 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 _ hx1_105 hx1_30 hx2_lt hx2_cop hx3_8e9
  apply half_upper_to_x3 (by omega) hx3_8e9
  have hy4 : 4000000000 ≤ x3 / 2 := by omega
  by_cases hmod4 : x1 % 4 = 2
  · set m := x1 / 2
    have hx1_eq : x1 = 2 * m := by omega
    have hm_odd : m % 2 = 1 := by omega
    have hm_eff : ScanData64.EffMod64 m := by unfold ScanData64.EffMod64; omega
    have hm_pos : 0 < m := by omega
    have hcop_x2m : x2.Coprime m := hx2_cop.coprime_dvd_right (by rw [hx1_eq]; exact dvd_mul_left m 2)
    have hcop_m : (x2 % m).Coprime m := by
      unfold Nat.Coprime at hcop_x2m ⊢
      rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact hcop_x2m
    have hpsi := psi_two_mul_odd_le (m := m) (a := x2) (y := x3 / 2)
    have htot := totient_two_mul_odd hm_odd
    have hup := effMod64_upper hm_eff (Nat.mod_lt x2 hm_pos) hcop_m hy4
    rw [hx1_eq, htot]
    linarith
  · have hq : ScanData64.EffMod64 x1 := by unfold ScanData64.EffMod64; omega
    exact effMod64_upper hq hx2_lt hx2_cop hy4

end FinalAssembly64

end

theorem Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (30 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → ∑ x10 ∈ Finset.range (x3 / (2 : ℕ) + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ((2 : ℝ) * ↑x1.totient) ≤ ↑x3 / ((1680 : ℝ) * Real.log ↑x3)) :=
  FinalAssembly64.main_proof
