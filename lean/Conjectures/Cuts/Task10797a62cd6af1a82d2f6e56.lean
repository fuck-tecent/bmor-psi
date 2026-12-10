import Mathlib
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Main
import Conjectures.Cuts.Task4ebebaabe61f88e59ca9776b
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M1Upper
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt6656Mods1
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt6656Mods2
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt8192Mods1
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt8192Mods2
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt10240Mods1
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt10240Mods2
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt13312Mods1
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt13312Mods2
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt14336Mods1
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt14336Mods2
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt19456Mods1
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt19456Mods2
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt19456Mods3
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt24576Mods1
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.Bkt24576Mods2

noncomputable section
namespace BmorTaskGlue

theorem range_bound (q a n : ℕ) (hq_lo : 68 ≤ q) (hq_hi : q ≤ 105) (ha : a < q) (hc : a.Coprime q) (hn8 : 8000000000 ≤ n) :
    |∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k - (n : ℝ) / (q.totient : ℝ)| ≤ (n : ℝ) / ((840 : ℝ) * Real.log (n : ℝ)) := by
  by_cases hn_lo : n ≤ 10000000000
  · exact Bmor10797aUpper.low_band q a n hq_lo hq_hi ha hc hn8 hn_lo
  by_cases hn_up : Bmor10797aUpper.upperTail q ≤ n
  · exact Bmor10797aUpper.beyond q a n hq_lo hq_hi hc hn_up
  have hgt : 10000000000 < n := Nat.lt_of_not_ge hn_lo
  have hlt : n < Bmor10797aUpper.upperTail q := Nat.lt_of_not_ge hn_up
  change |Bmor10797aCore.Grid.psi q a n - (n : ℝ) / (q.totient : ℝ)| ≤ (n : ℝ) / ((840 : ℝ) * Real.log (n : ℝ))
  have hcases : q = 68 ∨ q = 69 ∨ q = 70 ∨ q = 71 ∨ q = 72 ∨ q = 73 ∨ q = 74 ∨ q = 75 ∨ q = 76 ∨ q = 77 ∨ q = 78 ∨ q = 79 ∨ q = 80 ∨ q = 81 ∨ q = 82 ∨ q = 83 ∨ q = 84 ∨ q = 85 ∨ q = 86 ∨ q = 87 ∨ q = 88 ∨ q = 89 ∨ q = 90 ∨ q = 91 ∨ q = 92 ∨ q = 93 ∨ q = 94 ∨ q = 95 ∨ q = 96 ∨ q = 97 ∨ q = 98 ∨ q = 99 ∨ q = 100 ∨ q = 101 ∨ q = 102 ∨ q = 103 ∨ q = 104 ∨ q = 105 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have htu : Bmor10797aUpper.upperTail 68 = 985000000000 := by decide
    rw [htu] at hlt
    have hm := mod_68_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 69 = 978000000000 := by decide
    rw [htu] at hlt
    have hm := mod_69_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 70 = 903000000000 := by decide
    rw [htu] at hlt
    exact Bmor10797aCore.Parity.of_odd_mid_resv (m := 35) (by decide) (by decide : 903000000000 ≤ 2000000000000) (fun a' ha' hc' n' hn1' hn2' => mod_35_mid a' n' ha' hc' hn1' hn2') a n ha hc hgt hlt
  ·
    have htu : Bmor10797aUpper.upperTail 71 = 1104000000000 := by decide
    rw [htu] at hlt
    have hm := mod_71_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 72 = 1061000000000 := by decide
    rw [htu] at hlt
    have hm := mod_72_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 73 = 1109000000000 := by decide
    rw [htu] at hlt
    have hm := mod_73_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 74 = 1005000000000 := by decide
    rw [htu] at hlt
    exact Bmor10797aCore.Parity.of_odd_mid_resv (m := 37) (by decide) (by decide : 1005000000000 ≤ 2000000000000) (fun a' ha' hc' n' hn1' hn2' => mod_37_mid a' n' ha' hc' hn1' hn2') a n ha hc hgt hlt
  ·
    have htu : Bmor10797aUpper.upperTail 75 = 1012000000000 := by decide
    rw [htu] at hlt
    have hm := mod_75_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 76 = 995000000000 := by decide
    rw [htu] at hlt
    have hm := mod_76_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 77 = 1001000000000 := by decide
    rw [htu] at hlt
    have hm := mod_77_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 78 = 922000000000 := by decide
    rw [htu] at hlt
    exact Bmor10797aCore.Parity.of_odd_mid_resv (m := 39) (by decide) (by decide : 922000000000 ≤ 2000000000000) (fun a' ha' hc' n' hn1' hn2' => mod_39_mid a' n' ha' hc' hn1' hn2') a n ha hc hgt hlt
  ·
    have htu : Bmor10797aUpper.upperTail 79 = 1126000000000 := by decide
    rw [htu] at hlt
    have hm := mod_79_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 80 = 1064000000000 := by decide
    rw [htu] at hlt
    have hm := mod_80_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 81 = 1067000000000 := by decide
    rw [htu] at hlt
    have hm := mod_81_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 82 = 1016000000000 := by decide
    rw [htu] at hlt
    exact Bmor10797aCore.Parity.of_odd_mid_resv (m := 41) (by decide) (by decide : 1016000000000 ≤ 2000000000000) (fun a' ha' hc' n' hn1' hn2' => mod_41_mid a' n' ha' hc' hn1' hn2') a n ha hc hgt hlt
  ·
    have htu : Bmor10797aUpper.upperTail 83 = 1136000000000 := by decide
    rw [htu] at hlt
    have hm := mod_83_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 84 = 1088000000000 := by decide
    rw [htu] at hlt
    have hm := mod_84_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 85 = 1017000000000 := by decide
    rw [htu] at hlt
    have hm := mod_85_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 86 = 1021000000000 := by decide
    rw [htu] at hlt
    exact Bmor10797aCore.Parity.of_odd_mid_resv (m := 43) (by decide) (by decide : 1021000000000 ≤ 2000000000000) (fun a' ha' hc' n' hn1' hn2' => mod_43_mid a' n' ha' hc' hn1' hn2') a n ha hc hgt hlt
  ·
    have htu : Bmor10797aUpper.upperTail 87 = 1014000000000 := by decide
    rw [htu] at hlt
    have hm := mod_87_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 88 = 1043000000000 := by decide
    rw [htu] at hlt
    have hm := mod_88_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 89 = 1151000000000 := by decide
    rw [htu] at hlt
    have hm := mod_89_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 90 = 960000000000 := by decide
    rw [htu] at hlt
    exact Bmor10797aCore.Parity.of_odd_mid_resv (m := 45) (by decide) (by decide : 960000000000 ≤ 2000000000000) (fun a' ha' hc' n' hn1' hn2' => mod_45_mid a' n' ha' hc' hn1' hn2') a n ha hc hgt hlt
  ·
    have htu : Bmor10797aUpper.upperTail 91 = 1034000000000 := by decide
    rw [htu] at hlt
    have hm := mod_91_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 92 = 1018000000000 := by decide
    rw [htu] at hlt
    have hm := mod_92_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 93 = 1026000000000 := by decide
    rw [htu] at hlt
    have hm := mod_93_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 94 = 1033000000000 := by decide
    rw [htu] at hlt
    exact Bmor10797aCore.Parity.of_odd_mid_resv (m := 47) (by decide) (by decide : 1033000000000 ≤ 2000000000000) (fun a' ha' hc' n' hn1' hn2' => mod_47_mid a' n' ha' hc' hn1' hn2') a n ha hc hgt hlt
  ·
    have htu : Bmor10797aUpper.upperTail 95 = 1039000000000 := by decide
    rw [htu] at hlt
    have hm := mod_95_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 96 = 1113000000000 := by decide
    rw [htu] at hlt
    have hm := mod_96_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 97 = 1171000000000 := by decide
    rw [htu] at hlt
    have hm := mod_97_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 98 = 993000000000 := by decide
    rw [htu] at hlt
    exact Bmor10797aCore.Parity.of_odd_mid_resv (m := 49) (by decide) (by decide : 993000000000 ≤ 2000000000000) (fun a' ha' hc' n' hn1' hn2' => mod_49_mid a' n' ha' hc' hn1' hn2') a n ha hc hgt hlt
  ·
    have htu : Bmor10797aUpper.upperTail 99 = 1060000000000 := by decide
    rw [htu] at hlt
    have hm := mod_99_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 100 = 1053000000000 := by decide
    rw [htu] at hlt
    have hm := mod_100_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 101 = 1180000000000 := by decide
    rw [htu] at hlt
    have hm := mod_101_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 102 = 945000000000 := by decide
    rw [htu] at hlt
    exact Bmor10797aCore.Parity.of_odd_mid_resv (m := 51) (by decide) (by decide : 945000000000 ≤ 2000000000000) (fun a' ha' hc' n' hn1' hn2' => mod_51_mid a' n' ha' hc' hn1' hn2') a n ha hc hgt hlt
  ·
    have htu : Bmor10797aUpper.upperTail 103 = 1186000000000 := by decide
    rw [htu] at hlt
    have hm := mod_103_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 104 = 1068000000000 := by decide
    rw [htu] at hlt
    have hm := mod_104_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]
  ·
    have htu : Bmor10797aUpper.upperTail 105 = 1081000000000 := by decide
    rw [htu] at hlt
    have hm := mod_105_mid a n ha hc hgt hlt
    have hnn : (0 : ℝ) ≤ (0 : ℝ) := by positivity
    linarith only [hm, hnn]

end BmorTaskGlue
end

theorem Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (67 : ℕ) < x1 → (30 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 _ h105 h67 h30 hx2 hcop hx3
  exact BmorTaskGlue.range_bound x1 x2 x3 (by omega) (by omega) hx2 hcop hx3
