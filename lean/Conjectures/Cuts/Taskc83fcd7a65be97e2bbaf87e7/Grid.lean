import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Strict
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Parameters
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
For the parameters of 1t1b5i7 (97e63d23f) and the logarithmic bins
of wanyank (be18a54a4), both under Apache-2.0, we give the strict
exponential cuts covering the central decade. The endpoints are
certified directly by inequalities for the real logarithm.
-/

noncomputable section
namespace QuadAP.Grid
open Even4AP PrimePowerAP.BinTransfer

def J0 (q : ℕ) : ℕ :=
  if q = 12 then 26558790 else if refMod q = 9 then 13279395 else
    if refMod q = 25 then 6639697 else 3319848

def Count (q : ℕ) : ℕ :=
  4 * (if q = 12 then 603610 else if refMod q = 9 then 301806 else
    if refMod q = 25 then 150904 else 75453)

theorem count_ge_two (q : ℕ) : 2 ≤ Count q := by
  unfold Count
  split_ifs <;> decide

theorem j0_pos (q : ℕ) : 0 < J0 q := by
  unfold J0
  split_ifs <;> decide

private theorem parameters {q : ℕ} (hm : Good q) :
    ((rate q : ℕ) = 1048576 ∧ J0 q = 26558790 ∧ Count q = 2414440) ∨
    ((rate q : ℕ) = 524288 ∧ J0 q = 13279395 ∧ Count q = 1207224) ∨
    ((rate q : ℕ) = 262144 ∧ J0 q = 6639697 ∧ Count q = 603616) ∨
    ((rate q : ℕ) = 131072 ∧ J0 q = 3319848 ∧ Count q = 301812) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem rate_le {q : ℕ} (hm : Good q) : (rate q : ℕ) ≤ 1048576 := by
  rcases parameters hm with h | h | h | h <;> omega

private theorem log_ten :
    2.302585092 < Real.log 10 ∧ Real.log 10 < 2.302585094 := by
  rw [Real.log_ten_eq]
  constructor
  · linarith only [Real.log_two_gt_d9, Real.log_five_gt_d9]
  · linarith only [Real.log_two_lt_d9, Real.log_five_lt_d9]

private theorem cut_bounds {q : ℕ} (hm : Good q) :
    11 * Real.log 10 - 1 / 1000 < (J0 q : ℝ) / (rate q : ℕ) ∧
    (J0 q : ℝ) / (rate q : ℕ) ≤ 11 * Real.log 10 ∧
    11 * Real.log 10 < ((J0 q : ℝ) + 1) / (rate q : ℕ) ∧
    12 * Real.log 10 < ((J0 q + (Count q - 1) : ℕ) : ℝ) / (rate q : ℕ) ∧
    ((J0 q + (Count q - 1) : ℕ) : ℝ) / (rate q : ℕ) ≤ 12 * Real.log 10 + 1 / 1001 := by
  obtain ⟨hl, hu⟩ := log_ten
  rcases parameters hm with ⟨r,j,c⟩ | ⟨r,j,c⟩ | ⟨r,j,c⟩ | ⟨r,j,c⟩ <;>
    rw [r, j, c] <;> norm_num <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [hl, hu]

theorem j0_eq {q : ℕ} (hm : Good q) :
    J0 q = logBin (rate q) (10^11) := by
  have hR : 0 < ((rate q : ℕ) : ℝ) := by positivity
  obtain ⟨_, hl, hu, _⟩ := cut_bounds hm
  unfold logBin
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  norm_num
  symm
  apply Nat.floor_eq_iff' (j0_pos q).ne' |>.mpr
  rw [mul_comm]
  exact ⟨(div_le_iff₀ hR).mp hl, (lt_div_iff₀ hR).mp hu⟩

private theorem lower_node {R : ℕ+} {J n : ℕ} (hJ : 0 < J) (hn : 0 < n)
    (h : Real.log n < (J : ℝ) / (R : ℕ)) : n ≤ Strict.node R J := by
  have hlt := h.trans_le (Strict.node_bounds R hJ).2.2
  have hle := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlt
  have : n < Strict.node R J + 1 := by exact_mod_cast hle
  omega

private theorem upper_node {R : ℕ+} {J n : ℕ} (hJ : 0 < J) (hn : 0 < n)
    (h : (J : ℝ) / (R : ℕ) ≤ Real.log n) : Strict.node R J < n := by
  obtain ⟨hx, hx', _⟩ := Strict.node_bounds R hJ
  have hlt := (Real.log_lt_log_iff (by positivity) (by positivity)).mp (hx'.trans_le h)
  exact_mod_cast hlt

theorem first {q : ℕ} (hm : Good q) : Strict.node (rate q) (J0 q) ≤ 10^11 := by
  refine le_of_lt (upper_node (j0_pos q) (by decide) ?_)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_ofNat]
  exact (cut_bounds hm).2.1

theorem last {q : ℕ} (hm : Good q) : 10^12 ≤ Strict.node (rate q) (J0 q + (Count q - 1)) := by
  refine lower_node (Nat.add_pos_left (j0_pos q) _) (by decide) ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_ofNat]
  exact (cut_bounds hm).2.2.2.1

private theorem first_lower {q : ℕ} (hm : Good q) :
    99900000000 ≤ Strict.node (rate q) (J0 q) := by
  apply lower_node (j0_pos q) (by decide)
  refine lt_of_le_of_lt ?_ (cut_bounds hm).1
  rw [show ((99900000000 : ℕ) : ℝ) = 10 ^ 11 * (999 / 1000) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Nat.cast_ofNat]
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 999 / 1000)]

private theorem last_upper {q : ℕ} (hm : Good q) :
    Strict.node (rate q) (J0 q + (Count q - 1)) < 1001000000000 := by
  apply upper_node (Nat.add_pos_left (j0_pos q) _) (by decide)
  refine le_trans (cut_bounds hm).2.2.2.2 ?_
  rw [show ((1001000000000 : ℕ) : ℝ) = 10 ^ 12 * (1001 / 1000) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Nat.cast_ofNat]
  have hlo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 1001 / 1000)
  rw [inv_div] at hlo
  linarith only [hlo]

/-- The logs of consecutive integers differ by at most one refined bin width,
so the strict cut falls in the last refined bin before the endpoint. -/
theorem node_logBin (R : ℕ+) {J : ℕ} (hJ : 0 < J)
    (hR : 16 * (R : ℕ) ≤ Strict.node R J) :
    logBin (16 * R) (Strict.node R J) = 16 * J - 1 := by
  obtain ⟨hx, hlo, hhi⟩ := Strict.node_bounds R hJ
  let x : ℝ := Strict.node R J
  have hx' : 0 < x := by unfold x; positivity
  have hr : 0 < ((R : ℕ) : ℝ) := by positivity
  have gap : 16 * ((R : ℕ) : ℝ) * (Real.log (x + 1) - Real.log x) ≤ 1 := by
    have hX : 16 * ((R : ℕ) : ℝ) ≤ x := by unfold x; exact_mod_cast hR
    rw [← Real.log_div (by positivity) hx'.ne']
    calc
      _ ≤ 16 * ((R : ℕ) : ℝ) * ((x + 1) / x - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) (by positivity)
      _ = 16 * ((R : ℕ) : ℝ) / x := by field_simp; ring
      _ ≤ 1 := (div_le_one hx').mpr hX
  unfold logBin
  rw [show ((16 * R : ℕ+) : ℕ) = 16 * (R : ℕ) from rfl, Nat.cast_mul, Nat.cast_ofNat]
  apply (Nat.floor_eq_iff' (by omega : 16 * J - 1 ≠ 0)).mpr
  rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  unfold x at gap
  constructor
  · linarith only [gap, (div_le_iff₀ hr).mp hhi]
  · linarith only [(lt_div_iff₀ hr).mp hlo]

theorem bounds {q i : ℕ} (hm : Good q) (hi : i < Count q) :
    0 < J0 q + i ∧ 99900000000 ≤ Strict.node (rate q) (J0 q + i) ∧
    Strict.node (rate q) (J0 q + i) ≤ 1000999999999 ∧
    logBin (16 * rate q) (Strict.node (rate q) (J0 q + i)) = 16 * (J0 q + i) - 1 := by
  have hJ := Nat.add_pos_left (j0_pos q) i
  have hlo := (first_lower hm).trans (Strict.node_mono (rate q) (Nat.le_add_right (J0 q) i))
  have hhi := (Strict.node_mono (rate q) (Nat.add_le_add_left
    (show i ≤ Count q - 1 by omega) (J0 q))).trans_lt (last_upper hm)
  have hR := rate_le hm
  exact ⟨hJ, hlo, by omega, node_logBin _ hJ (by omega)⟩

theorem cover {q n : ℕ} (hm : Good q) (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    ∃ i : ℕ, i + 1 < Count q ∧ Strict.node (rate q) (J0 q + i) ≤ n ∧
      n ≤ Strict.node (rate q) (J0 q + (i + 1)) := by
  have hc := count_ge_two q
  have hlast : n ≤ Strict.node (rate q) (J0 q + (Count q - 2 + 1)) := by
    rw [show Count q - 2 + 1 = Count q - 1 by omega]
    exact hu.trans (last hm)
  have ex : ∃ i : ℕ, n ≤ Strict.node (rate q) (J0 q + (i + 1)) :=
    ⟨Count q - 2, hlast⟩
  have hmax : Nat.find ex ≤ Count q - 2 := Nat.find_min' ex hlast
  refine ⟨Nat.find ex, by omega, ?_, Nat.find_spec ex⟩
  by_cases hz : Nat.find ex = 0
  · rw [hz, Nat.add_zero]
    exact (first hm).trans hl
  · have hpred := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
    rw [show Nat.find ex - 1 + 1 = Nat.find ex by omega] at hpred
    exact (lt_of_not_ge hpred).le

end QuadAP.Grid
