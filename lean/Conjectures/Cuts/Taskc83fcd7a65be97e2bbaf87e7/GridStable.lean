import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.GridEdges
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Regs

/-! Page endpoints and a common lower bound for the square root at a strict cut. -/

noncomputable section
namespace QuadAP.Grid

open Even4AP

def stable (q J n d : ℕ) : Bool :=
  let R := rate q
  let U := J + 4*(n-1)
  let d' := x R U / 1000000000
  decide (207488 ≤ tick R J / 512 ∧ tick R U / 512 < 247755 ∧
    d = x R J / 1000000000 ∧ d' ≤ 1000 ∧ (Regs.data q d).nz = (Regs.data q d').nz)

theorem stable_ok {q J n d : ℕ} (hm : Good q) (ok : stable q J n d = true)
    {i : ℕ} (hi : i < n) :
    Regs.data q (Strict.node (rate q) (J+4*i) / 1000000000) = Regs.data q d := by
  let R := rate q
  let U := J + 4*(n-1)
  let d' := x R U / 1000000000
  change decide (207488 ≤ tick R J / 512 ∧ tick R U / 512 < 247755 ∧
    d = x R J / 1000000000 ∧ d' ≤ 1000 ∧ (Regs.data q d).nz = (Regs.data q d').nz) = true at ok
  obtain ⟨hl,hu,hd,hd',hq⟩ := of_decide_eq_true ok
  have hju : J ≤ U := Nat.le_add_right _ _
  have htu : tick R J / 512 ≤ tick R U / 512 := Nat.div_le_div_right (Nat.mul_le_mul_left _ hju)
  have e1 := x_eq (rate_dvd hm) hl (htu.trans_lt hu)
  have e2 := x_eq (rate_dvd hm) (hl.trans htu) hu
  apply Regs.quiet hm hd' _ _ hq
  · rw [hd,e1]
    exact Nat.div_le_div_right (Strict.node_mono R (Nat.le_add_right _ _))
  · unfold d'
    rw [e2]
    exact Nat.div_le_div_right (Strict.node_mono R (show J+4*i ≤ U by unfold U; omega))

def root (q J : ℕ) : ℕ := expLo (2 * rate q) (J-1) / 2^32 - 1

theorem root_le {q : ℕ} (hm : Good q) (J : ℕ) :
    root q J ≤ Nat.sqrt (Strict.node (rate q) (J-1)) := by
  let m := expLo (2 * rate q) (J-1) / 2^32
  let u := ((J-1:ℕ):ℝ) / (rate q : ℕ)
  have ht : ((J-1:ℕ):ℝ) / ((2 * rate q : ℕ+) : ℕ) = u/2 := by
    change ((J-1:ℕ):ℝ) / ((2 * (rate q : ℕ) : ℕ):ℝ) = _
    rw [Nat.cast_mul,Nat.cast_ofNat,div_mul_eq_div_div_swap]
  have he := (exp_bounds (twice_rate_dvd hm) (J-1)).1
  rw [ht, Real.exp_half] at he
  have hd : m * 2^32 ≤ expLo (2 * rate q) (J-1) := Nat.div_mul_le_self _ _
  have hd' : (m:ℝ) * 2^32 ≤ (expLo (2 * rate q) (J-1) : ℝ) := by exact_mod_cast hd
  have hle : (m:ℝ) ≤ Real.sqrt (Real.exp u) := by
    apply (mul_le_mul_iff_left₀ (by norm_num : (0:ℝ) < 2^32)).mp
    rw [mul_comm (Real.sqrt _)]
    exact hd'.trans he
  have hs : (m:ℝ)^2 ≤ Real.exp u := (Real.le_sqrt (by positivity) (by positivity)).mp hle
  have hc : m^2 ≤ ⌈Real.exp u⌉₊ := by exact_mod_cast hs.trans (Nat.le_ceil _)
  apply Nat.le_sqrt'.mpr
  change (m-1)^2 ≤ ⌈Real.exp u⌉₊ - 1
  refine le_trans ?_ (Nat.sub_le_sub_right hc 1)
  generalize m = t
  cases t with
  | zero => simp
  | succ t =>
    rw [Nat.succ_sub_one]
    exact Nat.le_sub_of_add_le (Nat.pow_lt_pow_left (Nat.lt_succ_self t) (by decide : (2 : ℕ) ≠ 0))

end QuadAP.Grid
end
