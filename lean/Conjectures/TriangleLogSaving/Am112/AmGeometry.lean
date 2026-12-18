import Conjectures.TriangleLogSaving.Am112.AmSpec
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
namespace PairBudget
open Finset
noncomputable section

def amp (x : ℝ) (n : ℕ) : ℝ :=
  min (Real.sqrt (n/x)) ((x/n)*Real.sqrt (x/n))

def aWeight (x : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * amp x n

def closePair (T : ℝ) (p : ℕ × ℕ) : Prop :=
  1 ≤ p.1 ∧ p.1 < p.2 ∧ T*Real.log ((p.2:ℝ)/p.1) ≤ 2*Real.pi

def bWeight (x T : ℝ) (p : ℕ × ℕ) : ℝ := by
  classical
  exact if closePair T p then aWeight x p.1 * aWeight x p.2 else 0

theorem amp_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ amp x n := by
  unfold amp
  exact le_min (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))

theorem amp_unit {x : ℝ} (hx : 0 < x) (n : ℕ) : amp x n ≤ 1 := by
  unfold amp
  by_cases h : (n:ℝ) ≤ x
  · have h1 : (n:ℝ)/x ≤ 1 := (div_le_iff₀ hx).mpr (by simpa using h)
    exact (min_le_left _ _).trans (by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1)
  · have hn : 0 < (n:ℝ) := hx.trans (lt_of_not_ge h)
    have h1 : x/n ≤ 1 := (div_le_iff₀ hn).mpr (by simpa using (lt_of_not_ge h).le)
    have h2 : Real.sqrt (x/n) ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1
    exact (min_le_right _ _).trans (by
      simpa using mul_le_mul h1 h2 (Real.sqrt_nonneg _) zero_le_one)

theorem bWeight_nonneg {x T : ℝ} (hx : 0 ≤ x) : 0 ≤ bWeight x T := by
  intro p
  unfold bWeight
  split_ifs
  · exact mul_nonneg
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (amp_nonneg hx _))
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (amp_nonneg hx _))
  · exact le_rfl

theorem amp_tail {x : ℝ} {X j n : ℕ} (_hx : 0 < x) (hX : x ≤ X) (hn : 2^j*X < n) :
    amp x n ≤ (1/(2:ℝ)^j) * Real.sqrt (1/(2:ℝ)^j) := by
  have hNn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hh : (2:ℝ)^j * X ≤ n := by exact_mod_cast hn.le
  have hh' : (2:ℝ)^j * x ≤ n := by
    exact (mul_le_mul_of_nonneg_left hX (by positivity)).trans hh
  have hfrac : x/n ≤ 1/(2:ℝ)^j := by
    apply (div_le_div_iff₀ hNn (by positivity : 0 < (2:ℝ)^j)).mpr
    simpa [mul_comm] using hh'
  exact (min_le_right _ _).trans
    (mul_le_mul hfrac (Real.sqrt_le_sqrt hfrac) (Real.sqrt_nonneg _) (by positivity))

theorem amp_pair_tail {x : ℝ} {X j m n : ℕ} (hx : 0 < x) (hX : x ≤ X)
    (hm : 2^j*X < m) (hmn : m ≤ n) :
    amp x m * amp x n ≤ 1/((2:ℝ)^j)^3 := by
  let u := 1/(2:ℝ)^j
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hb := mul_le_mul (amp_tail hx hX hm) (amp_tail hx hX (hm.trans_le hmn))
    (amp_nonneg hx.le _) (mul_nonneg hu (Real.sqrt_nonneg u))
  calc
    _ ≤ (u*Real.sqrt u)*(u*Real.sqrt u) := hb
    _ = u^2 * (Real.sqrt u)^2 := by ring
    _ = u^3 := by rw [Real.sq_sqrt hu]; ring
    _ = _ := by unfold u; rw [div_pow,one_pow]

theorem close_gap {T : ℝ} {m n : ℕ} (hT : 3 ≤ T) (h : closePair T (m,n)) :
    ((n-m:ℕ):ℝ) ≤ 300*(m:ℝ)/T := by
  obtain ⟨hm,hlt,hlog⟩ := h
  have ht0 : 0 < T := by linarith
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (hm.trans hlt.le)
  have hf := (le_div_iff₀ ht0).mpr (show Real.log ((n:ℝ)/m)*T ≤ 2*Real.pi by simpa [mul_comm] using hlog)
  have hp : 2*Real.pi/T ≤ 3 := by
    apply (div_le_iff₀ ht0).mpr
    nlinarith only [hT,Real.pi_lt_four]
  have heq : Real.exp 3 = (Real.exp 1)^3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hexp : Real.exp 3 ≤ 27 := by
    rw [heq]
    simpa only [show (3:ℝ)^3=27 by norm_num] using
      pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 3
  have hrat : (n:ℝ)/m ≤ 27 := by
    have hk := Real.exp_le_exp.mpr (hf.trans hp)
    rw [Real.exp_log (by positivity)] at hk
    exact hk.trans hexp
  have hn27 : (n:ℝ) ≤ 27*m := by
    have hh := (div_le_iff₀ hm0).mp hrat
    linarith
  have hlow : 1-(m:ℝ)/n ≤ Real.log ((n:ℝ)/m) := by
    have hm1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (m:ℝ)/n)
    rw [Real.log_div hm0.ne' hn0.ne'] at hm1
    rw [Real.log_div hn0.ne' hm0.ne']
    linarith
  have htwo : T*((n:ℝ)-m) ≤ 2*Real.pi*n := by
    have h1 := (mul_le_mul_of_nonneg_left hlow ht0.le).trans hlog
    apply (div_le_iff₀ hn0).mp
    calc
      _ = T*(1-(m:ℝ)/n) := by field_simp
      _ ≤ _ := h1
  rw [Nat.cast_sub hlt.le]
  apply (le_div_iff₀ ht0).mpr
  have hp8 : 2*Real.pi*(n:ℝ) ≤ 8*n :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) hn0.le
  nlinarith only [htwo,hp8,hn27,hm0]

end
end PairBudget
