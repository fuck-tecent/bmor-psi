import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixDefs
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixWeights

/-! Fixed point evaluation of the multiset sum over bins. The choice
of how many elements fall in the first bin accounts for all factorial
denominators at once. -/

open Finset
open private Wang2.Tail.Six.round_up from
  Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixWeights
namespace Wang2.Tail.Six

def factorAux (a b c : ℕ) : ℕ :=
  let r := c*500000 + a
  (2006*r + 9000000*a)*r / (a*a*(1158000-7*b)) + 1

def factorZ (a b c : ℕ) : ℕ := min (factor b) (factorAux a b c)

private theorem aux_bound {a b c : ℕ} (ha : 0 < a) (hb' : b ≤ 72510) :
    charge ((c:ℝ)/(2*a)+1/10^6) / (0.579-3.5 * ((b:ℝ)/10^6)) ≤
      (factorAux a b c:ℝ)/10^9 := by
  have hd : 0 < 1158000-7*b := by omega
  let r := c*500000+a
  let d := a*a*(1158000-7*b)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (Wang2.Tail.Six.round_up ((2006*r+9000000*a)*r) d (by unfold d; positivity))
  apply le_of_eq
  have hsub : 7*b ≤ 1158000 := by omega
  have hne : (1158000:ℝ)-7*b ≠ 0 := sub_ne_zero.mpr
    (by exact_mod_cast (show 1158000 ≠ 7*b by omega))
  have he : (0.579:ℝ)-3.5*((b:ℝ)/10^6) = (1158000-7*b)/2000000 := by ring
  rw [he]
  unfold charge r d
  push_cast [Nat.cast_sub hsub]
  field_simp
  ring

theorem factorZ_bound {a b c : ℕ} (ha : 17200 ≤ a) (hab : a ≤ b) (hb' : b ≤ 72510) :
    charge (min (width 0.0172 ((b:ℝ)/10^6)) ((c:ℝ)/(2*a)+1/10^6)) /
      (0.579-3.5 * ((b:ℝ)/10^6)) ≤ (factorZ a b c:ℝ)/10^9 := by
  have hl : 17200 ≤ b := ha.trans hab
  have hd : 0 ≤ (0.579:ℝ)-3.5*((b:ℝ)/10^6) := by
    have : (b:ℝ) ≤ 72510 := by exact_mod_cast hb'
    linarith
  have hw : 0 ≤ width 0.0172 ((b:ℝ)/10^6) := by
    have : (17200:ℝ) ≤ b := by exact_mod_cast hl
    exact width_nonneg (by positivity) (by linarith)
  have hmin : 0 ≤ min (width 0.0172 ((b:ℝ)/10^6)) ((c:ℝ)/(2*a)+1/10^6) :=
    le_min hw (by positivity)
  rw [factorZ, Nat.cast_min, le_div_iff₀ (by positivity)]
  apply le_min
  · rw [← le_div_iff₀ (by positivity)]
    exact (div_le_div_of_nonneg_right (charge_mono hmin (min_le_left _ _)) hd).trans
      (factor_bound hl hb')
  · rw [← le_div_iff₀ (by positivity)]
    exact (div_le_div_of_nonneg_right (charge_mono hmin (min_le_right _ _)) hd).trans
      (aux_bound (by omega) hb')

def sumNat (k : ℕ) (bins : List (ℕ × ℕ)) (F : List (ℕ × ℕ) → ℕ) : ℕ :=
  if k = 0 then F [] else
  match bins with
  | [] => 0
  | b :: bs => ((List.range (k+1)).map fun j =>
      k.choose j * (rate b.1 b.2)^j *
        sumNat (k-j) bs (fun s => F (List.replicate j b ++ s))).sum

private theorem box_empty (bins : List (ℕ × ℕ)) (w : ℕ × ℕ → ℝ)
    (F : List (ℕ × ℕ) → ℝ) : sumBox 0 bins w F = F [] := by
  induction bins with
  | nil => simp [sumBox]
  | cons b bs ih => simp [sumBox, ih]

private theorem split_term {k j : ℕ} (hj : j ≤ k) (a b : ℝ) :
    (a/10^9)^j / (j.factorial : ℝ) * (b/((k-j).factorial * (10^9:ℝ)^(k-j))) =
    (k.choose j : ℝ) * a^j * b / (k.factorial * (10^9:ℝ)^k) := by
  have hc : (0:ℝ) < k.choose j := by exact_mod_cast Nat.choose_pos hj
  have hjf : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hkf : (0:ℝ) < (k-j).factorial := by exact_mod_cast Nat.factorial_pos (k-j)
  have hfac : (k.choose j:ℝ) * j.factorial * (k-j).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hp : (10^9:ℝ)^j * (10^9:ℝ)^(k-j) = (10^9:ℝ)^k := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  rw [← hfac, ← hp, div_pow]
  field_simp

theorem sumBox_eq (k : ℕ) (bins : List (ℕ×ℕ)) (F : List (ℕ×ℕ) → ℕ) :
    sumBox k bins (fun b => (rate b.1 b.2:ℝ)/10^9) (fun s => (F s:ℝ)) =
      (sumNat k bins F:ℝ)/(k.factorial*(10^9)^k) := by
  induction bins generalizing k F with
  | nil =>
    by_cases hk : k = 0
    · subst k; simp [sumBox, sumNat]
    · simp [sumBox, sumNat, hk]
  | cons b bs ih =>
    by_cases hk : k = 0
    · subst k; simp [box_empty, sumNat]
    rw [sumBox, sumNat, ite_eq_right hk]
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Nat.cast_sum, Finset.sum_div]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [ih (k-j) (fun s => F (List.replicate j b ++ s))]
    push_cast
    exact split_term hj' _ _

end Wang2.Tail.Six
