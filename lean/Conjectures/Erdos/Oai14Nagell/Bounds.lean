import Conjectures.Erdos.Oai14Nagell.Height
import Conjectures.Erdos.Oai14Nagell.Height
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace NagellHeight
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

private lemma small_log {x : ℕ} (hx : 1 < x) (sx : x < 8) : log (x : ℝ) < 10 := by
  have sm : (x : ℝ) < 8 := by exact_mod_cast sx
  have po : (0 : ℝ) < x := by positivity
  linarith only [sm, log_le_sub_one_of_pos po]

lemma log_five (global : Global Shape.Local) {x y p : ℕ} (hx : 1 < x) (hy : 1 < y)
    (hp : 29 ≤ p) (eqn : (∑ i ∈ Finset.range 5, x ^ i) = y ^ p) : log (x : ℝ) < 100 := by
  by_cases h : 8 ≤ x
  · have le := estimate global h le_rfl (by omega : 0 < y) hp (r:=1/30) (show Fiber.six.Valid (29:ℕ) 0.466 by exact_mod_cast Fiber.twentyNine)
      (by norm_num) (by norm_num) (by norm_num) eqn
    rcases max_choice (9:ℝ) (((5:ℕ):ℝ)/3 * log x + 1/16) with he|he <;>
      rw [he] at le <;> norm_num at le <;> linarith
  · linarith only [small_log hx (by omega)]

private lemma bound_of_log {x : ℕ} (_hx : 1 < x) (lx : log (x : ℝ) < 9.6) : x < 16384 := by
  by_contra! h
  have lo : (2:ℝ)^14 ≤ x := by norm_num; exact_mod_cast h
  have hh := log_le_log (by norm_num : (0:ℝ)<2^14) lo
  rw [Real.log_pow] at hh
  norm_num at hh
  linarith only [hh, lx, Real.log_two_gt_d9]

lemma seven_bound (global : Global Shape.Local) {x y p : ℕ} (hx : 1 < x) (hy : 1 < y)
    (hp : 5 ≤ p) (eqn : (∑ i ∈ Finset.range 7, x ^ i) = y ^ p) : x < 16384 := by
  by_cases h : 8 ≤ x
  · apply bound_of_log hx
    have le := estimate global h (by decide : 5≤7) (by omega : 0 < y) hp (r:=0) (show Fiber.six.Valid (5:ℕ) 0.4432 by exact_mod_cast Fiber.fifth)
      (by norm_num) (by norm_num) (by norm_num) eqn
    rcases max_choice (9:ℝ) (((7:ℕ):ℝ)/3 * log x + 1/16) with he|he <;>
      rw [he] at le <;> norm_num at le <;> linarith
  · omega

lemma eleven_bound (global : Global Shape.Local) {x y p : ℕ} (hx : 1 < x) (hy : 1 < y)
    (hp : 3 ≤ p) (eqn : (∑ i ∈ Finset.range 11, x ^ i) = y ^ p) : x < 16384 := by
  by_cases h : 8 ≤ x
  · apply bound_of_log hx
    have le := estimate global h (by decide : 5≤11) (by omega : 0 < y) hp (r:=0) (show Fiber.six.Valid (3:ℕ) 0.40026 by exact_mod_cast Fiber.valid_six)
      (by norm_num) (by norm_num) (by norm_num) eqn
    rcases max_choice (9:ℝ) (((11:ℕ):ℝ)/3 * log x + 1/16) with he|he <;>
      rw [he] at le <;> norm_num at le <;> linarith
  · omega

private lemma fifth_poly {x y p : ℕ} (eqn : (∑ i ∈ Finset.range 5, x ^ i) = y ^ p) :
    1+x+x^2+x^3+x^4 = y^p := by
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] using eqn

private lemma no_small_dvd (x : ℕ) :
    ¬ 2 ∣ 1+x+x^2+x^3+x^4 ∧ ¬ 3 ∣ 1+x+x^2+x^3+x^4 ∧
    ¬ 7 ∣ 1+x+x^2+x^3+x^4 ∧ ¬ 25 ∣ 1+x+x^2+x^3+x^4 := by
  have cert : ∀ t : Fin 25, (1+t.val+t.val^2+t.val^3+t.val^4) % 25 ≠ 0 := by decide +kernel
  have give (d : ℕ) (pos : 0 < d)
      (ct : ∀ t : Fin d, (1+t.val+t.val^2+t.val^3+t.val^4) % d ≠ 0) :
      ¬ d ∣ 1+x+x^2+x^3+x^4 := by
    intro hd
    have e := ct ⟨x % d, Nat.mod_lt _ pos⟩
    change (1+x % d+(x % d)^2+(x % d)^3+(x % d)^4) % d ≠ 0 at e
    have he : Nat.ModEq d (1+x % d+(x % d)^2+(x % d)^3+(x % d)^4) (1+x+x^2+x^3+x^4) := by
      have r : Nat.ModEq d (x % d) x := Nat.mod_mod x d
      exact ((((Nat.ModEq.refl 1).add r).add (r.pow 2)).add (r.pow 3)).add (r.pow 4)
    exact e ((show _ = _ from he).trans (Nat.mod_eq_zero_of_dvd hd))
  exact ⟨give 2 (by decide) (by decide +kernel), give 3 (by decide) (by decide +kernel),
    give 7 (by decide) (by decide +kernel), give 25 (by decide) cert⟩

lemma five_base {x y p : ℕ} (hy : 1 < y) (hp : 2 ≤ p)
    (eqn : (∑ i ∈ Finset.range 5, x ^ i) = y ^ p) : 11 ≤ y := by
  obtain ⟨a,b,c,d⟩ := no_small_dvd x
  rw [fifth_poly eqn] at a b c d
  have e : ¬ 2 ∣ y := fun t => a (dvd_pow t (by omega))
  have f : ¬ 3 ∣ y := fun t => b (dvd_pow t (by omega))
  have g : ¬ 7 ∣ y := fun t => c (dvd_pow t (by omega))
  have h : ¬ 5 ∣ y := fun t => d ((pow_dvd_pow_of_dvd t 2).trans (pow_dvd_pow y hp))
  by_contra! sm
  interval_cases y <;> norm_num at *

lemma five_bound (global : Global Shape.Local) {x y p : ℕ} (hx : 1 < x) (hy : 1 < y)
    (eqn : (∑ i ∈ Finset.range 5, x ^ i) = y ^ p) : p < 168 := by
  by_contra! hp
  have y1 := five_base hy (by omega) eqn
  have lo : 2 ^ 580 ≤ y ^ p := calc
    2 ^ 580 ≤ 11 ^ 168 := by decide +kernel
    _ ≤ y ^ p := by gcongr <;> omega
  rw [← fifth_poly eqn] at lo
  have bound : 1+x+x^2+x^3+x^4 ≤ 2*x^4 := by
    have h := Nat.mul_le_mul_right (1+x+x^2+x^3) (show 2 ≤ x by omega)
    nlinarith only [h]
  have lr := Real.log_le_log (by positivity : (0:ℝ) < 2^580)
    (show (2:ℝ)^580 ≤ 2*x^4 by exact_mod_cast lo.trans bound)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at lr
  norm_num at lr
  linarith only [lr, Real.log_two_gt_d9, log_five global hx hy (by omega) eqn]


lemma seven_cube {x y : ℕ} (hx : 1 < x)
    (eqn : (∑ i ∈ Finset.range 7, x ^ i) = y ^ 3) : False := by
  have e : 1+x+x^2+x^3+x^4+x^5+x^6 = y^3 := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] using eqn
  by_cases tx : x = 2
  · subst x
    norm_num at e
    rcases le_or_gt y 5 with h|h
    · have lo := Nat.pow_le_pow_left h 3
      omega
    · have hi := Nat.pow_le_pow_left (show 6 ≤ y from h) 3
      omega
  let f := 9*x^2+3*x+2
  have lo : f^3 < (9*y)^3 := by
    rw [mul_pow, ← e]
    dsimp [f]
    nlinarith [Nat.zero_le (x^3), Nat.zero_le (x^2)]
  have hi : (9*y)^3 < (f+1)^3 := by
    rw [mul_pow, ← e]
    dsimp [f]
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 3≤ x from by omega)
    rw [hk]
    nlinarith [Nat.zero_le (k^4), Nat.zero_le (k^3), Nat.zero_le (k^2)]
  rcases le_or_gt (9*y) f with c|c
  · exact lo.not_ge (Nat.pow_le_pow_left c _)
  · exact hi.not_ge (Nat.pow_le_pow_left c _)

end NagellHeight
end
