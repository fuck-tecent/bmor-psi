import Conjectures.Erdos.Oai14Nagell.Five
import Mathlib.Data.Int.NatPrime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace NagellSquares

def pair (x : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n + 1 =>
    let z := pair x n
    ((2*x-1)*z.1 + 2*(x-1)*z.2, 2*x*z.1 + (2*x-1)*z.2)

def U (x : ℤ) (n : ℕ) : ℤ := (pair x n).1
def V (x : ℤ) (n : ℕ) : ℤ := (pair x n).2

theorem U_zero (x : ℤ) : U x 0 = 1 := rfl
theorem V_zero (x : ℤ) : V x 0 = 1 := rfl

theorem U_step (x : ℤ) (n : ℕ) :
    U x (n+1) = (2*x-1)*U x n + 2*(x-1)*V x n := rfl

theorem V_step (x : ℤ) (n : ℕ) :
    V x (n+1) = 2*x*U x n + (2*x-1)*V x n := rfl

theorem UV_grow {x : ℤ} (hx : 1 < x) (n : ℕ) :
    4*(n:ℤ) + 1 ≤ U x n ∧ 1 ≤ V x n := by
  induction n with
  | zero => simp [U_zero, V_zero]
  | succ n ih =>
    rw [U_step, V_step]
    have hu : 1 ≤ U x n := by omega
    have hv : 1 ≤ V x n := ih.2
    constructor
    · push_cast
      nlinarith [ih.1]
    · nlinarith

theorem positive_step {x u v : ℤ} (hx : 1 < x) (hu : 1 < u)
    (hv : 0 < v) (eqn : x*u^2 - (x-1)*v^2 = 1) :
    let a := (2*x-1)*u - 2*(x-1)*v
    let b := (2*x-1)*v - 2*x*u
    (0 < a ∧ a < u ∧ 0 < b ∧ x*a^2 - (x-1)*b^2 = 1) := by
  let a := (2*x-1)*u - 2*(x-1)*v
  let b := (2*x-1)*v - 2*x*u
  have vu : u < v := by
    by_contra! bad
    have e : (x-1)*(v^2-u^2) = u^2-1 := by linear_combination -eqn
    have vv : v^2 ≤ u^2 := by nlinarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ x-1) (sub_nonpos.mpr vv)]
  have apos : 0 < a := by
    have e : a*((2*x-1)*u + 2*(x-1)*v) = u^2 + 4*(x-1) := by
      dsimp [a]
      linear_combination 4*(x-1)*eqn
    have ps : 0 < (2*x-1)*u + 2*(x-1)*v := by
      have h : 0 < 2*x-1 := by omega
      have h' : 0 < x-1 := by omega
      positivity
    by_contra! bad
    nlinarith [mul_nonpos_of_nonpos_of_nonneg bad ps.le]
  have alt : a < u := by
    dsimp [a]
    nlinarith [mul_pos (show 0 < x-1 by omega) (sub_pos.mpr vu)]
  have en : x*a^2 - (x-1)*b^2 = 1 := by
    dsimp [a,b]
    linear_combination eqn
  refine ⟨apos,alt,?_,en⟩
  change 0 < b
  by_contra! bad
  have dab : a^2 ≤ b^2 := by
    by_contra! ba
    nlinarith [mul_pos (show 0 < x-1 by omega) (sub_pos.mpr ba)]
  have ab : a+b ≤ 0 := by
    by_contra! bad'
    nlinarith [mul_pos bad' (show 0 < a-b by omega)]
  have ei : u = (2*x-1)*a + 2*(x-1)*b := by dsimp [a,b]; ring
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x-1 by omega) ab]

theorem pell_index_aux {x : ℤ} (hx : 1 < x) (n : ℕ) (u v : ℤ)
    (hs : u = (n:ℤ)) (hu : 0 < u) (hv : 0 < v)
    (eqn : x*u^2 - (x-1)*v^2 = 1) : ∃ i : ℕ, U x i = u ∧ V x i = v := by
  induction n using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
    by_cases h1 : u = 1
    · subst h1
      have e : (x-1)*(v^2-1) = 0 := by linear_combination -eqn
      have : v^2-1 = 0 := (mul_eq_zero.mp e).resolve_left (by omega)
      exact ⟨0, U_zero x, by rw [V_zero]; nlinarith⟩
    let a := (2*x-1)*u - 2*(x-1)*v
    let b := (2*x-1)*v - 2*x*u
    have step : 0 < a ∧ a < u ∧ 0 < b ∧ x*a^2 - (x-1)*b^2 = 1 :=
      positive_step hx (by omega : 1 < u) hv eqn
    obtain ⟨i, hi, hj⟩ :=
      ih a.toNat (by omega) a b (by omega) step.1 step.2.2.1 step.2.2.2
    refine ⟨i+1,?_,?_⟩
    · rw [U_step, hi, hj]
      dsimp [a,b]
      ring
    · rw [V_step, hi, hj]
      dsimp [a,b]
      ring

theorem pell_index {x u v : ℤ} (hx : 1 < x) (hu : 0 < u) (hv : 0 < v)
    (eqn : x*u^2 - (x-1)*v^2 = 1) : ∃ i : ℕ, U x i = u ∧ V x i = v :=
  pell_index_aux hx u.toNat u v (by omega) hu hv eqn

theorem jump (x : ℤ) (m r : ℕ) :
    U x (m + (2*r+1)) = (x*U x r^2 + (x-1)*V x r^2)*U x m +
      2*(x-1)*U x r*V x r*V x m ∧
    V x (m + (2*r+1)) = 2*x*U x r*V x r*U x m +
      (x*U x r^2 + (x-1)*V x r^2)*V x m := by
  induction r with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, U_zero, V_zero, U_step, V_step]
    constructor <;> ring
  | succ r ih =>
    rw [show m + (2*(r+1)+1) = m + (2*r+1) + 1 + 1 by omega]
    rw [U_step, V_step x (m + (2*r+1) + 1), U_step x (m + (2*r+1)),
      V_step x (m + (2*r+1)), ih.1, ih.2, U_step x r, V_step x r]
    constructor <;> ring

theorem U_dvd_mul (x : ℤ) (r t : ℕ) : U x r ∣ U x (r + (2*r+1)*t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, (jump x _ r).1]
    apply dvd_add (dvd_mul_of_dvd_right ih _)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _

theorem U_dvd (x : ℤ) {r m : ℕ} (hd : 2*r+1 ∣ 2*m+1) : U x r ∣ U x m := by
  obtain ⟨j, hj⟩ := hd
  have jo : j % 2 = 1 := by
    by_contra hn
    obtain ⟨k, hk⟩ : ∃ k, j = 2*k := ⟨j/2, by omega⟩
    rw [hk, mul_left_comm] at hj
    omega
  obtain ⟨t, ht⟩ : ∃ t : ℕ, j = 2*t+1 := ⟨j/2,by omega⟩
  rw [ht] at hj
  have hm : m = r + (2*r+1)*t := by nlinarith
  rw [hm]
  exact U_dvd_mul x r t

end NagellSquares
