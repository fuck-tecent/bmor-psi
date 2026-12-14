import Mathlib.Tactic
import Mathlib.RingTheory.Int.Basic

namespace FctCube9.AP

def NormParam : Prop := ∀ (a b c : ℤ), (a+b) % 2 = 1 → IsCoprime a b → IsCoprime c 12 →
  a^2+3*b^2=c^3 → ∃ r s : ℤ, a=r*(r^2-9*s^2) ∧ b=3*s*(r^2-s^2) ∧ c=r^2+3*s^2

def Child (z : ℤ) : Prop := ∃ x y w : ℤ,
  x^3+y^3=2*w^3 ∧ x≠y ∧ w≠0 ∧ w.natAbs<z.natAbs

theorem o3 : Odd (3:ℕ) := by decide

theorem strict_bound {m a b z : ℤ} (hm : m∣a) (ha : a≠0) (hb : b≠0)
    (he : a*(a^2+3*b^2)=z^3) : m.natAbs < z.natAbs^3 := by
  have h1 : 1 < a^2+3*b^2 := by
    have h : 1 ≤ b^2 := by have := sq_pos_of_ne_zero hb; omega
    nlinarith [sq_nonneg a]
  have h2 : 1 < (a^2+3*b^2).natAbs := by omega
  rw [← Int.natAbs_pow,← he,Int.natAbs_mul]
  apply lt_of_le_of_lt (Int.natAbs_le_of_dvd_ne_zero hm ha)
  simpa using Nat.mul_lt_mul_of_pos_left h2 (Int.natAbs_pos.mpr ha)

theorem child_of_triple {m n w z : ℤ} (hc : IsCoprime m n) (ho : (m+n) % 2=1)
    (hm : m ≠ 0) (hn : n ≠ 0) (he : m*((m-n)*(m+n))=w^3)
    (hl : m.natAbs < z.natAbs^3) : Child z := by
  have hm1 : IsCoprime m (m-n) := by
    convert hc.neg_right.add_mul_left_right 1 using 1; ring
  have hm2 : IsCoprime m (m+n) := by
    convert hc.add_mul_left_right 1 using 1; ring
  have hn1 : IsCoprime (m-n) n := by
    convert hc.add_mul_left_left (-1) using 1; ring
  have h2 : IsCoprime (m-n) 2 := Int.prime_two.coprime_iff_not_dvd.mpr (by omega) |>.symm
  have h12 : IsCoprime (m-n) (m+n) := by
    convert (h2.mul_right hn1).add_mul_left_right 1 using 1; ring
  obtain ⟨k,hk⟩ := Int.eq_pow_of_mul_eq_pow_odd_left (hm1.mul_right hm2) o3 he
  obtain ⟨t,ht⟩ := Int.eq_pow_of_mul_eq_pow_odd_right (hm1.mul_right hm2) o3 he
  obtain ⟨x,hx⟩ := Int.eq_pow_of_mul_eq_pow_odd_left h12 o3 ht
  obtain ⟨y,hy⟩ := Int.eq_pow_of_mul_eq_pow_odd_right h12 o3 ht
  refine ⟨x,y,k,?_,?_,?_,?_⟩
  · rw [←hx,←hy,←hk]; ring
  · intro h; rw [h] at hx; omega
  · intro h; rw [h] at hk; norm_num at hk; contradiction
  · rw [hk,Int.natAbs_pow] at hl
    exact (Nat.pow_lt_pow_iff_left (by decide : (3:ℕ)≠0)).mp hl

theorem cop_of_primitive {a b : ℤ} (hc : IsCoprime a b) (h3 : ¬ (3:ℤ)∣a) :
    IsCoprime a (a^2+3*b^2) := by
  have hi := (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm
  convert (hi.mul_right (hc.pow_right (n:=2))).add_mul_left_right a using 1
  ring

theorem mod2_sq (a : ℤ) : a^2 % 2=a % 2 := by
  rw [sq,Int.mul_emod]
  rcases (show a % 2=0 ∨ a % 2=1 by omega) with h|h <;> rw [h] <;> decide

theorem mod2_cu (a : ℤ) : a^3 % 2=a % 2 := by
  rw [pow_succ,Int.mul_emod,mod2_sq]
  rcases (show a % 2=0 ∨ a % 2=1 by omega) with h|h <;> rw [h] <;> decide

theorem param (hp : NormParam) {a b c : ℤ} (ho : (a+b) % 2=1) (hc : IsCoprime a b)
    (h3 : ¬ (3:ℤ)∣a) (he : a^2+3*b^2=c^3) :
    ∃ r s : ℤ, a=r*(r^2-9*s^2) ∧ b=3*s*(r^2-s^2) ∧ IsCoprime r s ∧ (r+s) % 2=1 := by
  have h2 : c % 2=1 := by
    have h1 := mod2_sq a; have h2 := mod2_sq b; have h3 := mod2_cu c
    omega
  have h33 : ¬ (3:ℤ)∣c := by
    intro hd
    have h : (3:ℤ)∣a^2 := (dvd_add_left (dvd_mul_right (3:ℤ) (b^2))).mp
      (by rw [he]; exact dvd_pow hd (by decide : (3:ℕ)≠0))
    exact h3 (Int.prime_three.dvd_of_dvd_pow h)
  have hp2 := (Int.prime_two.coprime_iff_not_dvd.mpr (show ¬ (2:ℤ)∣c by omega)).symm
  have hp3 := (Int.prime_three.coprime_iff_not_dvd.mpr h33).symm
  have h12 : IsCoprime c 12 := by
    convert hp2.mul_right (hp2.mul_right hp3) using 1; norm_num
  obtain ⟨r,s,ha,hb,hc'⟩ := hp a b c ho hc h12 he
  refine ⟨r,s,ha,hb,?_,?_⟩
  · apply (hc.of_isCoprime_of_dvd_left (show r∣a from ⟨_,ha⟩)).of_isCoprime_of_dvd_right
    rw [hb]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · have h1 := mod2_sq r; have h3 := mod2_sq s
    omega



end FctCube9.AP
