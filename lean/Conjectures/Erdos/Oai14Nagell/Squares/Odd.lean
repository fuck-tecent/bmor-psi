import Conjectures.Erdos.Oai14Nagell.Squares.Four
import Conjectures.Erdos.Oai14Nagell.Squares.Pell
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace NagellSquares

theorem UV_residue (x : ℤ) (r : ℕ) :
    let a := 2*(r:ℤ)+1
    ∃ i j s t : ℤ, (-1:ℤ)^r*U x r = a + x*i ∧
      (-1:ℤ)^r*V x r = 1 + x*j ∧
      6*i = -(a^3-a) + x*s ∧ 6*j = -3*(a^2-1) + x*t := by
  induction r with
  | zero =>
    refine ⟨0,0,0,0,?_⟩
    norm_num [U_zero, V_zero]
  | succ r h =>
    obtain ⟨i,j,s,t,hi,hj,hs,ht⟩ := h
    let a := 2*(r:ℤ)+1
    refine ⟨i+2*j-2*a-2-2*x*(i+j),j-2*a-2-2*x*(i+j),
      s+2*t-12*(i+j),t-12*(i+j),?_,?_,?_,?_⟩
    · rw [U_step, pow_succ]
      dsimp [a]
      linear_combination (1-2*x)*hi + (2-2*x)*hj
    · rw [V_step, pow_succ]
      dsimp [a]
      linear_combination (-2*x)*hi + (1-2*x)*hj
    · dsimp [a]
      linear_combination hs + 2*ht
    · dsimp [a]
      linear_combination ht

theorem force_square {p k : ℕ} (hp : p.Prime) {d x : ℤ}
    (hbig : (p:ℤ) < d) (hd : d ∣ x^k)
    (hs : ∃ b c : ℤ, b*d = (p:ℤ) + x*c) :
    (p:ℤ) ∣ x ∧ (p:ℤ)^2 ∣ d := by
  obtain ⟨b,c,hbc⟩ := hs
  have hm : (p:ℤ) ≡ x*(-c) [ZMOD d] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-b, by linear_combination hbc⟩
  have hw : d ∣ (x*(-c))^k := by
    rw [mul_pow]
    exact dvd_mul_of_dvd_left hd _
  have hdp := Int.modEq_zero_iff_dvd.mp ((hm.pow k).trans hw.modEq_zero_int)
  have hdn : d.toNat ∣ p^k := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ d), Nat.cast_pow]
    exact hdp
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp hdn
  have hr2 : 2 ≤ r := by
    by_contra! hr'
    have c : r = 0 ∨ r = 1 := by omega
    have hp' := hp.two_le
    rcases c with rfl | rfl <;> simp at hr <;> omega
  have ps : (p:ℤ)^2 ∣ d := by
    have pw : p^2 ∣ d.toNat := hr.symm ▸ pow_dvd_pow p hr2
    have pi := Int.natCast_dvd_natCast.mpr pw
    rw [Nat.cast_pow, Int.toNat_of_nonneg (by omega : 0 ≤ d)] at pi
    exact pi
  refine ⟨?_,ps⟩
  have hz : (p:ℤ) ∣ x^k :=
    (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans (ps.trans hd)
  have hz' := Int.natCast_dvd.mp hz
  rw [Int.natAbs_pow] at hz'
  exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hz')

theorem prime_three {x : ℤ} (hx : 1 < x) {m k : ℕ} (hu : U x m = x^k)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ 2*m+1) : p = 3 := by
  have oddp : p % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ p := by omega
    have := h2.trans hd
    omega
  let r := p / 2
  have hr : 2*r+1 = p := by dsimp [r]; omega
  have hr' : 2*(r:ℤ)+1 = p := by omega
  have hps := hp.two_le
  have hU : (p:ℤ) < U x r := by have := (UV_grow hx r).1; omega
  have hdU : U x r ∣ x^k := hu ▸ U_dvd x (r := r) (m := m) (by rw [hr]; exact hd)
  obtain ⟨i,j,s,t,hi,_,hs,_⟩ := UV_residue x r
  rw [hr'] at hi hs
  obtain ⟨hpX,hpU⟩ := force_square hp hU hdU ⟨(-1:ℤ)^r,i,hi⟩
  obtain ⟨z,hz⟩ := (show (p:ℤ) ∣ x from hpX)
  have hpI : (p:ℤ) ∣ 6*i := by
    refine ⟨1-(p:ℤ)^2+z*s,?_⟩
    rw [hs,hz]
    ring
  have h6 : (p:ℤ)^2 ∣ 6*(p:ℤ) := by
    have h6' : 6*(p:ℤ) = (6*(-1:ℤ)^r)*U x r - x*(6*i) := by
      linear_combination -6*hi
    rw [h6']
    exact dvd_sub (dvd_mul_of_dvd_right hpU _) (by rw [sq]; exact mul_dvd_mul ⟨z,hz⟩ hpI)
  have hd6 : (p:ℤ) ∣ 6 := by
    rw [sq, mul_comm 6] at h6
    exact (mul_dvd_mul_iff_left (by omega : (p:ℤ) ≠ 0)).mp h6
  have hd6n : p ∣ 6 := Int.natCast_dvd_natCast.mp (by exact hd6)
  have : p ∣ 2 ∨ p ∣ 3 := hp.dvd_mul.mp (by exact hd6n)
  rcases this with d | d
  · have := Nat.le_of_dvd (by decide : 0 < 2) d
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) d
    omega

theorem U_one (x : ℤ) : U x 1 = 4*x-3 := by
  rw [U_step, U_zero, V_zero]
  ring

theorem no_nine {x : ℤ} (hx : 1 < x) {m k : ℕ} (hu : U x m = x^k)
    (hd : 9 ∣ 2*m+1) : False := by
  let w := 4*x-3
  let d := 4*x*w^2-3
  have dw : U x 4 = w*d := by
    dsimp [d,w]
    norm_num [U_step, V_step, U_zero, V_zero]
    ring
  have big : 3 < d := by
    have h : 5 ≤ w := by dsimp [w]; omega
    have s : 25 ≤ w^2 := by nlinarith
    dsimp [d]
    nlinarith
  have dd : d ∣ x^k := by
    rw [← hu]
    apply dvd_trans _ (U_dvd x (r := 4) hd)
    rw [dw]
    exact dvd_mul_left _ _
  obtain ⟨hx3,hd9⟩ := force_square Nat.prime_three (d := d) (x := x) (by exact big) dd
    ⟨-1,-4*w^2, by dsimp [d]; norm_num; ring⟩
  norm_num at hx3 hd9
  have hw3 : 3 ∣ w := by dsimp [w]; omega
  have hw9 : (9:ℤ) ∣ 4*x*w^2 :=
    dvd_mul_of_dvd_right (by rw [sq]; exact mul_dvd_mul hw3 hw3) _
  dsimp [d] at hd9
  omega

theorem odd_index {x : ℤ} (hx : 1 < x) {m k : ℕ}
    (hu : U x m = x^k) (hm : 0 < m) : m = 1 := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show 2*m+1 ≠ 1 by omega)
  have eq := prime_three hx hu hp hd
  rw [eq] at hd
  obtain ⟨a,ha⟩ := hd
  by_contra hn
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  have hdq : q ∣ 2*m+1 := by rw [ha]; exact dvd_mul_of_dvd_right hqd _
  have eq' := prime_three hx hu hq hdq
  rw [eq'] at hqd
  exact no_nine hx hu (by omega)

end NagellSquares

namespace NagellSquares

def rep (x : ℤ) (n : ℕ) := ∑ i ∈ Finset.range n, x^i

theorem rep_one (x : ℤ) : rep x 1 = 1 := by simp [rep]

theorem rep_succ (x : ℤ) (n : ℕ) :
    rep x (n+1) = rep x n + x^n := Finset.sum_range_succ _ n

theorem rep_pow (x : ℤ) (n : ℕ) : (x-1)*rep x n+1 = x^n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep_succ, pow_succ]
    linear_combination ih

theorem rep_double {x : ℤ} (hx : 1 < x) (n : ℕ) :
    rep x (2*n) = rep x n*(x^n+1) := by
  apply mul_left_cancel₀ (show x-1 ≠ 0 by omega)
  have h := rep_pow x (2*n)
  rw [show x^(2*n)=(x^n)^2 by rw [mul_comm 2 n,pow_mul]] at h
  linear_combination h - (x^n+1)*rep_pow x n

theorem rep_pos {x : ℤ} (hx : 1 < x) {n : ℕ} (hn : 0 < n) : 0 < rep x n := by
  have h := one_lt_pow₀ hx hn.ne'
  by_contra! bad
  nlinarith [rep_pow x n, mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x-1 by omega) bad]

theorem rep_odd {x : ℤ} {n : ℕ} (ho : n % 2=1) : rep x n % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one x with ex|ox
  · have hn : n ≠ 0 := by omega
    have e : 2 ∣ x^n := (show 2 ∣ x by omega).trans (dvd_pow_self _ hn)
    have d : 2 ∣ x*rep x n := dvd_mul_of_dvd_left (show 2 ∣ x by omega) _
    have h := rep_pow x n
    rw [sub_mul, one_mul] at h
    omega
  obtain ⟨m,hm⟩ : ∃ m : ℕ, n = 2*m+1 := ⟨n/2,by omega⟩
  rw [hm]
  clear hm
  induction m with
  | zero => norm_num [rep_one]
  | succ m ih =>
    rw [show 2*(m+1)+1=2*m+1+1+1 by omega, rep_succ, rep_succ, pow_succ x (2*m+1)]
    have e : 2 ∣ x^(2*m+1)*(x+1) := dvd_mul_of_dvd_right (show 2 ∣ x+1 by omega) _
    rw [mul_add,mul_one] at e
    omega

theorem odd_solve {x y : ℤ} {n : ℕ} (hx : 1 < x) (hy : 0 < y)
    (hn : 2 < n) (ho : n % 2=1) (he : rep x n = y^2) :
    x=3 ∧ y=11 ∧ n=5 := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, n = 2*k+1 := ⟨n/2,by omega⟩
  have hk0 : k ≠ 0 := by omega
  have hp := rep_pow x n
  rw [he,hk,pow_succ x (2*k),show x^(2*k)=(x^k)^2 by rw [mul_comm 2 k,pow_mul]] at hp
  have h1 := one_lt_pow₀ hx hk0
  obtain ⟨m,hu,hv⟩ := pell_index hx (show 0 < x^k by omega) hy (by linear_combination -hp)
  have hm : 0 < m := by
    by_contra! h
    rw [show m=0 by omega,U_zero] at hu
    omega
  rw [odd_index hx hu hm,U_one] at hu
  have xd : x ∣ 3 := by
    have h := dvd_pow_self x hk0
    rw [← hu] at h
    have w := dvd_sub (dvd_mul_left x 4) h
    simpa using w
  have xx : x=3 := by
    have x3 := Int.le_of_dvd (by decide : (0:ℤ)<3) xd
    by_contra bad
    rw [show x=2 by omega] at xd
    omega
  rw [xx] at hu
  have hpow : (3:ℤ)^k=3^2 := by linarith
  have kk : k=2 := (pow_right_strictMono₀ (by decide : (1:ℤ)<3)).injective hpow
  have nn : n=5 := by omega
  have eq := rep_pow x n
  rw [he,xx,nn] at eq
  have yy : y=11 := by nlinarith only [hy,eq]
  exact ⟨xx,yy,nn⟩

end NagellSquares
