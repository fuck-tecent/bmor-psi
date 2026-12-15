import Conjectures.Erdos.Oai14Nagell.Squares.Odd
import Conjectures.Erdos.Oai14Nagell.Squares.Odd
import Conjectures.Erdos.Oai14Nagell.Squares.Four

namespace NagellSquares

theorem no_near_sq {z k a : ℤ} (hz : 0 < z)
    (h1 : k^2 < a) (h2 : a < (k+1)^2) (hk : 0 < k) (he : z^2=a) : False := by
  have zl : k < z := by nlinarith only [hk,hz,h1,he]
  have zu : z < k+1 := by nlinarith only [hk,hz,h2,he]
  omega

theorem no_long_odd {x y : ℤ} {n d : ℕ} (hx : 1 < x) (hy : 0 < y)
    (hd : 1 < d) (ho : d % 2=1) (he : rep x n = y^2)
    (hn : n = 2*d ∨ n=4*d) : False := by
  have rd := rep_pow x d
  have cd : IsCoprime (rep x d) (x^d+1) :=
    cp_two (c := 1-x) (d := 1) (rep_odd ho) (by nlinarith only [rd])
  have cd' : IsCoprime (rep x d) (x^(2*d)+1) := by
    apply cp_two (c := (1-x)*(x^d+1)) (d := 1) (rep_odd ho)
    rw [mul_comm 2 d,pow_mul]
    linear_combination -(x^d+1)*rd
  have hs : ∃ u : ℤ, 0 < u ∧ rep x d = u^2 := by
    rcases hn with hn|hn
    · rw [hn,rep_double hx] at he
      exact square_factor (rep_pos hx (by omega : 0 < d)) cd he
    · rw [hn,show 4*d=2*(2*d) by omega,rep_double hx,rep_double hx,mul_assoc] at he
      exact square_factor (rep_pos hx (by omega : 0 < d)) (cd.mul_right cd') he
  obtain ⟨u,hu,h⟩ := hs
  obtain ⟨xx,_,dd⟩ := odd_solve hx hu (by omega : 2 < d) ho h
  have ee := rep_pow x n
  rw [he,xx] at ee
  rcases hn with hn|hn
  · rw [hn,dd] at ee
    exact no_near_sq (k := 171) (a := 29524) hy (by decide)
      (by decide) (by decide) (by norm_num at ee;omega)
  · rw [hn,dd] at ee
    exact no_near_sq (k := 41753) (a := 1743392200) hy (by decide)
      (by decide) (by decide) (by norm_num at ee;omega)

theorem cut_four {x y : ℤ} {k : ℕ} (hx : 1 < x) (hk : 0 < k)
    (he : rep x (4*k) = y^2) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ x^k % 2 = 1 ∧
      rep x (2*k) = 2*u^2 ∧ (x^k)^2+1=2*v^2 := by
  have h0 : 1 < x^k := one_lt_pow₀ hx hk.ne'
  rw [show 4*k=2*(2*k) by omega,rep_double hx,
      show x^(2*k)=(x^k)^2 by rw [mul_comm 2 k, pow_mul]] at he
  have hp := rep_pow x (2*k)
  rw [show x^(2*k)=(x^k)^2 by rw [mul_comm 2 k, pow_mul]] at hp
  have hodd : x^k % 2 = 1 := by
    by_contra bad
    have d : 2 ∣ x^k := by omega
    have d' : 2 ∣ (x^k)^2 := by rw [sq];exact dvd_mul_of_dvd_left d _
    have cp : IsCoprime ((x^k)^2+1) (rep x (2*k)) :=
      cp_two (c := 1) (d := 1-x) (by omega) (by nlinarith only [hp])
    rw [mul_comm] at he
    obtain ⟨v,hv,hv'⟩ := square_factor (by linarith only [sq_nonneg (x^k)] : 0 < (x^k)^2+1) cp he
    exact no_near_sq (k := x^k) (a := (x^k)^2+1) hv
      (by omega) (by nlinarith only [h0]) (by omega) hv'.symm
  obtain ⟨t,ht,ht',ot⟩ := half_odd hodd
  have cp : IsCoprime t (rep x (2*k)) :=
    cp_two (c := 2) (d := 1-x) ot (by nlinarith only [hp,ht'])
  have cp' : IsCoprime t (2*rep x (2*k)) := by
    have c2 : IsCoprime t 2 := cp_two (c := 0) (d := 1) ot (by ring)
    exact c2.mul_right cp
  have hm : t*(2*rep x (2*k)) = y^2 := by rw [ht'] at he; nlinarith only [he]
  obtain ⟨v,hv,hv'⟩ := square_factor ht cp' hm
  have pos := rep_pos hx (show 0 < 2*k by omega)
  obtain ⟨w,hw,hw'⟩ := square_factor (show 0 < 2*rep x (2*k) by omega)
    cp'.symm (show 2*rep x (2*k)*t = y^2 by rw [mul_comm];exact hm)
  obtain ⟨u,hu⟩ := two_dvd_of_sq (z := w) (by rw [←hw'];exact dvd_mul_right _ _)
  refine ⟨u,v,by omega,hv,hodd,?_,by omega⟩
  rw [hu] at hw'
  nlinarith only [hw']

theorem no_eight {x y : ℤ} {t : ℕ} (hx : 1 < x) (ht : 0 < t)
    (he : rep x (8*t) = y^2) : False := by
  rw [show 8*t=4*(2*t) by omega] at he
  obtain ⟨_,v,_,hv,ho,_,hv'⟩ := cut_four hx (show 0 < 2*t by omega) he
  rw [mul_comm 2 t,pow_mul] at ho hv'
  have h0 : 1 < x^t := one_lt_pow₀ hx ht.ne'
  exact no_odd_quartic h0 hv (odd_of_sq ho) (by linear_combination hv')

theorem solve_four {x y : ℤ} (hx : 1 < x) (hy : 0 < y)
    (he : rep x 4 = y^2) : x=7 ∧ y=20 := by
  obtain ⟨u,v,_,hv,_,hu',hv'⟩ := cut_four hx (show 0 < 1 by decide) he
  rw [pow_one] at hv'
  rw [rep_double hx,rep_one,pow_one,one_mul] at hu'
  have xx := four_solution hx hv hu' hv'
  have eq := rep_pow x 4
  rw [he,xx] at eq
  exact ⟨xx,by nlinarith only [hy,eq]⟩

theorem solve {x y : ℤ} {n : ℕ} (hx : 1 < x) (hy : 0 < y)
    (hn : 2 < n) (he : rep x n = y^2) :
    (x=3 ∧ y=11 ∧ n=5) ∨ (x=7 ∧ y=20 ∧ n=4) := by
  by_cases odd : n % 2=1
  · exact Or.inl (odd_solve hx hy hn odd he)
  by_cases two : (n/2) % 2=1
  · exact (no_long_odd hx hy (by omega : 1 < n/2) two he (Or.inl (by omega))).elim
  by_cases four : n=4
  · rw [four] at he
    obtain ⟨xx,yy⟩ := solve_four hx hy he
    exact Or.inr ⟨xx,yy,four⟩
  by_cases outer : (n/4) % 2=1
  · exact (no_long_odd hx hy (by omega : 1 < n/4) outer he (Or.inr (by omega))).elim
  exact (no_eight (y := y) hx (show 0 < n/8 by omega) (by rwa [show 8*(n/8)=n by omega])).elim

theorem classify (x y n : ℕ) (hx : 1 < x) (hy : 1 < y) (hn : 2 < n)
    (he : (∑ i ∈ Finset.range n, x^i) = y^2) :
    (x,y,n)=(3,11,5) ∨ (x,y,n)=(7,20,4) := by
  have eq : rep (x:ℤ) n = (y:ℤ)^2 := by
    unfold rep
    exact_mod_cast he
  have h := solve (show (1:ℤ)< x by omega) (show (0:ℤ)< y by omega) hn eq
  simp only [Prod.mk.injEq]
  omega

end NagellSquares
