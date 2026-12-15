import Conjectures.Erdos.Oai14Nagell.Delta
import Conjectures.Erdos.Oai14Nagell.Frame
import Mathlib.Analysis.Complex.Norm

namespace NagellFive.Fifth

private theorem integer_obstruction (x n b : ℤ) (hx : 1 < x)
    (hn : n^5 = 1+x+x^2+x^3+x^4)
    (hd : x = -b * (25*b^4+25*b^2*n+5*n^2)) : False := by
  have xp : 0 < x := by omega
  have np : 0 < n := by
    have gp : 0 < n^5 := by rw [hn]; positivity
    by_contra! h
    have z : n^5 ≤ 0 := by
      rw [show 5 = 4+1 by decide, pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    exact (not_le.mpr gp) z
  let Q := 25*b^4+25*b^2*n+5*n^2
  have hq : n^2 < Q := by
    dsimp only [Q]
    linarith only [show 0 < n^2 by positivity, show 0 ≤ b^4 by positivity,
      show 0 ≤ b^2*n by positivity]
  have qp : 0 < Q := (sq_nonneg n).trans_lt hq
  have d : x = -b * Q := hd
  have bneg : 1 ≤ -b := by
    by_contra! hb
    have h := mul_nonpos_of_nonpos_of_nonneg (show -b ≤ 0 by omega) qp.le
    omega
  have nn : n^2 ≤ x := by
    rw [d]
    exact hq.le.trans (by simpa using mul_le_mul_of_nonneg_right bneg qp.le)
  have cmp : n^6 ≤ x^3 := by
    rw [show 6 = 2*3 by decide, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg n) nn 3
  have le : n^5 ≤ n^6 := pow_le_pow_right₀ (by omega : (1:ℤ) ≤ n) (by decide)
  have gt : x^3 < n^5 := by
    rw [hn]
    linarith only [xp,sq_nonneg x,show 0 ≤ x^4 by positivity]
  exact (not_le.mpr gt) (le.trans cmp)

private theorem fifth_difference {R : Type} [CommRing R] (T V : R) :
    T^5-V^5=(T-V)*((T-V)^4+5*(T-V)^2*(T*V)+5*(T*V)^2) := by
  ring

theorem no_zero_model {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (F : Fifth R) {x : ℕ} {a : R} (hx : 1 < x)
    (eq : (x:R)-F.z = -F.z*a^5) : False := by
  let T := a * F.c a
  let V := F.s T
  obtain ⟨m,b,ht⟩ := F.real_pair (u:=T) (by dsimp only [T];rw [map_mul,F.cc,mul_comm])
  let n := m^2-m*b-b^2
  have hn : T*V = (n:R) := by
    dsimp only [V]
    rw [ht]
    exact F.real_norm
  have hT : T^5 = (x:R)^2-(x:R)*F.t+1 := by
    have ce := congrArg F.c eq
    rw [map_sub,map_natCast,map_mul,map_neg,map_pow] at ce
    have cz : F.z*F.c F.z=1 := by rw [F.c_z,←pow_succ',F.fifth]
    have zt : F.z+F.c F.z=F.t := by rw [F.c_z,t]
    calc
      T^5 = (-F.z*a^5)*(-F.c F.z*(F.c a)^5) := by
        dsimp only [T]
        rw [mul_pow]
        linear_combination -(a^5*(F.c a)^5)*cz
      _ = ((x:R)-F.z)*((x:R)-F.c F.z) := by rw [eq,ce]
      _ = _ := by rw [←zt];linear_combination cz
  have hV : V^5 = (x:R)^2-(x:R)*F.s F.t+1 := by
    simpa only [V,map_pow,map_sub,map_natCast,map_mul,map_add,map_one] using congrArg F.s hT
  have norm : (n:R)^5 = 1+(x:R)+x^2+x^3+x^4 := by
    rw [←hn,mul_pow,hT,hV,F.s_t]
    linear_combination -(x:R)^2*F.golden
  have df : T - V = (b:R)*(F.t-F.s F.t) := by
    dsimp only [V]
    rw [ht,map_add,map_mul,map_intCast,map_intCast]
    ring
  have diff2 : (T-V)^2 = 5*(b:R)^2 := by
    have five : (F.t-F.s F.t)^2=5 := by rw [F.s_t];linear_combination 4*F.golden
    rw [df,mul_pow,five,mul_comm]
  let Q := 25*b^4+25*b^2*n+5*n^2
  have hq : (T-V)^4+5*(T-V)^2*(T*V)+5*(T*V)^2=(Q:R) := by
    rw [show (T-V)^4=((T-V)^2)^2 by ring,diff2,hn]
    dsimp only [Q]
    push_cast
    ring
  have d : (b:R)*(F.t-F.s F.t)*(Q:R)=-(x:R)*(F.t-F.s F.t) := by
    rw [←df,←hq,←fifth_difference,hT,hV]
    ring
  have e : ((x:ℤ):R) = ((-b*Q:ℤ):R) := by
    push_cast
    apply mul_right_cancel₀ (sub_ne_zero.mpr F.t_ne)
    linear_combination d
  apply integer_obstruction (x:ℤ) n b (by omega)
  · exact_mod_cast norm
  · exact Int.cast_inj.mp e

end NagellFive.Fifth

open scoped ComplexConjugate

namespace NagellFive.Fifth

private theorem fifth_size_contradiction {x a b : ℝ} (hx : 1024 ≤ x)
    (ha : 0 ≤ a) (hD : 5 ≤ a^2) (hA : b^2 = 1+x+x^2+x^3+x^4)
    (small : x^2 * a < 2*b) : False := by
  have hx1 : 1 ≤ x := by linarith
  have xp : 0 < x := by linarith
  have l1 : 1 ≤ x^3 := one_le_pow₀ hx1
  have l2 : x ≤ x^3 := by simpa using pow_le_pow_right₀ hx1 (by decide : 1 ≤ 3)
  have l3 : x^2 ≤ x^3 := pow_le_pow_right₀ hx1 (by decide : 2 ≤ 3)
  have l4 : 16*x^3 < x*x^3 :=
    mul_lt_mul_of_pos_right (show 16 < x by linarith) (by positivity)
  have h : (x^2*a)^2 < (2*b)^2 :=
    pow_lt_pow_left₀ small (by positivity) (by decide)
  have g : 5*x^4 ≤ (x^2*a)^2 := calc
    _ ≤ a^2 * x^4 := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = _ := by ring
  rw [mul_pow (2:ℝ) b 2,hA] at h
  linarith only [l1,l2,l3,l4,g,h]

theorem impossible_norm {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (F : Fifth R) {x : ℕ} (hx : 1024 ≤ x) {A D : R} {f : R →+* ℂ}
    (compat : ∀ u : R, f (F.c u)=conj (f u)) (five : F.toFive D=0)
    (dn : f D≠0)
    (scaled : ((x:ℝ)*‖f D‖)*((x:ℝ)*‖f (F.s D)‖) < 2*‖f A‖*‖f (F.s A)‖)
    (norm : (A*F.c A)*F.s (A*F.c A)=1+(x:R)+(x:R)^2+(x:R)^3+(x:R)^4) :
    False := by
  let T := D*F.c D
  have ct : F.c T=T := by dsimp only [T];rw [map_mul,F.cc,mul_comm]
  have fx : F.s (T*F.s T)=T*F.s T := by rw [map_mul,F.ss,ct,mul_comm]
  obtain ⟨n,hn⟩ := F.fixed_integer fx
  have cn {u : R} (hu : u≠0) : F.c u≠0 := by
    intro h
    apply hu
    rw [←F.cc u,h,map_zero]
  have d0 : D≠0 := by intro h; exact dn (by rw [h,map_zero])
  have t0 : T≠0 := mul_ne_zero d0 (cn d0)
  have v0 : F.s T≠0 := by
    intro h
    apply cn t0
    rw [←F.ss T,h,map_zero]
  have n0 : n≠0 := by
    intro h
    apply mul_ne_zero t0 v0
    rw [hn,h,Int.cast_zero]
  have nf : (n : ZMod 5) = 0 := by
    rw [← map_intCast F.toFive n,← hn]
    dsimp only [T]
    rw [map_mul,map_mul,five,zero_mul,zero_mul]
  have dv : (5 : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n 5).mp nf
  have large : 5 ≤ |(n:ℝ)| := by
    obtain ⟨k,hk⟩ := dv
    rcases (show 5 ≤ n ∨ n ≤ -5 by omega) with h|h
    · exact (show (5:ℝ) ≤ (n:ℝ) by exact_mod_cast h).trans (le_abs_self _)
    · have h' : 5 ≤ -n := by omega
      exact (show (5:ℝ) ≤ -(n:ℝ) by exact_mod_cast h').trans (neg_le_abs _)
  have key (u : R) : ‖f ((u*F.c u)*F.s (u*F.c u))‖ =
      (‖f u‖ * ‖f (F.s u)‖)^2 := by
    simp only [map_mul,F.sc,compat,Complex.norm_mul,Complex.norm_conj]
    ring
  have hD : 5 ≤ (‖f D‖ * ‖f (F.s D)‖)^2 := by
    rw [← key D,hn,map_intCast,Complex.norm_intCast]
    exact large
  have hA : (‖f A‖ * ‖f (F.s A)‖)^2 =
      1+(x:ℝ)+(x:ℝ)^2+(x:ℝ)^3+(x:ℝ)^4 := by
    have h : 1+(x:R)+(x:R)^2+(x:R)^3+(x:R)^4 = ((1+x+x^2+x^3+x^4 : ℕ):R) := by simp
    rw [← key A,norm,h,map_natCast,Complex.norm_natCast]
    simp
  apply fifth_size_contradiction (x:=(x:ℝ)) (by exact_mod_cast hx)
    (mul_nonneg (Complex.norm_nonneg _) (Complex.norm_nonneg _)) hD hA
  linarith only [scaled]

end NagellFive.Fifth
