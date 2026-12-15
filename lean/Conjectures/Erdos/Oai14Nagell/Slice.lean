import Conjectures.Erdos.Oai14Nagell.Norm
import Conjectures.Erdos.Oai14Nagell.Delta
import Conjectures.Erdos.Oai14Nagell.BinTail

namespace NagellFive.Fifth

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] (F : Fifth R)

private lemma curve_red_diff {n : ℕ} {a b : R}
    (h : red n (a-F.c a) = red n (b-F.c b)) :
    red n (F.curve a)=red n (F.curve b) := by
  unfold curve
  rw [map_mul (red n),map_mul (red n),h,red_map h F.s]

private lemma curve_red_arg {n : ℕ} {a b : R}
    (h : red n a=red n b) : red n (F.curve a)=red n (F.curve b) := by
  apply F.curve_red_diff
  rw [map_sub (red n),map_sub (red n),h,red_map h F.c]

private lemma center_cut {n d e r : ℕ} (b : Bool)
    (hr : r=3 ∨ r=7 ∨ r=9 ∨ r=11) (he : 12 ≤ e) (er : e % 10=r % 10)
    (hd : red n ((d:R)^3)=0) :
    red n (F.curve ((F.center b+(d:R))^e)) =
    red n (F.curve (F.center b^r+(e:R)*(d:R)*F.center b^(r-1)+
      (e.choose 2:R)*(d:R)^2*F.center b^(r-2))) := by
  let C := F.center b
  let k := (e-r)/10
  let U := (C^10)^k
  let W := C^r+(e:R)*(d:R)*C^(r-1)+(e.choose 2:R)*(d:R)^2*C^(r-2)
  have period (i : ℕ) (hi : i≤ r) : C^(e-i)=U*C^(r-i) := by
    have s : e-i=10*k+(r-i) := by dsimp only [k];omega
    rw [s,pow_add,pow_mul]
  have p0 : C^e=U*C^r := by simpa only [Nat.sub_zero] using period 0 (Nat.zero_le r)
  have hc : F.c U=U := by
    dsimp only [U,C]
    rw [map_pow,(F.tenth_real b).1]
  have hu : U*F.s U=1 := by
    dsimp only [U,C]
    rw [map_pow,←mul_pow,(F.tenth_real b).2,one_pow]
  have h : red n ((C+(d:R))^e)=red n (U*W) := by
    have cut := (red_eq (n:=n)).mpr ((red_zero.mp hd).trans (cubic_tail C (d:R) e))
    refine cut.trans (congrArg (red n) ?_)
    rw [p0,period 1 (by omega),period 2 (by omega)]
    dsimp only [W]
    ring
  exact (F.curve_red_arg h).trans (by rw [F.curve_mul hc,hu,one_mul])

private lemma drop_square {n : ℕ} {D : R} (hd : red n (D^2)=0) (x y z : R) :
    red n ((x+y*D^2)*z)=red n (x*z) := by
  simp only [map_add,map_mul,hd,mul_zero,add_zero]

lemma slice {n d e r : ℕ} (b : Bool)
    (hr : r=3 ∨ r=7 ∨ r=9 ∨ r=11) (he : 12 ≤ e) (er : e % 10=r % 10)
    (dv : n ∣ d^(if r=11 then 3 else 2)) :
    red n (F.curve ((F.center b+(d:R))^e)) =
      red n (((NagellFive.sign r:R)+(branch b r:R)*((if r=11 then e.choose 2 else e : ℕ):R)*
        (d:R)^(if r=11 then 2 else 1))*F.curve F.z) := by
  have dr {i : ℕ} (hi : (if r=11 then 3 else 2) ≤ i) : red n ((d:R)^i)=0 := by
    apply red_zero.mpr
    have v : (n:R) ∣ ((d^i:ℕ):R) :=
      map_dvd (Nat.castRingHom R) (dv.trans (pow_dvd_pow d hi))
    rwa [Nat.cast_pow] at v
  refine (F.center_cut b hr he er (dr (i:=3) (by split <;> decide))).trans ?_
  let C := F.center b
  let a : ℕ := if r=11 then e.choose 2 else e
  let m : ℕ := if r=11 then 2 else 1
  let D := (a:R)*(d:R)^m
  let j := if r=11 then 9 else r-1
  let Y := C^r+D*C^j
  let W := C^r+(e:R)*(d:R)*C^(r-1)+(e.choose 2:R)*(d:R)^2*C^(r-2)
  have ds : F.s D=D := by simp only [D,map_mul,map_pow,map_natCast]
  have dc : F.c D=D := by simp only [D,map_mul,map_pow,map_natCast]
  have dd : red n (D^2)=0 := by
    have ge : (if r=11 then 3 else 2) ≤ m*2 := by dsimp only [m];split <;> decide
    dsimp only [D]
    rw [mul_pow,←pow_mul,map_mul,dr ge,mul_zero]
  have eq : red n (F.curve W) = red n (F.curve Y) := by
    by_cases h : r=11
    · let L := (e:R)*(d:R)*C^(r-1)
      have hc : F.c L=L := by
        dsimp only [L,C]
        rw [show r-1=10 by omega,map_mul,map_mul,map_natCast,map_natCast,
          (F.tenth_real b).1]
      have ew : W=Y+L := by
        simp only [W,Y,L,D,a,m,j,if_pos h,show r-2=9 by omega]
        ring
      apply F.curve_red_diff
      rw [ew,map_add,hc,add_sub_add_right_eq_sub]
    · have z2 : red n ((d:R)^2)=0 := dr (by simp [h])
      apply F.curve_red_arg
      simp only [W,Y,D,a,m,j,if_neg h,pow_one,map_add (red n),map_mul (red n),
        z2,mul_zero,zero_mul,add_zero]
  have hy : Y-F.c Y =
      (F.evalPair (coeff b r)+D*F.evalPair (coeff b j))*(F.z-F.c F.z) := by
    dsimp only [Y,C]
    rw [map_add,map_mul,dc]
    linear_combination F.anti b r + D*F.anti b j
  obtain ⟨an,ax⟩ := coefficient_table b hr
  have cross : (coeff b r).cross (coeff b j) = branch b r := ax
  rw [eq,F.eval_curve _ _ _ ds hy,an,cross,drop_square dd]
  apply congrArg (red n)
  dsimp only [D,a,m]
  ring

end NagellFive.Fifth
