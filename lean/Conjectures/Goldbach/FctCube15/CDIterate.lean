import Conjectures.Goldbach.FctCube15.CDNext

namespace FctCube15.CD

open Polynomial

def Halves : Prop :=
  ∀ U V : ℚ[X], Good U V → U ∣ V^2 + A*V - X^5 →
    (U.coeff 0=0 → V.coeff 0=0) → U≠X^2 → ∃ L G H D, Step U L G H D

private theorem odd125 : Div2 1 ((125:ℚ)-1) := by
  rw [show (125:ℚ)-1=2*(62:ℕ) by norm_num]
  exact Div2.two.left (Div2.nat 62)

theorem constant_zero {U V : ℚ[X]} (hv : PD 1 V)
    (he : U ∣ V^2 + A*V - X^5) (hu : U.coeff 0=0) : V.coeff 0=0 := by
  obtain ⟨W,h⟩ := he
  have e := congrArg (fun p : ℚ[X] => p.coeff 0) h
  have ha : A.coeff 0=125 := by simp [A, coeff_X_pow]
  simp only [coeff_add,coeff_sub,sq,mul_coeff_zero,ha,hu,coeff_X_pow] at e
  norm_num at e
  have h1 : Div2 1 (V.coeff 0 + 125 - 1) := by
    rw [add_sub_assoc]
    exact (hv 0).add odd125
  have h2 : (V.coeff 0 + 125)*V.coeff 0 = 0 := by linarith only [e]
  exact (mul_eq_zero.mp h2).resolve_left h1.odd.1

theorem all_levels (hh : Halves) (n : ℕ) {U V : ℚ[X]} (hg : Good U V)
    (he : U ∣ V^2 + A*V-X^5) : PD (n+1) (U-X^2) := by
  induction n generalizing U V with
  | zero => exact hg.2.2.1
  | succ n ih =>
    by_cases hu : U = X^2
    · rw [hu,sub_self]; exact PD.zero _
    obtain ⟨L,G,H,D,hs⟩ := hh U V hg he (constant_zero hg.2.2.2 he) hu
    obtain ⟨W,hw,hw'⟩ := next_good hs
    exact step_lift hg.2.2.1 hs (ih hw hw')

theorem halves_zero (hh : Halves) {U V : ℚ[X]} (hg : Good U V)
    (he : U ∣ V^2 + A*V-X^5) : U = X^2 := by
  apply sub_eq_zero.mp
  ext k
  rw [coeff_zero]
  exact Div2.all_eq_zero (fun n => all_levels hh n hg he k)

private theorem slope_exists {x y : ℚ} (hx : Div2 1 x) (hy : Div2 1 y) :
    ∃ m : ℚ, Div2 1 m ∧
      (2*y+(125+50*x+10*x^2))*m = 5*x^4-(50+20*x)*y := by
  have h50 : Div2 0 50 := Div2.nat 50
  have h20 : Div2 0 20 := Div2.nat 20
  have h10 : Div2 0 10 := Div2.nat 10
  have h5 : Div2 0 5 := Div2.nat 5
  have hx2 : Div2 1 (x^2) := by rw [sq]; exact hx.left hx.integral
  have hx4 : Div2 1 (x^4) := by rw [show x^4=x^2*x^2 by ring]; exact hx2.left hx2.integral
  have hd : Div2 1 (2*y+(125+50*x+10*x^2)-1) := by
    rw [show 2*y+(125+50*x+10*x^2)-1=2*y+((125-1)+50*x+10*x^2) by ring]
    exact (Div2.two.left hy.integral).add ((odd125.add (h50.right hx)).add (h10.right hx2))
  have hu := (h5.right hx4).sub ((h50.add (h20.left hx.integral)).right hy)
  exact ⟨_,hu.left hd.odd.2,by rw [mul_left_comm,mul_inv_cancel₀ hd.odd.1,mul_one]⟩

private theorem tangent_good {x y m : ℚ} (hx : Div2 1 x) (hy : Div2 1 y)
    (hm : Div2 1 m) : Good ((X-C x)^2) (C y+C m*(X-C x)) := by
  refine ⟨(monic_X_sub_C x).pow _,by rw [natDegree_pow,natDegree_X_sub_C,mul_one],?_,?_⟩
  · rw [show (X-C x)^2-X^2=C x*(C x-X-X) by ring]
    exact (PD.const hx).left (((PD.const hx.integral).sub PD.var).sub PD.var)
  · exact (PD.const hy).add ((PD.const hm).left (PD.var.sub (PD.const hx.integral)))

private theorem tangent_dvd {x y m : ℚ}
    (he : y^2+(125+50*x+10*x^2)*y=x^5)
    (hm : (2*y+(125+50*x+10*x^2))*m=5*x^4-(50+20*x)*y) :
    (X-C x)^2 ∣ (C y+C m*(X-C x))^2 + A*(C y+C m*(X-C x)) - X^5 := by
  let T := X-C x
  refine ⟨(C m)^2+(50+20*C x)*C m+10*C y + 10*C m*T -
    (T^3+5*C x*T^2+10*(C x)^2*T+10*(C x)^3),?_⟩
  have h := congrArg (C : ℚ →+* ℚ[X]) he
  have h' := congrArg (C : ℚ →+* ℚ[X]) hm
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat] at h h'
  unfold A T
  linear_combination h + (X-C x)*h'

theorem local_of_halves (hh : Halves) : LocalBound := by
  intro x y hx hy he
  have i := Div2.even hx
  have j := Div2.even hy
  obtain ⟨m,hm,hs⟩ := slope_exists i j
  have eq := halves_zero hh (tangent_good i j hm) (tangent_dvd he hs)
  have e := congrArg (fun p : ℚ[X] => p.coeff 0) eq
  simp [sq] at e
  exact e

end FctCube15.CD
