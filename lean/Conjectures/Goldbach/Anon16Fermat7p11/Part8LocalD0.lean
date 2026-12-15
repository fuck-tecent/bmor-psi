import Conjectures.Goldbach.Anon16Fermat7p11.Part8Point

/- The ramified branch lands deep enough in the disc at infinity to
rule out torsion directly. No counts over finite extensions are needed. -/
noncomputable section
namespace F711.Infinity
open Polynomial LocalC
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def l : R := 4+3*tr+tr^2
theorem l_spec : piC*inc l = 7 := by
  change (2-t)*(4+3*t+t^2) = 7
  linear_combination -cubic

theorem root_unit {x y : ℤ} {g : K} (hc : IsCoprime x y)
    (h7 : (7:ℤ) ∣ x+y) (hg : Q t x y = (2-t)*g^11) :
    ∃ G : R, inc G = g ∧ red G ≠ 0 ∧ red ((x:R)-y) ≠ 0 := by
  obtain ⟨b,hb⟩ := h7
  have hxy : (x:K)+y = 7*b := by exact_mod_cast hb
  have hxr : (x:ZMod 7)+y = 0 := by
    rw [← Int.cast_add]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨b,hb⟩
  have hy : (y:ZMod 7) ≠ 0 := by
    intro he
    have hx : (x:ZMod 7) = 0 := by simpa [he] using hxr
    obtain ⟨m,n,hm⟩ := hc
    have e := congrArg (Int.castRingHom (ZMod 7)) hm
    simp [hx,he] at e
  have hx : (x:ZMod 7) = -y := eq_neg_of_add_eq_zero_left hxr
  let u : R := 7*l*b^2-x*y
  have hu : inc u = g^11 := by
    apply mul_left_cancel₀ pi_ne
    simp only [u,map_sub,map_mul,map_intCast,map_pow,map_ofNat]
    rw [show piC*g^11 = Q t x y from hg.symm]
    unfold Q
    calc
      _ = (7*(b:K))^2-piC*x*y := by linear_combination 7*(b:K)^2*l_spec
      _ = _ := by rw [← hxy]; unfold piC; ring
  have hred : red u ≠ 0 := by
    simp only [u,map_sub,map_mul,map_intCast,map_pow,map_ofNat,show (7:ZMod 7)=0 by decide,hx]
    simp [hy]
  obtain ⟨m,hm⟩ := clear g
  suffices ∀ n : ℕ, ∀ G : R, inc G = piC^n*g → ∃ G : R, inc G = g ∧ red G ≠ 0 ∧
      red ((x:R)-y) ≠ 0 from this m ⟨_,hm⟩ rfl
  intro n
  induction n with
  | zero =>
    intro G hG
    rw [pow_zero,one_mul] at hG
    have e : G^11 = u := inc_inj (by rw [map_pow,hG,hu])
    refine ⟨G,hG,fun h => hred (by rw [← e,map_pow,h];simp),?_⟩
    rw [map_sub,map_intCast,map_intCast,hx,sub_eq_add_neg,← neg_add,← two_mul]
    exact neg_ne_zero.mpr (mul_ne_zero (by decide) hy)
  | succ n ih =>
    intro G hG
    have e : G^11 = (rho^(n+1))^11*u := inc_inj (by
      rw [map_pow,hG,map_mul,map_pow,map_pow,hu,mul_pow];rfl)
    have er := congrArg red e
    simp [red_rho] at er
    obtain ⟨w,hw⟩ := (red_zero G).mp er
    apply ih w
    rw [hw,map_mul,show inc rho = piC from rfl,pow_succ',mul_assoc] at hG
    exact mul_left_cancel₀ pi_ne hG

def qPoly (V : R) : R[X] :=
  C (4*l*V^2)*X^11-C ((rho^4 * (tr-1)^4 * (2*tr+3)^2)*V^2)

theorem q_spec (V : R) :
    (7*qPoly V).map inc = C (piC^5*inc V)^2*substX d0 := by
  have h₀ : piC^3 = 7*(t-1)^2 := by unfold piC; linear_combination -cubic
  have h₁ : 7*(4*inc l*inc V^2) = (piC^5*inc V)^2*196*(piC⁻¹)^11 := by
    field_simp [pi_ne]
    linear_combination 28*(inc V)^2*l_spec
  have h₂ : 7*(piC^4*(t-1)^4*(2*t+3)^2*inc V^2) =
      (piC^5*inc V)^2*((4*t^2+12*t+9)/7) := by
    linear_combination -piC^4*(2*t+3)^2*(inc V)^2*(piC^3+7*(t-1)^2)*h₀/7
  simp only [qPoly,Polynomial.map_mul,Polynomial.map_ofNat,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_one,
    map_C,map_X,map_mul,map_pow,map_sub,map_add,map_one,map_ofNat,show inc rho = piC from rfl,
    show inc tr = t from rfl,d0,subst_C,subst_X]
  have e₁ := congrArg (C : K →+* K[X]) h₁
  have e₂ := congrArg (C : K →+* K[X]) h₂
  simp only [map_mul,map_pow,map_ofNat,map_sub,map_add,map_one] at e₁ e₂
  linear_combination X^11*e₁-e₂

theorem ramified_infinite {x y a : ℤ} {g : K} (hc : IsCoprime x y)
    (hs : x+y ≠ 0) (h7 : (7:ℤ) ∣ x+y) (ha : 7*(x+y)=a^11)
    (hg : Q t x y = (2-t)*g^11) :
    ¬ Torsion (abel d0 (g/(a:K)^2) (((x:K)-y)/((x:K)+y))) := by
  obtain ⟨G,hG,hGu,hd⟩ := root_unit hc h7 hg
  obtain ⟨U,hU⟩ := (J4.unit hGu).exists_left_inv
  obtain ⟨W,hW⟩ := (J4.unit hd).exists_left_inv
  have eU : inc U*g = 1 := by simpa only [map_mul,map_one,hG] using congrArg inc hU
  have eW : inc W*((x:K)-y) = 1 := by
    simpa only [map_mul,map_sub,map_intCast,map_one] using congrArg inc hW
  have ha' : 7*((x:K)+y) = (a:K)^11 := by exact_mod_cast ha
  have hs' : (x:K)+y ≠ 0 := by exact_mod_cast hs
  have ha0 : (a:K) ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 11 ≠ 0)] at ha'
    exact (mul_ne_zero (by norm_num) hs') ha'
  obtain ⟨b,hb⟩ := prime_seven.dvd_of_dvd_pow (n := 11)
    (show (7:ℤ) ∣ a^11 by rw [← ha]; exact dvd_mul_right _ _)
  have hb' : (a:K) = 7*b := by exact_mod_cast hb
  let s : R := 7*l*b^2*U
  have es : inc s*(piC*(g/(a:K)^2)) = 1 := by
    simp only [s,map_mul,map_pow,map_intCast,map_ofNat]
    field_simp [ha0]
    rw [hb']
    calc
      _ = 7*(b:K)^2*(piC*inc l)*(inc U*g) := by ring
      _ = _ := by rw [l_spec,eU]; ring
  let V : R := G^5*b*W
  have ev : (piC*(g/(a:K)^2))^5 = piC^5*inc V*(((x:K)-y)/((x:K)+y)) := by
    simp only [V,map_mul,map_pow,map_intCast,hG]
    field_simp [ha0,hs']
    have hsum : (x:K)+y = (a:K)^10*b := by
      apply mul_left_cancel₀ (by norm_num : (7:K) ≠ 0)
      rw [ha',pow_succ,← mul_assoc,mul_comm 7,mul_assoc,← hb']
    rw [hsum]
    linear_combination -piC^5*g^5*(a:K)^10*b*eW
  have hv : piC^5*inc V ≠ 0 := by
    intro h
    rw [h,zero_mul] at ev
    have h0 := eq_zero_of_pow_eq_zero ev
    rw [h0,mul_zero] at es
    exact zero_ne_one es
  apply order_infinite (toD_point hs ha hg) ev hv s es _ (qPoly V) (q_spec V)
  simp only [s,map_mul,map_ofNat,show (7:ZMod 7) = 0 by decide,zero_mul]

end F711.Infinity
end
