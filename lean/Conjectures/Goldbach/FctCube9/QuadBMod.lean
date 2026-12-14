import Conjectures.Goldbach.FctCube9.QuadBAdj
import Conjectures.Goldbach.FctCube9.C9CubicFactors

open NumberField FctCube9.PureCubic FctCube9.Rational

namespace FctCube9.Quad

theorem plain_expansion (r s t : ℤ) :
    (expr r s t)^2 = expr (sqC r s t) (sqD r s t) (sqE r s t) := by
  unfold expr sqC sqD sqE
  push_cast
  linear_combination ((t:𝓞 K)^2*A + 2*s*t-3*t^2)*A_relation

theorem twist_expansion (r s t : ℤ) :
    PureCubic.e * (expr r s t)^2 =
    expr (-5*sqC r s t + 6*sqD r s t) (3*sqC r s t - 5*sqD r s t + 6*sqE r s t)
      (sqC r s t - 5*sqE r s t) :=
  cubic_unit_square_expansion A A_relation r s t

theorem square_pattern : ∀ r s t : ZMod 4,
    let c := r^2 + 12*s*t - 18*t^2
    let d := 2*r*s + 6*t^2
    let f := s^2 + 2*r*t - 6*s*t + 9*t^2
    (2*c=2 → 2*d=0 ∧ 2*f=d) ∧
    (2*(-5*c + 6*d)=2 → 2*(3*c-5*d+6*f)=2 ∧ (-5*c+6*d)+(3*c-5*d+6*f)=2) := by
  decide

theorem pattern_lift {x y z : ℤ} (hx : x % 2=1)
    (hsq : ∃ w : 𝓞 K, expr x y z=w^2 ∨ expr x y z=PureCubic.e*w^2) :
    (y % 2=0 ∧ (2*z-y) % 4=0) ∨ (y % 2=1 ∧ (x+y) % 4=2) := by
  have zz (n : ℤ) : ((n : ZMod 4).val : ℤ) = n % 4 := by rw [ZMod.val_intCast]; omega
  have h2x : 2*(x:ZMod 4)=2 := by
    apply ZMod.val_injective
    have h := zz (2*x)
    push_cast at h
    have h' : ((2:ZMod 4).val : ℤ)=2 := by decide
    omega
  obtain ⟨w,hw⟩ := hsq
  obtain ⟨r,s,t,hr⟩ := integralCoordinates w
  change w = expr r s t at hr
  rw [hr] at hw
  have H := square_pattern r s t
  let c := sqC r s t
  let d := sqD r s t
  let f := sqE r s t
  have hg : (2*(c:ZMod 4)=2 → 2*(d:ZMod 4)=0 ∧ 2*(f:ZMod 4)=d) ∧
      (2*((-5*c + 6*d:ℤ):ZMod 4)=2 → 2*((3*c-5*d+6*f:ℤ):ZMod 4)=2 ∧
      ((-5*c+6*d:ℤ):ZMod 4)+((3*c-5*d+6*f:ℤ):ZMod 4)=2) := by
    unfold c d f sqC sqD sqE
    push_cast
    exact H
  rcases hw with hw|hw
  · rw [plain_expansion] at hw
    obtain ⟨hc,hd,hf⟩ := expr_unique hw
    rw [← show x=c from hc,← show y=d from hd,← show z=f from hf] at hg
    obtain ⟨hy,hz⟩ := hg.1 h2x
    have hym := zz (2*y)
    have hzm := zz (2*z-y)
    push_cast at hym hzm
    rw [hy] at hym
    rw [hz,sub_self] at hzm
    simp at hym hzm
    left; omega
  · rw [twist_expansion] at hw
    obtain ⟨hc,hd,_⟩ := expr_unique hw
    rw [← show x= -5*c+6*d from hc,← show y=3*c-5*d+6*f from hd] at hg
    obtain ⟨hy,hz⟩ := hg.2 h2x
    have hym := zz (2*y)
    have hzm := zz (x+y)
    push_cast at hym hzm
    rw [hy] at hym
    rw [hz] at hzm
    norm_num at hym hzm
    right; omega

theorem norm_pattern {x y z w : ℤ} (hx : x % 2=1)
    (hc : IsCoprime (expr x y z) (adj x y z)) (hn : FctCube9.PureCubic.N x y z=w^2) :
    (y % 2=0 ∧ (2*z-y) % 4=0) ∨ (y % 2=1 ∧ (x+y) % 4=2) := by
  apply pattern_lift hx
  apply extract_sq (w:=w) hc
  · rw [prod_adj,hn,Int.cast_pow]
  · rw [expr,norm_z,hn]


end FctCube9.Quad
