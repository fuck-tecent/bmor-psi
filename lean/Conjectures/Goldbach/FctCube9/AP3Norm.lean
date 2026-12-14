import Conjectures.Goldbach.FctCube9.EisensteinNormBridge
namespace FctCube9
open Algebra
section
variable {R : Type*} [CommRing R] [CharZero R]
theorem eisenstein_coord_inj (w : R) (hw : w^2+w+1=0) :
    Function.Injective (fun p : ℤ × ℤ => (p.1:R) + (p.2:R)*w) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  change (a:R) + (b:R)*w = (c:R) + (d:R)*w at he
  have h : (((a-c)^2-(a-c)*(b-d)+(b-d)^2 : ℤ):R) = 0 := by
    push_cast
    linear_combination ((a:R)-c-((b:R)-d)*(1+w))*he + ((b:R)-d)^2*hw
  have h0 : (a-c)^2-(a-c)*(b-d)+(b-d)^2 = 0 := by exact_mod_cast h
  have hb : b=d := by
    by_contra hbd
    have hne : b-d≠0 := sub_ne_zero.mpr hbd
    nlinarith [sq_pos_of_ne_zero hne,sq_nonneg (2*(a-c)-(b-d))]
  rw [hb] at h0 ⊢
  simp at h0
  exact Prod.ext (sub_eq_zero.mp h0) rfl

theorem eisenstein_coord_surj (w : R) (hw : w^2+w+1=0) (x : R)
    (hx : x ∈ Algebra.adjoin ℤ ({w} : Set R)) :
    ∃ a b : ℤ, (a:R)+(b:R)*w=x := by
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    obtain rfl : x=w := Set.mem_singleton_iff.mp h
    exact ⟨0,1,by simp⟩
  | algebraMap a => exact ⟨a,0,by simp⟩
  | add x y hx hy ix iy =>
    obtain ⟨a,b,ha⟩ := ix
    obtain ⟨c,d,hc⟩ := iy
    exact ⟨a+c,b+d,by push_cast; rw [← ha,← hc]; ring⟩
  | mul x y hx hy ix iy =>
    obtain ⟨a,b,ha⟩ := ix
    obtain ⟨c,d,hc⟩ := iy
    refine ⟨a*c-b*d,a*d+b*c-b*d,?_⟩
    push_cast; rw [← ha,← hc]
    linear_combination -(b:R)*d*hw

theorem compare_sqrt_coords (w : R) (hw : w^2+w+1=0)
    {a b u v : ℤ} (he : (a:R)+(b:R)*(1+2*w) = (u:R)+(v:R)*(1+2*w)) :
    a = u ∧ b = v := by
  have h : ((a+b,2*b) : ℤ × ℤ) = (u+v,2*v) := by
    apply eisenstein_coord_inj w hw
    change ((a+b : ℤ):R)+((2*b : ℤ):R)*w = ((u+v : ℤ):R)+((2*v : ℤ):R)*w
    push_cast; linear_combination he
  rw [Prod.mk.injEq] at h
  omega

theorem eisenstein_expand (w : R) (hw : w^2+w+1=0) (r s : ℤ) :
    ((r:R)+(s:R)*(1+2*w))^3 =
    ((r*(r^2-9*s^2):ℤ):R) + ((3*s*(r^2-s^2):ℤ):R)*(1+2*w) := by
  let t := 1+2*w
  have ht : t^2 = -3 := by unfold t; linear_combination 4*hw
  push_cast
  change ((r:R)+(s:R)*t)^3 = _ + _ * t
  linear_combination (3*(r:R)*s^2+(s:R)^3*t)*ht
end

theorem norm_cube_param_generic
    {R : Type*} [CommRing R] [CharZero R] [IsDomain R] [IsPrincipalIdealRing R] (w : R)
    (hw : w^2 + w + 1 = 0)
    (hsurj : Function.Surjective (fun p : ℤ × ℤ => (p.1 : R)+(p.2 : R)*w))
    (hunit : ∀ u : Rˣ, (u : R) = 1 ∨ (u : R) = -1 ∨ (u : R) = w ∨
      (u : R) = -w ∨ (u : R) = w^2 ∨ (u : R) = -w^2)
    (a b c : ℤ) (hodd : (a+b) % 2 = 1)
    (hab : IsCoprime a b) (hc : IsCoprime c 12)
    (hN : a^2+3*b^2=c^3) :
    ∃ r s : ℤ, a = r*(r^2-9*s^2) ∧ b = 3*s*(r^2-s^2) ∧ c = r^2+3*s^2 := by
  have h₁ : IsCoprime (a:R) (b:R) := by simpa using hab.map (Int.castRingHom R)
  have h₂ : IsCoprime (c:R) 12 := by simpa using hc.map (Int.castRingHom R)
  obtain ⟨r,s,h⟩ := norm_cube_in_coordinates w hw ⟨eisenstein_coord_inj w hw,hsurj⟩ hunit a b c hodd h₁ h₂ hN
  rw [eisenstein_expand w hw] at h
  obtain ⟨ha,hb⟩ := compare_sqrt_coords w hw h
  refine ⟨r,s,ha,hb,?_⟩
  rw [ha,hb] at hN
  apply (show Odd 3 by decide).strictMono_pow.injective
  linear_combination -hN

end FctCube9
