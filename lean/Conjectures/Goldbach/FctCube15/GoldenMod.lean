import Conjectures.Goldbach.FctCube15.GoldenBase

namespace FctCube15.Golden

theorem red2_zero (x : R) : red 2 x = 0 ↔ (2:R) ∣ x := by
  change _ ↔ algebraMap ℤ R 2 ∣ x
  rw [QuadraticAlgebra.algebraMap_dvd_iff]
  constructor
  · intro h
    have a := congrArg QuadraticAlgebra.re h
    have b := congrArg QuadraticAlgebra.im h
    rw [red_re,QuadraticAlgebra.re_zero,ZMod.intCast_zmod_eq_zero_iff_dvd] at a
    rw [red_im,QuadraticAlgebra.im_zero,ZMod.intCast_zmod_eq_zero_iff_dvd] at b
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    ext
    · rw [red_re,QuadraticAlgebra.re_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact a
    · rw [red_im,QuadraticAlgebra.im_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact b

private def small8 (x : Rn 8) : Prop := x=1 ∨ x=5

private def sq8 (x : Rn 8) : Prop := small8 x ∨ x=⟨1,1⟩ ∨ x=⟨5,5⟩ ∨
    x=⟨2,3⟩ ∨ x=⟨2,7⟩ ∨ x=0 ∨ x=4 ∨ x=⟨0,4⟩ ∨ x=⟨4,4⟩

private theorem square8 {x : R} (hx : IsSquare x) : sq8 (red 8 x) := by
  obtain ⟨⟨a,b⟩,h⟩ := hx.map (red 8)
  rw [h]
  exact (by unfold sq8 small8; decide +kernel :
     ∀ a b : ZMod 8, sq8 ((⟨a,b⟩:Rn 8)*⟨a,b⟩)) a b

private def even8 (x : Rn 8) : Prop := x.re.val % 2 = 0 ∧ x.im.val % 2 = 0

private theorem even8_of {x : R} (hx : red 2 x=0) : even8 (red 8 x) := by
  obtain ⟨ha,hb⟩ : 2 ∣ x.re ∧ 2 ∣ x.im := QuadraticAlgebra.algebraMap_dvd_iff.mp
    (show algebraMap ℤ R 2 ∣ x from (red2_zero x).mp hx)
  unfold even8
  rw [red_re,red_im]
  have a : ((x.re:ZMod 8).val:ℤ) = x.re % 8 := by rw [ZMod.val_intCast]; omega
  have b : ((x.im:ZMod 8).val:ℤ) = x.im % 8 := by rw [ZMod.val_intCast]; omega
  omega

private def X0 (x : Rn 8) : Prop := x=⟨0,3⟩ ∨ x=⟨0,7⟩
private def X1 (x : Rn 8) : Prop := x=⟨5,1⟩ ∨ x=⟨5,5⟩ ∨ x=⟨1,1⟩ ∨ x=⟨1,5⟩

set_option maxHeartbeats 2000000 in
private theorem terminal_table (x d : Rn 8) (hx : even8 (x-red 8 phi)) (hd : small8 d)
    (hy : sq8 (x*(x+red 8 A*d)*(x+red 8 B*d))) : X0 x ∧ X1 (x+red 8 A*d) := by
  have hs : ∀ a b : ZMod 8, let z := (⟨a,b⟩:Rn 8)
    even8 (z-red 8 phi) → (∀ m : ZMod 2, let k := ((1:Rn 8)+4*(m.val:Rn 8))
    sq8 (z*(z+red 8 A*k)*(z+red 8 B*k)) → X0 z ∧ X1 (z+red 8 A*k)) := by
      unfold even8 sq8 small8 X0 X1
      decide +kernel
  obtain ⟨a,b⟩ := x
  rcases hd with rfl|rfl
  · exact hs a b hx 0 hy
  · exact hs a b hx 1 hy

set_option maxHeartbeats 4000000 in
private theorem ktable (r p q : R) (hr : r=1 ∨ r= -1 ∨ r=phi ∨ r= -phi)
    (hp : p=1 ∨ p=3) (hq : q=1 ∨ q=delta) :
    ∀ a b : ZMod 8, let z := red 8 (r*p*q)*(⟨a,b⟩:Rn 8)^2
      (small8 z → r*p*q=1 ∨ r*p*q= -3) ∧
      (X0 z → r*p*q= -phi ∨ r*p*q= 3*phi) ∧
      (X1 z → r*p*q=1 ∨ r*p*q= -3 ∨ r*p*q= -delta*phi ∨ r*p*q=3*delta*phi) := by
  unfold small8 X0 X1
  rcases hr with rfl|rfl|rfl|rfl <;> rcases hp with rfl|rfl <;>
    rcases hq with rfl|rfl <;> decide +kernel

private theorem kcases {x : R} (hx : K x) :
    (small8 (red 8 x) → Small x) ∧
    (X0 (red 8 x) → IsSquareClass x (-phi) ∨ IsSquareClass x (3*phi)) ∧
    (X1 (red 8 x) → Small x ∨ IsSquareClass x (-delta*phi) ∨ IsSquareClass x (3*delta*phi)) := by
  obtain ⟨r,p,q,z,hr,hp,hq,e⟩ := hx
  have h := ktable r p q hr hp hq (red 8 z).re (red 8 z).im
  have ee : red 8 x = red 8 (r*p*q)*(⟨(red 8 z).re,(red 8 z).im⟩:Rn 8)^2 := by
    rw [e,map_mul,map_pow]
  rw [ee]
  refine ⟨?_,?_,?_⟩
  · intro h0
    rcases h.1 h0 with u|u
    · exact .inl ⟨z,by rw [e,u]⟩
    · exact .inr ⟨z,by rw [e,u]⟩
  · intro h0
    rcases h.2.1 h0 with u|u
    · exact .inl ⟨z,by rw [e,u]⟩
    · exact .inr ⟨z,by rw [e,u]⟩
  · intro h0
    rcases h.2.2 h0 with u|u|u|u
    · exact .inl (.inl ⟨z,by rw [e,u]⟩)
    · exact .inl (.inr ⟨z,by rw [e,u]⟩)
    · exact .inr (.inl ⟨z,by rw [e,u]⟩)
    · exact .inr (.inr ⟨z,by rw [e,u]⟩)

private theorem red_one_sq {x : R} (hx : red 2 x=1) : small8 (red 8 (x^2)) := by
  have he := even8_of (x:=x-1) (by rw [map_sub,map_one,hx,sub_self])
  rw [map_sub,map_one] at he
  rw [map_pow]
  rcases hq : red 8 x with ⟨a,b⟩
  rw [hq] at he
  exact (by unfold even8 small8; decide +kernel :
    ∀ a b : ZMod 8, even8 ((⟨a,b⟩:Rn 8)-1) → small8 ((⟨a,b⟩:Rn 8)^2)) a b he

theorem mod_term {x d : R} (h : P x d) (hx : red 2 x=red 2 phi) (hd : red 2 d=1)
    (h0 : K x) (h1 : K (x+A*d^2)) :
    (IsSquareClass x (-phi) ∨ IsSquareClass x (3*phi)) ∧
    (Small (x+A*d^2) ∨ IsSquareClass (x+A*d^2) (-delta*phi) ∨
      IsSquareClass (x+A*d^2) (3*delta*phi)) := by
  have hy := square8 h
  rw [map_mul,map_mul,map_add,map_mul,map_add,map_mul] at hy
  have he := even8_of (x:=x-phi) (by rw [map_sub,hx,sub_self])
  rw [map_sub] at he
  obtain ⟨ha,hb⟩ := terminal_table _ _ he (red_one_sq hd) hy
  rw [←map_mul,←map_add] at hb
  exact ⟨(kcases h0).2.1 ha,(kcases h1).2.2 hb⟩


private theorem main_table (x : Rn 8) (hx : even8 (x-1))
    (hs : sq8 (x*(x+4)*(x+4))) : small8 x ∧ small8 (x+4) := by
  obtain ⟨a,b⟩ := x
  exact (by unfold even8 sq8 small8; decide +kernel : ∀ a b : ZMod 8, let z := (⟨a,b⟩ : Rn 8)
    even8 (z-1) → sq8 (z*(z+4)*(z+4)) → small8 z ∧ small8 (z+4)) a b hx hs

theorem mod_main {x d : R} (h : P x (2*d)) (hx : red 2 x=1) (hd : red 2 d=0 ∨ red 2 d=1)
    (h0 : K x) (h1 : K (x+A*(2*d)^2)) (h2 : K (x+B*(2*d)^2)) :
    Small x ∧ Small (x+A*(2*d)^2) ∧ Small (x+B*(2*d)^2) := by
  have hy := square8 h
  rw [map_mul,map_mul,map_add,map_mul,map_add,map_mul] at hy
  have he := even8_of (x:=x-1) (by rw [map_sub,map_one,hx,sub_self])
  rw [map_sub,map_one] at he
  suffices hh : small8 (red 8 x) ∧ small8 (red 8 x + red 8 A * red 8 ((2*d)^2)) ∧
      small8 (red 8 x + red 8 B * red 8 ((2*d)^2)) by
    rw [← map_mul,← map_add,←map_mul,←map_add] at hh
    exact ⟨(kcases h0).1 hh.1,(kcases h1).1 hh.2.1,(kcases h2).1 hh.2.2⟩
  rcases hd with hz|hz
  · obtain ⟨z,rfl⟩ := (red2_zero d).mp hz
    have hm : red 8 ((2*(2*z))^2)=0 := by
      rw [show (2*(2*z))^2=(16:R)*z^2 by ring,map_mul,
        show red 8 16=0 by decide +kernel,zero_mul]
    rw [hm,mul_zero,mul_zero,add_zero] at hy ⊢
    have hh : small8 (red 8 x) := by
      rcases hq : red 8 x with ⟨a,b⟩
      rw [hq] at he hy
      exact (by unfold even8 sq8 small8; decide +kernel : ∀ a b : ZMod 8, let z := (⟨a,b⟩:Rn 8)
        even8 (z-1) → sq8 (z*z*z) → small8 z) a b he hy
    exact ⟨hh,hh,hh⟩
  · have hm : red 8 ((2*d)^2)=4 := by
      rw [mul_pow,map_mul]
      rcases red_one_sq hz with e|e <;> rw [e] <;> decide +kernel
    have ma : red 8 A*4=4 := by decide +kernel
    have mb : red 8 B*4=4 := by decide +kernel
    rw [hm,ma,mb] at hy ⊢
    have hh := main_table _ he hy
    exact ⟨hh.1,hh.2,hh.2⟩

end FctCube15.Golden
