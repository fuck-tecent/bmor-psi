import Conjectures.Goldbach.FctCube15.Norm
import Conjectures.Goldbach.FctCube15.Squares

namespace FctCube15

private theorem square_mod_eight {x : ℤ} (ho : x % 2 = 1) : x^2 % 8 = 1 := by
  rw [sq,Int.mul_emod]
  rcases (show x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 by omega) with h|h|h|h <;>
    rw [h] <;> decide

set_option maxHeartbeats 1000000 in
private theorem seven_table : ∀ x y : ZMod 7,
    let a := x^2
    let g := a^4+30*a^2*y^2+45*y^4
    let f := 5*a^4+30*a^2*y^2+9*y^4
    (∀ r : ZMod 7, g=r^2 → ∀ t : ZMod 7, t^2=a*g+2*(y*f) → y=0) := by
  decide +kernel

theorem moreG {v w m r t : ℤ} (hm : v=m^2) (hr : G v w = r^2)
    (ht : t^2=v*G v w+2*(w*H v w)) (ho : v % 2 = 1) (he : w % 2 = 0) :
    (28:ℤ) ∣ w := by
  have h7 : (7:ℤ) ∣ w := by
    change ((7:ℕ):ℤ) ∣ w
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    subst v
    unfold G H at *
    have hr' := congrArg (fun a : ℤ => (a : ZMod 7)) hr
    have ht' := congrArg (fun a : ℤ => (a : ZMod 7)) ht
    push_cast at hr' ht'
    exact seven_table m w r hr' t ht'
  have h4 : (4:ℤ) ∣ w := by
    have hm' : m % 2 = 1 := by
      by_contra h
      have hd : (2:ℤ) ∣ m := by omega
      have h' : (2:ℤ) ∣ v := hm ▸ dvd_pow hd (by decide)
      omega
    have hv := square_mod_eight hm'
    rw [← hm] at hv
    have hw : (2:ℤ) ∣ w^4 := dvd_pow (by omega) (by decide)
    have hv4 : v^4 % 2 = 1 := by
      rw [show v^4=(v^2)^2 by ring,sq,Int.mul_emod,show v^2 % 2 = 1 by rw [sq,Int.mul_emod,ho]; decide]
      decide
    have hh : H v w % 2 = 1 := by
      unfold H
      rw [mul_assoc 30]
      omega
    have hg : G v w % 2 = 1 := by
      unfold G
      rw [mul_assoc 30]
      omega
    have hg8 : G v w % 8 = 1 := by
      rw [hr] at hg ⊢
      apply square_mod_eight
      by_contra h
      have h' : (2:ℤ) ∣ r^2 := dvd_pow (by omega) (by decide)
      omega
    have hp : (v*G v w) % 8 = 1 := by rw [Int.mul_emod,hv,hg8]; decide
    have ht8 := square_mod_eight (x:=t) (by
      by_contra h
      have h' : (2:ℤ) ∣ t^2 := dvd_pow (by omega) (by decide)
      omega)
    have hc : IsCoprime (4:ℤ) (H v w) :=
      (Int.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ (2:ℤ) ∣ H v w)).pow_left (m:=2)
    exact hc.dvd_of_dvd_mul_right (by omega)
  omega

private theorem hp5 : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_five

theorem moreH {v w m r s t σ : ℤ} (hc : IsCoprime v w) (hm : w=10*m^2)
    (hr : H v w=5*r^2) (hs : s^2+3*σ*t^2=v*G v w) (ht : 2*t^2=w*H v w) :
    v^2 % 5 = 1 ∧ t^2=25*m^2*r^2 := by
  have ht' : t^2=25*m^2*r^2 := by
    rw [hr,hm] at ht
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination ht
  refine ⟨?_,ht'⟩
  have hw : (5:ℤ) ∣ w := by omega
  have hv : ¬ (5:ℤ) ∣ v := fun h => FctCube9.Mordell.no_common hc hp5 h hw
  have h5 : (5:ℤ) ∣ s^2-v^5 := by
    unfold G at hs
    refine ⟨v*(6*v^2*w^2+9*w^4)-15*σ*m^2*r^2,?_⟩
    linear_combination hs-3*σ*ht'
  have hs' : (s:ZMod 5)^2=(v:ZMod 5)^5 := by
    have h : ((s^2-v^5:ℤ):ZMod 5)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h5
    push_cast at h
    exact sub_eq_zero.mp h
  have hv' : (v:ZMod 5) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hv
  have h : ∀ a b : ZMod 5, a ≠ 0 → b^2=a^5 → a^2=1 := by decide
  have he : ((v^2:ℤ):ZMod 5) = ((1:ℤ):ZMod 5) := by push_cast; exact h v s hv' hs'
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp he


private theorem eighth_residue (x : ℤ) : x^8 % 8 = x % 2 ∧ (x^8 % 3 = 0 ∨ x^8 % 3 = 1) := by
  constructor
  · have h : x^8 % 8 = (x % 8)^8 % 8 :=
      (show x ≡ x % 8 [ZMOD 8] from (Int.emod_emod x 8).symm).pow 8
    rw [h,show x % 2 = x % 8 % 2 by omega]
    have h₀ := Int.emod_nonneg x (by decide : (8:ℤ) ≠ 0)
    have h₁ := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 8)
    interval_cases x % 8 <;> decide
  · have h : x^8 % 3 = (x % 3)^8 % 3 :=
      (show x ≡ x % 3 [ZMOD 3] from (Int.emod_emod x 3).symm).pow 8
    rw [h]
    rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h|h|h <;> rw [h] <;> decide

private theorem divisors8 {u v D n : ℤ} (hc : IsCoprime u v)
    (hD : D=1125 ∨ D=18000) (he : u*v=D*n^8) (ho : u % 2 = 1) :
    ∃ d e : ℤ, d ∣ u ∧ e ∣ v ∧ d*e=D ∧
      ((d=1 ∧ e=D) ∨ (d=9 ∧ (e=125 ∨ e=2000)) ∨ d=125 ∨ d=1125) := by
  have h2 : IsCoprime (2:ℤ) u := Int.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have h16 : D=18000 → (16:ℤ) ∣ v := by
    intro hd
    apply (h2.pow_left (m:=4)).dvd_of_dvd_mul_left
    rw [he,hd]
    exact dvd_mul_of_dvd_left (by decide) _
  have h9 : (9:ℤ) ∣ u ∨ (9:ℤ) ∣ v := by
    have h : (9:ℤ) ∣ u*v := by rw [he]; exact dvd_mul_of_dvd_left (by omega) _
    by_cases hd : (3:ℤ) ∣ u
    · exact .inl (((hc.of_isCoprime_of_dvd_left hd).pow_left (m:=2)).dvd_of_dvd_mul_right h)
    · exact .inr (((Int.prime_three.coprime_iff_not_dvd.mpr hd).pow_left (m:=2)).dvd_of_dvd_mul_left h)
  have h125 : (125:ℤ) ∣ u ∨ (125:ℤ) ∣ v := by
    have h : (125:ℤ) ∣ u*v := by rw [he]; exact dvd_mul_of_dvd_left (by omega) _
    by_cases hd : (5:ℤ) ∣ u
    · exact .inl (((hc.of_isCoprime_of_dvd_left hd).pow_left (m:=3)).dvd_of_dvd_mul_right h)
    · exact .inr (((hp5.coprime_iff_not_dvd.mpr hd).pow_left (m:=3)).dvd_of_dvd_mul_left h)
  rcases h9 with h|h <;> rcases h125 with k|k
  · rcases hD with rfl|rfl
    · exact ⟨1125,1,by omega,one_dvd _,by decide,by decide⟩
    · exact ⟨1125,16,by omega,h16 rfl,by decide,by decide⟩
  · rcases hD with rfl|rfl
    · exact ⟨9,125,h,k,by decide,by decide⟩
    · exact ⟨9,2000,h,by omega,by decide,by decide⟩
  · rcases hD with rfl|rfl
    · exact ⟨125,9,k,h,by decide,by decide⟩
    · exact ⟨125,144,k,by omega,by decide,by decide⟩
  · rcases hD with rfl|rfl
    · exact ⟨1,1125,one_dvd _,by omega,by decide,by decide⟩
    · exact ⟨1,18000,one_dvd _,by omega,by decide,by decide⟩

private theorem odd8 {d x a : ℤ} (hd : d=1 ∨ d=9 ∨ d=125 ∨ d=1125)
    (hx : x=a^8 ∨ x= -a^8) (h8 : d*x % 8 = 1) :
    (d=1 ∨ d=9) ∧ x=a^8 ∧ a % 2 = 1 := by
  have h := (eighth_residue a).1
  rcases hd with rfl|rfl|rfl|rfl <;> rcases hx with rfl|rfl <;> omega

set_option maxHeartbeats 800000 in
private theorem split8_odd {u v D n : ℤ} (hc : IsCoprime u v)
    (hD : D=1125 ∨ D=18000) (he : u*v=D*n^8) (ho : u % 2 = 1)
    (h8 : (u+v) % 8 = 1) (h3 : (u+v) % 3 = 1) :
    ∃ a b : ℤ, IsCoprime a b ∧ a % 2 = 1 ∧ n^2 = (a*b)^2 ∧ u+v = a^8+D*b^8 ∧ ¬(3:ℤ)∣a := by
  have hu : u % 8 = 1 := by
    have h2 : IsCoprime (2:ℤ) u := Int.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have h : (8:ℤ) ∣ v := by
      apply (h2.pow_left (m:=3)).dvd_of_dvd_mul_left
      have hv : (2:ℤ) ∣ v := by omega

      have hd : (2:ℤ) ∣ D*n^8 := he ▸ dvd_mul_of_dvd_right hv u
      rw [he]
      rcases hD with rfl|rfl
      · have hn2 := (Int.prime_two.dvd_or_dvd hd).resolve_left (by decide)
        have hd2 := Int.prime_two.dvd_of_dvd_pow hn2
        have hn8 : (8:ℤ) ∣ n^8 := dvd_trans (pow_dvd_pow_of_dvd hd2 3)
          (pow_dvd_pow n (by decide : (3:ℕ) ≤ 8))
        exact dvd_mul_of_dvd_right hn8 _
      · exact dvd_mul_of_dvd_left (by decide) _
    omega
  obtain ⟨d,e,⟨x,rfl⟩,⟨y,rfl⟩,hde,hcase⟩ := divisors8 hc hD he ho
  have hxy : IsCoprime x y := (hc.of_isCoprime_of_dvd_left (dvd_mul_left x d)).of_isCoprime_of_dvd_right (dvd_mul_left y e)
  have he' : x*y=n^8 := by
    apply mul_left_cancel₀ (show D ≠ 0 by rcases hD with rfl|rfl <;> decide)
    rw [← hde,mul_mul_mul_comm,he,hde]
  obtain ⟨a,ha⟩ := exists_associated_pow_of_mul_eq_pow' hxy he'
  obtain ⟨hd,hx,hao⟩ := odd8 (by clear * - hcase; omega : d=1 ∨ d=9 ∨ d=125 ∨ d=1125)
    (Int.associated_iff.mp ha.symm) hu
  have hy : 0 ≤ y := by
    have hxp : 0 < x := by
      rw [hx]; have : a ≠ 0 := by clear * - hao; omega
      positivity
    exact nonneg_of_mul_nonneg_right (by rw [he']; positivity) hxp
  obtain ⟨b,_,hb⟩ := FctCube9.Mordell.power_of_product 4 hxy.symm hy ((mul_comm _ _).trans he')
  change y=b^8 at hb
  have hd1 : d=1 := by
    have hbr := (eighth_residue b).2
    rcases hd with h|h
    · exact h
    · have hec : e=125 ∨ e=2000 := by
        clear * - hcase h
        rcases hcase with he|he|he|he
        · exact False.elim (by omega)
        · exact he.2
        · exact False.elim (by omega)
        · exact False.elim (by omega)
      rw [h,hb,Int.add_emod,Int.mul_emod,Int.mul_emod e] at h3
      have he2 : e % 3 = 2 := by rcases hec with rfl|rfl <;> decide
      rw [he2, show (9:ℤ) % 3 = 0 by decide,zero_mul,Int.zero_emod,zero_add] at h3
      rcases hbr with hb'|hb' <;> rw [hb'] at h3 <;> contradiction
  rw [hd1,one_mul] at hde
  rw [hd1,one_mul,hde,hx,hb] at h3 ⊢
  rw [hx,hb] at he' hxy
  refine ⟨a,b,?_,hao,?_,rfl,?_⟩
  · exact (IsCoprime.pow_left_iff (by decide : 0<8)).mp
      ((IsCoprime.pow_right_iff (by decide : 0<8)).mp hxy)
  · apply (pow_left_inj₀ (sq_nonneg n) (sq_nonneg (a*b)) (by decide : (4:ℕ) ≠ 0)).mp
    rw [← pow_mul,← pow_mul,mul_pow]
    exact he'.symm
  · intro h
    have hd : (3:ℤ) ∣ a^8 := dvd_pow h (by decide)
    have hd' : (3:ℤ) ∣ a^8+D*b^8 :=
      dvd_add hd (dvd_mul_of_dvd_left (by rcases hD with rfl|rfl <;> decide) _)
    exact zero_ne_one (Int.emod_eq_zero_of_dvd hd' |>.symm.trans h3)

theorem split8 {u v D n : ℤ} (hc : IsCoprime u v) (hD : D=1125 ∨ D=18000)
    (he : u*v=D*n^8) (h8 : (u+v) % 8 = 1) (h3 : (u+v) % 3 = 1) :
    ∃ a b : ℤ, IsCoprime a b ∧ a % 2 = 1 ∧ n^2 = (a*b)^2 ∧ u+v = a^8+D*b^8 ∧ ¬(3:ℤ)∣a := by
  by_cases ho : u % 2 = 1
  · exact split8_odd hc hD he ho h8 h3
  · rw [add_comm u v] at h8 h3 ⊢
    exact split8_odd hc.symm hD ((mul_comm _ _).trans he) (by omega) h8 h3

end FctCube15
