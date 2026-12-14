import Conjectures.Goldbach.FctCube9.APBase

namespace FctCube9.AP

theorem first (hp : NormParam) {a b z : ℤ}
    (hc : IsCoprime a b) (ho : (a+b) % 2=1) (ha : a ≠ 0) (hb : b ≠ 0)
    (h3 : ¬ (3:ℤ)∣a) (he : a*(a^2+3*b^2)=z^3) : Child z := by
  have hco := cop_of_primitive hc h3
  obtain ⟨w,hw⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hco o3 he
  obtain ⟨c,hc'⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hco o3 he
  obtain ⟨r,s,har,hbs,hrs,hop⟩ := param hp ho hc h3 hc'
  have hr : r≠0 := by intro h; rw [h,zero_mul] at har; contradiction
  have hs : 3*s≠0 := by intro h; rw [h,zero_mul] at hbs; contradiction
  have hr3 : ¬(3:ℤ)∣r := fun hd => h3 (dvd_trans hd ⟨_,har⟩)
  have hr3' := (Int.prime_three.coprime_iff_not_dvd.mpr hr3).symm
  refine child_of_triple (w:=w) (hr3'.mul_right hrs) (by omega) hr hs ?_
    (strict_bound ⟨_,har⟩ ha hb he)
  linear_combination hw - har

theorem second (hp : NormParam) {a b z : ℤ}
    (hc : IsCoprime a b) (ho : (a+b) % 2=1) (ha : a ≠ 0) (hb : b ≠ 0)
    (h3 : (3:ℤ)∣a) (he : a*(a^2+3*b^2)=z^3) : Child z := by
  obtain ⟨j,rfl⟩ := h3
  have h3b : IsCoprime 3 b := hc.of_isCoprime_of_dvd_left (dvd_mul_right _ _)
  have hjb : IsCoprime j b := hc.of_isCoprime_of_dvd_left (dvd_mul_left _ _)
  have h3' : ¬ (3:ℤ)∣b := Int.prime_three.coprime_iff_not_dvd.mp h3b
  have h3N : IsCoprime 3 (b^2+3*j^2) := (h3b.pow_right (n:=2)).add_mul_left_right _
  have hjN : IsCoprime j (b^2+3*j^2) := by
    convert (hjb.pow_right (n:=2)).add_mul_left_right (3*j) using 1; ring
  have hco : IsCoprime (9*j) (b^2+3*j^2) := by
    convert (h3N.pow_left (m:=2)).mul_left hjN using 1; norm_num
  have he' : 9*j*(b^2+3*j^2)=z^3 := by linear_combination he
  obtain ⟨w,hw⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hco o3 he'
  obtain ⟨c,hc'⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hco o3 he'
  have hw3 : (3:ℤ)∣w := Int.prime_three.dvd_of_dvd_pow (n:=3) (by rw [←hw]; omega)
  obtain ⟨d,rfl⟩ := hw3
  have hj : j=3*d^3 := by ring_nf at hw ⊢; omega
  obtain ⟨r,s,hbr,hjs,hrs,hop⟩ := param hp (by omega) hjb.symm h3' hc'
  have hr : r≠0 := by intro h; rw [h,zero_mul] at hbr; contradiction
  have hs : s≠0 := by intro h; rw [h,mul_zero,zero_mul] at hjs; omega
  have hd : s∣3*j := ⟨9*(r^2-s^2),by linear_combination 3*hjs⟩
  refine child_of_triple (w:= -d) hrs.symm (by omega) hs hr ?_ (strict_bound hd ha hb he)
  apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
  linear_combination hjs - hj

theorem opposite {a b z : ℤ} (hc : IsCoprime a b)
    (he : a*(a^2+3*b^2)=z^3) : (a+b) % 2=1 := by
  by_contra hn
  have h : a % 2=1 ∧ b % 2=1 := by
    by_contra hno
    have hu : IsUnit (2:ℤ) := hc.isUnit_of_dvd' (by omega) (by omega)
    exact (by decide : ¬IsUnit (2:ℤ)) hu
  have ha : a^2 % 8=1 := by
    rw [sq,Int.mul_emod]
    rcases (show a % 8=1 ∨ a % 8=3 ∨ a % 8=5 ∨ a % 8=7 by omega) with e|e|e|e <;> rw [e] <;> decide
  have hb : b^2 % 8=1 := by
    rw [sq,Int.mul_emod]
    rcases (show b % 8=1 ∨ b % 8=3 ∨ b % 8=5 ∨ b % 8=7 by omega) with e|e|e|e <;> rw [e] <;> decide
  have hef : z^3 % 8=4 := by
    rw [←he,Int.mul_emod,show (a^2+3*b^2) % 8=4 by omega]
    omega
  have hz : 2 ∣ z := Int.prime_two.dvd_of_dvd_pow (n:=3) (by omega)
  obtain ⟨d,rfl⟩ := hz
  rw [mul_pow] at hef
  norm_num at hef



end FctCube9.AP
