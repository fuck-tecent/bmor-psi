import Conjectures.Goldbach.FctCube15.QUnits

open NumberField
namespace FctCube15.Quintic

private theorem twist {y d z c : 𝓞 K} {p q r s t : ℤ}
    (hm : 2 ∣ y-c) (he : d*c=(p:𝓞 K)+q*A+r*A^2+s*A^3+t*A^4)
    (ho : ¬2∣q ∨ ¬2∣s) (hy : y=d*z^2 ∨ y= -(d*z^2)) : False := by
  obtain ⟨w,hw⟩ := dvd_mul_of_dvd_right hm d
  obtain ⟨i,j,k,l,m,rfl⟩ := integralCoordinates w
  have hdy : ((p+2*i:ℤ):𝓞 K)+((q+2*j:ℤ):𝓞 K)*A+((r+2*k:ℤ):𝓞 K)*A^2+
      ((s+2*l:ℤ):𝓞 K)*A^3+((t+2*m:ℤ):𝓞 K)*A^4 = d*y := by
    push_cast
    linear_combination -hw-he
  rcases hy with h|h
  · rw [h,← mul_assoc,← sq,← mul_pow] at hdy
    have hpar := sq_parity _ hdy
    omega
  · have hpar := sq_parity (p:= -(p+2*i)) (q:= -(q+2*j)) (r:= -(r+2*k))
      (s:= -(s+2*l)) (t:= -(t+2*m)) (d*z) (by
        rw [h] at hdy
        push_cast at hdy ⊢
        linear_combination -hdy)
    omega

private theorem norm_neg (x : 𝓞 K) : Algebra.norm ℤ (-x) = -Algebra.norm ℤ x := by
  have h1 : Algebra.norm ℤ (-1:𝓞 K)= -1 := by
    rw [show (-1:𝓞 K)=algebraMap ℤ (𝓞 K) (-1) by simp,Algebra.norm_algebraMap,
      RingOfIntegers.rank,degree]
    norm_num
  rw [← neg_one_mul x,map_mul,h1,neg_one_mul]

theorem eliminate_unit {y u z : 𝓞 K} {p q r : ℤ} (hu : IsUnit u) (he : y = u*z^2)
    (hm : 2 ∣ y-((p:𝓞 K)+q*A^2+r*A^4)) (hp : p % 2=1)
    (hn : 0 ≤ Algebra.norm ℤ y) : IsSquare y := by
  have he' {m : 𝓞 K} (hx : y=e*m^2 ∨ y= -(e*m^2)) : False := by
    apply twist (p:=2*r-p) (q:=p) (r:= -q) (s:=q) (t:= -r) hm _ (by omega) hx
    unfold e
    push_cast
    linear_combination (r:𝓞 K)*A_relation
  have hf' {m : 𝓞 K} (hx : y=f*m^2 ∨ y= -(f*m^2)) : False := by
    apply twist (p:=2*q-p) (q:=2*r) (r:=p-q+2*r) (s:=p) (t:=q-r) hm _ (by omega) hx
    unfold f
    push_cast
    linear_combination ((q:𝓞 K)+r*A^2+r*A)*A_relation
  have hef' {m : 𝓞 K} (hx : y=e*f*m^2 ∨ y= -(e*f*m^2)) : False := by
    apply twist (p:=p-2*r) (q:= -p+2*q-2*r) (r:= -p+q) (s:= -q+2*r) (t:=p-q+r) hm _ (by omega) hx
    unfold e f
    push_cast
    linear_combination ((r:𝓞 K)*A^3-r+A*(q-r))*A_relation
  obtain ⟨b,hb⟩ := unit_cases u hu
  rcases hb with h|h|h|h|h|h|h|h <;> rw [h] at he
  · exact ⟨b*z, by rw [he]; ring⟩
  · rw [neg_mul,← mul_pow] at he
    have hzero : Algebra.norm ℤ y = 0 := by
      rw [he,norm_neg,map_pow] at hn ⊢
      nlinarith [sq_nonneg (Algebra.norm ℤ (b*z))]
    rw [Algebra.norm_eq_zero_iff.mp hzero]
    exact ⟨0, by simp⟩
  · exact (he' (m:=b*z) (.inl (by rw [he,mul_pow,mul_assoc]))).elim
  · exact (he' (m:=b*z) (.inr (by rw [he,mul_pow,neg_mul,mul_assoc]))).elim
  · exact (hf' (m:=b*z) (.inl (by rw [he,mul_pow,mul_assoc]))).elim
  · exact (hf' (m:=b*z) (.inr (by rw [he,mul_pow,neg_mul,mul_assoc]))).elim
  · exact (hef' (m:=b*z) (.inl (by rw [he,mul_pow,mul_assoc (e*f)]))).elim
  · exact (hef' (m:=b*z) (.inr (by rw [he,mul_pow,neg_mul,mul_assoc (e*f)]))).elim

end FctCube15.Quintic
