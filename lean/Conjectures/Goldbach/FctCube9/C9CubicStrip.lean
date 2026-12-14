import Conjectures.Goldbach.FctCube9.C9FiberArithmetic
open NumberField FctCube9.Rational
namespace FctCube9.PureCubic

noncomputable def θ : 𝓞 K := 3-A^2
noncomputable def γ (U D : ℤ) : 𝓞 K := U-D*θ
noncomputable def δ (U D : ℤ) : 𝓞 K := U^2+U*D*θ+D^2*(θ^2+9)
noncomputable def cut (U D : ℤ) : 𝓞 K :=
  (if 2∣U-3*D then L else 1)*(if 3∣U then T else 1)

theorem theta_rel : θ^3+9*θ-18=0 := by
  unfold θ
  linear_combination (-A^3+3*A^2-6)*A_relation

theorem gamma_delta (U D : ℤ) : γ U D*δ U D=(P U D:𝓞 K) := by
  unfold γ δ P
  push_cast
  linear_combination -(D:𝓞 K)^3*theta_rel

theorem norm_gamma (U D : ℤ) : Algebra.norm ℤ (γ U D) = P U D := by
  rw [show γ U D = ((U-3*D:ℤ):𝓞 K)+((0:ℤ):𝓞 K)*A+D*A^2 by
      unfold γ θ; push_cast; ring,norm_z]
  unfold N P; ring

theorem delta_derivative (U D : ℤ) :
    δ U D+(2*U+D*θ)*γ U D = ((3*H U D:ℤ):𝓞 K) := by
  unfold γ δ H
  push_cast; ring

theorem LT : L*T=A := by
  unfold L T; linear_combination -A_relation

theorem L_sq : L^2 ∣ (2:𝓞 K) :=
  ⟨-B,by rw [mul_neg,factor_two,neg_neg]⟩

theorem T_sq : T^2 ∣ (3:𝓞 K) := by
  apply e_unit.dvd_mul_right.mp
  refine ⟨-T,?_⟩
  rw [mul_neg,← pow_succ,factor_three]; ring

theorem cut_dvd (U D : ℤ) : cut U D ∣ A := by
  rw [cut,← LT]
  apply mul_dvd_mul
  · split <;> simp
  · split <;> simp

theorem cast_dvd {x y : ℤ} (h : x∣y) : (x:𝓞 K)∣(y:𝓞 K) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨k,by push_cast; rfl⟩

theorem cut_sq (U D : ℤ) : (cut U D)^2 ∣ γ U D := by
  rw [show γ U D = ((U-3*D:ℤ):𝓞 K)+D*A^2 by unfold γ θ; push_cast; ring]
  refine dvd_add ?_ (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (cut_dvd U D) _) _)
  by_cases h : 2∣U-3*D <;> by_cases h' : 3∣U
  · simp only [cut,h,h',ite_true,mul_pow]
    apply (mul_dvd_mul L_sq T_sq).trans
    simpa only [Int.cast_mul,Int.cast_ofNat] using cast_dvd (x:=2*3) (y:=U-3*D) (by omega)
  · simp only [cut,h,h',ite_true,ite_false,mul_one]
    apply L_sq.trans
    simpa using cast_dvd h
  · simp only [cut,h,h',ite_true,ite_false,one_mul]
    apply T_sq.trans
    simpa using cast_dvd (x:=3) (y:=U-3*D) (by omega)
  · simp [cut,h,h']

theorem norm_cut (U D : ℤ) : (Algebra.norm ℤ (cut U D))^2=c₂ U D*c₃ U := by
  unfold cut c₂ c₃
  split_ifs <;> norm_num [map_mul,norm_L,norm_T]

theorem cut_ne (U D : ℤ) : cut U D ≠ 0 := by
  intro hz
  have hn := norm_cut U D
  rw [hz,Algebra.norm_zero] at hn
  unfold c₂ c₃ at hn
  split_ifs at hn <;> norm_num at hn

theorem norm_divisible (x : 𝓞 K) (hx : 0 ≤ Algebra.norm ℤ x) :
    x ∣ (Algebra.norm ℤ x : 𝓞 K) := by
  have hm := Ideal.absNorm_mem (Ideal.span {x})
  rw [Ideal.mem_span_singleton,Ideal.absNorm_span_singleton] at hm
  rw [← Int.natAbs_of_nonneg hx, Int.cast_natCast]
  exact hm

theorem strip_coprime {U D Y : ℤ} (hc : IsCoprime U D) (he : Y^2=P U D)
    {x : 𝓞 K} (hx : γ U D=(cut U D)^2*x) : IsCoprime x (δ U D) := by
  have hm := (norm_gamma U D).symm
  rw [hx,map_mul,map_pow,norm_cut] at hm
  have hg := (gcd_derivative hc he hm).map (Int.castRingHom (𝓞 K))
  have hn : 0 ≤ Algebra.norm ℤ x := by
    have hk := he.trans hm
    rw [← norm_cut] at hk
    exact nonneg_of_mul_nonneg_right (hk ▸ sq_nonneg Y)
      (sq_pos_of_ne_zero (Algebra.norm_ne_zero_iff.mpr (cut_ne U D)))
  change IsCoprime (Algebra.norm ℤ x:𝓞 K) ((3*H U D:ℤ):𝓞 K) at hg
  obtain ⟨k,hk⟩ := norm_divisible x hn
  rw [hk,← delta_derivative,hx,← mul_assoc] at hg
  exact IsCoprime.of_add_mul_right_right hg.of_mul_left_left


end FctCube9.PureCubic
