import Conjectures.Goldbach.FctCube15.GoldenEuclid

namespace FctCube15.Golden

private theorem divide_three {x : R} (h : red 3 x = 0) : (3:R) ∣ x := by
  change algebraMap ℤ R 3 ∣ x
  rw [QuadraticAlgebra.algebraMap_dvd_iff]
  have a := congrArg QuadraticAlgebra.re h
  have b := congrArg QuadraticAlgebra.im h
  rw [red_re,QuadraticAlgebra.re_zero,ZMod.intCast_zmod_eq_zero_iff_dvd] at a
  rw [red_im,QuadraticAlgebra.im_zero,ZMod.intCast_zmod_eq_zero_iff_dvd] at b
  exact ⟨a,b⟩

private theorem anisotropic (x y : Rn 3)
    (h : x^2+red 3 phi*y^2=0 ∨ red 3 delta*(x^2-red 3 phi*y^2)=0) :
    x=0 ∧ y=0 := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  exact (by decide +kernel : ∀ a b c d : ZMod 3, let x : Rn 3 := ⟨a,b⟩
    let y : Rn 3 := ⟨c,d⟩
    x^2+red 3 phi*y^2=0 ∨ red 3 delta*(x^2-red 3 phi*y^2)=0 → x=0 ∧ y=0) a b c d h

private theorem term_three {x k : R} (hk : k=delta ∨ k=phi) (h : red 3 (k*x^2)=0) :
    (3:R) ∣ x := by
  apply divide_three
  rw [map_mul,map_pow] at h
  rcases hk with rfl|rfl
  · exact (anisotropic (red 3 x) 0 (.inr (by simpa using h))).1
  · exact (anisotropic 0 (red 3 x) (.inl (by simpa using h))).2

private theorem no_scaled {x y z k : R} (hz : z ≠ 0) (hk : k=delta ∨ k=phi)
    (h : x^2+phi*y^2=3*k*z^2 ∨ delta*(x^2-phi*y^2)=3*k*z^2) : False := by
  let _ := domain
  have h3 : (3:Rn 3)=0 := by decide
  have h0 : (3:R) ≠ 0 := by decide
  have hr : red 3 (3*k*z^2)=0 := by rw [map_mul,map_mul,map_ofNat,h3,zero_mul,zero_mul]
  have hd : red 3 x = 0 ∧ red 3 y = 0 := by
    apply anisotropic
    rcases h with h|h
    · rw [← h,map_add,map_mul,map_pow,map_pow] at hr
      exact .inl hr
    · rw [← h,map_mul,map_sub,map_mul,map_pow,map_pow] at hr
      exact .inr hr
  obtain ⟨a,rfl⟩ := divide_three hd.1
  obtain ⟨b,rfl⟩ := divide_three hd.2
  have hz3 : (3:R) ∣ z := by
    apply term_three hk
    rcases h with h|h
    · have e : k*z^2=3*(a^2+phi*b^2) := by
        apply mul_left_cancel₀ h0
        linear_combination -h
      rw [e,map_mul,map_ofNat,h3,zero_mul]
    · have e : k*z^2=3*(delta*(a^2-phi*b^2)) := by
        apply mul_left_cancel₀ h0
        linear_combination -h
      rw [e,map_mul,map_ofNat,h3,zero_mul]
  obtain ⟨c,rfl⟩ := hz3
  have hc : c ≠ 0 := right_ne_zero_of_mul hz
  have hn := norm_ne hc
  have hl : c.norm.natAbs < ((3:R)*c).norm.natAbs := by
    rw [map_mul,show (3:R).norm=9 by decide]
    omega
  refine no_scaled (x:=a) (y:=b) hc hk ?_
  rcases h with h|h
  · left
    apply mul_left_cancel₀ (pow_ne_zero 2 h0)
    linear_combination h
  · right
    apply mul_left_cancel₀ (pow_ne_zero 2 h0)
    linear_combination h
termination_by z.norm.natAbs

theorem no_three {x d : R} (hx : x≠0) (hd : d≠0) (h0 : IsSquareClass x (-phi))
    (h1 : IsSquareClass (x+A*d^2) 1 ∨ IsSquareClass (x+A*d^2) (3*delta*phi)) : False := by
  let _ := domain
  obtain ⟨u,rfl⟩ := h0
  rcases h1 with ⟨v,hv⟩|⟨v,hv⟩
  · unfold A at hv
    exact no_scaled (x:=v) (y:=u) (k:=delta) hd (.inl rfl) (.inl (by linear_combination -hv))
  · unfold A at hv
    have hu : (3:R) ∣ u := by
      apply term_three (k:=phi) (.inr rfl)
      rw [show phi*u^2=3*(delta*(d^2-phi*v^2)) by linear_combination -hv,
        map_mul,map_ofNat,show (3:Rn 3)=0 by decide,zero_mul]
    obtain ⟨a,rfl⟩ := hu
    have ha : a ≠ 0 := by intro e; rw [e] at hx; simp at hx
    refine no_scaled (x:=d) (y:=v) (k:=phi) ha (.inr rfl) (.inr ?_)
    apply mul_left_cancel₀ (by decide : (3:R)≠0)
    linear_combination hv

end FctCube15.Golden
