import Conjectures.Goldbach.FctCube9.QuadUnits
namespace FctCube9.Quad
open Zsqrtd

theorem coprime_conj {x : R} (hab : IsCoprime x.re x.im)
    (hc : IsCoprime x.norm 12) : IsCoprime x (star x) := by
  obtain ⟨a,b⟩ := x
  change IsCoprime a b at hab
  have H : IsCoprime (a:R) (b:R) := hab.map (Int.castRingHom R)
  let x : R := ⟨a,b⟩
  have HN : IsCoprime (x*star x) (12:R) := by
    rw [← norm_eq_mul_conj]
    simpa using hc.map (Int.castRingHom R)
  let r := sqrtd (d:=3)
  have hr : r*r=3 := by simpa [r] using (dmuld (d:=3))
  have he : x = (a:R)+r*(b:R) := decompose
  have hf : star x = (a:R)-r*(b:R) := by
    dsimp [x,r]
    rw [decompose,Int.cast_neg,mul_neg,sub_eq_add_neg]
  obtain ⟨u,v,e⟩ := H
  have hgen : ∃ U V : R, U*x + V*star x = 2*r := by
    refine ⟨u*r+v,u*r-v,?_⟩
    rw [hf,he]
    linear_combination 2*r*e
  obtain ⟨U,V,e₁⟩ := hgen
  obtain ⟨p,q,e₂⟩ := HN
  refine ⟨p*star x + q*2*r*U, q*2*r*V, ?_⟩
  linear_combination e₂ + (q*2*r)*e₁ + (4*q)*hr

theorem sq_mod2 (z : ℤ) : z^2 % 2 = z % 2 := by
  rw [sq,Int.mul_emod]
  have h : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases h with h|h <;> rw [h] <;> decide

theorem odd_sq_mod4 (z : ℤ) (ho : z % 2 = 1) : z^2 % 4 = 1 := by
  rw [sq,Int.mul_emod]
  have h : z % 4 = 1 ∨ z % 4 = 3 := by omega
  rcases h with h|h <;> rw [h] <;> decide

theorem sq_mod3 (z : ℤ) (h : z % 3 ≠ 0) : z^2 % 3 = 1 := by
  rw [sq,Int.mul_emod]
  have h : z % 3 = 1 ∨ z % 3 = 2 := by omega
  rcases h with h|h <;> rw [h] <;> decide

theorem norm_odd (x : R) : x.norm % 2 = (x.re+x.im) % 2 := by
  rw [norm_def,mul_assoc 3,← sq,← sq]
  have h₁ := sq_mod2 x.re
  have h₂ := sq_mod2 x.im
  omega

theorem norm_cop (x : R) (ho : (x.re+x.im) % 2=1)
    (h₃ : x.re % 3 ≠ 0) : IsCoprime x.norm 12 := by
  have h₂ : IsCoprime 2 x.norm := by
    apply Int.prime_two.coprime_iff_not_dvd.mpr
    intro h
    have H := Int.emod_eq_zero_of_dvd h
    rw [norm_odd,ho] at H
    contradiction
  have h' : IsCoprime 3 x.norm := by
    apply Int.prime_three.coprime_iff_not_dvd.mpr
    intro h
    have H := Int.emod_eq_zero_of_dvd h
    rw [norm_def,mul_assoc 3,← sq] at H
    have E := sq_mod3 _ h₃
    omega
  have ht := h₂.symm.mul_right (h₂.symm.mul_right h'.symm)
  norm_num at ht
  exact ht

theorem make_quad (s t σ h : ℤ) (hst : IsCoprime s t)
    (hs : s % 3 ≠ 0) (hσ : σ=1 ∨ σ= -1)
    (hh : (h=1 ∧ (s+t) % 2=1) ∨ (h=2 ∧ σ=1 ∧ s % 2=1 ∧ t % 2=1)) :
    ∃ x : R, h*x.re=s^2+3*σ*t^2 ∧ h*x.im=2*t^2 ∧ IsCoprime x.re x.im ∧
      (x.re+x.im) % 2=1 ∧ x.re % 3 ≠ 0 := by
  have H : IsCoprime (s^2+3*σ*t^2) (t^2) := by
    rw [mul_comm (3*σ)]
    exact (hst.pow).add_mul_left_left _
  have h₃ := sq_mod3 s hs
  have h₂s := sq_mod2 s
  have h₂t := sq_mod2 t
  rcases hh with ⟨rfl,hop⟩|⟨rfl,rfl,hso,hto⟩
  · let a := s^2+3*σ*t^2
    have ha : a % 2=1 := by
      dsimp [a]
      rcases hσ with rfl|rfl <;> norm_num <;> omega
    refine ⟨⟨a,2*t^2⟩,one_mul _,one_mul _,?_,?_,?_⟩
    · apply IsCoprime.mul_right _ H
      exact (Int.prime_two.coprime_iff_not_dvd.mpr
        fun h => by have H0 : a % 2 = 0 := Int.emod_eq_zero_of_dvd h; omega).symm
    · change (a+2*t^2) % 2 = 1
      omega
    · change (s^2+3*σ*t^2) % 3 ≠ 0
      rw [mul_assoc]
      omega
  · let a := (s^2+3*t^2)/2
    have ha : 2*a=s^2+3*1*t^2 := by
      dsimp [a]; omega
    have ha' : a % 2 = 0 := by
      have := odd_sq_mod4 s hso
      have := odd_sq_mod4 t hto
      dsimp [a]; omega
    refine ⟨⟨a,t^2⟩,ha,rfl,?_,?_,?_⟩
    · apply H.of_isCoprime_of_dvd_left
      change a ∣ s^2+3*1*t^2
      rw [←ha]; exact dvd_mul_left _ _
    · change (a+t^2) % 2=1; omega
    · change a % 3 ≠ 0
      rw [mul_one] at ha; omega


end FctCube9.Quad
