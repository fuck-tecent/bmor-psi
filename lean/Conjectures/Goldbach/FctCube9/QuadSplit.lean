import Conjectures.Goldbach.FctCube9.QuadConjugates
namespace FctCube9.Quad
open Zsqrtd

theorem coordinates_cube (z : R) :
    (z^3).re=z.re^3+9*z.re*z.im^2 ∧ (z^3).im=3*z.im*(z.re^2+z.im^2) := by
  simp only [pow_succ, pow_zero, one_mul, re_mul,im_mul]
  constructor <;> ring

theorem coordinates_e (z : R) :
    (e*z^3).re=2*z.re^3+18*z.re*z.im^2+9*z.re^2*z.im+9*z.im^3 ∧
    (e*z^3).im=z.re^3+9*z.re*z.im^2+6*z.re^2*z.im+6*z.im^3 := by
  obtain ⟨a,b⟩ := coordinates_cube z
  rw [re_mul,im_mul,a,b]
  dsimp [e]; constructor <;> ring

theorem twisted_cases {x : R} {s t σ h Y : ℤ}
    (hh : h=1 ∨ h=2) (hs : s % 3 ≠ 0)
    (ha : h*x.re=s^2+3*σ*t^2) (hb : h*x.im=2*t^2)
    (hn : x.norm = Y^3)
    (hc : IsCoprime x.re x.im) (hp : IsCoprime x.norm 12) :
    ∃ z : R, IsCoprime z.re z.im ∧ z.re % 2 ≠ z.im % 2 ∧ ¬ (3:ℤ) ∣ z.re ∧
      (3 ∣ t → x=z^3) ∧ (¬(3:ℤ) ∣ t → x=e*z^3) := by
  obtain ⟨z,hz⟩ := cube_split_of_norm hn (coprime_conj hc hp)
  have hzx : z ∣ x := by
    have h := dvd_pow_self z (by decide : (3 : ℕ) ≠ 0)
    rcases hz with q|q|q
    · rw [q]; exact h
    · rw [q]; exact dvd_mul_of_dvd_right h _
    · rw [q]; exact dvd_mul_of_dvd_right h _
  have hc' : IsCoprime z.norm 12 := hp.of_isCoprime_of_dvd_left (by
    obtain ⟨w,rfl⟩ := hzx
    rw [norm_mul]; exact dvd_mul_right _ _)
  have h2 : ¬ (2:ℤ) ∣ z.norm := Int.prime_two.coprime_iff_not_dvd.mp
    (hc'.of_isCoprime_of_dvd_right (by decide : (2:ℤ) ∣ 12)).symm
  have h3 : ¬ (3:ℤ) ∣ z.norm := Int.prime_three.coprime_iff_not_dvd.mp
    (hc'.of_isCoprime_of_dvd_right (by decide : (3:ℤ) ∣ 12)).symm
  have hz0 : (z.re+z.im) % 2 ≠ 0 :=
    fun h => h2 (Int.dvd_of_emod_eq_zero ((norm_odd z).trans h))
  have hu : ¬ (3:ℤ) ∣ z.re := by
    rintro ⟨k,hk⟩
    apply h3
    rw [norm_def,hk]
    exact ⟨3*k*k-z.im^2,by ring⟩
  refine ⟨z,isCoprime_of_dvd_isCoprime hc hzx,by omega,hu,?_⟩
  have htr : h*x.re % 3 = 1 := by
    rw [mul_assoc 3] at ha
    have Hs := sq_mod3 _ hs
    omega
  have him : (z^3).im % 3 = 0 := by
    rw [(coordinates_cube _).2,mul_assoc]
    omega
  have h0 : 3 ∣ t → x.im % 3 = 0 := by
    intro h
    have H : (3:ℤ) ∣ t^2 := dvd_pow h (by decide)
    have : t^2 % 3 = 0 := Int.emod_eq_zero_of_dvd H
    rcases hh with rfl|rfl <;> norm_num at hb <;> omega
  have h1 : ¬ (3:ℤ) ∣ t → (x.re+x.im) % 3 = 0 := by
    intro h
    have H := sq_mod3 t (by omega)
    rcases hh with rfl|rfl <;> norm_num at hb htr <;> omega
  have hne : x.re % 3 ≠ 0 := by
    rcases hh with rfl|rfl <;> norm_num at htr <;> omega
  rcases hz with q|q|q
  · refine ⟨fun _ => q,fun hn => ?_⟩
    have H := h1 hn
    rw [q] at H hne
    omega
  · refine ⟨fun hy => ?_,fun _ => q⟩
    have H := h0 hy
    rw [q,re_mul] at hne
    rw [q,im_mul] at H
    dsimp [e] at hne H
    omega
  · have hF : (x.re-x.im) % 3 = 0 := by
      rw [q,re_mul,im_mul]
      dsimp [f]
      omega
    by_cases ht : (3:ℤ) ∣ t
    · have := h0 ht; omega
    · have := h1 ht; omega

theorem norm_cube (s t σ h Y : ℤ) (hst : IsCoprime s t)
    (hs : ¬ (3:ℤ) ∣ s) (hσ : σ=1 ∨ σ= -1)
    (hh : (h=1 ∧ s % 2 ≠ t % 2) ∨ (h=2 ∧ σ=1 ∧ s % 2=1 ∧ t % 2=1))
    (hy : s^4+6*σ*s^2*t^2-3*t^4=h^2*Y^3) :
    ∃ u v : ℤ, IsCoprime u v ∧ u % 2 ≠ v % 2 ∧ ¬ (3:ℤ) ∣ u ∧
      ((3:ℤ) ∣ t → s^2+3*σ*t^2=h*(u^3+9*u*v^2) ∧ 2*t^2=3*h*v*(u^2+v^2)) ∧
      (¬ (3:ℤ) ∣ t → s^2+3*σ*t^2=h*(2*u^3+18*u*v^2+9*u^2*v+9*v^3) ∧
      2*t^2=h*(u^3+9*u*v^2+6*u^2*v+6*v^3)) := by
  obtain ⟨x,ha,hb,hc,ho,h3⟩ := make_quad s t σ h hst (by omega) hσ (by omega)
  have hN : x.norm=Y^3 := by
    apply mul_left_cancel₀ (show h^2 ≠ 0 by exact pow_ne_zero 2 (by omega))
    rw [norm_def,← hy]
    have aux : h^2*(x.re*x.re-3*x.im*x.im) = (h*x.re)^2-3*(h*x.im)^2 := by ring
    rw [aux,ha,hb]
    rcases hσ with rfl|rfl <;> ring
  obtain ⟨z,hc',ho',h3',hx,he⟩ := twisted_cases (by omega : h=1 ∨ h=2)
    (by omega : s % 3 ≠ 0) ha hb hN hc (norm_cop x ho h3)
  refine ⟨z.re,z.im,hc',ho',h3',?_,?_⟩
  · intro ht
    rw [←ha,←hb,hx ht,(coordinates_cube z).1,(coordinates_cube z).2]
    exact ⟨rfl,by ring⟩
  · intro ht
    rw [←ha,←hb,he ht,(coordinates_e z).1,(coordinates_e z).2]
    exact ⟨rfl,rfl⟩


end FctCube9.Quad
