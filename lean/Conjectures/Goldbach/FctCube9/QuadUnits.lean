import Conjectures.Goldbach.FctCube9.QuadEuclid
namespace FctCube9.Quad
open Zsqrtd

def e : R := ⟨2,1⟩
def f : R := ⟨2,-1⟩

theorem ef : e*f=1 := by ext <;> norm_num [e,f]
theorem fe : f*e=1 := by rw [mul_comm]; exact ef
theorem en : e.norm=1 := by norm_num [e,norm_def]
theorem fn : f.norm=1 := by norm_num [f,norm_def]

def SplitCube (x : R) : Prop := ∃ z : R, x=z^3 ∨ x=e*z^3 ∨ x=f*z^3

theorem split_mul (x y : R) (hx : SplitCube x) : SplitCube (x*y^3) := by
  obtain ⟨z,hz⟩ := hx
  refine ⟨z*y, ?_⟩
  rw [mul_pow]
  rcases hz with h|h|h
  · exact Or.inl (by rw [h])
  · exact Or.inr (Or.inl (by rw [h,mul_assoc]))
  · exact Or.inr (Or.inr (by rw [h,mul_assoc]))

theorem split_e (x : R) (hx : SplitCube x) : SplitCube (e*x) := by
  obtain ⟨z,hz⟩ := hx
  rcases hz with h|h|h
  · exact ⟨z,Or.inr (Or.inl (by rw [h]))⟩
  · refine ⟨e*z,Or.inr (Or.inr ?_)⟩
    rw [h,mul_pow,pow_succ e 2]
    linear_combination -(e^2*z^3)*ef
  · exact ⟨z,Or.inl (by rw [h,← mul_assoc,ef,one_mul])⟩

theorem split_f (x : R) (hx : SplitCube x) : SplitCube (f*x) := by
  obtain ⟨z,hz⟩ := hx
  rcases hz with h|h|h
  · exact ⟨z,Or.inr (Or.inr (by rw [h]))⟩
  · exact ⟨z,Or.inl (by rw [h,← mul_assoc,fe,one_mul])⟩
  · refine ⟨f*z,Or.inr (Or.inl ?_)⟩
    rw [h,mul_pow,pow_succ f 2]
    linear_combination -(f^2*z^3)*fe

private theorem step (a b : ℤ) (hn : (a*a-3*b*b).natAbs=1) (hb : b ≠ 0) :
    (2*b-a).natAbs < b.natAbs ∨ (2*b+a).natAbs < b.natAbs := by
  have h₁ : b.natAbs < a.natAbs := by
    by_contra! e
    have e' : (a.natAbs : ℤ) ≤ b.natAbs := by omega
    have es := mul_self_le_mul_self (by omega : (0 : ℤ) ≤ a.natAbs) e'
    rw [← Int.natCast_mul,Int.natAbs_mul_self,← Int.natCast_mul,Int.natAbs_mul_self] at es
    have hs : 1 ≤ b*b := by nlinarith [show 0 < b*b by exact mul_self_pos.mpr hb]
    have H : -1 ≤ a*a - 3*b*b := by omega
    nlinarith
  have h₂ : a.natAbs < 3*b.natAbs := by
    by_contra! e
    have e' : 3*(b.natAbs : ℤ) ≤ a.natAbs := by omega
    have es := mul_self_le_mul_self (by omega : (0 : ℤ) ≤ 3*(b.natAbs : ℤ)) e'
    rw [mul_mul_mul_comm,← Int.natCast_mul,Int.natAbs_mul_self,← Int.natCast_mul,Int.natAbs_mul_self] at es
    have hs : 1 ≤ b*b := by nlinarith [show 0 < b*b by exact mul_self_pos.mpr hb]
    have H : a*a-3*b*b ≤ 1 := by omega
    nlinarith
  omega

theorem unit_split (x : R) (hx : x.norm.natAbs=1) : SplitCube x := by
  by_cases h : x.im=0
  · have hh := hx
    rw [norm_def,h] at hh
    have H : x.re*x.re=1 := by
      simp only [mul_zero,sub_zero] at hh
      have hf := mul_self_nonneg x.re
      omega
    refine ⟨x,Or.inl ?_⟩
    have hhx : x*x=1 := by ext <;> simp [h,H]
    rw [pow_succ,sq,hhx,one_mul]
  · rcases step x.re x.im hx h with h₁|h₂
    · have ih := unit_split (f*x) (by rw [norm_mul,fn,one_mul]; exact hx)
      simpa only [← mul_assoc,ef,one_mul] using split_e _ ih
    · have ih := unit_split (e*x) (by rw [norm_mul,en,one_mul]; exact hx)
      simpa only [← mul_assoc,fe,one_mul] using split_f _ ih
termination_by x.im.natAbs
decreasing_by
  · simpa [f,sub_eq_add_neg] using h₁
  · simpa [e] using h₂

theorem cube_split_of_norm {x : R} {Y : ℤ} (hn : x.norm=Y^3) (hp : IsCoprime x (star x)) :
    SplitCube x := by
  letI : IsDomain R := domain
  letI : IsPrincipalIdealRing R := principal
  have N : x*star x=(Y:R)^3 := by rw [← norm_eq_mul_conj,hn,Int.cast_pow]
  obtain ⟨z,⟨u,hu⟩⟩ := exists_associated_pow_of_mul_eq_pow' hp N
  rw [←hu,mul_comm]
  exact split_mul _ z (unit_split _ (norm_eq_one_iff.mpr u.isUnit))


end FctCube9.Quad
