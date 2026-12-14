import Conjectures.Goldbach.Anon16Fermat5p7.Part099
import Conjectures.Goldbach.Anon16Fermat5p7.Part102

section
namespace F57Residue
noncomputable section
open NumberField Polynomial Fermat57.Septic Fermat57.Descent F57Cubic IsDedekindDomain
open scoped NumberField
local instance irr14 : Fact (Irreducible (septic 1)) := ⟨c7_irred⟩

theorem delta_outside_five (v : HeightOneSpectrum O) (hv : (5:O) ∉ v.asIdeal) :
    ∃ z : K, v.valuation K delta = v.valuation K z ^ 2 := by
  have hd : (X-C (1:ℚ)).natDegree ≤ 3 := by rw [natDegree_X_sub_C];decide
  have hm : X-C (1:ℚ) ∣ (C (5:ℚ))^2 - (C 20*X^7+5) := by
    rw [dvd_iff_isRoot,IsRoot.def];norm_num
  have h := c7_parity_except_five (monic_X_sub_C 1) hd hm v hv
  have he : signed (X-C 1) = delta := by
    rw [signed,natDegree_X_sub_C,map_sub,mk_C,show mk X = theta by rfl,delta,
      Rat.cast_one];ring
  rwa [he] at h

theorem c7_intersection {A Y : ℚ[X]} (hA : A.Monic) (hd : A.natDegree ≤ 3)
    (hm : A ∣ Y^2 - (C 20*X^7+5)) :
    IsSquare (signed A) ∨ IsSquare (delta*signed A) := by
  rcases c7_five hA hd hm with he|he
  · left; apply square_of_even hA hd hm
    intro v
    by_cases h5 : (5:O) ∈ v.asIdeal
    · exact he v h5
    exact c7_parity_except_five hA hd hm v h5
  · right; apply square_twist_of_even hA hd hm
    intro v
    by_cases h5 : (5:O) ∈ v.asIdeal
    · exact he v h5
    obtain ⟨u,hu⟩ := delta_outside_five v h5
    obtain ⟨z,hz⟩ := c7_parity_except_five hA hd hm v h5
    exact ⟨u*z,by rw [Valuation.map_mul,hu,hz,Valuation.map_mul,mul_pow]⟩

theorem c7_point {x y : ℚ} (h : y^2 = 20*x^7+5) :
    IsSquare (5*((x:K)-theta)) ∨ IsSquare (delta * (5*((x:K)-theta))) := by
  have hd : (X-C x).natDegree ≤ 3 := by rw [natDegree_X_sub_C];decide
  have hm : X-C x ∣ (C y)^2 - (C 20*X^7+5) := by
    rw [dvd_iff_isRoot,IsRoot.def];norm_num [h]
  have hs := c7_intersection (monic_X_sub_C x) hd hm
  have he : signed (X-C x) = 5*((x:K)-theta) := by
    rw [signed,natDegree_X_sub_C,map_sub,mk_C,show mk X = theta by rfl];ring
  rwa [he] at hs

end
end F57Residue
end

section
noncomputable section
namespace Fermat57.C7Monic
open Polynomial Fermat57.Septic Fermat57.Descent F57Residue
local instance irrRoot : Fact (Irreducible (septic 1)) := ⟨c7_irred⟩

def f := septic (5^7)
theorem irreducible : Irreducible f := by
  have h : padicValRat 2 5 = 0 := by
    rw [show (5 : ℚ) = ↑(5 : ℕ) from by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 5)]
    rfl
  exact septic_irred (by norm_num) (by rw [padicValRat.pow, h, mul_zero])

local instance irrMonic : Fact (Irreducible f) := ⟨irreducible⟩

theorem monic : f.Monic := monic_X_pow_sub_C _ (by decide)
theorem degree : f.natDegree = 7 := natDegree_X_pow_sub_C _
theorem point : f.eval 5 = (625/2:ℚ)^2 := by
  rw [f,septic,eval_sub,eval_pow,eval_X,eval_C];norm_num

def scale (u : ℚ[X]) := C ((5:ℚ)^u.natDegree)⁻¹ * u.comp (C 5 * X)
def ordinate (v : ℚ[X]) := C (2/125:ℚ) * v.comp (C 5 * X)

theorem scale_monic {u : ℚ[X]} (hu : u.Monic) : (scale u).Monic := by
  rw [scale,Monic,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_comp
    (by rw [natDegree_C_mul_X _ (by norm_num)];decide),leadingCoeff_C_mul_X,
    hu.leadingCoeff,one_mul,inv_mul_cancel₀ (by positivity)]

theorem scale_degree (u : ℚ[X]) : (scale u).natDegree = u.natDegree := by
  rw [scale,natDegree_C_mul (by positivity),natDegree_comp,natDegree_C_mul_X _ (by norm_num),mul_one]

theorem scale_curve : C (2/125:ℚ)^2 * f.comp (C 5 * X) = C 20 * X^7+5 := by
  rw [f,septic,sub_comp,pow_comp,X_comp,C_comp,mul_pow,mul_sub,←mul_assoc,
    ←map_pow,←map_pow,←map_mul,←map_mul,show (2/125:ℚ)^2 * 5^7 = 20 by norm_num,
    show (2/125:ℚ)^2 * -(5^7/4) = -5 by norm_num,map_neg,map_ofNat,map_ofNat,sub_neg_eq_add]

theorem scale_dvd {u v : ℚ[X]} (h : u ∣ f - v^2) :
    scale u ∣ (ordinate v)^2 - (C 20*X^7+5) := by
  apply dvd_sub_comm.mpr
  obtain ⟨g,hg⟩ := h
  rw [←scale_curve,ordinate,mul_pow,←mul_sub,←pow_comp,←sub_comp,hg,mul_comp,scale]
  refine ⟨C (5^u.natDegree) * C (2/125:ℚ)^2 * g.comp (C 5 * X),?_⟩
  have hc : C ((5:ℚ)^u.natDegree)⁻¹ * C (5^u.natDegree) = 1 := by
    rw [←map_mul,inv_mul_cancel₀ (by positivity),map_one]
  linear_combination -(C (2/125:ℚ)^2 * u.comp (C 5*X) * g.comp (C 5*X))*hc

abbrev T := AdjoinRoot f
def a : T := AdjoinRoot.root f

theorem power : a^7 = -(5^7 / 4 : T) := by
  have h := AdjoinRoot.eval₂_root f
  change (X^7-C (-(5^7/4):ℚ)).eval₂ (AdjoinRoot.of f) a = 0 at h
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,map_neg,map_div₀,map_pow,map_ofNat,map_ofNat,
    sub_eq_zero] at h
  exact h

theorem lift_zero : (septic 1).eval₂ (AdjoinRoot.of f) (a/5) = 0 := by
  rw [septic,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,map_neg,map_div₀,map_one,map_ofNat,
    div_pow,power]
  norm_num

def shift : K →+* T := AdjoinRoot.lift (AdjoinRoot.of f) (a/5) lift_zero

theorem shift_delta : shift delta = AdjoinRoot.mk f (5-X) := by
  rw [delta,map_mul,map_ofNat,map_sub,map_one,theta,shift,AdjoinRoot.lift_root,
    map_sub,map_ofNat,AdjoinRoot.mk_X,←show a=AdjoinRoot.root f by rfl]
  ring

theorem shift_signed (u : ℚ[X]) :
    shift (signed (scale u)) = AdjoinRoot.mk f ((-1)^u.natDegree*u) := by
  rw [signed,scale_degree,map_mul,map_pow,map_neg,map_ofNat,scale,mk,shift,AdjoinRoot.lift_mk,
    eval₂_mul,eval₂_C,map_inv₀,map_pow,map_ofNat,eval₂_comp,eval₂_mul,eval₂_C,map_ofNat,
    eval₂_X,show 5*(a/5)=a by ring,map_mul,map_pow,map_neg,map_one]
  have he : u.eval₂ (AdjoinRoot.of f) a = AdjoinRoot.mk f u := AdjoinRoot.aeval_eq u
  rw [he,←mul_assoc,←inv_pow,←mul_pow,show (-5:T)*5⁻¹ = -1 by norm_num]

theorem square_dichotomy {u v : ℚ[X]} (hu : u.Monic) (hd : u.natDegree ≤ 3) (hp : u ∣ f-v^2) :
    IsSquare (AdjoinRoot.mk f ((-1)^u.natDegree*u)) ∨
    IsSquare (AdjoinRoot.mk f ((5-X)*((-1)^u.natDegree*u))) := by
  rcases c7_intersection (scale_monic hu) ((scale_degree u).trans_le hd) (scale_dvd hp) with h|h
  · exact Or.inl (by simpa only [shift_signed] using h.map shift)
  · right
    have he := h.map shift
    rw [map_mul,shift_delta,shift_signed,←map_mul] at he
    exact he

end Fermat57.C7Monic
end
end
