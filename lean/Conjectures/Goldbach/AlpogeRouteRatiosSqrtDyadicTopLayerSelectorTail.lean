import Mathlib
open Real Finset
namespace DyadicTopSelector
noncomputable section
def tail (a:ℕ) := (((a:ℝ)+3)/2)^67*exp (-42-42*(a:ℝ))/4
lemma neg42 : exp (-42) ≤ ((8/3:ℝ)^42)⁻¹ := by
  rw [exp_neg]
  apply inv_anti₀ (by positivity)
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8/3) (show 8/3 ≤ exp 1 by linarith [exp_one_gt_d9]) 42
  simpa only [←exp_nat_mul,Nat.cast_ofNat,mul_one] using h
lemma bound (a:ℕ) : tail a ≤ 1/1000000*(1/2:ℝ)^a := by
  induction a with
  | zero =>
    simp only [tail,Nat.cast_zero,zero_add,mul_zero,sub_zero,pow_zero,mul_one]
    calc
      _ ≤ (3/2:ℝ)^67*((8/3:ℝ)^42)⁻¹/4 := by gcongr; exact neg42
      _ ≤ _ := by norm_num
  | succ a ih =>
    let r := ((a:ℝ)+3)/2
    have hr : 0≤r := by dsimp [r];positivity
    have h : (((a+1:ℕ):ℝ)+3)/2 ≤ 4/3*r := by dsimp only [r];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) a]
    have hpow := pow_le_pow_left₀ (show (0:ℝ)≤(((a+1:ℕ):ℝ)+3)/2 by positivity) h 67
    rw [mul_pow] at hpow
    have hstep : (4/3:ℝ)^67*exp (-42) ≤ 1/2 := calc
      _ ≤ (4/3:ℝ)^67*((8/3:ℝ)^42)⁻¹ := by gcongr;exact neg42
      _ ≤ _ := by norm_num
    have hE : exp (-42-42*((a+1:ℕ):ℝ))=exp (-42-42*(a:ℝ))*exp (-42) := by rw [←exp_add];congr 1;push_cast;ring
    have hpos : 0≤tail a := by unfold tail;positivity
    calc
      tail (a+1) ≤ ((4/3)^67*r^67)*(exp (-42-42*(a:ℝ))*exp (-42))/4 := by
        unfold tail;rw [hE];gcongr
      _ = tail a*((4/3)^67*exp (-42)) := by change _ = (r^67*_/4)*_;ring
      _ ≤ tail a*(1/2) := mul_le_mul_of_nonneg_left hstep hpos
      _ ≤ _ := by rw [pow_succ]; linarith only [ih]
end
end DyadicTopSelector
open DyadicTopSelector
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicTopLayerSelectorTail : (by
  classical
  exact
    let sincWeight := fun (r : ℝ) => Real.sinc (Real.pi*(r-1))^2
    let radial := fun (r : ℝ) => r^66*Real.exp (84*(1-r))*sincWeight r/4
    let f := fun k : ℕ =>
      let r := (k : ℝ)/2
      if k = 0 ∨ k = 2 then 0 else radial r*(max 1 r)
    Summable f ∧ (∑' k : ℕ, f k) ≤ (1/400 : ℝ)) := by
  intro sincWeight radial f
  have h1 : f 1 ≤ 249/100000 := by
    have he : exp 42 ≤ (2719/1000:ℝ)^42 := by
      have H := pow_le_pow_left₀ (exp_pos 1).le (show exp 1≤2719/1000 by linarith [exp_one_lt_d9]) 42
      simpa only [←exp_nat_mul,Nat.cast_ofNat,mul_one] using H
    have hpi : (314/100:ℝ)≤Real.pi := by linarith [Real.pi_gt_d6]
    have hval : f 1 = exp 42 / (2^66*Real.pi^2) := by
      norm_num [f,radial,sincWeight,Real.sinc_of_ne_zero,Real.pi_ne_zero,
        show Real.pi * (1/2-1) = -(Real.pi/2) by ring,
        Real.sin_neg,Real.sin_pi_div_two] <;> field_simp [Real.pi_ne_zero] <;> ring_nf <;>
        norm_num [show Real.pi*(1/2)=Real.pi/2 by ring,Real.sin_pi_div_two]
    rw [hval,div_le_iff₀ (by positivity)]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤314/100) hpi 2
    linarith only [he,hh]
  have htail (a:ℕ) : f (a+3) ≤ 1/1000000*(1/2:ℝ)^a := by
    apply le_trans _ (bound a)
    let r := ((a:ℝ)+3)/2
    have hEq : (((a+3:ℕ):ℝ)/2)=r := by push_cast;rfl
    have hr : 1≤r := by dsimp [r];linarith [Nat.cast_nonneg (α:=ℝ) a]
    have hs : sinc (Real.pi*(r-1))^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_one (Real.pi*(r-1))) 2
    have hR : 84*(1-r)= -42-42*(a:ℝ) := by dsimp [r];ring
    dsimp only [f]
    rw [if_neg (by omega),hEq,max_eq_right hr]
    change r^66*exp (84*(1-r))*sinc (Real.pi*(r-1))^2/4*r ≤ _
    rw [hR]
    calc
      _ ≤ r^66*exp (-42-42*(a:ℝ))*1/4*r := by gcongr
      _ = tail a := by change _ = r^67*_/4; rw [pow_succ r 66];ring
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).mul_left (1/1000000)
  have ht : Summable (fun a => f (a+3)) := hg.of_nonneg_of_le (fun a => by
    dsimp [f,radial,sincWeight];positivity) htail
  have hf : Summable f := (summable_nat_add_iff 3).mp ht
  refine ⟨hf,?_⟩
  rw [←hf.sum_add_tsum_nat_add 3]
  have hT := ht.tsum_le_tsum htail hg
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ)<1)] at hT
  have h0 : f 0=0 := by simp [f]
  have h2 : f 2=0 := by simp [f]
  simp only [sum_range_succ,sum_range_zero,zero_add,h0,h2,add_zero]
  linarith only [hT,h1]
