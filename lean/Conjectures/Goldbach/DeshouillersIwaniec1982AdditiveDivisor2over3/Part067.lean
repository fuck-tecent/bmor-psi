import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part066

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979 Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 800000 in
theorem sharp_dyadic_estimate (h : ℕ) (hh : 1≤h) {δ : ℝ} (hδ : 0<δ) :
    ∃ D : ℝ,0≤D ∧ ∀ᶠ M : ℝ in atTop, |sharpError h (2*M)-sharpError h M| ≤ D*M^(2/3+δ) := by
  obtain ⟨N,C,hC,smooth⟩ := smoothed_two_thirds hδ h hh
  obtain ⟨B,hB,jets⟩ := sharpWindow_jets N
  obtain ⟨V,hV,variation⟩ := sharpWindow_variation
  obtain ⟨A,hA,discrete⟩ := discrete_boundary hδ
  obtain ⟨K,hK,cont⟩ := continuous_boundary h hδ
  refine ⟨A+C*(1+B+V)+K,by positivity,?_⟩
  filter_upwards [smooth,eventually_ge_atTop (2:ℝ),eventually_ge_atTop (h:ℝ)] with M H hm hhM
  have h1 : 1≤M := by linarith
  have h0 := zero_lt_one.trans_le h1
  let Δ := M^(2/3:ℝ)
  let W := sharpWindow M Δ
  have d1 : 1≤Δ := Real.one_le_rpow h1 (by norm_num)
  have dp := zero_lt_one.trans_le d1
  have ds : Δ≤M := (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (2/3:ℝ)≤1)).trans_eq (Real.rpow_one _)
  obtain ⟨hW,hw,out,left,right⟩ := sharpWindow_data h0 dp ds
  have s := H Δ 1 B le_rfl ds zero_le_one hB W hW out left right hw (fun i hi x _ => jets dp i hi x)
  have d := discrete h h1 hhM d1 ds
  have k := cont hm dp ds
  let p := M^(2/3+δ)
  let u := ∑ n∈Finset.Icc 1 ⌊4*M⌋₊,((n.divisors.card*(n+h).divisors.card:ℕ):ℂ)*W n
  let v := ∫ x in (M/2)..(4*M),W x*(sharpDensity h x:ℂ)
  let u' : ℂ := ↑(sharpCount h (2*M)-sharpCount h M)
  let v' : ℂ := ↑(sharpMain h (2*M)-sharpMain h M)
  have pd : Δ*M^δ=p := (Real.rpow_add h0 _ _).symm
  have du : ‖u'-u‖ ≤ A*p := by
    rw [norm_sub_rev,←pd,←mul_assoc];dsimp only [u'];rw [←indicator_counts h h0];exact d
  have sv : ‖u-v‖ ≤ C*(1+B+V)*p := by
    have vs := variation h0 dp ds
    have he : v = ∫ x in (M/2)..(4*M),W x*((estermannC2 h:ℂ)*(Real.log x)^2+(estermannC1 h:ℂ)*Real.log x+(estermannC0 h:ℂ)) := by
      dsimp only [v,sharpDensity];push_cast;rfl
    rw [he];exact s.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith : 1+B+cutoffVariation W M ≤ 1+B+V) hC.le) (Real.rpow_nonneg h0.le _))
  have kv : ‖v-v'‖ ≤ K*p := by
    have e : (∫ x in M..(2*M),(sharpDensity h x:ℂ))=v' := by
      rw [intervalIntegral.integral_ofReal,int_sharpDensity h h0 (by linarith)]
    rw [←e,←pd,←mul_assoc];exact k
  have id : ((sharpError h (2*M)-sharpError h M:ℝ):ℂ)=(u'-u)+(u-v)+(v-v') := by
    dsimp only [u',v',sharpError];push_cast;ring
  rw [←Real.norm_eq_abs,←Complex.norm_real,id]
  apply (norm_add_le ..).trans ((add_le_add (norm_add_le ..) (le_refl _)).trans _)
  exact (add_le_add (add_le_add du sv) kv).trans_eq (by dsimp only [p];ring)

set_option maxHeartbeats 800000 in
theorem frozen_divisor_estimate (h : ℕ) (δ : ℝ) (hh : 1≤h) (hd : 0<δ) :
  ∃ a₂ a₁ a₀ C : ℝ,
    a₂=(6/Real.pi^2)*∑ d∈h.divisors,(1:ℝ)/(d:ℝ) ∧
    0<C ∧ ∀ M : ℕ,2≤M →
    |(∑ n∈Finset.Icc 1 M,(n.divisors.card:ℝ)*(n+h).divisors.card)-
      (M:ℝ)*(a₂*(Real.log (M:ℝ))^2+a₁*Real.log (M:ℝ)+a₀)| ≤ C*(M:ℝ)^(2/3+δ) := by
  obtain ⟨D,hD,est⟩ := sharp_dyadic_estimate h hh hd
  obtain ⟨C,hC,ok⟩ := dyadic_power_transfer (sharpError h) (by linarith : 0<2/3+δ) (sharpError_local h) hD est
  refine ⟨estermannC2 h,estermannC1 h-2*estermannC2 h,estermannC0 h-estermannC1 h+2*estermannC2 h,C,leading_coefficient h hh,hC,?_⟩
  intro M hm
  simpa only [sharpError,sharpCount,sharpMain,Nat.floor_natCast] using ok (M:ℝ) (by exact_mod_cast (by omega : 1 ≤ M))
end
end DiAdditiveResearch.Arithmetic
end
