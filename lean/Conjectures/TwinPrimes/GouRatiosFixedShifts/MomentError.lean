import Conjectures.TwinPrimes.GouRatiosFixedShifts.WeightedBlocks
import Conjectures.TwinPrimes.GouRatiosFixedShifts.WindowBounds

open Complex Real Set Filter MeasureTheory
namespace GouFixed
noncomputable section

theorem moment_majorant (F : ℝ → ℝ → ℂ) (w : ℝ → ℝ) (hw : ∀ t,0≤w t)
    (n : ℕ) (hi : Integrable w) (hn : Integrable (fun t => w t*(1+|t|)^n))
    {A B : ℝ} (_hA : 0≤A) (hB : 0≤B)
    (hF : ∀ u v, ‖F u v‖ ≤ w u*w v*(A+B*(1+|u|+|v|)^n)) :
    ‖∫ u:ℝ, ∫ v:ℝ, F u v‖ ≤ A*(∫t,w t)^2 +
        2^(n+1)*B*(∫t,w t)*(∫t,w t*(1+|t|)^n) := by
  let wn (t:ℝ) := w t*(1+|t|)^n
  let i := ∫ t,w t
  let j := ∫ t,wn t
  let C := (2:ℝ)^n*B
  have hsep (u v:ℝ) : (1+|u|+|v|)^n ≤ 2^n*((1+|u|)^n+(1+|v|)^n) := by
    rcases le_or_gt |u| |v| with h|h
    · calc _ ≤ (2*(1+|v|))^n := pow_le_pow_left₀ (by positivity) (by linarith) _
           _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    · calc _ ≤ (2*(1+|u|))^n := pow_le_pow_left₀ (by positivity) (by linarith) _
           _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hinner (u:ℝ) : ‖∫ v, F u v‖ ≤ (A*w u+C*wn u)*i+C*w u*j := by
    have hm : Integrable (fun v => (A*w u+C*wn u)*w v+(C*w u)*wn v) :=
      (hi.const_mul _).add (hn.const_mul _)
    refine (norm_integral_le_of_norm_le hm (.of_forall fun v => (hF u v).trans ?_)).trans_eq ?_
    · have hh := mul_le_mul_of_nonneg_left (hsep u v) (mul_nonneg (mul_nonneg (hw u) (hw v)) hB)
      dsimp [C,wn]; nlinarith only [hh]
    · rw [integral_add (hi.const_mul _) (hn.const_mul _),integral_const_mul,integral_const_mul]
  have hfun : Integrable (fun u => (A*w u+C*wn u)*i+C*w u*j) :=
    (((hi.const_mul A).add (hn.const_mul C)).mul_const i).add ((hi.const_mul C).mul_const j)
  refine (norm_integral_le_of_norm_le hfun (.of_forall hinner)).trans_eq ?_
  have hpart : Integrable (fun u => A*w u+C*wn u) := (hi.const_mul A).add (hn.const_mul C)
  have hleft : Integrable (fun u => (A*w u+C*wn u)*i) := hpart.mul_const i
  have hright : Integrable (fun u => C*w u*j) := (hi.const_mul C).mul_const j
  rw [integral_add hleft hright, integral_mul_const, integral_mul_const]
  have hcw : Integrable (fun u => C*wn u) := hn.const_mul C
  rw [integral_add (hi.const_mul A) hcw, integral_const_mul, integral_const_mul, integral_const_mul]
  dsimp [i,j,C,wn]
  rw [pow_succ]
  ring

theorem choose_order {ω d : ℝ} (hd : d<1/2) :
    ∃ m:ℕ, d*(2*(m+2:ℕ)+4) - (m+2:ℕ) ≤ -ω := by
  have hpos : 0<1-2*d := by linarith
  obtain ⟨m,hm⟩ := exists_nat_ge ((4*d+ω)/(1-2*d))
  have hh := (div_le_iff₀ hpos).mp hm
  refine ⟨m,?_⟩
  push_cast
  nlinarith

theorem integrated_error {ω η d : ℝ} (hω : 0<ω) (hω' : ω≤1/2)
    (hRC : GouLegendre.RC ω) (hRH : RiemannHypothesis) (hη : 0<η) (hη' : η≤1/50)
    (hηω : η<ω) (hd : 0≤d) (hd' : d<1/2) (h m : ℕ)
    (horder : d*(2*(m+2:ℕ)+4)-(m+2:ℕ) ≤ -ω) :
    ∃ C : ℝ, 0<C ∧ ∀ κ X T : ℝ, 1≤κ → κ≤2 → 1≤X → X≤T →
    let M (v:ℝ) := mellin (fun u => (Window.radial κ (X^(-d)) u:ℂ)) ((η:ℂ)+(v:ℂ)*I)
    ‖∫ u:ℝ,∫ v:ℝ, (X:ℂ)^(((2*η:ℝ):ℂ)+((u+v:ℝ):ℂ)*I)*M u*M v*
      (∫ r in Ioi (0:ℝ), Detector.weight h (m+1) r*pairError η u v (T*r))‖ ≤ C*X^(-ω+4*η) := by
  let n := 2*(m+2)+4
  obtain ⟨K,hK,H⟩ := weighted_full_error hω hω' hRC hRH hη hη' hη (by linarith) h m
  obtain ⟨C₀,hC₀,H₀⟩ := Window.moving_moment (p:=0) le_rfl hη
  obtain ⟨Cₙ,hCₙ,Hₙ⟩ := Window.moving_moment (p:=(n:ℝ)) (Nat.cast_nonneg _) hη
  refine ⟨K*C₀^2 + 2^(n+1)*K*C₀*Cₙ,by positivity,?_⟩
  intro κ X T hκ hκ' hX hT M
  let ρ := X^(-d)
  have hx := zero_lt_one.trans_le hX
  have ht := hx.trans_le hT
  have hr : 0<ρ := Real.rpow_pos_of_pos hx _
  have hr1 : ρ≤1 := Real.rpow_le_one_of_one_le_of_nonpos hX (neg_nonpos.mpr hd)
  let w (v:ℝ) := ‖M v‖
  have hi := H₀ hκ hκ' hr hr1 hη (by linarith)
  simp only [Real.rpow_zero,mul_one,zero_add] at hi
  have hn := Hₙ hκ hκ' hr hr1 hη (by linarith)
  simp only [Real.rpow_natCast] at hn
  let E (u v:ℝ) := ∫ r in Ioi (0:ℝ), Detector.weight h (m+1) r*pairError η u v (T*r)
  let F (u v:ℝ) := (X:ℂ)^(((2*η:ℝ):ℂ)+((u+v:ℝ):ℂ)*I)*M u*M v*E u v
  let A := X^(2*η)*K*X^(-ω+η)
  let B := X^(2*η)*K/X^(m+2)
  have hE (u v:ℝ) : ‖F u v‖ ≤ w u*w v*(A+B*(1+|u|+|v|)^n) := by
    have hh := H T u v (hX.trans hT)
    have he := Real.rpow_le_rpow_of_nonpos hx hT (by linarith : -ω+η≤0)
    have hpr : 0<X^(m+2) := pow_pos hx _
    have hfrac := div_le_div_of_nonneg_left (by positivity : 0≤(1+|u|+|v|)^n) hpr
      (pow_le_pow_left₀ hx.le hT (m+2))
    have H' : ‖E u v‖ ≤ K*(X^(-ω+η)+(1+|u|+|v|)^n/X^(m+2)) :=
      hh.trans (mul_le_mul_of_nonneg_left (add_le_add he hfrac) hK.le)
    unfold F
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
    refine (mul_le_mul_of_nonneg_left H' (by positivity)).trans_eq ?_
    dsimp [w,A,B]; ring
  have hbound := moment_majorant F w (fun _ => norm_nonneg _) n hi.1 hn.1 (by dsimp [A]; positivity) (by dsimp [B]; positivity) hE
  change ‖∫ u:ℝ,∫ v:ℝ,F u v‖≤_
  refine hbound.trans ?_
  have hi0 : 0≤∫ u,w u := integral_nonneg (fun _=>norm_nonneg _)
  have hnr : ρ^(-((n:ℝ)+η))=X^(d*((n:ℝ)+η)) := by
    dsimp [ρ]; rw [← Real.rpow_mul hx.le]; congr 1; ring
  have h0r : ρ^(-η)=X^(d*η) := by dsimp [ρ]; rw [←Real.rpow_mul hx.le]; congr 1; ring
  change _ ∧ (∫u,w u) ≤ C₀*ρ^(-η) at hi
  change _ ∧ (∫u,w u*(1+|u|)^n) ≤ Cₙ*ρ^(-((n:ℝ)+η)) at hn
  rw [h0r] at hi
  rw [hnr] at hn
  have h0 := pow_le_pow_left₀ hi0 hi.2 2
  have h1 := mul_le_mul hi.2 hn.2 (integral_nonneg (fun u=>mul_nonneg (norm_nonneg _) (by positivity))) (by positivity)
  have h₁ : A*(C₀*X^(d*η))^2 ≤ (K*C₀^2)*X^(-ω+4*η) := by
    dsimp [A]
    rw [mul_pow,← Real.rpow_mul_natCast hx.le]
    calc _ = (K*C₀^2)*X^((2*η+(-ω+η))+(d*η)*(2:ℝ)) := by
              rw [Real.rpow_add hx (2*η+_) _,Real.rpow_add hx (2*η) _]; push_cast; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX
           (by nlinarith [mul_le_mul_of_nonneg_right hd'.le hη.le])) (by positivity)
  have h₂ : (2:ℝ)^(n+1)*B*((C₀*X^(d*η))*(Cₙ*X^(d*((n:ℝ)+η)))) ≤
      (2^(n+1)*K*C₀*Cₙ)*X^(-ω+4*η) := by
    dsimp [B]
    have hpow : X^(m+2) = X^((m+2:ℕ):ℝ) := (Real.rpow_natCast ..).symm
    rw [hpow]
    calc _ = (2^(n+1)*K*C₀*Cₙ)*X^((2*η-((m+2:ℕ):ℝ))+(d*η+d*((n:ℝ)+η))) := by
              rw [Real.rpow_add hx (2*η-_) _,Real.rpow_sub hx,Real.rpow_add hx (d*η) _]; ring
         _ ≤ _ := by
              apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX _) (by positivity)
              dsimp [n]
              push_cast at horder ⊢
              nlinarith [mul_le_mul_of_nonneg_right hd'.le hη.le]
  rw [add_mul,mul_assoc ((2:ℝ)^_ * B)]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left h0 (by dsimp [A]; positivity)).trans h₁
  · exact (mul_le_mul_of_nonneg_left h1 (by dsimp [B]; positivity)).trans h₂

end
end GouFixed
