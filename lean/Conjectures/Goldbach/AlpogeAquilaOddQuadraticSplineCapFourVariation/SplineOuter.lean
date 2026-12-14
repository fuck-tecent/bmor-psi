import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SplineNodes
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.WindowNorm
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Curvature
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.OuterCells

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace Fit

theorem nodeSize_chord {l h a b v K : ℝ} (hh : 0 ≤ h) {F P : ℝ → RealL2}
    (hq : quadError F P K) (hab : a < b) (hv : v ∈ Icc (0:ℝ) 1) :
    nodeSize l h (F (a+v*(b-a))) ≤ (1-v)*nodeSize l h (F a)+v*nodeSize l h (F b)+
      nodeOp h*K*(b-a)^2*v*(1-v)/2 := by
  have hd := sub_pos.mpr hab
  have hx : a+v*(b-a) ∈ Icc a b := ⟨by nlinarith only [mul_nonneg hv.1 hd.le],
    by nlinarith only [mul_nonneg (sub_nonneg.mpr hv.2) hd.le]⟩
  have H := energyGauge_chord _ (nodeError_nonneg hh) (spectralMap_norm l) hq hab hx
  have he₁ : (b-(a+v*(b-a)))/(b-a)=1-v := by field_simp; ring
  have he₂ : ((a+v*(b-a))-a)/(b-a)=v := by field_simp; ring
  simp only [he₁,he₂,show (2:ℝ)^2=4 by norm_num] at H
  exact H.trans_eq (by dsimp only [nodeSize,nodeOp]; ring)

theorem nodeSize_scale {l s h : ℝ} (hl : 0 < l) (hls : l ≤ s) (hsh : s ≤ h) {f : ℝ → ℝ}
    (hb : boundedField f) (hf : MemLp f 2) (hcap : ∃ R : ℝ, ∀ x, R ≤ x → f x = 0) :
    spectralSize s f ≤ (s/l)^(3/4:ℝ)*nodeSize l h (hf.toLp f) := by
  let r := (s/l)^(3/4:ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow ((one_le_div hl).mpr hls) (by norm_num)
  have hs : 0 ≤ s := hl.le.trans hls
  have hnorm := spectralMap_window_le hl hls hb hf hcap
  have he := nodeError_mono hs hsh
  have he₁ : 0 ≤ localError (eps*s) := nodeError_nonneg hs
  have he₂ : 0 ≤ localError (eps*h) := nodeError_nonneg (hs.trans hsh)
  rw [spectralSize_gauge _ hb hf]
  change _ ≤ r*nodeSize l h _
  apply (sq_le_sq₀ (energyGauge_nonneg _ _ _) (mul_nonneg (zero_le_one.trans hr) (nodeSize_nonneg _ _ _))).mp
  rw [energyGauge_sq _ he₁,mul_pow,nodeSize,energyGauge_sq _ he₂,mul_add,← mul_pow]
  apply add_le_add ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (zero_le_one.trans hr) (norm_nonneg _))).2 hnorm)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply he.trans
  exact le_mul_of_one_le_left he₂ (by nlinarith only [hr,sq_nonneg (r-1)])

theorem upperCap_step {f : ℝ → ℝ} (hF : ∃ R : ℝ, ∀ x, R ≤ x → f x = 0) (a : ℝ) :
    ∃ R : ℝ, ∀ x, R ≤ x → stepDiff a f x = 0 := by
  obtain ⟨R,hR⟩ := hF
  refine ⟨max R (R-a), fun x hx ↦ ?_⟩
  rw [stepDiff,hR x ((le_max_left _ _).trans hx),hR (x+a) (by linarith only [(le_max_right R (R-a)).trans hx]),sub_self]

theorem B_upperCap : ∃ R : ℝ, ∀ x, R ≤ x → B x = 0 := ⟨16,fun _ h ↦ B_right h⟩

theorem nodeTwo_scale {l s h : ℝ} (hl : 0 < l) (hls : l ≤ s) (hsh : s ≤ h) (x : ℝ) :
    spectralSize s (stepDiff x (stepDiff s B)) ≤
      (s/l)^(3/4:ℝ)*nodeSize l h (diffL x (diffL s Bvec)) := by
  have H := nodeSize_scale hl hls hsh ((B_bounded.step s).step x) (memLp_step (memLp_step B_memLp s) x)
    (upperCap_step (upperCap_step B_upperCap s) x)
  simpa only [Bvec,diffL_eq_step] using H

theorem nodeOne_exact (s x : ℝ) : spectralSize s (stepDiff x B) = nodeSize s s (diffL x Bvec) := by
  rw [spectralSize_gauge _ (B_bounded.step _) (memLp_step B_memLp x),Bvec,diffL_eq_step]
  rfl

theorem differenceCurvature_le {s h : ℝ} (hs : 0 ≤ s) (hsh : s ≤ h) :
    ‖diffL s B2vec‖ ≤ min (2*‖B2vec‖) (variationNumber*Real.sqrt h) := by
  apply le_min
  · simpa [diffL,translateL_norm,two_mul] using norm_sub_le B2vec (translateL s B2vec)
  · have h := curvature_diff_nonneg s hs
    exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsh) (Finset.sum_nonneg (fun i _ ↦ abs_nonneg _)))

theorem nodeDouble_derivative {l h v s : ℝ} (hh : 0 ≤ h) (hv : 0 ≤ v) (hs : 0 ≤ s) :
    nodeSize l h (diffL v (diffL s Bvec)) ≤ v*s*nodeSize l h B2vec := by
  have h₀ := orbit_double_difference Bvec_slope B1vec_slope v s
  have h₁ := orbit_double_difference (orbitSlope_spectral Bvec_slope l) (orbitSlope_spectral B1vec_slope l) v s
  simp only [abs_of_nonneg hv,abs_of_nonneg hs] at h₀ h₁
  have hd := nodeError_nonneg hh
  apply (sq_le_sq₀ (nodeSize_nonneg _ _ _) (mul_nonneg (mul_nonneg hv hs) (nodeSize_nonneg _ _ _))).mp
  simp only [nodeSize,energyGauge_sq _ hd,spectral_diff,mul_pow,mul_add]
  have he₁ := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hv hs) (norm_nonneg _))).2 h₁
  have he₀ := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hv hs) (norm_nonneg _))).2 h₀
  simp only [mul_pow] at he₀ he₁
  nlinarith only [he₁,mul_le_mul_of_nonneg_left he₀ hd]

end Fit
end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace Mesh

theorem hatSum_add (n : ℕ) (A B : ℕ → ℝ) : hatSum n (fun j ↦ A j+B j) = hatSum n A + hatSum n B := by
  unfold hatSum
  simp only [mul_add]
  have he (i : ℕ) : hatLeft (i+1)*A (i+1)+hatLeft (i+1)*B (i+1)+
      (hatRight (i+1)*A (i+2)+hatRight (i+1)*B (i+2)) =
      (hatLeft (i+1)*A (i+1)+hatRight (i+1)*A (i+2))+(hatLeft (i+1)*B (i+1)+hatRight (i+1)*B (i+2)) := by ring
  simp only [he,Finset.sum_add_distrib]
  ring

theorem hatSum_mul (n : ℕ) (q : ℝ) (A : ℕ → ℝ) : hatSum n (fun j ↦ q*A j) = q*hatSum n A := by
  unfold hatSum
  rw [mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem hatSum_mono (n : ℕ) {A B : ℕ → ℝ} (h : ∀ j, j ≤ n+1 → A j ≤ B j) : hatSum n A ≤ hatSum n B := by
  unfold hatSum
  apply add_le_add (h 1 (by omega))
  apply Finset.sum_le_sum
  intro i hi
  have hh := Finset.mem_range.mp hi
  exact add_le_add (mul_le_mul_of_nonneg_left (h _ (by omega)) (hatLeft_nonneg (by positivity)))
    (mul_le_mul_of_nonneg_left (h _ (by omega)) (hatRight_nonneg (by positivity)))

theorem unitScale {s : ℝ} (hs : 0 < s) (F : ℝ → ℝ) :
    (∫ x in Ioo 0 s, F x/x) = ∫ y in Ioo (0:ℝ) 1, F (s*y)/y := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hs.le,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
  simpa only [mul_zero,zero_add,mul_one] using cell_dilate F hs 0

end Mesh
namespace Fit

theorem oneDimHat (n : ℕ) {s l h r : ℝ} (hs : 0 < s) (hh : 0 ≤ h) (hr : 0 ≤ r)
    {u v w : RealL2} (h₁ : orbitSlope u v) (h₂ : orbitSlope v w) {F : ℝ → ℝ}
    (hF : ∀ x, 0 ≤ F x) (hb : ∀ x, F x ≤ r*nodeSize l h (diffL x u)) :
    (∫ x in Ioo 0 s, F x/x) ≤ r*(Mesh.hatSum n (fun j ↦ nodeSize l h (diffL (s*(j:ℝ)/((n:ℝ)+1)) u)) +
      nodeOp h*s^2*‖w‖*Mesh.hatLoss n) := by
  let N := (n:ℝ)+1
  have hN : 0 < N := by dsimp [N]; positivity
  let V := fun j : ℕ ↦ nodeSize l h (diffL (s*(j:ℝ)/N) u)
  have hz : r * V 0 = 0 := by simp [V,diffL,translateL_zero,nodeSize_zero]
  have hOp : 0 ≤ nodeOp h := Real.sqrt_nonneg _
  have hK : 0 ≤ r*(nodeOp h*s^2*‖w‖) := by positivity
  rw [Mesh.unitScale hs]
  apply (Mesh.hat_rule n (F := fun t ↦ F (s*t)) (V := fun j ↦ r*V j)
    (fun _ ↦ hF _) (fun _ ↦ mul_nonneg hr (nodeSize_nonneg _ _ _)) hz hK ?_).trans_eq
  · rw [Mesh.hatSum_mul]
    dsimp only [V,N]
    ring
  · intro i _ t ht
    let a := (i:ℝ)/N
    let b := ((i:ℝ)+1)/N
    have hab : a < b := (div_lt_div_iff_of_pos_right hN).2 (by linarith)
    have he : (i+t)/N = a+t*(b-a) := by dsimp only [a,b]; ring
    have he₂ : b-a=1/N := by dsimp only [a,b]; ring
    have hc := nodeSize_chord (l := l) hh (orbit_diff_quad h₁ h₂ s) hab ht
    rw [← he,he₂] at hc
    change F (s*((i+t)/N)) ≤ _
    apply (hb _).trans ((mul_le_mul_of_nonneg_left hc hr).trans_eq ?_)
    simp only [V,a,b,Nat.cast_add,Nat.cast_one,← mul_div_assoc]
    rw [show (n:ℝ)+1=N from rfl,div_pow]
    simp only [one_pow]
    ring

theorem oneInner_mesh (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ x in Ioo 0 s, spectralSize s (stepDiff x B)/x) ≤ oneNodes n s + nodeOp s*s^2*‖B2vec‖*Mesh.hatLoss n := by
  have H := oneDimHat (l := s) (h := s) (r := 1) n hs hs.le zero_le_one Bvec_slope B1vec_slope
    (F := fun x ↦ spectralSize s (stepDiff x B)) (fun _ ↦ Real.sqrt_nonneg _)
    (fun x ↦ by rw [one_mul,nodeOne_exact])
  simpa only [one_mul,oneNodes] using H

theorem twoInner_mesh (n : ℕ) {l s h : ℝ} (hl : 0 < l) (hls : l ≤ s) (hsh : s ≤ h) :
    twoInner s ≤ (s/l)^(3/4:ℝ)*(innerNodes n l h s + innerLoss n h) := by
  have hs := hl.trans_le hls
  have hh := hs.le.trans hsh
  have hr := Real.rpow_nonneg (div_nonneg hs.le hl.le) (3/4:ℝ)
  have H := oneDimHat n hs hh hr (orbitSlope_diff Bvec_slope s) (orbitSlope_diff B1vec_slope s)
    (F := fun x ↦ spectralSize s (stepDiff x (stepDiff s B))) (fun _ ↦ Real.sqrt_nonneg _)
    (nodeTwo_scale hl hls hsh)
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ hr
  apply add_le_add le_rfl
  unfold innerLoss
  apply mul_le_mul_of_nonneg_right _ (Mesh.hatLoss_nonneg n)
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hs.le hh).2 hsh) (Real.sqrt_nonneg _))
    (differenceCurvature_le hs.le hsh) (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))

end Fit
end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace Fit

theorem innerNodes_chord (n : ℕ) {l h v : ℝ} (hh : 0 ≤ h) (hlh : l < h) (hv : v ∈ Icc (0:ℝ) 1) :
    innerNodes n l h (l+v*(h-l)) ≤ (1-v)*innerNodes n l h l + v*innerNodes n l h h + outerLoss n l h := by
  let V := fun (s : ℝ) (j : ℕ) ↦ nodeSize l h (diffL (s*(j:ℝ)/((n:ℝ)+1)) (diffL s Bvec))
  let M := fun j ↦ 1+(nodeFrac n j)^2+(1+nodeFrac n j)^2
  let C := nodeOp h*‖B2vec‖*(h-l)^2/8
  have hvv : v*(1-v) ≤ 1/4 := by nlinarith only [sq_nonneg (v-1/2)]
  have hval (j : ℕ) : V (l+v*(h-l)) j ≤ (1-v)*V l j+v*V h j+C*M j := by
    let b := nodeFrac n j
    obtain ⟨p,hp⟩ := orbit_double_quad Bvec_slope B1vec_slope b
    have hstep := nodeSize_chord (l := l) hh hp hlh hv
    have hP : 0 ≤ nodeOp h*((1+b^2+(1+b)^2)*‖B2vec‖)*(h-l)^2/2 := by unfold nodeOp; positivity
    have he (s : ℝ) : s*b = s*(j:ℝ)/((n:ℝ)+1) := by dsimp only [b,nodeFrac]; ring
    simp only [he] at hstep
    apply hstep.trans
    change _ ≤ (1-v)*_+v*_+C*M j
    apply add_le_add le_rfl
    have H := mul_le_mul_of_nonneg_left hvv hP
    dsimp only [M,C]
    change _ ≤ nodeOp h*‖B2vec‖*(h-l)^2/8*(1+b^2+(1+b)^2)
    linarith only [H]
  change Mesh.hatSum n (V _) ≤ _
  apply (Mesh.hatSum_mono n (fun j _ ↦ hval j)).trans_eq
  rw [Mesh.hatSum_add,Mesh.hatSum_add,Mesh.hatSum_mul,Mesh.hatSum_mul,Mesh.hatSum_mul]
  rfl

theorem twoOuter_cell (n : ℕ) {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    let h := l*(1+r)
    let e := innerLoss n h + outerLoss n l h
    (∫ s in Ioo l h, Mesh.outerField twoInner s) ≤
      l^(-(17/12):ℝ)*r*(Mesh.outerLeft (5/3) r*(innerNodes n l h l+e)+
        Mesh.outerRight (5/3) r*(innerNodes n l h h+e)) := by
  let h := l*(1+r)
  have hlh : l < h := by dsimp [h]; nlinarith only [mul_pos hl hr]
  have he := add_nonneg (innerLoss_nonneg n h) (outerLoss_nonneg n l h)
  apply Mesh.outer_cell hl hr.le (add_nonneg (innerNodes_nonneg _ _ _ _) he)
    (add_nonneg (innerNodes_nonneg _ _ _ _) he) (fun _ _ ↦ twoInner_nonneg)
  intro v hv
  let s := l*(1+r*v)
  have hls : l ≤ s := by dsimp [s]; nlinarith only [mul_nonneg hl.le (mul_nonneg hr.le hv.1)]
  have hsh : s ≤ h := by dsimp [s,h]; nlinarith only [mul_nonneg hl.le (mul_nonneg hr.le (sub_nonneg.mpr hv.2))]
  have hsp : s/l = 1+r*v := by dsimp [s]; field_simp
  have hss : s = l+v*(h-l) := by dsimp [s,h]; ring
  have hn := innerNodes_chord n (hl.le.trans hlh.le) hlh hv
  rw [← hss] at hn
  have H := twoInner_mesh n hl hls hsh
  rw [hsp] at H
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by nlinarith only [mul_nonneg hr.le hv.1]) _)
  change innerNodes n l h s + innerLoss n h ≤ (1-v)*(innerNodes n l h l+(innerLoss n h+outerLoss n l h))+v*(innerNodes n l h h+(innerLoss n h+outerLoss n l h))
  calc
    innerNodes n l h s+innerLoss n h ≤ ((1-v)*innerNodes n l h l+v*innerNodes n l h h+outerLoss n l h)+innerLoss n h := add_le_add hn le_rfl
    _ = (1-v)*(innerNodes n l h l+(innerLoss n h+outerLoss n l h))+v*(innerNodes n l h h+(innerLoss n h+outerLoss n l h)) := by ring

theorem twoInner_small {l s h : ℝ} (hl : 0 < l) (hls : l ≤ s) (hsh : s ≤ h) :
    twoInner s ≤ (s/l)^(3/4:ℝ)*(s^2*nodeSize l h B2vec) := by
  have hs := hl.trans_le hls
  have hh := hs.le.trans hsh
  let q := (s/l)^(3/4:ℝ)
  have hq : 0 ≤ q := Real.rpow_nonneg (div_nonneg hs.le hl.le) _
  calc
    _ ≤ ∫ _ : ℝ in Ioo 0 s, q*(s*nodeSize l h B2vec) := by
      refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
      · exact (ae_restrict_mem measurableSet_Ioo).mono (fun _ hx ↦ div_nonneg (Real.sqrt_nonneg _) hx.1.le)
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
        apply (div_le_iff₀ hx.1).mpr
        apply (nodeTwo_scale hl hls hsh x).trans
        apply (mul_le_mul_of_nonneg_left (nodeDouble_derivative (l := l) hh hx.1.le hs.le) hq).trans_eq
        ring
    _ = _ := by simp [Measure.real,Real.volume_Ioo,hs.le,smul_eq_mul,q]; ring

theorem twoOuter_short {l r : ℝ} (hl : 0 < l) (hr : 0 ≤ r) :
    let h := l*(1+r)
    (∫ s in Ioo l h, Mesh.outerField twoInner s) ≤
      l^(7/12:ℝ)*r*(1+r/3)*nodeSize l h B2vec := by
  apply Mesh.short_cell hl hr (nodeSize_nonneg _ _ _) (fun _ _ ↦ twoInner_nonneg)
  intro v hv
  have hls : l ≤ l*(1+r*v) := by nlinarith only [mul_nonneg hl.le (mul_nonneg hr hv.1)]
  have hsh : l*(1+r*v) ≤ l*(1+r) := by nlinarith only [mul_nonneg hl.le (mul_nonneg hr (sub_nonneg.mpr hv.2))]
  have H := twoInner_small hl hls hsh
  simpa only [mul_div_cancel_left₀ _ hl.ne'] using H

theorem twoOuter_tail {z : ℝ} (hz : 0 < z) :
    (∫ s in Ioo 0 z, Mesh.outerField twoInner s) ≤ nodeOp z*‖B2vec‖*z^(7/12:ℝ)/(7/12) := by
  apply Mesh.outer_tail hz (fun _ _ ↦ twoInner_nonneg)
  intro x hx
  have H := twoInner_small hx.1 le_rfl hx.2.le
  simp only [div_self hx.1.ne',Real.one_rpow,one_mul] at H
  exact H.trans (mul_le_mul_of_nonneg_left (nodeSize_le hz.le x B2vec) (sq_nonneg _))

theorem spectralOne_mesh (n : ℕ) : spectralOne ≤ spectrumConstant * (5:ℝ)^(-(17/12:ℝ)) *
    (oneNodes n 5 + nodeOp 5*5^2*‖B2vec‖*Mesh.hatLoss n) :=
  mul_le_mul_of_nonneg_left (oneInner_mesh n (by norm_num : (0:ℝ)<5))
    (mul_nonneg spectrumConstant_pos.le (Real.rpow_nonneg (by norm_num) _))

theorem spectralNone_node : spectralNone = spectrumConstant * (5:ℝ)^(-(17/12:ℝ)) * nodeSize 5 5 Bvec := by
  rw [spectralNone,spectralSize_gauge _ B_bounded B_memLp]
  rfl

end Fit
end AquilaSpline

end
end
