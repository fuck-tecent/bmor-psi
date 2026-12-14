import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SignedKernel

noncomputable section

open Set MeasureTheory

namespace AquilaSpline

def coreLow (a c L : ℝ) := ((1-c/L)^a)^2

def coreHigh (a c z ω m : ℝ) :=
  (z^2/((z-m)^2-ω^2))^(1-a)*Real.exp (2*rate a*c/(z-m-ω-c))

def coreError (a c z ω T m : ℝ) := max (1-coreLow a c (z-T-ω)) (coreHigh a c z ω m - 1)

theorem hard_field {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hb : a ≤ 1) :
    boundedField (hardDensity c a) :=
  ⟨hardDensity_measurable _ _,a/c,fun x ↦ (abs_of_nonneg (hardDensity_nonneg hc ha x)).le.trans
    (hardDensity_uniform hc ha hb x)⟩

theorem paired_core {z ω T c a b d E : ℝ} {f : ℝ → ℝ}
    (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1) (hz : 0 < z) (hω : 0 ≤ ω)
    (hT : 3*c ≤ z-T-ω) (h₁ : 0 ≤ b) (h₂ : 0 ≤ d) (hm : max b d ≤ T)
    (hf : intervalTest f (z-ω) (z+ω)) (hE : 0 ≤ E) (hErr : coreError a c z ω T (max b d) ≤ E) :
    |paired (2*z) (hardDensity c a) f b d-coreConstant a c z*plainPair f b d| ≤
      coreConstant a c z*E*fullSq f := by
  let K := coreConstant a c z
  have hK := (coreConstant_pos ha hc hz).le
  apply paired_near_error (hard_field hc ha.le hb) hf.lp _ _ _ _ _ (mul_nonneg hK hE)
  intro A hA hD
  let m := max b d
  have hmT : m ≤ T := hm
  have hg := overlap_geometry h₁ h₂ (hf.support hA) (hf.support hD) (by change 0 ≤ z-m; linarith)
  dsimp only at hg
  have hL : 3*c ≤ z-m-ω := by linarith
  have hp₁ : 0 < z-m-ω := by linarith
  have hp₂ : 0 < z-m+ω := by linarith
  have hpos : 0 < (z-m)^2-ω^2 := by nlinarith only [mul_pos hp₁ hp₂]
  let D := 2*z-A-b-d
  have hLo := hard_product_lower ha hb hc hz hT (show z-T-ω ≤ A by linarith [hg.1])
    (show z-T-ω ≤ D by dsimp only [D]; linarith [hg.2.1]) hg.2.2.2
  have hHi := hard_product_upper ha hb hc hz hL hg.1 hg.2.1 hpos hg.2.2.1
  change K*coreLow a c (z-T-ω) ≤ hardDensity c a A*hardDensity c a D at hLo
  rw [mul_assoc] at hHi
  change hardDensity c a A*hardDensity c a D ≤ K*coreHigh a c z ω m at hHi
  have l := (le_max_left _ _).trans hErr
  have r := (le_max_right _ _).trans hErr
  change 1-coreLow a c (z-T-ω) ≤ E at l
  change coreHigh a c z ω m-1 ≤ E at r
  have l' := mul_le_mul_of_nonneg_left l hK
  have r' := mul_le_mul_of_nonneg_left r hK
  change |hardDensity c a A*hardDensity c a D-K| ≤ K*E
  change 0 ≤ K at hK
  change K*_ ≤ K*E at l' r'
  exact abs_le.mpr ⟨by linarith only [l',hLo],by linarith only [r',hHi]⟩

def leftAtom (R : ℝ) (u f : ℝ → ℝ) (b d : ℝ) := u (R-b-d)*f b*f d

def rightAtom (R : ℝ) (u f : ℝ → ℝ) (b d : ℝ) := u (R-b-d)*f (R-d)*f (R-b)

def withAtoms (R : ℝ) (u f : ℝ → ℝ) (b d : ℝ) :=
  paired R u f b d + leftAtom R u f b d + rightAtom R u f b d

theorem intervalTest.off {f : ℝ → ℝ} {l r x : ℝ} (h : intervalTest f l r) (hx : x ∉ Icc l r) :
    f x = 0 := by by_contra! hh; exact hx (h.support hh)

theorem withAtoms_near {z ω T b d : ℝ} {u f : ℝ → ℝ} (h : intervalTest f (z-ω) (z+ω))
    (hT : T < z-ω) (hm : max b d ≤ T) :
    withAtoms (2*z) u f b d = paired (2*z) u f b d := by
  have hb := (le_max_left b d).trans hm
  have hb' : b ∉ Icc (z-ω) (z+ω) := fun hh ↦ by linarith [hh.1]
  have hb'' : 2*z-b ∉ Icc (z-ω) (z+ω) := fun hh ↦ by linarith [hh.2]
  simp [withAtoms,leftAtom,rightAtom,h.off hb',h.off hb'']

theorem overlap_far {z ω T b d x : ℝ} {f : ℝ → ℝ} (hf : intervalTest f (z-ω) (z+ω))
    (hT : T < max b d) (h₁ : f (x+b) ≠ 0) (h₂ : f (x+d) ≠ 0) :
    T-2*ω < b ∧ T-2*ω < d := by
  have h₃ := hf.support h₁
  have h₄ := hf.support h₂
  rcases lt_max_iff.mp hT with hh | hh <;> constructor <;> linarith [h₃.1,h₃.2,h₄.1,h₄.2]

theorem paired_far_off {z ω T b d : ℝ} {u f : ℝ → ℝ} (hf : intervalTest f (z-ω) (z+ω))
    (hm : T < max b d) (h : ¬(T-2*ω < b ∧ T-2*ω < d)) :
    paired (2*z) u f b d = 0 ∧ plainPair f b d = 0 := by
  have he (x : ℝ) : f (x+b)*f (x+d) = 0 := by
    by_contra! hh
    exact h (overlap_far hf hm (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh))
  simp only [paired,plainPair,he,mul_zero,integral_zero,and_self]

theorem withAtoms_far_off {z ω T b d : ℝ} {u f : ℝ → ℝ} (hf : intervalTest f (z-ω) (z+ω))
    (hm : T < max b d) (h : ¬(T-2*ω < b ∧ T-2*ω < d)) :
    withAtoms (2*z) u f b d = 0 := by
  have hw : f b*f d = 0 := by
    by_contra! hh
    apply h (overlap_far (x := 0) hf hm (by simpa using left_ne_zero_of_mul hh)
      (by simpa using right_ne_zero_of_mul hh))
  have hr : f (2*z-d)*f (2*z-b) = 0 := by
    by_contra! hh
    apply h (overlap_far (x := 2*z-b-d) hf hm ?_ ?_)
    · rw [show 2*z-b-d+b = 2*z-d by ring]
      exact left_ne_zero_of_mul hh
    · rw [show 2*z-b-d+d = 2*z-b by ring]
      exact right_ne_zero_of_mul hh
  simp only [withAtoms,leftAtom,rightAtom,mul_assoc,hw,hr,(paired_far_off hf hm h).1,mul_zero,add_zero]

end AquilaSpline
