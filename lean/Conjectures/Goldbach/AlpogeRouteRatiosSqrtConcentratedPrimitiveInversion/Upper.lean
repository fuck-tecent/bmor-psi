import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrimitiveInversion.Kernel
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedKernelExterior.Transform
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedKernelExterior.Gamma
/- The selector shift uses ConcentratedKernelExterior/Envelope.lean (216ef522).
   The public Gamma strip and rate mixing estimates apply on the full pair of strips. -/
namespace ConcentratedKernel
open Complex Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 6500 in
lemma mellin_shift (z : ℂ) :
    mellin selW z = mellin (fun x => (ConcentratedTransform.select x:ℂ)) (z+64) := by
  rw [← mellin_cpow_smul (fun x => (ConcentratedTransform.select x:ℂ)) z (64:ℂ)]
  congr 1
  funext u
  simp only [selW,ConcentratedTransform.select,selSinc_eq_sinc,Complex.ofReal_mul,Complex.ofReal_pow,smul_eq_mul]
  rw [show (64:ℂ) = ((64:ℕ):ℂ) by norm_num, Complex.cpow_natCast]
  ring
lemma gamma_factor (z : ℂ) (hz : 0<z.re) (n : ℕ) :
    Gamma (z+n) = Gamma z*(∏ j ∈ range n,(z+(j:ℂ))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0<(z+(n:ℂ)).re := by simp; positivity
    have hn : z+(n:ℂ)≠0 := by intro e; rw [e] at hp; simp at hp
    push_cast;rw [← add_assoc,Gamma_add_one _ hn,ih,prod_range_succ];ring
def polyG (y : ℝ) := Real.sqrt (1+|y|^2)*Real.sqrt (1+2*Real.pi*|y|)
lemma strip_norm (s : ℂ) (hs : 1/2 ≤ s.re) (hs' : s.re ≤ 3/2) :
    ‖Gamma (s+1/2)‖ ≤ polyG s.im * Real.exp (-(Real.pi*|s.im|)/2) := by
  have hre : (s+1/2).re = s.re+1/2 := by simp
  have him : (s+1/2).im = s.im := by simp
  simpa only [him,polyG] using ConcentratedGamma.gamma_strip (s+1/2) (by rw [hre];linarith) (by rw [hre];linarith)
lemma factorize (s t : ℂ) (hz : 0<(s+t+1).re) :
    Wfn s t = Gamma (s+1/2)*Gamma (t+1/2)*(∏ j ∈ range 64, (s+t+1+(j:ℂ))) *
      ConcentratedTransform.blend (s+t+1+64) := by
  let z := s+t+1
  have h : 0<z.re := hz
  change _ / Gamma z * mellin selW z = _
  rw [mellin_shift, ConcentratedTransform.selector_split _ (by simp;linarith),
    show Gamma (z+64) = Gamma z*(∏ j ∈ range 64,(z+(j:ℂ))) by simpa using gamma_factor z h 64]
  change _ = _ * (∏ j ∈ range 64,(z+(j:ℂ))) * ConcentratedTransform.blend (z+64)
  field_simp [Complex.Gamma_ne_zero_of_re_pos h]
set_option maxRecDepth 6500 in
lemma upper (s t : ℂ) (hs : 1/2 ≤ s.re) (hs' : s.re ≤ 3/2)
    (ht : 1/2 ≤ t.re) (ht' : t.re ≤ 3/2) :
    let z := s+t+1
    ‖Wfn s t‖ ≤ Real.exp 84*(84:ℝ)^(-z.re-64)*polyG s.im*polyG t.im*
      (∏ j ∈ range 64,(z.re+(j:ℝ)+|z.im|))*
      Real.exp (-(Real.pi/2)*(|s.im|+|t.im|)+Real.arctan (Real.pi/42)*|z.im|) := by
  intro z
  have hz : 0<z.re := by simp [z];linarith
  have hn (j : ℕ) : ‖z+(j:ℂ)‖ ≤ z.re+(j:ℝ)+|z.im| := by
    have hh : 0≤(z+(j:ℂ)).re := by simp;positivity
    simpa [abs_of_nonneg hh,abs_of_nonneg hz.le,abs_of_nonneg (show 0 ≤ z.re+(j:ℝ) by positivity)] using Complex.norm_le_abs_re_add_abs_im (z+(j:ℂ))
  have hP := prod_le_prod₀ (s:=range 64) (fun j _ => norm_nonneg (z+(j:ℂ))) (fun j _ => hn j)
  have hb := ConcentratedTransform.mixing_bound (z+64) (by simp;linarith)
  have hD : -(z+64).re = -z.re-64 := by simp;ring
  have hI : (z+64).im = z.im := by simp
  rw [hD,hI] at hb
  rw [factorize _ _ hz,norm_mul,norm_mul,norm_mul,norm_prod]
  have h1 := strip_norm s hs hs'
  have h2 := strip_norm t ht ht'
  calc
    _ ≤ (polyG s.im*Real.exp (-(Real.pi*|s.im|)/2))*(polyG t.im*Real.exp (-(Real.pi*|t.im|)/2))*
        (∏ j ∈ range 64,(z.re+(j:ℝ)+|z.im|)) *
        (Real.exp 84*(84:ℝ)^(-z.re-64)*Real.exp (Real.arctan (Real.pi/42)*|z.im|)) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))
        hP (prod_nonneg (fun _ _ => norm_nonneg _)) (mul_nonneg ((norm_nonneg _).trans h1) ((norm_nonneg _).trans h2)))
        hb (norm_nonneg _) (mul_nonneg (mul_nonneg ((norm_nonneg _).trans h1) ((norm_nonneg _).trans h2))
          ((prod_nonneg (fun _ _ => norm_nonneg _)).trans hP))
    _ = _ := by
      rw [show -(Real.pi/2)*(|s.im|+|t.im|)+Real.arctan (Real.pi/42)*|z.im| =
          (-(Real.pi*|s.im|)/2+ -(Real.pi*|t.im|)/2)+Real.arctan (Real.pi/42)*|z.im| by ring,Real.exp_add,Real.exp_add]
      ring
end
end ConcentratedKernel
