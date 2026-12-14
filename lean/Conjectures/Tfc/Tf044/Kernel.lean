import Conjectures.Tfc.Tf044.KernelBase
import Conjectures.Tfc.Tf044.Mult

open MeasureTheory FourierTransform Filter
noncomputable section
namespace TF44
open Line
variable {ν C : ℝ} {V v w : ℝ → ℝ}

private theorem weightedAdd {U : ℝ → ℝ} (hv : MemLp v 2 volume) (hw : MemLp w 2 volume)
    (hi : Integrable (fun x=>U x*v x^2) volume) (hj : Integrable (fun x=>U x*w x^2) volume) :
    Integrable (fun x=>U x*(v x+w x)^2) volume := by
  have hcross : Integrable (fun x=>U x*v x*w x) volume := by
    refine (hi.norm.add hj.norm).mono' ?_ ?_
    · have eq : (fun x=>U x*v x*w x) = fun x=>(U x*v x^2/v x)*w x := by
        funext x
        by_cases h : v x = 0
        · simp [h]
        field_simp
      rw [eq]
      exact ((hi.aemeasurable.div hv.aestronglyMeasurable.aemeasurable).mul
        hw.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    filter_upwards with x
    simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_pow]
    rw [mul_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    nlinarith [sq_nonneg (|v x|-|w x|)]
  refine ((hi.add hj).add (hcross.const_mul 2)).congr ?_
  filter_upwards with x
  simp only [Pi.add_apply]
  ring

private theorem ordinaryWt (hv : Dom ν V C v) :
    Integrable (fun x=>V x*v x^2) volume := by
  refine (hv.2.2.sub (hv.1.integrable_sq.const_mul C)).congr ?_
  filter_upwards with x
  simp only [Pi.sub_apply,add_mul,add_sub_cancel_right]

private theorem integralLaw {a b c d : ℝ → ℝ}
    (ha : Integrable a volume) (hb : Integrable b volume) (hc : Integrable c volume)
    (he : ∀ᵐ x ∂volume, c x+d x=2*(a x+b x)) :
    (∫ x,c x)+(∫ x,d x)=2*((∫ x,a x)+(∫ x,b x)) := by
  have hd : Integrable d volume := by
    apply (((ha.add hb).const_mul 2).sub hc).congr
    filter_upwards [he] with x hx
    simp only [Pi.sub_apply,Pi.add_apply]
    linarith only [hx]
  rw [←integral_add hc hd,←integral_add ha hb,←integral_const_mul]
  exact integral_congr_ae he

theorem domParallelogram (hn : 0 < ν) (hv : Dom ν V C v) (hw : Dom ν V C w) :
    Dom ν V C (fun x=>v x+w x) ∧
      form ν V (fun x=>v x+w x)+form ν V (fun x=>v x-w x)=2*(form ν V v+form ν V w) := by
  have mem : MemLp (fun x=>v x+w x) 2 volume := hv.1.add hw.1
  have eq : ∀ᵐ x ∂volume, kinetic ν (fun t=>v t+w t) x+kinetic ν (fun t=>v t-w t) x =
      2*(kinetic ν v x+kinetic ν w x) := by
    filter_upwards [ftPlus hv.1 hw.1,ft_sub hv.1 hw.1] with x hx hy
    simp only [kinetic,hx,hy,← mul_add,parallelogram_law_with_norm ℂ]
    ring
  have ik : Integrable (kinetic ν (fun t=>v t+w t)) volume := by
    refine ((hv.2.1.add hw.2.1).const_mul 2).mono' ?_ ?_
    · exact (mult_meas hn).aestronglyMeasurable.mul ((ft_l2 mem).aestronglyMeasurable.norm.pow 2)
    filter_upwards [eq] with x hx
    have kpos (g : ℝ → ℝ) : 0 ≤ kinetic ν g x :=
      mul_nonneg (mult_nonneg hn x) (sq_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg (kpos _)]
    simp only [Pi.add_apply]
    linarith only [hx,kpos (fun t=>v t-w t)]
  refine ⟨⟨mem,ik,weightedAdd hv.1 hw.1 hv.2.2 hw.2.2⟩,?_⟩
  have k := integralLaw hv.2.1 hw.2.1 ik eq
  have f := ordinaryWt hv
  have g := ordinaryWt hw
  have p := integralLaw (d:=fun x=>V x*(v x-w x)^2) f g (weightedAdd hv.1 hw.1 f g)
    (Eventually.of_forall fun x => by ring)
  unfold form
  linarith only [k,p]

theorem kernelShift (hn : 0<ν) (hv : Dom ν V C v)
    (hk : ∀ w, Dom ν V C w → form ν V (fun t=>v t+w t)=form ν V (fun t=>v t-w t))
    {w : ℝ → ℝ} (hw : Dom ν V C w) (b : ℝ) :
    Dom ν V C (fun t=>v t+b*w t) ∧ form ν V (fun t=>v t+b*w t)=b^2*form ν V w := by
  have hzero : form ν V v = 0 := by
    have eq := hk v hv
    have ep : (fun t=>v t+v t) = fun t=>2*v t := by funext t; ring
    have en : (fun t=>v t-v t) = fun t=>0*v t := by funext t; ring
    rw [ep,en,(domScale hv 2).2,(domScale hv 0).2] at eq
    linarith only [eq]
  obtain ⟨hb,he⟩ := domScale hw b
  obtain ⟨hd,hp⟩ := domParallelogram hn hv hb
  rw [←hk _ hb,he,hzero] at hp
  exact ⟨hd,by linarith only [hp]⟩
end TF44
