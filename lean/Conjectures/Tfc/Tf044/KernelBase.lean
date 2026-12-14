import Conjectures.Tfc.Tf044.TranslateBase

open MeasureTheory FourierTransform Filter
noncomputable section
namespace TF44
open Line
variable {ν C : ℝ} {V v w : ℝ → ℝ}

theorem formCongr (hv : MemLp v 2 volume) (he : v =ᵐ[volume] w) :
    form ν V v = form ν V w ∧ (Dom ν V C v → Dom ν V C w) := by
  have hw := hv.ae_eq he
  have h : lift hv = lift hw := by
    apply Lp.ext
    filter_upwards [he,lift_ae hv,lift_ae hw] with x hx ha hb
    rw [ha,hb,hx]
  have eq : kinetic ν v = kinetic ν w := by
    funext x
    rw [kinetic,kinetic,ft_eq hv,ft_eq hw,h]
  constructor
  · unfold form
    rw [eq]
    congr 1
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  intro hd
  refine ⟨hw,eq ▸ hd.2.1,hd.2.2.congr ?_⟩
  filter_upwards [he] with x hx
  rw [hx]

theorem measKernel (hv : Dom ν V C v) (hk : ∀ w, Dom ν V C w →
    form ν V (fun t=>v t+w t)=form ν V (fun t=>v t-w t)) :
    ∃ u, Measurable u ∧ v =ᵐ[volume] u ∧ Dom ν V C u ∧
    (∀ w, Dom ν V C w → form ν V (fun t=>u t+w t)=form ν V (fun t=>u t-w t)) := by
  obtain ⟨u,hm,he⟩ := hv.1.aestronglyMeasurable.aemeasurable
  refine ⟨u,hm,he,(formCongr hv.1 he).2 hv,?_⟩
  intro w hw
  have hp := (formCongr (ν:=ν) (V:=V) (C:=C) (hv.1.add hw.1) (he.add (Filter.EventuallyEq.rfl (f:=w)))).1
  have hn := (formCongr (ν:=ν) (V:=V) (C:=C) (hv.1.sub hw.1) (he.sub (Filter.EventuallyEq.rfl (f:=w)))).1
  exact hp.symm.trans ((hk w hw).trans hn)

theorem ftScale (hv : MemLp v 2 volume) (b : ℝ) :
    ft (fun x=>b*v x) =ᵐ[volume] fun ξ => (b:ℂ) • ft v ξ := by
  have hb : MemLp (fun x=>b*v x) 2 volume := hv.const_mul b
  have hl : lift hb = (b:ℂ) • lift hv := by
    apply Lp.ext
    filter_upwards [lift_ae hb,lift_ae hv,Lp.coeFn_smul (b:ℂ) (lift hv)] with x hx hy hz
    rw [hx,hz,Pi.smul_apply,hy,Complex.ofReal_mul,smul_eq_mul]
  have he : 𝓕 (lift hb) = (b:ℂ) • 𝓕 (lift hv) := by
    rw [hl]
    exact map_smul (Lp.fourierTransformₗᵢ ℝ ℂ) _ _
  filter_upwards [scale_ae.ae (Lp.coeFn_smul (b:ℂ) (𝓕 (lift hv)))] with ξ hξ
  rw [ft_eq hb,he,hξ,Pi.smul_apply,ft_eq hv,smul_comm]

theorem domScale (hv : Dom ν V C v) (b : ℝ) :
    Dom ν V C (fun x=>b*v x) ∧ form ν V (fun x=>b*v x) = b^2*form ν V v := by
  have he : kinetic ν (fun x=>b*v x) =ᵐ[volume] fun ξ => b^2*kinetic ν v ξ := by
    filter_upwards [ftScale hv.1 b] with ξ hξ
    rw [kinetic,hξ,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,kinetic]
    ring
  have eq (W : ℝ → ℝ) (x : ℝ) : W x*(b*v x)^2 = b^2*(W x*v x^2) := by ring
  constructor
  · refine ⟨hv.1.const_mul b,(hv.2.1.const_mul _).congr he.symm,(hv.2.2.const_mul (b^2)).congr ?_⟩
    filter_upwards with x
    exact (eq (fun x=>V x+C) x).symm
  unfold form
  simp_rw [eq V]
  rw [integral_congr_ae he,integral_const_mul,integral_const_mul,mul_add]

theorem ftPlus (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) :
    ft (fun x=>v x+w x) =ᵐ[volume] fun ξ=>ft v ξ+ft w ξ := by
  have h := ft_sub hv (hw.const_mul (-1:ℝ))
  have hs := ftScale hw (-1)
  simp only [neg_one_mul,sub_neg_eq_add,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul] at h hs
  filter_upwards [h,hs] with ξ ha hb
  rw [ha,hb,sub_neg_eq_add]

end TF44
