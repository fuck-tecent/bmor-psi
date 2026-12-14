import Conjectures.Tfc.Tf052.Prior45Recover
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF45
variable {N : ℕ} {m : ℝ} {f g : Profile N}

theorem strongPair {h : Profile N} {d : ℕ→Profile N} (hf : MemLp f 2 volume)
    (hd : ∀ i,MemLp (d i) 2 volume) (hh : Strong d h) :
    Tendsto (fun i => ∫ x,f x*d i x) atTop (𝓝 (∫ x,f x*h x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh' := (hh.lim.const_mul (massL2 f)).sqrt
  rw [mul_zero,Real.sqrt_zero] at hh'
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hh'
  rw [Real.norm_eq_abs,← integral_sub (f:=fun x=>f x*d i x) (g:=fun x=>f x*h x) (hf.integrable_mul (hd i)) (hf.integrable_mul hh.mem)]
  simp only [←mul_sub]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Weak.square_pair_bound hf ((hd i).sub hh.mem)

private lemma quad {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (a b : ℝ) :
    (∫ x,(a*f x+b*g x)^2 ∂μ)=a^2*(∫ x,f x^2 ∂μ)+2*a*b*(∫ x,f x*g x ∂μ)+b^2*(∫ x,g x^2 ∂μ) := by
  have h1 := hf.integrable_sq.const_mul (a^2)
  have h2 : Integrable (fun x=>2*a*b*(f x*g x)) μ := (hf.integrable_mul hg).const_mul (2*a*b)
  have h3 := hg.integrable_sq.const_mul (b^2)
  have e : (fun x=>(a*f x+b*g x)^2) = fun x=>a^2*f x^2+2*a*b*(f x*g x)+b^2*g x^2 := by
    funext x
    ring
  rw [e,integral_add (f:=fun x=>a^2*f x^2+2*a*b*(f x*g x)) (h1.add h2) h3,
    integral_add h1 h2,integral_const_mul,integral_const_mul,integral_const_mul]

theorem massPoly (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (a b : ℝ) :
    massL2 (fun x=>a*f x+b*g x) =
    a^2*massL2 f+2*a*b*(∫ x,f x*g x)+b^2*massL2 g := by
  simpa only [massL2,sq_abs,lebesgue] using quad hf hg a b

theorem collisionOrth {h : Profile N} {d : ℕ→Profile N} {t : ℕ→ℝ}
    (hf : MemLp f 2 volume) (hu : massL2 f=1) (hd : ∀ i, MemLp (d i) 2 volume)
    (hu' : ∀ i,massL2 (d i)=1) (ht : ∀ i,0<t i) (ht' : Tendsto t atTop (𝓝 0))
    (hg : ∀ i,massL2 (fun x=>f x-t i*d i x)=1) (hh : Strong d h) : (∫ x,f x*h x)=0 := by
  apply tendsto_nhds_unique (strongPair hf hd hh)
  have tl := ht'.div_const 2
  rw [zero_div] at tl
  apply tl.congr
  intro i
  have e := massPoly hf (hd i) 1 (-(t i))
  simp only [one_mul,neg_mul,←sub_eq_add_neg,hg,hu,hu'] at e
  apply mul_left_cancel₀ (ht i).ne'
  linarith
end TF45
