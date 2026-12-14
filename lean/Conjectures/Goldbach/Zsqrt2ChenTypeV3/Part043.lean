import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Base
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

section
namespace RootTwoDot.HinzFejerKernel
open Complex MeasureTheory AddCircle
open scoped Classical BigOperators NNReal
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
abbrev T := AddCircle (1:ℝ)

noncomputable def geom (N : ℕ) (z : T) : ℂ :=
  ∑ j ∈ Finset.range N, (fourier 1 z)^j

noncomputable def kernel (N : ℕ) (z : T) : ℝ := ‖geom N z‖^2/(N:ℝ)

theorem kernel_nonneg (N : ℕ) (z : T) : 0≤kernel N z := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem fourier_norm_at (m : ℤ) (z : T) : ‖fourier m z‖=1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

theorem geom_bound (N : ℕ) (z : T) (hz : fourier 1 z≠1) :
    ‖geom N z‖≤2/‖fourier 1 z-1‖ := by
  have h : geom N z*(fourier 1 z-1)=(fourier 1 z)^N-1 := geom_sum_mul _ _
  have hn : 0<‖fourier 1 z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  apply (le_div_iff₀ hn).mpr
  rw [←norm_mul,h]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_pow,fourier_norm_at,one_pow,norm_one]; norm_num)

theorem kernel_bound {N : ℕ} (hN : 0<N) (z : T) (hz : fourier 1 z≠1) :
    kernel N z≤4/((N:ℝ)*‖fourier 1 z-1‖^2) := by
  have hn : 0<‖fourier 1 z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have h := geom_bound N z hz
  unfold kernel
  calc
    _ ≤ (2/‖fourier 1 z-1‖)^2/(N:ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h _) (Nat.cast_nonneg _)
    _ = _ := by field_simp [hn.ne',show (N:ℝ)≠0 by exact_mod_cast hN.ne']; ring

theorem fourier_nat_power (j : ℕ) (z : T) : (fourier 1 z)^j=fourier (j:ℤ) z := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,ih,Nat.cast_succ,fourier_add]

theorem kernel_expand {N : ℕ} (_hN : 0<N) (z : T) :
    (kernel N z:ℂ)=(∑ j∈Finset.range N,∑ k∈Finset.range N,fourier ((j:ℤ)-(k:ℤ)) z)/(N:ℂ) := by
  unfold kernel geom
  push_cast
  congr 1
  rw [←Complex.ofReal_pow,Complex.sq_norm,←Complex.mul_conj]
  simp_rw [fourier_nat_power, map_sum, ←fourier_neg, Finset.sum_mul, Finset.mul_sum, ←fourier_add,sub_eq_add_neg]

theorem integral_fourier_zero_mode (k : ℤ) :
    (∫ z:T,fourier k z ∂(haarAddCircle (T:=1))) = if k=0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T:=1) k) 0
  rw [fourierCoeff,neg_zero] at h
  simpa [fourier_zero,Pi.single_apply,eq_comm] using h

theorem kernel_mass {N : ℕ} (hN : 0<N) :
    (∫ z:T,(kernel N z:ℂ) ∂(haarAddCircle (T:=1))) = 1 := by
  simp_rw [kernel_expand hN,div_eq_mul_inv]
  rw [integral_mul_const]
  have hi (j k : ℕ) : Integrable (fun z:T=>fourier ((j:ℤ)-(k:ℤ)) z) (haarAddCircle (T:=1)) :=
    (map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun j _=>integrable_finsetSum _ (fun k _=>hi j k))]
  simp_rw [integral_finsetSum _ (fun k _=>hi _ k),integral_fourier_zero_mode, sub_eq_zero, Nat.cast_inj]
  have h : (∑ j ∈ Finset.range N,∑ k ∈ Finset.range N,if j=k then (1:ℂ) else 0)=(N:ℂ) := by
    calc
      _ = ∑ _j ∈ Finset.range N,(1:ℂ) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [hj]
      _ = _ := by simp
  rw [h]
  rw [mul_inv_cancel₀ (show (N:ℂ)≠0 by exact_mod_cast hN.ne')]

end RootTwoDot.HinzFejerKernel

end

section
namespace RootTwoDot.HinzFejerKernel
open Complex MeasureTheory AddCircle
open scoped Classical BigOperators NNReal
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

theorem continuous_kernel (N : ℕ) : Continuous (kernel N) := by
  unfold kernel geom
  fun_prop

theorem kernel_mass_real {N : ℕ} (hN : 0<N) :
    (∫ z:T,kernel N z ∂(haarAddCircle (T:=1))) = 1 := by
  apply Complex.ofReal_injective
  change Complex.ofReal (∫ z:T,kernel N z ∂(haarAddCircle (T:=1)))=1
  rw [←integral_complex_ofReal]
  exact kernel_mass hN

noncomputable def approx (N : ℕ) (f : C(T,ℂ)) (x : T) : ℂ :=
  ∫ z:T,(kernel N z:ℂ)*f (x-z) ∂(haarAddCircle (T:=1))




theorem approx_error {N : ℕ} (hN : 0<N) (f : C(T,ℂ)) (x : T)
    {δ R ε : ℝ} (hδ : 0<δ) (hR : 0≤R) (hε : 0≤ε)
    (hf : ∀ z,‖f z‖≤R)
    (hlocal : ∀ z,‖fourier 1 z-1‖<δ → ‖f (x-z)-f x‖≤ε) :
    ‖approx N f x-f x‖≤ε+8*R/((N:ℝ)*δ^2) := by
  let μ := haarAddCircle (T:=1)
  let A := 8*R/((N:ℝ)*δ^2)
  let g : T→ℂ := fun z => (kernel N z:ℂ)*f (x-z)
  let j : T→ℂ := fun z => (kernel N z:ℂ)*f x
  let b : T→ℝ := fun z => ε*kernel N z+A
  have hK := continuous_kernel N
  have hG : Continuous g := (Complex.continuous_ofReal.comp hK).mul
    (f.continuous.comp (continuous_const.sub continuous_id))
  have hJ : Continuous j := (Complex.continuous_ofReal.comp hK).mul continuous_const
  have hb : Continuous b := (continuous_const.mul hK).add continuous_const
  have hcompact (u : T→ℂ) (hu : Continuous u) : Integrable u μ :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hBg : Integrable b μ := hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI : (∫ z,j z ∂μ)=f x := by
    change (∫ z:T,(kernel N z:ℂ)*f x ∂μ)=_
    rw [integral_mul_const,kernel_mass hN,one_mul]
  have hrow (z : T) : ‖g z-j z‖≤b z := by
    change ‖(kernel N z:ℂ)*f (x-z)-(kernel N z:ℂ)*f x‖≤_
    rw [←mul_sub,norm_mul,Complex.norm_of_nonneg (kernel_nonneg N z)]
    by_cases hz : ‖fourier 1 z-1‖<δ
    · exact (mul_le_mul_of_nonneg_left (hlocal z hz) (kernel_nonneg _ _)).trans
        (by unfold b A; linarith [show 0≤8*R/((N:ℝ)*δ^2) by positivity])
    · have hdist : δ≤‖fourier 1 z-1‖ := le_of_not_gt hz
      have hne : fourier 1 z≠1 := by intro h; rw [h,sub_self,norm_zero] at hdist; linarith
      have hKz := kernel_bound hN z hne
      have hk' : kernel N z≤4/((N:ℝ)*δ^2) := hKz.trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hdist _) (Nat.cast_nonneg _)))
      have hf' : ‖f (x-z)-f x‖≤2*R := (norm_sub_le _ _).trans (by linarith [hf (x-z),hf x])
      calc
        _ ≤ (4/((N:ℝ)*δ^2))*(2*R) := mul_le_mul hk' hf' (norm_nonneg _) (by positivity)
        _ = A := by unfold A; ring
        _ ≤ _ := by unfold b; linarith [mul_nonneg hε (kernel_nonneg N z)]
  have hh := norm_integral_le_of_norm_le hBg (Filter.Eventually.of_forall hrow)
  rw [integral_sub (hcompact g hG) (hcompact j hJ),hI] at hh
  have hbI : (∫ z,b z ∂μ)=ε+A := by
    unfold b
    rw [integral_add ((hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
      (integrable_const _),integral_const_mul,kernel_mass_real hN,mul_one,integral_const]
    simp [μ,measureReal_def]
  rw [hbI] at hh
  exact hh

end RootTwoDot.HinzFejerKernel

end

section
namespace RootTwoDot.HinzFejerKernel
open Complex MeasureTheory AddCircle
open scoped Classical BigOperators NNReal
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

theorem fourier_sub_arg (m : ℤ) (x y : T) :
    fourier m (x-y) = fourier m x*fourier (-m) y := by
  rw [fourier_apply,zsmul_sub,sub_eq_add_neg,toCircle_add,Circle.coe_mul,←neg_smul,
    ←fourier_apply,←fourier_apply]

theorem integral_reflect_translate (f : T→ℂ) (x : T) :
    (∫ z:T,f (x-z) ∂(haarAddCircle (T:=1)))=∫ z:T,f z ∂(haarAddCircle (T:=1)) := by
  simp_rw [sub_eq_add_neg]
  rw [integral_neg_eq_self (fun z:T=>f (x+z)) (haarAddCircle (T:=1)), integral_add_left_eq_self]

theorem approx_modes {N : ℕ} (hN : 0<N) (f : C(T,ℂ)) (x : T) :
    approx N f x =
      (∑ j∈Finset.range N,∑ k∈Finset.range N,
        fourier ((j:ℤ)-(k:ℤ)) x *
          (∫ z:T,fourier ((k:ℤ)-(j:ℤ)) z*f z ∂(haarAddCircle (T:=1))))/(N:ℂ) := by
  let F : T→ℂ := fun z => (kernel N (x-z):ℂ)*f z
  have he : approx N f x = ∫ z:T,F z ∂(haarAddCircle (T:=1)) := by
    unfold approx
    rw [←integral_reflect_translate F x]
    simp [F]
  rw [he]
  let H : T→ℂ := fun z => ∑ j∈Finset.range N,∑ k∈Finset.range N,
    fourier ((j:ℤ)-(k:ℤ)) x*fourier (-((j:ℤ)-(k:ℤ))) z*f z
  have hF (z : T) : F z = H z*(N:ℂ)⁻¹ := by
    unfold F H
    rw [kernel_expand hN,div_eq_mul_inv,mul_right_comm]
    congr 1
    simp_rw [Finset.sum_mul,fourier_sub_arg]
  simp_rw [hF]
  rw [integral_mul_const]
  unfold H
  have hi (j k : ℕ) : Integrable (fun z:T=>fourier ((j:ℤ)-(k:ℤ)) x *
      fourier (-((j:ℤ)-(k:ℤ))) z*f z) (haarAddCircle (T:=1)) :=
    ((continuous_const.mul (map_continuous _)).mul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun j _=>integrable_finsetSum _ (fun k _=>hi j k))]
  simp_rw [integral_finsetSum _ (fun k _=>hi _ k),mul_assoc, integral_const_mul, neg_sub,div_eq_mul_inv]

theorem mode_integral_norm_le {f : C(T,ℂ)} {R : ℝ} (hf : ∀ x,‖f x‖≤R) (m : ℤ) :
    ‖∫ z:T,fourier m z*f z ∂(haarAddCircle (T:=1))‖≤R := by
  have hh : ∀ᵐ z:T ∂(haarAddCircle (T:=1)), ‖fourier m z*f z‖≤R := by
    apply Filter.Eventually.of_forall
    intro z
    rw [norm_mul,fourier_norm_at,one_mul]
    exact hf z
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const hh

end RootTwoDot.HinzFejerKernel

end

section
namespace RootTwoDot.HinzFejerKernel
open Complex MeasureTheory AddCircle
open scoped Classical BigOperators NNReal
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩




theorem sum_approx_bound {ι : Type*} (S : Finset ι) (w : ι→ℂ) (p : ι→T) {N : ℕ} (hN : 0<N)
    (f : C(T,ℂ)) {R E : ℝ} (hR : 0≤R) (_hE : 0≤E)
    (hf : ∀ z,‖f z‖≤R)
    (hmode : ∀ m : ℤ, |m|<(N:ℤ) → ‖∑ i∈S,w i*fourier m (p i)‖≤E) :
    ‖∑ i∈S,w i*approx N f (p i)‖ ≤ (N:ℝ)*R*E := by
  let A (j k : ℕ) := ∫ z:T,fourier ((k:ℤ)-(j:ℤ)) z*f z ∂(haarAddCircle (T:=1))
  let F (j k : ℕ) := A j k*(∑ i∈S,w i*fourier ((j:ℤ)-(k:ℤ)) (p i))
  have hF : (∑ i∈S,w i*approx N f (p i)) =
      (∑ j∈Finset.range N,∑ k∈Finset.range N,F j k)/(N:ℂ) := by
    simp_rw [approx_modes hN,←mul_div_assoc,Finset.mul_sum,←Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _=>?_ )
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _=>?_ )
    unfold F A
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  have hNK : (0:ℝ)<N := Nat.cast_pos.mpr hN
  rw [hF,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ hNK).mpr
  have hterm (j : ℕ) (hj : j∈Finset.range N) (k : ℕ) (hk : k∈Finset.range N) :
      ‖F j k‖≤R*E := by
    have hj' : (j:ℤ)<N := by exact_mod_cast Finset.mem_range.mp hj
    have hk' : (k:ℤ)<N := by exact_mod_cast Finset.mem_range.mp hk
    have h : |(j:ℤ)-(k:ℤ)|<(N:ℤ) := abs_lt.mpr
      ⟨by linarith [show (0:ℤ)≤j by positivity],by linarith [show (0:ℤ)≤k by positivity]⟩
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_mul (mode_integral_norm_le hf _) (hmode _ h) (norm_nonneg _) hR
  calc
    _ ≤ ∑ j∈Finset.range N,∑ k∈Finset.range N,‖F j k‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>norm_sum_le _ _))
    _ ≤ ∑ _j∈Finset.range N,∑ _k∈Finset.range N,R*E :=
      Finset.sum_le_sum fun j hj => Finset.sum_le_sum (hterm j hj)
    _ = _ := by simp [nsmul_eq_mul]; ring




theorem sum_taper_bound {ι : Type*} (S : Finset ι) (w : ι→ℂ) (p : ι→T) {N : ℕ} (hN : 0<N)
    (f : C(T,ℂ)) {δ R ε E M : ℝ} (hδ : 0<δ) (hR : 0≤R) (hε : 0≤ε) (hE : 0≤E)
    (hf : ∀ z,‖f z‖≤R)
    (hlocal : ∀ x z,‖fourier 1 z-1‖<δ → ‖f (x-z)-f x‖≤ε)
    (hM : (∑ i∈S,‖w i‖)≤M)
    (hmode : ∀ m : ℤ, |m|<(N:ℤ) → ‖∑ i∈S,w i*fourier m (p i)‖≤E) :
    ‖∑ i∈S,w i*f (p i)‖ ≤ (N:ℝ)*R*E+M*(ε+8*R/((N:ℝ)*δ^2)) := by
  let G := fun i => w i*approx N f (p i)
  let H := fun i => w i*(f (p i)-approx N f (p i))
  let D := ε+8*R/((N:ℝ)*δ^2)
  have he : (∑ i∈S,w i*f (p i)) = (∑ i∈S,G i)+(∑ i∈S,H i) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold G H
    ring
  have hH : ‖∑ i∈S,H i‖≤M*D := by
    calc
      _ ≤ ∑ i∈S,‖H i‖ := norm_sum_le _ _
      _ ≤ ∑ i∈S,‖w i‖*D := by
        apply Finset.sum_le_sum
        intro i _
        unfold H
        rw [norm_mul, norm_sub_rev]
        exact mul_le_mul_of_nonneg_left (approx_error hN f (p i) hδ hR hε hf (hlocal (p i))) (norm_nonneg _)
      _ = (∑ i∈S,‖w i‖)*D := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hM (by unfold D; positivity)
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (sum_approx_bound S w p hN f hR hE hf hmode) hH)


end RootTwoDot.HinzFejerKernel

end

section
namespace RootTwoDot.HinzRieszPerronKernel
open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable def rieszCut (t : ℝ) : ℂ :=
  Set.indicator (Ioc (0:ℝ) 1) (fun x => 1-(x:ℂ)) t

noncomputable def rieszKernel (s : ℂ) : ℂ := 1/(s*(s+1))

theorem rieszCut_continuousAt {t : ℝ} (ht : 0<t) : ContinuousAt rieszCut t := by
  have h : ∀ᶠ u : ℝ in 𝓝 t, 0<u := lt_mem_nhds ht
  have he : rieszCut =ᶠ[𝓝 t] fun u : ℝ => (max 0 (1-u):ℝ) := by
    filter_upwards [h] with u hu
    by_cases hh : u≤1
    · simp [rieszCut,hu,hh,Complex.ofReal_sub]
    · simp [rieszCut,hh,max_eq_left (sub_nonpos.mpr (le_of_not_ge hh))]
  exact ((continuous_ofReal.comp (continuous_const.max (continuous_const.sub continuous_id))).continuousAt
    (x:=t)).congr he.symm

theorem riesz_hasMellin {s : ℂ} (hs : 0<s.re) : HasMellin rieszCut s (rieszKernel s) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc 1 (s:=s) (by simpa using add_pos hs zero_lt_one)
  have h := hasMellin_sub h1.1 h2.1
  have he : (fun t : ℝ => (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℂ)) t -
      (Ioc (0:ℝ) 1).indicator (fun t => (t:ℂ)^(1:ℂ)) t) = rieszCut := by
    funext t
    by_cases ht : t∈Ioc (0:ℝ) 1 <;> simp [rieszCut,ht]
  rw [he,h1.2,h2.2] at h
  have h0 : s≠0 := by intro he; rw [he,zero_re] at hs; linarith
  have hN : s+1≠0 := by
    intro he
    have hh := congrArg Complex.re he
    simp only [add_re,one_re,zero_re] at hh
    linarith
  convert h using 1
  unfold rieszKernel
  field_simp [h0,hN]
  ring

theorem rieszKernel_vertical_norm {σ : ℝ} (hσ : 1≤σ) (y : ℝ) :
    ‖rieszKernel ((σ:ℂ)+I*(y:ℂ))‖≤(1+y^2)⁻¹ := by
  let z := (σ:ℂ)+I*(y:ℂ)
  have hzR : z.re=σ := by simp [z,mul_re]
  have hzI : z.im=y := by simp [z,mul_im]
  have hs : (1:ℝ)≤σ^2 := by nlinarith
  have hzn : ‖z‖^2=σ^2+y^2 := by rw [Complex.sq_norm,normSq_apply,hzR,hzI]; ring
  have hzn' : ‖z+1‖^2=(σ+1)^2+y^2 := by
    rw [Complex.sq_norm,normSq_apply,add_re,add_im,hzR,hzI,one_re,one_im]; ring
  have he : ‖z‖≤‖z+1‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hzn,hzn']
    nlinarith
  have hn : 1+y^2≤‖z‖*‖z+1‖ := calc
    _ ≤ ‖z‖^2 := by rw [hzn]; nlinarith [sq_nonneg y]
    _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
  have hy : 0<1+y^2 := by positivity
  change ‖rieszKernel z‖≤_
  rw [rieszKernel,one_div,norm_inv,norm_mul]
  simpa only [one_div] using one_div_le_one_div_of_le hy hn

theorem riesz_vertical_integrable {σ : ℝ} (hσ : 1≤σ) : VerticalIntegrable rieszKernel σ := by
  unfold VerticalIntegrable
  have hm : Measurable (fun y : ℝ => rieszKernel ((σ:ℂ)+y*I)) := by
    unfold rieszKernel
    fun_prop
  exact integrable_inv_one_add_sq.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun y=>by simpa [mul_comm I] using rieszKernel_vertical_norm hσ y)

theorem riesz_inverse {σ t : ℝ} (hσ : 1≤σ) (ht : 0<t) :
    mellinInv σ rieszKernel t=rieszCut t := by
  have h (y : ℝ) : mellin rieszCut ((σ:ℂ)+y*I)=rieszKernel ((σ:ℂ)+y*I) :=
    (riesz_hasMellin (by simp [Complex.mul_re]; linarith)).2
  have he : VerticalIntegrable (mellin rieszCut) σ := by
    unfold VerticalIntegrable
    simp_rw [h]
    exact riesz_vertical_integrable hσ
  have hi := mellinInv_mellin_eq σ rieszCut ht
    (riesz_hasMellin (s:=(σ:ℂ)) (by simp; linarith)).1 he (rieszCut_continuousAt ht)
  unfold mellinInv at hi ⊢
  simpa only [h] using hi

theorem rieszKernel_vertical_norm_half {σ : ℝ} (hσ : (1:ℝ)/2≤σ) (y : ℝ) :
    ‖rieszKernel ((σ:ℂ)+I*(y:ℂ))‖≤4/(1+y^2) := by
  let z := (σ:ℂ)+I*(y:ℂ)
  have hzR : z.re=σ := by simp [z,mul_re]
  have hzI : z.im=y := by simp [z,mul_im]
  have hs : (1:ℝ)/4≤σ^2 := by nlinarith
  have hzn : ‖z‖^2=σ^2+y^2 := by rw [Complex.sq_norm,normSq_apply,hzR,hzI]; ring
  have hzn' : ‖z+1‖^2=(σ+1)^2+y^2 := by
    rw [Complex.sq_norm,normSq_apply,add_re,add_im,hzR,hzI,one_re,one_im]; ring
  have he : ‖z‖≤‖z+1‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hzn,hzn']
    nlinarith
  have hn : (1+y^2)/4≤‖z‖*‖z+1‖ := calc
    _ ≤ ‖z‖^2 := by rw [hzn]; nlinarith [sq_nonneg y]
    _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
  have hy : 0<1+y^2 := by positivity
  change ‖rieszKernel z‖≤_
  rw [rieszKernel,one_div,norm_inv,norm_mul]
  have hy4 : 0<(1+y^2)/4 := div_pos hy (by norm_num)
  refine (show (‖z‖*‖z+1‖)⁻¹≤((1+y^2)/4)⁻¹ by
    simpa only [one_div] using one_div_le_one_div_of_le hy4 hn).trans_eq ?_
  field_simp

end RootTwoDot.HinzRieszPerronKernel

end

section
namespace RootTwoDot.HinzPerronRectangle
open Complex Set MeasureTheory HinzRieszPerronKernel
open scoped Interval

noncomputable def vertical (f : ℂ→ℂ) (b T : ℝ) : ℂ :=
  ∫ y in -T..T,f ((b:ℂ)+(y:ℂ)*I)

noncomputable def horizontal (f : ℂ→ℂ) (b c T : ℝ) : ℂ :=
  ∫ x in b..c,f ((x:ℂ)+(T:ℂ)*I)

def box (b c T : ℝ) : Set ℂ := {z : ℂ | z.re∈Icc b c ∧ z.im∈Icc (-T) T}

noncomputable def kernelMass : ℝ := ∫ y : ℝ,(1+y^2)⁻¹

theorem kernelMass_nonneg : 0≤kernelMass := integral_nonneg (fun y=>by positivity)

theorem rectangle_identity {f : ℂ→ℂ} {b c T : ℝ} (hbc : b≤c) (hT : 0≤T)
    (hf : DifferentiableOn ℂ f (box b c T)) :
    I*vertical f c T = I*vertical f b T + horizontal f b c T-horizontal f b c (-T) := by
  let z := (b:ℂ)+((-T:ℝ):ℂ)*I
  let w := (c:ℂ)+(T:ℂ)*I
  have hz : z.re=b ∧ z.im= -T := by simp [z,mul_re,mul_im]
  have hw : w.re=c ∧ w.im=T := by simp [w,mul_re,mul_im]
  have hb : [[z.re,w.re]] ×ℂ [[z.im,w.im]]=box b c T := by
    rw [hz.1,hz.2,hw.1,hw.2,uIcc_of_le hbc,uIcc_of_le (by linarith : -T≤T)]
    rfl
  have e := integral_boundary_rect_eq_zero_of_differentiableOn f z w (hb.symm ▸ hf)
  rw [hz.1,hz.2,hw.1,hw.2] at e
  simp only [smul_eq_mul] at e
  change horizontal f b c (-T)-horizontal f b c T +
    I*vertical f c T-I*vertical f b T=0 at e
  linear_combination e

noncomputable def weighted (X : ℝ) (G : ℂ→ℂ) (z : ℂ) : ℂ :=
  (X:ℂ)^z * rieszKernel z * G z

theorem weighted_norm {X σ M : ℝ} (hX : 0<X) (hσ : (1/2:ℝ)≤σ) {G : ℂ→ℂ} {y : ℝ}
    (hG : ‖G ((σ:ℂ)+I*(y:ℂ))‖≤M) :
    ‖weighted X G ((σ:ℂ)+I*(y:ℂ))‖≤4*M*X^σ*(1+y^2)⁻¹ := by
  unfold weighted
  rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hX]
  simp only [add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
  calc
    _ ≤ X^σ*(4/(1+y^2))*M :=
      mul_le_mul (mul_le_mul_of_nonneg_left (rieszKernel_vertical_norm_half hσ y) (by positivity))
        hG (norm_nonneg _) (by positivity)
    _ = _ := by ring



theorem shift_riesz_rectangle {G : ℂ→ℂ} {X b c T M : ℝ}
    (hX : 1≤X) (hb : (1/2:ℝ)≤b) (hbc : b≤c) (hT : 0≤T) (hM : 0≤M)
    (hf : DifferentiableOn ℂ (weighted X G) (box b c T))
    (hG : ∀ z∈box b c T,‖G z‖≤M) :
    ‖vertical (weighted X G) c T‖ ≤
      4*M*X^b*kernelMass+8*M*X^c*(c-b)/(1+T^2) := by
  let f := weighted X G
  have hT2 : -T≤T := by linarith
  have hfun (u v : ℝ) (hu : u∈Icc b c) (hv : v∈Icc (-T) T) :
      ‖f ((u:ℂ)+(v:ℂ)*I)‖≤4*M*X^u*(1+v^2)⁻¹ := by
    have hm : (u:ℂ)+(v:ℂ)*I ∈ box b c T := by simpa [box,mul_re,mul_im] using And.intro hu hv
    simpa [mul_comm I] using weighted_norm (zero_lt_one.trans_le hX) (hb.trans hu.1)
      (G:=G) (y:=v) (by simpa [mul_comm I] using hG _ hm)
  have hcv : ContinuousOn (fun v : ℝ => f ((b:ℂ)+(v:ℂ)*I)) (Icc (-T) T) := by
    apply hf.continuousOn.comp ((continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn)
    intro v hv
    simpa [box,mul_re,mul_im] using And.intro (show b∈Icc b c from ⟨le_rfl,hbc⟩) hv
  have hK := integrable_inv_one_add_sq
  have hLi : IntervalIntegrable (fun v : ℝ => ‖f ((b:ℂ)+(v:ℂ)*I)‖) volume (-T) T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT2).mpr hcv.norm.integrableOn_Icc
  have hL : ‖vertical f b T‖≤4*M*X^b*kernelMass := by
    unfold vertical
    refine (intervalIntegral.norm_integral_le_integral_norm hT2).trans ?_
    have hh := intervalIntegral.integral_mono_on hT2 hLi
      (hK.intervalIntegrable.const_mul (4*M*X^b))
      (fun v hv=>hfun b v ⟨le_rfl,hbc⟩ hv)
    rw [intervalIntegral.integral_const_mul] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold kernelMass
    rw [intervalIntegral.integral_of_le hT2]
    exact setIntegral_le_integral hK (ae_of_all _ (fun y=>by positivity))
  have hH (v : ℝ) (hv : v∈Icc (-T) T) :
      ‖horizontal f b c v‖≤(4*M*X^c*(1+v^2)⁻¹)*(c-b) := by
    unfold horizontal
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (C:=4*M*X^c*(1+v^2)⁻¹) (a:=b) (b:=c)
      (f:=fun u : ℝ=>f ((u:ℂ)+(v:ℂ)*I)) (by
      intro u hu
      rw [uIoc_of_le hbc] at hu
      refine (hfun u v ⟨hu.1.le,hu.2⟩ hv).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hu.2) (by positivity)) (by positivity)))
    simpa [abs_of_nonneg (sub_nonneg.mpr hbc)] using h
  have he := rectangle_identity hbc hT hf
  have he' : vertical f c T = vertical f b T + (I⁻¹)*(horizontal f b c T-horizontal f b c (-T)) := by
    apply (mul_right_inj' I_ne_zero).mp
    rw [he,mul_add,←mul_assoc,mul_inv_cancel₀ I_ne_zero,one_mul]
    ring
  change ‖vertical f c T‖≤_
  rw [he']
  refine (norm_add_le _ _).trans (add_le_add hL ?_)
  rw [norm_mul,norm_inv,norm_I,inv_one,one_mul]
  refine (norm_sub_le _ _).trans (add_le_add (hH T ⟨hT2,le_rfl⟩) (hH (-T) ⟨le_rfl,hT2⟩)) |>.trans_eq ?_
  rw [neg_sq]
  ring

end RootTwoDot.HinzPerronRectangle

end

section
namespace RootTwoDot.HinzRieszPerronSeries
open Complex Set Filter MeasureTheory HinzRieszPerronKernel
open scoped Classical Topology

noncomputable def atom (a : ℕ→ℂ) (σ X : ℝ) (n : ℕ) (y : ℝ) : ℂ :=
  let s := (σ:ℂ)+(y:ℂ)*I
  (X:ℂ)^s*rieszKernel s*LSeries.term a s n

theorem atom_norm_le {σ X : ℝ} (hσ : 1≤σ) (hX : 0<X) (a : ℕ→ℂ) (n : ℕ) (y : ℝ) :
    ‖atom a σ X n y‖≤X^σ*‖LSeries.term a (σ:ℂ) n‖*(1+y^2)⁻¹ := by
  let s := (σ:ℂ)+(y:ℂ)*I
  have hSR : s.re=σ := by simp [s,mul_re]
  have hT : ‖LSeries.term a s n‖=‖LSeries.term a (σ:ℂ) n‖ := by
    rw [LSeries.norm_term_eq,LSeries.norm_term_eq,hSR,ofReal_re]
  change ‖(X:ℂ)^s*rieszKernel s*LSeries.term a s n‖≤_
  rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hX,hSR,hT]
  have hk : ‖rieszKernel s‖≤(1+y^2)⁻¹ := by simpa [s,mul_comm I] using rieszKernel_vertical_norm hσ y
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hX.le σ))
    (norm_nonneg (LSeries.term a (σ:ℂ) n))
  exact hh.trans_eq (by ring)

theorem atom_integrable {σ X : ℝ} (hσ : 1≤σ) (hX : 0<X) (a : ℕ→ℂ) (n : ℕ) :
    Integrable (atom a σ X n) := by
  have hm : Measurable (atom a σ X n) := by
    unfold atom LSeries.term rieszKernel
    split_ifs with h
    · simp
    · fun_prop
  exact ((integrable_inv_one_add_sq).const_mul (X^σ*‖LSeries.term a (σ:ℂ) n‖)).mono'
    hm.aestronglyMeasurable (ae_of_all _ (atom_norm_le hσ hX a n))

theorem atom_abs_integral_sum {σ X : ℝ} (hσ : 1≤σ) (hX : 0<X) {a : ℕ→ℂ}
    (ha : LSeriesSummable a (σ:ℂ)) : Summable (fun n => ∫ y,‖atom a σ X n y‖) := by
  have hs : Summable (fun n=>‖LSeries.term a (σ:ℂ) n‖) := summable_norm_iff.mpr ha
  apply Summable.of_nonneg_of_le (fun n=>integral_nonneg (fun _=>norm_nonneg _)) ?_
    (hs.mul_left (X^σ*(∫ y : ℝ,(1+y^2)⁻¹)))
  intro n
  have hh := integral_mono (atom_integrable hσ hX a n).norm
    ((integrable_inv_one_add_sq).const_mul (X^σ*‖LSeries.term a (σ:ℂ) n‖))
    (atom_norm_le hσ hX a n)
  rw [integral_const_mul] at hh
  exact hh.trans_eq (by ring)

theorem cpow_mul_norm_shift {X : ℝ} (hX : 0<X) (n : ℕ) (s : ℂ) :
    (X:ℂ)^s*(n:ℂ)^(-s)=((n:ℝ)/X:ℝ)^(-s:ℂ) := by
  rw [Complex.ofReal_div,div_cpow_ofReal_nonneg (Nat.cast_nonneg n) hX.le,ofReal_natCast,cpow_neg (X:ℂ)]
  have hnz : (X:ℂ)^s≠0 := cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hX.ne'))
  field_simp



theorem riesz_perron_series {σ X : ℝ} (hσ : 1≤σ) (hX : 0<X) {a : ℕ→ℂ}
    (ha : LSeriesSummable a (σ:ℂ)) (ha0 : a 0=0) :
    (1/(2*Real.pi):ℝ) • (∫ y : ℝ,HinzPerronRectangle.weighted X (LSeries a) ((σ:ℂ)+(y:ℂ)*I)) =
        ∑' n : ℕ,a n*rieszCut ((n:ℝ)/X) := by
  have hInt n := atom_integrable hσ hX a n
  have hsum := atom_abs_integral_sum hσ hX ha
  have hF : (∫ y : ℝ,HinzPerronRectangle.weighted X (LSeries a) ((σ:ℂ)+(y:ℂ)*I)) =
      ∑' n : ℕ,∫ y : ℝ,atom a σ X n y := by
    calc
      _ = ∫ y : ℝ,∑' n : ℕ,atom a σ X n y := by
        apply integral_congr_ae
        exact ae_of_all _ (fun y=>by
          let s := (σ:ℂ)+(y:ℂ)*I
          change (X:ℂ)^s*rieszKernel s*(∑' n, LSeries.term a s n) =
            ∑' n,(X:ℂ)^s*rieszKernel s*LSeries.term a s n
          rw [tsum_mul_left])
      _ = _ := (integral_tsum_of_summable_integral_norm hInt hsum).symm
  rw [hF,←tsum_const_smul'']
  apply tsum_congr
  intro n
  by_cases hn : n=0
  · subst n
    simp [atom,ha0]
  have hn₀ : (0:ℝ)<n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have he : (∫ y : ℝ,atom a σ X n y) =
      a n * ∫ y : ℝ,(((n:ℝ)/X:ℝ):ℂ)^(-((σ:ℂ)+(y:ℂ)*I))*rieszKernel ((σ:ℂ)+(y:ℂ)*I) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun y=>by
      let s := (σ:ℂ)+(y:ℂ)*I
      change (X:ℂ)^s*rieszKernel s*LSeries.term a s n=
        a n*((((n:ℝ)/X:ℝ):ℂ)^(-s)*rieszKernel s)
      rw [LSeries.term_def₀ ha0,←cpow_mul_norm_shift hX]
      ring)
  rw [he,←mul_smul_comm]
  have hi := riesz_inverse hσ (div_pos hn₀ hX)
  unfold mellinInv at hi
  simp only [smul_eq_mul] at hi
  rw [hi]

end RootTwoDot.HinzRieszPerronSeries

end
