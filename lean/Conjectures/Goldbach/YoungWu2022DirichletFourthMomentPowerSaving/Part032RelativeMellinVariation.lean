import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part022SignedRayDecay
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part027SameVariableBoxes
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part025OppositeIntervalTransform
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part029FkmDivisorTail
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part003SwitchedDivisorRectangle
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay

-- RelativeMellinVariation
section
open Real Finset Complex
namespace YoungWu

theorem hurwitz_power_window_relative_variation {H B : ℕ} (hp : 0<H) (hb : H≤B) {R : ℝ} (bl : (B:ℝ) ≤ R*H)
    {s : ℂ} (sr : s.re<0) :
    hurwitzWindowVariation H B (fun n=>(n:ℂ)^s)≤(1+R*‖s‖)*(H:ℝ)^s.re := by
  have sn : s≠0 := fun z => by simp [z] at sr
  have hr := Nat.cast_pos (α:=ℝ).mpr hp
  have pn : 0<(B:ℝ) := Nat.cast_pos.mpr (hp.trans_le hb)
  have endb : ‖(B:ℂ)^s‖≤(H:ℝ)^s.re := by
    rw [show (B:ℂ)=((B:ℝ):ℂ) by simp,Complex.norm_cpow_eq_rpow_re_of_pos pn]
    exact rpow_le_rpow_of_nonpos hr (Nat.cast_le.mpr hb) sr.le
  have step (i : ℕ) (hi : i∈Ioc H (B-1)) : ‖((i+1:ℕ):ℂ)^s-(i:ℂ)^s‖≤‖s‖*(H:ℝ)^(s.re-1) := by
    have ih: H ≤ i := (mem_Ioc.mp hi).1.le
    let f (x : ℝ):=(x:ℂ)^s
    have h:=norm_image_sub_le_of_norm_deriv_le_segment' (f:=f) (a:=(i:ℝ)) (b:=(i:ℝ)+1)
      (f':=fun x:ℝ=>s*(x:ℂ)^(s-1)) (fun x hx=>(hasDerivAt_ofReal_cpow_const
        (hr.trans_le ((Nat.cast_le.mpr ih).trans hx.1)).ne' sn).hasDerivWithinAt)
      (C:=‖s‖*(H:ℝ)^(s.re-1)) (fun x hx=>?_ ) ((i:ℝ)+1) ⟨by linarith,le_rfl⟩
    · dsimp only [f] at h
      simpa using h
    · have hx': (H:ℝ)≤x := (Nat.cast_le.mpr ih).trans hx.1
      rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (hr.trans_le hx'),sub_re,one_re]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hr hx' (by linarith)) (norm_nonneg s)
  have card : ((Ioc H (B-1)).card:ℝ)≤R*(H:ℝ) := by
    rw [Nat.card_Ioc];exact (Nat.cast_le.mpr (show B-1-H ≤ B by omega)).trans bl
  have mass := (sum_le_sum step).trans_eq (by simp only [sum_const,nsmul_eq_mul] : _=((Ioc H (B-1)).card:ℝ)*(‖s‖*(H:ℝ)^(s.re-1)))
  have powe : (H:ℝ)^(s.re-1)*(H:ℝ)=(H:ℝ)^s.re := by
    rw [←rpow_add_one hr.ne'];congr 1;ring
  unfold hurwitzWindowVariation
  calc
    _ ≤ (H:ℝ)^s.re+R*(H:ℝ)*(‖s‖*(H:ℝ)^(s.re-1)) := add_le_add endb (mass.trans (mul_le_mul_of_nonneg_right card (by positivity)))
    _ = _ := by linear_combination R*‖s‖*powe

theorem hurwitz_relative_monomial_variation {H B : ℕ} (hp : 0<H) (hb : H ≤ B)
    {R : ℝ} (r1 : 1 ≤ R) (cap : (B:ℝ) ≤ R*H) (x : ℝ) :
    hurwitzWindowVariation H B (fun n=>hurwitzAreaMonomial n (vertical 1 x)) ≤
     (4*R)*(1+|x|)*(H:ℝ)^(-(3/2:ℝ)) := by
  let s:=hurwitzFkmExponent x
  have sr:=hurwitz_fkm_exponent_re x
  have use_:=hurwitz_power_window_relative_variation hp hb cap (s:=s) (by rw [sr];norm_num)
  rw [sr] at use_
  have id : hurwitzWindowVariation H B (fun n=>hurwitzAreaMonomial n (vertical 1 x))=
      hurwitzWindowVariation H B (fun n=>(n:ℂ)^s) := by
    unfold hurwitzWindowVariation
    dsimp only
    rw [hurwitz_fkm_monomial_power (hp.trans_le hb)]
    congr 1;apply sum_congr rfl;intro i hi
    rw [hurwitz_fkm_monomial_power (Nat.zero_lt_succ i),hurwitz_fkm_monomial_power (hp.trans (mem_Ioc.mp hi).1)]
  rw [id];apply use_.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h:=norm_sub_le (-vertical 1 x) (1/2:ℂ)
  have v:=Complex.norm_le_abs_re_add_abs_im (vertical 1 x)
  rw [vertical_re,vertical_im,abs_one] at v
  change ‖s‖ ≤ _ at h
  rw [norm_neg,norm_div,norm_one,Complex.norm_ofNat] at h
  have h' : ‖s‖ ≤ 2+|x| := by linarith only [h,v]
  have r0:=zero_le_one.trans r1
  nlinarith only [mul_le_mul_of_nonneg_left h' r0,r1,mul_nonneg r0 (abs_nonneg x)]

end YoungWu
end

-- QuadraticMellinIntegrator
section
open Finset MeasureTheory Complex
open scoped ComplexConjugate Classical
namespace YoungWu
open private on_line from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation
open private kernel_gaussian from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation

theorem hurwitz_quadratic_mellin_integrator : ∃ C : ℝ,0≤C ∧ ∀ {p : ℕ},0<p →
    ∀ {ι : Type} (T : Finset ι) (n m : ι→ℕ) (c : ι→ℂ) (s t : Bool) {B : ℝ},0≤B →
    (∀ i∈T,0<n i ∧ 0 < m i) →
    (∀ x y : ℝ,‖∑ i∈T,c i*(hurwitzAreaMonomial (n i) (vertical 1 x)*conj (hurwitzAreaMonomial (m i) (vertical 1 y)))‖
      ≤B*(1+|x|)^2*(1+|y|)^2) →
    ‖∑ i∈T,c i*(hurwitzMellinAreaWeight p s (n i)*conj (hurwitzMellinAreaWeight p t (m i)))‖≤C*p^2*B := by
  obtain ⟨D,dp,dk⟩:=kernel_gaussian
  let G (x : ℝ):=Real.exp (-x^2)*(1+|x|)^2
  have I : Integrable G := by
    have g : Integrable (fun x:ℝ=>Real.exp (-x^2)) := by simpa using integrable_exp_neg_mul_sq (b:=1) zero_lt_one
    have z : Integrable (fun x:ℝ=>|x| *Real.exp (-x^2)) := by
      simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),neg_mul,one_mul] using (integrable_mul_exp_neg_mul_sq (b:=1) zero_lt_one).norm
    have sq : Integrable (fun x:ℝ=>x^2*Real.exp (-x^2)) := by
      have h:=integrable_rpow_mul_exp_neg_mul_sq (b:=1) (s:=2) zero_lt_one (by norm_num)
      simpa only [neg_one_mul,Real.rpow_two] using h
    apply ((g.add (z.const_mul 2)).add sq).congr
    exact .of_forall fun x => by dsimp only [G,Pi.add_apply];ring_nf;rw [sq_abs];ring
  let J:=∫ x:ℝ,G x
  have Gp (x : ℝ):0≤G x := by dsimp [G];positivity
  have jp : 0≤J := integral_nonneg Gp
  refine ⟨D^2*J^2,by positivity,fun {p} pp {ι} T n m c s t {B} bp pos bound=>?_⟩
  let W (s : Bool) (n : ℕ) (x : ℝ):=hurwitzSignedMellinKernel p s x*hurwitzAreaMonomial n (vertical 1 x)
  let F (x y : ℝ):=∑ i∈T,(c i*W s (n i) x)*conj (W t (m i) y)
  have int1 (x : ℝ) : (∫ y:ℝ,F x y)=∑ i∈T,W s (n i) x*(c i*conj (hurwitzMellinAreaWeight p t (m i))) := by
    dsimp only [F];rw [integral_finsetSum T]
    · apply sum_congr rfl;intro i hi
      rw [integral_const_mul,integral_conj,(on_line pp (pos i hi).2 t).2];ring
    · intro i hi
      exact ((@RCLike.conjLIE ℂ _).integrable_comp_iff.mpr (on_line pp (pos i hi).2 t).1).const_mul _
  have eq : (∫ x:ℝ,∫ y:ℝ,F x y)=∑ i∈T,c i*(hurwitzMellinAreaWeight p s (n i)*conj (hurwitzMellinAreaWeight p t (m i))) := by
    simp_rw [int1];rw [integral_finsetSum T (fun i hi=>((on_line pp (pos i hi).1 s).1.mul_const _))]
    apply sum_congr rfl;intro i hi
    rw [integral_mul_const,(on_line pp (pos i hi).1 s).2];ring
  let L:=D^2*p^2*B
  have L0 : 0≤L := by dsimp [L];positivity
  have point (x y : ℝ) : ‖F x y‖≤(L*G x)*G y := by
    have e : F x y=hurwitzSignedMellinKernel p s x*conj (hurwitzSignedMellinKernel p t y)*
        ∑ i∈T,c i*(hurwitzAreaMonomial (n i) (vertical 1 x)*conj (hurwitzAreaMonomial (m i) (vertical 1 y))) := by
      rw [mul_sum];apply sum_congr rfl;intro i _;dsimp only [W];rw [map_mul];ring
    rw [e,norm_mul,norm_mul,RCLike.norm_conj]
    apply (mul_le_mul (mul_le_mul (dk pp s x) (dk pp t y) (norm_nonneg _) (by positivity))
      (bound x y) (norm_nonneg _) (by positivity)).trans_eq
    dsimp only [G,L];ring
  have inner (x : ℝ) : ‖∫ y:ℝ,F x y‖≤(L*J)*G x := by
    have q:=norm_integral_le_of_norm_le (I.const_mul (L*G x)) (.of_forall (point x))
    rw [integral_const_mul] at q;apply q.trans_eq;dsimp only [J];ring
  rw [←eq]
  have q:=norm_integral_le_of_norm_le (I.const_mul (L*J)) (.of_forall inner)
  rw [integral_const_mul] at q;apply q.trans_eq;dsimp only [L,J];ring

end YoungWu
end

-- FourMellinTransfer
section
open Finset Real
open scoped ComplexConjugate
namespace YoungWu

theorem hurwitz_four_mellin_transfer : ∃ C : ℝ,0 ≤ C ∧ ∀{p a A b B h H j J : ℕ},
    0<p → 0<a → 0<b → 0<h → 0<j → a ≤ A → b ≤ B → h ≤ H → j ≤ J →
    ∀{R D : ℝ},1 ≤ R → 0 ≤ D → (A:ℝ) ≤ R*a → (B:ℝ) ≤ R*b → (H:ℝ) ≤ R*h → (J:ℝ) ≤ R*j →
    ∀ (c : ℕ→ℕ→ℕ→ℕ→ℂ),
    (∀k∈Ioc a A,∀l∈Ioc b B,∀u∈Ioc h H,∀v∈Ioc j J,
      ‖∑k'∈Ioc a k,∑l'∈Ioc b l,∑u'∈Ioc h u,∑v'∈Ioc j v,c k' l' u' v'‖ ≤ D) →
    ∀ (s t : Bool),
    ‖∑k∈Ioc a A,∑l∈Ioc b B,∑u∈Ioc h H,∑v∈Ioc j J,
      c k l u v*(hurwitzMellinAreaWeight p s (u*k)*conj (hurwitzMellinAreaWeight p t (v*l)))‖ ≤
    C*(p:ℝ)^2*D*(4*R)^4*((a:ℝ)*b*h*j)^(-(3/2:ℝ)) := by
  obtain ⟨C,c0,integral⟩ := hurwitz_quadratic_mellin_integrator
  refine ⟨C,c0,?_⟩
  intro p a A b B h H j J pp ap bp hp jp aA bB hH jJ R D r1 d0 aR bR hR jR c bound s t
  let S := (Ioc a A×ˢIoc b B)×ˢ(Ioc h H×ˢIoc j J)
  let n (i : (ℕ×ℕ)×(ℕ×ℕ)) := i.2.1*i.1.1
  let m (i : (ℕ×ℕ)×(ℕ×ℕ)) := i.2.2*i.1.2
  let w (i : (ℕ×ℕ)×(ℕ×ℕ)) := c i.1.1 i.1.2 i.2.1 i.2.2
  let P := D*(4*R)^4*((a:ℝ)*b*h*j)^(-(3/2:ℝ))
  have p0 : 0 ≤ P := by dsimp [P];positivity
  have pos (i : _) (mem : i∈S) : 0 < n i ∧ 0 < m i := by
    obtain ⟨q,r⟩ := mem_product.mp mem
    obtain ⟨k,l⟩ := mem_product.mp q;obtain ⟨u,v⟩ := mem_product.mp r
    exact ⟨Nat.mul_pos (hp.trans (mem_Ioc.mp u).1) (ap.trans (mem_Ioc.mp k).1),
      Nat.mul_pos (jp.trans (mem_Ioc.mp v).1) (bp.trans (mem_Ioc.mp l).1)⟩
  have run (x y : ℝ) :
      ‖∑ i∈S,w i*(hurwitzAreaMonomial (n i) (vertical 1 x)*conj (hurwitzAreaMonomial (m i) (vertical 1 y)))‖ ≤
        P*(1+|x|)^2*(1+|y|)^2 := by
    let f (k : ℕ) := hurwitzAreaMonomial k (vertical 1 x)
    let g (l : ℕ) := conj (hurwitzAreaMonomial l (vertical 1 y))
    have abel := hurwitz_four_axis_abel a A b B h H j J f g f g c d0 bound
    have id : (∑ i∈S,w i*(hurwitzAreaMonomial (n i) (vertical 1 x)*conj (hurwitzAreaMonomial (m i) (vertical 1 y))))=
      ∑k∈Ioc a A,∑l∈Ioc b B,∑u∈Ioc h H,∑v∈Ioc j J,(f k*g l)*(f u*g v)*c k l u v := by
      dsimp only [S];simp_rw [sum_product]
      apply sum_congr rfl;intro k hk;apply sum_congr rfl;intro l hl
      apply sum_congr rfl;intro u hu;apply sum_congr rfl;intro v hv
      dsimp only [n,m,w,f,g]
      rw [hurwitz_fkm_monomial_mul (hp.trans (mem_Ioc.mp hu).1) (ap.trans (mem_Ioc.mp hk).1),
        hurwitz_fkm_monomial_mul (jp.trans (mem_Ioc.mp hv).1) (bp.trans (mem_Ioc.mp hl).1),map_mul];ring
    have z₁ := hurwitz_relative_monomial_variation ap aA r1 aR x
    have z₂ := hurwitz_relative_monomial_variation bp bB r1 bR y
    have z₃ := hurwitz_relative_monomial_variation hp hH r1 hR x
    have z₄ := hurwitz_relative_monomial_variation jp jJ r1 jR y
    have q₂ : hurwitzWindowVariation b B g ≤ _ := (hurwitz_window_variation_conj b B _).le.trans z₂
    have q₄ : hurwitzWindowVariation j J g ≤ _ := (hurwitz_window_variation_conj j J _).le.trans z₄
    rw [id];apply abel.trans
    have d1 := mul_le_mul_of_nonneg_left z₁ d0
    have d2 := mul_le_mul d1 q₂ (hurwitz_window_variation_nonneg ..) (mul_nonneg d0 ((hurwitz_window_variation_nonneg ..).trans z₁))
    have d3 := mul_le_mul d2 z₃ (hurwitz_window_variation_nonneg ..) ((mul_nonneg (mul_nonneg d0 (hurwitz_window_variation_nonneg ..)) (hurwitz_window_variation_nonneg ..)).trans d2)
    have d4 := mul_le_mul d3 q₄ (hurwitz_window_variation_nonneg ..) ((mul_nonneg (mul_nonneg (mul_nonneg d0 (hurwitz_window_variation_nonneg ..)) (hurwitz_window_variation_nonneg ..)) (hurwitz_window_variation_nonneg ..)).trans d3)
    apply d4.trans_eq
    dsimp only [P];rw [mul_rpow (by positivity) (Nat.cast_nonneg j),
      mul_rpow (by positivity) (Nat.cast_nonneg h),mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)];ring
  have out := integral pp S n m w s t p0 pos run
  dsimp only [S,n,m,w] at out;simp_rw [sum_product] at out
  exact out.trans_eq (by dsimp only [P];ring)

end YoungWu
end

-- TwoAxisRiemann
section
open Finset MeasureTheory
open scoped Interval
namespace YoungWu
open private mean_integrable from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem hurwitz_short_riemann_rectangle (K L : ℕ) (kp : 0<K) (lp : 0<L) (f : ℝ→ℝ→E) {D : ℝ} (d0 : 0 ≤ D)
    (lip : ∀x∈Set.Icc (1:ℝ) 2,∀y∈Set.Icc (1:ℝ) 2,∀u∈Set.Icc (1:ℝ) 2,∀v∈Set.Icc (1:ℝ) 2,
      ‖f x y-f u v‖ ≤ D*(|x-u|+|y-v|)) :
    ‖((K:ℝ)*L)⁻¹ • (∑ k∈Ioc K (2*K),∑ l∈Ioc L (2*L),f ((k:ℝ)/K) ((l:ℝ)/L))-
      (∫x in (1:ℝ)..2,∫y in (1:ℝ)..2,f x y)‖ ≤ D/L+D/K := by
  let S := Ioc K (2*K)
  let T := Ioc L (2*L)
  let z := (L:ℝ)⁻¹
  let q := (K:ℝ)⁻¹
  let g (x : ℝ) := ∫y in (1:ℝ)..2,f x y
  let F (x : ℝ) := z • (∑ l∈T,f x ((l:ℝ)/L))
  have kr := Nat.cast_pos (α:=ℝ).mpr kp
  have inner {x : ℝ} (hx : x∈Set.Icc (1:ℝ) 2) (y : ℝ) (hy : y∈Set.Icc (1:ℝ) 2) (v : ℝ) (hv : v∈Set.Icc (1:ℝ) 2) :
      ‖f x y-f x v‖ ≤ D*|y-v| := by simpa only [sub_self,abs_zero,zero_add] using lip x hx y hy x hx v hv
  have gdist (x : ℝ) (hx : x∈Set.Icc (1:ℝ) 2) (u : ℝ) (hu : u∈Set.Icc (1:ℝ) 2) :
      ‖g x-g u‖ ≤ D*|x-u| := by
    dsimp only [g]
    rw [←intervalIntegral.integral_sub (mean_integrable _ d0 (inner hx)) (mean_integrable _ d0 (inner hu))]
    have e := intervalIntegral.norm_integral_le_of_norm_le_const (C:=D*|x-u|)
      (a:=1) (b:=2) (f:=fun y=>f x y-f u y) (fun y hy=>by
        rw [Set.uIoc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hy
        have m := Set.Ioc_subset_Icc_self hy
        simpa only [sub_self,abs_zero,add_zero] using lip x hx y m u hu y m)
    simpa only [show |(2:ℝ)-1|=1 by norm_num,mul_one] using e
  have gl := hurwitz_short_riemann_interval K kp g d0 gdist
  have loc (k : ℕ) (hk : k∈S) : ‖F ((k:ℝ)/K)-g ((k:ℝ)/K)‖ ≤ D/L := by
    have m := mem_Ioc.mp hk
    have h : (k:ℝ)/K∈Set.Icc (1:ℝ) 2 := ⟨(one_le_div kr).mpr (Nat.cast_le.mpr m.1.le),
      (div_le_iff₀ kr).mpr (by exact_mod_cast m.2)⟩
    exact hurwitz_short_riemann_interval L lp _ d0 (inner h)
  have comp : ‖q • (∑ k∈S,F ((k:ℝ)/K))-q • (∑ k∈S,g ((k:ℝ)/K))‖ ≤ D/L := by
    rw [←smul_sub,←sum_sub_distrib,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr kr.le)]
    apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum loc)) (inv_nonneg.mpr kr.le)).trans_eq
    dsimp only [S,q];rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*K-K=K by omega];field_simp
  have identity : ((K:ℝ)*L)⁻¹ • (∑ k∈S,∑ l∈T,f ((k:ℝ)/K) ((l:ℝ)/L))=q • (∑ k∈S,F ((k:ℝ)/K)) := by
    dsimp only [F,q,z];rw [←smul_sum,smul_smul,mul_inv_rev,mul_comm (L:ℝ)⁻¹]
  rw [identity]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (q • (∑ k∈S,g ((k:ℝ)/K))) _).trans (add_le_add comp gl)

end YoungWu
end

-- PrefixRiemann
section
open Finset MeasureTheory
open scoped Interval
namespace YoungWu
open private mean_integrable from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem hurwitz_short_prefix_riemann_interval (K U : ℕ) (kp : 0<K) (ku : K≤U) (uk : U≤2*K) (f : ℝ→E) {D : ℝ} (d0 : 0 ≤ D)
    (lip : ∀x∈Set.Icc (1:ℝ) 2,∀y∈Set.Icc (1:ℝ) 2,‖f x-f y‖ ≤ D*|x-y|) :
    ‖((K:ℝ)⁻¹) • (∑ k∈Ioc K U,f ((k:ℝ)/K))-(∫x in (1:ℝ)..((U:ℝ)/K),f x)‖ ≤ D/K := by
  let t (i : ℕ) : ℝ := (i:ℝ)/K
  let q := (K:ℝ)⁻¹
  have kr := Nat.cast_pos (α:=ℝ).mpr kp
  have q0 : 0 ≤ q := (inv_pos.mpr kr).le
  have tk : t K=1 := div_self kr.ne'
  have t2 : t (2*K)=2 := by dsimp only [t];push_cast;field_simp
  have dist (i : ℕ) : t (i+1)-t i=q := by dsimp only [t,q];push_cast;ring
  have mon : Monotone t := fun _ _ e=>div_le_div_of_nonneg_right (Nat.cast_le.mpr e) kr.le
  have A := mean_integrable f d0 lip
  have interval {i : ℕ} (mi : i∈Ico K U) :
      IntervalIntegrable f volume (t i) (t (i+1)) := by
    apply A.mono_set
    rw [Set.uIcc_of_le (mon (Nat.le_succ _)),Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
    exact Set.Icc_subset_Icc (tk ▸ mon (mem_Ico.mp mi).1) (t2 ▸ mon (show i+1≤2*K by have := (mem_Ico.mp mi).2;omega))
  have term {i : ℕ} (mi : i∈Ico K U) :
      ‖q • f (t (i+1))-(∫x in t i..t (i+1),f x)‖ ≤ D*q*q := by
    have order := mon (Nat.le_succ i)
    have right : t (i+1)∈Set.Icc (1:ℝ) 2 := ⟨tk ▸ mon (by have := (mem_Ico.mp mi).1;omega),t2 ▸ mon (show i+1≤2*K by have := (mem_Ico.mp mi).2;omega)⟩
    have eq := intervalIntegral.integral_const (a:=t i) (b:=t (i+1)) (f (t (i+1)))
    rw [dist] at eq
    rw [←eq,←intervalIntegral.integral_sub intervalIntegrable_const (interval mi)]
    have g := intervalIntegral.norm_integral_le_of_norm_le_const (C:=D*q)
      (a:=t i) (b:=t (i+1)) (f:=fun x=>f (t (i+1))-f x) (fun x hx=>by
        rw [Set.uIoc_of_le order] at hx
        have sub : x∈Set.Icc (1:ℝ) 2 := ⟨(tk ▸ mon (mem_Ico.mp mi).1).trans hx.1.le,hx.2.trans right.2⟩
        apply (lip _ right x sub).trans (mul_le_mul_of_nonneg_left _ d0)
        rw [abs_of_nonneg (sub_nonneg.mpr hx.2),←dist i];linarith only [hx.1])
    simpa only [dist,abs_of_nonneg q0] using g
  have split := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a:=t) ku (fun _ m=>interval (mem_Ico.mpr m))
  rw [tk] at split
  have reindex : (∑ k∈Ioc K U,f (t k))=∑ i∈Ico K U,f (t (i+1)) := by
    symm;apply sum_bij (fun i _=>i+1)
    · intro i m;obtain ⟨a,b⟩ := mem_Ico.mp m;exact mem_Ioc.mpr ⟨by omega,by omega⟩
    · intro i _ j _ e;omega
    · intro k m;obtain ⟨a,b⟩ := mem_Ioc.mp m;exact ⟨k-1,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro i _;rfl
  change ‖q • (∑ k∈Ioc K U,f (t k))-_‖ ≤ _
  rw [reindex,←split,smul_sum,←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (fun i mi=>term mi)).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  have n : ((U-K:ℕ):ℝ)≤K:=by exact_mod_cast (by omega : U-K≤K)
  apply (mul_le_mul_of_nonneg_right n (mul_nonneg (mul_nonneg d0 q0) q0)).trans_eq
  dsimp only [q];field_simp

theorem hurwitz_short_prefix_riemann_rectangle (K L U V : ℕ) (kp : 0<K) (lp : 0<L) (ku : K≤U) (uk : U≤2*K) (lv : L≤V) (vl : V≤2*L) (f : ℝ→ℝ→E) {D : ℝ} (d0 : 0 ≤ D)
    (lip : ∀x∈Set.Icc (1:ℝ) 2,∀y∈Set.Icc (1:ℝ) 2,∀u∈Set.Icc (1:ℝ) 2,∀v∈Set.Icc (1:ℝ) 2,
      ‖f x y-f u v‖ ≤ D*(|x-u|+|y-v|)) :
    ‖((K:ℝ)*L)⁻¹ • (∑ k∈Ioc K U,∑ l∈Ioc L V,f ((k:ℝ)/K) ((l:ℝ)/L))-
      (∫x in (1:ℝ)..((U:ℝ)/K),∫y in (1:ℝ)..((V:ℝ)/L),f x y)‖ ≤ D/L+D/K := by
  let S := Ioc K U
  let T := Ioc L V
  let z := (L:ℝ)⁻¹
  let q := (K:ℝ)⁻¹
  let g (x : ℝ) := ∫y in (1:ℝ)..((V:ℝ)/L),f x y
  let F (x : ℝ) := z • (∑ l∈T,f x ((l:ℝ)/L))
  have kr := Nat.cast_pos (α:=ℝ).mpr kp
  have inner {x : ℝ} (hx : x∈Set.Icc (1:ℝ) 2) (y : ℝ) (hy : y∈Set.Icc (1:ℝ) 2) (v : ℝ) (hv : v∈Set.Icc (1:ℝ) 2) :
      ‖f x y-f x v‖ ≤ D*|y-v| := by simpa only [sub_self,abs_zero,zero_add] using lip x hx y hy x hx v hv
  have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  have v1 : (1:ℝ)≤(V:ℝ)/L := (one_le_div lr).mpr (Nat.cast_le.mpr lv)
  have v2 : (V:ℝ)/L≤2 := (div_le_iff₀ lr).mpr (by exact_mod_cast vl)
  have int {x : ℝ} (hx : x∈Set.Icc (1:ℝ) 2) : IntervalIntegrable (f x) volume 1 ((V:ℝ)/L) := by
    apply (mean_integrable _ d0 (inner hx)).mono_set
    rw [Set.uIcc_of_le v1,Set.uIcc_of_le (by norm_num : (1:ℝ)≤2)]
    exact Set.Icc_subset_Icc le_rfl v2
  have gdist (x : ℝ) (hx : x∈Set.Icc (1:ℝ) 2) (u : ℝ) (hu : u∈Set.Icc (1:ℝ) 2) :
      ‖g x-g u‖ ≤ D*|x-u| := by
    dsimp only [g]
    rw [←intervalIntegral.integral_sub (int hx) (int hu)]
    have e := intervalIntegral.norm_integral_le_of_norm_le_const (C:=D*|x-u|)
      (a:=1) (b:=((V:ℝ)/L)) (f:=fun y=>f x y-f u y) (fun y hy=>by
        rw [Set.uIoc_of_le v1] at hy
        have m : y∈Set.Icc (1:ℝ) 2 := ⟨hy.1.le,hy.2.trans v2⟩
        simpa only [sub_self,abs_zero,add_zero] using lip x hx y m u hu y m)
    apply e.trans
    rw [abs_of_nonneg (sub_nonneg.mpr v1)]
    exact mul_le_of_le_one_right (mul_nonneg d0 (abs_nonneg _)) (by linarith)
  have gl := hurwitz_short_prefix_riemann_interval K U kp ku uk g d0 gdist
  have loc (k : ℕ) (hk : k∈S) : ‖F ((k:ℝ)/K)-g ((k:ℝ)/K)‖ ≤ D/L := by
    have m := mem_Ioc.mp hk
    have h : (k:ℝ)/K∈Set.Icc (1:ℝ) 2 := ⟨(one_le_div kr).mpr (Nat.cast_le.mpr m.1.le),
      (div_le_iff₀ kr).mpr (by exact_mod_cast m.2.trans uk)⟩
    exact hurwitz_short_prefix_riemann_interval L V lp lv vl _ d0 (inner h)
  have comp : ‖q • (∑ k∈S,F ((k:ℝ)/K))-q • (∑ k∈S,g ((k:ℝ)/K))‖ ≤ D/L := by
    rw [←smul_sub,←sum_sub_distrib,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr kr.le)]
    apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum loc)) (inv_nonneg.mpr kr.le)).trans
    dsimp only [S,q];rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
    have e:=mul_le_mul_of_nonneg_right (show ((U-K:ℕ):ℝ)≤K by exact_mod_cast (by omega : U-K≤K)) (div_nonneg d0 lr.le)
    exact (mul_le_mul_of_nonneg_left e (inv_nonneg.mpr kr.le)).trans_eq (by field_simp)
  have identity : ((K:ℝ)*L)⁻¹ • (∑ k∈S,∑ l∈T,f ((k:ℝ)/K) ((l:ℝ)/L))=q • (∑ k∈S,F ((k:ℝ)/K)) := by
    dsimp only [F,q,z];rw [←smul_sum,smul_smul,mul_inv_rev,mul_comm (L:ℝ)⁻¹]
  rw [identity]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (q • (∑ k∈S,g ((k:ℝ)/K))) _).trans (add_le_add comp gl)

end YoungWu
end

-- ShortPrefixMean
section
open Real Finset
namespace YoungWu

theorem hurwitz_clip_rectangle {α : Type*} [AddCommMonoid α] (a b c d U V : ℕ) (f : ℕ→ℕ→α) :
    (∑ i∈Ioc a b,∑ j∈Ioc c d,if i≤U ∧ j≤V then f i j else 0)=
    ∑ i∈Ioc a (min b U),∑ j∈Ioc c (min d V),f i j := by
  have cut (x y z : ℕ) : (Ioc x y).filter (fun i=>i≤z)=Ioc x (min y z) := by ext;simp;omega
  rw [←cut a b U,sum_filter]
  apply sum_congr rfl;intro i _
  rw [←cut c d V,sum_filter]
  by_cases p : i≤U <;> simp [p]

noncomputable def hurwitzTwoAxisPrefixDiscrepancy (n K L U V : ℕ) (J : ℝ→ℝ→ℝ) : ℝ :=
  (∑ k∈Ioc K U,∑ l∈Ioc L V,hurwitzShortDeterminantError n k l*J ((k:ℝ)/K) ((l:ℝ)/L))/((K:ℝ)*L)

theorem hurwitz_two_axis_short_prefix_mean {ε : ℝ} (ep : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ (n K L U V : ℕ),0 < n → 0 < K → 0 < L → U≤K+K → V≤L+L → ∀ (m : ℝ) (s : Bool) {x X y Y B : ℝ},
    x≤X → y≤Y → |x|≤B → |X|≤B → |y|≤B → |Y|≤B →
    |hurwitzTwoAxisPrefixDiscrepancy n K L U V (fun u v=>hurwitzNormalizedChord u v m s x X y Y)|≤
      C*(n:ℝ)^ε*(|m|+2*B)*(2+6/π^2+log (1+4*((K:ℝ)+L)))*(1/(K:ℝ)+1/(L:ℝ)) := by
  obtain ⟨C,cp,rect⟩:=hurwitz_determinant_rectangle_estimate ep
  refine ⟨64*C,by positivity,fun n K L U V np kp lp uk vl m s x X y Y B hx hy xb Xb yb Yb=>?_⟩
  let E (i j : ℕ):=if i≤U ∧ j≤V then hurwitzShortDeterminantError n i j else 0
  let D:=C*(n:ℝ)^ε*(2*((K:ℝ)+L))*(2+6/π^2+log (1+4*((K:ℝ)+L)))
  let I:=Ioc K (K+K)
  let J:=Ioc L (L+L)
  let u:=hurwitzConductorRadius K
  let v:=hurwitzConductorRadius L
  let a:=if s then -Y else y
  let b:=if s then -y else Y
  have ab : |a|≤B ∧ |b|≤B := by cases s <;> simp [a,b,yb,Yb]
  have hK : (0:ℝ)<K:=Nat.cast_pos.mpr kp
  have hL : (0:ℝ)<L:=Nat.cast_pos.mpr lp
  have lg:=log_nonneg (show (1:ℝ)≤1+4*((K:ℝ)+L) by linarith only [hK.le,hL.le])
  have d0 : 0≤D := by dsimp only [D];positivity
  have dis {a b c d : ℕ} (_ka : K≤a) (ab : a≤b) (bk : b≤K+K) (_lc : L≤c) (cd : c≤d) (dl : d≤L+L) :
      |∑ i∈Ioc a b,∑ j∈Ioc c d,E i j|≤D := by
    rw [show (∑ i∈Ioc a b,∑ j∈Ioc c d,E i j)=∑ i∈Ioc a (min b U),∑ j∈Ioc c (min d V),hurwitzShortDeterminantError n i j from hurwitz_clip_rectangle ..]
    by_cases p : a ≤ min b U
    · by_cases q : c ≤ min d V
      · simpa only [D,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,show (2:ℝ)*(2*((K:ℝ)+L))=4*((K:ℝ)+L) by ring]
          using rect n (2*(K+L)) np p (by omega : min b U≤2*(K+L)) q (by omega : min d V≤2*(K+L))
      · simp only [Ioc_eq_empty (by omega : ¬c < min d V),sum_empty,sum_const_zero,abs_zero];exact d0
    · simp only [Ioc_eq_empty (by omega : ¬a < min b U),sum_empty,abs_zero];exact d0
  let R (w t : ℝ) (i j : ℕ) := max 0 (v j*w-(m+u i*t))/(u i*v j)
  let W (w t : ℝ):=∑ i∈I,∑ j∈J,E i j*R w t i j
  let T:=8*(|m|+2*B)*D
  have bd {w t : ℝ} (wb : |w|≤B) (tb : |t|≤B) : |W w t|≤T :=
    hurwitz_two_axis_ramp_estimate kp lp E d0 (fun ka ab bk kc cd dk=>dis ka ab bk kc cd dk) m w t wb tb
  have z (i : ℕ) (hi : i∈I) : 0 < u i:=by
    have h:=hurwitz_conductor_radius_mem kp hi
    exact lt_of_lt_of_le zero_lt_one h.1
  have zz (j : ℕ) (hj : j∈J) : 0 < v j:=by
    have h:=hurwitz_conductor_radius_mem lp hj
    exact lt_of_lt_of_le zero_lt_one h.1
  have identity : (∑ i∈I,∑ j∈J,E i j*hurwitzNormalizedChord (u i) (v j) m s x X y Y)=
      W X a-W x a-W X b+W x b := by
    dsimp only [W]
    simp only [←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj
    have h:=hurwitz_chord_four_ramps (z i hi) (zz j hj) m s x X y Y hx hy
    change hurwitzNormalizedChord (u i) (v j) m s x X y Y=R X a i j-R x a i j-R X b i j+R x b i j at h
    rw [h];ring
  have clip : hurwitzTwoAxisPrefixDiscrepancy n K L U V (fun u v=>hurwitzNormalizedChord u v m s x X y Y)=
      (∑ i∈I,∑ j∈J,E i j*hurwitzNormalizedChord (u i) (v j) m s x X y Y)/((K:ℝ)*L) := by
    unfold hurwitzTwoAxisPrefixDiscrepancy
    congr 1
    dsimp only [I,J,E,u,v,hurwitzConductorRadius]
    simp only [ite_mul,zero_mul]
    rw [hurwitz_clip_rectangle,min_eq_right uk,min_eq_right vl]
  rw [clip]
  rw [abs_div,abs_of_nonneg (mul_nonneg hK.le hL.le),identity]
  have h := (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans (add_le_add ((abs_sub ..).trans (add_le_add (bd Xb ab.1) (bd xb ab.1))) (bd Xb ab.2))) (bd xb ab.2))
  apply (div_le_div_of_nonneg_right h (mul_nonneg hK.le hL.le)).trans_eq
  dsimp only [D,T];field_simp;ring

end YoungWu
end

-- SieveShapeDecay
section
open Real
namespace YoungWu

noncomputable def hurwitzLogRadialFactor (x : ℝ) := (1+max 0 (-x))*exp (-2*max 0 x)
noncomputable def hurwitzLogShapeKernel (x y a b : ℝ) :=
  exp (-(|x|+|y|)/16)*(exp (-|a-b|/16)+exp (-a/16)+exp (-b/16))

private theorem attenuate (x : ℝ) : hurwitzLogRadialFactor x≤33*exp (|x|/32-2*max 0 x) := by
  have p := Real.add_one_le_exp (|x|/32)
  have one := Real.one_le_exp (show 0≤|x|/32 by positivity)
  have z : 1+max 0 (-x)≤33*exp (|x|/32) := by
    have m : max 0 (-x)≤|x| := max_le (abs_nonneg _) (neg_le_abs _)
    linarith only [p,m,one]
  unfold hurwitzLogRadialFactor
  rw [show |x|/32-2*max 0 x=|x|/32+(-2*max 0 x) by ring,exp_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_right z (exp_nonneg _)

private theorem radial_pair (x y : ℝ) :
    hurwitzLogRadialFactor x*hurwitzLogRadialFactor y≤1089*exp ((|x|+|y|)/32-2*(max 0 x+max 0 y)) := by
  have p : 0≤hurwitzLogRadialFactor y := by unfold hurwitzLogRadialFactor;positivity
  apply (mul_le_mul (attenuate x) (attenuate y) p (by positivity)).trans_eq
  rw [show (|x|+|y|)/32-2*(max 0 x+max 0 y)=(|x|/32-2*max 0 x)+(|y|/32-2*max 0 y) by ring,exp_add]
  ring

private theorem abs_coordinate (x : ℝ) : |x|=2*max 0 x-x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,max_eq_right h];ring
  · rw [abs_of_nonpos h,max_eq_left h];ring

private theorem capped_polynomial {T S : ℝ} (tp : 0≤T) (sp : 0≤S) (ts : T≤4+S) :
    (1+T)^3≤101^3*exp (S/32) := by
  have b : 1+T≤101*exp (S/96) := by
    have q := add_one_le_exp (S/96)
    have o := Real.one_le_exp (show 0≤S/96 by positivity)
    linarith only [ts,q,o]
  apply (pow_le_pow_left₀ (by linarith : 0≤1+T) b 3).trans_eq
  rw [mul_pow,←exp_nat_mul];norm_num;ring

theorem hurwitz_sieve_log_envelope_active :
    ∃ C : ℝ,0≤C ∧ ∀ (x y a b T : ℝ),0≤a → 0≤b → 0≤T →
      (x+y+|a-b|)/2≤T → T≤4+(x+y+|a-b|)/2 →
    hurwitzLogRadialFactor x*hurwitzLogRadialFactor y*
      (exp (-|a-b|/2)*(1+T)^3+exp ((x+y)/2)*(exp (-a)+exp (-b))+exp ((x+y)/2-T/2)) ≤
        C*hurwitzLogShapeKernel x y a b := by
  let C := 1089*101^3*exp 1
  have c : (1089:ℝ)≤C := by dsimp [C];nlinarith only [Real.one_le_exp (by norm_num : (0:ℝ)≤1)]
  refine ⟨C+1089,by positivity,?_⟩;intro x y a b T ap bp tp lo hi
  let S := |x|+|y|
  let U := max 0 x+max 0 y
  let D := |a-b|
  let Z := (x+y)/2
  let F := hurwitzLogRadialFactor x*hurwitzLogRadialFactor y
  let A := exp (-S/16)*exp (-D/16)
  let B := exp (-S/16)*exp (-a/16)
  let E := exp (-S/16)*exp (-b/16)
  have s0 : 0≤S := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have u0 : 0≤U := add_nonneg (le_max_left ..) (le_max_left ..)
  have d0 : 0≤D := abs_nonneg _
  have f0 : 0≤F := by dsimp [F,hurwitzLogRadialFactor];positivity
  have az : Z=U-S/2 := by dsimp [Z,U,S];linarith only [abs_coordinate x,abs_coordinate y]
  have zle : Z≤S := by dsimp [Z,S];linarith [le_abs_self x,le_abs_self y,abs_nonneg x,abs_nonneg y]
  change (x+y+D)/2≤T at lo;change T≤4+(x+y+D)/2 at hi
  have t1 : Z+D/2≤T := by dsimp [Z];linarith
  have t2 : T≤4+Z+D/2 := by dsimp [Z];linarith
  have r := radial_pair x y
  change F≤1089*exp (S/32-2*U) at r
  have L := capped_polynomial tp (add_nonneg s0 d0) (by linarith only [t2,zle,d0] : T≤4+(S+D))
  have first : F*(exp (-D/2)*(1+T)^3)≤C*A := by
    apply (mul_le_mul r (mul_le_mul_of_nonneg_left L (exp_nonneg _)) (by positivity) (by positivity)).trans
    have id : 1089*exp (S/32-2*U)*(exp (-D/2)*(101^3*exp ((S+D)/32)))=
        (1089*101^3)*exp ((S/32-2*U)+(-D/2)+(S+D)/32) := by rw [exp_add,exp_add];ring
    rw [id]
    have h : (S/32-2*U)+(-D/2)+(S+D)/32≤1+(-S/16)+(-D/16) := by linarith only [t2,tp,az,u0,d0]
    apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (by norm_num : (0:ℝ)≤1089*101^3)).trans_eq
    dsimp only [C,A];rw [exp_add,exp_add];ring
  have axis (a : ℝ) (a0 : 0≤a) :
      F*(exp Z*exp (-a))≤1089*(exp (-S/16)*exp (-a/16)) := by
    apply (mul_le_mul_of_nonneg_right r (mul_nonneg (exp_nonneg _) (exp_nonneg _))).trans
    rw [mul_assoc,←exp_add,←exp_add,←exp_add]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by norm_num)
    linarith only [az,s0,u0,a0]
  have tail : F*exp (Z-T/2)≤1089*A := by
    apply (mul_le_mul_of_nonneg_right r (exp_nonneg _)).trans
    dsimp only [A];rw [mul_assoc,←exp_add,←exp_add]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by norm_num)
    linarith only [t1,az,u0,s0,d0]
  change F*(exp (-D/2)*(1+T)^3+exp Z*(exp (-a)+exp (-b))+exp (Z-T/2))≤(C+1089)*hurwitzLogShapeKernel x y a b
  have id : hurwitzLogShapeKernel x y a b=A+B+E := by dsimp only [hurwitzLogShapeKernel,A,B,E,S,D];ring
  rw [id]
  have z1 : F*(exp Z*exp (-a))≤1089*B := axis a ap
  have z2 : F*(exp Z*exp (-b))≤1089*E := axis b bp
  have b0 : 0≤B := by dsimp [B];positivity
  have e0 : 0≤E := by dsimp [E];positivity
  nlinarith only [first,z1,z2,tail,mul_nonneg b0 ((by norm_num : (0:ℝ)≤1089).trans c),mul_nonneg e0 ((by norm_num : (0:ℝ)≤1089).trans c)]

theorem hurwitz_sieve_log_envelope_inactive (x y a b : ℝ) (h : x+y+|a-b|≤0) :
    hurwitzLogRadialFactor x*hurwitzLogRadialFactor y*exp ((x+y)/2) ≤
      1089*(exp (-(|x|+|y|)/16)*exp (-|a-b|/16)) := by
  apply (mul_le_mul_of_nonneg_right (radial_pair x y) (exp_nonneg _)).trans
  rw [mul_assoc,←exp_add,←exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by norm_num)
  linarith only [h,abs_coordinate x,abs_coordinate y,le_max_left (0:ℝ) x,le_max_left (0:ℝ) y,abs_nonneg x,abs_nonneg y,abs_nonneg (a-b)]

end YoungWu
end

-- TrueAffineTransfer
section
open Real Finset
namespace YoungWu

noncomputable def hurwitzCenteredDistinct (p : ℕ) [Fact p.Prime] : ℝ :=
  (hurwitzFullDistinct p).re-hurwitzRayPrincipalMass p (p^2)

private theorem normalization_error : HurwitzPrimeError
    (fun p _=>( ((p-1:ℕ):ℝ)/(p-2:ℕ)-1)*hurwitzCenteredDistinct p) := by
  obtain ⟨C,c0,H⟩:=hurwitz_distinct_principal_shape (by norm_num : 0<(1:ℝ))
  let D:=3*C*(1+6/(1/2:ℝ))^6
  have d0 : 0≤D := by dsimp [D];positivity
  intro ε ep
  refine ⟨D+1,by linarith,fun p _ hp=>?_⟩
  have p1 : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
  have pp := zero_lt_one.trans_le p1
  have hp' : (3:ℝ)≤p := by exact_mod_cast hp
  have pm : 0<(p:ℝ)-2 := by linarith
  have rb : |((p-1:ℕ):ℝ)/(p-2:ℕ)-1|≤3/(p:ℝ) := by
    rw [Nat.cast_sub (by omega : 1≤p),Nat.cast_sub (by omega : 2≤p),Nat.cast_one,Nat.cast_ofNat]
    rw [show ((p:ℝ)-1)/(p-2)-1=1/(p-2) by field_simp;ring,abs_of_nonneg (by positivity),div_le_div_iff₀ pm pp]
    linarith
  have lp : 1≤1+log (p:ℝ) := by linarith [log_nonneg p1]
  have t : (1+log (p:ℝ))^2≤(1+6/(1/2:ℝ))^6*(p:ℝ)^(1/2:ℝ) :=
    (pow_le_pow_right₀ lp (by decide : 2≤6)).trans (hurwitz_log_six (by norm_num) p1)
  have core : |hurwitzCenteredDistinct p|≤C*((1+6/(1/2:ℝ))^6*(p:ℝ)^(1/2:ℝ)) := by
    apply (show |hurwitzCenteredDistinct p|≤C*(1+log (p:ℝ))^2 by simpa only [hurwitzCenteredDistinct,show (1:ℝ)+1=2 by norm_num,Real.rpow_two] using H p).trans
    exact mul_le_mul_of_nonneg_left t c0
  have pow : (p:ℝ)^(-(1/2:ℝ))≤(p:ℝ)^(-(1/14:ℝ)+ε) := rpow_le_rpow_of_exponent_le p1 (by linarith)
  rw [abs_mul]
  apply (mul_le_mul rb core (abs_nonneg _) (by positivity)).trans
  rw [show (3/(p:ℝ))*(C*((1+6/(1/2:ℝ))^6*(p:ℝ)^(1/2:ℝ)))=D*(p:ℝ)^(-(1/2:ℝ)) by
    rw [show -(1/2:ℝ)=1/2-1 by norm_num,rpow_sub_one pp.ne'];dsimp [D];ring]
  exact (mul_le_mul_of_nonneg_left pow d0).trans (mul_le_mul_of_nonneg_right (by linarith) (rpow_nonneg pp.le _))

theorem hurwitz_central_exact_affine_transfer : HurwitzPrimeError (fun p _=>
    centralMoment p-hurwitzPolynomial hurwitzExactDiagonalCoefficients p-hurwitzCenteredDistinct p) := by
  obtain ⟨C,c0,H⟩:=hurwitz_central_distinct_formula
  have D:=hurwitz_normalized_polynomial hurwitz_exact_diagonal_quartic
  have N:=normalization_error
  intro ε ep
  obtain ⟨A,ap,V⟩:=D ε ep
  obtain ⟨B,bp,J⟩:=N ε ep
  refine ⟨C+A+B,by linarith,fun p _ hp=>?_⟩
  let r := ((p-1:ℕ):ℝ)/(p-2:ℕ)
  let Dg := hurwitzAllRayDiagonalMass p (p^2)
  let F := hurwitzCenteredDistinct p
  let P := hurwitzPolynomial hurwitzExactDiagonalCoefficients p
  have p1 : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
  have pp := zero_lt_one.trans_le p1
  have step : 1/(p:ℝ)^2≤(p:ℝ)^(-(1/14:ℝ)+ε) := by
    rw [one_div,←rpow_natCast,←rpow_neg pp.le]
    exact rpow_le_rpow_of_exponent_le p1 (by norm_num;linarith)
  have h : |centralMoment p-r*(Dg+F)|≤C*(p:ℝ)^(-(1/14:ℝ)+ε) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left step c0)
    simpa only [r,Dg,F,hurwitzCenteredDistinct,hurwitzNormalizedBucket,←add_sub_assoc,div_eq_mul_one_div C] using H p hp
  have v:=V p hp
  have j:=J p hp
  change |r*Dg-P|≤_ at v
  change |(r-1)*F|≤_ at j
  change |centralMoment p-P-F|≤_
  rw [show centralMoment p-P-F=(centralMoment p-r*(Dg+F))+(r*Dg-P)+(r-1)*F by ring]
  exact (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add h v)) j).trans_eq (by ring))

end YoungWu
end

-- SwitchedFourAbel
section
open Finset Real
namespace YoungWu

private theorem transpose {α β γ δ : Type*} (A : Finset α) (B : Finset β) (C : Finset γ) (D : Finset δ)
    (f : α→β→γ→δ→ℂ) :
    (∑ a∈A,∑ b∈B,∑ c∈C,∑ d∈D,f a b c d)=
      ∑ c∈C,∑ d∈D,∑ a∈A,∑ b∈B,f a b c d := by
  simp_rw [sum_comm (s:=B) (t:=C)]
  rw [sum_comm (s:=A) (t:=C)]
  apply sum_congr rfl;intro c _
  simp_rw [sum_comm (s:=B) (t:=D)]
  rw [sum_comm (s:=A) (t:=D)]

theorem hurwitz_switched_four_abel (H B V E K M L U : ℕ) (h v k u : ℕ→ℂ)
    (f : ℕ→ℕ→ℕ→ℕ→ℂ) {T : ℝ} (tp : 0 ≤ T)
    (pref : ∀ i∈Ioc H B,∀ j∈Ioc V E,∀ n∈Ioc K M,∀ m∈Ioc L U,
      ‖∑ a∈Ioc H i,∑ b∈Ioc V j,∑ c∈Ioc K n,∑ d∈Ioc L m,f a b c d‖ ≤ T) :
    ‖∑ a∈Ioc H B,∑ b∈Ioc V E,∑ c∈Ioc K M,∑ d∈Ioc L U,
      ((h a*v b)*(k c*u d))*f a b c d‖ ≤
      T*hurwitzWindowVariation K M k*hurwitzWindowVariation L U u*hurwitzWindowVariation H B h*hurwitzWindowVariation V E v := by
  let g (a b:ℕ):=∑ c∈Ioc K M,∑ d∈Ioc L U,(k c*u d)*f a b c d
  have rows (i:ℕ) (hi:i∈Ioc H B) (j:ℕ) (hj:j∈Ioc V E) :
      ‖∑ a∈Ioc H i,∑ b∈Ioc V j,g a b‖ ≤ T*hurwitzWindowVariation K M k*hurwitzWindowVariation L U u := by
    dsimp only [g]
    rw [transpose]
    simp only [←mul_sum]
    apply hurwitz_rectangle_abel _ _ _ _ _ _ _ tp
    intro n hn m hm
    rw [←transpose];exact pref i hi j hj n hn m hm
  have h0:=hurwitz_window_variation_nonneg K M k
  have u0:=hurwitz_window_variation_nonneg L U u
  have res:=hurwitz_rectangle_abel H B V E h v g (mul_nonneg (mul_nonneg tp h0) u0) rows
  simpa only [g,mul_sum,mul_assoc] using res

end YoungWu
end

-- UnequalCoprime
section
open Finset Real
open scoped Classical
namespace YoungWu
open private harmonic_sum_bound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

def HurwitzUnequalRectangleBound (ε:ℝ) : Prop :=
  ∃ C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] (a:(ZMod p)ˣ) (H B V E K M L U : ℕ),B<p → E<p → M<p → U<p →
    ‖∑h∈Ioc H B,∑v∈Ioc V E,∑k∈Ioc K M,∑u∈Ioc L U,hurwitzFkmKernel a k h u v‖≤C*(p:ℝ)^ε*M*((U:ℝ)+E)

noncomputable def hurwitzUnequalPrimitiveKernel {p:ℕ} [Fact p.Prime] (a:(ZMod p)ˣ) (h v k u:ℕ) : ℂ :=
  if h.Coprime k ∧ v.Coprime u then hurwitzFkmKernel a k h u v else 0

theorem hurwitz_reorder_rectangle (H B V E K M L U:ℕ) (f:ℕ→ℕ→ℕ→ℕ→ℂ) :
    (∑h∈Ioc H B,∑v∈Ioc V E,∑k∈Ioc K M,∑u∈Ioc L U,f h v k u)=
     ∑k∈Ioc K M,∑h∈Ioc H B,∑u∈Ioc L U,∑v∈Ioc V E,f h v k u := by
  simp_rw [sum_comm (s:=Ioc V E) (t:=Ioc K M)]
  rw [sum_comm (s:=Ioc H B) (t:=Ioc K M)]
  apply sum_congr rfl;intro k _;apply sum_congr rfl;intro h _;rw [sum_comm]

theorem hurwitz_unequal_primitive_sum {p:ℕ} [Fact p.Prime] (a:(ZMod p)ˣ) (H B V E K M L U:ℕ)
    (w:ℕ→ℕ→ℕ→ℕ→ℂ) :
   (∑h∈Ioc H B,∑v∈Ioc V E,∑k∈Ioc K M,∑u∈Ioc L U,hurwitzUnequalPrimitiveKernel a h v k u*w h v k u)=
     ∑k∈Ioc K M,∑h∈(Ioc H B).filter (fun h=>h.Coprime k),∑u∈Ioc L U,∑v∈(Ioc V E).filter (fun v=>v.Coprime u),
       hurwitzFkmKernel a k h u v*w h v k u := by
  rw [hurwitz_reorder_rectangle]
  apply sum_congr rfl;intro k _;rw [sum_filter];apply sum_congr rfl;intro h _
  by_cases c:h.Coprime k
  · rw [ite_eq_left c]
    apply sum_congr rfl;intro u _;rw [sum_filter];apply sum_congr rfl;intro v _
    unfold hurwitzUnequalPrimitiveKernel
    by_cases z:v.Coprime u
    · rw [ite_eq_left ⟨c,z⟩,ite_eq_left z]
    · rw [ite_eq_right (fun e:h.Coprime k ∧ v.Coprime u=>z e.2),ite_eq_right z,zero_mul]
  · simp [hurwitzUnequalPrimitiveKernel,c]

private theorem kernel_scale {p:ℕ} [Fact p.Prime] (a:(ZMod p)ˣ) {d e:ℕ}
    (dp:0<d) (dq:d<p) (ep:0<e) (eq:e<p) (k h u v:ℕ) :
    hurwitzFkmKernel a (d*k) (d*h) (e*u) (e*v)=hurwitzFkmKernel a k h u v := by
  have nz {j:ℕ} (lo:0<j) (hi:j<p) : (j:ZMod p)≠0:=fun g=>Nat.not_dvd_of_pos_of_lt lo hi ((ZMod.natCast_eq_zero_iff ..).mp g)
  have de:=mul_ne_zero (nz dp dq) (nz ep eq)
  have c : ((d*h:ℕ):ZMod p)*((e*v:ℕ):ZMod p)=(a:ZMod p)*((d*k:ℕ):ZMod p)*((e*u:ℕ):ZMod p) ↔
      (h:ZMod p)*v=(a:ZMod p)*(k:ZMod p)*u := by
    push_cast
    rw [show (d:ZMod p)*h*((e:ZMod p)*v)=((d:ZMod p)*e)*((h:ZMod p)*v) by ring,
      show (a:ZMod p)*((d:ZMod p)*k)*((e:ZMod p)*u)=((d:ZMod p)*e)*((a:ZMod p)*k*u) by ring,mul_right_inj' de]
  simp only [hurwitzFkmKernel,c]

theorem hurwitz_unequal_coprime {ε:ℝ} (raw:HurwitzUnequalRectangleBound ε) :
    ∃ C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] (a:(ZMod p)ˣ) (H B V E K M L U:ℕ),B<p → E<p → M<p → U<p →
    ‖∑h∈Ioc H B,∑v∈Ioc V E,∑k∈Ioc K M,∑u∈Ioc L U,hurwitzUnequalPrimitiveKernel a h v k u‖
      ≤C*(p:ℝ)^ε*M*((U:ℝ)+E)*(1+log p)^2 := by
  obtain ⟨C,c0,F⟩:=raw
  refine ⟨C,c0,?_⟩;intro p _ a H B V E K M L U bp ve mp up
  let c:=C*(p:ℝ)^ε
  let g:=c*M*((U:ℝ)+E)
  have cpos:0≤c:=by dsimp [c];positivity
  have gp:0≤g:=by dsimp [g];positivity
  have r:=hurwitz_unequal_primitive_sum a H B V E K M L U (fun _ _ _ _=>1)
  simp only [mul_one] at r
  rw [r,hurwitz_fkm_double_inversion]
  let μ (d:ℕ):ℂ:=ArithmeticFunction.moebius d
  have mo (d:ℕ):‖μ d‖≤1:=by rw [show μ d=((ArithmeticFunction.moebius d:ℤ):ℂ) from rfl,Complex.norm_intCast];exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
  have bound (d:ℕ) (hd:d∈Icc 1 M) (e:ℕ) (he:e∈Icc 1 U) :
    ‖μ d*μ e*(∑k∈Ioc (K/d) (M/d),∑h∈Ioc (H/d) (B/d),∑u∈Ioc (L/e) (U/e),∑v∈Ioc (V/e) (E/e),
      hurwitzFkmKernel a (d*k) (d*h) (e*u) (e*v))‖≤g*(d:ℝ)⁻¹*(e:ℝ)⁻¹:=by
    obtain ⟨d0,dm⟩:=mem_Icc.mp hd;obtain ⟨e0,eu⟩:=mem_Icc.mp he
    simp_rw [kernel_scale a d0 (dm.trans_lt mp) e0 (eu.trans_lt up)]
    rw [←hurwitz_reorder_rectangle]
    have q:=F p a (H/d) (B/d) (V/e) (E/e) (K/d) (M/d) (L/e) (U/e)
      ((Nat.div_le_self ..).trans_lt bp) ((Nat.div_le_self ..).trans_lt ve) ((Nat.div_le_self ..).trans_lt mp) ((Nat.div_le_self ..).trans_lt up)
    rw [norm_mul,norm_mul]
    apply ((mul_le_mul_of_nonneg_right ((mul_le_mul (mo d) (mo e) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)) (norm_nonneg _)).trans_eq (one_mul _)).trans
    apply q.trans
    have frac (x j:ℕ) (_jp:0<j) : ((x/j:ℕ):ℝ)≤x*(j:ℝ)⁻¹:=by rw [←div_eq_mul_inv];exact Nat.cast_div_le
    calc
      _ ≤ c*((M:ℝ)*(d:ℝ)⁻¹)*(((U:ℝ)*(e:ℝ)⁻¹)+(E:ℝ)*(e:ℝ)⁻¹) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (frac M d d0) cpos) (add_le_add (frac U e e0) (frac E e e0)) (by positivity) (by positivity)
      _ = _ := by dsimp only [g];ring
  have row (d:ℕ) (hd:d∈Icc 1 M) := (norm_sum_le ..).trans (sum_le_sum (bound d hd))
  have total:=(norm_sum_le ..).trans (sum_le_sum row)
  simp only [←mul_sum] at total
  have harmonic (X:ℕ) (xp:X<p) : (∑e∈Icc 1 X,(e:ℝ)⁻¹)≤1+log (p:ℝ):=by
    by_cases z:X=0
    · subst X;simp;exact le_trans (by norm_num : (0:ℝ)≤1) (le_add_of_nonneg_right (log_nonneg (by exact_mod_cast (Fact.out:p.Prime).one_le)))
    · exact (harmonic_sum_bound X).trans (add_le_add le_rfl (log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)) (Nat.cast_le.mpr xp.le)))
  have sumid:(∑ d∈Icc 1 M,g*(d:ℝ)⁻¹*(∑e∈Icc 1 U,(e:ℝ)⁻¹))=g*((∑ d∈Icc 1 M,(d:ℝ)⁻¹)*(∑e∈Icc 1 U,(e:ℝ)⁻¹)):=by rw [←sum_mul,←mul_sum,mul_assoc]
  apply total.trans
  rw [sumid]
  exact mul_le_mul_of_nonneg_left (by rw [sq];exact mul_le_mul (harmonic M mp) (harmonic U up) (sum_nonneg (fun _ _=>by positivity)) (by positivity [log_nonneg (by exact_mod_cast (Fact.out:p.Prime).one_le : 1≤(p:ℝ))])) gp
end YoungWu
end

-- SwitchedWeightedBox
section
open Finset Real
namespace YoungWu

noncomputable def hurwitzSwitchedKernel (p : ℕ) (s : Bool) (h v k u : ℕ) : ℂ :=
  if k.Coprime h then (if (h:ZMod p)*v=(hurwitzSwitchedShortProduct s k u:ZMod p) then 1 else 0)-(p:ℂ)⁻¹ else 0

end YoungWu
end

-- SwitchedIntegrator
section
open Finset MeasureTheory Complex
open scoped ComplexConjugate Classical
namespace YoungWu
open private on_line from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation
open private kernel_gaussian from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation

theorem hurwitz_switched_physical_integrator : ∃ C : ℝ,0≤C ∧ ∀ {p : ℕ},0<p →
    ∀ {ι : Type} (T : Finset ι) (n m : ι→ℕ) (c : ι→ℂ) (s t : Bool) {B : ℝ},0≤B →
    (∀ i∈T,0<n i ∧ 0 < m i) →
    (∀ x y : ℝ,‖∑ i∈T,c i*(hurwitzAreaMonomial (n i) (vertical 1 x)*conj (hurwitzAreaMonomial (m i) (vertical 1 y)))‖
      ≤B*(1+|x|)^2*(1+|y|)^2) →
    ‖∑ i∈T,c i*(hurwitzMellinAreaWeight p s (n i)*conj (hurwitzMellinAreaWeight p t (m i)))‖≤C*p^2*B := by
  obtain ⟨D,dp,dk⟩:=kernel_gaussian
  let G (x : ℝ):=Real.exp (-x^2)*(1+|x|)^2
  have I : Integrable G := by
    have g : Integrable (fun x:ℝ=>Real.exp (-x^2)) := by simpa using integrable_exp_neg_mul_sq (b:=1) zero_lt_one
    have z : Integrable (fun x:ℝ=>|x| *Real.exp (-x^2)) := by
      simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),neg_mul,one_mul] using (integrable_mul_exp_neg_mul_sq (b:=1) zero_lt_one).norm
    have t : Integrable (fun x:ℝ=>x^2*Real.exp (-x^2)) := by
      simpa only [Real.rpow_two,neg_one_mul] using integrable_rpow_mul_exp_neg_mul_sq (b:=1) zero_lt_one (s:=2) (by norm_num)
    apply ((g.add (z.const_mul 2)).add t).congr
    exact .of_forall fun x => by dsimp only [G,Pi.add_apply];rw [add_sq,sq_abs];ring
  let J:=∫ x:ℝ,G x
  have Gp (x : ℝ):0≤G x := by dsimp [G];positivity
  have jp : 0≤J := integral_nonneg Gp
  refine ⟨D^2*J^2,by positivity,fun {p} pp {ι} T n m c s t {B} bp pos bound=>?_⟩
  let W (s : Bool) (n : ℕ) (x : ℝ):=hurwitzSignedMellinKernel p s x*hurwitzAreaMonomial n (vertical 1 x)
  let F (x y : ℝ):=∑ i∈T,(c i*W s (n i) x)*conj (W t (m i) y)
  have int1 (x : ℝ) : (∫ y:ℝ,F x y)=∑ i∈T,W s (n i) x*(c i*conj (hurwitzMellinAreaWeight p t (m i))) := by
    dsimp only [F];rw [integral_finsetSum T]
    · apply sum_congr rfl;intro i hi
      rw [integral_const_mul,integral_conj,(on_line pp (pos i hi).2 t).2];ring
    · intro i hi
      exact ((@RCLike.conjLIE ℂ _).integrable_comp_iff.mpr (on_line pp (pos i hi).2 t).1).const_mul _
  have eq : (∫ x:ℝ,∫ y:ℝ,F x y)=∑ i∈T,c i*(hurwitzMellinAreaWeight p s (n i)*conj (hurwitzMellinAreaWeight p t (m i))) := by
    simp_rw [int1];rw [integral_finsetSum T (fun i hi=>((on_line pp (pos i hi).1 s).1.mul_const _))]
    apply sum_congr rfl;intro i hi
    rw [integral_mul_const,(on_line pp (pos i hi).1 s).2];ring
  let L:=D^2*p^2*B
  have L0 : 0≤L := by dsimp [L];positivity
  have point (x y : ℝ) : ‖F x y‖≤(L*G x)*G y := by
    have e : F x y=hurwitzSignedMellinKernel p s x*conj (hurwitzSignedMellinKernel p t y)*
        ∑ i∈T,c i*(hurwitzAreaMonomial (n i) (vertical 1 x)*conj (hurwitzAreaMonomial (m i) (vertical 1 y))) := by
      rw [mul_sum];apply sum_congr rfl;intro i _;dsimp only [W];rw [map_mul];ring
    rw [e,norm_mul,norm_mul,RCLike.norm_conj]
    apply (mul_le_mul (mul_le_mul (dk pp s x) (dk pp t y) (norm_nonneg _) (by positivity))
      (bound x y) (norm_nonneg _) (by positivity)).trans_eq
    dsimp only [G,L];ring
  have inner (x : ℝ) : ‖∫ y:ℝ,F x y‖≤(L*J)*G x := by
    have q:=norm_integral_le_of_norm_le (I.const_mul (L*G x)) (.of_forall (point x))
    rw [integral_const_mul] at q;apply q.trans_eq;dsimp only [J];ring
  rw [←eq]
  have q:=norm_integral_le_of_norm_le (I.const_mul (L*J)) (.of_forall inner)
  rw [integral_const_mul] at q;apply q.trans_eq;dsimp only [L,J];ring

end YoungWu
end

-- UnequalFourier
section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace YoungWu
open private range_residue_sum from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

noncomputable def hurwitzUnequalKernel {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ)
    (k h u v : ℕ) : ℂ :=
  (if (h:ZMod p)*v=(a:ZMod p)*k*u then 1 else 0)-(p:ℂ)⁻¹

private theorem interval_pos {p : ℕ} [NeZero p] (A B : ℕ) (x : ZMod p) :
    (∑ n∈Ioc A B,ZMod.stdAddChar (x*(n:ZMod p))) =
      intervalFourier p (A+1:ℕ) (B-A) x := by
  have eq : Ioc A B=Ico (A+1) (B+1) := by ext n;simp only [mem_Ioc,mem_Ico];omega
  rw [eq,sum_Ico_eq_sum_range,Nat.add_sub_add_right,intervalFourier]
  apply sum_congr rfl;intro n _;congr 1;push_cast;ring

private theorem orthogonal {p:ℕ} [Fact p.Prime] (x:ZMod p) :
    (if x=0 then (1:ℂ) else 0)-(p:ℂ)⁻¹ =
    (p:ℂ)⁻¹*∑ t∈univ.erase (0:ZMod p),ZMod.stdAddChar (x*t) := by
  have all : (if x=0 then (1:ℂ) else 0)=(p:ℂ)⁻¹*∑t:ZMod p,ZMod.stdAddChar (x*t) := by
    by_cases hx:x=0
    · simp [hx,NeZero.ne p]
    · rw [ite_eq_right hx,show (∑t:ZMod p,ZMod.stdAddChar (x*t))=0 from
        AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hx),mul_zero]
  rw [all,←sum_erase_add _ _ (mem_univ (0:ZMod p)),mul_zero,AddChar.map_zero_eq_one,mul_add,mul_one,add_sub_cancel_right]

private theorem erase_residue {p:ℕ} [Fact p.Prime] (f:ZMod p→ℂ) :
    (∑ t∈univ.erase (0:ZMod p),f t)=∑ t∈Ico 1 p,f (t:ZMod p) := by
  have eq:=range_residue_sum f
  rw [Finset.sum_range_eq_add_Ico _ (Fact.out:p.Prime).pos,
    ←sum_erase_add _ _ (mem_univ (0:ZMod p)),Nat.cast_zero] at eq
  exact (add_left_cancel (eq.trans (add_comm ..))).symm

private theorem constraint {p:ℕ} [Fact p.Prime] (a k v:ZMod p) (an:a≠0) (kn:k≠0) (vn:v≠0)
    (F G:ZMod p→ℂ) :
    (∑t∈univ.erase (0:ZMod p),F (t*v)*G (-(a*k)*t)) =
    ∑m∈Ico 1 p,∑n∈Ico 1 p,if a*k*(m:ZMod p)+v*n=0 then F m*G n else 0 := by
  let I:=univ.erase (0:ZMod p)
  have inn (m:ZMod p) (mn:m≠0) :
      (∑n∈I,if a*k*m+v*n=0 then F m*G n else 0) = F m*G (-(a*k)*(m/v)) := by
    have nn:-(a*k)*(m/v)≠0:=mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero an kn)) (div_ne_zero mn vn)
    have iff (n:ZMod p) : a*k*m+v*n=0 ↔ n= -(a*k)*(m/v) := by
      constructor
      · intro h;field_simp;linear_combination h
      · intro h;rw [h];field_simp;ring
    simp_rw [iff]
    exact sum_ite_eq' _ _ _ |>.trans (ite_eq_left (mem_erase.mpr ⟨nn,mem_univ _⟩))
  calc
    _ = ∑m∈I,F m*G (-(a*k)*(m/v)) := by
      apply sum_bij (fun t _=>t*v)
      · intro t ht;exact mem_erase.mpr ⟨mul_ne_zero (mem_erase.mp ht).1 vn,mem_univ _⟩
      · intro x hx y hy e;exact mul_right_cancel₀ vn e
      · intro m hm;exact ⟨m/v,mem_erase.mpr ⟨div_ne_zero (mem_erase.mp hm).1 vn,mem_univ _⟩,div_mul_cancel₀ _ vn⟩
      · intro x _;rw [mul_div_cancel_right₀ _ vn]
    _ = ∑m∈I,∑n∈I,if a*k*m+v*n=0 then F m*G n else 0 := by
      apply sum_congr rfl;intro m hm;exact (inn m (mem_erase.mp hm).1).symm
    _ = _ := by
      dsimp only [I];rw [erase_residue]
      apply sum_congr rfl;intro m _;exact erase_residue _

theorem hurwitz_unequal_fourier_row {p:ℕ} [Fact p.Prime] (a:(ZMod p)ˣ)
    (H B L U k v:ℕ) (kn:(k:ZMod p)≠0) (vn:(v:ZMod p)≠0) :
    (∑h∈Ioc H B,∑u∈Ioc L U,hurwitzUnequalKernel a k h u v) =
    (p:ℂ)⁻¹*∑m∈Ico 1 p,∑n∈Ico 1 p,
       if (a:ZMod p)*k*(m:ZMod p)+(v:ZMod p)*n=0 then
         intervalFourier p (H+1:ℕ) (B-H) m*intervalFourier p (L+1:ℕ) (U-L) n else 0 := by
  have term (h u:ℕ) : hurwitzUnequalKernel a k h u v =
      (p:ℂ)⁻¹ *∑t∈univ.erase (0:ZMod p),
        ZMod.stdAddChar ((t*(v:ZMod p))*(h:ZMod p))*ZMod.stdAddChar ((-((a:ZMod p)*(k:ZMod p))*t)*(u:ZMod p)) := by
    have o:=orthogonal ((h:ZMod p)*(v:ZMod p)-(a:ZMod p)*(k:ZMod p)*(u:ZMod p))
    simp only [sub_eq_zero] at o
    rw [hurwitzUnequalKernel,o]
    congr 1;apply sum_congr rfl;intro t _;rw [←AddChar.map_add_eq_mul];congr 1;ring
  simp_rw [term,←mul_sum]
  congr 1
  simp_rw [sum_comm (s:=Ioc L U) (t:=univ.erase _)]
  rw [sum_comm (s:=Ioc H B) (t:=univ.erase _)]
  simp_rw [←mul_sum,←sum_mul,interval_pos]
  exact constraint _ _ _ a.ne_zero kn vn _ _

end YoungWu
end

-- UnequalRectangle
section
open Finset Real
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace YoungWu


private theorem discrepancy {ε:ℝ} (ep:0<ε) :
    ∃ C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] (a:(ZMod p)ˣ) (H B V E K M L U:ℕ),
    E<p → M<p →
    ‖∑h∈Ioc H B,∑v∈Ioc V E,∑k∈Ioc K M,∑u∈Ioc L U,hurwitzUnequalKernel a k h u v‖ ≤
       C*(p:ℝ)^ε*(M:ℝ)*((U:ℝ)+E) := by
  obtain ⟨C,c0,cap⟩:=hurwitz_unequal_spectrum ep
  refine ⟨C,c0,fun p _ a H B V E K M L U ep mp=>?_⟩
  have pp:=Nat.cast_pos (α:=ℝ).mpr (Fact.out:p.Prime).pos
  let F:=intervalFourier p (H+1:ℕ) (B-H)
  let G:=intervalFourier p (L+1:ℕ) (U-L)
  let z (m n k v:ℕ):=if (a:ZMod p)*(k:ZMod p)*(m:ZMod p)+(v:ZMod p)*(n:ZMod p)=0 then F m*G n else 0
  have nz {n low high:ℕ} (hn:n∈Ioc low high) (hi:high<p) : (n:ZMod p)≠0 := by
    intro e
    apply (Nat.not_dvd_of_pos_of_lt (Nat.zero_le low|>.trans_lt (mem_Ioc.mp hn).1) ((mem_Ioc.mp hn).2.trans_lt hi))
    exact (ZMod.natCast_eq_zero_iff ..).mp e
  have eq : (∑h∈Ioc H B,∑v∈Ioc V E,∑k∈Ioc K M,∑u∈Ioc L U,hurwitzUnequalKernel a k h u v)=
      (p:ℂ)⁻¹*∑m∈Ico 1 p,∑n∈Ico 1 p,∑k∈Ioc K M,∑v∈Ioc V E,z m n k v := by
    rw [sum_comm (s:=Ioc H B) (t:=Ioc V E)]
    simp_rw [sum_comm (s:=Ioc H B) (t:=Ioc K M)]
    rw [sum_comm (s:=Ioc V E) (t:=Ioc K M),←transpose (Ioc K M) (Ioc V E) (Ico 1 p) (Ico 1 p)
      (fun k v m n=>z m n k v)]
    simp only [mul_sum]
    apply sum_congr rfl;intro k hk;apply sum_congr rfl;intro v hv
    simp only [←mul_sum];exact hurwitz_unequal_fourier_row a H B L U k v (nz hk mp) (nz hv ep)
  have b:=cap p a V E K M ep.le ((B-H:ℕ):ℝ) ((U-L:ℕ):ℝ) (Nat.cast_nonneg _) (Nat.cast_nonneg _) F G
    (fun b i n hn=>hurwitz_opposite_interval_envelope _ _ hn) (fun b i n hn=>hurwitz_opposite_interval_envelope _ _ hn)
  rw [eq,norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (p:ℝ)⁻¹*(C*(p:ℝ)^ε*p*M*(((U-L:ℕ):ℝ)+E)) := mul_le_mul_of_nonneg_left b (inv_nonneg.mpr pp.le)
    _ = C*(p:ℝ)^ε*M*(((U-L:ℕ):ℝ)+E) := by field_simp
    _ ≤ _ := by gcongr;exact Nat.sub_le ..

theorem hurwitz_unequal_rectangle {ε:ℝ} (ep:0<ε) :
    ∃ C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] (a:(ZMod p)ˣ) (H B V E K M L U:ℕ),
    B<p → E<p → M<p → U<p →
    ‖∑h∈Ioc H B,∑v∈Ioc V E,∑k∈Ioc K M,∑u∈Ioc L U,hurwitzFkmKernel a k h u v‖ ≤
       C*(p:ℝ)^ε*(M:ℝ)*((U:ℝ)+E) := by
  obtain ⟨C,c0,raw⟩:=discrepancy ep
  refine ⟨C+2,by positivity,fun p _ a H B V E K M L U bp eP mp up=>?_⟩
  have pp:=Nat.cast_pos (α:=ℝ).mpr (Fact.out:p.Prime).pos
  have p2 : (2:ℝ)≤p := by exact_mod_cast (Fact.out:p.Prime).two_le
  have pm : 0<(p:ℝ)-1 := by linarith
  let δ:ℂ:=(p:ℂ)⁻¹-((p:ℂ)-1)⁻¹
  have diff (h v k u:ℕ) : hurwitzFkmKernel a k h u v=hurwitzUnequalKernel a k h u v+δ := by
    unfold hurwitzFkmKernel hurwitzUnequalKernel δ;ring
  have de : δ=((-((p:ℝ)*((p:ℝ)-1))⁻¹:ℝ):ℂ) := by
    dsimp only [δ];push_cast
    have nzp:((p:ℂ)-1)≠0:=by exact_mod_cast pm.ne'
    have pz:(p:ℂ)≠0 := Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
    field_simp [nzp,pz];ring
  have dnorm : ‖δ‖ ≤ 2/((p:ℝ)*p) := by
    rw [de,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_inv,abs_mul,abs_of_pos pp,abs_of_pos pm,←one_div]
    rw [div_le_div_iff₀ (mul_pos pp pm) (mul_pos pp pp)]
    nlinarith only [mul_le_mul_of_nonneg_left p2 pp.le]
  have sizes : ‖∑_h∈Ioc H B,∑_v∈Ioc V E,∑_k∈Ioc K M,∑_u∈Ioc L U,δ‖ ≤ 2*(M:ℝ)*E := by
    simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc,norm_mul,Complex.norm_natCast]
    calc
      _ ≤ (p:ℝ)*((E:ℝ)*((M:ℝ)*((p:ℝ)*(2/((p:ℝ)*p))))) := by
        gcongr
        · exact (Nat.sub_le ..).trans bp.le
        · exact Nat.sub_le ..
        · exact Nat.sub_le ..
        · exact (Nat.sub_le ..).trans up.le
      _ = _ := by field_simp
  simp_rw [diff,sum_add_distrib]
  apply (norm_add_le ..).trans ((add_le_add (raw p a H B V E K M L U eP mp) sizes).trans _)
  have one:=Real.one_le_rpow (show 1≤(p:ℝ) by linarith) ep.le
  have b : 2*(M:ℝ)*E ≤ 2*(p:ℝ)^ε*(M:ℝ)*((U:ℝ)+E) := by
    calc
      _ = 2*(1:ℝ)*(M:ℝ)*(E:ℝ) := by ring
      _ ≤ _ := by gcongr;linarith [Nat.cast_nonneg (α:=ℝ) U]
  calc
    _ ≤ C*(p:ℝ)^ε*(M:ℝ)*((U:ℝ)+E)+2*(p:ℝ)^ε*(M:ℝ)*((U:ℝ)+E) := add_le_add_right b _
    _ = _ := by ring
end YoungWu
end

-- BadWindowSum
section
open Finset Real
open scoped Classical
namespace YoungWu

def hurwitzPhysicalBoxIndex (z : (ℕ×ℕ)×(ℕ×ℕ)) : (ℕ×ℕ)×(ℕ×ℕ) :=
  ((Nat.log 2 z.1.1,Nat.log 2 z.1.2),(Nat.log 2 z.2.1,Nat.log 2 z.2.2))

private theorem index_ray {p : ℕ} [Fact p.Prime] {T : ℝ} {z : ℕ×ℕ}
    (mem : z∈hurwitzUnitRays p (p^2)) (q : (p:ℝ)/T≤hurwitzRayArea z) :
    HurwitzWindowRayCell p T (2^(Nat.log 2 z.1)) (2^(Nat.log 2 z.2)) z := by
  obtain ⟨h,k,_,_⟩ := hurwitz_second_ray_facts (mem_filter.mp mem).1
  have upper (n : ℕ) : n≤2*2^(Nat.log 2 n) := by
    simpa only [pow_succ,mul_comm] using (Nat.lt_pow_succ_log_self (b:=2) (by decide) n).le
  exact ⟨mem,q,Nat.pow_log_le_self _ h.ne',upper _,Nat.pow_log_le_self _ k.ne',upper _⟩

theorem hurwitz_window_occupied_cells :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] {T : ℝ},1≤T → ∀ (S : Finset ((ℕ×ℕ)×(ℕ×ℕ)))
      (I : Finset ((ℕ×ℕ)×(ℕ×ℕ))), S⊆hurwitzRayPairs p (p^2) →
      (∀ z∈S,(p:ℝ)/T≤hurwitzRayArea z.1 ∧ (p:ℝ)/T≤hurwitzRayArea z.2) →
      (∀ z∈S,hurwitzPhysicalBoxIndex z∈I) → ∀ s t : Bool,
      (∑ z∈S,hurwitzPairAbsoluteWeight p s t z)≤C*(I.card:ℝ)*(1+log T)^2 := by
  obtain ⟨C,c0,B⟩ := hurwitz_bad_window_cell
  refine ⟨C,c0,?_⟩
  intro p _ T t1 S I sub cut into s t
  rw [←sum_fiberwise_of_maps_to (t:=I) into (hurwitzPairAbsoluteWeight p s t)]
  apply (sum_le_sum (g:=fun _ => C*(1+log T)^2) ?_).trans_eq (by simp;ring)
  intro i _
  apply B p t1 (H:=2^i.1.1) (K:=2^i.1.2) (J:=2^i.2.1) (L:=2^i.2.2) (by positivity) (by positivity) (by positivity) (by positivity)
  intro z hz
  obtain ⟨e,idx⟩ := mem_filter.mp hz
  obtain ⟨a,b⟩ := mem_product.mp (sub e)
  rw [←idx]
  exact ⟨index_ray a (cut z e).1,index_ray b (cut z e).2⟩

end YoungWu
end

-- ModularProjection
section
open Real MeasureTheory
open scoped Classical
namespace YoungWu

theorem hurwitz_modular_transpose {k l:ℝ} (kp:0<k) (lp:0<l) (m:ℝ) (s:Bool)
    {x X y Y:ℝ} (xx:x≤X) (yy:y≤Y):
    hurwitzNormalizedChord k l m s x X y Y =
      hurwitzNormalizedChord l k (if s then m else -m) s y Y x X:=by
  rw [hurwitz_chord_four_ramps kp lp m s x X y Y xx yy,
      hurwitz_chord_four_ramps lp kp _ s y Y x X yy xx]
  cases s
  · simp only [Bool.false_eq_true,ite_false]
    have neg (h j:ℝ):max 0 (k*j-(-m+l*h))=
        max 0 (l*h-(m+k*j))-(l*h-(m+k*j)):=by
      rw [show k*j-(-m+l*h)= -(l*h-(m+k*j)) by ring]
      generalize l*h-(m+k*j)=z
      rcases le_total 0 z with u|u
      · rw [max_eq_right u,max_eq_left (neg_nonpos.mpr u),sub_self]
      · rw [max_eq_left u,max_eq_right (neg_nonneg.mpr u),zero_sub]
    simp_rw [neg];ring
  · simp only [ite_true]
    have eq (h j:ℝ):k*j-(m+l*(-h))=l*h-(m+k*(-j)):=by ring
    simp_rw [eq];ring

noncomputable def hurwitzModularPartner (k l m:ℝ) (s:Bool) (j:ℝ):ℝ:=
  (m+(if s then -(k*j) else k*j))/l

theorem hurwitz_modular_partner_continuous (k l m:ℝ) (s:Bool):
    Continuous (hurwitzModularPartner k l m s):=by
  unfold hurwitzModularPartner
  cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem hurwitz_modular_projection {k l:ℝ} (kp:0<k) (lp:0<l) (m:ℝ) (s:Bool)
    {x X y Y:ℝ} (xx:x≤X) (yy:y≤Y):
    hurwitzNormalizedChord k l m s x X y Y =
      (∫j in Set.Ioc y Y,
         ((hurwitzModularPartner k l m s)⁻¹'Set.Ioc x X).indicator (fun _:ℝ=> (1:ℝ)) j)/l:=by
  have eq:hurwitzChordPartner l k (if s then m else -m) s=hurwitzModularPartner k l m s:=by
    ext j;cases s <;> simp [hurwitzChordPartner,hurwitzModularPartner] <;> ring
  have meas:MeasurableSet ((hurwitzModularPartner k l m s)⁻¹'Set.Ioc x X):=
    (hurwitz_modular_partner_continuous ..).measurable measurableSet_Ioc
  rw [hurwitz_modular_transpose kp lp m s xx yy,hurwitzNormalizedChord,
    ←hurwitz_chord_domain_volume lp kp,hurwitzChordDomain,eq,
    integral_indicator meas,Measure.restrict_restrict meas,Set.inter_comm,setIntegral_const,smul_eq_mul,mul_one]

end YoungWu
end

-- ModularProgression
section
open Real Finset MeasureTheory
open scoped Classical
namespace YoungWu

theorem hurwitz_modular_ordinate_count {p l:ℝ} (pp:0<p) (lp:0<l) {r:ℕ} (rp:0<r)
    (k j:ℝ) (s:Bool) {x X:ℝ} (xx:x≤X) (S:Finset ℤ)
    (cover:∀n:ℤ,n≠0 → hurwitzModularPartner k l (p*n) s j∈Set.Ioc x X → n∈S):
    |(((S.filter (fun n:ℤ=>r∣n.natAbs ∧ hurwitzModularPartner k l (p*n) s j∈Set.Ioc x X)).card:ℝ)-
      (X-x)*l/(p*r))|≤3:=by
  let Q (n:ℤ):=r∣n.natAbs ∧ hurwitzModularPartner k l (p*n) s j∈Set.Ioc x X
  let U:=S.filter Q
  let V:=(insert 0 S).filter Q
  have sub:U⊆V:=filter_subset_filter Q (subset_insert ..)
  have top:V⊆insert 0 U:=by
    intro n hn;obtain ⟨h,hq⟩:=mem_filter.mp hn
    rcases mem_insert.mp h with h|h
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨h,hq⟩))
  have cu:(U.card:ℝ)≤V.card:=by exact_mod_cast card_le_card sub
  have cv:(V.card:ℝ)≤U.card+1:=by exact_mod_cast (card_le_card top).trans (card_insert_le ..)
  let f (n:ℤ):=n/(r:ℤ)
  let T:=V.image f
  have ri:(r:ℤ)≠0:=by exact_mod_cast rp.ne'
  have scale (n:ℤ) (hn:n∈V):(r:ℤ)*f n=n:=by
    apply Int.mul_ediv_cancel'
    exact Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast];exact (mem_filter.mp hn).2.1)
  have card:T.card=V.card:=by
    apply card_image_of_injOn
    intro u hu v hv h
    exact (scale u hu).symm.trans ((congrArg ((r:ℤ)*·) h).trans (scale v hv))
  let c:ℝ:=if s then -(k*j) else k*j
  let a:ℝ:=(x*l-c)/(p*r)
  let b:ℝ:=(X*l-c)/(p*r)
  have pr:0<p*r:=by positivity
  have rel (t:ℤ):hurwitzModularPartner k l (p*((r:ℤ)*t:ℤ)) s j∈Set.Ioc x X ↔ a<(t:ℝ) ∧ (t:ℝ)≤b:=by
    change x<(p*((r:ℤ)*t:ℤ)+c)/l ∧ (p*((r:ℤ)*t:ℤ)+c)/l≤X ↔ _
    dsimp only [a,b];push_cast
    rw [lt_div_iff₀ lp,div_le_iff₀ lp,div_lt_iff₀ pr,le_div_iff₀ pr]
    constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith only [h,g]
  have outer (t:ℤ) (ht:t∈T):a≤(t:ℝ) ∧ (t:ℝ)≤b:=by
    obtain ⟨n,hn,rfl⟩:=mem_image.mp ht
    have u:=(rel (f n)).mp (by rw [scale n hn];exact (mem_filter.mp hn).2.2)
    exact ⟨u.1.le,u.2⟩
  have inner (t:ℤ) (u:a<(t:ℝ)) (v:(t:ℝ)<b):t∈T:=by
    have h:=(rel t).mpr ⟨u,v.le⟩
    have w:(r:ℤ)*t∈insert 0 S:=by
      by_cases z:(r:ℤ)*t=0
      · exact mem_insert.mpr (Or.inl z)
      · exact mem_insert.mpr (Or.inr (cover _ z h))
    have dv:r∣((r:ℤ)*t).natAbs:=by rw [Int.natAbs_mul,Int.natAbs_natCast];exact dvd_mul_right ..
    exact mem_image.mpr ⟨(r:ℤ)*t,mem_filter.mpr ⟨w,dv,h⟩,Int.mul_ediv_cancel_left _ ri⟩
  have len:max 0 (b-a)=(X-x)*l/(p*r):=by
    have eq:b-a=(X-x)*l/(p*r):=by dsimp only [b,a];ring
    rw [eq,max_eq_right (div_nonneg (mul_nonneg (sub_nonneg.mpr xx) lp.le) pr.le)]
  have cnt:=hurwitz_interval_parameter_discrepancy T outer inner
  rw [card,len,abs_le] at cnt
  change |(U.card:ℝ)-(X-x)*l/(p*r)|≤3
  rw [abs_le];constructor <;> linarith only [cu,cv,cnt]

end YoungWu
end

-- CriticalHardBox
section
open Real Finset MeasureTheory
open scoped Classical
namespace YoungWu

private theorem fiber (h A B:ℕ) (hp:0<h) (w:ℤ):
    (∑y∈Ioc A B,if (h:ℤ)*y=w then (1:ℝ) else 0)=
      if (h:ℤ)∣w ∧ (h:ℤ)*A<w ∧ w≤(h:ℤ)*B then 1 else 0:=by
  have hi:0<(h:ℤ):=by exact_mod_cast hp
  have eq (y:ℕ) (hy:y∈Ioc A B) (e:(h:ℤ)*y=w):(h:ℤ)∣w ∧ (h:ℤ)*A<w ∧ w≤(h:ℤ)*B:=by
    rw [←e];exact ⟨dvd_mul_right ..,mul_lt_mul_of_pos_left (by exact_mod_cast (mem_Ioc.mp hy).1) hi,
      mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_Ioc.mp hy).2) hi.le⟩
  split_ifs with test
  · obtain ⟨⟨y,rfl⟩,lo,up⟩:=test
    have yl:= (mul_lt_mul_iff_right₀ hi).mp lo
    have yu:= (mul_le_mul_iff_right₀ hi).mp up
    have cast:(y.toNat:ℤ)=y:=Int.toNat_of_nonneg (by omega)
    have code (v:ℕ): (h:ℤ)*v=(h:ℤ)*y ↔ v=y.toNat:=by rw [mul_right_inj' hi.ne'];omega
    simp_rw [code];simp [show y.toNat∈Ioc A B from mem_Ioc.mpr ⟨by omega,by omega⟩]
  · apply sum_eq_zero;intro y hy;exact ite_eq_right (fun e=>test (eq y hy e))

private theorem ordinates (L U:ℕ) (lu:L≤U) (g:ℕ→ℝ):
    (∑v∈Ioc L U,g v)=(∑v∈Icc 1 U,g v)-(∑v∈Icc 1 L,g v):=by
  have w:=sum_Ioc_consecutive g (Nat.zero_le L) lu
  rw [←Icc_add_one_left_eq_Ioc (a:=0),←Icc_add_one_left_eq_Ioc (a:=0)] at w
  simp only [Nat.zero_add] at w
  linarith only [w]

end YoungWu
end

-- ModularStrip
section
open Real Finset
open scoped Classical
namespace YoungWu
open private upper_iff from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part003SwitchedDivisorRectangle


noncomputable def hurwitzModularError (q:ℕ) (c:ℤ) (i v:ℕ):ℝ:=
  if i.Coprime q then ((if (i:ZMod q)*v=(c:ZMod q) then 1 else 0) - 1/(q:ℝ)) else 0

private theorem prefix_error {ε:ℝ} (ee:0<ε):
    ∃C:ℝ,0<C ∧ ∀(q:ℕ) [NeZero q] (c t:ℤ) (a b u J L:ℕ),a≤b→b≤a+J*L→L≤q→
    |∑i∈Ioc a b,∑v∈Icc 1 u,if (i:ℤ)*v≤t then hurwitzModularError q c i v else 0|≤
      J*(C*(q:ℝ)^(1/2+ε:ℝ)*sqrt (q.gcd c.natAbs:ℝ))+(L:ℝ)*u/q:=by
  obtain ⟨C,cp,h⟩:=hurwitz_critical_physical_prefix ee
  refine ⟨C,cp,?_⟩
  intro q _ c t a b u J L ab bj lq
  apply le_trans _ (h q c t a b u J L ab bj lq)
  apply le_of_eq
  congr 1
  rw [←sum_sub_distrib]
  apply sum_congr rfl;intro i hi
  have ip:=Nat.zero_lt_of_lt (mem_Ioc.mp hi).1
  by_cases co:i.Coprime q
  · have filt:(Icc 1 u).filter (fun v:ℕ=>(i:ℤ)*v≤t)=Icc 1 (hurwitzCriticalUpper u t i):=by
      ext v;by_cases vp:0<v
      · simp only [mem_filter,mem_Icc,upper_iff ip vp,show 1≤v from vp,true_and]
      · have z:v=0:=by omega
        simp [z]
    have id:hurwitzCriticalColumnMean q i (hurwitzCriticalUpper u t i)=
        ∑v∈Icc 1 u,if (i:ℤ)*v≤t then 1/(q:ℝ) else 0:=by
      rw [←sum_filter,filt,sum_const,nsmul_eq_mul]
      rw [hurwitzCriticalColumnMean,ite_eq_left co];simp [div_eq_mul_inv]
    rw [id,←sum_sub_distrib]
    apply sum_congr rfl;intro v _
    simp only [hurwitzModularError, ite_eq_left co,and_iff_right co]
    by_cases hv:(i:ℤ)*v≤t <;> simp [hv]
  · simp [hurwitzModularError,hurwitzCriticalColumnMean,co]

theorem hurwitz_modular_strip {ε:ℝ} (ee:0<ε):
    ∃C:ℝ,0<C ∧ ∀(q:ℕ) [NeZero q] (c lo hi:ℤ) (a b r u J L:ℕ),
    lo≤hi → r≤u → a≤b → b≤a+J*L → L≤q →
    |∑i∈Ioc a b,∑v∈Ioc r u,
      if lo<(i:ℤ)*v ∧ (i:ℤ)*v≤hi then hurwitzModularError q c i v else 0|≤
      4*(J*(C*(q:ℝ)^(1/2+ε:ℝ)*sqrt (q.gcd c.natAbs:ℝ))+(L:ℝ)*u/q):=by
  obtain ⟨C,cp,h⟩:=prefix_error ee
  refine ⟨C,cp,?_⟩
  intro q _ c lo hi a b r u J L ord ru ab bj lq
  let F (i v:ℕ) (t:ℤ):ℝ:=if (i:ℤ)*v≤t then hurwitzModularError q c i v else 0
  let E (t:ℤ) (w:ℕ):=∑i∈Ioc a b,∑v∈Icc 1 w,F i v t
  let B:ℝ:=J*(C*(q:ℝ)^(1/2+ε:ℝ)*sqrt (q.gcd c.natAbs:ℝ))+(L:ℝ)*u/q
  have bound (t:ℤ) (w:ℕ) (hw:w≤u):|E t w|≤B:=by
    apply (h q c t a b w J L ab bj lq).trans
    dsimp only [B];gcongr
  have eq (i v:ℕ):(if lo<(i:ℤ)*v ∧ (i:ℤ)*v≤hi then hurwitzModularError q c i v else 0)=
      F i v hi-F i v lo:=by
    dsimp only [F]
    by_cases hl:(i:ℤ)*v≤lo
    · simp [hl,hl.trans ord,not_lt.mpr hl]
    · simp [hl,lt_of_not_ge hl]
  simp_rw [eq,sum_sub_distrib,ordinates r u ru,sum_sub_distrib]
  change |(E hi u-E hi r)-(E lo u-E lo r)|≤4*B
  apply (abs_sub ..).trans
  apply (add_le_add (abs_sub ..) (abs_sub ..)).trans
  linarith only [bound hi u le_rfl,bound hi r ru,bound lo u le_rfl,bound lo r ru]

end YoungWu
end

-- ModularChord
section
open Real Finset
open scoped Classical
namespace YoungWu
open private int_window from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part022SignedRayDecay

def hurwitzModularWindow (q d i:ℕ) (m:ℤ) (s:Bool) (x X:ℕ) (v:ℕ):Prop:=
  let w:=m-(i:ℤ)*hurwitzDetSign s v
  (q:ℤ)*x<(d:ℤ)*w ∧ (d:ℤ)*w≤(q:ℤ)*X

noncomputable def hurwitzModularOrdinates (q d e i:ℕ) (m:ℤ) (s:Bool) (x X y Y:ℕ):Finset ℕ:=
  (Ioc (y/e) (Y/e)).filter (hurwitzModularWindow q d i m s x X)

theorem hurwitz_modular_chord {q d e i g:ℕ} (qp:0<q) (dp:0<d) (ep:0<e) (ip:0 < i) (gp:0<g)
    (m:ℤ) (s:Bool) (x X y Y:ℕ):
    let k:=d*g*i
    let l:=e*g*q
    let n:=((d*e*g:ℕ):ℤ)*m
    |((hurwitzModularOrdinates q d e i m s x X y Y).card:ℝ)/q-
      (g:ℝ)*hurwitzDeterminantLength k l n s x X y Y/k|≤2/(q:ℝ):=by
  intro k l n
  have qr:0<(q:ℝ):=by exact_mod_cast qp
  have kp:0<(k:ℝ):=by dsimp only [k];positivity
  have lp:0<(l:ℝ):=by dsimp only [l];positivity
  let W:=hurwitzModularOrdinates q d e i m s x X y Y
  let r (v:ℤ):= -(hurwitzDetSign s v)
  have rr (t:ℤ):r (r t)=t:=by cases s <;> simp [r,hurwitzDetSign]
  let f (v:ℕ):=r v
  have fi:Function.Injective f:=by
    intro a b h
    have u:=congrArg r h
    dsimp only [f] at u;rw [rr,rr] at u;exact_mod_cast u
  let T:=W.image f
  let h (t:ℤ):=(d:ℝ)*((m:ℝ)+(i:ℝ)*t)/q
  let j (t:ℤ):=(e:ℤ)*r t
  have line (t:ℤ):(l:ℝ)*h t+(if s then (k:ℝ)*(j t:ℝ) else -((k:ℝ)*(j t:ℝ)))=(n:ℝ):=by
    cases s <;> simp [k,l,n,h,j,r,hurwitzDetSign] <;> field_simp <;> ring
  have xw (t:ℤ):((x:ℝ)<h t ∧ h t≤X) ↔
      ((q:ℤ)*x<(d:ℤ)*(m+(i:ℤ)*t) ∧ (d:ℤ)*(m+(i:ℤ)*t)≤(q:ℤ)*X):=by
    dsimp only [h];rw [lt_div_iff₀ qr,div_le_iff₀ qr,mul_comm (x:ℝ),mul_comm (X:ℝ)]
    norm_cast
  have mem (t:ℤ): t∈T ↔ (x:ℝ)<h t ∧ h t≤X ∧ (y:ℝ)<(j t:ℝ) ∧ (j t:ℝ)≤Y:=by
    rw [←and_assoc,xw]
    have ey:((y:ℝ)<(j t:ℝ) ∧ (j t:ℝ)≤Y) ↔ 0≤r t ∧ (r t).toNat∈Ioc (y/e) (Y/e):=by
      apply Iff.trans _ (int_window ep y Y (r t))
      dsimp only [j];norm_cast
    rw [ey]
    constructor
    · intro ht
      obtain ⟨v,hv,rfl⟩:=mem_image.mp ht
      obtain ⟨wv,xv⟩:=mem_filter.mp hv
      dsimp only [f];rw [rr, Int.toNat_natCast]
      refine ⟨?_,Int.natCast_nonneg _,wv⟩
      simpa only [hurwitzModularWindow,r,mul_neg,←sub_eq_add_neg] using xv
    · rintro ⟨hx,rt,wv⟩
      have id:((r t).toNat:ℤ)=r t:=Int.toNat_of_nonneg rt
      refine mem_image.mpr ⟨(r t).toNat,mem_filter.mpr ⟨wv,?_⟩,?_⟩
      · have rt':hurwitzDetSign s (r t)= -t:=by cases s <;> simp [r,hurwitzDetSign]
        simpa only [hurwitzModularWindow,id,rt',mul_neg,sub_neg_eq_add] using hx
      · dsimp only [f];rw [id,rr]
  let a:=hurwitzDeterminantLower k l n x y Y s
  let b:=hurwitzDeterminantUpper k l n X y Y s
  let step:ℝ:=(d:ℝ)*i/q
  let z:ℝ:=(d:ℝ)*m/q
  let lo:ℝ:=(a-z)/step
  let hi:ℝ:=(b-z)/step
  have sp:0<step:=by dsimp only [step];positivity
  have aff (t:ℤ):h t=z+step*t:=by dsimp only [z,step,h];ring
  have outer (t:ℤ) (mt:t∈T):lo≤(t:ℝ) ∧ (t:ℝ)≤hi:=by
    have u: a≤h t ∧ h t≤b:=(hurwitz_determinant_projection kp lp s (line t) x X y Y).1 ((mem t).mp mt)
    rw [aff] at u
    refine ⟨(div_le_iff₀ sp).mpr ?_,(le_div_iff₀ sp).mpr ?_⟩ <;> linarith only [u]
  have inner (t:ℤ) (ht:lo<(t:ℝ)) (th:(t:ℝ)<hi):t∈T:=by
    have v:=(div_lt_iff₀ sp).mp ht;have u:=(lt_div_iff₀ sp).mp th
    apply (mem t).mpr
    apply (hurwitz_determinant_projection kp lp s (line t) x X y Y).2
    change a<h t ∧ h t<b
    rw [aff];constructor <;> linarith only [v,u]
  have cnt:=hurwitz_interval_parameter_discrepancy T outer inner
  have len:max 0 (hi-lo)=hurwitzDeterminantLength k l n s x X y Y/step:=by
    change max 0 ((b-z)/step-(a-z)/step)=max 0 (b-a)/step
    rw [←sub_div,show b-z-(a-z)=b-a by ring,←max_div_div_right sp.le,zero_div]
  rw [len,show T.card=W.card from card_image_of_injective W fi] at cnt
  have id:(g:ℝ)*hurwitzDeterminantLength k l n s x X y Y/k=
      hurwitzDeterminantLength k l n s x X y Y/step/q:=by
    generalize hurwitzDeterminantLength k l n s x X y Y=L
    dsimp only [k,step];push_cast;field_simp
  rw [id,←sub_div,abs_div,abs_of_pos qr]
  exact div_le_div_of_nonneg_right cnt qr.le

end YoungWu
end

-- ModularLayer
section
open Real Finset
open scoped Classical
namespace YoungWu
open private int_window from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part022SignedRayDecay


noncomputable def hurwitzModularResidual (q d e g i:ℕ) (m:ℤ) (s:Bool) (x X y Y:ℕ):ℝ:=
  if i.Coprime q then
    ((hurwitzReducedDeterminantPoints i q d e m s x X y Y).card:ℝ)-
      (g:ℝ)*hurwitzDeterminantLength (d*g*i:ℕ) (e*g*q:ℕ) (((d*e*g:ℕ):ℤ)*m:ℤ) s x X y Y/(d*g*i:ℕ)
  else 0

private theorem fiber_window {q d:ℕ} (qp:0<q) (dp:0<d) (x X:ℕ) (w:ℤ):
    (∑h∈Ioc (x/d) (X/d),if (q:ℤ)*h=w then (1:ℝ) else 0)=
      if (q:ℤ)∣w ∧ (q:ℤ)*x<(d:ℤ)*w ∧ (d:ℤ)*w≤(q:ℤ)*X then 1 else 0:=by
  rw [fiber q _ _ qp]
  by_cases dv:(q:ℤ)∣w
  · obtain ⟨t,rfl⟩:=dv
    have qi:0<(q:ℤ):=by exact_mod_cast qp
    have eq: (d:ℤ)*((q:ℤ)*t)=(q:ℤ)*((d:ℤ)*t):=by ring
    simp only [eq,mul_lt_mul_iff_right₀ qi,mul_le_mul_iff_right₀ qi,int_window dp x X t,mem_Ioc]
    have iff:((x/d:ℕ):ℤ)<t ∧ t≤(X/d:ℕ) ↔ 0≤t ∧ x/d<t.toNat ∧ t.toNat≤X/d:=by
      generalize x/d=A;generalize X/d=B;omega
    simp only [iff]
  · simp [dv]

private theorem residue_window (q i v:ℕ) (m:ℤ) (s:Bool):
    (q:ℤ)∣m-(i:ℤ)*hurwitzDetSign s v ↔ (i:ZMod q)*v=((hurwitzDetSign s m:ℤ):ZMod q):=by
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  cases s <;> simp only [hurwitzDetSign,Bool.false_eq_true,ite_true,ite_false,
     Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_natCast] <;> constructor <;> intro h <;>
     first | linear_combination h | linear_combination -h

private theorem card_window {q d:ℕ} (qp:0<q) (dp:0<d) (e i:ℕ) (m:ℤ) (s:Bool) (x X y Y:ℕ):
    ((hurwitzReducedDeterminantPoints i q d e m s x X y Y).card:ℝ)=
      ∑v∈hurwitzModularOrdinates q d e i m s x X y Y,
         if (i:ZMod q)*v=((hurwitzDetSign s m:ℤ):ZMod q) then (1:ℝ) else 0:=by
  let P:=fun z:ℕ×ℕ=>(q:ℤ)*z.1+(i:ℤ)*hurwitzDetSign s z.2=m
  have eq:((hurwitzReducedDeterminantPoints i q d e m s x X y Y).card:ℝ)=
      ∑z∈(Ioc (x/d) (X/d))×ˢ(Ioc (y/e) (Y/e)),if P z then (1:ℝ) else 0:=by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl
  rw [eq,sum_product,sum_comm,hurwitzModularOrdinates,sum_filter]
  apply sum_congr rfl;intro v _
  dsimp only [P]
  simp_rw [←eq_sub_iff_add_eq]
  rw [fiber_window qp dp]
  by_cases hv:hurwitzModularWindow q d i m s x X v
  · rw [ite_eq_left hv]
    dsimp only [hurwitzModularWindow] at hv
    simp only [residue_window,and_iff_left hv]
  · rw [ite_eq_right hv]
    exact ite_eq_right (fun h=>hv h.2)

private theorem residual_window {q d e g i:ℕ} (qp:0<q) (dp:0<d) (ep:0<e) (gp:0<g) (ip:0 < i)
    (m:ℤ) (s:Bool) (x X y Y:ℕ):
    |hurwitzModularResidual q d e g i m s x X y Y -
      (∑v∈Ioc (y/e) (Y/e),if hurwitzModularWindow q d i m s x X v then
        hurwitzModularError q (hurwitzDetSign s m) i v else 0)| ≤ 2/(q:ℝ):=by
  by_cases u:i.Coprime q
  · rw [hurwitzModularResidual,ite_eq_left u,←sum_filter,card_window qp dp]
    simp only [hurwitzModularError,ite_eq_left u,sum_sub_distrib,sum_const,nsmul_eq_mul,
      hurwitzModularOrdinates]
    have h:=hurwitz_modular_chord qp dp ep ip gp m s x X y Y
    simp only [hurwitzModularOrdinates] at h
    convert h using 2
    ring
  · simp [hurwitzModularResidual,hurwitzModularError,u];positivity

private theorem hard_cuts {q d:ℕ} (dp:0<d) (m:ℤ) (s:Bool) (x X:ℕ) (xx:x≤X):
    ∃lo hi:ℤ,lo≤hi ∧ ∀i v:ℕ,hurwitzModularWindow q d i m s x X v ↔ lo<(i:ℤ)*v ∧ (i:ℤ)*v≤hi:=by
  let A:ℤ:=(q:ℤ)*x/d
  let B:ℤ:=(q:ℤ)*X/d
  have di:0<(d:ℤ):=by exact_mod_cast dp
  have ab:A≤B:=by
    apply (Int.le_ediv_iff_mul_le di).mpr
    apply le_trans ((Int.le_ediv_iff_mul_le di).mp (le_refl A))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast xx) (by positivity)
  have wind (w:ℤ):((q:ℤ)*x<(d:ℤ)*w ∧ (d:ℤ)*w≤(q:ℤ)*X) ↔ A<w ∧ w≤B:=by
    dsimp only [A,B];rw [Int.ediv_lt_iff_lt_mul di,Int.le_ediv_iff_mul_le di,mul_comm w]
  cases s
  · refine ⟨A-m,B-m,by omega,fun i v=>?_⟩
    simp only [hurwitzModularWindow,wind,hurwitzDetSign,Bool.false_eq_true,ite_false,mul_neg]
    omega
  · refine ⟨m-B-1,m-A-1,by omega,fun i v=>?_⟩
    simp only [hurwitzModularWindow,wind,hurwitzDetSign,ite_true]
    omega

theorem hurwitz_modular_layer {ε:ℝ} (ee:0<ε):
    ∃C:ℝ,0<C ∧ ∀(q d e g:ℕ),0<q → 0<d → 0<e → 0<g → ∀(m:ℤ) (s:Bool) (a b x X y Y J L:ℕ),
    x≤X → y≤Y → a≤b → b≤a+J*L → L≤q →
    |∑i∈Ioc a b,hurwitzModularResidual q d e g i m s x X y Y|≤
      4*(J*(C*(q:ℝ)^(1/2+ε:ℝ)*sqrt (q.gcd m.natAbs:ℝ))+(L:ℝ)*(Y/e:ℕ)/q)+(b-a:ℕ)*(2/(q:ℝ)):=by
  obtain ⟨C,cp,h⟩:=hurwitz_modular_strip ee
  refine ⟨C,cp,?_⟩
  intro q d e g qp dp ep gp m s a b x X y Y J L xx yy ab bj lq
  have :NeZero q:=⟨qp.ne'⟩
  obtain ⟨lo,hi,ord,eq⟩:=hard_cuts (q:=q) dp m s x X xx
  have absid:(hurwitzDetSign s m).natAbs=m.natAbs:=by cases s <;> simp [hurwitzDetSign]
  have H:=h q (hurwitzDetSign s m) lo hi a b (y/e) (Y/e) J L ord (Nat.div_le_div_right yy) ab bj lq
  rw [absid] at H
  have tri (a b:ℝ):|a|≤|b|+|a-b|:=by simpa using (abs_add_le b (a-b))
  refine le_trans (tri _ _) (add_le_add H ?_)
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (show (∑_i∈Ioc a b,2/(q:ℝ))=(b-a:ℕ)*(2/(q:ℝ)) by rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]).le
  apply sum_le_sum;intro i hi'
  have z:=residual_window qp dp ep gp (Nat.zero_lt_of_lt (mem_Ioc.mp hi').1) m s x X y Y
  simp_rw [eq] at z
  exact z

end YoungWu
end

-- ModularPrimitive
section
open Real Finset
open scoped Classical
namespace YoungWu

noncomputable def hurwitzModularPrimeError (p k l:ℕ) (n:ℤ) (s:Bool) (x X y Y:ℕ):ℝ:=
  ((hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s x X y Y).card:ℝ)-
    hurwitzDeterminantDensity n.natAbs k l*hurwitzDeterminantLength k l (((p:ℤ)*n:ℤ):ℝ) s x X y Y/k

def hurwitzModularIntercept (p d e g:ℕ) (n:ℤ):ℤ:=(p:ℤ)*(n/((d*e*g:ℕ):ℤ))

noncomputable def hurwitzModularTerm (p k l:ℕ) (n:ℤ) (s:Bool) (x X y Y d e g:ℕ):ℝ:=
  (ArithmeticFunction.moebius d:ℝ)*(ArithmeticFunction.moebius e:ℝ)*
    hurwitzModularResidual (l/(e*g)) d e g (k/(d*g)) (hurwitzModularIntercept p d e g n) s x X y Y

private theorem exact_layer {p k l d e:ℕ} (hp:p.Prime) (uk:¬p∣k) (ul:¬p∣l)
    (kp:0<k) (lp:0<l) (dk:d∣k) (el:e∣l) (n:ℤ) (s:Bool) (x X y Y:ℕ):
    let g:=(k/d).gcd (l/e)
    let L:=hurwitzDeterminantLength k l (((p:ℤ)*n:ℤ):ℝ) s x X y Y
    let c:=(ArithmeticFunction.moebius d:ℝ)*(ArithmeticFunction.moebius e:ℝ)
    c*(∑h∈Ioc (x/d) (X/d),∑j∈Ioc (y/e) (Y/e),
        if hurwitzDeterminantForm k l s (d*h) (e*j)=(p:ℤ)*n then (1:ℝ) else 0)-
      (if d*e*g∣n.natAbs then c*g else 0)*L/k=
      if d*e*g∣n.natAbs then hurwitzModularTerm p k l n s x X y Y d e g else 0:=by
  intro g L c
  let i:=k/(d*g)
  let q:=l/(e*g)
  let D:=d*e*g
  have dp:=Nat.pos_of_dvd_of_pos dk kp
  have ep:=Nat.pos_of_dvd_of_pos el lp
  have gp:0<g:=Nat.gcd_pos_of_pos_left _ (Nat.div_pos (Nat.le_of_dvd kp dk) dp)
  have dg:0<D:=Nat.mul_pos (Nat.mul_pos dp ep) gp
  have ki:d*g*i=k:=by
    dsimp only [i];rw [←Nat.div_div_eq_div_mul,mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),Nat.mul_div_cancel' dk]
  have lq:e*g*q=l:=by
    dsimp only [q];rw [←Nat.div_div_eq_div_mul,mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right ..),Nat.mul_div_cancel' el]
  have iq:i.Coprime q:=by
    dsimp only [i,q];rw [←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul]
    exact Nat.coprime_div_gcd_div_gcd gp
  have f (h j:ℕ):hurwitzDeterminantForm k l s (d*h) (e*j)=
      (D:ℤ)*((q:ℤ)*h+(i:ℤ)*hurwitzDetSign s j):=by
    unfold hurwitzDeterminantForm
    rw [←ki,←lq];dsimp only [D];cases s <;> simp [hurwitzDetSign] <;> ring
  by_cases compat:D∣n.natAbs
  · have dc:(D:ℤ)∣n:=Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using compat)
    let m:=hurwitzModularIntercept p d e g n
    have eq:(D:ℤ)*m=(p:ℤ)*n:=by
      change (D:ℤ)*((p:ℤ)*(n/D))=_
      rw [mul_left_comm,Int.mul_ediv_cancel' dc]
    have hit (h j:ℕ):hurwitzDeterminantForm k l s (d*h) (e*j)=(p:ℤ)*n ↔
        (q:ℤ)*h+(i:ℤ)*hurwitzDetSign s j=m:=by
      rw [f,←eq];exact mul_right_inj' (by exact_mod_cast dg.ne')
    rw [ite_eq_left compat,ite_eq_left compat]
    simp_rw [hit]
    rw [←sum_product (f:=fun z:ℕ×ℕ=>if (q:ℤ)*z.1+(i:ℤ)*hurwitzDetSign s z.2=m then (1:ℝ) else 0),
      ←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    change c*((hurwitzReducedDeterminantPoints i q d e m s x X y Y).card:ℝ)-c*g*L/k=
      c*hurwitzModularResidual q d e g i m s x X y Y
    rw [hurwitzModularResidual,ite_eq_left iq,ki,lq,eq]
    dsimp only [L];ring
  · rw [ite_eq_right compat,ite_eq_right compat]
    have miss (h j:ℕ):hurwitzDeterminantForm k l s (d*h) (e*j)≠(p:ℤ)*n:=by
      intro eq
      have dvd:(D:ℤ)∣(p:ℤ)*n:=⟨_,eq.symm.trans (f h j)⟩
      apply compat
      apply (hurwitz_determinant_conductor_dvd hp uk ul dk el).mp
      simpa only [Int.natAbs_natCast,Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr dvd
    simp [miss]

theorem hurwitz_modular_primitive {p k l:ℕ} (hp:p.Prime) (uk:¬p∣k) (ul:¬p∣l)
    (kp:0<k) (lp:0<l) {n:ℤ} (np:0<n.natAbs) (s:Bool) (x X y Y:ℕ):
    hurwitzModularPrimeError p k l n s x X y Y=
      ∑z∈(hurwitzDeterminantTriples n.natAbs).filter (hurwitzDeterminantHit k l),
        hurwitzModularTerm p k l n s x X y Y z.2.1 z.2.2 (hurwitzDeterminantG z):=by
  let f (h j:ℕ):ℝ:=if hurwitzDeterminantForm k l s h j=(p:ℤ)*n then 1 else 0
  have cnt:((hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s x X y Y).card:ℝ)=
      ∑h∈(Ioc x X).filter (fun h=>h.Coprime k),∑j∈(Ioc y Y).filter (fun j=>j.Coprime l),f h j:=by
    rw [←sum_product (f:=fun z:ℕ×ℕ=>f z.1 z.2)];dsimp only [f]
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl
  rw [←hurwitz_modular_reindex np kp lp (hurwitzModularTerm p k l n s x X y Y),
    hurwitzModularPrimeError,cnt,hurwitz_primitive_rectangle_moebius kp lp,hurwitzDeterminantDensity]
  simp_rw [sum_mul,sum_div]
  rw [←sum_sub_distrib]
  apply sum_congr rfl;intro d hd
  rw [←sum_sub_distrib]
  apply sum_congr rfl;intro e he
  exact exact_layer hp uk ul kp lp (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp he).1 n s x X y Y

end YoungWu
end

-- ModularStripe
section
open Finset Real
open scoped Classical
namespace YoungWu

theorem hurwitz_modular_gcd {p q d e g:ℕ} (hp:p.Prime) (qp:0<q) (pq:q<p)
    {n:ℤ} (np:0<n.natAbs) (dn:d*e*g∣n.natAbs):
    q.gcd (hurwitzModularIntercept p d e g n).natAbs≤n.natAbs:=by
  let D:=d*e*g
  have dc:(D:ℤ)∣n:=Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using dn)
  let t:=n/(D:ℤ)
  have eq:D*t.natAbs=n.natAbs:=by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs (Int.mul_ediv_cancel' dc)
  have tp:0<t.natAbs:=Nat.pos_of_ne_zero (fun z=>by rw [z,mul_zero] at eq;omega)
  have cn:(hurwitzModularIntercept p d e g n).natAbs=p*t.natAbs:=by
    rw [hurwitzModularIntercept,Int.natAbs_mul,Int.natAbs_natCast]
  have cop:=hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt qp pq)
  rw [cn,Nat.mul_comm p t.natAbs,cop.gcd_mul_right_cancel_right]
  exact (Nat.gcd_le_right _ tp).trans (Nat.le_of_dvd np ⟨D,by rw [mul_comm,eq]⟩)

private theorem quotient (n d:ℕ) (dp:0<d):((n/d:ℕ):ℝ)≤n/(d:ℝ):=by
  rw [le_div_iff₀ (show (0:ℝ)<d by exact_mod_cast dp)]
  exact_mod_cast Nat.div_mul_le_self n d

theorem hurwitz_modular_stripes {b a Y l q d e g N J:ℕ} (dp:0<d) (ep:0<e)
    (gp:0<g) (qp:0<q) (eq:e*g*q=l) (eg:e*g≤N) (jp:0<J) (width:b*N≤J*l):
    ∃L:ℕ,b/(d*g)≤a/(d*g)+J*L ∧ L≤q ∧
       (L:ℝ)*(Y/e:ℕ)/q≤(b:ℝ)*Y/(J*l:ℕ)+(Y:ℝ)*N/l ∧
       ((b/(d*g)-a/(d*g):ℕ):ℝ)*(2/q)≤2*(b:ℝ)*N/l:=by
  have lp:0<l:=eq ▸ Nat.mul_pos (Nat.mul_pos ep gp) qp
  have jr:0<(J:ℝ):=by exact_mod_cast jp
  have qr:0<(q:ℝ):=by exact_mod_cast qp
  have lr:0<(l:ℝ):=by exact_mod_cast lp
  have er:0<(e:ℝ):=by exact_mod_cast ep
  have gr:0<(g:ℝ):=by exact_mod_cast gp
  have eqr:(e:ℝ)*g*q=l:=by exact_mod_cast eq
  have gn:g≤N:=(Nat.le_mul_of_pos_left g ep).trans eg
  have bq:b≤J*q:=by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos ep gp)
    apply (Nat.mul_le_mul_left b eg).trans
    exact width.trans_eq (by rw [←eq];ring)
  let B:=b/(d*g)
  have bb:B≤b:=Nat.div_le_self ..
  let L:=⌈(B:ℝ)/J⌉₊
  have low:(B:ℝ)≤(L:ℝ)*J:=(div_le_iff₀ jr).mp (Nat.le_ceil _)
  have lq:L≤q:=Nat.ceil_le.mpr ((div_le_iff₀ jr).mpr (by rw [mul_comm];exact_mod_cast bb.trans bq))
  have bv:(B:ℝ)≤(b:ℝ)/g:=by
    apply (quotient b (d*g) (Nat.mul_pos dp gp)).trans
    apply div_le_div_of_nonneg_left (by positivity) gr
    exact_mod_cast Nat.le_mul_of_pos_left g dp
  have lv:(L:ℝ)≤(b:ℝ)/g/J+1:=by
    apply (Nat.ceil_lt_add_one (show 0≤(B:ℝ)/J by positivity)).le.trans
    gcongr
  refine ⟨L,?_,lq,?_,?_⟩
  · have h:B≤J*L:=by rw [mul_comm];exact_mod_cast low
    exact h.trans (Nat.le_add_left ..)
  · calc
      _ ≤ ((b:ℝ)/g/J+1)*((Y:ℝ)/e)/q:=by gcongr;exact quotient Y e ep
      _ = (b:ℝ)*Y/(J*l:ℕ)+(Y:ℝ)*g/l:=by rw [Nat.cast_mul,←eqr];field_simp
      _ ≤ _:=by gcongr
  · have f:(b/(d*g)-a/(d*g))≤b:=(Nat.sub_le ..).trans bb
    calc
      _ ≤ (b:ℝ)*(2/q):=by gcongr
      _ = 2*(b:ℝ)*(e*g:ℕ)/l:=by rw [Nat.cast_mul,←eqr];field_simp
      _ ≤ _:=by gcongr

end YoungWu
end

-- ModularAxis
section
open Real Finset
open scoped Classical
namespace YoungWu

noncomputable def hurwitzModularGroup (p l:ℕ) (n:ℤ) (s:Bool) (a b x X y Y d e g:ℕ):ℝ:=
  if e*g∣l then
    (ArithmeticFunction.moebius d:ℝ)*(ArithmeticFunction.moebius e:ℝ)*
      ∑i∈Ioc (a/(d*g)) (b/(d*g)),
        hurwitzModularResidual (l/(e*g)) d e g i (hurwitzModularIntercept p d e g n) s x X y Y
  else 0

private theorem axis_one (p l:ℕ) (n:ℤ) (s:Bool) (a b x X y Y:ℕ)
    {z:HurwitzDeterminantIndex} (hz:z∈hurwitzDeterminantTriples n.natAbs):
    (∑k∈Ioc a b,if hurwitzDeterminantHit k l z then
      hurwitzModularTerm p k l n s x X y Y z.2.1 z.2.2 (hurwitzDeterminantG z) else 0)=
      hurwitzModularGroup p l n s a b x X y Y z.2.1 z.2.2 (hurwitzDeterminantG z):=by
  let d:=z.2.1;let e:=z.2.2;let g:=hurwitzDeterminantG z
  obtain ⟨dp,_,gp,_,_⟩:=hurwitz_determinant_index_facts hz
  have dg:0<d*g:=Nat.mul_pos dp gp
  by_cases el:e*g∣l
  · let F (i:ℕ):=hurwitzModularResidual (l/(e*g)) d e g i (hurwitzModularIntercept p d e g n) s x X y Y
    let c:ℝ:=(ArithmeticFunction.moebius d:ℝ)*(ArithmeticFunction.moebius e:ℝ)
    have point (k:ℕ):(if hurwitzDeterminantHit k l z then
        hurwitzModularTerm p k l n s x X y Y d e g else 0)=
        if d*g∣k then c*F (k/(d*g)) else 0:=by
      have id:hurwitzDeterminantHit k l z ↔ d*g∣k ∧ e*g∣l ∧ (k/(d*g)).Coprime (l/(e*g)):=Iff.rfl
      by_cases co:(k/(d*g)).Coprime (l/(e*g))
      · simp only [id,el,and_true,and_iff_left co];rfl
      · simp only [id,co,and_false,ite_false,F,hurwitzModularResidual,ite_eq_right co,mul_zero,ite_self]
    trans ∑k∈Ioc a b,if d*g∣k then c*F (k/(d*g)) else 0
    · exact sum_congr rfl (fun k _=>point k)
    rw [←sum_filter,←mul_sum,hurwitz_divisor_window dg,hurwitzModularGroup,ite_eq_left el]
    simp_rw [Nat.mul_div_cancel_left _ dg];rfl
  · rw [hurwitzModularGroup,ite_eq_right el]
    exact sum_eq_zero (fun k _=>ite_eq_right (fun hk=>el hk.2.1))

theorem hurwitz_modular_axis {p l:ℕ} (hp:p.Prime) (ul:¬p∣l) (lp:0<l)
    {n:ℤ} (np:0<n.natAbs) (s:Bool) (a b x X y Y:ℕ) (bp:b<p):
    (∑k∈Ioc a b,hurwitzModularPrimeError p k l n s x X y Y)=
    ∑z∈hurwitzDeterminantTriples n.natAbs,
      hurwitzModularGroup p l n s a b x X y Y z.2.1 z.2.2 (hurwitzDeterminantG z):=by
  trans ∑z∈hurwitzDeterminantTriples n.natAbs,∑k∈Ioc a b,if hurwitzDeterminantHit k l z then
      hurwitzModularTerm p k l n s x X y Y z.2.1 z.2.2 (hurwitzDeterminantG z) else 0
  · rw [sum_comm (s:=hurwitzDeterminantTriples n.natAbs)]
    apply sum_congr rfl;intro k hk
    have kp:=Nat.zero_lt_of_lt (mem_Ioc.mp hk).1
    rw [hurwitz_modular_primitive hp (Nat.not_dvd_of_pos_of_lt kp ((mem_Ioc.mp hk).2.trans_lt bp)) ul kp lp np,sum_filter]
  · exact sum_congr rfl (fun _ hz=>axis_one p l n s a b x X y Y hz)

end YoungWu
end

-- ModularEstimate
section
open Finset Real
open scoped Classical
namespace YoungWu
open private card_budget from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay

noncomputable def hurwitzModularCost (C ε:ℝ) (l b Y N J:ℕ):ℝ:=
  4*(J*(C*(l:ℝ)^(1/2+ε:ℝ)*sqrt N)+((b:ℝ)*Y/(J*l:ℕ)+(Y:ℝ)*N/l))+2*(b:ℝ)*N/l

theorem hurwitz_modular_estimate {ε:ℝ} (ee:0<ε):
    ∃C:ℝ,0<C ∧ ∀{p l:ℕ},p.Prime → 0<l → l<p → ∀{n:ℤ},0<n.natAbs →
    ∀(s:Bool) (a b x X y Y J:ℕ),a≤b → b<p → x≤X → y≤Y → 0<J → b*n.natAbs≤J*l →
    |∑k∈Ioc a b,hurwitzModularPrimeError p k l n s x X y Y|≤
      (n.natAbs.divisors.card:ℝ)^3*hurwitzModularCost C ε l b Y n.natAbs J:=by
  obtain ⟨C,cp,main⟩:=hurwitz_modular_layer ee
  refine ⟨C,cp,?_⟩
  intro p l hp lp ll n np s a b x X y Y J ab bp xx yy jp width
  rw [hurwitz_modular_axis hp (Nat.not_dvd_of_pos_of_lt lp ll) lp np s a b x X y Y bp]
  apply (abs_sum_le_sum_abs ..).trans
  let K:=hurwitzModularCost C ε l b Y n.natAbs J
  have k0:0≤K:=by dsimp only [K,hurwitzModularCost];positivity
  trans ∑_z∈hurwitzDeterminantTriples n.natAbs,K
  · apply sum_le_sum;intro z hz
    obtain ⟨dp,ep,gp,id,dn⟩:=hurwitz_determinant_index_facts hz
    let d:=z.2.1;let e:=z.2.2;let g:=hurwitzDeterminantG z
    have compat:d*e*g∣n.natAbs:=id.symm ▸ dn
    by_cases el:e*g∣l
    · let q:=l/(e*g)
      have qp:0<q:=Nat.div_pos (Nat.le_of_dvd lp el) (Nat.mul_pos ep gp)
      have eq:e*g*q=l:=Nat.mul_div_cancel' el
      have ql:q≤l:=Nat.div_le_self ..
      have eg:e*g≤n.natAbs:=by
        apply Nat.le_of_dvd np
        exact dvd_trans (show e*g∣d*e*g by rw [mul_assoc];exact dvd_mul_left ..) compat
      obtain ⟨L,bj,lq,area,edge⟩:=hurwitz_modular_stripes (a:=a) (Y:=Y) dp ep gp qp eq eg jp width
      have M:=main q d e g qp dp ep gp (hurwitzModularIntercept p d e g n) s
        (a/(d*g)) (b/(d*g)) x X y Y J L xx yy (Nat.div_le_div_right ab) bj lq
      have gcd:=hurwitz_modular_gcd hp qp (ql.trans_lt ll) np compat
      have mu (t:ℕ):|(ArithmeticFunction.moebius t:ℝ)|≤1:=by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=t)
      have mg:|(ArithmeticFunction.moebius d:ℝ)*(ArithmeticFunction.moebius e:ℝ)|≤1:=by
        rw [abs_mul];simpa only [one_mul] using mul_le_mul (mu d) (mu e) (abs_nonneg _) zero_le_one
      rw [hurwitzModularGroup,ite_eq_left el,abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) mg).trans
      apply M.trans
      apply add_le_add _ edge
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply add_le_add _ area
      have u:0≤(1/2:ℝ)+ε:=by positivity
      gcongr
    · rw [hurwitzModularGroup,ite_eq_right el,abs_zero];exact k0
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_budget n.natAbs) k0

end YoungWu
end

-- ModularBox
section
open Real Finset
open scoped Classical
namespace YoungWu

theorem hurwitz_modular_tau {ε:ℝ} (ee:0<ε):
    ∃A:ℝ,0≤A ∧ ∀p n:ℕ,0<n → n≤p^3 → (n.divisors.card:ℝ)^3≤A*(p:ℝ)^ε:=by
  obtain ⟨C,cp,h⟩:=QuarticEqualGapDivisors.card_divisors_le_rpow (show 0<ε/9 by positivity)
  refine ⟨C^3,by positivity,fun p n np nl=>?_⟩
  have u:(n:ℝ)^(ε/9)≤(p:ℝ)^(ε/3):=by
    apply (rpow_le_rpow (Nat.cast_nonneg _) (show (n:ℝ)≤(p:ℝ)^3 by exact_mod_cast nl)
      (show 0≤ε/9 by positivity)).trans_eq
    rw [←rpow_natCast_mul (Nat.cast_nonneg _)];congr 1;ring
  have r:=(h n np.ne').trans (mul_le_mul_of_nonneg_left u (by positivity))
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) r 3).trans_eq
  rw [mul_pow,←rpow_mul_natCast (Nat.cast_nonneg _)];congr 2;ring

noncomputable def hurwitzModularGeometry (B b Y D J:ℝ):ℝ:=
  D*(J*B*sqrt B*sqrt D + b*Y/J + (Y+b)*D)

private theorem sum_cost {C ε:ℝ} (cp:0<C) (ee:0<ε) {p A B N D:ℕ} (hp:0<p)
    (bp:B≤p) (dy:B≤2*(A+1)) (nd:N≤D) (b Y J:ℕ) (jp:0<J):
    (∑l∈Ioc A B,hurwitzModularCost C ε l b Y N J)≤
      (4*C+8)*(p:ℝ)^ε*((J:ℝ)*B*sqrt B*sqrt D+(b:ℝ)*Y/J+((Y:ℝ)+b)*D):=by
  let U:ℝ:=(A:ℝ)+1
  have up:0<U:=by dsimp [U];positivity
  have jr:0<(J:ℝ):=by exact_mod_cast jp
  have w:1≤(p:ℝ)^ε:=one_le_rpow (by exact_mod_cast hp) ee.le
  let V:ℝ:=4*(J*(C*(sqrt B*(p:ℝ)^ε)*sqrt D)+((b:ℝ)*Y/J/U+(Y:ℝ)*D/U))+2*(b:ℝ)*D/U
  have v0:0≤V:=by dsimp only [V];positivity
  have each (l:ℕ) (hl:l∈Ioc A B):hurwitzModularCost C ε l b Y N J≤V:=by
    have lp:=Nat.zero_lt_of_lt (mem_Ioc.mp hl).1
    have lr:0<(l:ℝ):=by exact_mod_cast lp
    have ul:U≤(l:ℝ):=by dsimp only [U];exact_mod_cast (mem_Ioc.mp hl).1
    have lb:= (mem_Ioc.mp hl).2
    have le:=lb.trans bp
    have u:(l:ℝ)^(1/2+ε:ℝ)≤ sqrt B*(p:ℝ)^ε:=by
      rw [rpow_add lr,sqrt_eq_rpow];gcongr
    dsimp only [hurwitzModularCost,V]
    rw [Nat.cast_mul,←div_div];gcongr
  apply (sum_le_sum each).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le B A)) v0).trans
  have bu:(B:ℝ)≤2*U:=by dsimp only [U];exact_mod_cast dy
  let R:ℝ:=(b:ℝ)*Y/J+((Y:ℝ)+b)*D
  let Z:ℝ:=(J:ℝ)*B*sqrt B*sqrt D
  have r0:0≤R:=by dsimp only [R];positivity
  have z0:0≤Z:=by dsimp only [Z];positivity
  calc
    _=4*C*(p:ℝ)^ε*Z+((B:ℝ)/U)*(4*((b:ℝ)*Y/J+Y*D)+2*(b:ℝ)*D):=by
      dsimp only [V,Z];ring
    _≤4*C*(p:ℝ)^ε*Z+2*(4*((b:ℝ)*Y/J+Y*D)+2*(b:ℝ)*D):=by
      gcongr;exact (div_le_iff₀ up).mpr bu
    _≤4*C*(p:ℝ)^ε*Z+8*R:=by
      dsimp only [R];linarith only [show 0≤(b:ℝ)*D by positivity]
    _≤(4*C+8)*(p:ℝ)^ε*(Z+R):=by
      have a:=mul_le_mul_of_nonneg_right w r0
      linarith only [a,show 0≤C*(p:ℝ)^ε*R by positivity,show 0≤(p:ℝ)^ε*Z by positivity]
    _=_:=by dsimp only [R,Z];ring

theorem hurwitz_modular_layer_card {D:ℕ} (dp:0<D) (S:Finset ℤ) (sd:∀n∈S,n.natAbs≤D):
    (S.card:ℝ)≤3*(D:ℝ):=by
  have hc:=card_le_card (show S⊆Icc (-(D:ℤ)) (D:ℤ) from fun n hn=>mem_Icc.mpr (by have:=sd n hn;omega))
  rw [Int.card_Icc] at hc
  exact_mod_cast (show S.card≤3*D by omega)

end YoungWu
end

-- ModularPower
section
open Real Finset
open scoped Classical
namespace YoungWu

theorem hurwitz_modular_geometry_bound {B b Y D J R T Z:ℝ}
    (bp:0≤B) (_b0:0≤b) (_y0:0≤Y) (d0:0≤D) (r1:1≤R) (t1:1≤T) (z0:0≤Z)
    (B7:B≤R*T^7) (b9:b≤R*T^9) (Y9:Y≤R*T^9) (d1:D≤R*T)
    (jlo:T≤J) (jhi:J≤2*R*T) (scale:D*T^14≤R*Z*T) (area:D*b*Y≤R*Z):
    hurwitzModularGeometry B b Y D J≤5*R^4*Z/T:=by
  have rp:0<R:=lt_of_lt_of_le zero_lt_one r1
  have tp:0<T:=lt_of_lt_of_le zero_lt_one t1
  have jp:0<J:=tp.trans_le jlo
  have sq:sqrt B*sqrt D≤R*T^4:=by
    rw [←sqrt_mul bp]
    apply (sqrt_le_iff).mpr
    exact ⟨by positivity,(mul_le_mul B7 d1 d0 (by positivity)).trans_eq (by ring)⟩
  have u:J*B*sqrt B*sqrt D≤2*R^3*T^12:=by
    rw [mul_assoc (J*B)]
    apply (mul_le_mul (mul_le_mul jhi B7 bp (by positivity)) sq (by positivity) (by positivity)).trans_eq
    ring
  have edge:(Y+b)*D≤2*R^3*T^12:=by
    calc
      _≤(R*T^9+R*T^9)*(R*T):=by gcongr
      _=2*R^2*T^10:=by ring
      _≤_:=by gcongr <;> norm_num
  have cost:D*(2*R^3*T^12)≤2*R^4*Z/T:=by
    apply (le_div_iff₀ tp).mpr
    apply le_of_mul_le_mul_right _ tp
    linear_combination 2*R^3*scale
  have r4:R≤R^4:=by simpa only [pow_one] using pow_le_pow_right₀ r1 (by decide : 1≤4)
  have term:D*(b*Y/J)≤R^4*Z/T:=by
    rw [←mul_div_assoc,←mul_assoc]
    exact (div_le_div_of_nonneg_right (area.trans (mul_le_mul_of_nonneg_right r4 z0)) jp.le).trans
      (div_le_div_of_nonneg_left (by positivity) tp jlo)
  unfold hurwitzModularGeometry
  have ua:=(mul_le_mul_of_nonneg_left u d0).trans cost
  have ub:=(mul_le_mul_of_nonneg_left edge d0).trans cost
  linear_combination ua+ub+term

end YoungWu
end

-- FixedShortStepChord
section
open Finset MeasureTheory Real
open scoped Classical
namespace YoungWu
open private recover from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass
open private domain_meas domain_fin from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation

theorem hurwitz_weighted_chord_step_integral {k l : ℕ} (kp : 0<k) (lp : 0<l)
    (m : ℤ) (s : Bool) (x X y Y : ℕ) (f g : ℕ→ℂ) :
    hurwitzWeightedChord k l m s x X y Y f g =
      ∫u in hurwitzChordDomain k l m s x X y Y,
        f ⌈u⌉₊ * g ⌈hurwitzChordPartner k l m s u⌉₊ := by
  classical
  let P := hurwitzChordPartner k l m s
  let D (r t : ℕ) := hurwitzChordDomain k l m s x r y t
  let I := Ioc x X
  let J := Ioc y Y
  let F := hurwitzAbelDifference f X
  let G := hurwitzAbelDifference g Y
  let B (r t : ℕ) := (D r t).indicator (fun _ : ℝ => F r * G t)
  have integ (r t : ℕ) : Integrable (B r t) :=
    (integrableOn_const (domain_fin ..).ne).integrable_indicator (domain_meas ..)
  have sub {r t : ℕ} (hr : r∈I) (ht : t∈J) : D r t ⊆ D X Y := by
    intro u hu
    exact ⟨⟨hu.1.1,hu.1.2.trans (by exact_mod_cast (mem_Ioc.mp hr).2)⟩,
      ⟨hu.2.1,hu.2.2.trans (by exact_mod_cast (mem_Ioc.mp ht).2)⟩⟩
  have point (u : ℝ) :
      (∑ r∈I,∑ t∈J,B r t u)=(D X Y).indicator (fun v : ℝ=>f ⌈v⌉₊*g ⌈P v⌉₊) u := by
    by_cases h : u∈D X Y
    · rw [Set.indicator_of_mem h]
      have hi : ⌈u⌉₊∈I := mem_Ioc.mpr ⟨Nat.lt_ceil.mpr h.1.1,Nat.ceil_le.mpr h.1.2⟩
      have hj : ⌈P u⌉₊∈J := mem_Ioc.mpr ⟨Nat.lt_ceil.mpr h.2.1,Nat.ceil_le.mpr h.2.2⟩
      rw [←recover f hi,←recover g hj,sum_mul]
      apply sum_congr rfl;intro r _
      rw [mul_sum];apply sum_congr rfl;intro t _
      have hm : u∈D r t ↔ ⌈u⌉₊≤r ∧ ⌈P u⌉₊≤t :=
        ⟨fun e=>⟨Nat.ceil_le.mpr e.1.2,Nat.ceil_le.mpr e.2.2⟩,
        fun e=>⟨⟨h.1.1,Nat.ceil_le.mp e.1⟩,⟨h.2.1,Nat.ceil_le.mp e.2⟩⟩⟩
      simp only [B,Set.indicator_apply,hm]
      change (if ⌈u⌉₊≤r ∧ ⌈P u⌉₊≤t then F r*G t else 0) =
        (if ⌈u⌉₊≤r then F r else 0)*(if ⌈P u⌉₊≤t then G t else 0)
      split_ifs <;> simp_all
    · rw [Set.indicator_of_notMem h]
      apply sum_eq_zero;intro r hr;apply sum_eq_zero;intro t ht
      exact Set.indicator_of_notMem (fun e=>h (sub hr ht e)) _
  change _=∫u in D X Y,f ⌈u⌉₊*g ⌈P u⌉₊
  rw [←integral_indicator (domain_meas ..)]
  rw [←funext point]
  rw [integral_finsetSum I (fun r _=>integrable_finsetSum J (fun t _=>integ r t))]
  apply sum_congr rfl;intro r _
  rw [integral_finsetSum J (fun t _=>integ r t)]
  apply sum_congr rfl;intro t _
  dsimp only [B]
  rw [integral_indicator (domain_meas ..),setIntegral_const,Complex.real_smul]
  rw [show volume.real (D r t)=_ from hurwitz_chord_domain_volume (by exact_mod_cast kp) (by exact_mod_cast lp) ..]
  dsimp only [F,G]
  ring

end YoungWu
end

-- HeckeRiemannGrid
section
open Finset MeasureTheory
open scoped Classical Interval
namespace YoungWu
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem shift_grid (K:ℕ) (f:ℤ→E):
    (∑k∈Ioc (2*K) (2*(2*K)),f ((k:ℤ)-3*K))=∑b∈Ioc (-(K:ℤ)) (K:ℤ),f b:=by
  apply sum_bij' (fun (k:ℕ) _=>(k:ℤ)-3*K) (fun (b:ℤ) _=>(b+3*K).toNat)
  · intro k hk;apply mem_Ioc.mpr;have h:=mem_Ioc.mp hk;omega
  · intro b hb;apply mem_Ioc.mpr;have h:=mem_Ioc.mp hb;omega
  · intro k hk;have h:=mem_Ioc.mp hk;omega
  · intro b hb;have h:=mem_Ioc.mp hb;omega
  · intros;rfl

omit [CompleteSpace E] in
private theorem stretch (B:ℝ) (f:ℝ→E):
    (2*B) • (∫x in (1:ℝ)..2,f (2*B*x-3*B))=(∫x in -B..B,f x):=by
  simpa only [sub_eq_add_neg,show 2*B*1+ -(3*B)= -B by ring,show 2*B*2+ -(3*B)=B by ring] using
    intervalIntegral.smul_integral_comp_mul_add (a:=(1:ℝ)) (b:=2) f (2*B) (-(3*B))

theorem hurwitz_det_square_riemann (p K L:ℕ) (pp:0<p) (kp:0<K) (lp:0<L) (f:ℝ→ℝ→E)
    {D:ℝ} (d0:0≤D)
    (lip:∀x∈Set.Icc (1:ℝ) 2,∀y∈Set.Icc (1:ℝ) 2,∀u∈Set.Icc (1:ℝ) 2,∀v∈Set.Icc (1:ℝ) 2,
      ‖f ((2*x-3)*K/p) ((2*y-3)*L/p)-f ((2*u-3)*K/p) ((2*v-3)*L/p)‖≤D*(|x-u|+|y-v|)):
    ‖((p:ℝ)^2)⁻¹ • (∑b∈Ioc (-(K:ℤ)) (K:ℤ),∑c∈Ioc (-(L:ℤ)) (L:ℤ),f (b/p) (c/p))-
        (∫b in -(K:ℝ)/p..(K:ℝ)/p,∫c in -(L:ℝ)/p..(L:ℝ)/p,f b c)‖
       ≤ (4*(K:ℝ)*L/p^2)*(D/(2*L)+D/(2*K)):=by
  let profile:=fun x y:ℝ=>f ((2*x-3)*K/p) ((2*y-3)*L/p)
  let M:=4*(K:ℝ)*L/p^2
  have bound:=hurwitz_short_riemann_rectangle (2*K) (2*L) (by omega) (by omega) profile d0 lip
  have mp:0≤M:=by dsimp [M];positivity
  have pr:(p:ℝ)≠0:=by positivity
  have kr:(K:ℝ)≠0:=by positivity
  have lr:(L:ℝ)≠0:=by positivity
  have A (m n:ℕ) (np:0<n): (2*((m:ℝ)/(2*n))-3)*n/p=((m:ℤ)-3*n:ℤ)/ (p:ℝ):=by
    push_cast;field_simp [show (n:ℝ)≠0 by positivity]
  let S:=∑b∈Ioc (-(K:ℤ)) (K:ℤ),∑c∈Ioc (-(L:ℤ)) (L:ℤ),f (b/p) (c/p)
  have sample:(∑k∈Ioc (2*K) (2*(2*K)),∑l∈Ioc (2*L) (2*(2*L)),profile ((k:ℝ)/(2*K:ℕ)) ((l:ℝ)/(2*L:ℕ)))=S:=by
    dsimp only [profile];push_cast
    simp only [A _ K kp,A _ L lp]
    calc
      _=∑k∈Ioc (2*K) (2*(2*K)),∑c∈Ioc (-(L:ℤ)) (L:ℤ),f (((k:ℤ)-3*K:ℤ)/(p:ℝ)) (c/p):=by
        apply sum_congr rfl;intro k _;exact shift_grid L (fun c=>f _ (c/p))
      _=S:=shift_grid K (fun b=>∑c∈Ioc (-(L:ℤ)) (L:ℤ),f (b/p) (c/p))
  rw [sample] at bound
  have affine (x:ℝ) (n:ℕ): (2*x-3)*n/p=2*((n:ℝ)/p)*x-3*(n/p):=by ring
  have area:M=(2*((K:ℝ)/p))*(2*((L:ℝ)/p)):=by dsimp only [M];ring
  have integr:M • (∫x in (1:ℝ)..2,∫y in (1:ℝ)..2,profile x y)=
      ∫b in -(K:ℝ)/p..(K:ℝ)/p,∫c in -(L:ℝ)/p..(L:ℝ)/p,f b c:=by
    rw [area,mul_smul,←intervalIntegral.integral_smul]
    dsimp only [profile]
    simp_rw [affine,stretch ((L:ℝ)/p) (f _)]
    rw [stretch ((K:ℝ)/p) (fun b=>∫c in -((L:ℝ)/p)..(L:ℝ)/p,f b c)]
    simp only [neg_div]
  have scale:M*(((2*K:ℕ):ℝ)*((2*L:ℕ):ℝ))⁻¹=((p:ℝ)^2)⁻¹:=by
    dsimp only [M];push_cast;field_simp;norm_num
  change ‖_ • S-_‖≤M*_
  rw [←scale,mul_smul,←integr,←smul_sub,norm_smul,Real.norm_of_nonneg mp]
  apply mul_le_mul_of_nonneg_left _ mp
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using bound

end YoungWu
end

-- HeckeScalarSlice
section
open Finset
open scoped Classical
namespace YoungWu

theorem hurwitz_hecke_scalar_slice {p:ℕ} [Fact p.Prime] {a b c:ℤ}
    (eqn:a*(p:ℤ)-b*c=(p:ℤ)^2) (bp:b.natAbs<p) (cp:c.natAbs<p) :
    a=p ∧ (b=0 ∨ c=0) := by
  have hp:=Nat.prime_iff_prime_int.mp (Fact.out:p.Prime)
  have dv:(p:ℤ)∣b*c:=⟨a-p,by linear_combination -eqn⟩
  have axes:b=0 ∨ c=0:=by
    rcases hp.dvd_mul.mp dv with h|h
    · exact Or.inl (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simpa using bp))
    · exact Or.inr (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simpa using cp))
  have bz:b*c=0:=mul_eq_zero.mpr axes
  rw [bz,sub_zero,pow_two] at eqn
  exact ⟨mul_right_cancel₀ (by exact_mod_cast (Fact.out:p.Prime).ne_zero) eqn,axes⟩

end YoungWu
end

-- ReciprocityGainAbel
section
open Finset Real
namespace YoungWu

structure HurwitzReciprocityGainLipschitz (A B M : ℕ) (F : ℕ→ℕ→ℂ) (T : ℝ) : Prop where
  positive : 0 < T
  final : ∀ k∈Icc 1 M, ‖F B k‖≤T
  step : ∀ i∈Ioc A (B-1), ∀ k∈Icc 1 M, ‖F (i+1) k-F i k‖≤T/A

theorem hurwitz_reciprocity_gain_abel {A B M : ℕ} (ap : 0<A) (cap : B≤3*A) (F c : ℕ→ℕ→ℂ)
    {T Q : ℝ} (reg : HurwitzReciprocityGainLipschitz A B M F T) (qp : 0≤Q)
    (bound : ∀ i∈Ioc A B, ∀ f : ℕ→ℂ, (∀ k∈Icc 1 M, ‖f k‖≤1) →
      ‖∑ h∈Ioc A i,∑ k∈Icc 1 M,f k*c h k‖≤Q) :
    ‖∑ h∈Ioc A B,∑ k∈Icc 1 M,F h k*c h k‖≤3*T*Q := by
  have tp:=reg.positive
  have ar:=Nat.cast_pos (α:=ℝ).mpr ap
  by_cases ab : A < B
  · let C (i k : ℕ) := ∑ h∈Ioc A i,c h k
    have inner (k : ℕ) : (∑ h∈Ioc A B,F h k*c h k)=F B k*C B k-
        ∑ i∈Ioc A (B-1),(F (i+1) k-F i k)*C i k := by
      let g (h : ℕ) := if A<h then c h k else 0
      have ps (i : ℕ) : (∑ h∈range (i+1),g h)=∑ h∈Ioc A i,c h k := by
        have id : (range (i+1)).filter (fun h => A<h)=Ioc A i := by ext h;simp;omega
        dsimp [g];rw [←sum_filter,id]
      have eq:=sum_Ioc_by_parts (fun h=>F h k) g ab
      simp only [smul_eq_mul,ps,Ioc_self,sum_empty,mul_zero,sub_zero] at eq
      exact (sum_congr rfl (fun h hh=>show F h k*c h k=F h k*g h by simp [g,(mem_Ioc.mp hh).1])).trans eq
    have major (i : ℕ) (hi : i∈Ioc A B) (v : ℕ→ℂ) (R : ℝ) (rp : 0<R)
        (vr : ∀ k∈Icc 1 M,‖v k‖≤R) : ‖∑ k∈Icc 1 M,v k*C i k‖≤R*Q := by
      let f (k : ℕ) := v k/(R:ℂ)
      have b:=bound i hi f (fun k hk=>by
        dsimp only [f];rw [norm_div,Complex.norm_real,Real.norm_of_nonneg rp.le]
        exact (div_le_one rp).mpr (vr k hk))
      have id : (∑ k∈Icc 1 M,v k*C i k)=(R:ℂ)*∑ h∈Ioc A i,∑ k∈Icc 1 M,f k*c h k := by
        rw [sum_comm (s:=Ioc A i),mul_sum];apply sum_congr rfl;intro k _
        dsimp only [f,C];rw [←mul_sum];field_simp [Complex.ofReal_ne_zero.mpr rp.ne']
      rw [id,norm_mul,Complex.norm_real,Real.norm_of_nonneg rp.le]
      exact mul_le_mul_of_nonneg_left b rp.le
    rw [sum_comm]
    simp_rw [inner]
    rw [sum_sub_distrib,sum_comm (s:=Icc 1 M) (t:=Ioc A (B-1))]
    apply (norm_sub_le ..).trans
    have step (i : ℕ) (hi : i∈Ioc A (B-1)) :=
      major i (mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans (Nat.sub_le ..)⟩)
        (fun k=>F (i+1) k-F i k) (T/A) (by positivity) (reg.step i hi)
    apply (add_le_add (major B (mem_Ioc.mpr ⟨ab,le_rfl⟩) (F B) T tp reg.final)
      ((norm_sum_le ..).trans (sum_le_sum step))).trans
    rw [sum_const,nsmul_eq_mul]
    have card : ((Ioc A (B-1)).card:ℝ)≤2*(A:ℝ) := by
      rw [Nat.card_Ioc]; exact_mod_cast (show B-1-A≤2*A by omega)
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right card (by positivity))).trans_eq (by field_simp;ring)
  · rw [Ioc_eq_empty ab,sum_empty,norm_zero];positivity

theorem hurwitz_reciprocity_gain_product_abel {A B M D E U : ℕ} (ap : 0<A) (cap : B≤3*A)
    (dp : 0<D) (cut : E≤3*D) (F G : ℕ→ℕ→ℂ) (c : ℕ→ℕ→ℕ→ℕ→ℂ) {T R Q : ℝ}
    (left : HurwitzReciprocityGainLipschitz A B M F T) (right : HurwitzReciprocityGainLipschitz D E U G R)
    (qp : 0≤Q) (bound : ∀ i∈Ioc A B, ∀ j∈Ioc D E, ∀ f g : ℕ→ℂ, (∀ k∈Icc 1 M, ‖f k‖≤1) →
    (∀ u∈Icc 1 U, ‖g u‖≤1) →
    ‖∑ h∈Ioc A i,∑ v∈Ioc D j,∑ k∈Icc 1 M,∑ u∈Icc 1 U,f k*g u*c h v k u‖≤Q) :
    ‖∑ h∈Ioc A B,∑ v∈Ioc D E,∑ k∈Icc 1 M,∑ u∈Icc 1 U,F h k*G v u*c h v k u‖≤3*T*(3*R*Q) := by
  let L (h k : ℕ):=∑ v∈Ioc D E,∑ u∈Icc 1 U,G v u*c h v k u
  have rp:=right.positive
  have a:=hurwitz_reciprocity_gain_abel ap cap F L left (show 0≤3*R*Q by positivity)
  have id : (∑ h∈Ioc A B,∑ v∈Ioc D E,∑ k∈Icc 1 M,∑ u∈Icc 1 U,F h k*G v u*c h v k u)=
      ∑ h∈Ioc A B,∑ k∈Icc 1 M,F h k*L h k := by
    apply sum_congr rfl;intro h _;rw [sum_comm (s:=Ioc D E)]
    simp only [L,mul_sum,mul_assoc]
  rw [id];apply a
  intro i hi f hf
  let K (v u : ℕ):=∑ h∈Ioc A i,∑ k∈Icc 1 M,f k*c h v k u
  have rearr (j : ℕ) (H : ℕ→ℕ→ℂ) :
      (∑ v∈Ioc D j,∑ u∈Icc 1 U,H v u*K v u)=
      ∑ h∈Ioc A i,∑ v∈Ioc D j,∑ k∈Icc 1 M,∑ u∈Icc 1 U,f k*H v u*c h v k u := by
    simp only [K,mul_sum]
    simp_rw [sum_comm (s:=Icc 1 U) (t:=Ioc A i)]
    rw [sum_comm (s:=Ioc D j) (t:=Ioc A i)]
    simp_rw [sum_comm (s:=Icc 1 U) (t:=Icc 1 M)]
    simp only [mul_assoc,mul_left_comm]
  have id' : (∑ h∈Ioc A i,∑ k∈Icc 1 M,f k*L h k)=∑ v∈Ioc D E,∑ u∈Icc 1 U,G v u*K v u := by
    rw [rearr];apply sum_congr rfl;intro h _
    rw [sum_comm (s:=Ioc D E) (t:=Icc 1 M)];simp only [L,mul_sum,mul_assoc]
  rw [id'];apply hurwitz_reciprocity_gain_abel dp cut G K right qp
  intro j hj g hg
  rw [rearr j (fun _=>g)]
  exact bound i hi j hj f g hf hg

end YoungWu
end
