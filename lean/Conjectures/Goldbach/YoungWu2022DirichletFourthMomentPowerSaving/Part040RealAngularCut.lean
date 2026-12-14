import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part035HaarAspectWindow
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part033SignedProfileDerivative
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part025OppositeIntervalTransform
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part029FkmDivisorTail
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part034PhysicalOppositeSector
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part036SwitchedPrimeBox

-- RealAngularCut
section
open Real Set MeasureTheory Filter
namespace YoungWu

theorem hurwitz_real_angular_overlap {T:ℝ} (t0:0≤T) {f:ℝ→ℂ} (fi:Integrable f):
    (∫x in (0:ℝ)..T,∫y in (0:ℝ)..T,f (y-x))=∫r:ℝ,max 0 (T-|r|) • f r:=by
  let S:Set (ℝ×ℝ):={z|z.2∈Set.Ioc (-z.1) (T-z.1)}
  have sm:MeasurableSet S:=(measurableSet_lt measurable_fst.neg measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_const.sub measurable_fst))
  let G:=fun (x r:ℝ)=>if r∈Ioc (-x) (T-x) then f r else 0
  have im:IntegrableOn (fun _:ℝ=>(1:ℝ)) (uIoc 0 T):=intervalIntegrable_const.def'
  have gi:Integrable (Function.uncurry G) ((volume.restrict (uIoc 0 T)).prod volume):=by
    apply ((im.smul_prod fi).indicator sm).congr
    filter_upwards with z
    by_cases h:z∈S
    · rw [indicator_of_mem h];simp only [one_smul];exact (ite_eq_left h).symm
    · rw [indicator_of_notMem h];exact (ite_eq_right h).symm
  calc
    _ = ∫x in (0:ℝ)..T,∫r,G x r:=by
      apply intervalIntegral.integral_congr;intro x _
      dsimp only
      rw [intervalIntegral.integral_comp_sub_right,zero_sub,intervalIntegral.integral_of_le (by linarith:-x≤T-x),←integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards with r
      by_cases h:r∈Ioc (-x) (T-x)
      · rw [indicator_of_mem h];exact (ite_eq_left h).symm
      · rw [indicator_of_notMem h];exact (ite_eq_right h).symm
    _ = ∫r,∫x in (0:ℝ)..T,G x r:=intervalIntegral_integral_swap gi
    _ = _:=by
      apply integral_congr_ae;filter_upwards with r
      have e (x:ℝ):G x r=(Ioc (-r) (T-r)).indicator (fun _=>f r) x:=by
        have h:r∈Ioc (-x) (T-x) ↔ x∈Ioc (-r) (T-r):=by
          simp only [mem_Ioc];constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
        by_cases a:r∈Ioc (-x) (T-x)
        · rw [indicator_of_mem (h.mp a)];exact ite_eq_left a
        · rw [indicator_of_notMem (fun v=>a (h.mpr v))];exact ite_eq_right a
      simp_rw [e]
      rw [intervalIntegral.integral_of_le t0,setIntegral_indicator measurableSet_Ioc,Ioc_inter_Ioc,setIntegral_const,Real.volume_real_Ioc]
      congr 1
      by_cases rp:0≤r
      · rw [abs_of_nonneg rp,max_eq_left (by linarith: -r≤0),min_eq_right (by linarith:T-r≤T),sub_zero];exact max_comm _ _
      · have rn:=le_of_not_ge rp
        rw [abs_of_nonpos rn,max_eq_right (by linarith:0≤-r),min_eq_left (by linarith:T≤T-r)]
        exact max_comm _ _

theorem hurwitz_real_angular_second_order {T:ℝ} (t0:0≤T) {f:ℝ→ℂ} (fi:Integrable f)
    (em:Integrable (fun x:ℝ=>Real.exp (|x|/8)*‖f x‖)):
    ‖(∫x in (0:ℝ)..T,∫y in (0:ℝ)..T,f (y-x))-
      (T • (∫r:ℝ,f r)-(∫r:ℝ,|r| • f r))‖≤
      (8*∫r:ℝ,Real.exp (|r|/8)*‖f r‖)*Real.exp (-T/8):=by
  have moment:Integrable (fun r:ℝ=>|r| • f r):=by
    apply (em.const_mul 8).mono' (continuous_abs.aestronglyMeasurable.smul fi.aestronglyMeasurable)
    filter_upwards with r
    change ‖|r| • f r‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_abs]
    have h:=Real.add_one_le_exp (|r|/8)
    nlinarith only [mul_le_mul_of_nonneg_right h (norm_nonneg (f r)),norm_nonneg (f r)]
  let w:=fun r:ℝ=>max 0 (T-|r|)
  have wi:Integrable (fun r:ℝ=>w r • f r):=by
    apply (fi.norm.const_mul T).mono' ((measurable_const.max (measurable_const.sub measurable_id.abs)).aestronglyMeasurable.smul fi.aestronglyMeasurable)
    filter_upwards with r
    change ‖max 0 (T-|r|) • f r‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (le_max_left ..)]
    exact mul_le_mul_of_nonneg_right (max_le t0 (by linarith [abs_nonneg r])) (norm_nonneg _)
  have ti:Integrable (fun r:ℝ=>T • f r):=fi.smul T
  have di:Integrable (fun r:ℝ=>T • f r-|r| • f r):=ti.sub moment
  rw [hurwitz_real_angular_overlap t0 fi,←integral_smul,←integral_sub ti moment,←integral_sub wi di]
  let a:=8*Real.exp (-T/8)
  have err:∀ᵐ r:ℝ,‖w r • f r-(T • f r-|r| • f r)‖≤a*(Real.exp (|r|/8)*‖f r‖):=by
    filter_upwards with r
    rw [←sub_smul,←sub_smul,norm_smul,Real.norm_eq_abs]
    apply le_trans _ (le_of_eq (mul_assoc ..))
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases h:|r|≤T
    · dsimp only [w];rw [max_eq_right (sub_nonneg.mpr h),sub_self,abs_zero];dsimp [a];positivity
    · have rt:=le_of_not_ge h
      dsimp only [w];rw [max_eq_left (sub_nonpos.mpr rt),zero_sub,abs_neg,abs_of_nonpos (sub_nonpos.mpr rt)]
      have eq:a*Real.exp (|r|/8)=8*Real.exp ((|r|-T)/8):=by dsimp only [a];rw [mul_assoc,←Real.exp_add];congr 2;ring
      rw [eq];linarith only [Real.add_one_le_exp ((|r|-T)/8)]
  exact (norm_integral_le_of_norm_le (em.const_mul a) err).trans_eq (by rw [MeasureTheory.integral_const_mul];dsimp only [a];ring)

end YoungWu
end

-- HeckeScaledChart
section
open Matrix Set
open scoped Classical MatrixGroups ContDiff
namespace YoungWu

abbrev HurwitzChartTriple := ℝ×ℝ×ℝ

noncomputable def hurwitzHeckeScaledProduct
    (input : HurwitzChartTriple × HurwitzChartTriple × HurwitzChartTriple) :
    HurwitzChartTriple :=
  let (θ,ρ,η) := input.1
  let (x,y,z) := input.2.1
  let (X,Y,Z) := input.2.2
  let d := 1+η*z
  let D := 1+η*Z
  ((1+θ*x*y)/d*X+x*D, y*((1+θ*X*Y)/D)+d*Y, z+Z+η*z*Z+ρ*y*X)

noncomputable def hurwitzHeckeReadChart (α β η : ℝ) (g : SL(2,ℝ)) : HurwitzChartTriple :=
  (((g:Matrix (Fin 2) (Fin 2) ℝ) 0 1)/α,((g:Matrix (Fin 2) (Fin 2) ℝ) 1 0)/β,(((g:Matrix (Fin 2) (Fin 2) ℝ) 1 1)-1)/η)

theorem hurwitz_hecke_scaled_chart_product {α β η : ℝ} (ah:α≠0) (bh:β≠0) (eh:η≠0)
    (x y z X Y Z : ℝ) (dh:1+η*z≠0) (Dh:1+η*Z≠0) :
    hurwitzHeckeReadChart α β η
      (hurwitzHaarRowChart (α*x) (β*y) (1+η*z) dh *
       hurwitzHaarRowChart (α*X) (β*Y) (1+η*Z) Dh) =
    hurwitzHeckeScaledProduct ((α*β,α*β/η,η),(x,y,z),(X,Y,Z)) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![(1+α*x*(β*y))/(1+η*z),α*x;β*y,1+η*z]
  let N : Matrix (Fin 2) (Fin 2) ℝ := !![(1+α*X*(β*Y))/(1+η*Z),α*X;β*Y,1+η*Z]
  change ((M*N) 0 1/α,(M*N) 1 0/β,((M*N) 1 1-1)/η)=_
  simp only [Matrix.mul_apply,Fin.sum_univ_two,hurwitzHeckeScaledProduct]
  apply Prod.ext
  · change (((1+α*x*(β*y))/(1+η*z))*(α*X)+(α*x)*(1+η*Z))/α=_
    field_simp
  · apply Prod.ext
    · change ((β*y)*((1+α*X*(β*Y))/(1+η*Z))+(1+η*z)*(β*Y))/β=_
      field_simp
    · change ((β*y)*(α*X)+(1+η*z)*(1+η*Z)-1)/η=_
      field_simp
      ring

end YoungWu
end

-- HeckeAutocorrelationProfile
section
open Set Real MeasureTheory
open scoped ContDiff
namespace YoungWu

abbrev HurwitzHeckeOverlapParams := HurwitzChartTriple × ℝ × ℝ
abbrev HurwitzHeckeOverlapPoint := HurwitzHeckeOverlapParams × ℝ

def hurwitzHeckeBumpCube : Set HurwitzChartTriple := Icc (-1,-1,-1) (1,1,1)

private noncomputable def zcut : ContDiffBump (0:ℝ) :=
  ⟨16,17,by norm_num,by norm_num⟩

private noncomputable def coordinates (v : HurwitzHeckeOverlapPoint × HurwitzChartTriple) : HurwitzChartTriple :=
  let θ := v.1.1.1.1
  let ρ := v.1.1.1.2.1
  let η := v.1.1.1.2.2
  let x := v.1.1.2.1
  let y := v.1.1.2.2
  let z := v.1.2
  let X := v.2.1
  let Y := v.2.2.1
  let Z := v.2.2.2
  let d := 1+η*z
  let D := 1+η*Z
  ((1+θ*x*y)*(hurwitzHeckeLocalModulus d)⁻¹*X+x*D,
    y*((1+θ*X*Y)*(hurwitzHeckeLocalModulus D)⁻¹)+d*Y, z+Z+η*z*Z+ρ*y*X)

private theorem coord_smooth : ContDiff ℝ ∞ coordinates := by
  have inv : ContDiff ℝ ∞ (fun x:ℝ => (hurwitzHeckeLocalModulus x)⁻¹) :=
    hurwitz_hecke_local_modulus_smooth.inv (fun x => (hurwitz_hecke_local_modulus_pos x).ne')
  have modulus_smooth := hurwitz_hecke_local_modulus_smooth
  unfold coordinates
  fun_prop (disch := intros; exact (hurwitz_hecke_local_modulus_pos _).ne')

private noncomputable def overlap_integrand (f : HurwitzChartTriple → ℝ)
    (v : HurwitzHeckeOverlapPoint × HurwitzChartTriple) : ℝ :=
  (1+v.1.1.1.2.2*(coordinates v).2.2)*f (coordinates v)*f v.2

noncomputable def hurwitzHeckeOverlapProfile (f : HurwitzChartTriple → ℝ)
    (v : HurwitzHeckeOverlapPoint) : ℂ :=
  ((zcut v.2 * ∫ w in hurwitzHeckeBumpCube, overlap_integrand f (v,w):ℝ):ℂ)

theorem hurwitz_hecke_overlap_profile_smooth (f : HurwitzChartTriple → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (hurwitzHeckeOverlapProfile f) := by
  have q : ContDiff ℝ ∞ (overlap_integrand f) := by
    have coord := coord_smooth
    unfold overlap_integrand
    fun_prop
  have c : IsCompact hurwitzHeckeBumpCube := isCompact_Icc
  have i : ContDiff ℝ ∞ (fun v : HurwitzHeckeOverlapPoint => ∫ w in hurwitzHeckeBumpCube, overlap_integrand f (v,w)) :=
    ContDiff.parametric_integral (𝕜:=ℝ) c (by rfl) c.measure_lt_top.ne q
  exact Complex.ofRealCLM.contDiff.comp ((zcut.contDiff.comp contDiff_snd).mul i)

theorem hurwitz_hecke_overlap_profile_support (f : HurwitzChartTriple → ℝ) (a:HurwitzHeckeOverlapParams)
    (z:ℝ) (h:z ∉ Icc (-17:ℝ) 17) : hurwitzHeckeOverlapProfile f (a,z)=0 := by
  have zz : zcut z=0 := zcut.zero_of_le_dist (by
    change 17 ≤ dist z 0
    rw [Real.dist_eq,sub_zero]
    exact le_of_not_ge (fun t => h (abs_le.mp t)))
  simp [hurwitzHeckeOverlapProfile,zz]

end YoungWu
end

-- CrossMeanLayer
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu

noncomputable def hurwitzCrossIntegerLayer (p:ℕ) (n:ℤ) (s:Bool) (a b A B x X y Y:ℕ):ℝ:=
  ∑l∈Ioc (max A y) B,∑k∈Ioc a b,
    hurwitzDeterminantDensity n.natAbs k l*
      hurwitzDeterminantLength k l (((p:ℤ)*n:ℤ):ℝ) s ((max x k:ℕ):ℝ) X y ((min Y (l-1):ℕ):ℝ)/k

noncomputable def hurwitzCrossRealLayer (p:ℕ) (n:ℤ) (s:Bool) (a b A B x X y Y:ℕ):ℝ:=
  hurwitzMeanDeterminant n.natAbs*
    hurwitzCrossMeanIntegral (hurwitzCrossChordWindow ((p:ℝ)*n) 0 x X y Y s) a b A B

private theorem chord_empty {k l y Y:ℝ} (kp:0<k) (lp:0<l) (yl:l≤y)
    (m x X:ℝ) (s:Bool):
    hurwitzCrossChordWindow m 1 x X y Y s k l=0:=by
  have nz:min Y (l-1)≤y:=(min_le_right ..).trans ((sub_le_self _ zero_le_one).trans yl)
  rw [hurwitzCrossChordWindow,hurwitzDeterminantLength,max_eq_left _,zero_div]
  rw [hurwitzDeterminantUpper,hurwitzDeterminantLower]
  apply sub_nonpos.mpr
  apply (min_le_right ..).trans
  refine le_trans ?_ (le_max_right ..)
  apply div_le_div_of_nonneg_right _ lp.le
  apply add_le_add le_rfl
  cases s
  · exact mul_le_mul_of_nonneg_left nz kp.le
  · exact neg_le_neg (mul_le_mul_of_nonneg_left nz kp.le)

theorem hurwitz_cross_layer_reindex (p:ℕ) (n:ℤ) (s:Bool) (a b A B x X y Y:ℕ):
    hurwitzCrossIntegerLayer p n s a b A B x X y Y=
      ∑k∈Ioc a b,∑l∈Ioc A B,hurwitzDeterminantDensity n.natAbs k l*
        hurwitzCrossChordWindow ((p:ℝ)*n) 1 x X y Y s k l:=by
  rw [hurwitzCrossIntegerLayer,sum_comm]
  apply sum_congr rfl;intro k hk
  have kp:=Nat.zero_lt_of_lt (mem_Ioc.mp hk).1
  trans ∑l∈Ioc (max A y) B,hurwitzDeterminantDensity n.natAbs k l*
    hurwitzCrossChordWindow ((p:ℝ)*n) 1 x X y Y s k l
  · apply sum_congr rfl;intro l hl
    have lp:=Nat.zero_lt_of_lt (mem_Ioc.mp hl).1
    rw [hurwitzCrossChordWindow,Nat.cast_max,Nat.cast_min,Nat.cast_sub lp,Nat.cast_one,
        Int.cast_mul,Int.cast_natCast,mul_div_assoc]
  · apply sum_subset
    · intro l hl;simp only [mem_Ioc] at hl ⊢;omega
    · intro l hl no
      have ly:l≤y:=by simp only [mem_Ioc] at hl no;omega
      rw [chord_empty (Nat.cast_pos.mpr kp) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (mem_Ioc.mp hl).1))
        (Nat.cast_le.mpr ly),mul_zero]

private theorem outside {k l b B m δ X y Y:ℝ} (kp:0<k) (lp:0<l) (kb:k≤b) (lB:l≤B)
    (d0:0≤δ) (X0:0≤X) (y0:0≤y) (Y0:0≤Y) (x:ℝ) (s:Bool)
    (off:m≤0 ∨ X*B+Y*b≤ m):hurwitzCrossChordWindow m δ x X y Y s k l=0:=by
  have ky:0≤k*y:=mul_nonneg kp.le y0
  rw [hurwitzCrossChordWindow,hurwitzDeterminantLength,max_eq_left _,zero_div]
  rw [hurwitzDeterminantUpper,hurwitzDeterminantLower]
  apply sub_nonpos.mpr
  rcases off with h|h
  · refine (min_le_right ..).trans (le_trans ?_ ((le_max_right x k).trans (le_max_left ..)))
    rw [div_le_iff₀ lp]
    have e:=mul_le_mul_of_nonneg_left ((min_le_right Y (l-δ)).trans (sub_le_self _ d0)) kp.le
    cases s <;>simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      linarith only [h,e,ky,mul_pos kp lp]
  · refine (min_le_left ..).trans (le_trans ?_ (le_max_right ..))
    rw [le_div_iff₀ lp]
    have e: k*min Y (l-δ)≤Y*b:=by
      rw [mul_comm Y b]
      exact (mul_le_mul_of_nonneg_left (min_le_left ..) kp.le).trans (mul_le_mul_of_nonneg_right kb Y0)
    have z:=mul_le_mul_of_nonneg_left lB X0
    cases s <;>simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      linarith only [h,e,z,ky,mul_nonneg Y0 (kp.le.trans kb)]

theorem hurwitz_cross_layer_zero {a b A B:ℕ} (ab:a≤b) (AB:A≤B)
    (p:ℕ) (n:ℤ) (s:Bool) (x X y Y:ℕ)
    (off:(p:ℝ)*n≤0 ∨ (X:ℝ)*B+Y*b≤(p:ℝ)*n):
    hurwitzCrossIntegerLayer p n s a b A B x X y Y=0 ∧
    hurwitzCrossRealLayer p n s a b A B x X y Y=0:=by
  have h (k l δ:ℝ) (kp:0<k) (lp:0<l) (kb:k≤b) (lB:l≤B) (d0:0≤δ):
      hurwitzCrossChordWindow ((p:ℝ)*n) δ x X y Y s k l=0:=
    outside kp lp kb lB d0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ _ off
  constructor
  · rw [hurwitz_cross_layer_reindex]
    apply sum_eq_zero;intro k hk;apply sum_eq_zero;intro l hl
    rw [h _ _ _ (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (mem_Ioc.mp hk).1))
      (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (mem_Ioc.mp hl).1)) (Nat.cast_le.mpr (mem_Ioc.mp hk).2)
      (Nat.cast_le.mpr (mem_Ioc.mp hl).2) zero_le_one,mul_zero]
  · rw [hurwitzCrossRealLayer,hurwitzCrossMeanIntegral,intervalIntegral.integral_of_le (Nat.cast_le.mpr ab)]
    apply mul_eq_zero_of_right
    apply setIntegral_eq_zero_of_forall_eq_zero;intro k hk
    rw [intervalIntegral.integral_of_le (Nat.cast_le.mpr AB)]
    apply setIntegral_eq_zero_of_forall_eq_zero;intro l hl
    exact h k l 0 ((Nat.cast_nonneg _).trans_lt hk.1) ((Nat.cast_nonneg _).trans_lt hl.1)
      hk.2 hl.2 le_rfl

theorem hurwitz_cross_mean_layer {ε:ℝ} (ep:0<ε):
    ∃K:ℝ,0≤K ∧ ∀{a b A B:ℕ},a≤b → A≤B → ∀(p:ℕ) (n:ℤ) (s:Bool) (x X y Y:ℕ),n≠0 →
    |hurwitzCrossIntegerLayer p n s a b A B x X y Y-
      hurwitzCrossRealLayer p n s a b A B x X y Y|≤
      K*(n.natAbs:ℝ)^ε*hurwitzCrossMeanPerimeter b B:=by
  obtain ⟨H,h0,est⟩:=hurwitz_cross_density ep
  refine ⟨7*H+85,by positivity,?_⟩
  intro a b A B ab AB p n s x X y Y nn
  have np:0<n.natAbs:=by omega
  have m:1≤(n.natAbs:ℝ)^ε:=Real.one_le_rpow (by exact_mod_cast np) ep.le
  have r:=hurwitz_cross_chord_regular zero_le_one (Nat.cast_nonneg y) ((p:ℝ)*n) x X Y s
  have e:=est np ab AB r
  let F:=fun δ:ℝ=>hurwitzCrossChordWindow ((p:ℝ)*n) δ x X y Y s
  let D:=hurwitzMeanDeterminant n.natAbs
  let I:=fun δ:ℝ=>hurwitzCrossMeanIntegral (F δ) a b A B
  have t:|D*I 1-D*I 0|≤85*hurwitzCrossMeanPerimeter b B:=by
    obtain ⟨h1,h2⟩:=hurwitz_mean_determinant_bounds n.natAbs
    rw [←mul_sub,abs_mul,abs_of_nonneg (show 0≤D from h1)]
    exact (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans
      ((one_mul _).trans_le (hurwitz_cross_endpoint ab AB (Nat.cast_nonneg y) _ _ _ _ _))
  rw [hurwitz_cross_layer_reindex]
  apply (abs_sub_le _ (D*I 1) _).trans ((add_le_add e t).trans _)
  have z:=mul_le_mul_of_nonneg_right m (hurwitz_cross_perimeter_nonneg b B)
  unfold hurwitzCrossMeanPerimeter at z ⊢
  linarith only [z]

end YoungWu
end

-- CrossMeanBox
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu

noncomputable def hurwitzCrossDensityBox (p:ℕ) (s:Bool) (a b A B x X y Y D:ℕ):ℝ:=
  ∑l∈Ioc (max A y) B,∑n∈hurwitzCompactLevels D,∑k∈Ioc a b,
    hurwitzDeterminantDensity n.natAbs k l*
      hurwitzDeterminantLength k l (((p:ℤ)*n:ℤ):ℝ) s ((max x k:ℕ):ℝ) X y ((min Y (l-1):ℕ):ℝ)/k

noncomputable def hurwitzCrossRealBox (p:ℕ) (s:Bool) (a b A B x X y Y D:ℕ):ℝ:=
  ∑n∈hurwitzCompactLevels D,hurwitzCrossRealLayer p n s a b A B x X y Y

def hurwitzCrossMeanHeight (p b B X Y D:ℕ):ℕ:=min D ((X*B+Y*b)/p)

private theorem truncate {a b A B p:ℕ} (ab:a≤b) (AB:A≤B) (pp:0<p)
    (s:Bool) (x X y Y D:ℕ) (f:ℤ→ℝ)
    (h:∀n:ℤ,hurwitzCrossIntegerLayer p n s a b A B x X y Y=0 →
      hurwitzCrossRealLayer p n s a b A B x X y Y=0 → f n=0):
    ∑n∈hurwitzCompactLevels D,f n=∑n∈Ioc 0 (hurwitzCrossMeanHeight p b B X Y D:ℤ),f n:=by
  symm;apply sum_subset
  · intro n hn;simp only [hurwitzCompactLevels,hurwitzCrossMeanHeight,mem_erase,mem_Icc,mem_Ioc] at hn ⊢
    omega
  · intro n hn ho
    have off:(p:ℝ)*n≤0 ∨ (X:ℝ)*B+Y*b≤(p:ℝ)*n:=by
      rcases le_or_gt n 0 with e|e
      · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Int.cast_nonpos.mpr e))
      · right
        have ht:(X*B+Y*b)/p<n.natAbs:=by
          simp only [hurwitzCompactLevels,hurwitzCrossMeanHeight,mem_erase,mem_Icc,mem_Ioc] at hn ho;omega
        have l:X*B+Y*b≤p*n.natAbs:=(Nat.div_lt_iff_lt_mul pp |>.mp ht).le.trans_eq (Nat.mul_comm ..)
        have z:(n:ℝ)=(n.natAbs:ℝ):=by
          simpa only [Int.cast_natCast] using congrArg (fun t:ℤ=>(t:ℝ)) (show n=(n.natAbs:ℤ) by omega)
        rw [z];exact_mod_cast l
    exact (hurwitz_cross_layer_zero ab AB p n s x X y Y off).elim (h n)

theorem hurwitz_cross_density_box {a b A B p:ℕ} (ab:a≤b) (AB:A≤B) (pp:0<p)
    (s:Bool) (x X y Y D:ℕ):
    hurwitzCrossDensityBox p s a b A B x X y Y D=
    ∑n∈Ioc 0 (hurwitzCrossMeanHeight p b B X Y D:ℤ),hurwitzCrossIntegerLayer p n s a b A B x X y Y:=by
  rw [hurwitzCrossDensityBox,sum_comm]
  exact truncate ab AB pp s x X y Y D (fun n=>hurwitzCrossIntegerLayer p n s a b A B x X y Y)
    (fun _ e _=>e)

theorem hurwitz_cross_real_box {a b A B p:ℕ} (ab:a≤b) (AB:A≤B) (pp:0<p)
    (s:Bool) (x X y Y D:ℕ):
    hurwitzCrossRealBox p s a b A B x X y Y D=
    ∑n∈Ioc 0 (hurwitzCrossMeanHeight p b B X Y D:ℤ),hurwitzCrossRealLayer p n s a b A B x X y Y:=by
  exact truncate ab AB pp s x X y Y D (fun n=>hurwitzCrossRealLayer p n s a b A B x X y Y)
    (fun _ _ e=>e)

theorem hurwitz_cross_mean_box {ε:ℝ} (ep:0<ε):
    ∃K:ℝ,0≤K ∧ ∀{a b A B p:ℕ},a≤b → A≤B → 0<p →
    ∀(s:Bool) (x X y Y D:ℕ),
    let H:ℝ:=hurwitzCrossMeanHeight p b B X Y D
    |hurwitzCrossDensityBox p s a b A B x X y Y D-hurwitzCrossRealBox p s a b A B x X y Y D|≤
       K*H*H^ε*hurwitzCrossMeanPerimeter b B ∧
    |hurwitzCrossTotientBox p a b A B x X y Y-hurwitzCrossIndependentBox p a b A B x X y Y|≤
       8*((X:ℝ)*Y/p)*hurwitzCrossMeanPerimeter b B:=by
  obtain ⟨K,k0,e⟩:=hurwitz_cross_mean_layer ep
  refine ⟨K,k0,?_⟩
  intro a b A B p ab AB pp s x X y Y D
  let H:=hurwitzCrossMeanHeight p b B X Y D
  refine ⟨?_,hurwitz_cross_mean_independent ab AB p x X y Y⟩
  rw [hurwitz_cross_density_box ab AB pp,hurwitz_cross_real_box ab AB pp,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine (sum_le_sum (g:=fun _:ℤ=>K*(H:ℝ)^ε*hurwitzCrossMeanPerimeter b B) ?_).trans ?_
  · intro n hn
    have h:0<n ∧ n≤(H:ℤ):=mem_Ioc.mp hn
    apply (e ab AB p n s x X y Y h.1.ne').trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (show n.natAbs≤H by omega)) ep.le) k0)
      (hurwitz_cross_perimeter_nonneg _ _)
  · rw [sum_const,nsmul_eq_mul,Int.card_Ioc,sub_zero,Int.toNat_natCast]
    dsimp only [H];exact le_of_eq (by ring)

end YoungWu
end

-- CrossMeanCuts
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu

private noncomputable def overlap (a b c d:ℝ):ℝ:=max 0 (min b d-max a c)

private theorem overlap_zero {a b:ℝ} (ba:b≤a) (c d:ℝ):overlap a b c d=0:=
  max_eq_left (sub_nonpos.mpr ((min_le_left ..).trans (ba.trans (le_max_left ..))))

private theorem overlap_cut {a t b:ℝ} (at':a≤t) (tb:t≤b) (c d:ℝ):
    overlap a b c d=overlap a t c d+overlap t b c d:=by
  unfold overlap
  rcases le_total d t with dt|td
  · rw [min_eq_right (dt.trans tb),min_eq_right dt,
      max_eq_left (sub_nonpos.mpr (dt.trans (le_max_left t c))),add_zero]
  rcases le_total t c with tc|ct
  · rw [max_eq_right tc,max_eq_right (at'.trans tc),
      max_eq_left (sub_nonpos.mpr ((min_le_left t d).trans tc)),zero_add]
  have e:max a c≤t:=max_le at' ct
  have f:t≤ min b d:=le_min tb td
  rw [min_eq_left td,max_eq_left ct,max_eq_right (sub_nonneg.mpr (e.trans f)),
    max_eq_right (sub_nonneg.mpr e), max_eq_right (sub_nonneg.mpr f)]
  ring

private theorem overlap_increasing {f:ℝ→ℝ} (mono:Monotone f) {y t Y:ℝ} (yt:y≤t) (ty:t≤Y) (l a b:ℝ):
    overlap (f y) (f (min Y l)) a b=
      overlap (f y) (f (min t l)) a b+overlap (f t) (f (min Y l)) a b:=by
  rcases le_total t l with e|e
  · rw [min_eq_left e];exact overlap_cut (mono yt) (mono (le_min ty e)) a b
  · rw [min_eq_right e,min_eq_right (e.trans ty),overlap_zero (mono e),add_zero]

private theorem overlap_decreasing {f:ℝ→ℝ} (anti:Antitone f) {y t Y:ℝ} (yt:y≤t) (ty:t≤Y) (l a b:ℝ):
    overlap (f (min Y l)) (f y) a b=
      overlap (f (min t l)) (f y) a b+overlap (f (min Y l)) (f t) a b:=by
  rcases le_total t l with e|e
  · rw [min_eq_left e,add_comm];exact overlap_cut (anti (le_min ty e)) (anti yt) a b
  · rw [min_eq_right e,min_eq_right (e.trans ty),overlap_zero (anti e),add_zero]

theorem hurwitz_cross_chord_cut_h {x t X:ℝ} (xt:x≤t) (tx:t≤X) (m y Y:ℝ) (s:Bool) (k l:ℝ):
    hurwitzCrossChordWindow m 0 x X y Y s k l=
      hurwitzCrossChordWindow m 0 x t y Y s k l+hurwitzCrossChordWindow m 0 t X y Y s k l:=by
  have e:=overlap_cut xt tx (max k ((m+(if s then -(k*min Y l) else k*y))/l))
    ((m+(if s then -(k*y) else k*min Y l))/l)
  simp only [overlap,←max_assoc] at e
  simp only [hurwitzCrossChordWindow,hurwitzDeterminantLength,hurwitzDeterminantUpper,
    hurwitzDeterminantLower,sub_zero,←add_div]
  rw [e]

theorem hurwitz_cross_chord_cut_j {y t Y:ℝ} (yt:y≤t) (ty:t≤Y) (m x X:ℝ) (s:Bool)
    {k l:ℝ} (kp:0<k) (lp:0<l):
    hurwitzCrossChordWindow m 0 x X y Y s k l=
      hurwitzCrossChordWindow m 0 x X y t s k l+hurwitzCrossChordWindow m 0 x X t Y s k l:=by
  simp only [hurwitzCrossChordWindow,hurwitzDeterminantLength,hurwitzDeterminantUpper,
    hurwitzDeterminantLower,sub_zero,←add_div]
  cases s
  · have mono:Monotone (fun v:ℝ=>(m+k*v)/l):=fun _ _ h=>div_le_div_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h kp.le)) lp.le
    have e:=overlap_increasing mono yt ty l (max x k) X
    simp only [overlap,min_comm _ X,max_comm _ (max x k)] at e
    exact congrArg (fun a:ℝ=>a/k) e
  · have anti:Antitone (fun v:ℝ=>(m+ -(k*v))/l):=fun _ _ h=>div_le_div_of_nonneg_right
      (add_le_add le_rfl (neg_le_neg (mul_le_mul_of_nonneg_left h kp.le))) lp.le
    have e:=overlap_decreasing anti yt ty l (max x k) X
    simp only [overlap,min_comm _ X,max_comm _ (max x k)] at e
    exact congrArg (fun a:ℝ=>a/k) e

theorem hurwitz_cross_lower_cut {x t X:ℝ} (xt:x≤t) (tx:t≤X) (k:ℝ):
    hurwitzCrossLowerWidth x X k=hurwitzCrossLowerWidth x t k+hurwitzCrossLowerWidth t X k:=by
  simpa only [overlap,hurwitzCrossLowerWidth,min_self,min_eq_left tx] using overlap_cut xt tx k X

theorem hurwitz_cross_upper_cut {y t Y:ℝ} (yt:y≤t) (ty:t≤Y) (l:ℝ):
    hurwitzCrossUpperWidth y Y l=hurwitzCrossUpperWidth y t l+hurwitzCrossUpperWidth t Y l:=by
  simpa only [overlap,hurwitzCrossUpperWidth,max_self,max_eq_left yt] using overlap_cut yt ty y l

namespace HurwitzCrossRegular

variable {C:ℝ} {F G H:ℝ→ℝ→ℝ} {a b A B t:ℕ}

theorem join (g:HurwitzCrossRegular C G) (h:HurwitzCrossRegular C H) (ab:a≤b) (AB:A≤B)
    (eq:∀k l:ℝ,0<k → 0<l → F k l=G k l+H k l):
    hurwitzCrossMeanIntegral F a b A B=
      hurwitzCrossMeanIntegral G a b A B+hurwitzCrossMeanIntegral H a b A B:=by
  unfold hurwitzCrossMeanIntegral
  rw [←intervalIntegral.integral_add (g.inner ab AB) (h.inner ab AB),
    intervalIntegral.integral_of_le (Nat.cast_le.mpr ab),intervalIntegral.integral_of_le (Nat.cast_le.mpr ab)]
  apply setIntegral_congr_fun measurableSet_Ioc;intro k hk
  have kp:0<k:=(Nat.cast_nonneg _).trans_lt hk.1
  have e:=(Nat.cast_le.mpr AB:(A:ℝ)≤B)
  dsimp only
  rw [←intervalIntegral.integral_add ((g.right k kp).integral (Nat.cast_nonneg _) e)
    ((h.right k kp).integral (Nat.cast_nonneg _) e),intervalIntegral.integral_of_le e,intervalIntegral.integral_of_le e]
  exact setIntegral_congr_fun measurableSet_Ioc (fun l hl=>eq k l kp ((Nat.cast_nonneg _).trans_lt hl.1))

theorem split_first (h:HurwitzCrossRegular C F) (at':a≤t) (tb:t≤b) (AB:A≤B):
    hurwitzCrossMeanIntegral F a b A B=
      hurwitzCrossMeanIntegral F a t A B+hurwitzCrossMeanIntegral F t b A B:=
  (intervalIntegral.integral_add_adjacent_intervals (h.inner at' AB) (h.inner tb AB)).symm

theorem split_second (h:HurwitzCrossRegular C F) (ab:a≤b) (at':A≤t) (tb:t≤B):
    hurwitzCrossMeanIntegral F a b A B=
      hurwitzCrossMeanIntegral F a b A t+hurwitzCrossMeanIntegral F a b t B:=by
  unfold hurwitzCrossMeanIntegral
  rw [←intervalIntegral.integral_add (h.inner ab at') (h.inner ab tb),
    intervalIntegral.integral_of_le (Nat.cast_le.mpr ab),intervalIntegral.integral_of_le (Nat.cast_le.mpr ab)]
  apply setIntegral_congr_fun measurableSet_Ioc;intro k hk
  have r:=h.right k ((Nat.cast_nonneg _).trans_lt hk.1)
  exact (intervalIntegral.integral_add_adjacent_intervals
    (r.integral (Nat.cast_nonneg _) (Nat.cast_le.mpr at'))
    (r.integral (Nat.cast_nonneg _) (Nat.cast_le.mpr tb))).symm

end HurwitzCrossRegular
end YoungWu
end

-- CrossMeanCells
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu

private noncomputable def centered_box (p:ℕ) (s:Bool) (D a b A B x X y Y:ℕ):ℝ:=
  hurwitzCrossRealBox p s a b A B x X y Y D-hurwitzCrossIndependentBox p a b A B x X y Y

noncomputable def hurwitzCrossMeanAtom (p:ℕ) (s:Bool) (D k l h j:ℕ):ℝ:=
  hurwitzCrossRealBox p s (k-1) k (l-1) l (h-1) h (j-1) j D-
    hurwitzCrossIndependentBox p (k-1) k (l-1) l (h-1) h (j-1) j

private theorem axis {a b:ℕ} (ab:a≤b) (F:ℕ→ℕ→ℝ)
    (split:∀{a t b:ℕ},a≤t → t≤b → F a b=F a t+F t b):
    F a b=∑k∈Ioc a b,F (k-1) k:=by
  induction b,ab using Nat.le_induction with
  | base =>
    rw [Ioc_self,sum_empty]
    linarith only [split (le_refl a) (le_refl a)]
  | succ b ab ih =>
    rw [split ab (Nat.le_succ _),ih,sum_Ioc_succ_top ab,Nat.add_sub_cancel]

section
variable (p:ℕ) (s:Bool) (D:ℕ) {a t b A B x X y Y:ℕ}

private theorem by_k (at':a≤t) (tb:t≤b) (AB:A≤B):
    centered_box p s D a b A B x X y Y=
      centered_box p s D a t A B x X y Y+centered_box p s D t b A B x X y Y:=by
  unfold centered_box
  rw [sub_add_sub_comm]
  congr 1
  · unfold hurwitzCrossRealBox hurwitzCrossRealLayer
    rw [←sum_add_distrib]
    apply sum_congr rfl;intro n _
    rw [←mul_add]
    exact congrArg _ ((hurwitz_cross_chord_regular le_rfl (Nat.cast_nonneg y) ((p:ℝ)*n) x X Y s).split_first at' tb AB)
  · unfold hurwitzCrossIndependentBox
    have r:=hurwitz_cross_width_lower (Nat.cast_nonneg x) (Nat.cast_nonneg X)
    rw [←intervalIntegral.integral_add_adjacent_intervals
      (r.integral (Nat.cast_nonneg _) (Nat.cast_le.mpr at'))
      (r.integral (Nat.cast_nonneg _) (Nat.cast_le.mpr tb))]
    ring

private theorem by_l (ab:a≤b) (at':A≤t) (tb:t≤B):
    centered_box p s D a b A B x X y Y=
      centered_box p s D a b A t x X y Y+centered_box p s D a b t B x X y Y:=by
  unfold centered_box
  rw [sub_add_sub_comm]
  congr 1
  · unfold hurwitzCrossRealBox hurwitzCrossRealLayer
    rw [←sum_add_distrib]
    apply sum_congr rfl;intro n _
    rw [←mul_add]
    exact congrArg _ ((hurwitz_cross_chord_regular le_rfl (Nat.cast_nonneg y) ((p:ℝ)*n) x X Y s).split_second ab at' tb)
  · unfold hurwitzCrossIndependentBox
    have r:=hurwitz_cross_width_upper (Nat.cast_nonneg y) (Nat.cast_nonneg Y)
    rw [←intervalIntegral.integral_add_adjacent_intervals
      (r.integral (Nat.cast_nonneg _) (Nat.cast_le.mpr at'))
      (r.integral (Nat.cast_nonneg _) (Nat.cast_le.mpr tb))]
    ring

private theorem by_h (ab:a≤b) (AB:A≤B) (xt:x≤t) (tx:t≤X):
    centered_box p s D a b A B x X y Y=
      centered_box p s D a b A B x t y Y+centered_box p s D a b A B t X y Y:=by
  unfold centered_box
  rw [sub_add_sub_comm]
  congr 1
  · unfold hurwitzCrossRealBox hurwitzCrossRealLayer
    rw [←sum_add_distrib]
    apply sum_congr rfl;intro n _
    rw [←mul_add]
    apply congrArg
    exact (hurwitz_cross_chord_regular le_rfl (Nat.cast_nonneg y) ((p:ℝ)*n) x t Y s).join
      (hurwitz_cross_chord_regular le_rfl (Nat.cast_nonneg y) ((p:ℝ)*n) t X Y s) ab AB
      (fun k l _ _=>hurwitz_cross_chord_cut_h (Nat.cast_le.mpr xt) (Nat.cast_le.mpr tx) _ _ _ _ k l)
  · unfold hurwitzCrossIndependentBox
    have r (i j:ℕ):= (hurwitz_cross_width_lower (Nat.cast_nonneg i) (Nat.cast_nonneg j)).integral
      (Nat.cast_nonneg a) (Nat.cast_le.mpr ab)
    have e:(∫k in (a:ℝ)..b,hurwitzCrossLowerWidth x X k)=
        (∫k in (a:ℝ)..b,hurwitzCrossLowerWidth x t k)+(∫k in (a:ℝ)..b,hurwitzCrossLowerWidth t X k):=by
      rw [←intervalIntegral.integral_add (r x t) (r t X)]
      exact intervalIntegral.integral_congr (fun k _=>hurwitz_cross_lower_cut (Nat.cast_le.mpr xt) (Nat.cast_le.mpr tx) k)
    rw [e];ring

private theorem by_j (ab:a≤b) (AB:A≤B) (yt:y≤t) (ty:t≤Y):
    centered_box p s D a b A B x X y Y=
      centered_box p s D a b A B x X y t+centered_box p s D a b A B x X t Y:=by
  unfold centered_box
  rw [sub_add_sub_comm]
  congr 1
  · unfold hurwitzCrossRealBox hurwitzCrossRealLayer
    rw [←sum_add_distrib]
    apply sum_congr rfl;intro n _
    rw [←mul_add]
    apply congrArg
    exact (hurwitz_cross_chord_regular le_rfl (Nat.cast_nonneg y) ((p:ℝ)*n) x X t s).join
      (hurwitz_cross_chord_regular le_rfl (Nat.cast_nonneg t) ((p:ℝ)*n) x X Y s) ab AB
      (fun _ _ kp lp=>hurwitz_cross_chord_cut_j (Nat.cast_le.mpr yt) (Nat.cast_le.mpr ty) _ _ _ _ kp lp)
  · unfold hurwitzCrossIndependentBox
    have r (i j:ℕ):=(hurwitz_cross_width_upper (Nat.cast_nonneg i) (Nat.cast_nonneg j)).integral
      (Nat.cast_nonneg A) (Nat.cast_le.mpr AB)
    have e:(∫l in (A:ℝ)..B,hurwitzCrossUpperWidth y Y l)=
        (∫l in (A:ℝ)..B,hurwitzCrossUpperWidth y t l)+(∫l in (A:ℝ)..B,hurwitzCrossUpperWidth t Y l):=by
      rw [←intervalIntegral.integral_add (r y t) (r t Y)]
      exact intervalIntegral.integral_congr (fun l _=>hurwitz_cross_upper_cut (Nat.cast_le.mpr yt) (Nat.cast_le.mpr ty) l)
    rw [e];ring

end

theorem hurwitz_cross_mean_cells (p:ℕ) (s:Bool) (D:ℕ) {a b A B x X y Y:ℕ}
    (ab:a≤b) (AB:A≤B) (xx:x≤X) (yy:y≤Y):
    hurwitzCrossRealBox p s a b A B x X y Y D-hurwitzCrossIndependentBox p a b A B x X y Y=
      ∑k∈Ioc a b,∑l∈Ioc A B,∑h∈Ioc x X,∑j∈Ioc y Y,hurwitzCrossMeanAtom p s D k l h j:=by
  refine (axis ab (fun u v=>centered_box p s D u v A B x X y Y)
    (fun h i=>by_k p s D h i AB)).trans ?_
  apply sum_congr rfl;intro k _
  refine (axis AB (fun u v=>centered_box p s D (k-1) k u v x X y Y)
    (fun h i=>by_l p s D (Nat.sub_le ..) h i)).trans ?_
  apply sum_congr rfl;intro l _
  refine (axis xx (fun u v=>centered_box p s D (k-1) k (l-1) l u v y Y)
    (fun h i=>by_h p s D (Nat.sub_le ..) (Nat.sub_le ..) h i)).trans ?_
  apply sum_congr rfl;intro h _
  exact axis yy (fun u v=>centered_box p s D (k-1) k (l-1) l (h-1) h u v)
    (fun e f=>by_j p s D (Nat.sub_le ..) (Nat.sub_le ..) e f)

end YoungWu
end

-- CrossMeanTailInterval
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu

private theorem tot_cap {M r:ℝ} (r0:0≤r) (rm:r≤M):
    |hurwitzTotientDiscrepancy r|≤3*(1+log (2+M)):=by
  have z:0≤M:=r0.trans rm
  have lg:=log_nonneg (by linarith:1≤2+M)
  rcases lt_or_ge r 1 with h|h
  · rw [hurwitz_totient_small h,abs_mul,abs_neg,
      abs_of_nonneg (by positivity:0≤6/π^2),abs_of_nonneg r0]
    have c:(6:ℝ)/π^2≤1:=(div_le_one (sq_pos_of_pos pi_pos)).mpr (by nlinarith [pi_gt_three])
    exact (mul_le_mul_of_nonneg_right c r0).trans (by linarith)
  · exact (hurwitz_totient_large h).trans (by
      linarith [log_le_log (zero_lt_one.trans_le h) (by linarith:r≤2+M)])

private theorem compact_prefix {D:ℕ} {r:ℝ} (r0:0≤r) (rd:⌊r⌋₊≤D):
    (∑n∈hurwitzCompactLevels D,if 0<(n:ℝ) ∧ (n:ℝ)≤r then hurwitzMeanDeterminant n.natAbs else 0)=
      (6/π^2)*hurwitzTotientCount ⌊r⌋₊:=by
  rw [←sum_filter,hurwitzTotientCount,mul_sum]
  apply sum_bij (fun n _=>n.natAbs)
  · intro n hn
    obtain ⟨_,np,nr⟩:=mem_filter.mp hn
    have pos:0<n:=Int.cast_pos.mp np
    have eq:(n.natAbs:ℝ)=(n:ℝ):=by rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos np]
    exact mem_Icc.mpr ⟨by omega,(Nat.le_floor_iff r0).mpr (eq.trans_le nr)⟩
  · intro n hn k hk eq
    have p:0<n:=Int.cast_pos.mp (mem_filter.mp hn).2.1
    have q:0<k:=Int.cast_pos.mp (mem_filter.mp hk).2.1
    omega
  · intro k hk
    obtain ⟨kp,kr⟩:=mem_Icc.mp hk
    refine ⟨k,mem_filter.mpr ⟨?_,?_,?_⟩,by simp⟩
    · simp only [hurwitzCompactLevels,mem_erase,mem_Icc];omega
    · exact_mod_cast (by omega:0<k)
    · rw [Int.cast_natCast];exact (Nat.le_floor_iff r0).mp kr
  · intro _ _;rfl

theorem hurwitz_cross_tail_interval {D:ℕ} {M L U:ℝ}
    (l0:0≤L) (lu:L≤U) (um:U≤M) (md:⌊M⌋₊≤D):
    |(∑n∈hurwitzCompactLevels D,if L<(n:ℝ) ∧ (n:ℝ)≤U then hurwitzMeanDeterminant n.natAbs else 0)-
      (6/π^2)^2*(U-L)|≤6*(1+log (2+M)):=by
  let S (r:ℝ):=∑n∈hurwitzCompactLevels D,if 0<(n:ℝ) ∧ (n:ℝ)≤r then hurwitzMeanDeterminant n.natAbs else 0
  have e:(∑n∈hurwitzCompactLevels D,if L<(n:ℝ) ∧ (n:ℝ)≤U then hurwitzMeanDeterminant n.natAbs else 0)=
      S U-S L:=by
    dsimp only [S];rw [←sum_sub_distrib];apply sum_congr rfl;intro n _
    split_ifs <;> grind
  have u0:=l0.trans lu
  have ud:⌊U⌋₊≤D:=(Nat.floor_mono um).trans md
  have ld:⌊L⌋₊≤D:=(Nat.floor_mono lu).trans ud
  have id:S U-S L-(6/π^2)^2*(U-L)=
      (6/π^2)*(hurwitzTotientDiscrepancy U-hurwitzTotientDiscrepancy L):=by
    dsimp only [S,hurwitzTotientDiscrepancy]
    rw [compact_prefix u0 ud,compact_prefix l0 ld];ring
  have c:(6:ℝ)/π^2≤1:=(div_le_one (sq_pos_of_pos pi_pos)).mpr (by nlinarith [pi_gt_three])
  rw [e,id,abs_mul,abs_of_nonneg (by positivity:0≤6/π^2)]
  apply (mul_le_mul_of_nonneg_right c (abs_nonneg _)).trans
  rw [one_mul]
  exact (abs_sub ..).trans ((add_le_add (tot_cap u0 um) (tot_cap l0 (lu.trans um))).trans_eq (by ring))

end YoungWu
end

-- CrossMeanTailChord
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu

private noncomputable def left (s:Bool) (y J:ℝ):ℝ:=if s then -J else y
private noncomputable def right (s:Bool) (y J:ℝ):ℝ:=if s then -y else J

private theorem vertical_q {k l:ℝ} (kp:0<k) (lp:0<l) (m x X y Y:ℝ) (s:Bool):
    hurwitzCrossChordWindow m 0 x X y Y s k l=
      max 0 (min (right s y (min Y l)) ((l*X-m)/k)-
        max (left s y (min Y l)) ((l*max x k-m)/k))/l:=by
  let f:ℝ→ℝ:=fun h=>(l*h-m)/k
  have mono:Monotone f:=fun _ _ h=>div_le_div_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_left h lp.le) le_rfl) kp.le
  have diff (a b:ℝ):(a-b)/k=(f a-f b)/l:=by dsimp only [f];field_simp;ring
  have plus (v:ℝ):f ((m+k*v)/l)=v:=by dsimp only [f];field_simp;ring
  have minus (v:ℝ):f ((m+ -(k*v))/l)= -v:=by dsimp only [f];field_simp;ring
  rw [hurwitzCrossChordWindow,hurwitzDeterminantLength,hurwitzDeterminantLower,hurwitzDeterminantUpper,
    sub_zero,←max_div_div_right kp.le,zero_div,diff,mono.map_min,mono.map_max,
    ←max_div_div_right lp.le,zero_div,min_comm (f X),max_comm (f (max x k))]
  cases s <;>simp only [right,left,Bool.false_eq_true,ite_true,ite_false,plus,minus] <;>rfl

private noncomputable def hit (p k l u X:ℝ) (n:ℤ) (q:ℝ):ℝ:=
  if (l*u-k*q)/p<(n:ℝ) ∧ (n:ℝ)≤(l*X-k*q)/p then hurwitzMeanDeterminant n.natAbs else 0

private theorem hit_indicator {k p:ℝ} (kp:0<k) (pp:0<p) (l u X:ℝ) (n:ℤ):
    hit p k l u X n=(Set.Ioc ((l*u-p*n)/k) ((l*X-p*n)/k)).indicator
      (fun _=>hurwitzMeanDeterminant n.natAbs):=by
  funext q
  have h:(l*u-k*q)/p<(n:ℝ) ∧ (n:ℝ)≤(l*X-k*q)/p ↔
      q∈Set.Ioc ((l*u-p*n)/k) ((l*X-p*n)/k):=by
    rw [Set.mem_Ioc,div_lt_iff₀ pp,le_div_iff₀ pp,div_lt_iff₀ kp,le_div_iff₀ kp]
    constructor <;> rintro ⟨_,_⟩ <;>constructor <;>linarith
  simp only [hit,h,Set.indicator]

private theorem hit_int {k p:ℝ} (kp:0<k) (pp:0<p) (l u X:ℝ) (n:ℤ) (a b:ℝ):
    IntervalIntegrable (hit p k l u X n) volume a b:=by
  rw [hit_indicator kp pp,intervalIntegrable_iff]
  exact (integrableOn_const (C:=hurwitzMeanDeterminant n.natAbs) measure_Ioc_lt_top.ne).indicator measurableSet_Ioc

private theorem hit_chord {k l p:ℝ} (kp:0<k) (lp:0<l) (pp:0<p) (x X y Y:ℝ)
    (s:Bool) (n:ℤ) (ab:left s y (min Y l)≤right s y (min Y l)):
    hurwitzMeanDeterminant n.natAbs*hurwitzCrossChordWindow (p*n) 0 x X y Y s k l=
      (∫q in left s y (min Y l)..right s y (min Y l),hit p k l (max x k) X n q)/l:=by
  rw [vertical_q kp lp,hit_indicator kp pp,intervalIntegral.integral_of_le ab,
      setIntegral_indicator measurableSet_Ioc,Set.Ioc_inter_Ioc,setIntegral_const,
      smul_eq_mul,Real.volume_real_Ioc,max_comm _ (0:ℝ)]
  ring

private theorem local_sum {k l p b B X y Y:ℝ} {D:ℕ} (s:Bool) (kp:0<k) (lp:0<l)
    (pp:0<p) (kb:k≤b) (lB:l≤B) (y0:0≤y) (yJ:y≤ min Y l)
    {u:ℝ} (ku:k≤u) (ux:u≤X) (md:⌊(X*B+b*Y)/p⌋₊≤D)
    {q:ℝ} (hq:q∈Set.Ioc (left s y (min Y l)) (right s y (min Y l))):
    |(∑n∈hurwitzCompactLevels D,hit p k l u X n q)-(6/π^2)^2*(l*(X-u)/p)|≤
      6*(1+log (2+(X*B+b*Y)/p)):=by
  have Y0:=y0.trans (yJ.trans (min_le_left ..))
  have X0:0≤X:=(kp.le.trans ku).trans ux
  have ql:q≤l:=by
    have h:=hq.2
    cases s <;>simp only [right,Bool.false_eq_true,ite_true,ite_false] at h
    · exact h.trans (min_le_right ..)
    · linarith
  have qy:-Y≤q:=by
    have h:=hq.1
    cases s <;>simp only [left,Bool.false_eq_true,ite_true,ite_false] at h
    · linarith
    · exact (neg_le_neg (min_le_left ..)).trans h.le
  have l0:0≤(l*u-k*q)/p:=div_nonneg (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left ql kp.le).trans
    ((mul_comm k l).trans_le (mul_le_mul_of_nonneg_left ku lp.le)))) pp.le
  have lu:(l*u-k*q)/p≤(l*X-k*q)/p:=div_le_div_of_nonneg_right (sub_le_sub
    (mul_le_mul_of_nonneg_left ux lp.le) le_rfl) pp.le
  have um:(l*X-k*q)/p≤(X*B+b*Y)/p:=by
    apply div_le_div_of_nonneg_right _ pp.le
    linarith only [mul_le_mul_of_nonneg_left qy kp.le,
      mul_le_mul_of_nonneg_right lB X0,mul_le_mul_of_nonneg_right kb Y0]
  rw [show l*(X-u)/p=(l*X-k*q)/p-(l*u-k*q)/p by ring]
  exact hurwitz_cross_tail_interval l0 lu um md

end YoungWu
end

-- CrossMeanTailPoint
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu



private theorem empty_window {x X y Y k l:ℝ} (kp:0<k) (lp:0<l)
    (off:¬(max x k≤X ∧ y≤ min Y l)):
    hurwitzCrossLowerWidth x X k*hurwitzCrossUpperWidth y Y l=0 ∧
    ∀(s:Bool) (m:ℝ),hurwitzCrossChordWindow m 0 x X y Y s k l=0:=by
  rcases not_and_or.mp off with h|h
  · have le: X≤ max x k:=le_of_not_ge h
    refine ⟨by rw [hurwitzCrossLowerWidth,max_eq_left (sub_nonpos.mpr le),zero_mul],?_⟩
    intro s m;rw [vertical_q kp lp,max_eq_left _,zero_div]
    exact sub_nonpos.mpr ((min_le_right ..).trans
      ((div_le_div_of_nonneg_right (sub_le_sub (mul_le_mul_of_nonneg_left le lp.le) le_rfl) kp.le).trans
        (le_max_right ..)))
  · have le:min Y l≤y:=le_of_not_ge h
    refine ⟨by rw [hurwitzCrossUpperWidth,max_eq_left (sub_nonpos.mpr le),mul_zero],?_⟩
    intro s m;rw [vertical_q kp lp,max_eq_left _,zero_div]
    have e:right s y (min Y l)≤left s y (min Y l):=by cases s <;>simp [right,left,le]
    exact sub_nonpos.mpr ((min_le_left ..).trans (e.trans (le_max_left ..)))

private theorem hit_sum_integral {p k l x X y Y:ℝ} (kp:0<k) (lp:0<l) (pp:0<p)
    (s:Bool) (D:ℕ) (ab:left s y (min Y l)≤right s y (min Y l)):
    (∑n∈hurwitzCompactLevels D,hurwitzMeanDeterminant n.natAbs*
      hurwitzCrossChordWindow (p*n) 0 x X y Y s k l)=
      (∫q in left s y (min Y l)..right s y (min Y l),∑n∈hurwitzCompactLevels D,
        hit p k l (max x k) X n q)/l:=by
  rw [intervalIntegral.integral_finsetSum (fun n _=>hit_int kp pp l (max x k) X n _ _),sum_div]
  exact sum_congr rfl (fun n _=>hit_chord kp lp pp _ _ _ _ s n ab)

theorem hurwitz_cross_tail_point {k l p b B X y Y:ℝ} {D:ℕ} (s:Bool) (x:ℝ)
    (kp:0<k) (lp:0<l) (pp:0<p) (kb:k≤b) (lB:l≤B) (X0:0≤X) (y0:0≤y) (Y0:0≤Y)
    (md:⌊(X*B+b*Y)/p⌋₊≤D):
    |(∑n∈hurwitzCompactLevels D,hurwitzMeanDeterminant n.natAbs*
      hurwitzCrossChordWindow (p*n) 0 x X y Y s k l)-
      (6/π^2)^2/p*(hurwitzCrossLowerWidth x X k*hurwitzCrossUpperWidth y Y l)|≤
    6*(1+log (2+(X*B+b*Y)/p))*(min Y l/l):=by
  let M:=(X*B+b*Y)/p
  let C:=6*(1+log (2+M))
  have m0:0≤M:=div_nonneg (add_nonneg (mul_nonneg X0 (lp.le.trans lB))
    (mul_nonneg (kp.le.trans kb) Y0)) pp.le
  have c0:0≤C:=by
    have e:=log_nonneg (show 1≤2+M by linarith)
    dsimp only [C];positivity
  by_cases valid:max x k≤X ∧ y≤ min Y l
  · let i:=left s y (min Y l)
    let j:=right s y (min Y l)
    let G (n:ℤ):=hit p k l (max x k) X n
    let S (q:ℝ):=∑n∈hurwitzCompactLevels D,G n q
    let c:=(6/π^2)^2*(l*(X-max x k)/p)
    have len:j-i=min Y l-y:=by cases s <;>simp [i,j,left,right,sub_eq_add_neg,add_comm]
    have ij:i≤j:=sub_nonneg.mp (len.symm ▸ sub_nonneg.mpr valid.2)
    have si:IntervalIntegrable S volume i j:=by
      rw [show S=(∑n∈hurwitzCompactLevels D,fun q=>G n q) from by funext q; rw [Finset.sum_apply]]
      exact IntervalIntegrable.sum _ (fun n _=>hit_int kp pp _ _ _ _ i j)
    have a:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=i) (b:=j) (C:=C)
      (f:=fun q=>S q-c) (fun q hq=>by
        rw [Set.uIoc_of_le ij] at hq
        exact (Real.norm_eq_abs _).trans_le (local_sum s kp lp pp kb lB y0 valid.2
          (le_max_right x k) valid.1 md hq))
    rw [Real.norm_eq_abs,intervalIntegral.integral_sub si intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul,abs_of_nonneg (sub_nonneg.mpr ij)] at a
    have eq:(6/π^2)^2/p*(hurwitzCrossLowerWidth x X k*hurwitzCrossUpperWidth y Y l)=
        (j-i)*c/l:=by
      rw [hurwitzCrossLowerWidth,hurwitzCrossUpperWidth,max_eq_right (sub_nonneg.mpr valid.1),
        max_eq_right (sub_nonneg.mpr valid.2),len]
      dsimp only [c];field_simp
    rw [hit_sum_integral kp lp pp s D ij,eq,←sub_div,abs_div,abs_of_pos lp,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (a.trans (mul_le_mul_of_nonneg_left
      (len.trans_le (sub_le_self _ y0)) c0)) lp.le
  · obtain ⟨w,zero⟩:=empty_window kp lp valid
    simp only [zero,w,mul_zero,sum_const_zero,sub_zero,abs_zero]
    exact mul_nonneg c0 (div_nonneg (le_min Y0 lp.le) lp.le)

end YoungWu
end

-- CrossMeanTailReal
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu

noncomputable def hurwitzCrossHaarBox (p:ℝ) (s:Bool) (D:ℕ) (a b A B x X y Y:ℝ):ℝ:=
  ∑n∈hurwitzCompactLevels D,hurwitzMeanDeterminant n.natAbs*
    (∫k in a..b,∫l in A..B,hurwitzCrossChordWindow (p*n) 0 x X y Y s k l)

noncomputable def hurwitzCrossFlatBox (p a b A B x X y Y:ℝ):ℝ:=
  (1/p)*((6/π^2)*(∫k in a..b,hurwitzCrossLowerWidth x X k))*
    ((6/π^2)*(∫l in A..B,hurwitzCrossUpperWidth y Y l))

noncomputable def hurwitzCrossGapBox (p:ℝ) (s:Bool) (D:ℕ) (a b A B x X y Y:ℝ):ℝ:=
  hurwitzCrossHaarBox p s D a b A B x X y Y-hurwitzCrossFlatBox p a b A B x X y Y

theorem hurwitz_cross_haar_nat (p:ℕ) (s:Bool) (D a b A B x X y Y:ℕ):
    hurwitzCrossHaarBox p s D a b A B x X y Y=hurwitzCrossRealBox p s a b A B x X y Y D:=rfl

theorem hurwitz_cross_gap_nat (p:ℕ) (s:Bool) (D a b A B x X y Y:ℕ):
    hurwitzCrossGapBox p s D a b A B x X y Y=
      hurwitzCrossRealBox p s a b A B x X y Y D-hurwitzCrossIndependentBox p a b A B x X y Y:=rfl

structure HurwitzCrossAdditive (F:ℝ→ℝ→ℝ→ℝ→ℝ→ℝ→ℝ→ℝ→ℝ):Prop where
  cut_k:∀{a b A B x X y Y t:ℝ},0≤a → a≤t → t≤b → 0≤A → A≤B → 0≤x → x≤X → 0≤y → y≤Y →
    F a b A B x X y Y=F a t A B x X y Y+F t b A B x X y Y
  cut_l:∀{a b A B x X y Y t:ℝ},0≤a → a≤b → 0≤A → A≤t → t≤B → 0≤x → x≤X → 0≤y → y≤Y →
    F a b A B x X y Y=F a b A t x X y Y+F a b t B x X y Y
  cut_h:∀{a b A B x X y Y t:ℝ},0≤a → a≤b → 0≤A → A≤B → 0≤x → x≤t → t≤X → 0≤y → y≤Y →
    F a b A B x X y Y=F a b A B x t y Y+F a b A B t X y Y
  cut_j:∀{a b A B x X y Y t:ℝ},0≤a → a≤b → 0≤A → A≤B → 0≤x → x≤X → 0≤y → y≤t → t≤Y →
    F a b A B x X y Y=F a b A B x X y t+F a b A B x X t Y

theorem HurwitzCrossRegular.real_inner {C a b A B:ℝ} {F:ℝ→ℝ→ℝ}
    (h:HurwitzCrossRegular C F) (a0:0≤a) (ab:a≤b) (A0:0≤A) (AB:A≤B):
    IntervalIntegrable (fun k=>∫l in A..B,F k l) volume a b:=by
  have m:Measurable (fun k=>∫l in A..B,F k l):=by
    simp_rw [intervalIntegral.integral_of_le AB]
    exact (h.meas.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Set.Ioc A B))).measurable
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mpr
  apply IntegrableOn.of_bound measure_Ioc_lt_top m.aestronglyMeasurable (C*(B-A))
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with k hk
  exact (Real.norm_eq_abs _).trans_le ((h.right k (a0.trans_lt hk.1)).mass A0 AB)

noncomputable def hurwitzCrossHaarDensity (p:ℝ) (s:Bool) (D:ℕ) (x X y Y k l:ℝ):ℝ:=
  ∑n∈hurwitzCompactLevels D,hurwitzMeanDeterminant n.natAbs*hurwitzCrossChordWindow (p*n) 0 x X y Y s k l

noncomputable def hurwitzCrossFlatDensity (p x X y Y k l:ℝ):ℝ:=
  (6/π^2)^2/p*(hurwitzCrossLowerWidth x X k*hurwitzCrossUpperWidth y Y l)

private noncomputable def column (p:ℝ) (s:Bool) (D:ℕ) (A B x X y Y k:ℝ):ℝ:=
  ∑n∈hurwitzCompactLevels D,hurwitzMeanDeterminant n.natAbs*
    (∫l in A..B,hurwitzCrossChordWindow (p*n) 0 x X y Y s k l)

section
variable {a b A B x X y Y:ℝ} (p:ℝ) (s:Bool) (D:ℕ)

private theorem outer_identity (a0:0≤a) (ab:a≤b) (A0:0≤A) (AB:A≤B) (y0:0≤y):
    IntervalIntegrable (column p s D A B x X y Y) volume a b ∧
    hurwitzCrossHaarBox p s D a b A B x X y Y=(∫k in a..b,column p s D A B x X y Y k):=by
  let G (n:ℤ) (k:ℝ):=hurwitzMeanDeterminant n.natAbs*
    (∫l in A..B,hurwitzCrossChordWindow (p*n) 0 x X y Y s k l)
  have gi (n:ℤ) (_:n∈hurwitzCompactLevels D):IntervalIntegrable (G n) volume a b:=
    ((hurwitz_cross_chord_regular le_rfl y0 (p*n) x X Y s).real_inner a0 ab A0 AB).const_mul _
  constructor
  · rw [show column p s D A B x X y Y=(∑n∈hurwitzCompactLevels D,fun k=>G n k)
        from by funext k;rw [Finset.sum_apply];rfl]
    exact IntervalIntegrable.sum _ gi
  · change _=∫k in a..b,∑n∈hurwitzCompactLevels D,G n k
    rw [intervalIntegral.integral_finsetSum gi]
    apply sum_congr rfl;intro n _
    exact (intervalIntegral.integral_const_mul _ _).symm

private theorem inner_identity (A0:0≤A) (AB:A≤B) (y0:0≤y) {k:ℝ} (kp:0<k):
    IntervalIntegrable (hurwitzCrossHaarDensity p s D x X y Y k) volume A B ∧
    column p s D A B x X y Y k=(∫l in A..B,hurwitzCrossHaarDensity p s D x X y Y k l):=by
  let G (n:ℤ) (l:ℝ):=hurwitzMeanDeterminant n.natAbs*hurwitzCrossChordWindow (p*n) 0 x X y Y s k l
  have gi (n:ℤ) (_:n∈hurwitzCompactLevels D):IntervalIntegrable (G n) volume A B:=
    (((hurwitz_cross_chord_regular le_rfl y0 (p*n) x X Y s).right k kp).integral A0 AB).const_mul _
  constructor
  · rw [show hurwitzCrossHaarDensity p s D x X y Y k=(∑n∈hurwitzCompactLevels D,fun l=>G n l)
        from by funext l;rw [Finset.sum_apply];rfl]
    exact IntervalIntegrable.sum _ gi
  · change _=∫l in A..B,∑n∈hurwitzCompactLevels D,G n l
    rw [intervalIntegral.integral_finsetSum gi]
    apply sum_congr rfl;intro n _
    exact (intervalIntegral.integral_const_mul _ _).symm

theorem hurwitz_cross_haar_integral (a0:0≤a) (ab:a≤b) (A0:0≤A) (AB:A≤B)
    (x X:ℝ) (y0:0≤y) (Y:ℝ):
    hurwitzCrossHaarBox p s D a b A B x X y Y=
      ∫k in a..b,∫l in A..B,hurwitzCrossHaarDensity p s D x X y Y k l:=by
  rw [(outer_identity p s D a0 ab A0 AB y0).2,intervalIntegral.integral_of_le ab,
      intervalIntegral.integral_of_le ab]
  exact setIntegral_congr_fun measurableSet_Ioc
    (fun k hk=>(inner_identity p s D A0 AB y0 (a0.trans_lt hk.1)).2)

theorem hurwitz_cross_flat_integral (a b A B x X y Y:ℝ):
    hurwitzCrossFlatBox p a b A B x X y Y=
      ∫k in a..b,∫l in A..B,hurwitzCrossFlatDensity p x X y Y k l:=by
  simp only [hurwitzCrossFlatBox,hurwitzCrossFlatDensity,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]
  ring

theorem hurwitz_cross_gap_integral (a0:0≤a) (ab:a≤b) (A0:0≤A) (AB:A≤B)
    (x0:0≤x) (xx:x≤X) (y0:0≤y) (yy:y≤Y):
    hurwitzCrossGapBox p s D a b A B x X y Y=
      ∫k in a..b,∫l in A..B,
        hurwitzCrossHaarDensity p s D x X y Y k l-hurwitzCrossFlatDensity p x X y Y k l:=by
  obtain ⟨ci,eq⟩:=outer_identity (x:=x) (X:=X) (Y:=Y) p s D a0 ab A0 AB y0
  let C:=(6/π^2)^2/p
  let R:=∫l in A..B,hurwitzCrossUpperWidth y Y l
  have r:hurwitzCrossFlatBox p a b A B x X y Y=
      ∫k in a..b,C*(hurwitzCrossLowerWidth x X k*R):=by
    rw [hurwitzCrossFlatBox,intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const]
    dsimp only [R,C];ring
  have lo:=(hurwitz_cross_width_lower x0 (x0.trans xx)).integral a0 ab
  have hi:=(hurwitz_cross_width_upper y0 (y0.trans yy)).integral A0 AB
  rw [hurwitzCrossGapBox,eq,r,←intervalIntegral.integral_sub ci ((lo.mul_const R).const_mul C),
      intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le ab]
  apply setIntegral_congr_fun measurableSet_Ioc;intro k hk
  obtain ⟨si,eq'⟩:=inner_identity (x:=x) (X:=X) (Y:=Y) p s D A0 AB y0 (a0.trans_lt hk.1)
  dsimp only [hurwitzCrossFlatDensity,C,R]
  rw [eq',intervalIntegral.integral_sub si ((hi.const_mul _).const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

end
end YoungWu
end

-- CrossMeanTailHeight
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu




private theorem capped {p k l x X y Y M:ℝ} (pp:0<p) (kp:0<k) (lp:0<l)
    (X0:0≤X) (y0:0≤y) (Y0:0≤Y) (s:Bool) (D:ℕ)
    (cap:(X*l+k*min Y l)/p≤M):
    hurwitzCrossHaarDensity p s D x X y Y k l=
      ∑n∈Ioc 0 ((min D ⌊M⌋₊:ℕ):ℤ),hurwitzMeanDeterminant n.natAbs*
        hurwitzCrossChordWindow (p*n) 0 x X y Y s k l:=by
  have m0:0≤M:=le_trans (div_nonneg (add_nonneg (mul_nonneg X0 lp.le)
    (mul_nonneg kp.le (le_min Y0 lp.le))) pp.le) cap
  symm;apply sum_subset
  · intro n hn;simp only [mem_Ioc,hurwitzCompactLevels,mem_erase,mem_Icc] at hn ⊢;omega
  intro n hn no
  have off:p*n≤0 ∨ X*l+min Y l*k≤p*n:=by
    rcases le_or_gt n 0 with h|h
    · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos pp.le (Int.cast_nonpos.mpr h))
    · have mn:⌊M⌋₊<n.natAbs:=by
        simp only [mem_Ioc,hurwitzCompactLevels,mem_erase,mem_Icc] at hn no;omega
      have mn':M<(n:ℝ):=by
        have e:=(Nat.floor_lt m0).mp mn
        rwa [Nat.cast_natAbs,Int.cast_abs,abs_of_pos (Int.cast_pos.mpr h)] at e
      right
      rw [mul_comm (min Y l),mul_comm p]
      exact (div_le_iff₀ pp).mp (cap.trans mn'.le)
  have zero:=outside kp lp le_rfl le_rfl le_rfl X0 y0 (le_min Y0 lp.le) x s off
  simp only [hurwitzCrossChordWindow,sub_zero,min_eq_left (min_le_right Y l)] at zero ⊢
  rw [zero,mul_zero]

theorem hurwitz_cross_haar_truncate {p:ℝ} (pp:0<p) (s:Bool) (D D':ℕ)
    {a b A B x X y Y:ℝ} (a0:0≤a) (ab:a≤b) (A0:0≤A) (AB:A≤B) (x0:0≤x) (xx:x≤X) (y0:0≤y) (yy:y≤Y)
    (md:⌊(X*B+b*Y)/p⌋₊≤D) (dd:D≤D'):
    hurwitzCrossHaarBox p s D' a b A B x X y Y=hurwitzCrossHaarBox p s D a b A B x X y Y:=by
  rw [hurwitz_cross_haar_integral p s D' a0 ab A0 AB x X y0 Y,
    hurwitz_cross_haar_integral p s D a0 ab A0 AB x X y0 Y,
    intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le ab]
  apply setIntegral_congr_fun measurableSet_Ioc;intro k hk;dsimp only
  rw [intervalIntegral.integral_of_le AB,intervalIntegral.integral_of_le AB]
  apply setIntegral_congr_fun measurableSet_Ioc;intro l hl
  have kp:=a0.trans_lt hk.1
  have lp:=A0.trans_lt hl.1
  have cap:(X*l+k*min Y l)/p≤(X*B+b*Y)/p:=div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hl.2 (x0.trans xx))
      (mul_le_mul hk.2 (min_le_left ..) (le_min (y0.trans yy) lp.le) (a0.trans ab))) pp.le
  rw [capped pp kp lp (x0.trans xx) y0 (y0.trans yy) s D' cap,
      capped pp kp lp (x0.trans xx) y0 (y0.trans yy) s D cap,min_eq_right md,min_eq_right (md.trans dd)]

private theorem short_chord {k l y Y:ℝ} (kp:0<k) (lp:0<l) (yy:y≤Y) (m x X:ℝ) (s:Bool):
    hurwitzCrossChordWindow m 0 x X y Y s k l≤(Y-y)/l:=by
  rw [vertical_q kp lp]
  apply div_le_div_of_nonneg_right _ lp.le
  apply max_le (sub_nonneg.mpr yy)
  apply (sub_le_sub (min_le_left ..) (le_max_left ..)).trans
  cases s <;>simp only [right,left,ite_true,ite_false,Bool.false_eq_true] <;>
    linarith only [min_le_left Y l]

theorem hurwitz_cross_haar_density_bound {p:ℝ} (pp:0<p) (s:Bool) (D:ℕ)
    {x X y Y k l:ℝ} (x0:0≤x) (xx:x≤X) (y0:0≤y) (yy:y≤Y) (kp:0<k) (lp:0<l):
    0≤hurwitzCrossHaarDensity p s D x X y Y k l ∧
    hurwitzCrossHaarDensity p s D x X y Y k l≤2*X*(Y-y)/p:=by
  have X0:=x0.trans xx
  have Y0:=y0.trans yy
  have h0 (m:ℝ):0≤hurwitzCrossChordWindow m 0 x X y Y s k l:=
    div_nonneg (le_max_left ..) kp.le
  refine ⟨sum_nonneg (fun n _=>mul_nonneg (hurwitz_mean_determinant_bounds n.natAbs).1 (h0 _)),?_⟩
  rcases le_total k X with kx|xk
  · let M:=2*X*l/p
    have cap:(X*l+k*min Y l)/p≤M:=by
      apply div_le_div_of_nonneg_right _ pp.le
      linarith only [mul_le_mul kx (min_le_right Y l) (le_min Y0 lp.le) X0]
    rw [capped pp kp lp X0 y0 Y0 s D cap]
    refine (sum_le_sum (g:=fun _:ℤ=>(Y-y)/l) ?_).trans ?_
    · intro n _
      exact (mul_le_mul_of_nonneg_right (hurwitz_mean_determinant_bounds n.natAbs).2 (h0 _)).trans
        ((one_mul _).trans_le (short_chord kp lp yy _ _ _ _))
    · rw [sum_const,nsmul_eq_mul,Int.card_Ioc,sub_zero,Int.toNat_natCast]
      have m0:0≤M:=by dsimp only [M];positivity
      have e:((min D ⌊M⌋₊:ℕ):ℝ)≤M:=(Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le m0)
      exact (mul_le_mul_of_nonneg_right e (div_nonneg (sub_nonneg.mpr yy) lp.le)).trans_eq
        (by dsimp only [M];field_simp)
  · have zero (m:ℝ):hurwitzCrossChordWindow m 0 x X y Y s k l=0:=by
      rw [hurwitzCrossChordWindow,hurwitzDeterminantLength,hurwitzDeterminantUpper,hurwitzDeterminantLower,
        max_eq_left _,zero_div]
      exact sub_nonpos.mpr ((min_le_left ..).trans
        (xk.trans ((le_max_right ..).trans (le_max_left ..))))
    simp only [hurwitzCrossHaarDensity,zero,mul_zero,sum_const_zero]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr yy)) pp.le

end YoungWu
end

-- CrossMeanTailBudget
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu

private theorem column_bounds {a b C:ℝ} {F:ℝ→ℝ} (a0:0≤a) (ab:a≤b)
    (h:∀x:ℝ,0<x → 0≤F x ∧ F x≤C):
    0≤(∫x in a..b,F x) ∧ (∫x in a..b,F x)≤C*(b-a):=by
  have z:0≤(∫x in a..b,F x):=by
    rw [intervalIntegral.integral_of_le ab]
    exact setIntegral_nonneg measurableSet_Ioc (fun x hx=>(h x (a0.trans_lt hx.1)).1)
  have e:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (C:=C)
    (f:=F) (fun x hx=>by
      rw [Set.uIoc_of_le ab] at hx
      obtain ⟨r,s⟩:=h x (a0.trans_lt hx.1)
      rwa [Real.norm_eq_abs,abs_of_nonneg r])
  rw [Real.norm_eq_abs,abs_of_nonneg z,abs_of_nonneg (sub_nonneg.mpr ab)] at e
  exact ⟨z,e⟩

theorem hurwitz_cross_flat_density_bound {p:ℝ} (pp:0<p) {x X y Y:ℝ} (xx:x≤X) (yy:y≤Y) (k l:ℝ):
    0≤hurwitzCrossFlatDensity p x X y Y k l ∧
    hurwitzCrossFlatDensity p x X y Y k l≤(X-x)*(Y-y)/p:=by
  have c:(6:ℝ)/π^2≤1:=(div_le_one (sq_pos_of_pos pi_pos)).mpr (by nlinarith [pi_gt_three])
  have u:0≤hurwitzCrossLowerWidth x X k:=le_max_left ..
  have v:0≤hurwitzCrossUpperWidth y Y l:=le_max_left ..
  have a:hurwitzCrossLowerWidth x X k≤X-x:=max_le (sub_nonneg.mpr xx)
    (sub_le_sub le_rfl (le_max_left ..))
  have b:hurwitzCrossUpperWidth y Y l≤Y-y:=max_le (sub_nonneg.mpr yy)
    (sub_le_sub (min_le_left ..) le_rfl)
  unfold hurwitzCrossFlatDensity
  refine ⟨by positivity,?_⟩
  have z:=pow_le_pow_left₀ (by positivity) c 2
  exact (mul_le_mul (div_le_div_of_nonneg_right z pp.le) (mul_le_mul a b v (sub_nonneg.mpr xx))
    (mul_nonneg u v) (by positivity)).trans_eq (by ring)

section
variable {p a b A B x X y Y:ℝ}

theorem hurwitz_cross_haar_budget (pp:0<p) (s:Bool) (D:ℕ) (a0:0≤a) (ab:a≤b) (A0:0≤A) (AB:A≤B)
    (x0:0≤x) (xx:x≤X) (y0:0≤y) (yy:y≤Y):
    0≤hurwitzCrossHaarBox p s D a b A B x X y Y ∧
    hurwitzCrossHaarBox p s D a b A B x X y Y≤2*(b-a)*(B-A)*X*(Y-y)/p:=by
  rw [hurwitz_cross_haar_integral p s D a0 ab A0 AB x X y0 Y]
  have e:=column_bounds (F:=fun k=>∫l in A..B,hurwitzCrossHaarDensity p s D x X y Y k l)
    a0 ab (fun k kp=>column_bounds A0 AB (fun l lp=>hurwitz_cross_haar_density_bound pp s D x0 xx y0 yy kp lp))
  exact ⟨e.1,e.2.trans_eq (by ring)⟩

theorem hurwitz_cross_flat_budget (pp:0<p) (a0:0≤a) (ab:a≤b) (A0:0≤A) (AB:A≤B)
    (_x0:0≤x) (xx:x≤X) (_y0:0≤y) (yy:y≤Y):
    0≤hurwitzCrossFlatBox p a b A B x X y Y ∧
    hurwitzCrossFlatBox p a b A B x X y Y≤(b-a)*(B-A)*(X-x)*(Y-y)/p:=by
  rw [hurwitz_cross_flat_integral]
  have e:=column_bounds (F:=fun k=>∫l in A..B,hurwitzCrossFlatDensity p x X y Y k l)
    a0 ab (fun k _=>column_bounds A0 AB (fun l _=>hurwitz_cross_flat_density_bound pp xx yy k l))
  exact ⟨e.1,e.2.trans_eq (by ring)⟩

theorem hurwitz_cross_haar_nonneg (pp:0<p) (s:Bool) (D:ℕ) (a0:0≤a) (ab:a≤b) (A0:0≤A) (AB:A≤B)
    (x0:0≤x) (xx:x≤X) (y0:0≤y) (yy:y≤Y):0≤hurwitzCrossHaarBox p s D a b A B x X y Y:=
  (hurwitz_cross_haar_budget pp s D a0 ab A0 AB x0 xx y0 yy).1

theorem hurwitz_cross_flat_nonneg (pp:0<p) (a0:0≤a) (ab:a≤b) (A0:0≤A) (AB:A≤B)
    (x0:0≤x) (xx:x≤X) (y0:0≤y) (yy:y≤Y):0≤hurwitzCrossFlatBox p a b A B x X y Y:=
  (hurwitz_cross_flat_budget pp a0 ab A0 AB x0 xx y0 yy).1

theorem hurwitz_cross_haar_bound (pp:0<p) (s:Bool) (D:ℕ) (a0:0≤a) (ab:a≤b) (A0:0≤A) (AB:A≤B)
    (x0:0≤x) (xx:x≤X) (y0:0≤y) (yy:y≤Y):
    |hurwitzCrossHaarBox p s D a b A B x X y Y|≤2*b*B*X*Y/p:=by
  obtain ⟨z,e⟩:=hurwitz_cross_haar_budget pp s D a0 ab A0 AB x0 xx y0 yy
  have b0:=a0.trans ab;have B0:=A0.trans AB;have X0:=x0.trans xx;have Y0:=y0.trans yy
  have y1:=sub_nonneg.mpr yy;have l1:=sub_nonneg.mpr AB
  rw [abs_of_nonneg z];apply e.trans
  gcongr <;>linarith

theorem hurwitz_cross_flat_bound (pp:0<p) (a0:0≤a) (ab:a≤b) (A0:0≤A) (AB:A≤B)
    (x0:0≤x) (xx:x≤X) (y0:0≤y) (yy:y≤Y):
    |hurwitzCrossFlatBox p a b A B x X y Y|≤b*B*X*Y/p:=by
  obtain ⟨z,e⟩:=hurwitz_cross_flat_budget pp a0 ab A0 AB x0 xx y0 yy
  have b0:=a0.trans ab;have B0:=A0.trans AB;have X0:=x0.trans xx;have Y0:=y0.trans yy
  have y1:=sub_nonneg.mpr yy;have x1:=sub_nonneg.mpr xx;have l1:=sub_nonneg.mpr AB
  rw [abs_of_nonneg z];apply e.trans
  gcongr <;>linarith

end
end YoungWu
end

-- CrossMeanTailAdd
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu

private theorem inner_cut {a b A B C:ℝ} {F G H:ℝ→ℝ→ℝ}
    (g:HurwitzCrossRegular C G) (h:HurwitzCrossRegular C H)
    (a0:0≤a) (ab:a≤b) (A0:0≤A) (AB:A≤B)
    (eq:∀k l:ℝ,0<k → 0<l → F k l=G k l+H k l):
    (∫k in a..b,∫l in A..B,F k l)=(∫k in a..b,∫l in A..B,G k l)+(∫k in a..b,∫l in A..B,H k l):=by
  rw [←intervalIntegral.integral_add (g.real_inner a0 ab A0 AB) (h.real_inner a0 ab A0 AB),
    intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le ab]
  apply setIntegral_congr_fun measurableSet_Ioc;intro k hk;dsimp only
  have kp:=a0.trans_lt hk.1
  rw [←intervalIntegral.integral_add ((g.right k kp).integral A0 AB) ((h.right k kp).integral A0 AB),
      intervalIntegral.integral_of_le AB,intervalIntegral.integral_of_le AB]
  exact setIntegral_congr_fun measurableSet_Ioc (fun l hl=>eq k l kp (A0.trans_lt hl.1))

theorem hurwitz_cross_haar_additive (p:ℝ) (s:Bool) (D:ℕ):
    HurwitzCrossAdditive (hurwitzCrossHaarBox p s D):=by
  constructor
  · intro a b A B x X y Y t a0 at' tb A0 AB _ _ y0 _
    unfold hurwitzCrossHaarBox
    rw [←sum_add_distrib]
    apply sum_congr rfl;intro n _
    have r:=hurwitz_cross_chord_regular le_rfl y0 (p*n) x X Y s
    rw [←mul_add,intervalIntegral.integral_add_adjacent_intervals
      (r.real_inner a0 at' A0 AB) (r.real_inner (a0.trans at') tb A0 AB)]
  · intro a b A B x X y Y t a0 ab A0 at' tb _ _ y0 _
    unfold hurwitzCrossHaarBox
    rw [←sum_add_distrib]
    apply sum_congr rfl;intro n _
    have r:=hurwitz_cross_chord_regular le_rfl y0 (p*n) x X Y s
    rw [←mul_add,←intervalIntegral.integral_add (r.real_inner a0 ab A0 at') (r.real_inner a0 ab (A0.trans at') tb),
      intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le ab]
    apply congrArg
    apply setIntegral_congr_fun measurableSet_Ioc;intro k hk
    have u:=r.right k (a0.trans_lt hk.1)
    exact (intervalIntegral.integral_add_adjacent_intervals
      (u.integral A0 at') (u.integral (A0.trans at') tb)).symm
  · intro a b A B x X y Y t a0 ab A0 AB _ xt tx y0 _
    unfold hurwitzCrossHaarBox
    rw [←sum_add_distrib]
    apply sum_congr rfl;intro n _
    rw [←mul_add];apply congrArg
    exact inner_cut (hurwitz_cross_chord_regular le_rfl y0 (p*n) x t Y s)
      (hurwitz_cross_chord_regular le_rfl y0 (p*n) t X Y s) a0 ab A0 AB
      (fun k l _ _=>hurwitz_cross_chord_cut_h xt tx _ _ _ _ k l)
  · intro a b A B x X y Y t a0 ab A0 AB _ _ y0 yt ty
    unfold hurwitzCrossHaarBox
    rw [←sum_add_distrib]
    apply sum_congr rfl;intro n _
    rw [←mul_add];apply congrArg
    exact inner_cut (hurwitz_cross_chord_regular le_rfl y0 (p*n) x X t s)
      (hurwitz_cross_chord_regular le_rfl (y0.trans yt) (p*n) x X Y s) a0 ab A0 AB
      (fun _ _ kp lp=>hurwitz_cross_chord_cut_j yt ty _ _ _ _ kp lp)

theorem hurwitz_cross_flat_additive (p:ℝ):HurwitzCrossAdditive (hurwitzCrossFlatBox p):=by
  constructor
  · intro a b A B x X y Y t a0 at' tb _ _ x0 xx _ _
    have r:=hurwitz_cross_width_lower x0 (x0.trans xx)
    unfold hurwitzCrossFlatBox
    rw [←intervalIntegral.integral_add_adjacent_intervals (r.integral a0 at') (r.integral (a0.trans at') tb)]
    ring
  · intro a b A B x X y Y t _ _ A0 at' tb _ _ y0 yy
    have r:=hurwitz_cross_width_upper y0 (y0.trans yy)
    unfold hurwitzCrossFlatBox
    rw [←intervalIntegral.integral_add_adjacent_intervals (r.integral A0 at') (r.integral (A0.trans at') tb)]
    ring
  · intro a b A B x X y Y t a0 ab _ _ x0 xt tx _ _
    have t0:=x0.trans xt
    have r:=(hurwitz_cross_width_lower x0 t0).integral a0 ab
    have u:=(hurwitz_cross_width_lower t0 (t0.trans tx)).integral a0 ab
    have e:(∫k in a..b,hurwitzCrossLowerWidth x X k)=
        (∫k in a..b,hurwitzCrossLowerWidth x t k)+(∫k in a..b,hurwitzCrossLowerWidth t X k):=by
      rw [←intervalIntegral.integral_add r u]
      exact intervalIntegral.integral_congr (fun k _=>hurwitz_cross_lower_cut xt tx k)
    unfold hurwitzCrossFlatBox;rw [e];ring
  · intro a b A B x X y Y t _ _ A0 AB _ _ y0 yt ty
    have t0:=y0.trans yt
    have r:=(hurwitz_cross_width_upper y0 t0).integral A0 AB
    have u:=(hurwitz_cross_width_upper t0 (t0.trans ty)).integral A0 AB
    have e:(∫l in A..B,hurwitzCrossUpperWidth y Y l)=
        (∫l in A..B,hurwitzCrossUpperWidth y t l)+(∫l in A..B,hurwitzCrossUpperWidth t Y l):=by
      rw [←intervalIntegral.integral_add r u]
      exact intervalIntegral.integral_congr (fun l _=>hurwitz_cross_upper_cut yt ty l)
    unfold hurwitzCrossFlatBox;rw [e];ring

theorem HurwitzCrossAdditive.sub {F G:ℝ→ℝ→ℝ→ℝ→ℝ→ℝ→ℝ→ℝ→ℝ}
    (h:HurwitzCrossAdditive F) (g:HurwitzCrossAdditive G):
    HurwitzCrossAdditive (fun a b A B x X y Y=>F a b A B x X y Y-G a b A B x X y Y):=by
  constructor
  · intro _ _ _ _ _ _ _ _ _ i j k l m n o r t
    rw [h.cut_k i j k l m n o r t,g.cut_k i j k l m n o r t,sub_add_sub_comm]
  · intro _ _ _ _ _ _ _ _ _ i j k l m n o r t
    rw [h.cut_l i j k l m n o r t,g.cut_l i j k l m n o r t,sub_add_sub_comm]
  · intro _ _ _ _ _ _ _ _ _ i j k l m n o r t
    rw [h.cut_h i j k l m n o r t,g.cut_h i j k l m n o r t,sub_add_sub_comm]
  · intro _ _ _ _ _ _ _ _ _ i j k l m n o r t
    rw [h.cut_j i j k l m n o r t,g.cut_j i j k l m n o r t,sub_add_sub_comm]

theorem hurwitz_cross_gap_additive (p:ℝ) (s:Bool) (D:ℕ):
    HurwitzCrossAdditive (hurwitzCrossGapBox p s D):=
  (hurwitz_cross_haar_additive p s D).sub (hurwitz_cross_flat_additive p)

end YoungWu
end

-- CrossMeanTail
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu

private theorem weighted_interval {a b C:ℝ} {F:ℝ→ℝ} (ab:a≤b) (c0:0≤C)
    (h:∀x∈Set.Ioc a b,|F x| *(b-a)≤C):|(∫x in a..b,F x)|≤C:=by
  rcases ab.eq_or_lt with rfl|lt
  · simpa only [intervalIntegral.integral_same,abs_zero] using c0
  have d:=sub_pos.mpr lt
  have e:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b)
    (C:=C/(b-a)) (f:=F) (fun x hx=>by
      rw [Set.uIoc_of_le ab] at hx
      exact (Real.norm_eq_abs _).trans_le ((le_div_iff₀ d).mpr (h x hx)))
  rwa [Real.norm_eq_abs,abs_of_pos d,div_mul_cancel₀ _ d.ne'] at e

private theorem relative_height {A B Y l:ℝ} (lp:0<l) (al:A≤l) (y0:0≤Y)
    (dy:B≤2*(A+Y) ∨ Y=0):min Y l/l*(B-A)≤3*Y:=by
  rcases dy with h|rfl
  · rcases le_total l Y with e|e
    · rw [min_eq_right e,div_self lp.ne',one_mul];linarith
    · rw [min_eq_left e,div_mul_eq_mul_div,div_le_iff₀ lp]
      linarith only [mul_le_mul_of_nonneg_left (show B-A≤3*l by linarith) y0]
  · rw [min_eq_left lp.le,zero_div,zero_mul,mul_zero]

private theorem tail_core {p:ℝ} (pp:0<p) (s:Bool) (D:ℕ) {a b A B x X y Y:ℝ}
    (a0:0≤a) (ab:a≤b) (A0:0≤A) (AB:A≤B) (x0:0≤x) (xx:x≤X) (y0:0≤y) (yy:y≤Y)
    (dy:B≤2*(A+Y) ∨ Y=0) (md:⌊(X*B+b*Y)/p⌋₊≤D):
    |hurwitzCrossGapBox p s D a b A B x X y Y|≤
      18*b*Y*(1+log (2+(X*B+b*Y)/p)):=by
  have b0:=a0.trans ab
  have B0:=A0.trans AB
  have X0:=x0.trans xx
  have Y0:=y0.trans yy
  let L:=1+log (2+(X*B+b*Y)/p)
  have l0:0≤L:=add_nonneg zero_le_one (log_nonneg
    ((by norm_num:1≤(2:ℝ)).trans (le_add_of_nonneg_right (by positivity))))
  rw [hurwitz_cross_gap_integral p s D a0 ab A0 AB x0 xx y0 yy]
  apply weighted_interval ab (by change 0≤18*b*Y*L;positivity)
  intro k hk
  have kp:=a0.trans_lt hk.1
  have e: |(∫l in A..B,
      hurwitzCrossHaarDensity p s D x X y Y k l-hurwitzCrossFlatDensity p x X y Y k l)|≤18*Y*L:=by
    apply weighted_interval AB (by positivity)
    intro l hl
    have lp:=A0.trans_lt hl.1
    have bound:=hurwitz_cross_tail_point s x kp lp pp hk.2 hl.2 X0 y0 Y0 md
    apply (mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr AB)).trans
    rw [mul_assoc (6*(1+log _))]
    exact (mul_le_mul_of_nonneg_left (relative_height lp hl.1.le Y0 dy)
      (by change 0≤6*L;positivity)).trans_eq (by dsimp [L];ring)
  exact (mul_le_mul e (sub_le_self b a0) (sub_nonneg.mpr ab) (by positivity)).trans_eq (by dsimp [L];ring)

theorem hurwitz_cross_gap_tail {p:ℝ} (pp:0<p) (s:Bool) (D:ℕ) {a b A B x X y Y:ℝ}
    (a0:0≤a) (ab:a≤b) (A0:0≤A) (AB:A≤B) (x0:0≤x) (xx:x≤X) (y0:0≤y) (yy:y≤Y)
    (dy:B≤2*(A+Y)) (md:⌊(X*B+b*Y)/p⌋₊≤D):
    |hurwitzCrossGapBox p s D a b A B x X y Y|≤
      18*b*Y*(1+log (2+(X*B+b*Y)/p)):=
  tail_core pp s D a0 ab A0 AB x0 xx y0 yy (Or.inl dy) md

end YoungWu
end

-- CrossMeanTailScale
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu

theorem hurwitz_cross_chord_scale {r:ℝ} (rp:0<r) (m x X y Y:ℝ) (s:Bool) (k l:ℝ):
    hurwitzCrossChordWindow (r^2*m) 0 (r*x) (r*X) (r*y) (r*Y) s (r*k) (r*l)=
      hurwitzCrossChordWindow m 0 x X y Y s k l:=by
  have e (v:ℝ): (r^2*v)/(r*l)=r*(v/l):=by
    rw [show r^2*v=r*(r*v) by ring,mul_div_mul_left _ _ rp.ne',mul_div_assoc]
  have plus (v:ℝ):(r^2*m+r*k*(r*v))/(r*l)=r*((m+k*v)/l):=by
    rw [show r^2*m+r*k*(r*v)=r^2*(m+k*v) by ring,e]
  have minus (v:ℝ):(r^2*m+ -(r*k*(r*v)))/(r*l)=r*((m+ -(k*v))/l):=by
    rw [show r^2*m+ -(r*k*(r*v))=r^2*(m+ -(k*v)) by ring,e]
  have u:hurwitzDeterminantUpper (r*k) (r*l) (r^2*m) (r*X) (r*y) (min (r*Y) (r*l)) s=
      r*hurwitzDeterminantUpper k l m X y (min Y l) s:=by
    cases s <;>simp only [hurwitzDeterminantUpper,Bool.false_eq_true,ite_false,ite_true,
      ←mul_min_of_nonneg Y l rp.le,plus,minus,mul_min_of_nonneg X _ rp.le]
  have d:hurwitzDeterminantLower (r*k) (r*l) (r^2*m) (max (r*x) (r*k)) (r*y) (min (r*Y) (r*l)) s=
      r*hurwitzDeterminantLower k l m (max x k) y (min Y l) s:=by
    cases s <;>simp only [hurwitzDeterminantLower,Bool.false_eq_true,ite_false,ite_true,
      ←mul_min_of_nonneg Y l rp.le,plus,minus,mul_max_of_nonneg _ _ rp.le]
  simp only [hurwitzCrossChordWindow,hurwitzDeterminantLength,sub_zero,u,d]
  rw [←mul_sub,←mul_div_mul_left (max (0:ℝ) _) k rp.ne',mul_max_of_nonneg _ _ rp.le,mul_zero]

theorem hurwitz_cross_flat_density_scale {r:ℝ} (rp:0<r) (p x X y Y k l:ℝ):
    hurwitzCrossFlatDensity (r^2*p) (r*x) (r*X) (r*y) (r*Y) (r*k) (r*l)=
    hurwitzCrossFlatDensity p x X y Y k l:=by
  have u:hurwitzCrossLowerWidth (r*x) (r*X) (r*k)=r*hurwitzCrossLowerWidth x X k:=by
    simp only [hurwitzCrossLowerWidth,mul_max_of_nonneg _ _ rp.le,mul_sub,mul_zero]
  have v:hurwitzCrossUpperWidth (r*y) (r*Y) (r*l)=r*hurwitzCrossUpperWidth y Y l:=by
    simp only [hurwitzCrossUpperWidth,mul_max_of_nonneg _ _ rp.le,mul_min_of_nonneg _ _ rp.le,mul_sub,mul_zero]
  rw [hurwitzCrossFlatDensity,u,v,hurwitzCrossFlatDensity]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  rw [show (6/π^2)^2*(r*hurwitzCrossLowerWidth x X k*(r*hurwitzCrossUpperWidth y Y l))=
    r^2*((6/π^2)^2*(hurwitzCrossLowerWidth x X k*hurwitzCrossUpperWidth y Y l)) by ring,
    mul_div_mul_left _ _ (by positivity)]

private theorem scale_rectangle (F G:ℝ→ℝ→ℝ) (r a b A B:ℝ) (eq:∀k l:ℝ,G (r*k) (r*l)=F k l):
    (∫k in r*a..r*b,∫l in r*A..r*B,G k l)=r^2*(∫k in a..b,∫l in A..B,F k l):=by
  have inner (k:ℝ):(∫l in r*A..r*B,G (r*k) l)=r*(∫l in A..B,F k l):=by
    rw [←intervalIntegral.smul_integral_comp_mul_left,smul_eq_mul]
    simp_rw [eq]
  rw [←intervalIntegral.smul_integral_comp_mul_left,smul_eq_mul]
  simp only [inner,intervalIntegral.integral_const_mul]
  ring

section
variable {p r a b A B x X y Y:ℝ}

theorem hurwitz_cross_haar_dilate (p:ℝ) (s:Bool) (D:ℕ) (rp:0<r) (a b A B x X y Y:ℝ):
    hurwitzCrossHaarBox (r^2*p) s D (r*a) (r*b) (r*A) (r*B) (r*x) (r*X) (r*y) (r*Y)=
      r^2*hurwitzCrossHaarBox p s D a b A B x X y Y:=by
  unfold hurwitzCrossHaarBox
  rw [mul_sum]
  apply sum_congr rfl;intro n _
  rw [mul_assoc (r^2) p,mul_left_comm (r^2) (hurwitzMeanDeterminant n.natAbs)]
  apply congrArg
  exact scale_rectangle _ _ r a b A B (hurwitz_cross_chord_scale rp (p*n) x X y Y s)

theorem hurwitz_cross_flat_dilate (p:ℝ) (rp:0<r) (a b A B x X y Y:ℝ):
    hurwitzCrossFlatBox (r^2*p) (r*a) (r*b) (r*A) (r*B) (r*x) (r*X) (r*y) (r*Y)=
      r^2*hurwitzCrossFlatBox p a b A B x X y Y:=by
  rw [hurwitz_cross_flat_integral,hurwitz_cross_flat_integral]
  exact scale_rectangle _ _ r a b A B (hurwitz_cross_flat_density_scale rp p x X y Y)

theorem hurwitz_cross_gap_dilate (p:ℝ) (s:Bool) (D:ℕ) (rp:0<r) (a b A B x X y Y:ℝ):
    hurwitzCrossGapBox (r^2*p) s D (r*a) (r*b) (r*A) (r*B) (r*x) (r*X) (r*y) (r*Y)=
      r^2*hurwitzCrossGapBox p s D a b A B x X y Y:=by
  unfold hurwitzCrossGapBox
  rw [hurwitz_cross_haar_dilate p s D rp,hurwitz_cross_flat_dilate p rp,mul_sub]

end
end YoungWu
end

-- CrossMeanTailZero
section
open Real MeasureTheory Set
open scoped Classical
namespace YoungWu

private theorem sector_void {k l x X y Y:ℝ} (kp:0<k) (lp:0<l) (off:X≤k ∨ l≤y):
    hurwitzCrossLowerWidth x X k*hurwitzCrossUpperWidth y Y l=0 ∧
    ∀(s:Bool) (m:ℝ),hurwitzCrossChordWindow m 0 x X y Y s k l=0:=by
  rcases off with h|h
  · have le:=h.trans (le_max_right x k)
    refine ⟨by rw [hurwitzCrossLowerWidth,max_eq_left (sub_nonpos.mpr le),zero_mul],?_⟩
    intro s m
    rw [hurwitzCrossChordWindow,hurwitzDeterminantLength,hurwitzDeterminantUpper,hurwitzDeterminantLower,
      max_eq_left _,zero_div]
    exact sub_nonpos.mpr ((min_le_left ..).trans (le.trans (le_max_left ..)))
  · have le:=(min_le_right Y l).trans h
    refine ⟨by rw [hurwitzCrossUpperWidth,max_eq_left (sub_nonpos.mpr le),mul_zero],?_⟩
    intro s m
    rw [hurwitzCrossChordWindow,hurwitzDeterminantLength,hurwitzDeterminantUpper,hurwitzDeterminantLower,
      sub_zero,max_eq_left _,zero_div]
    refine sub_nonpos.mpr ((min_le_right ..).trans (le_trans ?_ (le_max_right ..)))
    apply div_le_div_of_nonneg_right _ lp.le
    apply add_le_add le_rfl
    cases s
    · exact mul_le_mul_of_nonneg_left le kp.le
    · exact neg_le_neg (mul_le_mul_of_nonneg_left le kp.le)

theorem hurwitz_cross_gap_zero {p:ℝ} (_pp:0<p) (s:Bool) (D:ℕ) {a b A B x X y Y:ℝ}
    (a0:0≤a) (ab:a≤b) (A0:0≤A) (AB:A≤B) (x0:0≤x) (xx:x≤X) (y0:0≤y) (yy:y≤Y)
    (off:X≤a ∨ B≤y):
    hurwitzCrossGapBox p s D a b A B x X y Y=0:=by
  rw [hurwitz_cross_gap_integral p s D a0 ab A0 AB x0 xx y0 yy,intervalIntegral.integral_of_le ab]
  apply setIntegral_eq_zero_of_forall_eq_zero;intro k hk
  rw [intervalIntegral.integral_of_le AB]
  apply setIntegral_eq_zero_of_forall_eq_zero;intro l hl
  have h:X≤k ∨ l≤y:=off.imp (fun e=>e.trans hk.1.le) (fun e=>hl.2.trans e)
  obtain ⟨e,g⟩:=sector_void (x:=x) (Y:=Y) (a0.trans_lt hk.1) (A0.trans_lt hl.1) h
  simp only [hurwitzCrossHaarDensity,hurwitzCrossFlatDensity,g,e,mul_zero,Finset.sum_const_zero,sub_zero]

private theorem interval_open {a b:ℝ} (ab:a≤b) (f:ℝ→ℝ):
    (∫u in a..b,f u)=∫u in Ioo a b,f u:=by
  rw [intervalIntegral.integral_of_le ab,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

private theorem width_flip {a b x X:ℝ} (ab:a≤b) (xx:x≤X):
    (∫k in a..b,hurwitzCrossLowerWidth x X k)=∫h in x..X,hurwitzCrossUpperWidth a b h:=by
  let G (k h:ℝ):ℝ:=if k<h then 1 else 0
  have g:Integrable G.uncurry ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo x X))):=by
    have sm:MeasurableSet {z:ℝ×ℝ|z.1<z.2}:=measurableSet_lt measurable_fst measurable_snd
    exact (integrable_const (1:ℝ)).indicator sm
  have left (k:ℝ):hurwitzCrossLowerWidth x X k=∫h in Ioo x X,G k h:=by
    change _=∫h in Ioo x X,(Ioi k).indicator (fun _=>(1:ℝ)) h
    have inter:Ioo x X∩Ioi k=Ioo (max x k) X:=by
      ext h;simp only [mem_inter_iff,mem_Ioo,mem_Ioi,max_lt_iff];tauto
    rw [setIntegral_indicator measurableSet_Ioi,inter,setIntegral_const,smul_eq_mul,mul_one,volume_real_Ioo,
      hurwitzCrossLowerWidth,max_comm]
  have right (h:ℝ):hurwitzCrossUpperWidth a b h=∫k in Ioo a b,G k h:=by
    change _=∫k in Ioo a b,(Iio h).indicator (fun _=>(1:ℝ)) k
    have inter:Ioo a b∩Iio h=Ioo a (min b h):=by
      ext k;simp only [mem_inter_iff,mem_Ioo,mem_Iio,lt_min_iff];tauto
    rw [setIntegral_indicator measurableSet_Iio,inter,setIntegral_const,smul_eq_mul,mul_one,volume_real_Ioo,
      hurwitzCrossUpperWidth,max_comm]
  rw [interval_open ab,interval_open xx]
  simp_rw [left,right]
  exact integral_integral_swap g

theorem hurwitz_cross_flat_swap {p:ℝ} (_pp:0<p) {a b A B x X y Y:ℝ}
    (_a0:0≤a) (ab:a≤b) (_A0:0≤A) (AB:A≤B) (_x0:0≤x) (xx:x≤X) (_y0:0≤y) (yy:y≤Y):
    hurwitzCrossFlatBox p a b A B x X y Y=hurwitzCrossFlatBox p y Y x X A B a b:=by
  unfold hurwitzCrossFlatBox
  rw [width_flip ab xx,width_flip yy AB];ring

end YoungWu
end

-- CrossMeanTailSpan
section
open Real MeasureTheory Set
open scoped Classical
namespace YoungWu

noncomputable def hurwitzCrossSpan (c u U v V:ℝ):ℝ:=
  ∫z in Ioo u U,if v*z<c ∧ c<V*z then z⁻¹ else 0

private theorem inv_interval {a b:ℝ} (ap:0<a) (bp:0<b):
    (∫z in Ioo a b,z⁻¹)=max 0 (log (b/a)):=by
  rcases le_total a b with ab|ba
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le ab,
        integral_inv (by rw [Set.uIcc_of_le ab];exact fun h=>ap.not_ge h.1),
        max_eq_right (log_nonneg ((one_le_div ap).mpr ab))]
  · rw [Ioo_eq_empty_of_le ba,setIntegral_empty,
        max_eq_left (log_nonpos (div_nonneg bp.le ap.le) ((div_le_one ap).mpr ba))]

private theorem span_log {c u U v V:ℝ} (cp:0<c) (up:0<u) (Up:0<U) (vp:0<v) (Vp:0<V):
    hurwitzCrossSpan c u U v V=max 0 (log (min U (c/v)/max u (c/V))):=by
  let S: Set ℝ:={z|v*z<c ∧ c<V*z}
  have e:S=Ioo (c/V) (c/v):=by
    ext z;simp only [S,mem_ofPred_eq,mem_Ioo,div_lt_iff₀ Vp,lt_div_iff₀ vp,
      mul_comm z V,mul_comm z v,and_comm]
  trans ∫z in Ioo u U,S.indicator (fun z=>z⁻¹) z
  · unfold hurwitzCrossSpan
    apply setIntegral_congr_fun measurableSet_Ioo;intro z _
    by_cases h:z∈S
    · rw [indicator_of_mem h];exact ite_eq_left h
    · rw [indicator_of_notMem h];exact ite_eq_right h
  rw [e,setIntegral_indicator measurableSet_Ioo,Ioo_inter_Ioo]
  exact inv_interval (up.trans_le (le_max_left ..)) (lt_min Up (div_pos cp vp))

private theorem complementary {c u V:ℝ} (_cp:0<c) (up:0<u) (Vp:0<V):
    min V (c/u)*max u (c/V)=c:=by
  rcases le_total c (u*V) with e|e
  · rw [max_eq_left ((div_le_iff₀ Vp).mpr e),
        min_eq_right ((div_le_iff₀ up).mpr (e.trans_eq (mul_comm ..))),div_mul_cancel₀ _ up.ne']
  · rw [max_eq_right ((le_div_iff₀ Vp).mpr e),
        min_eq_left ((le_div_iff₀ up).mpr ((mul_comm ..).trans_le e)),mul_div_cancel₀ _ Vp.ne']

private theorem span_empty {c u U v V:ℝ} (up:0<u) (vp:0<v) (off:c≤0 ∨ U≤u ∨ V≤v):
    hurwitzCrossSpan c u U v V=0:=by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro z hz
  have zp:=up.trans hz.1
  refine ite_eq_right ?_
  rintro ⟨h,g⟩
  rcases off with e|e|e
  · exact (mul_pos vp zp).not_ge (h.le.trans e)
  · exact (hz.1.trans hz.2).not_ge e
  · exact (h.trans g).not_ge (mul_le_mul_of_nonneg_right e zp.le)

theorem hurwitz_cross_span_swap {u v:ℝ} (up:0<u) (vp:0<v) (c U V:ℝ):
    hurwitzCrossSpan c u U v V=hurwitzCrossSpan c v V u U:=by
  by_cases e:c≤0 ∨ U≤u ∨ V≤v
  · rw [span_empty up vp e,span_empty vp up (by tauto)]
  push Not at e
  obtain ⟨cp,uU,vV⟩:=e
  have Up:=up.trans uU
  have Vp:=vp.trans vV
  rw [span_log cp up Up vp Vp,span_log cp vp Vp up Up]
  have mu:=up.trans_le (le_max_left u (c/V))
  have mv:=vp.trans_le (le_max_left v (c/U))
  rw [(div_eq_div_iff mu.ne' mv.ne').mpr
    ((complementary cp vp Up).trans (complementary cp up Vp).symm)]

end YoungWu
end

-- CrossMeanTailSlice
section
open Real MeasureTheory Set
open scoped Classical
namespace YoungWu



noncomputable def hurwitzCrossProductLevel (m:ℝ) (s:Bool) (k j:ℝ):ℝ:=if s then m-k*j else m+k*j

private noncomputable def sector (m x X:ℝ) (s:Bool) (k l:ℝ):Set ℝ:=
  {j|j<l ∧ max x k*l<hurwitzCrossProductLevel m s k j ∧ hurwitzCrossProductLevel m s k j<X*l}

private noncomputable def sl (m x X:ℝ) (s:Bool) (k l j:ℝ):ℝ:=
  (sector m x X s k l).indicator (fun _=>l⁻¹) j

private theorem sl_meas {α:Type*} [MeasurableSpace α] {k l j:α→ℝ}
    (mk:Measurable k) (ml:Measurable l) (mj:Measurable j) (m x X:ℝ) (s:Bool):
    Measurable (fun z=>sl m x X s (k z) (l z) (j z)):=by
  have g:Measurable (fun z=>hurwitzCrossProductLevel m s (k z) (j z)):=by
    cases s <;>simp only [hurwitzCrossProductLevel,Bool.false_eq_true,ite_false,ite_true] <;>fun_prop
  have h:MeasurableSet {z|j z∈sector m x X s (k z) (l z)}:=
    (measurableSet_lt mj ml).inter ((measurableSet_lt ((measurable_const.max mk).mul ml) g).inter
      (measurableSet_lt g (measurable_const.mul ml)))
  have e:(fun z=>sl m x X s (k z) (l z) (j z))=
      {z|j z∈sector m x X s (k z) (l z)}.indicator (fun z=>(l z)⁻¹):=by
    funext z
    by_cases a:j z∈sector m x X s (k z) (l z)
    · exact (indicator_of_mem a _).trans (indicator_of_mem (show z∈{z|j z∈sector m x X s (k z) (l z)} from a) (fun z=>(l z)⁻¹)).symm
    · exact (indicator_of_notMem a _).trans (indicator_of_notMem (show z∉{z|j z∈sector m x X s (k z) (l z)} from a) (fun z=>(l z)⁻¹)).symm
  rw [e];exact ml.inv.indicator h

private theorem sl_pos {l:ℝ} (lp:0<l) (m x X:ℝ) (s:Bool) (k j:ℝ):0≤ sl m x X s k l j:=
  indicator_nonneg (fun _ _=>inv_nonneg.mpr lp.le) _

private theorem sl_int (m x X:ℝ) (s:Bool) (k l y Y:ℝ):
    IntegrableOn (sl m x X s k l) (Ioo y Y):=by
  apply IntegrableOn.of_bound measure_Ioo_lt_top
    (sl_meas measurable_const measurable_const measurable_id m x X s).aestronglyMeasurable |l⁻¹|
  filter_upwards with j
  change ‖sl m x X s k l j‖≤_
  rw [Real.norm_eq_abs,sl]
  by_cases h:j∈sector m x X s k l
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h,abs_zero];exact abs_nonneg _

private theorem orient (m x X:ℝ) (s:Bool) {k l:ℝ} (kp:0<k) :
    let a:=(l*max x k-m)/k
    let b:=(l*X-m)/k
    sector m x X s k l=Iio l∩Ioo (left s a b) (right s a b):=by
  intro a b;ext j
  cases s <;>simp only [sector,mem_ofPred_eq,mem_inter_iff,mem_Iio,mem_Ioo,hurwitzCrossProductLevel,
    a,b,left,right,Bool.false_eq_true,ite_true,ite_false]
  · rw [div_lt_iff₀ kp,lt_div_iff₀ kp]
    exact and_congr_right (fun _=>by constructor <;>rintro ⟨_,_⟩ <;>constructor <;>linarith)
  · rw [neg_lt,lt_div_iff₀ kp,lt_neg,div_lt_iff₀ kp]
    exact and_congr_right (fun _=>by constructor <;>rintro ⟨_,_⟩ <;>constructor <;>linarith)

private theorem orient_diff (s:Bool) (y J a b:ℝ):
    min J (right s a b)-max y (left s a b)=
      min (right s y J) b-max (left s y J) a:=by
  cases s
  · rfl
  · simp only [left,right,ite_true]
    have h (u v:ℝ):min u (-v)= -max (-u) v:=by
      rcases le_total (-u) v with e|e
      · rw [max_eq_right e,min_eq_right (by linarith)]
      · rw [max_eq_left e,min_eq_left (by linarith),neg_neg]
    rw [h J a,show min (-y) b= -max y (-b) by simpa only [neg_neg] using h (-y) (-b)]
    ring

private theorem sl_chord (m x X y Y:ℝ) (s:Bool) {k l:ℝ} (kp:0<k) (lp:0<l):
    (∫j in Ioo y Y,sl m x X s k l j)=hurwitzCrossChordWindow m 0 x X y Y s k l:=by
  have e:Ioo y Y∩Iio l=Ioo y (min Y l):=by
    ext j;simp only [mem_inter_iff,mem_Ioo,mem_Iio,lt_min_iff];tauto
  unfold sl
  rw [orient m x X s kp,setIntegral_indicator (measurableSet_Iio.inter measurableSet_Ioo),←inter_assoc,e,
    Ioo_inter_Ioo,setIntegral_const,smul_eq_mul,volume_real_Ioo,orient_diff,max_comm _ (0:ℝ),vertical_q kp lp,div_eq_mul_inv _ l]

private theorem sl_span (m x X A B:ℝ) (s:Bool) (k j:ℝ):
    (∫l in Ioo A B,sl m x X s k l j)=
      hurwitzCrossSpan (hurwitzCrossProductLevel m s k j) (max A j) B (max x k) X:=by
  let c:=hurwitzCrossProductLevel m s k j
  let H (l:ℝ):ℝ:=if max x k*l<c ∧ c<X*l then l⁻¹ else 0
  have e:Ioo A B∩Ioi j=Ioo (max A j) B:=by
    ext l;simp only [mem_inter_iff,mem_Ioo,mem_Ioi,max_lt_iff];tauto
  trans ∫l in Ioo A B,(Ioi j).indicator H l
  · apply setIntegral_congr_fun measurableSet_Ioo;intro l _
    dsimp only
    by_cases jl:j<l
    · rw [indicator_of_mem (show l∈Ioi j from jl),sl]
      by_cases g:max x k*l<c ∧ c<X*l
      · rw [indicator_of_mem (show j∈sector m x X s k l from ⟨jl,g⟩)]
        exact (ite_eq_left g).symm
      · rw [indicator_of_notMem (show j∉sector m x X s k l from fun h=>g h.2)]
        exact (ite_eq_right g).symm
    · rw [indicator_of_notMem (show l∉Ioi j from jl),sl,
        indicator_of_notMem (show j∉sector m x X s k l from fun h=>jl h.1)]
  · rw [setIntegral_indicator measurableSet_Ioi,e];rfl

end YoungWu
end

-- CrossMeanTailFubini
section
open Real MeasureTheory Set
open scoped Classical
namespace YoungWu




private theorem open_int {a b:ℝ} (ab:a≤b) {f:ℝ→ℝ} (fi:IntervalIntegrable f volume a b):
    Integrable f (volume.restrict (Ioo a b)):=by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mp fi

private theorem sl_joint {k A B y:ℝ} (kp:0<k) (A0:0≤A) (AB:A≤B) (y0:0≤y)
    (m x X Y:ℝ) (s:Bool):
    Integrable (sl m x X s k).uncurry ((volume.restrict (Ioo A B)).prod (volume.restrict (Ioo y Y))):=by
  have sm:Measurable (sl m x X s k).uncurry:=
    sl_meas measurable_const measurable_fst measurable_snd m x X s
  apply (integrable_prod_iff sm.aestronglyMeasurable).mpr
  refine ⟨.of_forall (fun l=>sl_int m x X s k l y Y),?_⟩
  have reg:=hurwitz_cross_chord_regular le_rfl y0 m x X Y s
  apply (open_int AB ((reg.right k kp).integral A0 AB)).congr
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with l hl
  have lp:=A0.trans_lt hl.1
  dsimp only [Function.uncurry]
  simp only [Real.norm_eq_abs,abs_of_nonneg (sl_pos lp m x X s k _)]
  exact (sl_chord m x X y Y s kp lp).symm

private noncomputable def branch (m A B x X:ℝ) (s:Bool) (k j:ℝ):ℝ:=
  ∫l in Ioo A B,sl m x X s k l j

private theorem branch_row {k A B y:ℝ} (kp:0<k) (A0:0≤A) (AB:A≤B) (y0:0≤y)
    (m x X Y:ℝ) (s:Bool):
    (∫j in Ioo y Y,branch m A B x X s k j)=
      ∫l in A..B,hurwitzCrossChordWindow m 0 x X y Y s k l:=by
  rw [interval_open AB]
  apply (integral_integral_swap (f:=sl m x X s k) (sl_joint kp A0 AB y0 m x X Y s)).symm.trans
  apply setIntegral_congr_fun measurableSet_Ioo
  intro l hl
  exact sl_chord m x X y Y s kp (A0.trans_lt hl.1)

private theorem branch_joint {a b A B y:ℝ} (a0:0≤a) (ab:a≤b) (A0:0≤A) (AB:A≤B) (y0:0≤y)
    (m x X Y:ℝ) (s:Bool):
    Integrable (branch m A B x X s).uncurry
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo y Y))):=by
  have meas:Measurable (fun z:(ℝ×ℝ)×ℝ=>sl m x X s z.1.1 z.2 z.1.2):=
    sl_meas (measurable_fst.comp measurable_fst) measurable_snd
      (measurable_snd.comp measurable_fst) m x X s
  have sm:Measurable (branch m A B x X s).uncurry:=
    (meas.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioo A B))).measurable
  apply (integrable_prod_iff sm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with k hk
    exact (sl_joint (a0.trans_lt hk.1) A0 AB y0 m x X Y s).integral_prod_right
  · have reg:=hurwitz_cross_chord_regular le_rfl y0 m x X Y s
    apply (open_int ab (reg.real_inner a0 ab A0 AB)).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with k hk
    have pos (j:ℝ):0≤branch m A B x X s k j:=
      setIntegral_nonneg measurableSet_Ioo (fun l hl=>sl_pos (A0.trans_lt hl.1) _ _ _ _ _ _)
    dsimp only [Function.uncurry]
    simp only [Real.norm_eq_abs,abs_of_nonneg (pos _)]
    exact (branch_row (a0.trans_lt hk.1) A0 AB y0 m x X Y s).symm

private theorem branch_box {a b A B y:ℝ} (a0:0≤a) (ab:a≤b) (A0:0≤A) (AB:A≤B) (y0:0≤y)
    (m x X Y:ℝ) (s:Bool):
    (∫k in a..b,∫l in A..B,hurwitzCrossChordWindow m 0 x X y Y s k l)=
      ∫k in Ioo a b,∫j in Ioo y Y,branch m A B x X s k j:=by
  rw [interval_open ab]
  exact setIntegral_congr_fun measurableSet_Ioo
    (fun k hk=>(branch_row (a0.trans_lt hk.1) A0 AB y0 m x X Y s).symm)

theorem hurwitz_cross_chord_swap (m:ℝ) (s:Bool) {a b A B x X y Y:ℝ}
    (a0:0≤a) (ab:a≤b) (A0:0≤A) (AB:A≤B) (x0:0≤x) (xx:x≤X) (y0:0≤y) (yy:y≤Y):
    (∫k in a..b,∫l in A..B,hurwitzCrossChordWindow m 0 x X y Y s k l)=
      ∫j in y..Y,∫h in x..X,hurwitzCrossChordWindow m 0 A B a b s j h:=by
  rw [branch_box a0 ab A0 AB y0 m x X Y s,branch_box y0 yy x0 xx a0 m A B b s,
      integral_integral_swap (branch_joint a0 ab A0 AB y0 m x X Y s)]
  apply setIntegral_congr_fun measurableSet_Ioo;intro j hj
  apply setIntegral_congr_fun measurableSet_Ioo;intro k hk
  change branch m A B x X s k j=branch m x X A B s j k
  have eq:hurwitzCrossProductLevel m s k j=hurwitzCrossProductLevel m s j k:=by
    unfold hurwitzCrossProductLevel;rw [mul_comm k j]
  rw [branch,branch,sl_span,sl_span,eq]
  exact hurwitz_cross_span_swap ((y0.trans_lt hj.1).trans_le (le_max_right ..))
    ((a0.trans_lt hk.1).trans_le (le_max_right ..)) _ _ _

end YoungWu
end

-- CrossMeanTailSwap
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu

section
variable {p a b A B x X y Y:ℝ}

theorem hurwitz_cross_haar_swap (_pp:0<p) (s:Bool) (D:ℕ)
    (a0:0≤a) (ab:a≤b) (A0:0≤A) (AB:A≤B) (x0:0≤x) (xx:x≤X) (y0:0≤y) (yy:y≤Y):
    hurwitzCrossHaarBox p s D a b A B x X y Y=hurwitzCrossHaarBox p s D y Y x X A B a b:=by
  unfold hurwitzCrossHaarBox
  apply sum_congr rfl;intro n _
  rw [hurwitz_cross_chord_swap (p*n) s a0 ab A0 AB x0 xx y0 yy]

end
section
variable {p a b A B x X y Y:ℕ}

theorem hurwitz_cross_real_box_swap (pp:0<p) (s:Bool) (D:ℕ) (ab:a≤b) (AB:A≤B) (xx:x≤X) (yy:y≤Y):
    hurwitzCrossRealBox p s a b A B x X y Y D=hurwitzCrossRealBox p s y Y x X A B a b D:=
  hurwitz_cross_haar_swap (Nat.cast_pos.mpr pp) s D
    (Nat.cast_nonneg _) (Nat.cast_le.mpr ab) (Nat.cast_nonneg _) (Nat.cast_le.mpr AB)
    (Nat.cast_nonneg _) (Nat.cast_le.mpr xx) (Nat.cast_nonneg _) (Nat.cast_le.mpr yy)

theorem hurwitz_cross_independent_box_swap (pp:0<p) (ab:a≤b) (AB:A≤B) (xx:x≤X) (yy:y≤Y):
    hurwitzCrossIndependentBox p a b A B x X y Y=hurwitzCrossIndependentBox p y Y x X A B a b:=
  hurwitz_cross_flat_swap (Nat.cast_pos.mpr pp)
    (Nat.cast_nonneg _) (Nat.cast_le.mpr ab) (Nat.cast_nonneg _) (Nat.cast_le.mpr AB)
    (Nat.cast_nonneg _) (Nat.cast_le.mpr xx) (Nat.cast_nonneg _) (Nat.cast_le.mpr yy)

theorem hurwitz_cross_mean_atom_swap (pp:0<p) (s:Bool) (D k l h j:ℕ):
    hurwitzCrossMeanAtom p s D k l h j=hurwitzCrossMeanAtom p s D j h l k:=by
  unfold hurwitzCrossMeanAtom
  rw [hurwitz_cross_real_box_swap pp s D (Nat.sub_le ..) (Nat.sub_le ..) (Nat.sub_le ..) (Nat.sub_le ..),
      hurwitz_cross_independent_box_swap pp (Nat.sub_le ..) (Nat.sub_le ..) (Nat.sub_le ..) (Nat.sub_le ..)]

end
end YoungWu
end

-- ReciprocityGainPhysical
section
open Finset Real
open scoped Classical
namespace YoungWu

noncomputable def hurwitzReciprocityGainPhysical (p H B V E K M L U : ℕ) [Fact p.Prime] (s t : Bool) :=
    hurwitzCenteredPairSum p (hurwitzHyperbolaDensity p)
      (hurwitzOppositeBoxSet H V (Ioc K M×ˢIoc L U) (fun _=>B) (fun _=>E)) s t
      (hurwitzSignedRayWeight p (p^2))

private theorem physical_difference : ∃ C : ℝ,0≤C ∧
    ∀ (p H B V E K M L U : ℕ) [Fact p.Prime],B<p → M<p → E<p → U<p → ∀ s t : Bool,
    ‖hurwitzReciprocityGainPhysical p H B V E K M L U s t-
      ∑ k∈Ioc K M,∑ u∈Ioc L U,hurwitzOppositeSignedWindow p k u H B V E s t‖≤C*(p:ℝ)^(-(1:ℝ)) := by
  obtain ⟨C,cp,rep⟩:=hurwitz_centered_mellin_replacement (by norm_num : (0:ℝ)≤1)
  refine ⟨C,cp,fun p H B V E K M L U _ hk kk vv ll s t=>?_⟩
  let F:=hurwitzOppositeBoxSet H V (Ioc K M×ˢIoc L U) (fun _=>B) (fun _=>E)
  have sup : F⊆hurwitzRayPairs p (p^2) := by
    apply hurwitz_opposite_box_unit
    intro z hz
    obtain ⟨m,u⟩:=mem_product.mp hz
    exact ⟨Nat.zero_lt_of_lt (mem_Ioc.mp m).1,((mem_Ioc.mp m).2.trans_lt kk),
      Nat.zero_lt_of_lt (mem_Ioc.mp u).1,((mem_Ioc.mp u).2.trans_lt ll),hk,vv⟩
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out:p.Prime).one_le
  have norm : ‖(hurwitzHyperbolaDensity p:ℂ)‖ ≤ 1 := by
    dsimp [hurwitzHyperbolaDensity];rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),div_le_one (by positivity)]
    exact (show (p.totient:ℝ)≤p by exact_mod_cast Nat.totient_le _).trans (by nlinarith)
  have eq : hurwitzCenteredPairSum p (hurwitzHyperbolaDensity p) F s t (hurwitzMellinSignedRayWeight p)=
      ∑ k∈Ioc K M,∑ u∈Ioc L U,hurwitzOppositeSignedWindow p k u H B V E s t := by
    unfold hurwitzCenteredPairSum F;rw [hurwitz_opposite_box_sum,sum_product];rfl
  rw [←eq]
  exact rep p F sup s t norm

structure HurwitzReciprocityGainPhysicalCell (p H B V E K M L U : ℕ) (D δ : ℝ) : Prop where
  longLeft : 0<H ∧ H≤B ∧ B≤2*H ∧ B<p
  longRight : 0<V ∧ V≤E ∧ E≤2*V ∧ E<p
  shortLeft : M≤H ∧ M≤2*(K+1)
  shortRight : U≤V ∧ U≤2*(L+1)
  shape : HurwitzReciprocityGainRegion p H B V E M U D δ ∨
    HurwitzReciprocityGainRegion p V E H B U M D δ

set_option maxHeartbeats 800000 in

theorem hurwitz_reciprocity_gain_physical {ε : ℝ} (ep : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ (p H B V E K M L U : ℕ) [Fact p.Prime],
    ∀ {D δ : ℝ},1≤D → 0≤δ → δ≤1 → HurwitzReciprocityGainPhysicalCell p H B V E K M L U D δ →
    ∀ s t : Bool,‖hurwitzReciprocityGainPhysical p H B V E K M L U s t‖≤C*D*(p:ℝ)^(-δ+ε) := by
  obtain ⟨A,ap,block⟩:=hurwitz_reciprocity_gain_thin ep
  obtain ⟨B',bp',diff⟩:=hurwitz_fkm_change_density ep
  obtain ⟨G,gp,finite⟩:=physical_difference
  refine ⟨A+B'+G,by positivity,?_⟩
  intro p H B V E K M L U _ D δ c1 d0 du cell s t
  obtain ⟨⟨hp,hb,bh,bp⟩,⟨vp,ve,ev,xp⟩,⟨mh,mk⟩,⟨uv,ul⟩,reg⟩:=cell
  have mp:=mh.trans_lt (hb.trans_lt bp)
  have up:=uv.trans_lt (ve.trans_lt xp)
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out:p.Prime).one_le
  have pr:=zero_lt_one.trans_le p1
  have cp:=zero_lt_one.trans_le c1
  let q:=hurwitzFkmPhase p (s.xor t)
  let F:=hurwitzFkmPrimitiveCell q s t H B V E K M L U
  let X:=∑ k∈Ioc K M,∑ u∈Ioc L U,hurwitzOppositeSignedWindow p k u H B V E s t
  have facts : ‖F‖≤A*D*(p:ℝ)^(-δ+ε) ∧
      (sqrt (M:ℝ)*sqrt (B:ℝ))*(sqrt (U:ℝ)*sqrt (E:ℝ))≤D*(p:ℝ)^(1-δ)*p := by
    rcases reg with h|h
    · exact ⟨block p H B V E K M L U hp mh uv hb bh bp ve ev xp mk ul mp up c1 d0 h _ s t,
        h.volume p1 (hb.trans bp.le) c1 d0⟩
    · have w:=hurwitz_fkm_primitive_swap q s t H B V E K M L U
      change F=_ at w
      rw [w,RCLike.norm_conj,mul_comm (sqrt (M:ℝ)*sqrt (B:ℝ))]
      exact ⟨block p V E H B L U K M vp uv mh ve ev xp hb bh bp ul mk up mp c1 d0 h _ t s,
        h.volume p1 (ve.trans xp.le) c1 d0⟩
  have err : ‖X-F‖≤B'*D*(p:ℝ)^(-δ+ε) := by
    apply (diff p H B V E K M L U bp up (by positivity) facts.2 s t).trans_eq
    rw [show -δ+ε=(1-δ)+(-1+ε) by ring,rpow_add pr (1-δ) (-1+ε)];ring
  have orig : ‖X‖≤(A+B')*D*(p:ℝ)^(-δ+ε) := by
    have a:=norm_add_le (X-F) F
    rw [sub_add_cancel] at a
    exact a.trans ((add_le_add err facts.1).trans_eq (by ring))
  let Y:=hurwitzReciprocityGainPhysical p H B V E K M L U s t
  have tr : ‖Y-X‖≤G*D*(p:ℝ)^(-δ+ε) := by
    apply (finite p H B V E K M L U bp mp xp up s t).trans
    exact mul_le_mul (le_mul_of_one_le_right gp c1) (rpow_le_rpow_of_exponent_le p1 (by linarith))
      (by positivity) (by positivity)
  have a:=norm_add_le (Y-X) X
  rw [sub_add_cancel] at a
  exact a.trans ((add_le_add tr orig).trans_eq (by ring))

end YoungWu
end

-- OrbitFlexUnfold
section
open Matrix Real Set Finset MeasureTheory
open scoped Classical MatrixGroups
namespace YoungWu
open scoped HurwitzOrbit
open private fiberEquiv bounded_row from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part033SignedProfileDerivative
open private matrix_box from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part033SignedProfileDerivative
open private labels from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part033SignedProfileDerivative
open private sector_integrable from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part033SignedProfileDerivative

private theorem flex_rows_partition {R K:ℝ} (kp:0≤K) (g:SL(2,ℝ))
    (F:(ℝ×ℝ)→(ℝ×ℝ)→ℂ)
    (scope:∀x y,F x y≠0→0<x.1 ∧ |x.1|≤K ∧ |x.2|≤K ∧ |y.1|≤K ∧ |y.2|≤K ∧ 0<x.1*y.2-x.2*y.1 ∧ x.1*y.2-x.2*y.1≤R):
    let f:=fun (z:(ℤ×ℤ)×(ℤ×ℤ))=>F (hurwitzModularRow g z.1) (hurwitzModularRow g z.2)
    (∑'z:HurwitzAllPrimitiveColumns,f z.val)=
      ∑n∈Finset.Icc 1 ⌊R⌋₊,∑'z:HurwitzOrbitColumns n,f z.val:=by
  intro f
  let δ:=fun z:HurwitzAllPrimitiveColumns=>(hurwitzOrbitSignedDet z).toNat
  have data {z:HurwitzAllPrimitiveColumns} (h:f z.val≠0):δ z∈Finset.Icc 1 ⌊R⌋₊:=by
    have q:=(scope _ _ h).2.2.2.2.2
    rw [hurwitz_modular_row_det] at q
    change 0<(hurwitzOrbitSignedDet z:ℝ) ∧ (hurwitzOrbitSignedDet z:ℝ)≤R at q
    have down:0<hurwitzOrbitSignedDet z:=by exact_mod_cast q.1
    refine Finset.mem_Icc.mpr ⟨by dsimp [δ];omega,Nat.le_floor ?_⟩
    dsimp only [δ]
    rw [←Int.cast_natCast,Int.toNat_of_nonneg down.le]
    exact q.2
  obtain ⟨N,bd⟩:=bounded_row g kp
  let A:=Set.Icc (-(N:ℤ)) N
  have fin:A.Finite:=Set.finite_Icc ..
  let S:Set HurwitzAllPrimitiveColumns:=Subtype.val ⁻¹' ((A×ˢA)×ˢ(A×ˢA))
  have fs:S.Finite:=((fin.prod fin).prod (fin.prod fin)).preimage Subtype.val_injective.injOn
  have ins {z:HurwitzAllPrimitiveColumns} (h:f z.val≠0):z∈S:=by
    obtain ⟨_,xa,xb,ya,yb,_⟩:=scope _ _ h
    exact ⟨bd z.val.1 xa xb,bd z.val.2 ya yb⟩
  have sum:Summable (fun z:HurwitzAllPrimitiveColumns=>f z.val):=
    summable_of_ne_finset_zero (s:=fs.toFinset) (fun z hz=>Classical.byContradiction (fun hh=>hz (fs.mem_toFinset.mpr (ins hh))))
  rw [←(sum.hasSum.tsum_fiberwise δ).tsum_eq,tsum_eq_sum (s:=Finset.Icc 1 ⌊R⌋₊) (fun n hn=>by
    have zero (z:δ ⁻¹' ({n}:Set ℕ)):f z.val.val=0:=by
      by_contra h;exact hn ((show δ z.val=n from z.property) ▸ data h)
    simp only [zero,tsum_zero])]
  apply sum_congr rfl;intro n hn
  exact (fiberEquiv (Finset.mem_Icc.mp hn).1).tsum_eq (fun z=>f z.val)

private theorem flex_compact_integrable (μ:Measure (SL(2,ℝ))) [IsFiniteMeasureOnCompacts μ]
    {R K M:ℝ} (kp:0≤K) (F:(ℝ×ℝ)→(ℝ×ℝ)→ℂ)
    (me:Measurable (Function.uncurry F)) (m:∀x y,‖F x y‖≤M)
    (scope:∀x y,F x y≠0→0<x.1 ∧ |x.1|≤K ∧ |x.2|≤K ∧ |y.1|≤K ∧ |y.2|≤K ∧ 0<x.1*y.2-x.2*y.1 ∧ x.1*y.2-x.2*y.1≤R)
    {n:ℕ} (np:0<n) (r:HurwitzOrbitResidues n):
    Integrable (fun g:SL(2,ℝ)=>F (hurwitzModularRow g (1,0)) (hurwitzModularRow g (r.val,n))) μ:=by
  let f:=fun g:SL(2,ℝ)=>F (hurwitzModularRow g (1,0)) (hurwitzModularRow g (r.val,n))
  have fm:Measurable f:=me.comp ((hurwitz_modular_row_measurable _).prodMk (hurwitz_modular_row_measurable _))
  let Z:=K+(r.val:ℝ)*K
  have kz:K≤Z:=le_add_of_nonneg_right (by positivity)
  let Q:Set (SL(2,ℝ)):={g|∀i j:Fin 2,g i j∈Set.Icc (-Z) Z}
  have cq:IsCompact Q:=matrix_box Z
  have pos (g:SL(2,ℝ)) (ng:f g≠0):g∈Q:=by
    have q:=scope _ _ ng
    simp only [hurwitzModularRow,Int.cast_one,Int.cast_zero,one_mul,zero_mul,add_zero,Int.cast_natCast] at q
    obtain ⟨_,d,ch,h1,h0,_⟩:=q
    have rat {w b:ℝ} (wK:|w|≤K) (bw:|(r.val:ℝ)*w+(n:ℝ)*b|≤K):|b|≤Z:=by
      have nn:1≤(n:ℝ):=by exact_mod_cast np
      have t:=abs_sub ((r.val:ℝ)*w+(n:ℝ)*b) ((r.val:ℝ)*w)
      rw [add_sub_cancel_left,abs_mul (n:ℝ) b,abs_mul (r.val:ℝ) w,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) r.val)] at t
      exact (le_mul_of_one_le_left (abs_nonneg _) nn).trans (t.trans (add_le_add bw (mul_le_mul_of_nonneg_left wK (Nat.cast_nonneg r.val))))
    have bh1:|g 0 1|≤Z:=rat d h1
    have bh0:|g 0 0|≤Z:=rat ch h0
    intro i j;apply abs_le.mp
    fin_cases i <;> fin_cases j
    exact bh0
    exact bh1
    exact ch.trans kz
    exact d.trans kz
  have iq:IntegrableOn f Q μ:=by
    apply (integrableOn_const (C:=M) (cq.measure_lt_top (μ:=μ)).ne).mono' fm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun _=>m _ _
  exact iq.integrable_of_forall_notMem_eq_zero (fun g h=>by by_contra ng;exact h (pos g ng))

private theorem flex_primitive_signed_unfold (μ:Measure (SL(2,ℝ))) [μ.IsMulLeftInvariant]
    {D:Set (SL(2,ℝ))} (fd:IsFundamentalDomain (SL(2,ℤ)) D μ) {R K:ℝ} (kp:0≤K)
    (F:(ℝ×ℝ)→(ℝ×ℝ)→ℂ) (me:Measurable (Function.uncurry F))
    (scope:∀x y,F x y≠0→0<x.1 ∧ |x.1|≤K ∧ |x.2|≤K ∧ |y.1|≤K ∧ |y.2|≤K ∧ 0<x.1*y.2-x.2*y.1 ∧ x.1*y.2-x.2*y.1≤R)
    (hi:∀n∈Finset.Icc 1 ⌊R⌋₊,∀r:HurwitzOrbitResidues n,Integrable
      (fun g:SL(2,ℝ)=>F (hurwitzModularRow g (1,0)) (hurwitzModularRow g (r.val,n))) μ):
    (∫g in D,∑'z:HurwitzAllPrimitiveColumns,F (hurwitzModularRow g z.val.1) (hurwitzModularRow g z.val.2) ∂μ)=
      ∑n∈Finset.Icc 1 ⌊R⌋₊,∑'r:HurwitzOrbitResidues n,∫g,F (hurwitzModularRow g (1,0)) (hurwitzModularRow g (r.val,n)) ∂μ:=by
  let f:=fun (z:(ℤ×ℤ)×(ℤ×ℤ)) (g:SL(2,ℝ))=>F (hurwitzModularRow g z.1) (hurwitzModularRow g z.2)
  have eq (g:SL(2,ℝ)):(∑'z:HurwitzAllPrimitiveColumns,f z.val g)=∑n∈Finset.Icc 1 ⌊R⌋₊,∑'z:HurwitzOrbitColumns n,f z.val g:=
    flex_rows_partition kp g F scope
  change (∫g in D,∑'z:HurwitzAllPrimitiveColumns,f z.val g ∂μ)=_
  simp_rw [eq]
  rw [integral_finsetSum _ (fun n hn=>sector_integrable μ fd (Finset.mem_Icc.mp hn).1 F me (hi n hn))]
  apply sum_congr rfl;intro n hn
  exact hurwitz_primitive_orbits_unfold_complex μ fd (Finset.mem_Icc.mp hn).1 F
    (fun _=>me.comp ((hurwitz_modular_row_measurable _).prodMk (hurwitz_modular_row_measurable _))) (hi n hn)

theorem hurwitz_flex_haar_unfold {D:Set (SL(2,ℝ))} (fd:IsFundamentalDomain (SL(2,ℤ)) D hurwitzRealHaar)
    {R K M:ℝ} (kp:0≤K) (F:(ℝ×ℝ)→(ℝ×ℝ)→ℂ) (me:Measurable (Function.uncurry F))
    (m:∀x y,‖F x y‖≤M)
    (scope:∀x y,F x y≠0→0<x.1 ∧ |x.1|≤K ∧ |x.2|≤K ∧ |y.1|≤K ∧ |y.2|≤K ∧ 0<x.1*y.2-x.2*y.1 ∧ x.1*y.2-x.2*y.1≤R):
    (∫g in D,∑'z:HurwitzAllPrimitiveColumns,F (hurwitzModularRow g z.val.1) (hurwitzModularRow g z.val.2) ∂hurwitzRealHaar)=
    ∫d:ℝ in Ioi 0,∫c:ℝ,d⁻¹ • (∫b:ℝ,hurwitzFullUnfoldedTest ⌊R⌋₊ F (hurwitzMatrixChart (c,d) b)):=by
  let N:=⌊R⌋₊
  let S (n:ℕ):=(range n).filter (fun r:ℕ=>IsCoprime (r:ℤ) (n:ℤ))
  let U (n r:ℕ) (g:SL(2,ℝ)):=F (hurwitzModularRow g (1,0)) (hurwitzModularRow g (r,n))
  have int (n:ℕ) (hn:n∈Finset.Icc 1 N) (r:HurwitzOrbitResidues n):Integrable (U n r.val) hurwitzRealHaar:=
    flex_compact_integrable hurwitzRealHaar kp F me m scope (Finset.mem_Icc.mp hn).1 r
  have choose (n r:ℕ) (hr:r∈S n):r<n ∧ n.Coprime r:=by
    simpa only [S,mem_filter,Finset.mem_range,Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Nat.coprime_comm] using hr
  have Ui (n:ℕ) (hn:n∈Finset.Icc 1 N) (r:ℕ) (hr:r∈S n):Integrable (U n r) hurwitzRealHaar:=int n hn ⟨r,choose n r hr⟩
  have it:Integrable (hurwitzFullUnfoldedTest N F) hurwitzRealHaar:=
    integrable_finsetSum _ (fun n hn=>integrable_finsetSum _ (fun r hr=>Ui n hn r hr))
  have zeros (g:SL(2,ℝ)) (hg:g 1 1≤0):hurwitzFullUnfoldedTest N F g=0:=by
    apply sum_eq_zero;intro n _;apply sum_eq_zero;intro r _;by_contra z
    have lo:=(scope _ _ z).1
    simp only [hurwitzModularRow,Int.cast_one,Int.cast_zero,one_mul,zero_mul,add_zero] at lo
    exact lo.not_ge hg
  rw [←hurwitz_real_haar_integral_pos (hurwitzFullUnfoldedTest N F) it zeros,flex_primitive_signed_unfold hurwitzRealHaar fd kp F me scope int]
  change (∑n∈Finset.Icc 1 N,∑'r:HurwitzOrbitResidues n,∫g,U n r.val g ∂hurwitzRealHaar)=
    ∫g,∑n∈Finset.Icc 1 N,∑r∈S n,U n r g ∂hurwitzRealHaar
  rw [integral_finsetSum _ (fun n hn=>integrable_finsetSum _ (fun r hr=>Ui n hn r hr))]
  apply sum_congr rfl;intro n hn
  rw [integral_finsetSum _ (Ui n hn)]
  exact labels n (fun r=>∫g,U n r g ∂hurwitzRealHaar)

end YoungWu
end
