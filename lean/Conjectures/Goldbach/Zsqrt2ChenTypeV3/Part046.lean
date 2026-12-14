import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part045
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part017
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

section
namespace RootTwoDot.HinzMitsuiRealQuadraticStrip
open Complex Set Metric Filter MeromorphicOn HinzWeightedDiskData HinzFiniteSlope HinzGoldenSlope
open HinzHorizontalZeroBound
open scoped Classical BigOperators Topology

theorem weighted_horizontal_full_zeros {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (w : Ideal HinzVaughan.GI → ℂ) (hm : ∀ I J, w (I*J)=w I*w J)
    (h1 : w ⊤=1) (h0 : w ⊥=0) (hw : ∀ I, ‖w I‖≤1)
    {D : ℝ} (E : Data w D) (y : ℝ) {x : ℝ} (hx : 1<x) (hx2 : x≤2) :
    ∃ S : Finset ℂ, ∃ d : ℂ→ℤ,
      (∀ a : ℂ, ‖a‖≤6/5 → E.F (a+(2+I*(y:ℂ)))=0 → a∈S) ∧
      (∀ a∈S, (1:ℝ)≤d a ∧ 0≤((((x-2:ℝ):ℂ)-a)⁻¹).re) ∧
      -(logDeriv (idealL w) ((x:ℂ)+I*(y:ℂ))).re ≤ error D y -
        ∑ a∈S, (d a:ℝ)*((((x-2:ℝ):ℂ)-a)⁻¹).re := by
  let f := disk E.F y
  let X := x-2
  have hright (z : ℂ) (hz : -1<z.re) : f z≠0 := by
    rw [show f z=idealL w (z+(2+I*(y:ℂ))) from disk_right_agrees E y hz]
    have hl : 1<(z+(2+I*(y:ℂ))).re := by simp [Complex.mul_re]; linarith
    exact norm_pos_iff.mp ((Real.exp_pos _).trans_le (weight_euler_lower ht hn hr w hm h1 h0 hw hl))
  have hh0 : f 0≠0 := hright 0 (by norm_num)
  obtain ⟨S,hS,d,hd,hzero,he⟩ := horizontal_logderiv_full_zeros (majorant_ge_one E.Dpos)
    (disk_analytic E y) (fun _ hz => disk_bound E y hz) hh0 (fun _ _ hp => hright _ hp)
  have hX1 : |X|≤1 := by rw [abs_le]; dsimp [X]; constructor <;> linarith
  have hXr : -1<X := by dsimp [X]; linarith
  have h := he X hX1 hXr
  have hnorm : Real.exp (-(∑' p : PS, (N p)^(-2:ℝ))) ≤ ‖f 0‖ := by
    rw [show f 0 = idealL w (0+(2+I*(y:ℂ))) from disk_right_agrees E y (by norm_num),zero_add]
    simpa [Complex.mul_re] using
      weight_euler_lower ht hn hr w hm h1 h0 hw (z:=2+I*(y:ℂ)) (by norm_num [Complex.mul_re])
  have hlog : Real.log (majorant D y / ‖f 0‖) ≤
      Real.log (majorant D y)+(∑' p : PS, (N p)^(-2:ℝ)) := by
    rw [Real.log_div (by linarith [majorant_ge_one (y:=y) E.Dpos]) (norm_ne_zero_iff.mpr hh0)]
    have hle := Real.log_le_log (Real.exp_pos _) hnorm
    rw [Real.log_exp] at hle
    linarith
  have hU : -(logDeriv f (X:ℂ)).re ≤ error D y -
      ∑ a ∈ S, (d a:ℝ)*(((X:ℂ)-a)⁻¹).re := by
    apply h.trans
    unfold error
    have hh := mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) diskConstant_pos.le
    linarith
  let G := E.F
  let z := (x:ℂ)+I*(y:ℂ)
  have hz : 1<z.re := by simpa [z,Complex.mul_re] using hx
  have heq : (X:ℂ)+(2+I*(y:ℂ))=z := by dsimp [X,z]; push_cast; ring
  have hloc : z ∈ {u : ℂ | (1:ℝ)/2 < u.re} := by change (1:ℝ)/2<z.re; linarith
  have hdf := E.holomorphic.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hloc)
  have hshift : logDeriv f (X:ℂ)=logDeriv G z := by
    let α := fun w : ℂ => w+(2+I*(y:ℂ))
    have cal : α (X:ℂ)=z := heq
    have hA : HasDerivAt α 1 (X:ℂ) := (hasDerivAt_id _).add_const _
    change logDeriv (G ∘ α) (X:ℂ) = _
    rw [logDeriv_comp (by simpa only [cal] using hdf) hA.differentiableAt,cal,hA.deriv,mul_one]
  have heq' : logDeriv G z = logDeriv (idealL w) z := by
    apply Filter.EventuallyEq.eq_of_nhds
    apply logDeriv_congr_nhds
    have hzloc : z ∈ {u : ℂ | 1 < u.re} := hz
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hzloc] with w hw
    exact E.agrees w hw
  rw [hshift,heq'] at hU
  refine ⟨S,d,hzero,?_,hU⟩
  intro a ha
  refine ⟨by exact_mod_cast hd a ha,?_⟩
  rw [Complex.inv_re,Complex.sub_re,Complex.ofReal_re]
  exact div_nonneg (by dsimp [X] at hXr; linarith [(hS a ha).1]) (Complex.normSq_nonneg _)

end RootTwoDot.HinzMitsuiRealQuadraticStrip

end

section
namespace RootTwoDot.HinzMitsuiRealQuadraticStrip
open Complex Set Metric HinzWeightedDiskData HinzFiniteSlope
open scoped Classical BigOperators

theorem weighted_real_pair_bound {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (w : Ideal HinzVaughan.GI→ℂ) (hm : ∀ I J, w (I*J)=w I*w J)
    (h1 : w ⊤=1) (h0 : w ⊥=0) (hw : ∀ I, ‖w I‖≤1)
    {D : ℝ} (E : Data w D) {x β y : ℝ} (hx : 1<x) (hx2 : x≤2)
    (hβ : (9/10:ℝ)≤β) (hβ' : β≤1) (hy : y≠0) (hy' : |y|≤1/16)
    (hz₁ : E.F ((β:ℂ)+I*(y:ℂ))=0) (hz₂ : E.F ((β:ℂ)-I*(y:ℂ))=0) :
    -(logDeriv (idealL w) (x:ℂ)).re ≤ error D 0 -
      2*(x-β)/((x-β)^2+y^2) := by
  obtain ⟨S,d,hZ,hS,hE⟩ := weighted_horizontal_full_zeros ht hn hr w hm h1 h0 hw E 0 hx hx2
  simp only [ofReal_zero,mul_zero,add_zero] at hZ hE
  let a : ℂ := ((β-2:ℝ):ℂ)+I*(y:ℂ)
  let b : ℂ := ((β-2:ℝ):ℂ)-I*(y:ℂ)
  have hna : ‖a‖≤6/5 := by
    unfold a
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonpos (by linarith : β-2≤0)]
    linarith
  have hnb : ‖b‖≤6/5 := by
    unfold b
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonpos (by linarith : β-2≤0)]
    linarith
  have ha : a∈S := hZ a hna (by
    rw [show a+2=(β:ℂ)+I*(y:ℂ) by unfold a; push_cast; ring]
    exact hz₁)
  have hb : b∈S := hZ b hnb (by
    rw [show b+2=(β:ℂ)-I*(y:ℂ) by unfold b; push_cast; ring]
    exact hz₂)
  have hab : a≠b := by
    intro e
    have hh := congrArg Complex.im e
    simp [a,b,mul_im] at hh
    exact hy (by linarith)
  let v (c : ℂ) := (d c:ℝ)*((((x-2:ℝ):ℂ)-c)⁻¹).re
  have hnon (c : ℂ) (hc : c∈S) : 0≤v c :=
    mul_nonneg (by linarith [(hS c hc).1]) (hS c hc).2
  have hSub : ({a,b}:Finset ℂ)⊆S := by
    intro c hc
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> assumption
  have hSa := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun c hc _ => hnon c hc)
  change (∑ c ∈ ({a,b}:Finset ℂ),v c) ≤ ∑ c∈S,v c at hSa
  rw [Finset.sum_pair hab] at hSa
  have hδ : 0<x-β := by linarith
  have huv : ∀ t : ℝ, ((((x-β:ℝ):ℂ)+I*(t:ℂ))⁻¹).re = (x-β)/((x-β)^2+t^2) := by
    intro t
    rw [Complex.inv_re,Complex.normSq_apply]
    simp only [add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im,zero_mul,one_mul,
      zero_add,sub_zero]
    ring_nf
  have hvA : v a=(d a:ℝ)*((x-β)/((x-β)^2+y^2)) := by
    unfold v
    rw [show ((x-2:ℝ):ℂ)-a=((x-β:ℝ):ℂ)+I*((-y:ℝ):ℂ) by unfold a; push_cast; ring,huv,neg_sq]
  have hvB : v b=(d b:ℝ)*((x-β)/((x-β)^2+y^2)) := by
    unfold v
    rw [show ((x-2:ℝ):ℂ)-b=((x-β:ℝ):ℂ)+I*(y:ℂ) by unfold b; push_cast; ring,huv]
  have hterm : 0≤(x-β)/((x-β)^2+y^2) := by positivity
  have hlo : 2*(x-β)/((x-β)^2+y^2)≤∑ c∈S,v c := by
    refine le_trans ?_ hSa
    rw [hvA,hvB]
    linarith only [mul_le_mul_of_nonneg_right (hS a ha).1 hterm,
      mul_le_mul_of_nonneg_right (hS b hb).1 hterm, show 2*(x-β)/((x-β)^2+y^2)=
        2*((x-β)/((x-β)^2+y^2)) by ring]
  exact hE.trans (sub_le_sub_left hlo _)

theorem paired_strip_arithmetic {η x β y : ℝ} (hη : 0<η)
    (hx : x=1+η) (hβ : 1-η/8≤β) (hβ' : β≤1) (hy : |y|≤η/2) :
    (5/4:ℝ)/η ≤ 2*(x-β)/((x-β)^2+y^2) := by
  have hD : 0<x-β := by linarith
  have hD2 : (x-β)^2 ≤ ((9/8:ℝ)*η)^2 :=
    pow_le_pow_left₀ hD.le (by linarith) _
  have hy2 : y^2≤(η/2)^2 := by
    rw [←sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg _) hy _
  apply (le_div_iff₀ (show 0<(x-β)^2+y^2 by positivity)).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hη).mpr
  nlinarith [mul_le_mul_of_nonneg_right (show η≤x-β by linarith) hη.le]

end RootTwoDot.HinzMitsuiRealQuadraticStrip

end

section
namespace RootTwoDot.HinzMitsuiRealQuadraticStrip
open Complex Set MeasureTheory
open HinzAbelContinuation HinzVaughan HinzMitsuiAngle HinzMitsuiFiniteContinuation
  HinzMitsuiRealLocalPositivity
open scoped Classical BigOperators ComplexConjugate



theorem continued_conj {a : ℕ→ℂ} (ha : ∀ n, conj (a n)=a n) (z : ℂ) :
    continued a (conj z) = conj (continued a z) := by
  rw [continued_as_integral,continued_as_integral,map_mul,←integral_conj]
  apply congrArg (fun v : ℂ => conj z*v)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht₀ : 0≤t := zero_le_one.trans ht.le
  have harg : (t:ℂ).arg≠Real.pi := by rw [arg_ofReal_of_nonneg ht₀]; exact Real.pi_pos.ne
  have hs : conj (summatory a t)=summatory a t := by
    unfold summatory
    simp only [map_sum,ha]
  have hp := Complex.cpow_conj (t:ℂ) (-(z+1)) harg
  simp only [map_neg,map_add,map_one,conj_ofReal] at hp
  dsimp only
  rw [map_mul,hs,←hp]

theorem quadratic_coeff_conj {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI⧸Q) ℂ) (hψ : ψ^2=1) (n : ℕ) :
    conj (twistedCoeff ht hn hr ψ 0 n)=twistedCoeff ht hn hr ψ 0 n := by
  unfold twistedCoeff
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro J _
  rcases quadratic_ideal_value ht hn hr ψ hψ J with h | h | h <;>
    simp only [h,map_zero,map_one,map_neg]

theorem quadratic_zero_conj {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI⧸Q) ℂ) (hψ : ψ^2=1) {β y : ℝ}
    (hy : continued (twistedCoeff ht hn hr ψ 0) ((β:ℂ)+I*(y:ℂ))=0) :
    continued (twistedCoeff ht hn hr ψ 0) ((β:ℂ)-I*(y:ℂ))=0 := by
  have hc := continued_conj (quadratic_coeff_conj ht hn hr ψ hψ) ((β:ℂ)+I*(y:ℂ))
  rw [hy,map_zero] at hc
  simpa only [map_add,map_mul,conj_ofReal,conj_I,neg_mul,←sub_eq_add_neg] using hc

end RootTwoDot.HinzMitsuiRealQuadraticStrip

end

section
namespace RootTwoDot.HinzWeightedHorizontal
open Complex Set Metric Filter MeromorphicOn HinzWeightedDiskData HinzFiniteSlope HinzGoldenSlope
open HinzHorizontalZeroBound
open scoped Classical BigOperators Topology

theorem weighted_horizontal_bounds {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (w : Ideal HinzVaughan.GI → ℂ) (hm : ∀ I J, w (I*J)=w I*w J)
    (h1 : w ⊤=1) (h0 : w ⊥=0) (hw : ∀ I, ‖w I‖≤1)
    {D : ℝ} (E : Data w D) (y : ℝ) {x : ℝ} (hx : 1<x) (hx2 : x≤2) :
    -(logDeriv (idealL w) ((x:ℂ)+I*(y:ℂ))).re ≤ error D y ∧
      ∀ β : ℝ, (9/10:ℝ)≤β → β≤1 →
        E.F ((β:ℂ)+I*(y:ℂ)) = 0 →
        -(logDeriv (idealL w) ((x:ℂ)+I*(y:ℂ))).re ≤
          error D y-(x-β)⁻¹ := by
  let f := disk E.F y
  let X := x-2
  have hright (z : ℂ) (hz : -1<z.re) : f z≠0 := by
    rw [show f z=idealL w (z+(2+I*(y:ℂ))) from disk_right_agrees E y hz]
    have hl : 1<(z+(2+I*(y:ℂ))).re := by simp [Complex.mul_re]; linarith
    exact norm_pos_iff.mp ((Real.exp_pos _).trans_le (weight_euler_lower ht hn hr w hm h1 h0 hw hl))
  have hh0 : f 0≠0 := hright 0 (by norm_num)
  obtain ⟨S,hS,d,hd,hzero,he⟩ := horizontal_logderiv_data (majorant_ge_one E.Dpos)
    (disk_analytic E y) (fun _ hz => disk_bound E y hz) hh0 (fun _ _ hp => hright _ hp)
  have hX1 : |X|≤1 := by rw [abs_le]; dsimp [X]; constructor <;> linarith
  have hXr : -1<X := by dsimp [X]; linarith
  have h := he X hX1 hXr
  have hnorm : Real.exp (-(∑' p : PS, (N p)^(-2:ℝ))) ≤ ‖f 0‖ := by
    rw [show f 0 = idealL w (0+(2+I*(y:ℂ))) from disk_right_agrees E y (by norm_num),zero_add]
    simpa [Complex.mul_re] using
      weight_euler_lower ht hn hr w hm h1 h0 hw (z:=2+I*(y:ℂ)) (by norm_num [Complex.mul_re])
  have hlog : Real.log (majorant D y / ‖f 0‖) ≤
      Real.log (majorant D y)+(∑' p : PS, (N p)^(-2:ℝ)) := by
    rw [Real.log_div (by linarith [majorant_ge_one (y:=y) E.Dpos]) (norm_ne_zero_iff.mpr hh0)]
    have hle := Real.log_le_log (Real.exp_pos _) hnorm
    rw [Real.log_exp] at hle
    linarith
  have hU : -(logDeriv f (X:ℂ)).re ≤ error D y -
      ∑ a ∈ S, (d a:ℝ)*(((X:ℂ)-a)⁻¹).re := by
    apply h.trans
    unfold error
    have hh := mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) diskConstant_pos.le
    linarith
  let G := E.F
  let z := (x:ℂ)+I*(y:ℂ)
  have hz : 1<z.re := by simpa [z,Complex.mul_re] using hx
  have heq : (X:ℂ)+(2+I*(y:ℂ))=z := by dsimp [X,z]; push_cast; ring
  have hloc : z ∈ {u : ℂ | (1:ℝ)/2 < u.re} := by change (1:ℝ)/2<z.re; linarith
  have hdf := E.holomorphic.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hloc)
  have hshift : logDeriv f (X:ℂ)=logDeriv G z := by
    let α := fun w : ℂ => w+(2+I*(y:ℂ))
    have cal : α (X:ℂ)=z := heq
    have hA : HasDerivAt α 1 (X:ℂ) := (hasDerivAt_id _).add_const _
    change logDeriv (G ∘ α) (X:ℂ) = _
    rw [logDeriv_comp (by simpa only [cal] using hdf) hA.differentiableAt,cal,hA.deriv,mul_one]
  have heq' : logDeriv G z = logDeriv (idealL w) z := by
    apply Filter.EventuallyEq.eq_of_nhds
    apply logDeriv_congr_nhds
    have hzloc : z ∈ {u : ℂ | 1 < u.re} := hz
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hzloc] with w hw
    exact E.agrees w hw
  rw [hshift,heq'] at hU
  have hnon (a : ℂ) (ha : a∈S) : 0 ≤ (d a:ℝ)*(((X:ℂ)-a)⁻¹).re := by
    apply mul_nonneg (by exact_mod_cast (le_trans (by norm_num : (0:ℤ)≤1) (hd a ha)))
    rw [Complex.inv_re,Complex.sub_re,Complex.ofReal_re]
    exact div_nonneg (by linarith [(hS a ha).1]) (Complex.normSq_nonneg _)
  refine ⟨hU.trans (sub_le_self _ (Finset.sum_nonneg hnon)),?_⟩
  intro β hβ hβ1 hzero'
  let b : ℂ := ((β-2:ℝ):ℂ)
  have hb0 : f b=0 := by
    change G (b+(2+I*(y:ℂ)))=0
    have hb1 : b+(2+I*(y:ℂ))=(β:ℂ)+I*(y:ℂ) := by dsimp [b]; push_cast; ring
    rw [hb1]
    exact hzero'
  have hbS : b∈S := hzero (β-2) (by linarith) (by linarith) hb0
  have hd' : (1:ℝ)≤d b := by exact_mod_cast hd b hbS
  have hval : (((X:ℂ)-b)⁻¹).re = (x-β)⁻¹ := by
    have hB : (X:ℂ)-b=((x-β:ℝ):ℂ) := by dsimp [X,b]; push_cast; ring
    rw [hB,← Complex.ofReal_inv,Complex.ofReal_re]
  have hpos' : 0≤(x-β)⁻¹ := inv_nonneg.mpr (by linarith)
  have hL : (x-β)⁻¹ ≤ ∑ a ∈ S, (d a:ℝ)*(((X:ℂ)-a)⁻¹).re := calc
    _ ≤ (d b:ℝ)*(x-β)⁻¹ := le_mul_of_one_le_left hpos' hd'
    _ = _ := congrArg _ hval.symm
    _ ≤ _ := Finset.single_le_sum hnon hbS
  exact hU.trans (by linarith only [hL])

end RootTwoDot.HinzWeightedHorizontal

end

section
namespace RootTwoDot.HinzWeightedStrip
open Complex Metric Set Filter
open HinzWeightedHorizontal HinzWeightedDiskData HinzFiniteSlope HinzPrincipalPole
open HinzGoldenEulerBoundary
open scoped Classical Topology

theorem weighted_zero_free_strip {r s : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧
      ∀ (w : Ideal HinzVaughan.GI → ℂ) (_hm : ∀ I J, w (I*J)=w I*w J)
        (_h1 : w ⊤=1) (_h0 : w ⊥=0) (_hw : ∀ I, ‖w I‖≤1)
        {D1 D2 : ℝ} (E1 : Data w D1) (_E2 : Data (fun J => (w J)^2) D2) (y β : ℝ),
        1-δ/(1+3*C+4*error D1 y+error D2 (2*y))≤β →
        E1.F ((β:ℂ)+I*(y:ℂ)) ≠ 0 := by
  obtain ⟨C,hC,hCbound⟩ := principal_logDeriv_remainder ht hn hr
  obtain ⟨U,hU,hUi⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hCbound
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhds_iff.mp hU
  let d := min (δ/2) (1/16)
  have hd : 0<d := lt_min (by linarith) (by norm_num)
  have hds : d≤1/16 := min_le_right _ _
  have hdδ : d<δ := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨C,d/8,hC,by positivity,?_⟩
  intro w hm h1 h0 hw D1 D2 E1 E2 y β hβ hzero
  by_cases hβr : 1<β
  · have hz : 1<((β:ℂ)+I*(y:ℂ)).re := by simpa [mul_re] using hβr
    have hl := weight_euler_lower ht hn hr w hm h1 h0 hw hz
    have H := norm_pos_iff.mp ((Real.exp_pos _).trans_le hl)
    exact H ((E1.agrees _ hz).symm.trans hzero)
  push Not at hβr
  let M := 1+3*C+4*error D1 y+error D2 (2*y)
  have hM : 1≤M := by dsimp [M]; linarith [error_nonneg (y:=y) E1.Dpos,error_nonneg (y:=2*y) E2.Dpos]
  have hMp : 0<M := by linarith
  let η := d/M
  have hηp : 0<η := div_pos hd hMp
  have hηd : η ≤ d := (div_le_self hd.le hM)
  have hηM : M*η=d := by dsimp [η]; field_simp
  have hηδ : η<δ := hηd.trans_lt hdδ
  let x := 1+η
  have hx : 1<x := by dsimp [x]; linarith
  have hx2 : x≤2 := by dsimp [x]; linarith
  have hxU : x∈U := by
    apply hδU
    rw [mem_ball,Real.dist_eq,show x-1=η by dsimp [x]; ring,abs_of_pos hηp]
    exact hηδ
  have hP : |(logDeriv (angularL ht hn hr 0) (x:ℂ)).re + (x-1)⁻¹| ≤ C :=
    hUi ⟨hxU,hx⟩
  have hxη : x-1=η := by dsimp [x]; ring
  have hP' : -(logDeriv (angularL ht hn hr 0) (x:ℂ)).re ≤ η⁻¹+C := by
    rw [hxη,abs_le] at hP
    linarith only [hP.1]
  have hβη : 1-η/8≤β := by
    change 1-(d/8)/M≤β at hβ
    have he : (d/8)/M=η/8 := by dsimp [η]; ring
    rwa [he] at hβ
  have hβl : (9/10:ℝ)≤β := by linarith
  have hD1 := (weighted_horizontal_bounds ht hn hr w hm h1 h0 hw E1 y hx hx2).2 β hβl hβr hzero
  have hm2 : ∀ I J, (w (I*J))^2=(w I)^2*(w J)^2 := by intros; rw [hm,mul_pow]
  have hb1 : (w ⊤)^2=1 := by rw [h1,one_pow]
  have hb0 : (w ⊥)^2=0 := by rw [h0,zero_pow (by decide)]
  have hb (J) : ‖(w J)^2‖≤1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw J)
  have h2 := (weighted_horizontal_bounds ht hn hr _ hm2 hb1 hb0 hb E2 (2*y) hx hx2).1
  push_cast at h2
  have heq : (x:ℂ)+I*(2*(y:ℂ))=(x:ℂ)+2*I*(y:ℂ) := by ring
  rw [heq] at h2
  have h341 := weight_logderiv_sign ht hn hr w hm h1 h0 hw hx y
  have hend : 4*(x-β)⁻¹ ≤ 3*η⁻¹+M := by
    dsimp [M]
    linarith only [hP',hD1,h2,h341]
  have hgap : 0 < x-β := by linarith
  have hgap' : (8/9:ℝ)*η⁻¹ ≤ (x-β)⁻¹ := by
    rw [← one_div η, ← one_div (x-β), mul_one_div, div_le_div_iff₀ hηp hgap]
    linarith only [hxη,hβη]
  have hu : M ≤ (1/16:ℝ)*η⁻¹ := by
    rw [← one_div η, mul_one_div, le_div_iff₀ hηp, hηM]
    exact hds
  linarith only [hu,hgap',hend,inv_pos.mpr hηp]

end RootTwoDot.HinzWeightedStrip

end
