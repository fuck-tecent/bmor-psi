import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertLocalWindow
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertRectangleCover

namespace RivatSargos2001

open Finset MeasureTheory
open scoped ComplexConjugate

noncomputable section

def rsRawSixth (S : Finset ℕ) (x y : ℝ) : ℝ :=
  ‖∑ n ∈ S, typeIPhase ((n:ℝ)^2*x+(n:ℝ)^4*y)‖^6

def rsBothCells (S : Finset ℕ) := momentTriples S ×ˢ momentTriples S

def rsSquareGap (v : rsCell) : ℤ := (triplePower 2 v.1 : ℤ)-triplePower 2 v.2

private theorem cc_add (x y : ℝ) : typeIPhase (x+y)=typeIPhase x*typeIPhase y := by
  unfold typeIPhase
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem cc_sub (x y : ℝ) : typeIPhase (x-y)=typeIPhase x*conj (typeIPhase y) := by
  unfold typeIPhase
  rw [← Complex.exp_conj,← Complex.exp_add]; congr 1
  push_cast; simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat]; ring

theorem rs_raw_sixth_expansion (S : Finset ℕ) (x y : ℝ) :
    (rsRawSixth S x y : ℂ) = ∑ v ∈ rsBothCells S,
      typeIPhase ((rsSquareGap v : ℝ)*x) * typeIPhase ((rsGap v : ℝ)*y) := by
  let f (n : ℕ) := typeIPhase ((n:ℝ)^2*x+(n:ℝ)^4*y)
  let g (p : rsTriple) := typeIPhase ((triplePower 2 p:ℝ)*x+(triplePower 4 p:ℝ)*y)
  have hc : (∑ n ∈ S, f n)^3 = ∑ p ∈ momentTriples S,g p := by
    have h (p : rsTriple) : g p=f p.1*(f p.2.1*f p.2.2) := by
      dsimp [g,f,triplePower]; rw [← cc_add,← cc_add]; congr 1; push_cast; ring
    simp only [h,momentTriples,sum_product,← mul_sum,← sum_mul]
    ring
  have hn : (rsRawSixth S x y : ℂ) = (∑ n ∈ S,f n)^3 * conj ((∑ n ∈ S,f n)^3) := by
    rw [Complex.mul_conj',norm_pow]
    change ((‖∑ n ∈ S, f n‖^6 : ℝ):ℂ) = _
    push_cast; ring
  rw [hn,hc,map_sum]
  simp only [rsBothCells,sum_product,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  simp only [g,← cc_sub,← cc_add,rsSquareGap,rsGap]
  congr 1
  push_cast
  ring

private def csmooth (L : ℝ) (f : ℝ → ℂ) : ℂ := ∫ s : ℝ in 0..L, ∫ t : ℝ in 0..L, f (s-t)

private theorem csmooth_real (L : ℝ) (f : ℝ → ℝ) :
    csmooth L (fun x => (f x : ℂ)) = (rsSmooth f L 0 : ℂ) := by
  simp only [csmooth,rsSmooth,zero_add,intervalIntegral.integral_ofReal]

private theorem csmooth_sum {ι : Type*} (E : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ E, Continuous (f i)) (L : ℝ) :
    csmooth L (fun x => ∑ i ∈ E,f i x) = ∑ i ∈ E,csmooth L (f i) := by
  have hc (i : ι) (hi : i ∈ E) : Continuous (fun s : ℝ => ∫ t : ℝ in 0..L, f i (s-t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun s t : ℝ => f i (s-t)) ((hf i hi).comp (continuous_fst.sub continuous_snd)) _ _
  have inner (s : ℝ) : (∫ t : ℝ in 0..L, ∑ i ∈ E,f i (s-t)) = ∑ i ∈ E,∫ t : ℝ in 0..L, f i (s-t) :=
    intervalIntegral.integral_finsetSum (fun i hi => ((hf i hi).comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
  simp only [csmooth,inner,intervalIntegral.integral_finsetSum (fun i hi => (hc i hi).intervalIntegrable 0 L)]

private theorem csmooth_const_mul (L : ℝ) (c : ℂ) (f : ℝ → ℂ) :
    csmooth L (fun x => c*f x) = c*csmooth L f := by
  simp only [csmooth,intervalIntegral.integral_const_mul]

private theorem csmooth_mode (L : ℝ) (k : ℤ) :
    csmooth L (fun s => typeIPhase ((k:ℝ)*s)) = ((‖quarticKernel L k‖^2:ℝ):ℂ) := by
  simp only [csmooth,mul_sub,cc_sub,intervalIntegral.integral_const_mul,
    intervalIntegral.intervalIntegral_conj,intervalIntegral.integral_mul_const]
  change quarticKernel L k*conj (quarticKernel L k) = _
  rw [Complex.mul_conj',Complex.ofReal_pow]

theorem rs_inner_smooth (S : Finset ℕ) (L x : ℝ) : (rsSmooth (rsRawSixth S x) L 0 : ℂ) =
      ∑ v ∈ rsBothCells S, ((‖quarticKernel L (rsGap v)‖^2:ℝ):ℂ)*typeIPhase ((rsSquareGap v:ℝ)*x) := by
    rw [← csmooth_real]
    simp_rw [rs_raw_sixth_expansion]
    rw [csmooth_sum]
    · apply sum_congr rfl
      intro v _
      rw [csmooth_const_mul,csmooth_mode,mul_comm]
    · intro v _
      unfold typeIPhase
      fun_prop

/-- Both coordinates are smoothed by independent triangular weights. The
    Fourier coefficients in the resulting sextuple sum are all nonnegative. -/
theorem rs_double_smooth (S : Finset ℕ) (D L : ℝ) :
    rsSmooth (fun x => rsSmooth (rsRawSixth S x) L 0) D 0 =
      ∑ v ∈ rsBothCells S, ‖quarticKernel D (rsSquareGap v)‖^2 * ‖quarticKernel L (rsGap v)‖^2 := by
  let T := rsBothCells S
  have out : (rsSmooth (fun x => rsSmooth (rsRawSixth S x) L 0) D 0 : ℂ) =
      ∑ v ∈ T, ((‖quarticKernel L (rsGap v)‖^2:ℝ):ℂ)*((‖quarticKernel D (rsSquareGap v)‖^2:ℝ):ℂ) := by
    rw [← csmooth_real]
    simp_rw [rs_inner_smooth]
    rw [csmooth_sum]
    · apply sum_congr rfl
      intro v _
      rw [csmooth_const_mul,csmooth_mode]
    · intro v _
      unfold typeIPhase
      fun_prop
  rw [Finset.sum_congr rfl (fun v (_ : v ∈ rsBothCells S) =>
    mul_comm (‖quarticKernel D (rsSquareGap v)‖^2) (‖quarticKernel L (rsGap v)‖^2))]
  exact_mod_cast out

/-- Selecting the terms with zero quadratic frequency in the double
    triangular sum recovers a full period in the quadratic variable. -/
theorem rs_smooth_period_compression (S : Finset ℕ) {D L : ℝ} (hD : 0 ≤ D) :
    D^2 * rsSmooth (rsProfile S (fun _ => 1)) L 0 ≤
      rsSmooth (fun x => rsSmooth (rsRawSixth S x) L 0) D 0 := by
  have hc := rs_smooth_expansion S (fun _ => 1) L 0
  simp only [rsWeight,tripleWeight,mul_one,map_one,mul_zero,typeIPhase,Complex.ofReal_zero,
    zero_mul,Complex.exp_zero,one_mul] at hc
  have he : rsSmooth (rsProfile S (fun _ => 1)) L 0 =
      ∑ v ∈ rsCells S, ‖quarticKernel L (rsGap v)‖^2 := by exact_mod_cast hc
  rw [he,rs_double_smooth,mul_sum]
  have hs : rsCells S ⊆ rsBothCells S := filter_subset _ _
  calc
    _ = ∑ v ∈ rsCells S, ‖quarticKernel D (rsSquareGap v)‖^2*‖quarticKernel L (rsGap v)‖^2 := by
      apply sum_congr rfl
      intro v hv
      have hzero : rsSquareGap v=0 := by
        dsimp [rsSquareGap]
        rw [(mem_filter.mp hv).2,sub_self]
      simp [hzero,quarticKernel_eq,Real.norm_eq_abs,abs_of_nonneg hD]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)

end
end RivatSargos2001

namespace RivatSargos2001
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

private theorem raw_continuous (S : Finset ℕ) :
    Continuous (fun p : ℝ × ℝ => rsRawSixth S p.1 p.2) := by
  unfold rsRawSixth typeIPhase
  fun_prop

private theorem sharp_profile (S : Finset ℕ) {L : ℝ} (hL : 0 < L) (t : ℝ) :
    L*(∫ y : ℝ in t..t+2*L, rsProfile S (fun _ => 1) y) ≤
      8*rsSmooth (rsProfile S (fun _ => 1)) L 0 := by
  let F := rsProfile S (fun _ => 1)
  have hf : Continuous F := rs_profile_continuous _ _
  have h (v : ℝ) : (L/2)*(∫ y : ℝ in v..v+L/2, F y) ≤ rsSmooth F L 0 :=
    (rs_sharp_le_smooth hf (rs_profile_nonneg _ _) hL v).trans
      (rs_smoothed_majorant S _ (fun _ _ => by simp) L v)
  have h1 := h t
  have h2 := h (t+L/2)
  have h3 := h (t+L)
  have h4 := h (t+3*L/2)
  rw [show t+L/2+L/2=t+L by ring] at h2
  rw [show t+L+L/2=t+3*L/2 by ring] at h3
  rw [show t+3*L/2+L/2=t+2*L by ring] at h4
  change L*(∫ y : ℝ in t..t+2*L, F y) ≤ 8*rsSmooth F L 0
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable t (t+L))
      (hf.intervalIntegrable (t+L) (t+2*L)),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable t (t+L/2))
      (hf.intervalIntegrable (t+L/2) (t+L)),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (t+L) (t+3*L/2))
      (hf.intervalIntegrable (t+3*L/2) (t+2*L))]
  linarith only [h1,h2,h3,h4]

private theorem raw_reflect (S : Finset ℕ) (x y : ℝ) : rsRawSixth S (-x) (-y) = rsRawSixth S x y := by
  have he (z : ℝ) : typeIPhase (-z) = conj (typeIPhase z) := by
    unfold typeIPhase
    rw [← Complex.exp_conj]
    congr 1
    push_cast
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat]
    ring
  unfold rsRawSixth
  simp_rw [mul_neg,← neg_add,he,← map_sum,Complex.norm_conj]

set_option maxHeartbeats 650000 in
/-- Compress a full period of the quadratic coefficient into the strip
    from zero to D, preserving the quartic integration window. -/
theorem rs_period_compression (S : Finset ℕ) {D L : ℝ} (hD : 0 < D) (hL : 0 < L) :
    D*(∫ y : ℝ in -L..L, rsProfile S (fun _ => 1) y) ≤
      16*(∫ x : ℝ in 0..D, ∫ y : ℝ in -L..L, rsRawSixth S x y) := by
  let F := rsRawSixth S
  let G (x : ℝ) := ∫ y : ℝ in -L..L, F x y
  let R (x : ℝ) := rsSmooth (F x) L 0
  have hc := raw_continuous S
  have hx (x : ℝ) : Continuous (F x) := by
    dsimp only [F,rsRawSixth,typeIPhase]; fun_prop
  have hG : Continuous G := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := F) hc _ _
  have hR : Continuous R := by
    have he : R=fun x => (∑ v ∈ rsBothCells S,
        ((‖quarticKernel L (rsGap v)‖^2:ℝ):ℂ)*typeIPhase ((rsSquareGap v:ℝ)*x)).re :=
      funext fun x => by rw [← rs_inner_smooth,Complex.ofReal_re]
    rw [he]
    unfold typeIPhase
    fun_prop
  have hp (x y : ℝ) : 0 ≤ F x y := by dsimp [F,rsRawSixth]; positivity
  have hRp (x : ℝ) : 0 ≤ R x := intervalIntegral.integral_nonneg hL.le fun _ _ =>
    intervalIntegral.integral_nonneg hL.le fun _ _ => hp _ _
  have h0 := sharp_profile S hL (-L)
  rw [show -L+2*L=L by ring] at h0
  have h1 := rs_smooth_period_compression S (L := L) hD.le
  have h2 := rs_smooth_le_sharp hR hRp hD
  have h3 : (∫ x : ℝ in -D..D, R x) ≤ L*(∫ x : ℝ in -D..D, G x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith) (hR.intervalIntegrable _ _)
      ((continuous_const.mul hG).intervalIntegrable _ _) fun x _ => rs_smooth_le_sharp (hx x) (hp x) hL
  have hGe (x : ℝ) : G (-x) = G x := by
    have h (y : ℝ) : F (-x) y=F x (-y) := by simpa only [neg_neg] using raw_reflect S x (-y)
    dsimp only [G]
    simp_rw [h]
    rw [intervalIntegral.integral_comp_neg]
    simp
  have hs : (∫ x : ℝ in -D..D, G x)=2*(∫ x : ℝ in 0..D, G x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable (-D) 0) (hG.intervalIntegrable 0 D)]
    have he := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := D) G
    simp only [hGe,neg_zero] at he
    linarith only [he]
  change D^2*rsSmooth (rsProfile S (fun _ => 1)) L 0 ≤ rsSmooth R D 0 at h1
  change D*(∫ y : ℝ in -L..L, rsProfile S (fun _ => 1) y) ≤ 16*(∫ x : ℝ in 0..D, G x)
  rw [hs] at h3
  apply (mul_le_mul_iff_right₀ (mul_pos hD hL)).mp
  calc
    _ = D^2*(L*(∫ y : ℝ in -L..L, rsProfile S (fun _ => 1) y)) := by ring
    _ ≤ D^2*(8*rsSmooth (rsProfile S (fun _ => 1)) L 0) := mul_le_mul_of_nonneg_left h0 (sq_nonneg _)
    _ = 8*(D^2*rsSmooth (rsProfile S (fun _ => 1)) L 0) := by ring
    _ ≤ 8*(D*(∫ x : ℝ in -D..D, R x)) := mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
    _ ≤ 8*(D*(L*(2*(∫ x : ℝ in 0..D, G x)))) := by gcongr
    _ = _ := by ring

end
end RivatSargos2001
