import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part016
import Mathlib.MeasureTheory.Function.Holder
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.GreenPoincare

section
namespace DiAdditiveResearch.Signed
open DISoft Complex MeasureTheory Set Filter Topology
noncomputable section

theorem opposite_kernel_differentiable {ξ : ℝ} (hξ : 0 ≤ ξ) :
    DifferentiableOn ℂ (fun s => oppKernel s ξ) {s : ℂ | 1/2 < s.re} := by
  intro s₀ hs₀
  change 1/2 < s₀.re at hs₀
  let ε := (s₀.re - 1/2)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have meas (s : ℂ) : Measurable (fun p : ℝ × ℝ => oppIntegrand s ξ p.1 p.2) :=
    ((by fun_prop : Measurable (fun p : ℝ × ℝ => Complex.exp (4*Real.pi*I*p.1*p.2))).mul
      (measurable_kint s ξ))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μK)
    (F:=fun s p => oppIntegrand s ξ p.1 p.2)
    (F':=fun s p => -((Real.log (1+p.2^2):ℝ):ℂ) * oppIntegrand s ξ p.1 p.2)
    (bound:=fun p => Real.log (1+p.2^2) * (p.1 * Real.exp (-2*Real.pi*p.1) * (1+p.2^2)^(-(s₀.re-ε))))
    (Metric.ball_mem_nhds s₀ hε) (Eventually.of_forall fun s => (meas s).aestronglyMeasurable)
    (opp_integrable hs₀ hξ)
    ((by fun_prop : Measurable (fun p : ℝ × ℝ => ((Real.log (1+p.2^2):ℝ):ℂ))).neg.mul (meas s₀)).aestronglyMeasurable
    (ae_pos_fst.mono (fun p hp s hs => by
      rw [show -((Real.log (1+p.2^2):ℝ):ℂ) * oppIntegrand s ξ p.1 p.2 =
        flipPhase p.1 p.2 * (-((Real.log (1+p.2^2):ℝ):ℂ) * kint s ξ p.1 p.2) by unfold oppIntegrand; ring,
        norm_mul,flipPhase_norm,one_mul]
      refine norm_log_mul_kint_le s hξ p.1 p.2 hp ?_
      have h1 : dist s s₀ < ε := hs
      rw [Complex.dist_eq] at h1
      have h2 := Complex.abs_re_le_norm (s-s₀)
      rw [sub_re] at h2
      linarith [neg_abs_le (s.re-s₀.re)]))
    (integrable_log_majorant (by dsimp [ε]; linarith))
    (Eventually.of_forall (fun p s _ => by
      simpa only [oppIntegrand,mul_left_comm] using
        (hasDerivAt_kint s ξ p.1 p.2).const_mul (flipPhase p.1 p.2)))
  exact key.2.differentiableAt.differentiableWithinAt

def oppRemTerm (m : ℕ) (n : ℤ) (t : ℝ) (c : ℕ) (s : ℂ) : ℂ :=
  signedKl (c+1) m n * ((c+1:ℕ):ℂ)^(-2*s) * (oppKernel s (t/((c+1:ℕ):ℝ)^2)-A s)

theorem opposite_remainder_differentiable {m : ℕ} (hm : 0 < m) (n : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    DifferentiableOn ℂ (fun s => ∑' c, oppRemTerm m n t c s) {s : ℂ | 1/2 < s.re} := by
  have hsum := (signed_zeta_absolutely_summable hm n (s:=1) (by norm_num)).mul_left (Real.pi*t)
  apply differentiableOn_tsum_of_summable_norm hsum _ isOpen_re_gt_half
  · intro c s hs
    let q := c+1
    have hp : (0:ℝ) < q := by dsimp [q]; positivity
    have h1 : (1:ℝ) ≤ q := by exact_mod_cast Nat.succ_pos c
    change 1/2 < s.re at hs
    have hk := norm_oppKernel_sub_A (s:=s) (ξ:=t/(q:ℝ)^2) hs (by positivity)
    change ‖signedKl q m n * (q:ℂ)^(-2*s) * (oppKernel s (t/(q:ℝ)^2)-A s)‖ ≤
      Real.pi*t * ‖signedKl q m n * (q:ℂ)^(-2*(1:ℂ))‖
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_natCast_cpow_of_pos (Nat.succ_pos c),
      Complex.norm_natCast_cpow_of_pos (Nat.succ_pos c)]
    have he : (-2*(1:ℂ)).re = -(2:ℝ) := by norm_num
    rw [he,Real.rpow_neg hp.le,Real.rpow_two]
    have hpow : (q:ℝ)^(-2*s).re ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by simp; linarith)
    calc
      _ ≤ (‖signedKl q m n‖ * 1) * (Real.pi * (t/(q:ℝ)^2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) hk (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · intro c
    unfold oppRemTerm
    refine DifferentiableOn.mul (DifferentiableOn.mul (differentiableOn_const _) ?_) ?_
    · intro s _
      have hc : ((c+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero c
      exact (DifferentiableAt.const_cpow (differentiableAt_id.const_mul (-2:ℂ)) (Or.inl hc)).differentiableWithinAt
    · exact (opposite_kernel_differentiable (by positivity)).sub
        (DISoft.A_differentiableOn.mono (fun s hs => by change 1/2 < s.re at hs; change 0 < s.re; linarith))

end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open DISoft DISoft.SR Complex MeasureTheory
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace

noncomputable def productPair : L2F →L[ℂ] L2F →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing μF 2 2

theorem productPair_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {s w : ℂ} (hs : 1 < s.re) (hw : 1 < w.re) :
    productPair (PL2 m s) (PL2 n w) = ⟪toL2 (fun z => conj (poinc m s z)), PL2 n w⟫_ℂ := by
  have hc : MemLp (fun z => conj (poinc m s z)) 2 μF := (memLp_poinc hm hs).star
  rw [productPair,ContinuousLinearMap.lpPairing_eq_integral,show PL2 n w = toL2 (poinc n w) from rfl,
    inner_toLpOr hc (memLp_poinc hn hw)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_PL2 hm hs,coeFn_PL2 hn hw] with z hz hwz
  change (PL2 m s z)*(PL2 n w z) = conj (conj (poinc m s z))*poinc n w z
  rw [hz,hwz,conj_conj]

noncomputable def negZeta (m n : ℕ) (s : ℂ) : ℂ :=
  ∑' c : ℕ, signedKl (c+1) m (-(n:ℤ)) * ((c+1:ℕ):ℂ)^(-2*s)

theorem opposite_zeta_identity {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    A s * negZeta m n s = (n:ℂ)^2 * productPair (PL2 m s) (PL2 n (s+2)) -
      ∑' c, oppRemTerm m (-(n:ℤ)) ((m:ℝ)*n) c s := by
  let z (c : ℕ) := signedKl (c+1) m (-(n:ℤ)) * ((c+1:ℕ):ℂ)^(-2*s)
  let K (c : ℕ) := oppKernel s ((m:ℝ)*n/((c+1:ℕ):ℝ)^2)
  have hz : Summable z := (signed_zeta_absolutely_summable (m:=m) (by omega) (-(n:ℤ)) (s:=s) (by linarith)).of_norm
  have hr : Summable (fun c => z c*(K c - A s)) :=
    (opposite_remainder_summable (m:=m) (by omega) (-(n:ℤ)) ((m:ℝ)*n) (by positivity) (s:=s) (by linarith)).of_norm
  have hsum : ∑' c, z c*K c = (∑' c, z c*(K c-A s)) + (∑' c,z c)*A s := by
    rw [← tsum_mul_right,← hr.tsum_add (hz.mul_right _)]
    apply tsum_congr
    intro c
    ring
  have hn0 : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [productPair_eq hm hn hs (by simp; linarith),opposite_pairing_kernel hm hn hs]
  change A s*(∑' c,z c) = (n:ℂ)^2 * ((n:ℂ)⁻¹^2 * ∑' c,z c*K c) - ∑' c,z c*(K c-A s)
  rw [hsum]
  field_simp
  <;> ring

end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open DISoft DISoft.SR Complex MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace
noncomputable section

def continuedVector (m : ℕ) (s : ℂ) : L2F :=
  (4 * (Real.pi:ℂ) * m * s) • res Tc (lam s) (PL2 m (s+1))

theorem differentiableAt_continuedVector {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1/2 < s.re) :
    DifferentiableAt ℂ (continuedVector m) s := by
  have hlam : lam s ∈ slit (1 / (4/5 : ℝ) - 1) :=
    mem_slit_Tc (lam_mem_slit (by intro h; linarith))
  have hres : DifferentiableAt ℂ (res Tc) (lam s) :=
    (differentiableOn_res Tc_isSelfAdjoint Tc_re_inner_nonneg Tc_re_inner_le
      (by norm_num)).differentiableAt ((isOpen_slit _).mem_nhds hlam)
  have hl : DifferentiableAt ℂ lam s := by unfold lam; fun_prop
  have hv : DifferentiableAt ℂ (fun w => PL2 m (w+1)) s :=
    DifferentiableAt.comp (f:=fun w : ℂ => w+1) (g:=PL2 m) s
      (differentiableAt_PL2 hm (by simp; linarith)) (by fun_prop)
  exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => 4*(Real.pi:ℂ)*m*w) s).smul
    ((hres.comp s hl).clm_apply hv)

def continuedNegZeta (m n : ℕ) (s : ℂ) : ℂ :=
  (A s)⁻¹ * ((n:ℂ)^2 * productPair (continuedVector m s) (PL2 n (s+2)) -
    ∑' c, oppRemTerm m (-(n:ℤ)) ((m:ℝ)*n) c s)

theorem continuedNegZeta_agrees {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    continuedNegZeta m n s = negZeta m n s := by
  unfold continuedNegZeta continuedVector
  rw [← PL2_eq_res hm hs, ← opposite_zeta_identity hm hn hs, ← mul_assoc,
    inv_mul_cancel₀ (A_ne_zero (by linarith : 0 < s.re)),one_mul]

theorem continuedNegZeta_holomorphic {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    DifferentiableOn ℂ (continuedNegZeta m n) {s : ℂ | 1/2 < s.re} := by
  intro s hs
  change 1/2 < s.re at hs
  have hA := (A_differentiableAt (by linarith : 0 < s.re)).inv (A_ne_zero (by linarith : 0 < s.re))
  have hv := differentiableAt_continuedVector hm hs
  have hw : DifferentiableAt ℂ (fun w => PL2 n (w+2)) s :=
    DifferentiableAt.comp (f:=fun w : ℂ => w+2) (g:=PL2 n) s
      (differentiableAt_PL2 hn (by simp; linarith)) (by fun_prop)
  have hB := (productPair.differentiableAt.comp s hv).clm_apply hw
  have hr := (opposite_remainder_differentiable (m:=m) (by omega) (-(n:ℤ)) (t:=(m:ℝ)*n)
    (by positivity)).differentiableAt (isOpen_re_gt_half.mem_nhds hs)
  exact (hA.mul ((hB.const_mul ((n:ℂ)^2)).sub hr)).differentiableWithinAt

end
end DiAdditiveResearch.Signed
end
