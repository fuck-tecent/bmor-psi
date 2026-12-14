import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part007

section
namespace DiAdditiveResearch.Arithmetic
open Set Complex HeathBrown1979 MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
noncomputable section

set_option maxHeartbeats 750000 in
theorem boundary_completion (a d : ℕ) [NeZero a] (k : ℤ) (u : ℝ)
    {lo hi : ℝ} (hl : 0 < lo) (hle : lo ≤ hi) (w : ℝ → ℂ) (hw : ContDiff ℝ 2 w)
    (hs : ∀ r ∉ Icc lo hi, w r = 0) :
    (∑ r ∈ (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun r => Nat.Coprime r a),
      eC (((-k*(d:ℤ):ℤ):ℝ)*(((r:ZMod a)⁻¹).val:ℝ)/(a:ℝ)) *
      (w r * eC (u/(r:ℝ)))) =
    (((a:ℝ)⁻¹:ℝ):ℂ) * ∑' l : ℤ, conj (DiAdditiveResearch.Signed.signedKl a (k*(d:ℤ)) l) *
       ∫ r in lo..hi, w r * eC (u/r+(l:ℝ)*r/(a:ℝ)) := by
  let F (r : ℝ) := w r * eC (u/r)
  have hF : ContDiff ℝ 2 F := by
    apply contDiff_iff_contDiffAt.mpr
    intro r
    by_cases hr : r = 0
    · subst r
      apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hl] with r hr
      simp [F,hs r (fun h => not_le_of_gt hr h.1)]
    · have hu : ContDiffAt ℝ 2 (fun t : ℝ => u/t) r := contDiffAt_const.div contDiffAt_id hr
      have hcu := Complex.ofRealCLM.contDiff.contDiffAt.comp r hu
      exact hw.contDiffAt.mul (((contDiffAt_const.mul hcu).mul contDiffAt_const).cexp)
  have he := poisson_coprime_inverse_twist a (-k*(d:ℤ)) hl hle hF
    (fun r hr => by simp [F,hs _ hr])
  refine he.trans ?_
  apply congrArg (fun z : ℂ => (((a:ℝ)⁻¹:ℝ):ℂ)*z)
  refine tsum_congr fun l => ?_
  rw [DiAdditiveResearch.Signed.conjugate_signedKl,DiAdditiveResearch.Signed.poisson_kl_signed,neg_mul]
  apply congrArg (fun z : ℂ => DiAdditiveResearch.Signed.signedKl a (-(k*(d:ℤ))) (-l)*z)
  refine intervalIntegral.integral_congr fun r _ => ?_
  dsimp only [F,eC]
  simp only [Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]
  ring

set_option maxHeartbeats 750000 in
theorem boundary_transverse_zero {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H A d : ℕ), 1 ≤ H → 1 ≤ A → 1 ≤ d →
    ∀ (K S : Finset ℕ), (∀ h ∈ K, H ≤ h ∧ h ≤ 2*H) → (∀ a ∈ S, A ≤ a ∧ a ≤ 2*A) →
    ∀ (z : ℕ → ℤ), (∀ h ∈ K, (z h).natAbs = h*d) →
    ∀ (R B : ℝ), 0 < R → 0 ≤ B → ∀ (u : ℕ → ℕ → ℝ) (w : ℕ → ℕ → ℝ → ℂ),
    (∀ h ∈ K, ∀ a ∈ S, ∀ r ∈ Icc (R/2) (4*R), ‖w h a r‖ ≤ B) →
    ‖∑ h ∈ K, (∑ a ∈ S, (∫ r in R/2..4*R, w h a r * eC (u h a/r))*
       transverseTrace a (z h)/(a:ℂ))/(h:ℂ)‖ ≤ C*(R*B)*(2*(A:ℝ))^ε*(2*(H:ℝ)*d)^ε := by
  obtain ⟨C,hC,h⟩ := transverse_zero_block he
  refine ⟨(7/2)*C,by positivity,?_⟩
  intro H A d hH hA hd K S hK hS z hz R B hR hB u w hw
  have hR' : R/2 ≤ 4*R := by linarith
  have hI (k : ℕ) (hk : k ∈ K) (a : ℕ) (ha : a ∈ S) :
      ‖∫ r in R/2..4*R, w k a r*eC (u k a/r)‖ ≤ (7/2)*R*B := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=B) (fun r hr => ?_)).trans_eq ?_
    · rw [uIoc_of_le hR'] at hr
      rw [norm_mul,norm_eC,mul_one]
      exact hw k hk a ha r ⟨hr.1.le,hr.2⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hR')]; ring
  apply (h H A d hH hA hd K S hK hS z hz _ _ (by positivity) hI).trans_eq
  ring
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 700000 in
/-- The normalized integral for a nonzero progression frequency, with any
number of integrations by parts and an explicit smoothing width. -/
theorem progression_fourier_decay {a b q Δ W : ℝ} (hab : a ≤ b) (hq : 0 < q) (hΔ : 0 < Δ)
    (k : ℤ) (hk : k ≠ 0) (N : ℕ) (w : ℕ → ℝ → ℂ)
    (hw : ∀ j < N, ∀ t ∈ Icc a b, HasDerivAt (w j) (w (j+1) t) t)
    (hc : ∀ j ≤ N, ContinuousOn (w j) (Icc a b))
    (hv : ∀ j < N, w j a = 0 ∧ w j b = 0)
    (hW : ∀ t ∈ Icc a b, ‖w N t‖ ≤ W/Δ^N) :
    ‖(q:ℂ)⁻¹ * ∫ t in a..b, w 0 t * eC (-((k:ℝ)*t/q))‖ ≤
      ((b-a)*W/q)*(q/(2*Real.pi*Δ*|(k:ℝ)|))^N := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  let z : ℂ := -(2*(Real.pi:ℂ)*(k:ℂ)/(q:ℂ))*I
  have hz : z ≠ 0 := by dsimp [z]; exact mul_ne_zero (neg_ne_zero.mpr
    (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (by exact_mod_cast hk)) (Complex.ofReal_ne_zero.mpr hq.ne'))) Complex.I_ne_zero
  have hre : z.re = 0 := by dsimp [z]; push_cast; simp [Complex.mul_re,Complex.div_im]
  have hn : ‖z‖ = 2*Real.pi*|(k:ℝ)|/q := by
    dsimp [z]; simp [norm_mul,norm_div,Real.norm_eq_abs,abs_of_pos hq,abs_of_pos Real.pi_pos]
  have hphase (t : ℝ) : eC (-((k:ℝ)*t/q)) = Complex.exp (z*(t:ℂ)) := by
    unfold eC; dsimp [z]; congr 1; push_cast; ring
  simp_rw [hphase]
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]
  have h := DiAdditiveResearch.damped_oscillation hab z hz hre.le N w hw hc hv hW
  rw [hre,zero_mul,Real.exp_zero,mul_one,hn] at h
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hq.le)).trans_eq ?_
  simp only [div_pow,mul_pow,div_eq_mul_inv,mul_inv_rev,inv_pow,inv_inv]
  ring

set_option maxHeartbeats 700000 in
/-- The published Fourier term includes its unit arithmetic twist. -/
theorem actual_progression_decay (h g a r : ℕ) {M Δ W : ℝ} (hM : 0 < M) (hΔ : 0 < Δ)
    (hq : 0 < weilAPModulus g a r) (γ : ℝ) (f : ℝ → ℂ) (k : ℤ) (hk : k ≠ 0) (N : ℕ)
    (w : ℕ → ℝ → ℂ) (he : w 0 = weilAPKernel f γ h g a r)
    (hw : ∀ j < N, ∀ t ∈ Icc (M/2) (4*M), HasDerivAt (w j) (w (j+1) t) t)
    (hc : ∀ j ≤ N, ContinuousOn (w j) (Icc (M/2) (4*M)))
    (hv : ∀ j < N, w j (M/2) = 0 ∧ w j (4*M) = 0)
    (hW : ∀ t ∈ Icc (M/2) (4*M), ‖w N t‖ ≤ W/Δ^N) :
    let q : ℝ := weilAPModulus g a r
    ‖(q:ℂ)⁻¹ * weilAPFourierTerm h g a r M γ f k‖ ≤
      ((4*M-M/2)*W/q)*(q/(2*Real.pi*Δ*|(k:ℝ)|))^N := by
  dsimp only
  have hh := progression_fourier_decay (a:=M/2) (b:=4*M) (by linarith)
    (Nat.cast_pos.mpr hq) hΔ k hk N w hw hc hv hW
  simp only [weilAPFourierTerm,he,norm_mul,norm_eC,one_mul] at hh ⊢
  exact hh
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set MeasureTheory Complex HeathBrown1979
noncomputable section

set_option maxHeartbeats 650000 in
def reciprocalSquareMass : ℝ := ∑' k : ℤ, ((k:ℝ)^2)⁻¹
set_option maxHeartbeats 650000 in
theorem reciprocal_square_summable : Summable (fun k : ℤ => ((k:ℝ)^2)⁻¹) := by
  simpa only [Real.rpow_neg (abs_nonneg _),Real.rpow_two,sq_abs] using
    (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2))

set_option maxHeartbeats 650000 in
theorem absolute_frequency_tail {F : ℤ → ℂ} {A T H : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T) (hH : 0 < H)
    (N : ℕ) (hF : ∀ k : ℤ, H < |(k:ℝ)| → ‖F k‖ ≤ A*(T/|(k:ℝ)|)^(N+2)) :
    let f := fun k : ℤ => if H < |(k:ℝ)| then F k else 0
    Summable f ∧ ‖∑' k, f k‖ ≤ (A*T^2*(T/H)^N)*reciprocalSquareMass := by
  let B := A*T^2*(T/H)^N
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let f (k : ℤ) : ℂ := if H < |(k:ℝ)| then F k else 0
  have hmaj (k : ℤ) : ‖f k‖ ≤ B*((k:ℝ)^2)⁻¹ := by
    by_cases h : H < |(k:ℝ)|
    · rw [show f k = F k by simp [f,h]]
      have hle := pow_le_pow_left₀ (div_nonneg hT (abs_nonneg _))
        (div_le_div_of_nonneg_left hT hH h.le) N
      refine (hF k h).trans ?_
      rw [pow_add]
      calc _ = (A*(T/|(k:ℝ)|)^2)*(T/|(k:ℝ)|)^N := by ring
           _ ≤ (A*(T/|(k:ℝ)|)^2)*(T/H)^N := mul_le_mul_of_nonneg_left hle (by positivity)
           _ = _ := by dsimp [B]; rw [div_pow,sq_abs]; ring
    · rw [show f k = 0 by simp [f,h],norm_zero]
      positivity
  have hg := reciprocal_square_summable.mul_left B
  have hs := hg.of_nonneg_of_le (fun k => norm_nonneg (f k)) hmaj
  refine ⟨hs.of_norm, (norm_tsum_le_tsum_norm hs).trans ?_⟩
  exact (hs.tsum_le_tsum hmaj hg).trans_eq (tsum_mul_left (a:=B) (f:=fun k : ℤ => ((k:ℝ)^2)⁻¹))

set_option maxHeartbeats 650000 in
theorem progression_tail {q Δ M W H : ℝ} (hq : 0 < q) (hΔ : 0 < Δ) (hM : 0 ≤ M)
    (hW : 0 ≤ W) (hH : 0 < H) (N : ℕ) (F : ℤ → ℂ)
    (hF : ∀ k : ℤ, k ≠ 0 → ‖F k‖ ≤ (M*W/q)*(q/(2*Real.pi*Δ*|(k:ℝ)|))^(N+2)) :
    let T := q/(2*Real.pi*Δ)
    let f := fun k : ℤ => if H < |(k:ℝ)| then F k else 0
    Summable f ∧ ‖∑' k, f k‖ ≤ (M*W/q*T^2*(T/H)^N)*reciprocalSquareMass := by
  apply absolute_frequency_tail (by positivity) (by positivity) hH
  intro k hk
  have hk' : k ≠ 0 := by intro he; simp [he] at hk; linarith
  simpa only [div_div] using hF k hk'
end
end DiAdditiveResearch.Arithmetic
end
