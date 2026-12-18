import Conjectures.Erdos.P1057.Part042

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Classical
namespace Bounty
section Total
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ) (steps : List (Option (J ⊕ K)))
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
  (p : FullPermutationMixedPath n S B A Δ D steps x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonBirthLabel : FullMixedCommonBirthAddress M B steps → Option ((g : Fin N) × P g) :=
  initialAndBirthLabels (fullMixedCommonInitialPrime x) (fullMixedCommonPathBirthLabel n S B A Δ D steps x p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonBirthPerformed (a : FullMixedCommonBirthAddress M B steps) : Prop :=
  (fullMixedCommonBirthLabel n S B A Δ D steps x p a).isSome = true
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_initial_label (a : FullMixedCommonInitialAddress M) :
    fullMixedCommonBirthLabel n S B A Δ D steps x p (.inl a) = some (fullMixedCommonInitialPrime x a) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_new_label (a : FullMixedCommonStepAddress M B steps) :
    fullMixedCommonBirthLabel n S B A Δ D steps x p (.inr a) =
      fullMixedCommonPathBirthLabel n S B A Δ D steps x p a := rfl
variable [∀ g, DecidableEq (P g)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_initial_avoidance_iff :
    (∀ i a, fullMixedCommonPathBirthLabel n S B A Δ D steps x p a ≠ some (fullMixedCommonInitialPrime x i)) ↔
      (∀ a z, fullMixedPathBirthLabel n S B A Δ D steps x p a = some z →
        z.2 ∉ fullActiveInitialLedger x z.1) := by
  rw [full_mixed_common_initial_avoids_iff]
  exact full_mixed_common_path_all_labels_iff n S B A Δ D steps x p _
end Total
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_localized_divisor_moment_cost {C : ℝ} (_hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ Z : ℝ, 1 ≤ Z → log Z ≤ C*L →
      (⌈3*Z⌉₊ : ℝ)*(1+log (⌈3*Z⌉₊ : ℝ))^15 ≤ Z*L^(16 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (4*(2+C+log 4)^15 : ℝ)] with L hL hK
  intro Z hZ hZlog
  have hZ0 : 0 < Z := by linarith
  have hNpos : (0 : ℝ) < ⌈3*Z⌉₊ := lt_of_lt_of_le (by positivity) (Nat.le_ceil (3*Z))
  have hNle : (⌈3*Z⌉₊ : ℝ) ≤ 4*Z := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 3*Z by positivity)
    linarith
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hlog : 1+log (⌈3*Z⌉₊ : ℝ) ≤ (2+C+log 4)*L := by
    have hh := log_le_log hNpos hNle
    rw [log_mul (by norm_num : (4 : ℝ) ≠ 0) hZ0.ne'] at hh
    nlinarith
  calc
    _ ≤ (4*Z)*((2+C+log 4)*L)^15 :=
      mul_le_mul hNle (pow_le_pow_left₀ (by positivity) hlog 15) (by positivity) (by positivity)
    _ = (4*(2+C+log 4)^15)*Z*L^15 := by rw [mul_pow]; ring
    _ ≤ L*Z*L^15 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK hZ0.le) (pow_nonneg (by linarith) _)
    _ = Z*L^(16 : ℝ) := by norm_num only [rpow_ofNat]; ring
end Bounty
end
section
open Finset MeasureTheory
open scoped ContDiff FourierTransform
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def localAdditivePolynomial (S : Finset ℕ) (a : ℕ → ℂ) (β : ℝ) : ℂ :=
  ∑ n ∈ S, a n * Complex.exp (((2 * Real.pi * β * n : ℝ) : ℂ) * Complex.I)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def localAdditiveConvolution (S : Finset ℕ) (a : ℕ → ℂ) (H v : ℝ) : ℂ :=
  ∑ n ∈ S, a n * localMellinKernelSchwartz (((n:ℝ)-v)/H)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_kernel_translate_compact (n : ℝ) {H : ℝ} (hH : 0 < H) :
    HasCompactSupport (fun v => localMellinKernelSchwartz ((n-v)/H)) := by
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Set.Icc (n-H) (n+H)))
  intro v hv
  apply local_mellin_kernel_unit_support
  apply lt_of_not_ge
  intro hb
  rw [abs_div, abs_of_pos hH] at hb
  have hh := abs_le.mp ((div_le_one hH).mp hb)
  exact hv ⟨by linarith [hh.2], by linarith [hh.1]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_additive_convolution_contDiff (S : Finset ℕ) (a : ℕ → ℂ) (H : ℝ) :
    ContDiff ℝ ∞ (localAdditiveConvolution S a H) := by
  apply ContDiff.sum
  intro n hn
  exact contDiff_const.mul (localMellinKernelSchwartz.smooth'.comp (by fun_prop))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_additive_convolution_compact (S : Finset ℕ) (a : ℕ → ℂ)
    {H : ℝ} (hH : 0 < H) : HasCompactSupport (localAdditiveConvolution S a H) := by
  change HasCompactSupport (fun v => ∑ n ∈ S, a n * localMellinKernelSchwartz (((n:ℝ)-v)/H))
  have hc := HasCompactSupport.finset_sum (s := S)
    (fun n hn => (local_kernel_translate_compact (n:ℝ) hH).mul_left (f := fun _ => a n))
  simpa only [Finset.sum_fn, Pi.mul_apply] using hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def localAdditiveSchwartz (S : Finset ℕ) (a : ℕ → ℂ)
    (H : ℝ) (hH : 0 < H) : SchwartzMap ℝ ℂ :=
  (local_additive_convolution_compact S a hH).toSchwartzMap
    (local_additive_convolution_contDiff S a H)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integral_translate_div_scale (f : ℝ → ℂ) (n : ℝ) {H : ℝ} (hH : 0 < H) :
    (∫ v : ℝ, f ((n-v)/H)) = (H:ℂ) * ∫ u : ℝ, f u := by
  rw [integral_sub_left_eq_self (fun v => f (v/H)) volume n,
    Measure.integral_comp_div, abs_of_pos hH, Complex.real_smul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_kernel_translate_inverse_fourier (n β : ℝ) {H : ℝ} (hH : 0 < H) :
    (∫ v : ℝ, Complex.exp (((2*Real.pi*β*v:ℝ):ℂ)*Complex.I) *
      localMellinKernelSchwartz ((n-v)/H)) =
        (H:ℂ) * Complex.exp (((2*Real.pi*β*n:ℝ):ℂ)*Complex.I) *
          𝓕 localMellinKernelSchwartz (H*β) := by
  let F : ℝ → ℂ := fun u => Complex.exp (((-2*Real.pi*u*(H*β):ℝ):ℂ)*Complex.I) *
    localMellinKernelSchwartz u
  have heq (v : ℝ) : Complex.exp (((2*Real.pi*β*v:ℝ):ℂ)*Complex.I) *
      localMellinKernelSchwartz ((n-v)/H) =
        Complex.exp (((2*Real.pi*β*n:ℝ):ℂ)*Complex.I) * F ((n-v)/H) := by
    dsimp only [F]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hH.ne']
    ring
  simp_rw [heq]
  rw [integral_const_mul, integral_translate_div_scale F n hH,
    local_mellin_kernel_fourier_formula]
  change _ = (H:ℂ) * _ * ∫ u : ℝ, F u
  ring
end Bounty
end
section
open Finset Classical
namespace Bounty
section Symmetry
variable {S G : Type*} [Fintype G] [dG : DecidableEq G] {Ps : S → Finset ℕ}
  {P Z : G → Type*} [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)]
  [∀ g, DecidableEq (Z g)] {J ell : ℕ}
  (A D C ν : ∀ g, Z g → ℝ) (M : G → ℕ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, Fintype (P g)] in
theorem physical_small_big_ghost_signed_memory_symmetric
    (phase : ∀ s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B),
      CoupledGhostEvent M B s.2 → ℂ)
    (hphase : ∀ (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B))
      (τ : ∀ g, Equiv.Perm (Fin (s.2 g).2.1.val)) (e : CoupledGhostEvent M B s.2),
      phase (s.1, productMemoryReindex s.2 τ) (jointGhostMemoryReindex M B s.2 τ e) = phase s e)
    (F : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ)
    (hF : ∀ s, ProductMemorySymmetric (fun x => F (s, x))) :
    ∀ s, ProductMemorySymmetric (fun x => physicalSmallBigGhostAction A D C ν M B phase F (s, x)) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro s x g τ
  dsimp only
  refine (congrArg (fun y => physicalSmallBigGhostAction A D C ν M B phase F (s, y))
    (product_memory_reindex_at x g τ)).symm.trans ?_
  simp only [physical_small_big_ghost_eq_event_sum]
  let σ := Function.update (fun h => Equiv.refl (Fin (x h).2.1.val)) g τ
  rw [← (jointGhostMemoryReindex M B x σ).sum_comp]
  apply sum_congr rfl
  intro e _
  rw [joint_ghost_reindex_weight]
  rw [hphase (s,x) σ e]
  exact congrArg (fun z : ℂ => (coupledGhostJointEventWeight A D C ν M B x e : ℂ) * phase (s,x) e * z)
    (joint_ghost_reindex_test M B x σ e (fun y => F (s,y)) (hF s))
end Symmetry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigGhostBirthPhase
    {S G : Type*} {Ps : S → Finset ℕ} {P Z : G → Type*} {J ell : ℕ}
    (M : G → ℕ) (B : ℕ)
    (φ : PhysicalBareResidueState Ps J ell → (∀ g, Fin (M g) → P g) →
      (∀ g, FiniteOrderedTuple (Z g)) → ℂ)
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B))
    (e : CoupledGhostEvent M B s.2) : ℂ :=
  φ s.1 (fun g => (s.2 g).1) (fun g => ⟨(e g).1.val, (e g).2.2⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_ghost_birth_phase_reindex
    {S G : Type*} {Ps : S → Finset ℕ} {P Z : G → Type*} {J ell : ℕ}
    (M : G → ℕ) (B : ℕ)
    (φ : PhysicalBareResidueState Ps J ell → (∀ g, Fin (M g) → P g) →
      (∀ g, FiniteOrderedTuple (Z g)) → ℂ)
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B))
    (τ : ∀ g, Equiv.Perm (Fin (s.2 g).2.1.val)) (e : CoupledGhostEvent M B s.2) :
    physicalSmallBigGhostBirthPhase M B φ (s.1, productMemoryReindex s.2 τ)
        (jointGhostMemoryReindex M B s.2 τ e) = physicalSmallBigGhostBirthPhase M B φ s e := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_ghost_birth_memory_symmetric
    {S G : Type*} [Fintype G] [DecidableEq G] {Ps : S → Finset ℕ}
    {P Z : G → Type*} [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)]
    [∀ g, DecidableEq (Z g)] {J ell : ℕ}
    (A D C ν : ∀ g, Z g → ℝ) (M : G → ℕ) (B : ℕ)
    (φ : PhysicalBareResidueState Ps J ell → (∀ g, Fin (M g) → P g) →
      (∀ g, FiniteOrderedTuple (Z g)) → ℂ)
    (F : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ)
    (hF : ∀ s, ProductMemorySymmetric (fun x => F (s, x))) :
    ∀ s, ProductMemorySymmetric (fun x => physicalSmallBigGhostAction A D C ν M B
      (physicalSmallBigGhostBirthPhase M B φ) F (s, x)) :=
  physical_small_big_ghost_signed_memory_symmetric A D C ν M B _
    (physical_small_big_ghost_birth_phase_reindex M B φ) F hF
end Bounty
end
section
open MeasureTheory Set Real
open scoped FourierTransform
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem schwartz_product_star_second (f g : SchwartzMap ℝ ℂ) (u : ℝ) :
    deriv (deriv (fun x => f x*star (g x))) u =
      deriv (deriv f) u*star (g u)+2*deriv f u*star (deriv g u)+
        f u*star (deriv (deriv g) u) := by
  have he : deriv (fun x => f x*star (g x)) =
      fun x => deriv f x*star (g x)+f x*star (deriv g x) := by
    funext x
    exact ((f.hasDerivAt x).mul (g.hasDerivAt x).star).deriv
  rw [he]
  have hf : HasDerivAt (deriv f) (deriv (deriv f) u) u :=
    (SchwartzMap.derivCLM ℂ ℂ f).hasDerivAt u
  have hg : HasDerivAt (deriv g) (deriv (deriv g) u) u :=
    (SchwartzMap.derivCLM ℂ ℂ g).hasDerivAt u
  have hh := ((hf.mul (g.hasDerivAt u).star).add ((f.hasDerivAt u).mul hg.star)).deriv
  change deriv (fun x => deriv f x*star (g x)+f x*star (deriv g x)) u = _ at hh
  rw [hh]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def localMellinAmplitudeProductSchwartz (j : ℕ) (v w : ℝ) : SchwartzMap ℝ ℂ :=
  (show HasCompactSupport (fun u => localMellinAmplitude j v u*star (localMellinAmplitude j w u)) from by
    apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (-3 : ℝ) 3))
    intro u hu
    rw [local_mellin_amplitude_zero j v u hu,zero_mul]).toSchwartzMap
      ((local_mellin_amplitude_contDiff j v).mul
        (Complex.conjCLE.toContinuousLinearMap.contDiff.comp (local_mellin_amplitude_contDiff j w)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_amplitude_product_fourier_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ Integrable (fun s : ℝ => C/(1+s^2)) ∧ ∀ v w s,
      ‖∫ u : ℝ, Complex.exp (((-2*Real.pi*s*u : ℝ) : ℂ)*Complex.I) *
        localMellinAmplitude j v u*star (localMellinAmplitude j w u)‖ ≤ C/(1+s^2) := by
  obtain ⟨C₀,C₁,C₂,hC₀,hC₁,hC₂,hb⟩ := local_mellin_amplitude_uniform_derivatives j
  let F : ℝ × ℝ → SchwartzMap ℝ ℂ := fun p => localMellinAmplitudeProductSchwartz j p.1 p.2
  have hs (p : ℝ × ℝ) (u : ℝ) (hu : u ∉ Icc (-3 : ℝ) 3) : F p u = 0 := by
    change localMellinAmplitude j p.1 u*star (localMellinAmplitude j p.2 u) = 0
    rw [local_mellin_amplitude_zero j p.1 u hu,zero_mul]
  have hs₂ (p : ℝ × ℝ) (u : ℝ) (hu : u ∉ Icc (-3 : ℝ) 3) :
      SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ (F p)) u = 0 := by
    have hsub : tsupport (F p) ⊆ Icc (-3 : ℝ) 3 := by
      apply closure_minimal _ isClosed_Icc
      intro x hx
      by_contra hn
      exact hx (hs p x hn)
    apply image_eq_zero_of_notMem_tsupport
    intro hu'
    exact hu (hsub ((SchwartzMap.tsupport_derivCLM_subset ℂ (F p))
      ((SchwartzMap.tsupport_derivCLM_subset ℂ (SchwartzMap.derivCLM ℂ ℂ (F p))) hu')))
  have h₀ (p : ℝ × ℝ) (u : ℝ) : ‖F p u‖ ≤ C₀^2 := by
    change ‖localMellinAmplitudeSchwartz j p.1 u*star (localMellinAmplitudeSchwartz j p.2 u)‖ ≤ _
    rw [norm_mul,norm_star,pow_two]
    exact mul_le_mul (hb p.1 u).1 (hb p.2 u).1 (norm_nonneg _) hC₀
  have h₂ (p : ℝ × ℝ) (u : ℝ) :
      ‖SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ (F p)) u‖ ≤ 2*C₀*C₂+2*C₁^2 := by
    change ‖deriv (deriv (fun x => localMellinAmplitudeSchwartz j p.1 x*
      star (localMellinAmplitudeSchwartz j p.2 x))) u‖ ≤ _
    rw [schwartz_product_star_second]
    apply le_trans ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
    simp only [norm_mul,norm_star,Complex.norm_ofNat]
    have hv := hb p.1 u
    have hw := hb p.2 u
    calc
      _ ≤ C₂*C₀+2*C₁*C₁+C₀*C₂ := by
        apply add_le_add
        · apply add_le_add
          · exact mul_le_mul hv.2.2 hw.1 (norm_nonneg _) hC₂
          · exact mul_le_mul
              (mul_le_mul_of_nonneg_left hv.2.1 (by norm_num : (0 : ℝ) ≤ 2))
              hw.2.1 (norm_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC₁)
        · exact mul_le_mul hv.1 hw.2.2 (norm_nonneg _) hC₀
      _ = _ := by ring
  obtain ⟨C,hC,hi,hf⟩ := compact_schwartz_fourier_envelope F 3 (C₀^2) (2*C₀*C₂+2*C₁^2)
    (by positivity) (by positivity) hs hs₂ h₀ h₂
  refine ⟨C,hC,hi,?_⟩
  intro v w s
  have he : 𝓕 (F (v,w)) s = ∫ u : ℝ,
      Complex.exp (((-2*Real.pi*s*u : ℝ) : ℂ)*Complex.I)*
        localMellinAmplitude j v u*star (localMellinAmplitude j w u) := by
    rw [SchwartzMap.fourier_coe,Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards [] with u
    simp only [RCLike.inner_apply,starRingEnd_apply,star_trivial,smul_eq_mul]
    change Complex.exp _*(localMellinAmplitude j v u*star (localMellinAmplitude j w u)) = _
    simp only [mul_assoc]
  rw [← he]
  exact hf (v,w) s
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def mellinDecayWeight (j : ℕ) (h t : ℝ) : ℝ :=
  ((1+(h*t)^2)^j)⁻¹
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mellin_decay_weight_pos (j : ℕ) (h t : ℝ) :
    0 < mellinDecayWeight j h t := by
  unfold mellinDecayWeight
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mellin_decay_weight_le_one (j : ℕ) (h t : ℝ) :
    mellinDecayWeight j h t ≤ 1 := by
  unfold mellinDecayWeight
  apply inv_le_one_of_one_le₀
  exact one_le_pow₀ (by nlinarith [sq_nonneg (h*t)])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mellin_decay_weight_bound (j : ℕ) (h t : ℝ) :
    mellinDecayWeight j h t ≤ (2:ℝ)^j * (1+|h*t|)^(-(j:ℝ)) := by
  have hb : 1+|h*t| ≤ 2*(1+(h*t)^2) := by
    nlinarith [sq_nonneg (|h*t|-1), sq_abs (h*t)]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|h*t|) hb j
  rw [mul_pow] at hp
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  unfold mellinDecayWeight
  have hq : 1 / (1+(h*t)^2)^j ≤ (2:ℝ)^j / (1+|h*t|)^j :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa only [one_mul] using hp)
  simpa only [one_div, div_eq_mul_inv, one_mul] using hq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mellin_decay_weight_continuous (j : ℕ) (h : ℝ) :
    Continuous (mellinDecayWeight j h) := by
  unfold mellinDecayWeight
  have hb : Continuous (fun t : ℝ => (1 : ℝ) + (h * t) ^ 2) := by fun_prop
  exact (hb.pow j).inv₀ (fun t => ne_of_gt
    (pow_pos (by nlinarith [sq_nonneg (h * t)] : (0 : ℝ) < 1 + (h * t) ^ 2) j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mellin_decay_weight_integrable {j : ℕ} (hj : 2 ≤ j) {h : ℝ} (hh : 0 < h) :
    Integrable (mellinDecayWeight j h) := by
  have hjR : (1:ℝ) < j := by exact_mod_cast (by omega : 1 < j)
  have hi : Integrable (fun t : ℝ => (1+|t|)^(-(j:ℝ))) := by
    simpa only [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (r := (j:ℝ)) (by simpa using hjR))
  apply ((hi.comp_mul_left' hh.ne').const_mul ((2:ℝ)^j)).mono'
    (mellin_decay_weight_continuous j h).aestronglyMeasurable
  filter_upwards [] with t
  rw [Real.norm_of_nonneg (mellin_decay_weight_pos j h t).le]
  exact mellin_decay_weight_bound j h t
section
variable
  {j : ℕ}
  (hj : 2 ≤ j)
  {h : ℝ}
  (hh : 0 < h)
  {g : ℝ → ℂ}
  (hg : Continuous g)
  {M : ℝ}
  (hgM : ∀ t, ‖g t‖ ≤ M)
include j hj h hh g hg M hgM
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mellin_weighted_bounded_integrable
     :
    Integrable (fun t => (mellinDecayWeight j h t : ℂ) * g t) := by
  apply ((mellin_decay_weight_integrable hj hh).mul_const M).mono'
  · exact ((Complex.continuous_ofReal.comp (mellin_decay_weight_continuous j h)).mul hg).aestronglyMeasurable
  · filter_upwards [] with t
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mellin_decay_weight_pos j h t).le]
    exact mul_le_mul_of_nonneg_left (hgM t) (mellin_decay_weight_pos j h t).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mellin_weighted_bounded_square_integrable
     :
    Integrable (fun t => ‖(mellinDecayWeight j h t : ℂ) * g t‖^2) := by
  apply ((mellin_decay_weight_integrable hj hh).mul_const (M^2)).mono'
  · exact (((Complex.continuous_ofReal.comp (mellin_decay_weight_continuous j h)).mul hg).norm.pow 2).aestronglyMeasurable
  · filter_upwards [] with t
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mellin_decay_weight_pos j h t).le, mul_pow]
    have hw := mellin_decay_weight_le_one j h t
    have hw0 := (mellin_decay_weight_pos j h t).le
    have hwp : (mellinDecayWeight j h t)^2 ≤ mellinDecayWeight j h t := by nlinarith
    exact mul_le_mul hwp (pow_le_pow_left₀ (norm_nonneg _) (hgM t) 2) (sq_nonneg _) hw0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mellin_weighted_square_energy_bound
     :
    (∫ t : ℝ, ‖(mellinDecayWeight j h t : ℂ) * g t‖^2) ≤
      (2:ℝ)^j * ∫ t : ℝ, (1+|h*t|)^(-(j:ℝ)) * ‖g t‖^2 := by
  have hjR : (1:ℝ) < j := by exact_mod_cast (by omega : 1 < j)
  have hi : Integrable (fun t : ℝ => (1+|h*t|)^(-(j:ℝ))) := by
    have hi0 := integrable_one_add_norm (E := ℝ) (μ := volume) (r := (j:ℝ)) (by simpa using hjR)
    simpa only [Real.norm_eq_abs] using hi0.comp_mul_left' hh.ne'
  have hgi : Integrable (fun t => (1+|h*t|)^(-(j:ℝ)) * ‖g t‖^2) := by
    apply (hi.mul_const (M^2)).mono'
    · have hw : Continuous (fun t : ℝ => (1+|h*t|)^(-(j:ℝ))) :=
        (by fun_prop : Continuous (fun t : ℝ => 1+|h*t|)).rpow_const
          (fun t => Or.inl (by positivity))
      exact (hw.mul (hg.norm.pow 2)).aestronglyMeasurable
    · filter_upwards [] with t
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hgM t) 2) (by positivity)
  rw [← integral_const_mul]
  apply integral_mono (mellin_weighted_bounded_square_integrable hj hh hg hgM) (hgi.const_mul _)
  intro t
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mellin_decay_weight_pos j h t).le, mul_pow]
  have hw := mellin_decay_weight_le_one j h t
  have hw0 := (mellin_decay_weight_pos j h t).le
  have hwp : (mellinDecayWeight j h t)^2 ≤ mellinDecayWeight j h t := by nlinarith
  have hb := mul_le_mul_of_nonneg_right (hwp.trans (mellin_decay_weight_bound j h t)) (sq_nonneg ‖g t‖)
  simpa only [mul_assoc] using hb
end
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_finite_divisor_cross_mass (R : ℝ) (hR : 1 ≤ R) :
    ∀ᶠ L : ℝ in atTop, ∀ S : Finset ℕ,
      (∀ u ∈ S, (u : ℝ) ≤ R*exp L) →
      (∑ u ∈ S,
        (u.divisors.card : ℝ) * ((2*u+1).divisors.card : ℝ)) ≤ exp L * L^(16 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((2*R+1)*(2+log (2*R+1))^15 : ℝ)] with L hL hK
  intro S hS
  have hL0 : 0 < L := by linarith
  have hE : 1 ≤ exp L := one_le_exp hL0.le
  let N : ℕ := ⌊(2*R+1)*exp L⌋₊
  have hN0 : 0 < N := Nat.floor_pos.mpr (by nlinarith)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNle : (N : ℝ) ≤ (2*R+1)*exp L := Nat.floor_le (by positivity)
  have hlog : 1+log N ≤ (2+log (2*R+1))*L := by
    have hh := log_le_log hNpos hNle
    rw [log_mul (by linarith : ((2*R+1) : ℝ) ≠ 0) (exp_ne_zero L), log_exp] at hh
    have hlogR : 0 ≤ log (2*R+1) := log_nonneg (by linarith)
    nlinarith
  have hmass := shifted_divisor_cross_mass_le (S) N (by
    intro u hu
    have huhi := hS u hu
    apply Nat.le_floor
    push_cast
    nlinarith)
  calc
    _ ≤ (N : ℝ)*(1+log N)^15 := hmass
    _ ≤ ((2*R+1)*exp L)*((2+log (2*R+1))*L)^15 :=
      mul_le_mul hNle (pow_le_pow_left₀ (by positivity) hlog 15)
        (by positivity) (by positivity)
    _ = ((2*R+1)*(2+log (2*R+1))^15)*exp L*L^15 := by rw [mul_pow]; ring
    _ ≤ L*exp L*L^15 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (exp_pos _).le) (pow_nonneg hL0.le _)
    _ = exp L*L^(16 : ℝ) := by norm_num only [rpow_ofNat]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_finite_test_absolute_bound {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1) (R : ℝ) (hR : 1 ≤ R) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (jStar : ℕ) (S : Finset ℕ) (F : ℕ → ℕ → ℂ),
      (∀ u ∈ S, 0 < u ∧ (u : ℝ) ≤ R*exp L) →
      (∀ u ∈ S, ∀ m ∈ (2*u+1).divisors, ‖F u m‖ ≤ L^A) →
      (∑ u ∈ S, candidateCoefficient c L q r jStar u *
        ∑ m ∈ (2*u+1).divisors, ‖F u m‖) ≤ exp L * L^C := by
  obtain ⟨K, hK, hcoef⟩ := exists_candidate_coefficient_divisor_bound hc hr hq0 hq1
  refine ⟨K+|A|+16, by positivity, ?_⟩
  filter_upwards [hcoef, eventually_candidate_finite_divisor_cross_mass R hR,
    eventually_ge_atTop (1 : ℝ)] with L hcoeff hmass hL
  intro jStar S F hS hF
  have hmassS := hmass S (fun u hu => (hS u hu).2)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hsum : (∑ u ∈ S, candidateCoefficient c L q r jStar u *
      ∑ m ∈ (2*u+1).divisors, ‖F u m‖) ≤
      L^(K+|A|) * ∑ u ∈ S,
        (u.divisors.card : ℝ) * ((2*u+1).divisors.card : ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro u hu
    have hu0 : u ≠ 0 := Nat.ne_of_gt (hS u hu).1
    let P := (candidatePIndices c L).biUnion (candidatePBand (c*L))
    have hdiv : primePoolFreePart P u ∣ u :=
      ⟨primePoolPart P u, by simpa only [Nat.mul_comm] using
        (primePoolPart_mul_primePoolFreePart P u).symm⟩
    have hcard : ((primePoolFreePart P u).divisors.card : ℝ) ≤ (u.divisors.card : ℝ) := by
      exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hu0 hdiv)
    have hcU : candidateCoefficient c L q r jStar u ≤ L^K*(u.divisors.card : ℝ) :=
      (hcoeff jStar u).2.trans (mul_le_mul_of_nonneg_left hcard (rpow_nonneg hL0.le _))
    have hinner : (∑ m ∈ (2*u+1).divisors, ‖F u m‖) ≤
        ((2*u+1).divisors.card : ℝ)*L^|A| := by
      calc
        _ ≤ ∑ _m ∈ (2*u+1).divisors, L^|A| := sum_le_sum (fun m hm =>
          (hF u hu m hm).trans (rpow_le_rpow_of_exponent_le hL (le_abs_self A)))
        _ = _ := by simp
    calc
      _ ≤ (L^K*(u.divisors.card : ℝ))*(((2*u+1).divisors.card : ℝ)*L^|A|) :=
        mul_le_mul hcU hinner (sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
      _ = _ := by rw [rpow_add hL0]; ring
  calc
    _ ≤ L^(K+|A|) * ∑ u ∈ S,
        (u.divisors.card : ℝ) * ((2*u+1).divisors.card : ℝ) := hsum
    _ ≤ L^(K+|A|)*(exp L*L^(16 : ℝ)) :=
      mul_le_mul_of_nonneg_left hmassS (rpow_nonneg hL0.le _)
    _ = exp L*L^(K+|A|+16) := by rw [rpow_add hL0 (K+|A|) 16]; ring
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_divisor_product_reindex (M N : Finset ℕ) (α β : ℕ → ℂ)
    (hα : ∀ m, m ∉ M → α m = 0) (hβ : ∀ n, n ∉ N → β n = 0)
    {z : ℕ} (hz : z ≠ 0) :
    (∑ m ∈ z.divisors, α m*β (z/m)) =
      ∑ m ∈ M, ∑ n ∈ N, if m*n=z then α m*β n else 0 := by
  classical
  have hinner (m : ℕ) : (∑ n ∈ N, if m*n=z then α m*β n else 0) =
      if m ∈ z.divisors then α m*β (z/m) else 0 := by
    by_cases hm : m ∈ z.divisors
    · rw [if_pos hm]
      have hd := (Nat.mem_divisors.mp hm).1
      have hm0 : m ≠ 0 := by intro he; subst m; simp_all
      have hmq : m*(z/m)=z := Nat.mul_div_cancel' hd
      rw [sum_eq_single (z/m)]
      · rw [if_pos hmq]
      · intro n hn hneq
        rw [if_neg]
        intro he
        exact hneq (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm0) (he.trans hmq.symm))
      · intro hn
        rw [hβ _ hn,mul_zero]
        simp only [ite_self]
    · rw [if_neg hm]
      apply sum_eq_zero
      intro n hn
      rw [if_neg]
      intro he
      exact hm (Nat.mem_divisors.mpr ⟨⟨n,he.symm⟩,hz⟩)
  simp_rw [hinner]
  rw [← sum_filter]
  have hset : M.filter (fun m => m ∈ z.divisors) = z.divisors.filter (fun m => m ∈ M) := by
    ext m
    simp only [mem_filter,and_comm]
  rw [hset]
  symm
  apply sum_subset (filter_subset _ _)
  intro m hm hn
  have hmM : m ∉ M := by intro h; exact hn (mem_filter.mpr ⟨hm,h⟩)
  rw [hα m hmM,zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_divisor_typeII_row (e : ℕ) (M N H : Finset ℕ) (α β aH : ℕ → ℂ)
    (hα : ∀ m, m ∉ M → α m = 0) (hβ : ∀ n, n ∉ N → β n = 0) :
    (∑ h ∈ H, aH h*∑ m ∈ (2*e*h+1).divisors, α m*β ((2*e*h+1)/m)) =
      ∑ n ∈ N, β n*typeIIInnerSum M H α aH e n := by
  classical
  have hre (h : ℕ) : (∑ m ∈ (2*e*h+1).divisors, α m*β ((2*e*h+1)/m)) =
      ∑ m ∈ M, ∑ n ∈ N, if m*n=2*e*h+1 then α m*β n else 0 :=
    finite_divisor_product_reindex M N α β hα hβ (by omega)
  simp_rw [hre, mul_sum]
  calc
    _ = ∑ m ∈ M, ∑ h ∈ H, ∑ n ∈ N, aH h*(if m*n=2*e*h+1 then α m*β n else 0) := sum_comm
    _ = ∑ m ∈ M, ∑ n ∈ N, ∑ h ∈ H, aH h*(if m*n=2*e*h+1 then α m*β n else 0) := by
      apply sum_congr rfl
      intro m hm
      exact sum_comm
    _ = ∑ n ∈ N, ∑ m ∈ M, ∑ h ∈ H, aH h*(if m*n=2*e*h+1 then α m*β n else 0) := sum_comm
    _ = _ := by
      simp only [typeIIInnerSum,sum_product,typeIIEquationTerm,mul_sum]
      apply sum_congr rfl
      intro n hn
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro h hh
      split_ifs <;> ring
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_inner_coarse_mask_eq (M H S : Finset ℕ) (α aH : ℕ → ℂ) (e n : ℕ)
    (hcompat : ∀ m ∈ M, ∀ h ∈ H, m*n=2*e*h+1 → e*h ∈ S) :
    typeIIInnerSum M H α (fun h => if e*h ∈ S then aH h else 0) e n =
      typeIIInnerSum M H α aH e n := by
  classical
  unfold typeIIInnerSum typeIIEquationTerm
  apply sum_congr rfl
  intro v hv
  obtain ⟨hm,hh⟩ := mem_product.mp hv
  by_cases heq : v.1*n=2*e*v.2+1
  · simp only [heq,if_true,hcompat v.1 hm v.2 hh heq]
  · rw [if_neg heq,if_neg heq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_equation_coarse_bounds {e h m n : ℕ} {U V R L : ℝ}
    (he : 0 < e) (hh : 0 < h) (hU : 0 ≤ U) (_hV : 0 ≤ V)
    (hm : (m : ℝ) ≤ 2*U) (hn : (n : ℝ) ≤ 2*V)
    (hR : 2*U*V ≤ R*Real.exp L) (heq : m*n=2*e*h+1) :
    e*h ∈ Icc 1 ⌊R*Real.exp L⌋₊ := by
  apply mem_Icc.mpr
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos he hh)),?_⟩
  apply Nat.le_floor
  have hprod := mul_le_mul hm hn (Nat.cast_nonneg n) (show 0 ≤ 2*U by positivity)
  have heqR : (m : ℝ)*n=2*e*h+1 := by exact_mod_cast heq
  push_cast
  nlinarith
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem first_derivative_test (f f' : ℝ → ℝ) (a b k : ℤ)
    {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1/2)
    (hf : ∀ x ∈ Set.Icc (a : ℝ) ((b : ℝ)+1), HasDerivAt f (f' x) x)
    (hband : ∀ x ∈ Set.Icc (a : ℝ) ((b : ℝ)+1),
      (k : ℝ)+δ ≤ f' x ∧ f' x ≤ (k : ℝ)+1-δ)
    (hmono : MonotoneOn f' (Set.Icc (a : ℝ) ((b : ℝ)+1)) ∨
      AntitoneOn f' (Set.Icc (a : ℝ) ((b : ℝ)+1))) :
    ‖∑ n ∈ Icc a b, realUnitPhase (f (n : ℝ))‖ ≤ 2/δ := by
  apply integer_first_derivative_sum_bound (fun n => f (n : ℝ)) a b k hδ hδhalf
  · intro n hn
    have hn' : (n : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) := by
      obtain ⟨hn0,hn1⟩ := mem_Icc.mp hn
      exact ⟨by exact_mod_cast hn0, by exact_mod_cast hn1⟩
    simpa only [Int.cast_add,Int.cast_one] using first_derivative_unit_increment_bounds hf hband hn'
  · have hc {n : ℤ} (hn : n ∈ Set.Icc a b) : (n : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) :=
      ⟨by exact_mod_cast hn.1,by exact_mod_cast hn.2⟩
    rcases hmono with hm | hm
    · left
      intro n hn m hm' hnm
      simpa only [Int.cast_add,Int.cast_one] using
        monotoneOn_unit_increment hf hm (hc hn) (hc hm') (by exact_mod_cast hnm)
    · right
      intro n hn m hm' hnm
      simpa only [Int.cast_add,Int.cast_one] using
        antitoneOn_unit_increment hf hm (hc hn) (hc hm') (by exact_mod_cast hnm)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem positive_logarithmic_second_derivative (c U : ℝ) {a b : ℕ}
    (hc : 0 < c) (hU : 1 ≤ U) (hab : a ≤ b)
    (ha : U ≤ (a : ℝ)) (hb : (b : ℝ) ≤ 2*U) :
    ‖∑ n ∈ Icc a b, realUnitPhase (c*Real.log n)‖ ≤
      36*(Real.sqrt c+U/Real.sqrt c) := by
  have hU0 : 0 < U := by linarith
  have hx (x : ℝ) (h : x ∈ Set.Icc (a : ℝ) (b+1)) : U ≤ x ∧ x ≤ 3*U := by
    constructor <;> linarith [h.1,h.2]
  have hlam : 0 < c/(3*U)^2 := by positivity
  have htest := second_derivative_sum_bound_negative
    (f := fun x => c*Real.log x) (f' := fun x => c/x)
    (f'' := fun x => -(c/x^2)) (lam := c/(3*U)^2) (A := 9) hab hlam (by norm_num)
    (fun x h => by
      have hx0 : x ≠ 0 := ne_of_gt (hU0.trans_le (hx x h).1)
      simpa only [div_eq_mul_inv] using (Real.hasDerivAt_log hx0).const_mul c)
    (fun x h => by
      have hx0 : x ≠ 0 := ne_of_gt (hU0.trans_le (hx x h).1)
      simpa only [zero_mul,mul_one,zero_sub,neg_div,id_eq] using
        (hasDerivAt_const x c).fun_div (hasDerivAt_id x) hx0)
    (fun x h => by
      have hx0 : 0 < x := hU0.trans_le (hx x h).1
      have hlo : U^2 ≤ x^2 := by nlinarith [(hx x h).1]
      have hhi : x^2 ≤ (3*U)^2 := by nlinarith [(hx x h).2]
      have h1 := div_le_div_of_nonneg_left hc.le (sq_pos_of_pos hx0) hhi
      have h2 := div_le_div_of_nonneg_left hc.le (sq_pos_of_pos hU0) hlo
      have heq : c/U^2 = 9*(c/(3*U)^2) := by field_simp; ring
      rw [heq] at h2
      constructor <;> linarith)
  have hs : Real.sqrt (c/(3*U)^2) = Real.sqrt c/(3*U) := by
    rw [Real.sqrt_div hc.le,Real.sqrt_sq (by positivity)]
  rw [hs] at htest
  have hN : (b : ℝ)-a+1 ≤ 2*U := by linarith
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have heq : 6*(9*((b : ℝ)-a+1)*(Real.sqrt c/(3*U))+2/(Real.sqrt c/(3*U))) =
      18*((b : ℝ)-a+1)/U*Real.sqrt c+36*U/Real.sqrt c := by
    field_simp
    ring
  rw [heq] at htest
  have hratio : ((b : ℝ)-a+1)/U ≤ 2 := (div_le_iff₀ hU0).mpr (by linarith)
  have hmain : 18*((b : ℝ)-a+1)/U*Real.sqrt c ≤ 36*Real.sqrt c := by
    have := mul_le_mul_of_nonneg_right hratio hsc.le
    calc
      _ = 18*(((b : ℝ)-a+1)/U*Real.sqrt c) := by ring
      _ ≤ 18*(2*Real.sqrt c) := mul_le_mul_of_nonneg_left this (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ _ := htest
    _ ≤ 36*Real.sqrt c+36*U/Real.sqrt c := add_le_add hmain le_rfl
    _ = _ := by ring
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_exceptional_intervals_moment_bound (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) (P B : ℝ) (b : s → ℂ)
    (hP : 1 ≤ P) (hB : 0 ≤ B)
    (hband : ∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P)
    (hb : ∀ p : s, ‖b p‖ ≤ B) (j N : ℕ)
    (hN : 1 ≤ N) (hPN : (2 * P) ^ j ≤ (N : ℝ))
    (η R : ℝ) (hη : 0 < η) :
    ((primeExceptionalIntervals s b η R).card : ℝ) * (η ^ j) ^ 2 ≤
      3 * (1 + 2 * (1 + Real.log N)) *
        (((2 * (⌈R⌉₊ : ℝ) + 3) + 4 * (N : ℝ) * (1 + Real.log N)) *
          (j.factorial : ℝ) * (2 * B ^ 2 / P) ^ j) := by
  let w : s → ℂ := fun p => b p / (p.val : ℂ)
  let lo : ℝ := -(⌈R⌉₊ : ℝ) - 1
  let hi : ℝ := (⌈R⌉₊ : ℝ) + 2
  let M := (hi - lo) + 4 * (N : ℝ) * (1 + Real.log N)
  let F : ℝ → ℂ := fun t => (primeReciprocalPolynomial s b t) ^ j
  let F' : ℝ → ℂ := fun t => ∑ n ∈ primePolynomialSupport s j,
    (primePolynomialCoefficient s w j n * ((Real.log (n : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (((Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I)
  let Q := M * (j.factorial : ℝ) * (2 * B ^ 2 / P) ^ j
  have hab : lo ≤ hi := by
    dsimp only [lo, hi]
    have : (0 : ℝ) ≤ ⌈R⌉₊ := Nat.cast_nonneg _
    linarith
  have hM : 0 ≤ M := prime_polynomial_mean_square_factor_nonneg N hN lo hi hab
  have hbase : (∑ p : s, ‖w p‖ ^ 2) ≤ 2 * B ^ 2 / P := by
    simpa only [w, norm_div, Complex.norm_natCast, div_pow] using
      prime_dyadic_reciprocal_energy_le s P B b hP hB hband hb
  have hbase0 : 0 ≤ ∑ p : s, ‖w p‖ ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hF : ∀ t, HasDerivAt F (F' t) t := by
    intro t
    exact prime_polynomial_power_hasDerivAt s hs w j t
  have hF' : Continuous F' := by dsimp only [F']; fun_prop
  have he : (∫ t in lo..hi, ‖F t‖ ^ 2) ≤ Q := by
    have he0 := prime_polynomial_power_mean_square s hs w (2 * P)
      (fun p hp => (hband p hp).2) j N hN hPN lo hi hab
    refine he0.trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase0 hbase j)
      (mul_nonneg hM (Nat.cast_nonneg _))
  have hd : (∫ t in lo..hi, ‖F' t‖ ^ 2) ≤ (1 + Real.log N) ^ 2 * Q := by
    have hd0 := prime_polynomial_power_derivative_mean_square s hs w (2 * P)
      (fun p hp => (hband p hp).2) j N hN hPN lo hi hab
    have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase0 hbase j)
      (mul_nonneg (mul_nonneg hM (sq_nonneg (Real.log N))) (Nat.cast_nonneg j.factorial))
    have hd1 : (∫ t in lo..hi, ‖F' t‖ ^ 2) ≤ (Real.log N) ^ 2 * Q :=
      hd0.trans (hmul.trans_eq (by dsimp only [Q]; ring))
    refine hd1.trans (mul_le_mul_of_nonneg_right ?_ hQ)
    nlinarith
  have hout := occupied_unit_intervals_card_energy_le
    (Finset.Icc (-(⌈R⌉₊ : ℤ) - 1) (⌈R⌉₊ : ℤ))
    (primeExceptionalTimes s b η R) F F' hab
    (fun i hi => (prime_exceptional_window_bounds R i hi).1)
    (fun i hi => (prime_exceptional_window_bounds R i hi).2)
    (pow_pos hη j)
    (fun t ht => by
      dsimp only [F]
      rw [norm_pow]
      exact pow_le_pow_left₀ hη.le ht.2.le j)
    hF hF' (by linarith : 0 < 1 + Real.log (N : ℝ)) he hd
  convert hout using 1
  dsimp only [Q, M, hi, lo, primeExceptionalIntervals]
  ring
end Bounty
end
section
open scoped BigOperators
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integer_Icc_sum_as_nat_Icc (g : ℤ → ℂ) (a b : ℤ) (hab : a ≤ b) :
    ∑ n ∈ Icc a b, g n = ∑ n ∈ Icc 0 (b-a).toNat, g (a+(n:ℤ)) := by
  symm
  apply sum_bij (fun (n : ℕ) _ => a+(n:ℤ))
  · intro n hn
    have hn' := mem_Icc.mp hn
    rw [mem_Icc]
    omega
  · intro n hn m hm he
    omega
  · intro z hz
    have hz' := mem_Icc.mp hz
    refine ⟨(z-a).toNat, ?_, ?_⟩
    · rw [mem_Icc]
      omega
    · omega
  · intro n hn
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integer_second_derivative_sum_bound
    {f f' f'' : ℝ → ℝ} {a b : ℤ} {lam A : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (hA : 1 ≤ A)
    (hf : ∀ x ∈ Set.Icc (a:ℝ) ((b:ℝ)+1), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc (a:ℝ) ((b:ℝ)+1), HasDerivAt f' (f'' x) x)
    (hb : ∀ x ∈ Set.Icc (a:ℝ) ((b:ℝ)+1), lam ≤ f'' x ∧ f'' x ≤ A*lam) :
    ‖∑ n ∈ Icc a b, realUnitPhase (f (n:ℝ))‖ ≤
      6*(A*((b:ℝ)-a+1)*Real.sqrt lam+2/Real.sqrt lam) := by
  have hD : ((b-a).toNat:ℝ) = (b:ℝ)-a := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ b-a by omega)
  have hm (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (((b-a).toNat:ℝ)+1)) :
      (a:ℝ)+x ∈ Set.Icc (a:ℝ) ((b:ℝ)+1) := by
    rw [hD] at hx
    constructor <;> linarith [hx.1,hx.2]
  have hbound := second_derivative_sum_bound
    (f := fun x => f ((a:ℝ)+x)) (f' := fun x => f' ((a:ℝ)+x))
    (f'' := fun x => f'' ((a:ℝ)+x)) (a := 0) (b := (b-a).toNat)
    (Nat.zero_le _) hlam hA
    (fun x hx => by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hf _ (hm x (by simpa only [Nat.cast_zero] using hx))).comp x ((hasDerivAt_id x).const_add (a:ℝ)))
    (fun x hx => by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hf' _ (hm x (by simpa only [Nat.cast_zero] using hx))).comp x ((hasDerivAt_id x).const_add (a:ℝ)))
    (fun x hx => hb _ (hm x (by simpa only [Nat.cast_zero] using hx)))
  rw [integer_Icc_sum_as_nat_Icc _ a b hab]
  simpa only [Int.cast_add, Int.cast_natCast, Nat.cast_zero, sub_zero, hD] using hbound
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integer_second_derivative_sum_bound_negative
    {f f' f'' : ℝ → ℝ} {a b : ℤ} {lam A : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (hA : 1 ≤ A)
    (hf : ∀ x ∈ Set.Icc (a:ℝ) ((b:ℝ)+1), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc (a:ℝ) ((b:ℝ)+1), HasDerivAt f' (f'' x) x)
    (hb : ∀ x ∈ Set.Icc (a:ℝ) ((b:ℝ)+1), -A*lam ≤ f'' x ∧ f'' x ≤ -lam) :
    ‖∑ n ∈ Icc a b, realUnitPhase (f (n:ℝ))‖ ≤
      6*(A*((b:ℝ)-a+1)*Real.sqrt lam+2/Real.sqrt lam) := by
  have hD : ((b-a).toNat:ℝ) = (b:ℝ)-a := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ b-a by omega)
  have hm (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (((b-a).toNat:ℝ)+1)) :
      (a:ℝ)+x ∈ Set.Icc (a:ℝ) ((b:ℝ)+1) := by
    rw [hD] at hx
    constructor <;> linarith [hx.1,hx.2]
  have hbound := second_derivative_sum_bound_negative
    (f := fun x => f ((a:ℝ)+x)) (f' := fun x => f' ((a:ℝ)+x))
    (f'' := fun x => f'' ((a:ℝ)+x)) (a := 0) (b := (b-a).toNat)
    (Nat.zero_le _) hlam hA
    (fun x hx => by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hf _ (hm x (by simpa only [Nat.cast_zero] using hx))).comp x ((hasDerivAt_id x).const_add (a:ℝ)))
    (fun x hx => by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hf' _ (hm x (by simpa only [Nat.cast_zero] using hx))).comp x ((hasDerivAt_id x).const_add (a:ℝ)))
    (fun x hx => hb _ (hm x (by simpa only [Nat.cast_zero] using hx)))
  rw [integer_Icc_sum_as_nat_Icc _ a b hab]
  simpa only [Int.cast_add, Int.cast_natCast, Nat.cast_zero, sub_zero, hD] using hbound
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalUnsharedVertex {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) (q : ℝ) (w : ℤ) : ℝ :=
  finiteMarkedVertex (physicalMarkedPrimes L \ physicalSharedPrimes C L)
    (fun p : PhysicalPrime P => (p.2.val : ℤ) ∣ w) q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSharedOverlap {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) (q : ℝ) (w : ℤ) : ℝ :=
  ∏ p ∈ physicalSharedPrimes C L, if (p.2.val : ℤ) ∣ w then q else 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_vertex_removal {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) (hprime : ∀ g p, p ∈ P g → p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h))) (q : ℝ) (w : ℤ) :
    physicalVertexWeight L q ((physicalSharedFactor C L : ℤ) * w) *
        physicalSharedOverlap C L q w = physicalUnsharedVertex C L q w := by
  rw [physical_vertex_weight_as_finite]
  have h := finite_shared_vertex_removal (physicalMarkedPrimes L) (physicalSharedPrimes C L)
    (fun p : PhysicalPrime P => (p.2.val : ℤ) ∣ w)
    (fun p : PhysicalPrime P => (p.2.val : ℤ) ∣ (physicalSharedFactor C L : ℤ) * w)
    q (physical_shared_primes_subset_marked C L)
    (fun p => physical_prime_dvd_shared_mul C L hprime hdis p w)
  unfold physicalSharedOverlap physicalUnsharedVertex
  convert h using 1
  · congr 1
    apply prod_congr rfl
    intro p _
    split_ifs <;> rfl
  · apply congrArg (fun s => finiteMarkedVertex s
      (fun p : PhysicalPrime P => (p.2.val : ℤ) ∣ w) q)
    ext p
    simp only [mem_sdiff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_overlap_eq_one {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) (q : ℝ) (w : ℤ)
    (havoid : ∀ p ∈ physicalSharedPrimes C L, ¬(p.2.val : ℤ) ∣ w) :
    physicalSharedOverlap C L q w = 1 := by
  exact prod_eq_one (fun p hp => if_neg (havoid p hp))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_factor_eq_of_compatible {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    {L R : PhysicalMarkLists P J ell} (hshared : physicalSharedCompatible C L R) :
    physicalSharedFactor C L = physicalSharedFactor C R := by
  apply prod_congr rfl
  intro a _
  rw [hshared a.1 a.2.val (mem_sdiff.mp a.2.property).2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_vertex_pair_removal {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (L R : PhysicalMarkLists P J ell) (hshared : physicalSharedCompatible C L R)
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h))) (q : ℝ) (w z : ℤ) :
    (physicalVertexWeight L q ((physicalSharedFactor C L : ℤ) * w) *
      physicalVertexWeight R q ((physicalSharedFactor C L : ℤ) * z)) *
      (physicalSharedOverlap C L q w * physicalSharedOverlap C L q z) =
        physicalUnsharedVertex C L q w * physicalUnsharedVertex C R q z := by
  have hR : physicalVertexWeight R q ((physicalSharedFactor C L : ℤ) * z) *
      physicalSharedOverlap C L q z = physicalUnsharedVertex C R q z := by
    rw [physical_shared_factor_eq_of_compatible C hshared]
    simpa only [physicalSharedOverlap, physical_shared_primes_eq_of_compatible C hshared] using
      physical_shared_vertex_removal C R hprime hdis q z
  calc
    _ = (physicalVertexWeight L q ((physicalSharedFactor C L : ℤ) * w) *
          physicalSharedOverlap C L q w) *
        (physicalVertexWeight R q ((physicalSharedFactor C L : ℤ) * z) *
          physicalSharedOverlap C L q z) := by ring
    _ = _ := by rw [physical_shared_vertex_removal C L hprime hdis q w, hR]
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_weighted_direct_endpoint_support
    (M H : Finset ℕ) (A B : ℕ → ℂ) (W : ℕ → ℝ) (t : ℝ) {v : ℕ}
    (hv : 0 < v) (hM : ∀ m ∈ M, 0 < m)
    (hW : ∀ m ∈ M, ∀ h : ℕ, 0 < h → W (m*h)=W h)
    (hsupport : ∀ h : ℕ, 0 < h → h ∉ H → (W h:ℂ)*B h=0) :
    typeIIDirectEndpoint M H A B t v * (W v:ℂ) =
      typeIIDirectEndpoint M (Icc 1 v) A B t v * (W v:ℂ) := by
  classical
  rw [typeII_direct_endpoint_eq_divisor_mask M H A B t v hM,
    typeII_direct_endpoint_eq_divisor_mask M (Icc 1 v) A B t v hM, sum_mul, sum_mul]
  apply sum_congr rfl
  intro m hm
  by_cases hd : m ∣ v
  · have hq := reconstructed_factor_mem_Icc hv hd (le_refl v)
    have hqpos : 0 < v/m := (mem_Icc.mp hq).1
    simp only [hd, true_and, hq, if_true]
    by_cases hh : v/m ∈ H
    · simp only [hh, if_true]
    · simp only [hh, if_false, zero_mul]
      have hWv : W v = W (v/m) := by
        calc
          _ = W (m*(v/m)) := congrArg W (Nat.mul_div_cancel' hd).symm
          _ = _ := hW m hm (v/m) hqpos
      have hz := congrArg (fun z : ℂ => conj z) (hsupport (v/m) hqpos hh)
      simp only [map_mul, Complex.conj_ofReal, map_zero] at hz
      rw [hWv]
      linear_combination -(A m * typeIIPhase t m) * hz
  · simp only [hd, false_and, if_false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_weighted_rough_endpoint_support
    (P M H R C : Finset ℕ) (A c : ℕ → ℂ) (W : ℕ → ℝ) (t σ : ℝ) {v : ℕ}
    (hv : 0 < v) (hM : ∀ m ∈ M, 0 < m)
    (hfree : ∀ m ∈ M, Disjoint m.primeFactors P)
    (hW : ∀ m ∈ M, ∀ h : ℕ, 0 < h → W (m*h)=W h)
    (hsupport : ∀ h : ℕ, 0 < h → h ∉ H →
      (W h:ℂ)*typeIIRoughConvolution R C σ c (primePoolFreePart P h)=0) :
    typeIIDirectEndpoint M H A
      (fun h => typeIIRoughConvolution R C σ c (primePoolFreePart P h)) t v * (W v:ℂ) =
      typeIIInvariantEndpoint P M R C A c t σ v * (W v:ℂ) := by
  rw [typeII_weighted_direct_endpoint_support M H A _ W t hv hM hW hsupport,
    typeII_direct_rough_endpoint_eq_invariant_of_complete P M (Icc 1 v) R C A c t σ
      hv hM hfree (fun m _ hd => reconstructed_factor_mem_Icc hv hd (le_refl v))]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_cross_pair_eq_invariant_of_weighted_support
    (P M H R C : Finset ℕ) (A c : ℕ → ℂ) (W : ℕ → ℝ)
    (ρ σ ξ₁ ξ₂ ξ₃ : ℝ) {z w : ℕ} (hz : 0 < z) (hw : 0 < w)
    (hM : ∀ m ∈ M, 0 < m) (hH : ∀ h ∈ H, 0 < h)
    (hfree : ∀ m ∈ M, Disjoint m.primeFactors P)
    (hW : ∀ m ∈ M, ∀ h : ℕ, 0 < h → W (m*h)=W h)
    (hsupport : ∀ h : ℕ, 0 < h → h ∉ H →
      (W h:ℂ)*typeIIRoughConvolution R C σ c (primePoolFreePart P h)=0) :
    typeIICrossPairCoefficient M H A W
      (fun h => typeIIRoughConvolution R C σ c (primePoolFreePart P h)) ρ ξ₁ ξ₂ ξ₃ z w =
      typeIIPhase (ρ+ξ₃) z * typeIIPhase (-ρ) w *
        conj (typeIIInvariantEndpoint P M R C A c (ρ-ξ₂) σ z) *
        typeIIInvariantEndpoint P M R C A c (ξ₁+ρ) σ w * (W z:ℂ) * (W w:ℂ) := by
  rw [typeII_cross_pair_coefficient_factorization M H A W _ ρ ξ₁ ξ₂ ξ₃ z w hM hH
    (fun m hm h hh => hW m hm h (hH h hh))]
  have hz' := typeII_weighted_rough_endpoint_support P M H R C A c W (ρ-ξ₂) σ hz hM hfree hW hsupport
  have hw' := typeII_weighted_rough_endpoint_support P M H R C A c W (ξ₁+ρ) σ hw hM hfree hW hsupport
  have hzc := congrArg (fun x : ℂ => conj x) hz'
  simp only [map_mul, Complex.conj_ofReal] at hzc
  calc
    _ = (typeIIPhase (ρ+ξ₃) z * typeIIPhase (-ρ) w) *
      (conj (typeIIDirectEndpoint M H A
        (fun h => typeIIRoughConvolution R C σ c (primePoolFreePart P h)) (ρ-ξ₂) z) * (W z:ℂ)) *
      (typeIIDirectEndpoint M H A
        (fun h => typeIIRoughConvolution R C σ c (primePoolFreePart P h)) (ξ₁+ρ) w * (W w:ℂ)) := by ring
    _ = _ := by rw [hzc, hw']; ring
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_divisor_pool_mul_free {G : Type*} (P : G → Finset ℕ)
    (g : G) (Q : Finset ℕ) (hP : ∀ p ∈ P g, p.Prime) (hPQ : P g ⊆ Q)
    (a b : ℕ) (hb : b ≠ 0) (hfree : Disjoint b.primeFactors Q) :
    physicalDivisorPool P g ((a * b : ℕ) : ℤ) = physicalDivisorPool P g (a : ℤ) := by
  exact physical_divisor_pool_mul_disjoint P g hP (hfree.symm.mono_left hPQ)
    (Nat.mem_factoredNumbers_of_primeFactors_subset hb (fun _ h => h)) a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_divisor_weight_mul_free {G : Type*} (groups : Finset G)
    (P : G → Finset ℕ) (Q : Finset ℕ) (q : ℝ) (V : G → ℝ) (t : G → ℕ)
    (hP : ∀ g ∈ groups, ∀ p ∈ P g, p.Prime) (hPQ : ∀ g ∈ groups, P g ⊆ Q)
    (a b : ℕ) (hb : b ≠ 0) (hfree : Disjoint b.primeFactors Q) :
    markedDivisorWeight groups P q V t ((a * b : ℕ) : ℤ) =
      markedDivisorWeight groups P q V t (a : ℤ) := by
  unfold markedDivisorWeight
  apply prod_congr rfl
  intro g hg
  simp only [physicalOmega, physical_divisor_pool_mul_free P g Q (hP g hg) (hPQ g hg) a b hb hfree]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem group_marked_average_mul_free {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (Q : Finset ℕ) (t : G → ℕ)
    (hP : ∀ g, ∀ p ∈ P g, p.Prime) (hPQ : ∀ g, P g ⊆ Q)
    (a b : ℕ) (hb : b ≠ 0) (hfree : Disjoint b.primeFactors Q)
    (c : GroupMarkedLists P t → ℂ) :
    groupMarkedAverage P t ((a * b : ℕ) : ℤ) c = groupMarkedAverage P t (a : ℤ) c := by
  apply group_marked_average_congr_divisor_pools
  intro g
  exact physical_divisor_pool_mul_free P g Q (hP g) (hPQ g) a b hb hfree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primePoolPart_mul_pool_free (Q : Finset ℕ) (a b : ℕ)
    (hb : b ≠ 0) (hfree : Disjoint b.primeFactors Q) :
    primePoolPart Q (a * b) = primePoolPart Q a := by
  by_cases ha : a = 0
  · simp only [ha, zero_mul]
  · rw [primePoolPart_mul Q ha hb, primePoolPart_eq_one_of_disjoint hfree.symm
      (Nat.mem_factoredNumbers_of_primeFactors_subset hb (fun _ h => h)), mul_one]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem divisor_card_eq_zeta_square (n : ℕ) :
    n.divisors.card = (ArithmeticFunction.zeta ^ 2) n := by
  rw [pow_two, ArithmeticFunction.zeta_mul_apply]
  calc
    _ = ∑ _d ∈ n.divisors, (1 : ℕ) := by simp only [sum_const, smul_eq_mul, mul_one]
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      exact (ArithmeticFunction.zeta_apply_ne (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem divisor_sum_zeta_norm_le (δ f : ℕ → ℂ) {D B : ℝ}
    (hD : 0 ≤ D) (_hB : 0 ≤ B) (k n : ℕ)
    (hδ : ∀ d, ‖δ d‖ ≤ D)
    (hf : ∀ m, ‖f m‖ ≤ B * ((ArithmeticFunction.zeta ^ k) m : ℝ)) :
    ‖∑ d ∈ n.divisors, δ d * f (n / d)‖ ≤
      D * B * ((ArithmeticFunction.zeta ^ (k + 1)) n : ℝ) := by
  calc
    _ ≤ ∑ d ∈ n.divisors, ‖δ d * f (n / d)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ n.divisors, D * (B * ((ArithmeticFunction.zeta ^ k) (n / d) : ℝ)) := by
      apply sum_le_sum
      intro d _
      rw [norm_mul]
      exact mul_le_mul (hδ d) (hf (n / d)) (norm_nonneg _) hD
    _ = D * B * (∑ d ∈ n.divisors, ((ArithmeticFunction.zeta ^ k) d : ℝ)) := by
      rw [← mul_sum, ← mul_sum, Nat.sum_div_divisors n (fun d => ((ArithmeticFunction.zeta ^ k) d : ℝ))]
      ring
    _ = _ := by rw [pow_succ, ArithmeticFunction.mul_zeta_apply, Nat.cast_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem divisor_pair_convolution_norm_le (β γ : ℕ → ℂ) {B C : ℝ}
    (hB : 0 ≤ B) (_hC : 0 ≤ C) (hβ : ∀ d, ‖β d‖ ≤ B) (hγ : ∀ d, ‖γ d‖ ≤ C)
    (n : ℕ) :
    ‖∑ d ∈ n.divisors, β d * γ (n / d)‖ ≤
      B * C * ((ArithmeticFunction.zeta ^ 2) n : ℝ) := by
  calc
    _ ≤ ∑ d ∈ n.divisors, ‖β d * γ (n / d)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ n.divisors, B * C := by
      apply sum_le_sum
      intro d _
      rw [norm_mul]
      exact mul_le_mul (hβ d) (hγ (n / d)) (norm_nonneg _) hB
    _ = _ := by rw [sum_const, nsmul_eq_mul, divisor_card_eq_zeta_square]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_triple_convolution_zeta_bound (α β γ : ℕ → ℂ) {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ d, ‖α d‖ ≤ A) (hβ : ∀ d, ‖β d‖ ≤ B) (hγ : ∀ d, ‖γ d‖ ≤ C)
    (n : ℕ) :
    ‖endpointTripleConvolution α β γ n‖ ≤
      A * B * C * ((ArithmeticFunction.zeta ^ 3) n : ℝ) := by
  have h := divisor_sum_zeta_norm_le α (fun m => ∑ d ∈ m.divisors, β d * γ (m / d))
    hA (mul_nonneg hB hC) 2 n hα (divisor_pair_convolution_norm_le β γ hB hC hβ hγ)
  simpa only [endpointTripleConvolution, mul_sum, ← mul_assoc] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_four_convolution_zeta_bound (δ α β γ : ℕ → ℂ) {D A B C : ℝ}
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hδ : ∀ d, ‖δ d‖ ≤ D) (hα : ∀ d, ‖α d‖ ≤ A)
    (hβ : ∀ d, ‖β d‖ ≤ B) (hγ : ∀ d, ‖γ d‖ ≤ C) (n : ℕ) :
    ‖endpointFourConvolution δ α β γ n‖ ≤
      D * A * B * C * ((ArithmeticFunction.zeta ^ 4) n : ℝ) := by
  have h := divisor_sum_zeta_norm_le δ (endpointTripleConvolution α β γ)
    hD (mul_nonneg (mul_nonneg hA hB) hC) 3 n hδ
    (endpoint_triple_convolution_zeta_bound α β γ hA hB hC hα hβ hγ)
  simpa only [endpointFourConvolution, ← mul_assoc] using h
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_four_finite_transform (S D A B C : Finset ℕ) (δ α β γ F : ℕ → ℂ)
    (hD : ∀ d ∈ D, 0 < d) (hA : ∀ a ∈ A, 0 < a)
    (hB : ∀ b ∈ B, 0 < b) (hC : ∀ c ∈ C, 0 < c)
    (hδ : ∀ d, d ∉ D → δ d = 0) (hα : ∀ a, a ∉ A → α a = 0)
    (hβ : ∀ b, b ∉ B → β b = 0) (hγ : ∀ c, c ∉ C → γ c = 0)
    (hS : ∀ d ∈ D, ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, d*a*b*c ∈ S) :
    (∑ n ∈ S, endpointFourConvolution δ α β γ n*F n) =
      ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, δ d*α a*β b*γ c*F (d*a*b*c) := by
  classical
  let U := (B ×ˢ C).image (fun bc => bc.1*bc.2)
  let V := (A ×ˢ U).image (fun ar => ar.1*ar.2)
  have hU : ∀ r ∈ U, 0 < r := finite_natural_product_pos B C hB hC
  have hV : ∀ r ∈ V, 0 < r := finite_natural_product_pos A U hA hU
  have hf : ∀ r, r ∉ V → endpointTripleConvolution α β γ r = 0 :=
    endpoint_triple_finite_support A B C α β γ hA hB hC hα hβ hγ
  have hout := finite_divisor_convolution_transform S D V δ
    (endpointTripleConvolution α β γ) F hD hV hδ hf (by
      intro d hd r hr
      obtain ⟨ar,har,rfl⟩ := mem_image.mp hr
      obtain ⟨bc,hbc,hbcEq⟩ := mem_image.mp (mem_product.mp har).2
      rw [← hbcEq]
      simpa only [Nat.mul_assoc] using hS d hd ar.1 (mem_product.mp har).1
        bc.1 (mem_product.mp hbc).1 bc.2 (mem_product.mp hbc).2)
  calc
    _ = ∑ d ∈ D, ∑ r ∈ V, δ d*endpointTripleConvolution α β γ r*F (d*r) := hout
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      have hi := endpoint_triple_finite_transform V A B C α β γ (fun r => F (d*r))
        hA hB hC hα hβ hγ (by
          intro a ha b hb c hc
          apply mem_image.mpr
          refine ⟨(a,b*c),mem_product.mpr ⟨ha,?_⟩,?_⟩
          · exact mem_image.mpr ⟨(b,c),mem_product.mpr ⟨hb,hc⟩,rfl⟩
          · exact (Nat.mul_assoc a b c).symm)
      calc
        _ = δ d*(∑ r ∈ V, endpointTripleConvolution α β γ r*F (d*r)) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro r hr
          ring
        _ = δ d*(∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, α a*β b*γ c*F (d*(a*b*c))) :=
          congrArg (fun z => δ d*z) hi
        _ = _ := by simp only [mul_sum,mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_four_finite_mellin (S D A B C : Finset ℕ) (δ α β γ : ℕ → ℂ)
    (hD : ∀ d ∈ D, 0 < d) (hA : ∀ a ∈ A, 0 < a)
    (hB : ∀ b ∈ B, 0 < b) (hC : ∀ c ∈ C, 0 < c)
    (hδ : ∀ d, d ∉ D → δ d = 0) (hα : ∀ a, a ∉ A → α a = 0)
    (hβ : ∀ b, b ∉ B → β b = 0) (hγ : ∀ c, c ∉ C → γ c = 0)
    (hS : ∀ d ∈ D, ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, d*a*b*c ∈ S) (t : ℝ) :
    (∑ n ∈ S, endpointFourConvolution δ α β γ n*harmonicMellinWeight t n) =
      (∑ d ∈ D, δ d*harmonicMellinWeight t d)*
      (∑ a ∈ A, α a*harmonicMellinWeight t a)*
      (∑ b ∈ B, β b*harmonicMellinWeight t b)*
      (∑ c ∈ C, γ c*harmonicMellinWeight t c) := by
  rw [endpoint_four_finite_transform S D A B C δ α β γ _ hD hA hB hC hδ hα hβ hγ hS]
  exact harmonic_mellin_four_factor_box D A B C hD hA hB hC δ α β γ t
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem divisor_pair_nonzero_factors (α β : ℕ → ℂ) {n : ℕ}
    (hn : (∑ d ∈ n.divisors, α d*β (n/d)) ≠ 0) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ α a ≠ 0 ∧ β b ≠ 0 ∧ a*b = n := by
  obtain ⟨a,ha,hna⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hb : 0 < n/a := Nat.pos_of_ne_zero (by
    intro hz
    have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
    rw [hz,mul_zero] at he
    exact (Nat.ne_zero_of_mem_divisors ha) he.symm)
  refine ⟨a,n/a,Nat.pos_of_mem_divisors ha,hb,?_,?_,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)⟩
  · intro hz
    exact hna (by rw [hz,zero_mul])
  · intro hz
    exact hna (by rw [hz,mul_zero])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_triple_nonzero_factors (α β γ : ℕ → ℂ) {n : ℕ}
    (hn : endpointTripleConvolution α β γ n ≠ 0) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ α a ≠ 0 ∧ β b ≠ 0 ∧ γ c ≠ 0 ∧ a*b*c = n := by
  unfold endpointTripleConvolution at hn
  obtain ⟨a,ha,hna⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨b,hb,hnab⟩ := exists_ne_zero_of_sum_ne_zero hna
  have ha0 := Nat.pos_of_mem_divisors ha
  have hb0 := Nat.pos_of_mem_divisors hb
  have hc0 : 0 < n/a/b := Nat.pos_of_ne_zero (by
    intro hz
    have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb)
    rw [hz,mul_zero] at he
    exact (Nat.ne_zero_of_mem_divisors hb) he.symm)
  have hα : α a ≠ 0 := by intro hz; exact hnab (by rw [hz,zero_mul,zero_mul])
  have hβ : β b ≠ 0 := by intro hz; exact hnab (by rw [hz,mul_zero,zero_mul])
  have hγ : γ (n/a/b) ≠ 0 := by intro hz; exact hnab (by rw [hz,mul_zero])
  refine ⟨a,b,n/a/b,ha0,hb0,hc0,hα,hβ,hγ,?_⟩
  rw [Nat.mul_assoc,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb),
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalCutGroupData (P : Finset ℕ) {J : ℕ} (C : Finset (Fin J)) (ell : ℕ) :=
  {f : (↥(univ \ C) ↪ ↥P) × (Fin (ell+C.card) ↪ ↥P) //
    Disjoint (Set.range f.1) (Set.range f.2)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalCutGroupEquiv (P : Finset ℕ) {J : ℕ}
    (C : Finset (Fin J)) (ell : ℕ) :
    (PhysicalSlots J ell ↪ ↥P) ≃ PhysicalCutGroupData P C ell :=
  (Equiv.embeddingCongr (physicalCutSlotEquiv C).symm (Equiv.refl ↥P)).trans
    Equiv.sumEmbeddingEquivProdEmbeddingDisjoint
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalCutListEquiv {G : Type*} (P : G → Finset ℕ) {J : ℕ}
    (C : G → Finset (Fin J)) (ell : ℕ) :
    PhysicalMarkLists P J ell ≃ (∀ g, PhysicalCutGroupData (P g) (C g) ell) :=
  Equiv.piCongrRight (fun g => physicalCutGroupEquiv (P g) (C g) ell)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_cut_list_unshared {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) (L : PhysicalMarkLists P J ell) (g : G) :
    (physicalCutListEquiv P C ell L g).val.2 = physicalGroupUnsharedEmbedding C L g := by
  apply Function.Embedding.ext
  intro i
  rfl
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_shared_error_inputs {c : ℝ} (hc : 0 < c) (J : ℕ) :
    ∃ v A : ℝ, 0 < v ∧ 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
        ((J * S.card : ℕ) : ℝ) ≤ A * Real.log L ∧
        ∀ (g : S),
          v ≤ ∑ p ∈ candidatePBand (c*L) g.val, 1/(p : ℝ) ∧
          ∀ p ∈ candidatePBand (c*L) g.val,
            p.Prime ∧ Real.exp (L^(1/10 : ℝ)) ≤ (p : ℝ) := by
  obtain ⟨v, V, hv, _, hpool⟩ := exists_candidate_P_pool_bounds hc
  refine ⟨v, (J : ℝ) * (2 / (5 * Real.log 2)), hv, by positivity, ?_⟩
  filter_upwards [hpool] with L hL
  intro S hS
  refine ⟨?_, ?_⟩
  · have hcard : (S.card : ℝ) ≤ (2 / (5 * Real.log 2)) * Real.log L :=
      (Nat.cast_le.mpr (card_le_card hS)).trans hL.2.2.2.1
    simpa only [Nat.cast_mul, mul_assoc] using mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg J)
  · intro g
    obtain ⟨hlo, _, hp⟩ := hL.2.2.2.2.2 g.val (hS g.property)
    exact ⟨hlo, fun p hmem => ⟨(hp p hmem).1, (hp p hmem).2.1.le⟩⟩
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integer_guarded_position_sum {s : ℤ} (hs : s ≠ 0)
    (positions W : Finset ℤ) (F : ℤ → ℂ)
    (hzero : ∀ n ∈ positions, ¬ s ∣ n → F n = 0)
    (hW : ∀ n ∈ positions, s ∣ n → F n ≠ 0 → n / s ∈ W) :
    (∑ n ∈ positions, F n) =
      ∑ w ∈ W, if s * w ∈ positions then F (s * w) else 0 := by
  let A := W.filter (fun w => s * w ∈ positions)
  have hp := integer_scaled_position_sum hs A positions
    (fun w hw => (mem_filter.mp hw).2) (fun w => F (s * w))
  calc
    _ = ∑ n ∈ positions, if s ∣ n ∧ n / s ∈ A then F (s * (n / s)) else 0 := by
      apply sum_congr rfl
      intro n hn
      by_cases hd : s ∣ n
      · rw [Int.mul_ediv_cancel' hd]
        by_cases hf : F n = 0
        · simp only [hf, ite_self]
        · exact (if_pos ⟨hd, mem_filter.mpr ⟨hW n hn hd hf,
            by simpa only [Int.mul_ediv_cancel' hd] using hn⟩⟩).symm
      · rw [if_neg (fun h => hd h.1), hzero n hn hd]
    _ = ∑ w ∈ A, F (s * w) := hp
    _ = _ := by rw [sum_filter]
end Bounty
end
section
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def positiveInvariantEndpoint (P : Finset ℕ)
    (α β γ : ℕ → ℂ) (n : ℤ) : ℂ :=
  if 0 < n then invariantTripleEndpoint P α β γ n.natAbs else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem positive_invariant_endpoint_nonzero (P : Finset ℕ) (α β γ : ℕ → ℂ)
    {n : ℤ} (hn : positiveInvariantEndpoint P α β γ n ≠ 0) : 0 < n := by
  by_contra h
  exact hn (if_neg h)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_shift_natAbs (S : Finset ℤ) (δ : ℤ) (F : ℕ → ℝ)
    (hpos : ∀ n ∈ S, 0 ≤ n + δ) :
    (∑ n ∈ S, F (n + δ).natAbs) =
      ∑ m ∈ S.image (fun n => (n + δ).natAbs), F m := by
  rw [sum_image]
  intro a ha b hb hab
  have he := congrArg (fun m : ℕ => (m : ℤ)) hab
  rw [Int.natAbs_of_nonneg (hpos a ha), Int.natAbs_of_nonneg (hpos b hb)] at he
  exact add_right_cancel he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_natAbs_image_bounds (S : Finset ℤ) (δ : ℤ) (N : ℕ)
    (hpos : ∀ n ∈ S, 0 < n + δ ∧ n + δ ≤ (N : ℤ)) :
    ∀ m ∈ S.image (fun n => (n + δ).natAbs), 0 < m ∧ m ≤ N := by
  intro m hm
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
  have he : ((n + δ).natAbs : ℤ) = n + δ := Int.natAbs_of_nonneg (hpos n hn).1.le
  constructor
  · exact_mod_cast (show (0 : ℤ) < ((n + δ).natAbs : ℤ) by rw [he]; exact (hpos n hn).1)
  · exact_mod_cast (show ((n + δ).natAbs : ℤ) ≤ N by rw [he]; exact (hpos n hn).2)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fourStepVertex (n : ℕ) (i : Fin (4 * n + 2)) : Fin (n + 1) :=
  ⟨(i.val + 1) / 4, by have := i.isLt; omega⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem four_step_vertex_zero (n : ℕ) : fourStepVertex n 0 = 0 := by
  apply Fin.ext
  simp only [fourStepVertex, Fin.val_zero, zero_add, Nat.reduceDiv]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem four_step_vertex_nonedge (n : ℕ) (i : Fin (4 * n + 1)) (hi : i.val % 4 ≠ 2) :
    fourStepVertex n i.castSucc = fourStepVertex n i.succ := by
  apply Fin.ext
  dsimp only [fourStepVertex, Fin.val_castSucc, Fin.val_succ]
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem four_step_vertex_edge_before {n : ℕ} (j : Fin n) :
    fourStepVertex n ⟨4 * j.val + 2, by have := j.isLt; omega⟩ = j.castSucc := by
  apply Fin.ext
  dsimp only [fourStepVertex, Fin.val_castSucc]
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem four_step_vertex_edge_after {n : ℕ} (j : Fin n) :
    fourStepVertex n ⟨4 * j.val + 3, by have := j.isLt; omega⟩ = j.succ := by
  apply Fin.ext
  dsimp only [fourStepVertex, Fin.val_succ]
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem four_step_block_product (n : ℕ) (f : Fin (4 * n + 1) → ℂ) :
    (∏ i, f i) =
      (∏ j : Fin n, ∏ t : Fin 4, f ⟨4 * j.val + t.val, by have := j.isLt; have := t.isLt; omega⟩) *
        f (Fin.last (4 * n)) := by
  rw [Fin.prod_univ_castSucc]
  congr 1
  rw [← Fintype.prod_prod_type (fun jt : Fin n × Fin 4 =>
    f ⟨4 * jt.1.val + jt.2.val, by have := jt.1.isLt; have := jt.2.isLt; omega⟩)]
  symm
  apply prod_bij (fun (jt : Fin n × Fin 4) _ =>
    (⟨4 * jt.1.val + jt.2.val, by have := jt.1.isLt; have := jt.2.isLt; omega⟩ : Fin (4 * n)))
  · intros; exact mem_univ _
  · intro a _ b _ hab
    have hv := congrArg Fin.val hab
    have ha := a.2.isLt
    have hb := b.2.isLt
    apply Prod.ext <;> apply Fin.ext <;> dsimp only at hv ⊢ <;> omega
  · intro i _
    refine ⟨(⟨i.val / 4, by have := i.isLt; omega⟩, ⟨i.val % 4, by omega⟩), mem_univ _, ?_⟩
    apply Fin.ext
    dsimp only
    omega
  · intros; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem four_step_normalized_product (n : ℕ) (c : ℂ) (f : Fin (4 * n + 1) → ℂ)
    (hvisit : ∀ j : Fin (n + 1), f ⟨4 * j.val, by have := j.isLt; omega⟩ = 1)
    (hleft : ∀ j : Fin n, f ⟨4 * j.val + 1, by have := j.isLt; omega⟩ = c)
    (hright : ∀ j : Fin n, f ⟨4 * j.val + 3, by have := j.isLt; omega⟩ = c) :
    (∏ i, f i) = ∏ j : Fin n, c * c * f ⟨4 * j.val + 2, by have := j.isLt; omega⟩ := by
  rw [four_step_block_product]
  have hlast : f (Fin.last (4 * n)) = 1 := hvisit (Fin.last n)
  rw [hlast, mul_one]
  apply prod_congr rfl
  intro j _
  rw [Fin.prod_univ_four]
  change f ⟨4 * j.val + 0, _⟩ * f ⟨4 * j.val + 1, _⟩ *
    f ⟨4 * j.val + 2, _⟩ * f ⟨4 * j.val + 3, _⟩ = _
  have hzero : f ⟨4 * j.val + 0, by have := j.isLt; omega⟩ = 1 := hvisit j.castSucc
  rw [hzero, hleft, hright]
  ring
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_fourier_continuous
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (k : ℤ)
    (bA : (∀ i : A, P i.val.1) → ℂ) (bB : (∀ i : B, P i.val.1) → ℂ) :
    Continuous (physicalAuxFourierMultiplier P V A B hU hAB k bA bB) := by
  unfold physicalAuxFourierMultiplier
  apply continuous_finsetSum
  intro aux _
  exact continuous_const.mul (continuous_fourier_real _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_shift_major_energy
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (k : ℤ)
    (bA : (∀ i : A, P i.val.1) → ℂ) (bB : (∀ i : B, P i.val.1) → ℂ)
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (hA : ∀ a, ‖bA a‖ ≤ 1) (hB : ∀ b, ‖bB b‖ ≤ 1)
    (S T : Finset ℤ) (f g : ℤ → ℂ)
    (M : Set ℝ) (hM : MeasurableSet M) {ε : ℝ} (hε : 0 ≤ ε)
    (hminor : ∀ θ, θ ∉ M →
      ‖physicalAuxFourierMultiplier P V A B hU hAB k bA bB θ‖ ≤ ε) :
    ‖∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
      (physicalAuxMass V (repeatedBigAuxCut A B) aux : ℂ) *
        bA (repeatedBigAuxSplitEquiv P A B hU hAB aux).1 *
        bB (repeatedBigAuxSplitEquiv P A B hU hAB aux).2 *
        ∑ n ∈ S, let δ : ℤ := k * (∏ g, ∏ j : repeatedBigAuxCut A B g, (aux g j).val : ℕ)
          if n+δ ∈ T then conj (f n)*g (n+δ) else 0‖ ≤
      Real.sqrt (ε^2*(∑ n ∈ S, ‖f n‖^2) +
        ∫ x in M ∩ Set.Ioc 0 1, ‖finiteFourierSum S f x‖^2) *
      Real.sqrt (∑ n ∈ T, ‖g n‖^2) := by
  rw [physical_aux_averaged_shift_fourier]
  exact finite_fourier_major_energy S T f g _
    (physical_aux_fourier_continuous P V A B hU hAB k bA bB) M hM hε
    (physical_aux_fourier_norm P V A B hU hAB k bA bB hV hMass hA hB) hminor
end Bounty
end
section
namespace Bounty
section Keys
variable {I K J G : Type*} {P : G → Type*}
  (n : ∀ g, P g → ℕ) {M : G → ℕ}
  (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → G → ℤ) (f : I → K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fullPermutationKeyEventEquiv
    (tag : Option (J ⊕ I))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    FullPermutationMixedEvent n (fun i => S (f i)) B (fun i => A (f i))
      (fun i => Δ (f i)) (fun i => D (f i)) tag x ≃
    FullPermutationMixedEvent n S B A Δ D (tag.map (Sum.map id f)) x :=
  match tag with
  | none => Equiv.refl _
  | some (.inl _) => Equiv.refl _
  | some (.inr _) => Equiv.refl _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_key_target
    (tag : Option (J ⊕ I))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n (fun i => S (f i)) B (fun i => A (f i))
      (fun i => Δ (f i)) (fun i => D (f i)) tag x) :
    fullPermutationMixedEventTarget n S B A Δ D (tag.map (Sum.map id f)) x
        (fullPermutationKeyEventEquiv n S B A Δ D f tag x e) =
      fullPermutationMixedEventTarget n (fun i => S (f i)) B (fun i => A (f i))
        (fun i => Δ (f i)) (fun i => D (f i)) tag x e := by
  cases tag with
  | none => rfl
  | some tag => cases tag <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullPermutationKeyPathEquiv (steps : List (Option (J ⊕ I)))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    FullPermutationMixedPath n (fun i => S (f i)) B (fun i => A (f i))
      (fun i => Δ (f i)) (fun i => D (f i)) steps x ≃
    FullPermutationMixedPath n S B A Δ D (steps.map (Option.map (Sum.map id f))) x :=
  (finiteEventPathEquiv _ _ _ _ id
    (fullPermutationKeyEventEquiv n S B A Δ D f)
    (fun tag x e => (full_permutation_key_target n S B A Δ D f tag x e).symm) steps x).trans
      (finiteEventPathMapEquiv (FullPermutationMixedEvent n S B A Δ D)
        (fullPermutationMixedEventTarget n S B A Δ D) (Option.map (Sum.map id f)) steps x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_key_ledger_phase
    {L : Type*}
    (update : ∀ tag, L → (x : ProductBoundedOrderedState P
      (fun g => UnrestrictedResidueParticle (n g)) M B) → FullPermutationMixedEvent n S B A Δ D tag x → L)
    (phase : ∀ tag, L → (x : ProductBoundedOrderedState P
      (fun g => UnrestrictedResidueParticle (n g)) M B) → FullPermutationMixedEvent n S B A Δ D tag x → ℂ)
    (steps : List (Option (J ⊕ I))) (l : L)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n (fun i => S (f i)) B (fun i => A (f i))
      (fun i => Δ (f i)) (fun i => D (f i)) steps x) :
    deterministicLedgerPhase (FullPermutationMixedEvent n S B A Δ D)
        (fullPermutationMixedEventTarget n S B A Δ D) update phase
        (steps.map (Option.map (Sum.map id f))) l x
        (fullPermutationKeyPathEquiv n S B A Δ D f steps x p) =
      deterministicLedgerPhase
        (FullPermutationMixedEvent n (fun i => S (f i)) B (fun i => A (f i))
          (fun i => Δ (f i)) (fun i => D (f i)))
        (fullPermutationMixedEventTarget n (fun i => S (f i)) B (fun i => A (f i))
          (fun i => Δ (f i)) (fun i => D (f i)))
        (fun tag l x e => update (tag.map (Sum.map id f)) l x
          (fullPermutationKeyEventEquiv n S B A Δ D f tag x e))
        (fun tag l x e => phase (tag.map (Sum.map id f)) l x
          (fullPermutationKeyEventEquiv n S B A Δ D f tag x e)) steps l x p := by
  unfold fullPermutationKeyPathEquiv
  erw [Equiv.trans_apply]
  rw [← deterministic_ledger_phase_map]
  exact deterministic_ledger_phase_equiv _ _ _ _ id _ _ _ _ (by intros; rfl)
    _ _ (by intros; rfl) steps l x p
end Keys
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_fourier_minor_bound
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (k : ℤ)
    (bA : (∀ i : A, P i.val.1) → ℂ) (bB : (∀ i : B, P i.val.1) → ℂ)
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (hA : ∀ a, ‖bA a‖ ≤ 1) (hB : ∀ b, ‖bB b‖ ≤ 1)
    (U W : ℕ) (hUpos : 0 < U) (hWpos : 0 < W)
    (hArange : ∀ a, bA a ≠ 0 → U ≤ ∏ i : A, (a i).val ∧ (∏ i : A, (a i).val) < 2*U)
    (hBrange : ∀ b, bB b ≠ 0 → W ≤ ∏ i : B, (b i).val ∧ (∏ i : B, (b i).val) < 2*W)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hAtomA : ∀ m : ℕ,
      (∑ a ∈ univ.filter (fun a : (∀ i : A, P i.val.1) => (∏ i : A, (a i).val) = m),
        finiteProductWeight (fun i : A => physicalLabelLaw V i.val.1) a) ≤ C/(m : ℝ))
    (hAtomB : ∀ m : ℕ,
      (∑ b ∈ univ.filter (fun b : (∀ i : B, P i.val.1) => (∏ i : B, (b i).val) = m),
        finiteProductWeight (fun i : B => physicalLabelLaw V i.val.1) b) ≤ D/(m : ℝ))
    (L κ t q Rsave : ℝ) (hL : 512 ≤ L) (ht : 0 ≤ t) (hq : 0 ≤ q)
    (hparam : 2*κ+t+2*Rsave+3 ≤ q) (hCb : C ≤ L^κ) (hDb : D ≤ L^κ)
    (hUlarge : L^q ≤ (U : ℝ)) (hWlarge : L^q ≤ (W : ℝ))
    (hlog : Real.log ((U : ℝ)*W) ≤ L^t) :
    ∀ θ, θ ∉ productMajorArcSet k L q U W →
      ‖physicalAuxFourierMultiplier P V A B hU hAB k bA bB θ‖ ≤ L^(-Rsave) := by
  intro θ hminor
  exact product_minor_arc_norm_bound hL hC hD ht hq hparam hCb hDb
    hUlarge hWlarge hlog k θ _
    (fun _u _r _β hr hcop hβ heq =>
      physical_aux_fourier_dyadic_bound P V A B hU hAB k bA bB hV hMass hA hB
        U W hUpos hWpos hArange hBrange hC hD hAtomA hAtomB θ hr hcop hβ heq)
    hminor
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_interval_mean_square (S : Finset ℕ) (a : ℕ → ℂ)
    (N : ℕ) (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N) (T : ℝ) (hT : 0 ≤ T) :
    (∫ t in Set.Icc (-T) T, ‖localMellinPolynomial S a t‖^2) ≤
      (2*T+4*(N:ℝ)*(1+Real.log N))*(∑ n ∈ S, ‖a n‖^2) := by
  have hm := dirichlet_polynomial_mean_square S a N (-T) T (by linarith) hS
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc] at hm
  rw [show T - -T = 2*T by ring] at hm
  simpa only [localMellinPolynomial, mul_comm] using hm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_rapid_tail (S : Finset ℕ) (a : ℕ → ℂ)
    (N : ℕ) (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N) {L h : ℝ}
    (hL : 1 ≤ L) (hh : 0 < h) (M : ℕ) :
    (∫ t in {t : ℝ | L/h < |t|},
      (1+|h*t|)^(-((M+2:ℕ):ℝ))*‖localMellinPolynomial S a t‖^2) ≤
      (8*(L/h)+8*(N:ℝ)*(1+Real.log N))*(∑ n ∈ S, ‖a n‖^2)*L^(-(M:ℝ)) := by
  have hE : 0 ≤ ∑ n ∈ S, ‖a n‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hb := weighted_mean_tail_bound (fun t => ‖localMellinPolynomial S a t‖^2)
    ((local_mellin_polynomial_continuous S a).norm.pow 2) (fun _ => sq_nonneg _)
    hL hh (A := 2*(∑ n ∈ S, ‖a n‖^2))
    (B := 4*(N:ℝ)*(1+Real.log N)*(∑ n ∈ S, ‖a n‖^2))
    (by positivity) M
    (local_mellin_weighted_energy_integrable S a hh (by exact_mod_cast (by omega : 1 < M+2)))
    (fun T hT => by
      have hm := local_mellin_interval_mean_square S a N hS T hT.le
      nlinarith)
  convert hb using 1
  ring
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mellin_decay_weight_scale_le (j : ℕ) {h q : ℝ}
    (hh : 0 ≤ h) (hq : 0 ≤ q) (hscale : h ≤ 32*q) (t : ℝ) :
    (1+|q*t|)^(-(j:ℝ)) ≤ (32:ℝ)^j * (1+|h*t|)^(-(j:ℝ)) := by
  have hx : 0 < 1+|q*t| := by positivity
  have hy : 0 < 1+|h*t| := by positivity
  have hxy : 1+|h*t| ≤ 32*(1+|q*t|) := by
    rw [abs_mul,abs_of_nonneg hh,abs_mul,abs_of_nonneg hq]
    nlinarith [mul_le_mul_of_nonneg_right hscale (abs_nonneg t)]
  rw [Real.rpow_neg hx.le, Real.rpow_natCast, Real.rpow_neg hy.le, Real.rpow_natCast]
  have hp : 1/(1+|q*t|)^j ≤ (32:ℝ)^j/(1+|h*t|)^j := by
    apply (div_le_div_iff₀ (pow_pos hx j) (pow_pos hy j)).mpr
    simpa only [one_mul,mul_pow] using pow_le_pow_left₀ hy.le hxy j
  simpa only [div_eq_mul_inv,one_mul] using hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_energy_scale_le {j : ℕ} (hj : 2 ≤ j)
    (S : Finset ℕ) (a : ℕ → ℂ) {Y Z H : ℝ}
    (hY : 0 < Y) (hZ : 0 < Z) (hH : 0 < H) (hZY : Z ≤ 32*Y) :
    (∫ t : ℝ, (1+|(H/Z)*t|)^(-(j:ℝ))*‖localMellinPolynomial S a t‖^2) ≤
      (32:ℝ)^j * ∫ t : ℝ, (1+|(H/Y)*t|)^(-(j:ℝ))*‖localMellinPolynomial S a t‖^2 := by
  have hjR : 1 < (j:ℝ) := by exact_mod_cast (show 1 < j by omega)
  have hi := local_mellin_weighted_energy_integrable S a (div_pos hH hZ) hjR
  have hi' := local_mellin_weighted_energy_integrable S a (div_pos hH hY) hjR
  have hscale : H/Y ≤ 32*(H/Z) := by
    calc
      H/Y ≤ H/(Z/32) := div_le_div_of_nonneg_left hH.le (by positivity) (by linarith)
      _ = 32*(H/Z) := by ring
  calc
    _ ≤ ∫ t : ℝ, (32:ℝ)^j * ((1+|(H/Y)*t|)^(-(j:ℝ))*‖localMellinPolynomial S a t‖^2) := by
      apply integral_mono hi (hi'.const_mul _)
      intro t
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (mellin_decay_weight_scale_le j (div_nonneg hH.le hY.le) (div_nonneg hH.le hZ.le) hscale t)
        (sq_nonneg ‖localMellinPolynomial S a t‖)
    _ = _ := integral_const_mul _ _
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_major_energy_of_rational_local
    (S : Finset ℤ) (f : ℤ → ℂ) {k : ℤ} {L q K U V Y A : ℝ}
    (hk : k ≠ 0) (hL : 5 ≤ L) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (hkB : (k.natAbs : ℝ) ≤ L^K) (hU : 0 < U) (hV : 0 < V)
    (hY : 0 ≤ Y) (hscale : L^q ≤ U*V)
    (hlocal : ∀ (r : ℕ), 0 < r → (r : ℝ) ≤ L^(K+q) → ∀ a : ℤ,
      (∫ x in Set.Icc
        ((a : ℝ)/r-1/(|(k : ℝ)| *(U*V)/L^q))
        ((a : ℝ)/r+1/(|(k : ℝ)| *(U*V)/L^q)),
        ‖finiteFourierSum S f x‖^2) ≤ Y*L^(-(A+2*q+K+1))) :
    (∫ x in productMajorArcSet k L q U V ∩ Set.Ioc 0 1,
      ‖finiteFourierSum S f x‖^2) ≤ Y*L^(-A) := by
  have hLp : 0 < L := by linarith
  have hwidth : 1/(|(k : ℝ)| *(U*V)/L^q) = L^q/(|(k : ℝ)| *(U*V)) := by
    rw [one_div_div]
  have hsum := product_major_energy_uniform_bound S f hk hU hV hscale
    (E := Y*L^(-(A+2*q+K+1))) ?_
  · calc
      _ ≤ (⌊L^q⌋₊ : ℝ)*(2*((⌊L^q⌋₊*(k.natAbs+1) : ℕ) : ℝ)+1)*
          (Y*L^(-(A+2*q+K+1))) := hsum
      _ ≤ L^(2*q+K+1)*(Y*L^(-(A+2*q+K+1))) :=
        mul_le_mul_of_nonneg_right (rational_major_arc_polynomial_count hL hq hK hkB)
          (mul_nonneg hY (Real.rpow_nonneg hLp.le _))
      _ = Y*L^(-A) := by
        rw [mul_left_comm, ← Real.rpow_add hLp]
        congr 1
        congr 1
        ring
  · intro r hr u _
    obtain ⟨hdr, hden⟩ := rational_major_arc_denominator hLp hk hkB hr
    have he := hlocal (k.natAbs*r) hdr hden (-(k.sign*u))
    rw [hwidth, ← product_major_center_positive_denominator hk u (mem_Icc.mp hr).1] at he
    exact he
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_mellin_test_split
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B)
    (f : (∀ i : A, P i.val.1) → ℂ) (g : (∀ i : B, P i.val.1) → ℂ)
    (hposA : ∀ x : (∀ i : A, P i.val.1), 0 < ∏ i, (x i).val)
    (hposB : ∀ y : (∀ i : B, P i.val.1), 0 < ∏ i, (y i).val)
    (ζ : ℝ) (aux : PhysicalAuxLabels P (repeatedBigAuxCut A B)) :
    (f (repeatedBigAuxSplitEquiv P A B hU hAB aux).1 *
      physicalPhase ζ (∏ i, ((repeatedBigAuxSplitEquiv P A B hU hAB aux).1 i).val)) *
    (g (repeatedBigAuxSplitEquiv P A B hU hAB aux).2 *
      physicalPhase ζ (∏ i, ((repeatedBigAuxSplitEquiv P A B hU hAB aux).2 i).val)) =
    (f (repeatedBigAuxSplitEquiv P A B hU hAB aux).1 *
      g (repeatedBigAuxSplitEquiv P A B hU hAB aux).2) *
      physicalPhase ζ (physicalFreeFactor (repeatedBigAuxCut A B) aux) := by
  have he := repeatedBigAuxSplitEquiv_symm_label_prod P A B hU hAB
    (repeatedBigAuxSplitEquiv P A B hU hAB aux).1
    (repeatedBigAuxSplitEquiv P A B hU hAB aux).2
  simp only [Prod.mk.eta, Equiv.symm_apply_apply] at he
  change physicalFreeFactor (repeatedBigAuxCut A B) aux = _ at he
  rw [he, physical_phase_mul ζ (hposA _) (hposB _)]
  ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_retained_pair_cell_decay
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (PA : I → Finset ℕ) (VA : I → ℝ) (PB : J → Finset ℕ) (VB : J → ℝ)
    {Q : ℕ} {L B C R D Y : ℝ} (hL : 3 ≤ L) (hB : 0 ≤ B)
    (hQ : (Q : ℝ) ≤ L^R) (hY : 0 ≤ Y)
    (hPA : ∀ x : (∀ i, PA i),
      0 ≤ Real.log (∏ i, (x i).val : ℕ) ∧ Real.log (∏ i, (x i).val : ℕ) ≤ L)
    (hPB : ∀ x : (∀ i, PB i),
      0 ≤ Real.log (∏ i, (x i).val : ℕ) ∧ Real.log (∏ i, (x i).val : ℕ) ≤ L)
    (F : ℤ → BoundedPrimitiveCharacter Q → ℤ → BoundedPrimitiveCharacter Q → ℂ)
    (hF : ∀ d ∈ primeProductRetainedCells PA VA (L^(-B)) (L^(-C)), ∀ χ,
      ∀ e ∈ primeProductRetainedCells PB VB (L^(-B)) (L^(-C)), ∀ ψ,
        ‖F d χ e ψ‖ ≤ Y * L^(-(D+2*(B+C+2*R+2)))) :
    let a := fun d => ((1 / finiteCellMass (finiteProductWeight
      (physicalLabelLaw (P := PA) VA))
      (fun x => upperLogCell (L^(-B)) (Real.log (∏ i, (x i).val : ℕ))) d : ℝ) : ℂ)
    let b := fun e => ((1 / finiteCellMass (finiteProductWeight
      (physicalLabelLaw (P := PB) VB))
      (fun x => upperLogCell (L^(-B)) (Real.log (∏ i, (x i).val : ℕ))) e : ℝ) : ℂ)
    ‖∑ d ∈ primeProductRetainedCells PA VA (L^(-B)) (L^(-C)),
      ∑ χ : BoundedPrimitiveCharacter Q,
        ∑ e ∈ primeProductRetainedCells PB VB (L^(-B)) (L^(-C)),
          ∑ ψ : BoundedPrimitiveCharacter Q, a d * b e * F d χ e ψ‖ ≤ Y * L^(-D) := by
  dsimp only
  have hL0 : 0 < L := by linarith
  have ha := prime_retained_cell_polynomial_cost (C := C) PA VA hL hB hQ hPA
  have hb := prime_retained_cell_polynomial_cost (C := C) PB VB hL hB hQ hPB
  refine (finite_two_cell_expansion_norm _ _ _ _ F
    (Real.rpow_pos_of_pos hL0 _).le
    (mul_nonneg hY (Real.rpow_pos_of_pos hL0 _).le) ha hb hF).trans_eq ?_
  calc
    _ = Y * ((L^(B+C+2*R+2) * L^(B+C+2*R+2)) *
      L^(-(D+2*(B+C+2*R+2)))) := by ring
    _ = _ := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      congr 2
      ring
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_character_cancellation
    (hZ : PrimitiveZeroFreeHalfPlane) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ), 0 ≤ q →
      ∀ (r jStar : ℕ) (hr : 0 < r), 0 < jStar →
      ∀ (f : ℕ), 0 < f → (f : ℝ) ≤ Real.exp L →
      ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
      ∀ (m : ℕ), m ≠ 0 → (m : ℝ) ≤ Real.exp L →
        ‖∑ u ∈ (arithmeticProductWindow 1 (Real.exp L)).filter (fun u => u.Coprime m),
          (candidateCoefficient c L q r jStar u : ℂ) * χ (u : ZMod f)‖ ≤
          (16*Real.exp L) * L^(-B) * candidateOneMarkedHarmonicMass c L q *
            candidateQRestHarmonicMass c L r jStar hr := by
  filter_upwards [eventually_candidate_character_coprime_convolution hc,
    eventually_candidate_Q_character_cancellation hZ hc B,
    eventually_ge_atTop (0 : ℝ)] with L hconv hQ hL
  intro q hq r jStar hr hj f hf hfL χ hχ m hm hmL
  let R : ℝ := candidateQRestHarmonicMass c L r jStar hr
  let C : ℝ := (16*Real.exp L) * L^(-B) * R
  have hR : 0 ≤ R := candidate_Q_rest_harmonic_nonneg c L r jStar hr
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have htest := hconv q r jStar f m χ (fun _ => 1)
  simp only [mul_one] at htest
  rw [htest]
  calc
    _ ≤ ∑ a ∈ (candidateSmallPSet c L (16*Real.exp L + 1)).filter (fun a => a.Coprime m),
        ‖(candidatePWeight c L q a : ℂ) * χ (a : ZMod f) *
          ∑ n ∈ (arithmeticProductWindow a (Real.exp L)).filter (fun n => n.Coprime m),
            (candidateQWeight c L r jStar n : ℂ) * χ (n : ZMod f)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ (candidateSmallPSet c L (16*Real.exp L + 1)).filter (fun a => a.Coprime m),
        (candidatePWeight c L q a / (a : ℝ)) * C := by
      apply sum_le_sum
      intro a ha
      have hWa := candidate_P_weight_nonneg c L hq a
      have ha0 : a ≠ 0 := candidate_small_P_set_nonzero (mem_filter.mp ha).1
      have hi := hQ f hf hfL χ hχ m hm hmL r jStar hr hj a ha0
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hWa]
      calc
        _ ≤ candidatePWeight c L q a *
            ‖∑ n ∈ (arithmeticProductWindow a (Real.exp L)).filter (fun n => n.Coprime m),
              (candidateQWeight c L r jStar n : ℂ) * χ (n : ZMod f)‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_of_le_one_right hWa (χ.norm_le_one _)
        _ ≤ candidatePWeight c L q a *
            (((16*Real.exp L)/(a : ℝ)) * L^(-B) * R) :=
          mul_le_mul_of_nonneg_left hi hWa
        _ = _ := by dsimp only [C]; ring
    _ ≤ ∑ a ∈ candidateSmallPSet c L (16*Real.exp L + 1),
        (candidatePWeight c L q a / (a : ℝ)) * C := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro a _ _
      exact mul_nonneg (div_nonneg (candidate_P_weight_nonneg c L hq a) (Nat.cast_nonneg a)) hC
    _ = (∑ a ∈ candidateSmallPSet c L (16*Real.exp L + 1),
        candidatePWeight c L q a / (a : ℝ)) * C := (sum_mul _ _ _).symm
    _ ≤ candidateOneMarkedHarmonicMass c L q * C := by
      apply mul_le_mul_of_nonneg_right _ hC
      exact candidate_full_P_harmonic_sum_le_total (mul_nonneg hc.le hL) hq
    _ = _ := by dsimp only [C, R]; ring
end Bounty
end
section
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (hV : ∀ g, V g ≠ 0)
end Physical
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {J K G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : K → ∀ g, Finset (Fin (M g)))
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → G → ℤ)
  {b B : ℕ} (h : b ≤ B)
  (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
  (steps : List (Option (J ⊕ K)))
  (phase : ∀ s, FullPermutationMixedPath n S B A Δ D steps s → ℂ)
  (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → ℂ)
end
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_Q_prime_exponential_cancellation
    (hZ : PrimitiveZeroFreeHalfPlane) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (f : ℕ), 0 < f → (f : ℝ) ≤ Real.exp L →
      ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
      ∀ (m : ℕ), m ≠ 0 → (m : ℝ) ≤ Real.exp L →
      ∀ (a R : ℕ), a ≠ 0 → R ≠ 0 →
        ‖∑ p ∈ ((candidateQBand (c*L) 0).filter
          (fun p => p*R ∈ arithmeticProductWindow a (Real.exp L))).filter
            (fun p => p.Coprime m), χ (p : ZMod f)‖ ≤
          ((16*Real.exp L) / ((a*R : ℕ) : ℝ)) * Real.exp (-(c/64)*L) := by
  filter_upwards [eventually_prime_band_coprime_relative_exponential_bound hZ hc] with L hL
  intro f hf hfL χ hχ m hm hmL a R ha hR
  rw [candidate_Q_zero_product_window_eq c L ha]
  exact hL f hf hfL χ hχ (Real.exp ((6/5 : ℝ)*(c*L))) ((a*R : ℕ) : ℝ)
    (Real.exp L) (16*Real.exp L) (Real.exp_pos _).le
    (Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hR)))
    (Real.exp_pos L).le (by positivity) m hm hmL
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_Q_character_exponential_cancellation
    (hZ : PrimitiveZeroFreeHalfPlane) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (f : ℕ), 0 < f → (f : ℝ) ≤ Real.exp L →
      ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
      ∀ (m : ℕ), m ≠ 0 → (m : ℝ) ≤ Real.exp L →
      ∀ (r jStar : ℕ) (hr : 0 < r), 0 < jStar →
      ∀ a : ℕ, a ≠ 0 →
        ‖∑ n ∈ (arithmeticProductWindow a (Real.exp L)).filter (fun n => n.Coprime m),
          (candidateQWeight c L r jStar n : ℂ) * χ (n : ZMod f)‖ ≤
          ((16*Real.exp L) / (a : ℝ)) * Real.exp (-(c/64)*L) * candidateQRestHarmonicMass c L r jStar hr := by
  filter_upwards [eventually_candidate_Q_prime_exponential_cancellation hZ hc] with L hL
  intro f hf hfL χ hχ m hm hmL r jStar hr hj a ha
  apply candidate_Q_character_bound_of_prime_bound c L r jStar hr hj
    (arithmeticProductWindow a (Real.exp L)) χ m ((16*Real.exp L)/(a : ℝ)) (Real.exp (-(c/64)*L))
    (by positivity) (Real.exp_nonneg _)
  intro y
  have hb := hL f hf hfL χ hχ m hm hmL a
    (orderedSlotProduct (candidateQRestChoices c L r jStar hr) y) ha
    (candidate_Q_rest_product_nonzero c L r jStar hr y)
  simpa only [Nat.cast_mul, div_mul_eq_div_div] using hb
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_center_scale_bounds {c : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1) :
    (11/5 : ℝ) * c ≤ 1 ∧ c ≤ 5/11 ∧ 0 < c/2 ∧ c/2 < 1 := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hprod := mul_le_mul_of_nonneg_right hr1 hc.le
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · positivity
  · nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_prime_remainder_real_geometry {c L p n : ℝ}
    (hc : 0 < c) (hscale : (11/5 : ℝ) * c ≤ 1) (hL : 0 ≤ L)
    (hn : 0 ≤ n) (hpLo : Real.exp (c*L) < p)
    (hpHi : p ≤ Real.exp ((6/5 : ℝ)*(c*L)))
    (hprodLo : Real.exp L < p*n) (hprodHi : p*n ≤ 16*Real.exp L) :
    Real.exp (c*L) < n ∧ n ≤ 16*Real.exp ((1-c)*L) ∧
      p ≤ Real.exp ((1-c)*L) ∧ p ≤ 16*Real.exp L ∧ n ≤ 16*Real.exp L := by
  have hp0 : 0 ≤ p := (Real.exp_pos _).le.trans hpLo.le
  have hbalance : Real.exp ((6/5 : ℝ)*(c*L)) * Real.exp (c*L) ≤ Real.exp L := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hscale hL
    nlinarith
  have hnLo : Real.exp (c*L) < n := by
    by_contra! hbad
    have h := mul_le_mul hpHi hbad hn (Real.exp_pos _).le
    exact (not_le_of_gt hprodLo) (h.trans hbalance)
  have hexp : Real.exp (c*L) * Real.exp ((1-c)*L) = Real.exp L := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hnHi : n ≤ 16*Real.exp ((1-c)*L) := by
    apply (mul_le_mul_iff_right₀ (Real.exp_pos (c*L))).mp
    calc
      Real.exp (c*L)*n ≤ p*n := mul_le_mul_of_nonneg_right hpLo.le hn
      _ ≤ 16*Real.exp L := hprodHi
      _ = Real.exp (c*L)*(16*Real.exp ((1-c)*L)) := by rw [mul_left_comm, hexp]
  have hpHi' : p ≤ Real.exp ((1-c)*L) := by
    apply hpHi.trans
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hscale hL
    nlinarith
  have heL : Real.exp ((1-c)*L) ≤ Real.exp L := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hc.le hL]
  refine ⟨hnLo, hnHi, hpHi', ?_, ?_⟩
  · exact (hpHi'.trans heL).trans (by nlinarith [Real.exp_pos L])
  · exact hnHi.trans (mul_le_mul_of_nonneg_left heL (by norm_num))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_zero_prime_remainder_geometry {c L : ℝ} {r p n : ℕ}
    (hc : 0 < c) (hr : 0 < r)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1) (hL : 0 ≤ L)
    (hp : p ∈ candidateQBand (c*L) 0)
    (hprod : p*n ∈ arithmeticProductWindow 1 (Real.exp L)) :
    Real.exp (c*L) < (p : ℝ) ∧ Real.exp (c*L) < (n : ℝ) ∧
      (n : ℝ) ≤ 16*Real.exp ((1-c)*L) ∧
      (p : ℝ) ≤ Real.exp ((1-c)*L) ∧
      (p : ℝ) ≤ 16*Real.exp L ∧ (n : ℝ) ≤ 16*Real.exp L ∧
      (p : ℝ)*(n : ℝ) ≤ 16*Real.exp L := by
  have hpBand : p ∈ primeBand (Real.exp (c*L)) (Real.exp ((6/5 : ℝ)*(c*L))) := by
    simpa only [candidateQBand, dyadicPrimeBand, pow_zero, div_one, one_mul] using hp
  obtain ⟨_, hpLo, hpHi⟩ := (mem_primeBand_iff (Real.exp_pos _).le (Real.exp_pos _).le p).mp hpBand
  have hw := (mem_arithmeticProductWindow_iff (by norm_num : (1 : ℕ) ≠ 0) (Real.exp L)).mp hprod
  simp only [one_mul, Nat.cast_mul] at hw
  have hg := candidate_prime_remainder_real_geometry hc
    (candidate_center_scale_bounds hc hr hcenter).1 hL (Nat.cast_nonneg n) hpLo hpHi hw.1 hw.2
  exact ⟨hpLo, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2, hw.2⟩
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (hV : ∀ g, V g ≠ 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalObservedMarkRow : Option (I ⊕ K) →
    (PhysicalMarkObservation P ell C → PhysicalBoundedMarkState P J ell B → ℂ) → PhysicalBoundedMarkState P J ell B → ℂ
  | none, F, s =>
      ∑ σ : PhysicalPermutations (Fin N) J ell,
        ((Fintype.card (PhysicalPermutations (Fin N) J ell) : ℝ)⁻¹ : ℂ) *
          F (.inl σ) (physicalPermuteLabels σ s.1, s.2.1, s.2.2)
  | some (.inl j), F, s =>
      globalBirthJointCutRawRow
        (fun g => GlobalBirthRawStep.visit (a := physicalGroupPhaseActivity s.1 g)
          (fun _ => 0) (β g) (1 - retention j) (V g) ρ (hV g) B) B B
        (physicalMarkRawExtension (F (.inr none)) s.1)
        (fun g => (s.2.1 g, boundedOrderedTupleToFinite (s.2.2 g)))
  | some (.inr j), F, s =>
      ∑ R : PhysicalMarkLists P J ell, ∑ aux : PhysicalAuxLabels P (C j),
        (ω j (productActiveMemorySplit (fun g => physicalFullSharedIndices (C j g)) B
          (physicalFullMemoryState (C j) s.1 s.2.2)).1 aux : ℂ) *
        if physicalListAdmissible (C j) aux s.1 R then
          jointRawTensorCutoff B (physicalFullEdgeRawRow (B := B) (C j) (k j) s.1 R β ρ V aux)
            (physicalMarkRawExtension (F (.inr (some ⟨j, aux⟩))) R)
            (fun g => (s.2.1 g, boundedOrderedTupleToFinite (s.2.2 g))) else 0
end Physical
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {J K G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : K → ∀ g, Finset (Fin (M g)))
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → G → ℤ)
  (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
  (steps : List (Option (J ⊕ K)))
end
end Bounty
end
section
namespace Bounty
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_admissible_component_error_le {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → Finset ℕ) (V : I → ℝ) (hV : ∀ i, 0 < V i)
    (hp : ∀ i p, p ∈ P i → 0 < p) (hmass : ∀ i, ∑ p ∈ P i, 1 / (p : ℝ) = V i)
    (active U W S T A B : Finset I) (hU : U ⊆ active) (hW : W ⊆ active) (hUW : Disjoint U W)
    (hA : A ⊆ U \ S) (hB : B ⊆ W \ T)
    (Q : ℕ) (h : ℝ) (keptA keptB : Finset I → Finset ℤ) (ζ Θ : ℝ)
    (f g : (∀ i, P i) → ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hfree : ∀ α : ℝ, ∀ (u : (∀ i : A, P i.1) → ℂ) (v : (∀ i : B, P i.1) → ℂ),
      ‖finiteTwoKernelPairingError
        (finiteProductWeight (physicalLabelLaw (P := fun i : A => P i.1) (fun i => V i.1)))
        (finiteProductWeight (physicalLabelLaw (P := fun i : B => P i.1) (fun i => V i.1)))
        (primeProductIdealKernel (fun i : A => P i.1) (fun i => V i.1) Q h (keptA A))
        (primeProductIdealKernel (fun i : B => P i.1) (fun i => V i.1) Q h (keptB B))
        (fun a b => Complex.exp (Complex.I *
          (ζ * Real.log (((∏ i : A, (a i).val : ℕ) : ℝ) * (∏ i : B, (b i).val : ℕ)) +
            2 * Real.pi * (α * (((∏ i : A, (a i).val : ℕ) : ℝ) *
              (∏ i : B, (b i).val : ℕ))) : ℝ))) u v‖ ≤
        ε * Real.sqrt (finiteWeightedEnergy
          (finiteProductWeight (physicalLabelLaw (P := fun i : A => P i.1) (fun i => V i.1))) u) *
        Real.sqrt (finiteWeightedEnergy
          (finiteProductWeight (physicalLabelLaw (P := fun i : B => P i.1) (fun i => V i.1))) v)) :
    ‖cleanKernelPairing (finiteProductWeight (physicalLabelLaw V))
        (primeAsymmetricComparisonKernel P V active Q h keptA keptB ζ Θ A B)
        (finiteCoordinateComponent (physicalLabelLaw V) S U.toList
          (finiteCoordinateComponent (physicalLabelLaw V) ∅ activeᶜ.toList f))
        (finiteCoordinateComponent (physicalLabelLaw V) T W.toList
          (finiteCoordinateComponent (physicalLabelLaw V) ∅ activeᶜ.toList g)) -
      cleanRawPairing (finiteProductWeight (physicalLabelLaw V)) (primeActivePhase P active ζ Θ)
        (finiteCoordinateComponent (physicalLabelLaw V) S U.toList
          (finiteCoordinateComponent (physicalLabelLaw V) ∅ activeᶜ.toList f))
        (finiteCoordinateComponent (physicalLabelLaw V) T W.toList
          (finiteCoordinateComponent (physicalLabelLaw V) ∅ activeᶜ.toList g))‖ ≤
      ε * Real.sqrt (finiteWeightedEnergy (finiteProductWeight (physicalLabelLaw V))
        (finiteCoordinateComponent (physicalLabelLaw V) S U.toList
          (finiteCoordinateComponent (physicalLabelLaw V) ∅ activeᶜ.toList f))) *
        Real.sqrt (finiteWeightedEnergy (finiteProductWeight (physicalLabelLaw V))
          (finiteCoordinateComponent (physicalLabelLaw V) T W.toList
            (finiteCoordinateComponent (physicalLabelLaw V) ∅ activeᶜ.toList g))) := by
  let μA := finiteProductWeight (physicalLabelLaw (P := fun i : A => P i.1) (fun i => V i.1))
  let μB := finiteProductWeight (physicalLabelLaw (P := fun i : B => P i.1) (fun i => V i.1))
  let KA := primeProductIdealKernel (fun i : A => P i.1) (fun i => V i.1) Q h (keptA A)
  let KB := primeProductIdealKernel (fun i : B => P i.1) (fun i => V i.1) Q h (keptB B)
  let π := fun a : ∀ i : A, P i.1 => ∏ i : A, (a i).val
  let τ := fun b : ∀ i : B, P i.1 => ∏ i : B, (b i).val
  let phase := fun (c : ∀ i : ↥(active \ (A ∪ B)), P i.1)
    (a : ∀ i : A, P i.1) (b : ∀ i : B, P i.1) =>
      primeTuplePhase ζ Θ ((∏ i, (c i).val) * π a * τ b)
  have hAU : A ⊆ U := fun i hi => (mem_sdiff.mp (hA hi)).1
  have hBW : B ⊆ W := fun i hi => (mem_sdiff.mp (hB hi)).1
  have hAB : Disjoint A B := hUW.mono hAU hBW
  have hk : primeActivePhase P active ζ Θ = fun x =>
      phase (finiteCoordinateRestrict (active \ (A ∪ B)) x)
        (finiteCoordinateRestrict A x) (finiteCoordinateRestrict B x) := by
    funext x
    exact prime_active_phase_three_partition P active A B (hAU.trans hU) (hBW.trans hW) hAB ζ Θ x
  rw [norm_sub_rev, hk]
  apply finite_admissible_component_slice_error_le (physicalLabelLaw V)
    (physical_label_law_nonneg V (fun i => (hV i).le))
    (fun i => physical_label_law_sum V i (hV i) (hmass i))
    active U W S T A B hU hW hUW hA hB KA KB phase f g ε hε
  intro c u v
  have hπ : ∀ a, 0 < π a := fun a => prod_pos (fun i _ => hp i.1 (a i).val (a i).property)
  have hτ : ∀ b, 0 < τ b := fun b => prod_pos (fun i _ => hp i.1 (b i).val (b i).property)
  have hc : 0 < ∏ i, (c i).val := prod_pos (fun i _ => hp i.1 (c i).val (c i).property)
  change ‖finiteTwoKernelPairingError μA μB KA KB (phase c) u v‖ ≤ _
  rw [show phase c = (fun a b => primeTuplePhase ζ Θ ((∏ i, (c i).val) * π a * τ b)) from rfl,
    prime_shared_phase_error_norm μA μB KA KB π τ hπ hτ ζ Θ _ hc]
  exact hfree (Θ * (∏ i, (c i).val : ℕ)) u v
end Bounty
end
section
open Finset
namespace Bounty
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (ζ : ∀ p : PhysicalPrime P, ZMod p.2.val)
  (hmarks : ∀ j : Fin (n + 1), ∀ p ∈ physicalMarkedPrimes (L j),
    ζ p = -(a j : ZMod p.2.val))
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0) (B : ℕ)
end ResiduePath
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_extension_roundtrip {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (F : PhysicalBoundedMarkState P J ell B → ℂ) (s : PhysicalBoundedMarkState P J ell B) :
    physicalMarkRawExtension F s.1 (physicalMarkRawReadout s) = F s := by
  have hs : ∀ g, (physicalMarkRawReadout s g).2.1 ≤ B :=
    fun g => Nat.le_of_lt_succ (s.2.2 g).1.isLt
  unfold physicalMarkRawExtension
  rw [dif_pos hs]
  apply congrArg F
  apply Prod.ext rfl
  apply Prod.ext rfl
  funext g
  rcases s.2.2 g with ⟨⟨m, hm⟩, q⟩
  rfl
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem interval_allowed_nat_residue_pairs_error (A B C D r : ℕ) (hr : 0 < r)
    (R : Finset (ℕ × ℕ)) (hR : ∀ v ∈ R, v.1 < r ∧ v.2 < r)
    (hAB : A ≤ B) (hCD : C ≤ D) :
    |(((Finset.product (Ioc A B) (Ioc C D)).filter
        (fun n : ℕ × ℕ => (n.1 % r, n.2 % r) ∈ R)).card : ℝ) -
      (R.card : ℝ) * ((((B : ℝ)-A)/r) * (((D : ℝ)-C)/r))| ≤
      (R.card : ℝ) * (1 + ((B : ℝ)-A)/r + ((D : ℝ)-C)/r) := by
  let P := Finset.product (Ioc A B) (Ioc C D)
  let f : ℕ × ℕ → ℕ × ℕ := fun v => (v.1 % r, v.2 % r)
  let X := (((B : ℝ)-A)/r) * (((D : ℝ)-C)/r)
  let E := 1 + ((B : ℝ)-A)/r + ((D : ℝ)-C)/r
  have hsum : (∑ a ∈ R, ((P.filter (fun v => f v = a)).card : ℝ)) =
      ((P.filter (fun v => f v ∈ R)).card : ℝ) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      sum_fiberwise_eq_sum_filter P R f (fun _ => (1 : ℝ))
  have hbound (a : ℕ × ℕ) (ha : a ∈ R) :
      |((P.filter (fun v => f v = a)).card : ℝ)-X| ≤ E := by
    have hset : P.filter (fun v => f v = a) =
        P.filter (fun v : ℕ × ℕ => v.1 % r = a.1 % r ∧ v.2 % r = a.2 % r) := by
      apply filter_congr
      intro v _
      change (v.1 % r, v.2 % r) = a ↔ _
      rw [Prod.ext_iff, Nat.mod_eq_of_lt (hR a ha).1, Nat.mod_eq_of_lt (hR a ha).2]
    rw [hset]
    exact interval_residue_pair_count_error A B C D r a.1 a.2 hAB hCD hr
  have hid : ((P.filter (fun v => f v ∈ R)).card : ℝ) - (R.card : ℝ)*X =
      ∑ a ∈ R, (((P.filter (fun v => f v = a)).card : ℝ)-X) := by
    rw [sum_sub_distrib, hsum]
    simp only [sum_const, nsmul_eq_mul]
  change |((P.filter (fun v => f v ∈ R)).card : ℝ) - (R.card : ℝ)*X| ≤ (R.card : ℝ)*E
  rw [hid]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum hbound).trans_eq (by simp))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_pair_bad_residue_card_le (p : ℕ) (rough banned : Bool) :
    (natPairBadResidues p rough banned).card ≤ p^2 := by
  apply (card_le_card (filter_subset _ _)).trans_eq
  rw [Finset.product_eq_sprod, card_product, card_range]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actual_pair_sieve_residue_card_le (m : ℕ) [NeZero m]
    (P : Finset ℕ) (rough banned : ℕ → Bool)
    (hP : ∀ p ∈ P, p.Prime) (hPm : ∀ p ∈ P, ¬p ∣ m) :
    (natPairSieveResidues m (natPairBaseResidues m) P
      (fun p => natPairBadResidues p (rough p) (banned p))).card ≤ m * (∏ p ∈ P, p)^2 := by
  rw [actual_pair_sieve_residue_card m P rough banned hP hPm]
  apply (Nat.mul_le_mul (Nat.totient_le m)
    (prod_le_prod' (fun p _ => nat_pair_bad_residue_card_le p (rough p) (banned p)))).trans_eq
  rw [prod_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_lattice_crude_error {m d R X Y : ℝ}
    (hm : 0 < m) (hd : 0 < d) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hR : R ≤ m*d^2) :
    R*(1+X/(m*d)+Y/(m*d)) ≤ m*d^2 + (X+Y)*d := by
  have hquot : R/(m*d) ≤ d := (div_le_iff₀ (mul_pos hm hd)).mpr (by nlinarith)
  calc
    _ = R + (X+Y)*(R/(m*d)) := by ring
    _ ≤ m*d^2+(X+Y)*d := add_le_add hR (mul_le_mul_of_nonneg_left hquot (add_nonneg hX hY))
end Bounty
end
section
namespace Bounty
section Record
variable {O : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (before after : Fin N → Finset (Fin J))
end Record
section History
variable {O : Type*} {N J ell B steps : ℕ} {P : Fin N → Finset ℕ}
    (cut : ℕ → Fin N → Finset (Fin J))
end History
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigPrimeRawRow
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (ζ Θ : ℝ)
    (source target : RepeatedBigLists P J ell) : ℂ :=
  ∑ aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))),
    repeatedBigUnbannedKernel V (fun _ _ => 1) (fun _ => ∅) ζ (fun _ _ _ => 1)
      aux source target * physicalReturnPhase Θ (repeatedBigD (fun _ => ∅) source aux)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_active_pair_avoids_tail
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    {A B : Finset (RepeatedBigFlatIndex G J ell)}
    (hA : A ⊆ repeatedBigFlatActive J ell) (hB : B ⊆ repeatedBigFlatActive J ell) :
    ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B := by
  intro g j hj
  exact repeatedBigFlatActive_not_mem_inr J ell g j
    ((union_subset hA hB) hj)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigPrimeComparisonRow
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell)) (Q : ℕ) (h : ℝ)
    (keptA keptB : Finset (RepeatedBigFlatIndex G J ell) → Finset ℤ)
    (ζ Θ : ℝ) : RepeatedBigLists P J ell → RepeatedBigLists P J ell → ℂ :=
  if hvalid : A ⊆ repeatedBigFlatActive J ell ∧
      B ⊆ repeatedBigFlatActive J ell ∧ Disjoint A B then
    repeatedBigPrimeRow P V A B
      (repeated_big_active_pair_avoids_tail hvalid.1 hvalid.2.1) hvalid.2.2
      Q h keptA keptB ζ Θ
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeatedBigPrimeComparisonRow_eq
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hA : A ⊆ repeatedBigFlatActive J ell) (hB : B ⊆ repeatedBigFlatActive J ell)
    (hAB : Disjoint A B) (Q : ℕ) (h : ℝ)
    (keptA keptB : Finset (RepeatedBigFlatIndex G J ell) → Finset ℤ) (ζ Θ : ℝ) :
    repeatedBigPrimeComparisonRow P V A B Q h keptA keptB ζ Θ =
      repeatedBigPrimeRow P V A B (repeated_big_active_pair_avoids_tail hA hB)
        hAB Q h keptA keptB ζ Θ := by
  unfold repeatedBigPrimeComparisonRow
  rw [dif_pos (show A ⊆ repeatedBigFlatActive J ell ∧
    B ⊆ repeatedBigFlatActive J ell ∧ Disjoint A B from ⟨hA, hB, hAB⟩)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_comparison_pairing_eq
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hA : A ⊆ repeatedBigFlatActive J ell) (hB : B ⊆ repeatedBigFlatActive J ell)
    (hAB : Disjoint A B) (Q : ℕ) (h : ℝ)
    (keptA keptB : Finset (RepeatedBigFlatIndex G J ell) → Finset ℤ)
    (ζ Θ : ℝ) (f g : RepeatedBigLists P J ell → ℂ) :
    cleanKernelPairing (repeatedBigActiveMass V (fun _ _ => 1))
      (repeatedBigPrimeComparisonRow P V A B Q h keptA keptB ζ Θ) f g =
    cleanKernelPairing
      (finiteProductWeight (fun i : RepeatedBigFlatIndex G J ell => physicalLabelLaw V i.1))
      (primeAsymmetricComparisonKernel (fun i : RepeatedBigFlatIndex G J ell => P i.1)
        (fun i => V i.1) (repeatedBigFlatActive J ell) Q h keptA keptB ζ Θ A B)
      (finiteGroupFlattenFunction f) (finiteGroupFlattenFunction g) := by
  rw [repeatedBigPrimeComparisonRow_eq P V A B hA hB hAB]
  exact repeated_big_prime_pairing_eq P V A B
    (repeated_big_active_pair_avoids_tail hA hB) hAB Q h keptA keptB ζ Θ f g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_comparison_pairing_tail_eq
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (hV : ∀ g, 0 < V g) (hP : ∀ g p, p ∈ P g → 0 < p)
    (hmass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hA : A ⊆ repeatedBigFlatActive J ell) (hB : B ⊆ repeatedBigFlatActive J ell)
    (hAB : Disjoint A B) (Q : ℕ) (h : ℝ)
    (keptA keptB : Finset (RepeatedBigFlatIndex G J ell) → Finset ℤ)
    (ζ Θ : ℝ) (f g : RepeatedBigLists P J ell → ℂ) :
    cleanKernelPairing (repeatedBigActiveMass V (fun _ _ => 1))
      (repeatedBigPrimeComparisonRow P V A B Q h keptA keptB ζ Θ) f g =
    cleanKernelPairing
      (finiteProductWeight (fun i : RepeatedBigFlatIndex G J ell => physicalLabelLaw V i.1))
      (primeAsymmetricComparisonKernel (fun i : RepeatedBigFlatIndex G J ell => P i.1)
        (fun i => V i.1) (repeatedBigFlatActive J ell) Q h keptA keptB ζ Θ A B)
      (finiteCoordinateComponent (fun i : RepeatedBigFlatIndex G J ell => physicalLabelLaw V i.1)
        ∅ (repeatedBigFlatActive J ell)ᶜ.toList (finiteGroupFlattenFunction f))
      (finiteCoordinateComponent (fun i : RepeatedBigFlatIndex G J ell => physicalLabelLaw V i.1)
        ∅ (repeatedBigFlatActive J ell)ᶜ.toList (finiteGroupFlattenFunction g)) := by
  rw [repeated_big_prime_comparison_pairing_eq P V A B hA hB hAB]
  apply finite_asymmetric_comparison_pairing_tail_projection
    (fun i : RepeatedBigFlatIndex G J ell => physicalLabelLaw V i.1)
    (fun i => physical_label_law_sum V i.1 (hV i.1) (hmass i.1))
    (repeatedBigFlatActive J ell) A B hA hB
  intro i _ p
  unfold physicalLabelLaw
  apply div_ne_zero one_ne_zero
  exact mul_ne_zero (hV i.1).ne' (by exact_mod_cast (hP i.1 p.val p.property).ne')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_active_mass_product
    {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell : ℕ}
    (V : G → ℝ) :
    repeatedBigActiveMass (J := J) (ell := ell) V (fun _ _ => 1) =
      finiteProductWeight (fun g => finiteProductWeight
        (fun _ : PhysicalSlots J ell => physicalLabelLaw (P := P) V g)) := by
  funext source
  simp only [repeatedBigActiveMass, finiteProductWeight, tiltedPhysicalBirthLaw, div_one]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  [∀ g, DecidableEq (P g)] (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedLedgerPriorGroupBirths (steps : List (Option (J ⊕ K)))
    (x : FullMixedLedgerState n (M := M) B)
    (p : FullMixedLedgerPath n S B A Δ D steps x) (cut : ℕ) (g : Fin N) :
    Finset ((h : Fin N) × P h) :=
  univ.biUnion fun j : Fin steps.length => if j.val < cut then
    univ.biUnion fun b : Fin (fullMixedBirthCapacity S B (steps.get j) g) =>
      (fullMixedLedgerPathBirthLabel n S B A Δ D steps x p ⟨j, g, b⟩).toFinset
  else ∅
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_prior_group_births_eq (steps : List (Option (J ⊕ K)))
    (x : FullMixedLedgerState n (M := M) B)
    (p : FullMixedLedgerPath n S B A Δ D steps x) (cut : ℕ) (g : Fin N) :
    fullMixedLedgerPriorGroupBirths n S B A Δ D steps x p cut g =
      finiteEventPathPriorBirths
        (fun tag (s : FullMixedLedgerState n (M := M) B) =>
          FullPermutationMixedEvent n S B A Δ D tag s.2)
        (fullMixedLedgerTarget n S B A Δ D)
        (fun tag s e => fullMixedEventGroupBirthImage n S B A Δ D tag s.2 e g)
        steps x p cut := by
  ext z
  simp only [fullMixedLedgerPriorGroupBirths, finiteEventPathPriorBirths,
    fullMixedEventGroupBirthImage, mem_biUnion, mem_univ, true_and]
  apply exists_congr
  intro j
  split_ifs
  · simp only [mem_biUnion, mem_univ, true_and, Option.mem_toFinset]
    rfl
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_full_mixed_prior_group_births (steps : List (Option (J ⊕ K)))
    (x : FullMixedLedgerState n (M := M) B)
    (p : FullMixedLedgerPath n S B A Δ D steps x) (cut : ℕ) (g : Fin N)
    (z : (h : Fin N) × P h) :
    z ∈ fullMixedLedgerPriorGroupBirths n S B A Δ D steps x p cut g ↔
      ∃ j : Fin steps.length, j.val < cut ∧
        ∃ b : Fin (fullMixedBirthCapacity S B (steps.get j) g),
          fullMixedLedgerPathBirthLabel n S B A Δ D steps x p ⟨j, g, b⟩ = some z := by
  simp only [fullMixedLedgerPriorGroupBirths, mem_biUnion, mem_univ, true_and]
  apply exists_congr
  intro j
  split_ifs <;> simp_all only [mem_biUnion, mem_univ, true_and, Option.mem_toFinset,
    Option.mem_def, Finset.notMem_empty, false_and, true_and, iff_self]
variable (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ledger_group_union_before (steps : List (Option (J ⊕ K)))
    (x : FullMixedLedgerState n (M := M) B)
    (p : FullMixedLedgerPath n S B A Δ D steps x)
    (hx : FullMixedLedgerCovers n B x)
    (hw : ∀ j : Fin steps.length,
      let e := finiteEventPathOccurrence
        (fun tag (s : FullMixedLedgerState n (M := M) B) =>
          FullPermutationMixedEvent n S B A Δ D tag s.2)
        (fullMixedLedgerTarget n S B A Δ D) steps x p j
      fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V (steps.get j) e.1.2 e.2 ≠ 0)
    (i : Fin steps.length) (g : Fin N) :
    fullMixedLedgerGroupImage n B
      (finiteEventPathOccurrence
        (fun tag (s : FullMixedLedgerState n (M := M) B) =>
          FullPermutationMixedEvent n S B A Δ D tag s.2)
        (fullMixedLedgerTarget n S B A Δ D) steps x p i).1 g =
      fullMixedLedgerGroupImage n B x g ∪
        fullMixedLedgerPriorGroupBirths n S B A Δ D steps x p i.val g := by
  rw [full_mixed_prior_group_births_eq]
  apply finite_event_path_ledger_union_before _ _ (fun s => fullMixedLedgerGroupImage n B s g)
  intro j
  apply full_mixed_ledger_group_image_update n S B A Δ D ω μ q ρ V
  · exact finite_event_path_occurrence_invariant _ _ (FullMixedLedgerCovers n B)
      (full_mixed_ledger_target_covers n S B A Δ D) steps x p hx j
  · exact hw j
end Full
end Bounty
end
section
open Finset
open scoped Classical
end
end
