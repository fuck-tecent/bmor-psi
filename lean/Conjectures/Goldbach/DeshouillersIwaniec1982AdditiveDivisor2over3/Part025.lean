import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part024
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part023

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979 Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 550000 in
/-- The residual term in the original smoothed additive divisor problem is
an explicit sum of Kloosterman-weighted oscillatory integrals. -/
theorem smoothed_divisor_dual_reduction {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ N : ℕ, ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ ∀ (h : ℕ) {M Δ A B : ℝ}, 1 ≤ h → 4 ≤ M →
      1 ≤ Δ → Δ ≤ M → (h:ℝ) ≤ M^(1/3:ℝ) → 0 ≤ A → 0 ≤ B →
      ∀ (W : ℝ → ℂ), ContDiff ℝ ∞ W → (∀ x ∉ Icc (M/2) (4*M), W x = 0) →
      W =ᶠ[𝓝 (M/2)] 0 → W =ᶠ[𝓝 (4*M)] 0 → (∀ x, ‖W x‖ ≤ A) →
      (∀ i ≤ N+2, ∀ x ∈ Icc (M/2) (4*M), Δ^i*‖iteratedDeriv i W x‖ ≤ B) →
      ‖(∑ m ∈ Finset.Icc 1 ⌊4*M⌋₊, ((m.divisors.card*(m+h).divisors.card:ℕ):ℂ) * W (m:ℝ)) -
        (∫ x in (M/2)..(4*M), W x * ((estermannC2 h : ℂ) * (Real.log x)^2 +
          (estermannC1 h : ℂ)*Real.log x + (estermannC0 h : ℂ))) -
        dualBoxSum h M Δ η W‖ ≤
        C*A*M^(2/3+δ:ℝ) + D*(h.divisors.card:ℝ)*B := by
  obtain ⟨N,D,hD,htail⟩ := doublePoisson_smooth_boxes hη
  obtain ⟨C,hC,hzero⟩ := zero_mode_two_thirds δ hδ
  refine ⟨N,C,D,hC,hD,?_⟩
  intro h M Δ A B hh hM hΔ hΔM hhM hA hB W hW hs hL hR hA' hJ
  have hm1 : 1 ≤ M := by linarith
  have hm0 := one_pos.trans_le hm1
  have hh' : (h:ℝ) ≤ M := hhM.trans (by simpa only [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1/3:ℝ) ≤ 1)))
  have hW2 : ContDiff ℝ 2 W := hW.of_le (by decide)
  have he := shiftedDivisor_eq_doublePoisson (γ:=0) hh hM W hW2 hs
  have hz := hzero (γ:=0) hh hM hhM hA hW2 hs hA'
  simp only [zero_div,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] at he hz
  have ht := htail h hΔ hΔM hh' hB W hW hs hL hR hJ
  rw [smoothBoxSum_eq_dualBoxSum hm0 W hW2 hs hL.eq_of_nhds hR.eq_of_nhds h] at ht
  rw [he,show ∀ z n p f : ℂ, z+n-p-f = (z-p)+(n-f) by intros; ring]
  apply (norm_add_le ..).trans
  refine (add_le_add hz ht).trans_eq ?_
  rw [show (2/3:ℝ)+δ = 1+(-(1/3:ℝ)+δ) by ring,Real.rpow_add hm0 1 (-(1/3:ℝ)+δ),Real.rpow_one]
  ring
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 850000 in
def weightedRadialIntegral (f : ℝ → ℝ) (L R u b : ℝ) : ℂ :=
  ∫ r in R/2..4*R, logWindow radialTest f L (r/R) * eC (u/r+b*r)

set_option maxHeartbeats 850000 in
theorem physical_profile_decay (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ ({w0,deriv w0} : Set (ℝ → ℝ)), ∀ L R u b : ℝ,
      0 < R → let U := u/R; let B := b*R; let Z := max |U| |B|
      0 < Z → (U*B ≤ 0 ∨ 16*|U| ≤ |B| ∨ 9*|B| ≤ |U|) →
      (2*Real.pi*Z)^N * ‖weightedRadialIntegral f L R u b‖ ≤ R*C := by
  obtain ⟨C,hC,H⟩ := nonstationary_profile_decay N
  refine ⟨C,hC,?_⟩
  intro f hf L R u b hR
  let U := u/R
  let B := b*R
  let Z := max |U| |B|
  dsimp only
  intro hz hsep
  obtain ⟨hU,hB,hs⟩ := physical_slope_separation hz hsep
  have he := H f hf L (U/Z) (B/Z) (2*Real.pi*Z) hU hB hs
  let F (r : ℝ) := logWindow radialTest f L (r/R)*eC (u/r+b*r)
  let G (t : ℝ) := logWindow radialTest f L t *
    Complex.exp ((((2*Real.pi*Z)*((U/Z)/t+(B/Z)*t):ℝ):ℂ)*I)
  have hp : (∫ t in (1/2:ℝ)..4, F (R*t)) = ∫ t in (1/2:ℝ)..4, G t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 4)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have heq : (2*Real.pi*Z)*((U/Z)/t+(B/Z)*t) = 2*Real.pi*(u/(R*t)+b*(R*t)) := by
      change 0 < Z at hz
      dsimp only [U,B]
      field_simp [hz.ne',hR.ne',ht0]
      <;> ring
    dsimp only [F,G]
    rw [heq,show R*t/R=t by field_simp]
    simp only [eC,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have hh := intervalIntegral.smul_integral_comp_mul_left (f:=F) (a:=(1/2:ℝ)) (b:=4) R
  simp only [Complex.real_smul,show R*(1/2) = R/2 by ring,show R*4=4*R by ring,hp] at hh
  change (2*Real.pi*Z)^N * ‖∫ r in R/2..4*R, F r‖ ≤ R*C
  rw [← hh,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hR.le
  simpa only [abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*Z),G] using he

set_option maxHeartbeats 850000 in
theorem radialBoundary_integral_decomposition (W : ℝ → ℂ) (h g a : ℕ) {R : ℝ} (hR : 0 < R) (x u b : ℝ) :
    let L := Real.log (((g:ℝ)*R)^2/x)
    (∫ r in R/2..4*R, radialBoundary W h g a R x r * eC (u/r+b*r)) =
      deriv (longitudinal W h g a) x * weightedRadialIntegral w0 L R u b -
      (longitudinal W h g a x/(x:ℂ)) * weightedRadialIntegral (deriv w0) L R u b := by
  let L := Real.log (((g:ℝ)*R)^2/x)
  let F (f : ℝ → ℝ) (r : ℝ) := logWindow radialTest f L (r/R) * eC (u/r+b*r)
  have hi (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : IntervalIntegrable (F f) volume (R/2) (4*R) := by
    have hw := (logWindow_joint radialTest_smooth radialTest_support hf).continuous.comp
      (f:=fun r : ℝ => (L,r/R)) (continuous_const.prodMk (continuous_id.div_const _))
    apply ContinuousOn.intervalIntegrable
    intro r hr
    rw [uIcc_of_le (by linarith)] at hr
    have hr0 : r ≠ 0 := by linarith [hr.1]
    exact (hw.continuousAt.mul (by unfold eC; fun_prop (disch := assumption))).continuousWithinAt
  let A := deriv (longitudinal W h g a) x
  let B := longitudinal W h g a x/(x:ℂ)
  change _ = A*(∫ r in R/2..4*R, F w0 r) - B*(∫ r in R/2..4*R, F (deriv w0) r)
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((hi w0 w0_contDiff).const_mul A) ((hi _ (contDiff_infty_iff_deriv.mp w0_contDiff).2).const_mul B)]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only [radialBoundary,A,B,F,L]
  ring

set_option maxHeartbeats 850000 in
theorem physical_nonstationary_boundary (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ) (h g a : ℕ) (R x u b : ℝ), 0 < R →
      let U := u/R; let B := b*R; let Z := max |U| |B|
      0 < Z → (U*B ≤ 0 ∨ 16*|U| ≤ |B| ∨ 9*|B| ≤ |U|) →
      (2*Real.pi*Z)^N * ‖∫ r in R/2..4*R, radialBoundary W h g a R x r * eC (u/r+b*r)‖ ≤
      (‖deriv (longitudinal W h g a) x‖+‖longitudinal W h g a x/(x:ℂ)‖)*(R*C) := by
  obtain ⟨C,hC,H⟩ := physical_profile_decay N
  refine ⟨C,hC,?_⟩
  intro W h g a R x u b hR
  dsimp only
  intro hz hs
  let L := Real.log (((g:ℝ)*R)^2/x)
  let P := (2*Real.pi*max |u/R| |b*R|)^N
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have h₀ := H w0 (by simp) L R u b hR hz hs
  have h₁ := H (deriv w0) (by simp) L R u b hR hz hs
  rw [radialBoundary_integral_decomposition W h g a hR x u b]
  change P*‖_ - _‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) hP).trans ?_
  rw [norm_mul,norm_mul,mul_add,add_mul]
  calc _ = ‖deriv (longitudinal W h g a) x‖*(P*‖weightedRadialIntegral w0 L R u b‖) +
        ‖longitudinal W h g a x/(x:ℂ)‖*(P*‖weightedRadialIntegral (deriv w0) L R u b‖) := by dsimp only [L]; ring
       _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₀ (norm_nonneg _)) (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Signed
open scoped ComplexConjugate
noncomputable section

set_option maxHeartbeats 650000 in
def dualMode (W : ℝ → ℂ) (h g a : ℕ) [NeZero a] (k l : ℤ) (R x : ℝ) : ℂ :=
  ((a:ℂ)⁻¹*conj (signedKl a (k*((h/g:ℕ):ℤ)) l))*
    ∫ r in R/2..4*R, radialBoundary W h g a R x r * eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(l:ℝ)*r/(a:ℝ))
set_option maxHeartbeats 650000 in
def longitudinalSize (W : ℝ → ℂ) (h g a : ℕ) (x : ℝ) : ℝ :=
  ‖deriv (longitudinal W h g a) x‖+‖longitudinal W h g a x/(x:ℂ)‖

set_option maxHeartbeats 650000 in
theorem norm_density_kl (a : ℕ) [NeZero a] (m n : ℤ) :
    ‖(a:ℂ)⁻¹*conj (signedKl a m n)‖ ≤ 1 := by
  have ha : (0:ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_neZero a)
  have hk : ‖signedKl a m n‖ ≤ a := by
    unfold signedKl
    refine (norm_sum_le ..).trans ?_
    simp only [DISoft.norm_klPsi,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,ZMod.card_units_eq_totient]
    exact_mod_cast Nat.totient_le a
  rw [norm_mul,norm_inv,Complex.norm_natCast,RCLike.norm_conj]
  exact (mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr ha.le)).trans_eq (inv_mul_cancel₀ ha.ne')

set_option maxHeartbeats 650000 in
private theorem major_transverse_frequency {k l : ℤ} {x g a R : ℝ}
    (hg : 0 < g) (ha : 0 < a) (hR : 0 < R) (hl : 0 < |(l:ℝ)|)
    (hcut : 16*|(k:ℝ)*x|/(g*R^2) ≤ |(l:ℝ)|) :
    let u := -(k:ℝ)*x/(g*a); let b := (l:ℝ)/a
    16*|u/R| ≤ |b*R| ∧ max |u/R| |b*R| = |(l:ℝ)| * R/a := by
  dsimp only
  have hB : |(l:ℝ)/a*R| = |(l:ℝ)| * R/a := by rw [abs_mul,abs_div,abs_of_pos ha,abs_of_pos hR]; ring
  have hU : |(-(k:ℝ)*x/(g*a))/R| = |(k:ℝ)*x|/(g*a*R) := by
    rw [neg_mul,abs_div,abs_div,abs_neg,abs_of_pos (mul_pos hg ha),abs_of_pos hR,div_div]
  rw [hB,hU]
  have hs : 16*(|(k:ℝ)*x|/(g*a*R)) ≤ |(l:ℝ)| * R/a := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) ha]
    have he := (div_le_iff₀ (mul_pos hg (sq_pos_of_pos hR))).mp hcut
    nlinarith only [mul_le_mul_of_nonneg_right he ha.le]
  exact ⟨hs,max_eq_right (by linarith [show 0 ≤ |(k:ℝ)*x|/(g*a*R) by positivity])⟩

set_option maxHeartbeats 650000 in
private theorem remove_frequency_power {q R L E S v : ℝ} (hq : 0 < q) (hR : 0 < R) (hL : 0 < L)
    (N : ℕ) (he : (2*Real.pi*(L*R/q))^N*v ≤ S*(R*E)) :
    v ≤ (S*(R*E))*(q/(2*Real.pi*R)/L)^N := by
  have hz : 0 < 2*Real.pi*(L*R/q) := by positivity
  have eqv : (2*Real.pi*(L*R/q))⁻¹ = q/(2*Real.pi*R)/L := by simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring
  have hh : v ≤ S*(R*E)/(2*Real.pi*(L*R/q))^N := (le_div_iff₀ (pow_pos hz N)).mpr (by rw [mul_comm v]; exact he)
  calc v ≤ S*(R*E)/(2*Real.pi*(L*R/q))^N := hh
       _ = _ := by rw [div_eq_mul_inv,← inv_pow,eqv]

set_option maxHeartbeats 650000 in
theorem high_transverse_mode (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ) (h g a : ℕ) [NeZero a] (k l : ℤ) (R x : ℝ),
      0 < g → 0 < R → 0 < |(l:ℝ)| → 16*|(k:ℝ)*x|/((g:ℝ)*R^2) ≤ |(l:ℝ)| →
      ‖dualMode W h g a k l R x‖ ≤ (longitudinalSize W h g a x*(R*C))*
        ((a:ℝ)/(2*Real.pi*R)/|(l:ℝ)|)^N := by
  obtain ⟨C,hC,H⟩ := physical_nonstationary_boundary N
  refine ⟨C,hC,?_⟩
  intro W h g a inst k l R x hg hR hl hcut
  have ha : (0:ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_neZero a)
  let u := -(k:ℝ)*x/((g:ℝ)*a)
  let b := (l:ℝ)/a
  let Z := max |u/R| |b*R|
  let J := ∫ r in R/2..4*R, radialBoundary W h g a R x r * eC (u/r+b*r)
  have hh := major_transverse_frequency (Nat.cast_pos.mpr hg) ha hR hl hcut
  obtain ⟨hs,hz⟩ := hh
  change Z = |(l:ℝ)| * R/a at hz
  have hZ : 0 < Z := by rw [hz]; positivity
  have hi : (2*Real.pi*Z)^N * ‖J‖ ≤ longitudinalSize W h g a x * (R*C) :=
    H W h g a R x u b hR hZ (Or.inr (Or.inl hs))
  rw [hz] at hi
  have hj := remove_frequency_power ha hR hl N hi
  let c := (a:ℂ)⁻¹*conj (signedKl a (k*((h/g:ℕ):ℤ)) l)
  unfold dualMode
  simp_rw [show ∀ r : ℝ, (l:ℝ)*r/(a:ℝ) = ((l:ℝ)/a)*r by intro r; ring]
  change ‖c*J‖ ≤ _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg J) (norm_density_kl a (k*((h/g:ℕ):ℤ)) l)).trans hj
end
end DiAdditiveResearch.Arithmetic
end
