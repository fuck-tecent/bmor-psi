import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part010

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex Filter MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 650000 in
/-- Uniform longitudinal truncation for the true divisor AP Fourier terms.
Every derivative hypothesis is on the user's single smoothing weight W;
the integral kernel and both arithmetic divisor cutoffs are handled here. -/
theorem uniform_arithmetic_truncation (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h g a r : ℕ) {M Δ B H : ℝ}, 0 < Δ → Δ ≤ M → (h:ℝ) ≤ M →
      0 < g → 0 < a → 0 < r → 0 ≤ B → 0 < H → ∀ (W : ℝ → ℂ), ContDiff ℝ ∞ W →
      (∀ x ∉ Icc (M/2) (4*M), W x = 0) → W =ᶠ[𝓝 (M/2)] 0 → W =ᶠ[𝓝 (4*M)] 0 →
      (∀ i ≤ N+2, ∀ x ∈ Icc (M/2) (4*M), Δ^i*‖iteratedDeriv i W x‖ ≤ B) →
      let q : ℝ := weilAPModulus g a r
      let T := q/(2*Real.pi*Δ)
      let K := (Finset.Icc (-⌊H⌋) ⌊H⌋).erase (0:ℤ)
      let F := weilAPFourierTerm h g a r M 0 W
      ‖(q:ℂ)⁻¹*(∑' k : ℤ, if k=0 then 0 else F k) - ∑ k ∈ K, (q:ℂ)⁻¹*F k‖
      ≤ ((4*M-M/2)*(C*B)/q)*T^2*(T/H)^N*reciprocalSquareMass := by
  obtain ⟨C,hC,Hc⟩ := scaled_product_budget (N+2)
  refine ⟨C,hC,?_⟩
  intro h g a r M Δ B H hΔ hΔM hh hg ha hr hB hH W hW hs hL hR hJet
  have hM := hΔ.trans_le hΔM
  let p := ((clipShift (Real.log (((g:ℝ)*r)^2/M)),clipShift (Real.log (((g:ℝ)*a)^2/M))),(h:ℝ)/M)
  have hp : p ∈ coreParameterBox := ⟨⟨clipShift_mem _,clipShift_mem _⟩,by positivity,(div_le_one hM).mpr hh⟩
  let G (x : ℝ) := W x*coreProfile p (x/M)
  have hmap : ContDiff ℝ ∞ (fun x : ℝ => (p,x/M)) := contDiff_const.prodMk (contDiff_id.div_const _)
  have hG : ContDiff ℝ ∞ G := hW.mul (coreProfile_smooth.comp (f:=fun x : ℝ => (p,x/M)) hmap)
  have he : G = weilAPKernel W 0 h g a r := by
    funext x
    simp only [G,weilAPKernel,zero_div,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
    by_cases hx : x ∈ Icc (M/2) (4*M)
    · have hy : x/M ∈ Icc (1/2:ℝ) 4 :=
        ⟨(le_div_iff₀ hM).mpr (by linarith [hx.1]),(div_le_iff₀ hM).mpr hx.2⟩
      have h := (local_coreProfile h g a r hM hh hg ha hr hy).eq_of_nhds
      rw [show M*(x/M) = x by field_simp] at h
      exact congrArg (fun z : ℂ => W x*z) h.symm
    · simp [hs x hx]
  have zeroJet (x : ℝ) (hv : W =ᶠ[𝓝 x] 0) (j : ℕ) : iteratedDeriv j G x = 0 := by
    have hz : G =ᶠ[𝓝 x] 0 := by
      filter_upwards [hv] with y hy
      change W y*coreProfile p (y/M) = 0
      rw [show W y = 0 from hy,zero_mul]
    simpa using hz.iteratedDeriv_eq j
  have qpos : 0 < weilAPModulus g a r := by unfold weilAPModulus; positivity
  apply progression_truncation h g a r hM hΔ (mul_nonneg hC.le hB) hH qpos 0 W N
    (fun j => iteratedDeriv j G) (by simpa only [iteratedDeriv_zero] using he)
  · intro j _ x _
    rw [iteratedDeriv_succ]
    exact (hG.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j) x).hasDerivAt
  · intro j _
    exact (hG.continuous_iteratedDeriv j (by exact_mod_cast le_top)).continuousOn
  · exact fun j _ => ⟨zeroJet _ hL j,zeroJet _ hR j⟩
  · intro x hx
    apply (le_div_iff₀ (pow_pos hΔ _)).mpr
    rw [mul_comm]
    exact Hc hΔ hΔM hB p hp W hW hJet x hx
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real HeathBrown1979
noncomputable section

theorem choose_tail_order {η : ℝ} (he : 0 < η) :
    ∃ N : ℕ, ∀ {M T H : ℝ}, 1 ≤ M → 0 ≤ T → 0 < H → T*M^η ≤ H →
    (T/H)^N ≤ (M^4)⁻¹ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4/η)
  refine ⟨N,?_⟩
  intro M T H hM hT hH hcut
  have hM0 : 0 < M := one_pos.trans_le hM
  have hP := Real.rpow_pos_of_pos hM0 η
  have hr : T/H ≤ (M^η)⁻¹ := by
    rw [inv_eq_one_div,div_le_div_iff₀ hH hP]
    linarith
  have hN' : (4:ℝ) ≤ η*N := by have hh := (div_lt_iff₀ he).mp hN; linarith
  have hN'' := Real.rpow_le_rpow_of_exponent_le hM hN'
  have hw : M^4 ≤ (M^η)^N := by
    rw [Real.rpow_mul hM0.le,Real.rpow_natCast] at hN''
    simpa only [Real.rpow_ofNat] using hN''
  exact (pow_le_pow_left₀ (div_nonneg hT hH.le) hr _).trans (by rw [inv_pow]; exact inv_anti₀ (by positivity) hw)

theorem divisor_range_cost {M : ℝ} (hM : 1 ≤ M) {h g : ℕ} (hh : (h:ℝ) ≤ M) (hg : 0 < g) :
    let L := weilDivisorLimit M h g
    (L:ℝ)^2 ≤ 20*M ∧ ∀ a ≤ L, ∀ r ≤ L, (weilAPModulus g a r:ℝ) ≤ 20*M := by
  let L := weilDivisorLimit M h g
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0:ℝ) < g := by exact_mod_cast hg
  have hpos : 0 ≤ 4*M+h := by positivity
  have hf : (L:ℝ) ≤ 2*Real.sqrt (4*M+h)/g := Nat.floor_le (by positivity)
  have hbound := (le_div_iff₀ hg0).mp hf
  have hs := sq_le_sq₀ (by positivity : (0:ℝ) ≤ (L:ℝ)*g) (by positivity : (0:ℝ) ≤ 2*Real.sqrt (4*M+h)) |>.mpr hbound
  have he : (L:ℝ)^2*(g:ℝ)^2 ≤ 20*M := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hpos] at hs; nlinarith
  have hL : 0 ≤ (L:ℝ)^2 := sq_nonneg _
  have hpow : (g:ℝ) ≤ (g:ℝ)^2 := by nlinarith [mul_nonneg hg0.le (sub_nonneg.mpr hg')]
  refine ⟨(le_mul_of_one_le_right hL (hg'.trans hpow)).trans he,?_⟩
  intro a ha r hr
  unfold weilAPModulus
  push_cast
  have hle := mul_le_mul (by exact_mod_cast ha : (a:ℝ) ≤ L) (by exact_mod_cast hr : (r:ℝ) ≤ L) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc _ = ((a:ℝ)*r)*g := by ring
       _ ≤ ((L:ℝ)*L)*g := mul_le_mul_of_nonneg_right hle hg0.le
       _ ≤ (L:ℝ)^2*(g:ℝ)^2 := by rw [← sq]; exact mul_le_mul_of_nonneg_left hpow hL
       _ ≤ _ := he

theorem one_progression_cost {M Δ q B H Z : ℝ} (hM : 1 ≤ M) (hΔ : 1 ≤ Δ) (hq : 1 ≤ q)
    (hq' : q ≤ 20*M) (hB : 0 ≤ B) (hH : 0 < H) (hZ : 0 ≤ Z) (N : ℕ)
    (hpow : ((q/(2*Real.pi*Δ))/H)^N ≤ (M^4)⁻¹) :
    let T := q/(2*Real.pi*Δ)
    ((4*M-M/2)*B/q)*T^2*(T/H)^N*Z ≤ (1600*B*Z)/M := by
  let T := q/(2*Real.pi*Δ)
  have hM0 := one_pos.trans_le hM
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have ht : T ≤ 20*M := by
    have hπ : 1 ≤ 2*Real.pi*Δ := by
      calc 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
           _ ≤ _ := le_mul_of_one_le_right (by positivity) hΔ
    exact (div_le_self (show 0 ≤ q by linarith) hπ).trans hq'
  have hA : (4*M-M/2)*B/q ≤ 4*M*B :=
    (div_le_self (mul_nonneg (by linarith) hB) hq).trans (by gcongr; linarith)
  dsimp only
  calc _ ≤ ((4*M*B)*(20*M)^2*(M^4)⁻¹)*Z :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hA (pow_le_pow_left₀ hT ht 2) (sq_nonneg _) (by positivity))
          hpow (pow_nonneg (div_nonneg hT hH.le) _) (by positivity)) hZ
       _ = _ := by field_simp [hM0.ne']; ring
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Complex HeathBrown1979 Filter
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 800000 in
def finiteLongitudinalSum (h : ℕ) (M : ℝ) (W : ℝ → ℂ) (H : ℕ → ℕ → ℕ → ℝ) :=
  weilPrimitiveSum h M fun g a r =>
    ∑ k ∈ (Finset.Icc (-⌊H g a r⌋) ⌊H g a r⌋).erase (0:ℤ), weilAPFourierTerm h g a r M 0 W k

set_option maxHeartbeats 800000 in
private theorem divisor_pair_sum_bound (h : ℕ) (M : ℝ) (hM : 1 ≤ M) (hh : (h:ℝ) ≤ M)
    (F : ℕ → ℕ → ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ g ∈ h.divisors, ∀ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
      ∀ r ∈ (Finset.Icc 1 (weilDivisorLimit M h g)).filter (fun r => r.Coprime a), ‖F g a r‖ ≤ B) :
    ‖4 * ∑ g ∈ h.divisors, ∑ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
       ∑ r ∈ (Finset.Icc 1 (weilDivisorLimit M h g)).filter (fun r => r.Coprime a), F g a r‖
      ≤ 4*h.divisors.card*(20*M)*B := by
  have hgBound (g : ℕ) (hg : g ∈ h.divisors) :
      let I := Finset.Icc 1 (weilDivisorLimit M h g)
      ‖∑ a ∈ I, ∑ r ∈ I.filter (fun r => r.Coprime a), F g a r‖ ≤ 20*M*B := by
    let L := weilDivisorLimit M h g
    let I := Finset.Icc 1 L
    have cardI : I.card = L := by simp [I,Nat.card_Icc]
    have inner (a : ℕ) (ha : a ∈ I) :
        ‖∑ r ∈ I.filter (fun r => r.Coprime a), F g a r‖ ≤ (L:ℝ)*B := by
      refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun r hr => hb g hg a ha r hr)).trans ?_)
      simp only [Finset.sum_const,nsmul_eq_mul]
      have hcard : (I.filter (fun r => r.Coprime a)).card ≤ L := cardI ▸ Finset.card_filter_le ..
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum inner).trans ?_)
    change (∑ _a ∈ I, (L:ℝ)*B) ≤ 20*M*B
    simp only [Finset.sum_const,nsmul_eq_mul,cardI]
    rw [← mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right (divisor_range_cost hM hh (Nat.pos_of_mem_divisors hg)).1 hB
  rw [norm_mul]
  have hc : ‖(4:ℂ)‖ = 4 := by norm_num
  rw [hc]
  calc _ ≤ 4*(∑ _g ∈ h.divisors, 20*M*B) :=
         mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum hgBound)) (by norm_num)
       _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

set_option maxHeartbeats 800000 in
/-- The tail of the original complete nonzero Poisson term summed over every
divisor and primitive divisor pair costs O_h(B) at the finite cutoff. -/
theorem doublePoisson_longitudinal_truncation {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (h : ℕ) {M Δ B : ℝ}, 1 ≤ Δ → Δ ≤ M → (h:ℝ) ≤ M → 0 ≤ B →
      ∀ (W : ℝ → ℂ), ContDiff ℝ ∞ W → (∀ x ∉ Icc (M/2) (4*M), W x = 0) →
      W =ᶠ[𝓝 (M/2)] 0 → W =ᶠ[𝓝 (4*M)] 0 →
      (∀ i ≤ N+2, ∀ x ∈ Icc (M/2) (4*M), Δ^i*‖iteratedDeriv i W x‖ ≤ B) →
      ∀ H : ℕ → ℕ → ℕ → ℝ, (∀ g a r, 0 < g → 0 < a → 0 < r →
        0 < H g a r ∧ (weilAPModulus g a r:ℝ)/(2*Real.pi*Δ)*M^η ≤ H g a r) →
      ‖doublePoissonNonzeroSum h M 0 W - finiteLongitudinalSum h M W H‖ ≤
        128000*h.divisors.card*C*B*reciprocalSquareMass := by
  obtain ⟨N,hN⟩ := choose_tail_order hη
  obtain ⟨C,hC,hcut⟩ := uniform_arithmetic_truncation N
  refine ⟨N,C,hC,?_⟩
  intro h M Δ B hΔ hΔM hh hB W hW hs hL hR hJ H hH
  have hM := hΔ.trans hΔM
  have hM0 := one_pos.trans_le hM
  have hΔ0 := one_pos.trans_le hΔ
  have hZ : 0 ≤ reciprocalSquareMass := tsum_nonneg fun k : ℤ => inv_nonneg.mpr (sq_nonneg _)
  let F (g a r : ℕ) := weilAPFourierTerm h g a r M 0 W
  let T (g a r : ℕ) := ((weilAPModulus g a r:ℝ)⁻¹:ℂ) *
    ((∑' k : ℤ, if k=0 then 0 else F g a r k) -
      ∑ k ∈ (Finset.Icc (-⌊H g a r⌋) ⌊H g a r⌋).erase (0:ℤ), F g a r k)
  have hpair : ∀ g ∈ h.divisors, ∀ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
      ∀ r ∈ (Finset.Icc 1 (weilDivisorLimit M h g)).filter (fun r => r.Coprime a),
      ‖T g a r‖ ≤ 1600*(C*B)*reciprocalSquareMass/M := by
    intro g hg a ha r hr
    have hg0 := Nat.pos_of_mem_divisors hg
    obtain ⟨ha0,ha'⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hr0,hr'⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
    obtain ⟨hpos,hhcut⟩ := hH g a r hg0 ha0 hr0
    have hq : 0 < weilAPModulus g a r := by unfold weilAPModulus; positivity
    have ht := hcut h g a r hΔ0 hΔM hh hg0 ha0 hr0 hB hpos W hW hs hL hR hJ
    have hcost := one_progression_cost hM hΔ (by exact_mod_cast hq : (1:ℝ) ≤ weilAPModulus g a r)
      ((divisor_range_cost hM hh hg0).2 a ha' r hr') (mul_nonneg hC.le hB) hpos hZ N
      (hN hM (by positivity) hpos hhcut)
    simp only [T,F,mul_sub,Finset.mul_sum,Complex.ofReal_natCast]
    exact ht.trans hcost
  have htot := divisor_pair_sum_bound h M hM hh T _ (by positivity) hpair
  have he : doublePoissonNonzeroSum h M 0 W - finiteLongitudinalSum h M W H =
      4 * ∑ g ∈ h.divisors, ∑ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
       ∑ r ∈ (Finset.Icc 1 (weilDivisorLimit M h g)).filter (fun r => r.Coprime a), T g a r := by
    simp only [doublePoissonNonzeroSum,finiteLongitudinalSum,weilPrimitiveSum,T,F,mul_sub,Finset.sum_sub_distrib,Complex.ofReal_inv]
  rw [he]
  refine htot.trans_eq ?_
  field_simp [hM0.ne']
  <;> ring
end
end DiAdditiveResearch.Arithmetic
end
