import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part027
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part026

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979
open scoped ContDiff Topology
noncomputable section
open private HeathBrown1979.wmKernel_smooth from Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorWeilMain in
theorem radialDual_integrable (W : ℝ → ℂ) (hW : ContDiff ℝ 2 W) (h g a : ℕ)
    (hg : 0 < g) (ha : 0 < a) {M R : ℝ} (hM : 0 < M) (hR : 0 < R) (k : ℤ)
    (hs : ∀ x ∉ Icc (M/2) (4*M), W x = 0) :
    IntervalIntegrable (fun x => radialDual W h g a k R x) volume (M/2) (4*M) := by
  let I := (Finset.Icc 1 (weilDivisorLimit M h g)).filter (fun r => r.Coprime a)
  let F (r : ℕ) (x : ℝ) := eC (-(k:ℝ)*((h/g:ℕ):ℝ)*((r:ZMod a)⁻¹).val/a) *
      ((radialTest ((r:ℝ)/R) * deriv (weilAPKernel W 0 h g a r) x) * eC (-((k:ℝ)*x/weilAPModulus g a r)))
  have hF (r : ℕ) (hr : r ∈ I) : Continuous (F r) := by
    have hr0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hK := (HeathBrown1979.wmKernel_smooth (h:=h) (γ:=0) hM hg ha hr0 hW hs).continuous_deriv (by norm_num)
    have he : Continuous (fun x : ℝ => eC (-((k:ℝ)*x/weilAPModulus g a r))) := by unfold eC; fun_prop
    exact continuous_const.mul ((continuous_const.mul hK).mul he)
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by linarith)]
  apply (continuous_finsetSum I hF).continuousOn.congr
  intro x hx
  exact (original_radial_completion hM hR hx W (hW.of_le (by norm_num)) h g a hg ha k).symm

theorem integrate_uniform_tail {M E : ℝ} (hM : 0 < M) (F G : ℝ → ℂ)
    (hf : IntervalIntegrable F volume (M/2) (4*M)) (hg : IntervalIntegrable G volume (M/2) (4*M))
    (hE : 0 ≤ E) (hbd : ∀ x ∈ Icc (M/2) (4*M), ‖F x-G x‖ ≤ E) :
    ‖(∫ x in (M/2)..(4*M), F x)-(∫ x in (M/2)..(4*M), G x)‖ ≤ 4*M*E := by
  rw [← intervalIntegral.integral_sub hf hg]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a:=M/2) (b:=4*M) (C:=E)
    (f:=fun x => F x-G x) (by intro x hx; rw [Set.uIoc_of_le (by linarith)] at hx; exact hbd x ⟨hx.1.le,hx.2⟩)
  exact H.trans (by rw [abs_of_nonneg (by linarith : 0 ≤ 4*M-M/2)]; nlinarith [mul_nonneg hE hM.le])
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979
noncomputable section

set_option maxHeartbeats 550000 in
theorem radialWeight_norm_le (i : ℕ) (x : ℝ) : ‖(radialWeight i x:ℂ)‖ ≤ 1 := by
  unfold radialWeight
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (radialWindow_nonneg _)]
  exact (sub_le_self _ (w0_nonneg _)).trans (w0_le_one _)

set_option maxHeartbeats 550000 in
theorem freq_coefficient_norm {H : ℝ} {k : ℤ} (hk : k ∈ boxFrequencies H) :
    ‖(2*(Real.pi:ℂ)*Complex.I*k)⁻¹‖ ≤ 1 := by
  have hne := (Finset.mem_erase.mp hk).1
  have hk1 : 1 ≤ |k| := by
    rcases le_or_gt k 0 with h | h
    · rw [abs_of_nonpos h]; omega
    · rw [abs_of_pos h]; omega
  have hp : 1 ≤ |(k:ℝ)| := by exact_mod_cast hk1
  rw [norm_inv,norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,Complex.norm_intCast]
  apply inv_le_one_of_one_le₀
  norm_num only [Complex.norm_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left hp Real.pi_pos.le,Real.pi_gt_three]

set_option maxHeartbeats 550000 in
theorem frequency_count {H : ℝ} (hH : 1 ≤ H) : ((boxFrequencies H).card:ℝ) ≤ 2*H+1 := by
  have hf : 0 ≤ ⌊H⌋ := Int.floor_nonneg.mpr (by linarith)
  have he : (boxFrequencies H).card ≤ (Finset.Icc (-⌊H⌋) ⌊H⌋).card := Finset.card_erase_le
  rw [Int.card_Icc] at he
  have hc : ((boxFrequencies H).card:ℤ) ≤ ⌊H⌋+1-(-⌊H⌋) := by
    exact_mod_cast (show ((boxFrequencies H).card:ℤ) ≤ _ from
      (Int.ofNat_le.mpr he).trans_eq (Int.toNat_of_nonneg (by omega)))
  have hh : ((boxFrequencies H).card:ℝ) ≤ (⌊H⌋:ℝ)+1-(-((⌊H⌋:ℤ):ℝ)) := by exact_mod_cast hc
  linarith [Int.floor_le H]

set_option maxHeartbeats 550000 in
theorem dual_box_counts {M Δ η : ℝ} (hM : 1 ≤ M) (hΔ : 1 ≤ Δ) (hη : η ≤ 1)
    {h g : ℕ} (hh : (h:ℝ) ≤ M) (hg : 0 < g) (hg' : (g:ℝ) ≤ M) :
    let L := weilDivisorLimit M h g
    (L:ℝ) ≤ 20*M ∧ ((radialGrid L).card:ℝ) ≤ 484*M^2 ∧
      ∀ s ∈ radialGrid L, ((boxFrequencies (gridCutoff M Δ η g s)).card:ℝ) ≤ 15000*M^4 := by
  let L := weilDivisorLimit M h g
  have hsq := (divisor_range_cost hM hh hg).1
  have hL : (L:ℝ) ≤ 20*M := by
    have he : L ≤ L^2 := by cases L <;> simp [pow_two]
    exact (by exact_mod_cast he : (L:ℝ) ≤ (L:ℝ)^2).trans hsq
  refine ⟨hL,?_,?_⟩
  · simp only [radialGrid,Finset.card_product,radialScales,Finset.card_range]
    push_cast
    have hj : (Nat.log 2 L:ℝ) ≤ L := by exact_mod_cast Nat.log_le_self 2 L
    have hlog : (Nat.log 2 L:ℝ)+2 ≤ 22*M := by linarith
    calc _ ≤ (22*M)*(22*M) := mul_le_mul hlog hlog (by positivity) (by positivity)
         _ = _ := by ring
  · intro s hs
    have hs' := Finset.mem_product.mp hs
    have hsc (j : ℕ) (hj : j ∈ radialScales L) : 2*(2:ℝ)^j ≤ 84*M := by
      have H := (box_scale_size hj).2
      push_cast at H
      linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le hM hη
    rw [Real.rpow_one] at hpow
    have hden : 1 ≤ 2*Real.pi*Δ := by
      calc 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
           _ ≤ _ := le_mul_of_one_le_right (by positivity) hΔ
    have hM4 : 1 ≤ M^4 := one_le_pow₀ hM
    have Hle : gridCutoff M Δ η g s ≤ 7056*M^4 := by
      apply max_le (by linarith) _
      calc _ ≤ ((g:ℝ)*(2*2^s.1)*(2*2^s.2))*M^η :=
             mul_le_mul_of_nonneg_right (div_le_self (by positivity) hden) (by positivity)
           _ ≤ M*(84*M)*(84*M)*M := mul_le_mul (mul_le_mul (mul_le_mul hg' (hsc _ hs'.1) (by positivity) (zero_le_one.trans hM)) (hsc _ hs'.2) (by positivity) (by positivity)) hpow (by positivity) (by positivity)
           _ = _ := by ring
    exact (frequency_count (H:=gridCutoff M Δ η g s) (le_max_left ..)).trans (by linarith)
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Real Complex Set MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary DiAdditiveResearch.Signed
open scoped ComplexConjugate
noncomputable section

set_option maxHeartbeats 700000 in
def modeAt (W : ℝ → ℂ) (h g a : ℕ) (k l : ℤ) (R x : ℝ) : ℂ :=
  if ha : a=0 then 0 else letI : NeZero a := ⟨ha⟩; dualMode W h g a k l R x

set_option maxHeartbeats 700000 in
theorem positive_density_formula (a : ℕ) [NeZero a] (p q : ℤ) :
    conj (klDensity p q a) = (a:ℂ)⁻¹*conj (signedKl a p q) := by
  cases a with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ a => simp [klDensity,map_div₀,div_eq_mul_inv,mul_comm]

set_option maxHeartbeats 700000 in
theorem norm_slice_coeffs :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (W : ℝ → ℂ) (h g : ℕ) (R x r : ℝ), 0 < x →
      ‖sliceCoeff W g R x r‖+‖sliceCoeffDeriv W h g R x r‖ ≤
        D*(‖deriv W x‖ + ‖W x‖/x) := by
  obtain ⟨K,hK,hbd⟩ := w0_iteratedDeriv_bound 1
  refine ⟨K+2,by positivity,?_⟩
  intro W h g R x r hx
  let u := r/R
  let y := Real.log (((g:ℝ)*R)^2/x)+2*Real.log u
  have hT : ‖radialTest u‖ ≤ 1 := by simpa [radialTest,radialWeight] using radialWeight_norm_le 0 u
  have h0 : ‖(w0 y:ℂ)‖ ≤ 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg (w0_nonneg y)] using w0_le_one y
  have h1 : ‖((deriv w0 y:ℝ):ℂ)‖ ≤ K := by simpa [Real.norm_eq_abs,iteratedDeriv_one] using hbd y
  have hR0 : ‖radialSlice w0 g R x r‖ ≤ 1 := by
    change ‖radialTest u * (w0 y:ℝ)‖ ≤ 1
    rw [norm_mul]; exact (mul_le_mul hT h0 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hR1 : ‖radialSlice (deriv w0) g R x r‖ ≤ K := by
    change ‖radialTest u * (deriv w0 y:ℝ)‖ ≤ K
    rw [norm_mul]; exact (mul_le_mul hT h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hx' : 0 < x+h := by positivity
  have hW : ‖W x/((x+h:ℝ):ℂ)‖ ≤ ‖W x‖/x := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx']
    exact div_le_div_of_nonneg_left (norm_nonneg _) hx (by linarith [Nat.cast_nonneg (α:=ℝ) h])
  unfold sliceCoeff sliceCoeffDeriv
  refine (add_le_add (norm_sub_le (deriv W x * radialSlice w0 g R x r) (W x/(x:ℂ)*radialSlice (deriv w0) g R x r)) (le_refl _)).trans ?_
  simp only [norm_mul,norm_neg,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] 
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx'] at hW
  have h₁ := mul_le_mul_of_nonneg_left hR0 (norm_nonneg (deriv W x))
  have h₂ := mul_le_mul_of_nonneg_left hR1 (div_nonneg (norm_nonneg (W x)) hx.le)
  have h₃ := mul_le_mul hW hR0 (norm_nonneg _) (div_nonneg (norm_nonneg (W x)) hx.le)
  rw [abs_of_pos hx']
  nlinarith only [h₁,h₂,h₃,mul_nonneg hK.le (norm_nonneg (deriv W x)),norm_nonneg (deriv W x),div_nonneg (norm_nonneg (W x)) hx.le]

set_option maxHeartbeats 700000 in
theorem original_weak_modulus_block {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 1 W → ∀ (h g i N : ℕ) (k l : ℤ) (M R x : ℝ),
      0 < g → 1 ≤ N → 0 < M → 0 < R → x ∈ Icc (M/2) (4*M) → k*((h/g:ℕ):ℤ) ≠ 0 → l ≠ 0 →
      let p := k*((h/g:ℕ):ℤ)
      let Z := boxOscillation M (2^i) R g k l
      ‖∑ a ∈ Finset.Icc 1 N, (radialWeight i a:ℂ)*modeAt W h g a k l R x‖ ≤
        C*((p.natAbs:ℝ)*l.natAbs)^3*(N:ℝ)^(1/6+ε)*R*(1+Z)*(‖deriv W x‖+‖W x‖/x) := by
  obtain ⟨B,hB,H⟩ := boundary_modulus_sieve hε
  obtain ⟨D,hD,T⟩ := norm_slice_coeffs
  refine ⟨48*B*D,by positivity,?_⟩
  intro W hW h g i N k l M R x hg hN hM hR hx hp hl
  let p := k*((h/g:ℕ):ℤ)
  let Z := boxOscillation M (2^i) R g k l
  let U := ((p.natAbs:ℝ)*l.natAbs)^3*(N:ℝ)^(1/6+ε)
  let V := ‖deriv W x‖+‖W x‖/x
  have hx0 : 0 < x := by linarith [hx.1]
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hZ : 0 ≤ Z := (show 0 ≤ |(k:ℝ)| * M/((g:ℝ)*2^i*R) by positivity).trans (le_max_left ..)
  let F (a : ℕ) (r : ℝ) := conj (klDensity p l a) * ((radialWeight i a:ℂ)*radialBoundary W h g a R x r *
    eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(l:ℝ)*r/(a:ℝ)))
  have hi (a : ℕ) (_ha : a ∈ Finset.Icc 1 N) : IntervalIntegrable (F a) volume (R/2) (4*R) := by
    apply ContinuousOn.intervalIntegrable
    intro r hr
    rw [uIcc_of_le (by linarith : R/2 ≤ 4*R)] at hr
    have hr0 : r ≠ 0 := ne_of_gt (by linarith [hr.1])
    have hb := (radialBoundary_smooth W h g a R x).continuous.continuousAt (x:=r)
    dsimp only [F,eC]
    fun_prop (disch := assumption)
  have eq (a : ℕ) (ha : a ∈ Finset.Icc 1 N) :
      (radialWeight i a:ℂ)*modeAt W h g a k l R x = ∫ r in R/2..4*R, F a r := by
    have ha' := (Finset.mem_Icc.mp ha).1
    letI : NeZero a := ⟨by omega⟩
    simp only [modeAt,dif_neg (NeZero.ne a),dualMode]
    rw [← positive_density_formula,← mul_assoc,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro r _
    dsimp only [F,p];ring
  have hb (r : ℝ) (hr : r ∈ Icc (R/2) (4*R)) :
      ‖∑ a ∈ Finset.Icc 1 N, F a r‖ ≤ (D*V)*(B*U*(12*(1+Z))) := by
    have hr0 : 0 < r := by linarith [hr.1]
    have raw := H W hW h g i N k l R x r hg hN hx0 hr0 hp hl
    have phase := physical_small_box_phase (A:=((2^i:ℕ):ℝ)) hM.le (by positivity) hR hg (k:=k) (l:=l) hx hr
    simp only [Nat.cast_pow,Nat.cast_ofNat] at phase
    have hw : |weakPhase g (2^i) k l x r| ≤ 12*Z := by simpa only [weakPhase,Nat.cast_pow,Nat.cast_ofNat] using phase
    exact raw.trans (mul_le_mul (T W h g R x r hx0)
      ((mul_le_mul_of_nonneg_left (show 1+|weakPhase g (2^i) k l x r| ≤ 12*(1+Z) by linarith) (by positivity : 0 ≤ B*((p.natAbs:ℝ)*l.natAbs)^3*(N:ℝ)^(1/6+ε))).trans_eq (by dsimp only [U];ring))
      (by positivity) (mul_nonneg hD hV))
  rw [Finset.sum_congr rfl eq,← intervalIntegral.integral_finsetSum hi]
  have ans := intervalIntegral.norm_integral_le_of_norm_le_const (a:=R/2) (b:=4*R) (C:=(D*V)*(B*U*(12*(1+Z))))
    (f:=fun r => ∑ a ∈ Finset.Icc 1 N, F a r) (by intro r hr; rw [uIoc_of_le (by linarith)] at hr; exact hb r ⟨hr.1.le,hr.2⟩)
  rw [abs_of_nonneg (by linarith : 0 ≤ 4*R-R/2)] at ans
  refine ans.trans ?_
  change _ ≤ 48*B*D*((p.natAbs:ℝ)*l.natAbs)^3*(N:ℝ)^(1/6+ε)*R*(1+Z)*V
  calc _ ≤ (D*V)*(B*U*(12*(1+Z)))*(4*R) := by gcongr; linarith
       _ = _ := by dsimp only [U];ring
end
end DiAdditiveResearch.Arithmetic
end
