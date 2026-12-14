import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part032

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary DiAdditiveResearch.Signed
open scoped ComplexConjugate
noncomputable section

theorem zero_density_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ), p ≠ 0 → ∀ (N : ℕ), 1 ≤ N →
      ∑ a ∈ Finset.Icc 1 N, ‖klDensity p 0 a‖ ≤ C*p.natAbs*(N:ℝ)^(1/6:ℝ) := by
  obtain ⟨D,hD,H⟩ := InverseCompletion.farey_divisors_card_le_rpow (1/12) (by norm_num)
  refine ⟨13*D,by positivity,?_⟩
  intro p hp N hN
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have np : 0 < (N:ℝ) := zero_lt_one.trans_le n1
  have hK := Real.one_le_rpow n1 (by norm_num : 0 ≤ (1/12:ℝ))
  let K := D*(N:ℝ)^(1/12:ℝ)*(p.natAbs:ℝ)
  have hk : 0 ≤ K := by dsimp only [K]; positivity
  have each (a : ℕ) (ha : a ∈ Finset.Icc 1 N) : ‖klDensity p 0 a‖ ≤ K*(1/(a:ℝ)) := by
    obtain ⟨ha0,haN⟩ := Finset.mem_Icc.mp ha
    letI : NeZero a := ⟨by omega⟩
    have hm := norm_kloostermanSum_zero_left_le a p
    rw [poisson_kl_signed] at hm
    have hdiv := (H a ha0).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast haN : (a:ℝ) ≤ N) (by norm_num : 0 ≤ (1/12:ℝ))) (by linarith : 0 ≤ D))
    have hgcd : (p.natAbs.gcd a:ℝ) ≤ p.natAbs := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hp)) (Nat.gcd_dvd_left ..)
    have hs : ‖signedKl a p 0‖ ≤ K := hm.trans (mul_le_mul hdiv hgcd (by positivity) (by positivity))
    have he := congrArg norm (positive_density_formula a p 0)
    simp only [RCLike.norm_conj,norm_mul,norm_inv,Complex.norm_natCast] at he
    rw [he]
    simpa only [one_div,mul_comm (a:ℝ)⁻¹ _] using mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr (Nat.cast_nonneg a))
  have hh := InverseCompletion.sum_inv_Icc_le_log_add_one N hN
  have hlog := Real.log_le_rpow_div (Nat.cast_nonneg N) (by norm_num : 0 < (1/12:ℝ))
  have hb : Real.log (N:ℝ)+1 ≤ 13*(N:ℝ)^(1/12:ℝ) := by linarith only [hlog,hK]
  apply (Finset.sum_le_sum each).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (hh.trans hb) hk).trans_eq
  dsimp only [K]
  rw [show (1/6:ℝ)=1/12+1/12 by norm_num, Real.rpow_add np]
  ring

theorem norm_modulus_profiles :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f ∈ ({w0,deriv w0} : Set (ℝ → ℝ)), ∀ L v t : ℝ, ‖modulusProfile f L v t‖ ≤ B := by
  obtain ⟨K,hK,hder⟩ := w0_iteratedDeriv_bound 1
  refine ⟨K+1,by positivity,?_⟩
  intro f hf L v t
  have hT : ‖radialTest t‖ ≤ 1 := by simpa [radialTest,radialWeight] using radialWeight_norm_le 0 t
  simp only [modulusProfile,logWindow,norm_mul,norm_eC,mul_one]
  have hval (y : ℝ) : ‖(f y:ℂ)‖ ≤ K+1 := by
    rcases hf with he | he
    · subst f
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (w0_nonneg y)]
      linarith only [w0_le_one y,hK]
    · change f = deriv w0 at he
      subst f
      have hh := hder y
      simp only [iteratedDeriv_one] at hh
      exact (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hh : ‖((deriv w0 y:ℝ):ℂ)‖ ≤ K).trans (by linarith)
  exact (mul_le_mul hT (hval _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem radial_weight_budget :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 1 W → ∀ (h g a i : ℕ) (k l : ℤ) (R x r : ℝ),
      0 < g → 0 < a → 0 < x → 0 < r →
      ‖(radialWeight i a:ℂ) * radialBoundary W h g a R x r *
         eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(l:ℝ)*r/(a:ℝ))‖ ≤ C*(‖deriv W x‖+‖W x‖/x) := by
  obtain ⟨B,hB,HB⟩ := norm_modulus_profiles
  obtain ⟨D,hD,HD⟩ := norm_slice_coeffs
  refine ⟨B*D,by positivity,?_⟩
  intro W hW h g a i k l R x r hg ha hx hr
  rw [boundary_modulus_weights W hW h g a i k l hg ha hx hr]
  apply (norm_add_le ..).trans
  simp only [norm_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left (HB w0 (by simp) _ _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (HB (deriv w0) (by simp) _ _ _) (norm_nonneg _))).trans
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_right (HD W h g R x r hx) hB).trans_eq (by ring)
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Signed
open scoped ComplexConjugate
noncomputable section

def cutoffVariation (W : ℝ → ℂ) (M : ℝ) := ∫ x in (M/2)..(4*M), ‖deriv W x‖+‖W x‖/x
theorem cutoffVariation_nonneg (W : ℝ → ℂ) {M : ℝ} (hm : 0 ≤ M) : 0 ≤ cutoffVariation W M :=
  intervalIntegral.integral_nonneg (by linarith) (fun x hx => add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (by linarith [hx.1])))

theorem integrated_zero_frequency :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W → ∀ (h g i N : ℕ) (k : ℤ) (M R : ℝ),
      0 < g → 1 ≤ N → 0 < M → 0 < R → k*((h/g:ℕ):ℤ) ≠ 0 →
      ‖frequencyBlock W h g i N M R k 0‖ ≤ C*(k*((h/g:ℕ):ℤ)).natAbs*(N:ℝ)^(1/6:ℝ)*R*cutoffVariation W M := by
  obtain ⟨D,hD,T⟩ := radial_weight_budget
  obtain ⟨C,hC,H⟩ := zero_density_mass
  refine ⟨4*D*C,by positivity,?_⟩
  intro W hW h g i N k M R hg hN hm hR hkp
  let p := k*((h/g:ℕ):ℤ)
  let V (x:ℝ) := ‖deriv W x‖+‖W x‖/x
  let B := 4*D*C*(p.natAbs:ℝ)*(N:ℝ)^(1/6:ℝ)*R
  let S := Finset.Icc 1 N
  let F (x:ℝ) := ∑ a ∈ S, (radialWeight i a:ℂ)*modeAt W h g a k 0 R x
  have hval (x : ℝ) (hx : x ∈ Icc (M/2) (4*M)) : ‖F x‖ ≤ B*V x := by
    have hx0 : 0 < x := by linarith [hx.1]
    have hV : 0 ≤ V x := by dsimp only [V]; positivity
    have each (a : ℕ) (ha : a ∈ S) :
        ‖(radialWeight i a:ℂ)*modeAt W h g a k 0 R x‖ ≤ ‖klDensity p 0 a‖*(D*V x*(4*R)) := by
      have ha0 : 0 < a := (Finset.mem_Icc.mp ha).1
      letI : NeZero a := ⟨ha0.ne'⟩
      let J (r:ℝ) := (radialWeight i a:ℂ)*radialBoundary W h g a R x r*eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(0:ℝ)*r/a)
      have e : (radialWeight i a:ℂ)*modeAt W h g a k 0 R x = conj (klDensity p 0 a)*∫r in R/2..4*R,J r := by
        simp only [modeAt,dif_neg ha0.ne',dualMode,Int.cast_zero,← positive_density_formula]
        rw [← mul_assoc,mul_comm (radialWeight i a:ℂ),mul_assoc,← intervalIntegral.integral_const_mul]
        apply congrArg (fun z : ℂ => conj (klDensity p 0 a)*z)
        apply intervalIntegral.integral_congr;intro r _; dsimp only [J];ring
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a:=R/2) (b:=4*R) (f:=J) (C:=D*V x)
        (by intro r hr; rw [uIoc_of_le (by linarith)] at hr
            simpa only [J,Int.cast_zero] using T W (hW.of_le (by norm_num)) h g a i k 0 R x r hg ha0 hx0 (by linarith [hr.1]))
      rw [abs_of_nonneg (by linarith : 0 ≤ 4*R-R/2)] at hb
      rw [e,norm_mul,RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hD hV))) (norm_nonneg _)
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum each).trans
    rw [← Finset.sum_mul]
    apply (mul_le_mul_of_nonneg_right (H p hkp N hN) (by positivity : 0 ≤ D*V x*(4*R))).trans_eq
    dsimp only [B];ring
  have hab : M/2 ≤ 4*M := by linarith
  have hiV : IntervalIntegrable V volume (M/2) (4*M) :=
    (((hW.continuous_deriv (by norm_num)).norm.continuousOn).add (hW.continuous.norm.continuousOn.div continuousOn_id
      (fun x hx => ne_of_gt (by linarith [hx.1] : 0 < x)))).intervalIntegrable_of_Icc hab
  have hF : IntervalIntegrable F volume (M/2) (4*M) := by
    have hs := IntervalIntegrable.sum S (fun a ha =>
      (modeAt_integrable W hW h g a hg (Finset.mem_Icc.mp ha).1 hm hR k 0).const_mul (radialWeight i a:ℂ))
    have equ : F = ∑ a ∈ S, (fun x => (radialWeight i a:ℂ)*modeAt W h g a k 0 R x) := by
      funext x; simp only [F,Finset.sum_apply]
    rw [equ]; exact hs
  change ‖∫ x in (M/2)..(4*M), F x‖ ≤ B*∫ x in (M/2)..(4*M),V x
  rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.norm_integral_le_integral_norm hab).trans (intervalIntegral.integral_mono_on hab
    hF.norm (hiV.const_mul B) hval)
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979
noncomputable section

set_option maxHeartbeats 650000 in
def smallZeroMode (M T : ℝ) (g : ℕ) (s : ℕ × ℕ) (k l : ℤ) :=
  l = 0 ∧ boxOscillation M (2^s.1) (2^s.2) g k 0 ≤ T

open Classical in
set_option maxHeartbeats 650000 in
def smallZeroFrequencies (H M T : ℝ) (g : ℕ) (s : ℕ × ℕ) :=
  (boxFrequencies H).filter (fun k => boxOscillation M (2^s.1) (2^s.2) g k 0 ≤ T)

set_option maxHeartbeats 650000 in
theorem small_zero_eq (W : ℝ → ℂ) (h : ℕ) (M Δ η T : ℝ) :
    modePortion W h M Δ η (smallZeroMode M T) = 4*∑ g ∈ h.divisors,
      ∑ s ∈ radialGrid (weilDivisorLimit M h g), ∑ k ∈ smallZeroFrequencies (gridCutoff M Δ η g s) M T g s,
        (2*(Real.pi:ℂ)*I*k)⁻¹*frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k 0 := by
  classical
  unfold modePortion
  apply congrArg (fun z : ℂ => 4*z)
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun s _ => ?_
  rw [smallZeroFrequencies,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  let Y := transverseCutoff M η (2^s.2) g s.1 k
  have hz : 0 ≤ ⌊Y⌋ := Int.floor_nonneg.mpr (zero_le_one.trans (le_max_left ..))
  by_cases hsm : boxOscillation M (2^s.1) (2^s.2) g k 0 ≤ T
  · have eq : (Finset.Icc (-⌊Y⌋) ⌊Y⌋).filter (smallZeroMode M T g s k) = {0} := by
      ext l
      simp only [Finset.mem_filter,Finset.mem_Icc,smallZeroMode,Finset.mem_singleton]
      exact ⟨fun x => x.2.1,fun hl => ⟨by subst l;omega,hl,hsm⟩⟩
    rw [if_pos hsm,eq,Finset.sum_singleton]
  · have eq : (Finset.Icc (-⌊Y⌋) ⌊Y⌋).filter (smallZeroMode M T g s k) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun l hl => hsm (Finset.mem_filter.mp hl).2.2)
    rw [if_neg hsm,eq,Finset.sum_empty,mul_zero]

set_option maxHeartbeats 650000 in
theorem true_small_zero_portion {ν : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1/300) (h : ℕ) (hh : 1 ≤ h) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W → ∀ (M Δ η : ℝ), 1 ≤ M → (h:ℝ) ≤ M →
      ‖modePortion W h M Δ η (smallZeroMode M (M^ν))‖ ≤ D*M^(2/3:ℝ)*cutoffVariation W M := by
  classical
  obtain ⟨C,hC,H⟩ := integrated_zero_frequency
  obtain ⟨G,hG,HG⟩ := radial_grid_log_budget hν
  let b (g : ℕ) := 401*200*C*(g:ℝ)^2*((h/g:ℕ):ℝ)
  refine ⟨4*225*G*(∑ g ∈ h.divisors,b g),by dsimp only [b]; positivity,?_⟩
  intro W hW M Δ η hM hhm
  let T := M^ν
  have hT : 1 ≤ T := Real.one_le_rpow hM hν.le
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hm := zero_lt_one.trans_le hM
  let V := cutoffVariation W M
  have hV : 0 ≤ V := cutoffVariation_nonneg W hm.le
  let K (g : ℕ) (s : ℕ × ℕ) := smallZeroFrequencies (gridCutoff M Δ η g s) M T g s
  have row (g : ℕ) (hg : g ∈ h.divisors) :
      ‖∑ s ∈ radialGrid (weilDivisorLimit M h g), ∑ k ∈ K g s, (2*(Real.pi:ℂ)*I*k)⁻¹*
        frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k 0‖ ≤
        225*G*b g*M^(2/3:ℝ)*V := by
    let N := weilDivisorLimit M h g
    have hg0 := Nat.pos_of_mem_divisors hg
    have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg0
    have hb : 0 ≤ b g := by dsimp only [b];positivity
    have hsq : (N:ℝ)^2 ≤ 20*M := (divisor_range_cost hM hhm hg0).1
    by_cases hn : 1 ≤ N
    · have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hn
      have hN : (N:ℝ) ≤ 20*M := by nlinarith [sq_nonneg ((N:ℝ)-1)]
      let E := b g*225*M^(2/3:ℝ)*V/T^2
      have hE : 0 ≤ E := by dsimp only [E]; positivity
      have col (s : ℕ × ℕ) (hs : s ∈ radialGrid N) :
          ‖∑ k ∈ K g s, (2*(Real.pi:ℂ)*I*k)⁻¹*frequencyBlock W h g s.1 N M (2^s.2) k 0‖ ≤ E := by
        let R := (2:ℝ)^s.2
        let P := 200*(g:ℝ)*T
        have hp : 0 ≤ P := by dsimp [P];positivity
        have hf (k : ℤ) (hk : k ∈ K g s) : |(k:ℝ)| ≤ P :=
          (small_box_frequencies hm (by positivity) (by positivity) hg0 ht.le
            (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1 (actual_box_scales hM hhm hg0 hs).1
            (actual_box_scales hM hhm hg0 hs).2.2 (Finset.mem_filter.mp hk).2).1
        have hcard := frequency_set_count (K g s) hp hf
        have hcard' : ((K g s).card:ℝ) ≤ 401*(g:ℝ)*T := hcard.trans (by dsimp only [P];nlinarith only [one_le_mul_of_one_le_of_one_le hg1 hT])
        let D := C*(P*((h/g:ℕ):ℝ))*(N:ℝ)^(1/6:ℝ)*R*V
        have hD : 0 ≤ D := by dsimp only [D,R];positivity
        have each (k : ℤ) (hk : k ∈ K g s) :
            ‖(2*(Real.pi:ℂ)*I*k)⁻¹*frequencyBlock W h g s.1 N M R k 0‖ ≤ D := by
          have kn := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
          have hgd : 1 ≤ h/g := Nat.div_pos (Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hg)) hg0
          have kp : k*((h/g:ℕ):ℤ) ≠ 0 := mul_ne_zero kn (by exact_mod_cast (show h/g ≠ 0 by omega))
          have hh' := H W hW h g s.1 N k M R hg0 hn hm (by dsimp only [R];positivity) kp
          have ab (n : ℤ) : (n.natAbs:ℝ) = |(n:ℝ)| := by
            cases n with
            | ofNat t => simp [abs_of_nonneg]
            | negSucc t =>
              simp only [Int.natAbs_negSucc,Nat.cast_succ,Int.cast_negSucc]
              rw [abs_of_nonpos (by have := Nat.cast_nonneg (α:=ℝ) t; linarith)];ring
          simp only [Int.natAbs_mul,Nat.cast_mul,Int.natAbs_natCast,ab] at hh'
          rw [norm_mul]
          apply (mul_le_of_le_one_left (norm_nonneg _) (freq_coefficient_norm (Finset.mem_filter.mp hk).1)).trans
          apply hh'.trans
          dsimp only [D];gcongr
          exact hf k hk
        apply (norm_sum_le ..).trans
        apply (Finset.sum_le_sum each).trans
        simp only [Finset.sum_const,nsmul_eq_mul]
        apply (mul_le_mul_of_nonneg_right hcard' hD).trans
        have he := weak_exponent_budget hM hν' (R:=R) (X:=(N:ℝ)) (T:=T) (by dsimp [R]; positivity) (by positivity)
          (actual_box_scales hM hhm hg0 hs).2.1 (by linarith) rfl
        have hpow : (N:ℝ)^(1/6:ℝ) ≤ (N:ℝ)^(1/6+1/30:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        have hsmall := (mul_le_mul (mul_le_mul_of_nonneg_left hpow (by dsimp [R];positivity : 0 ≤ R))
          (pow_le_pow_right₀ hT (by decide : 4 ≤ 15)) (by positivity) (by dsimp [R];positivity)).trans he
        apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
        calc _ = (b g*V)*(R*(N:ℝ)^(1/6:ℝ)*T^4) := by dsimp only [D,b,P];ring
             _ ≤ _ := (mul_le_mul_of_nonneg_left hsmall (mul_nonneg hb hV)).trans_eq (by ring)
      apply (norm_sum_le ..).trans
      apply (Finset.sum_le_sum col).trans
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (HG N M hM hN) hE).trans_eq (by dsimp only [E];field_simp [ht.ne'] <;> ring)
    · have z : N = 0 := by omega
      have he (s : ℕ × ℕ) (k : ℤ) : frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k 0 = 0 := by
        change frequencyBlock W h g s.1 N M (2^s.2) k 0 = 0; simp [frequencyBlock,z]
      simp only [he,mul_zero,Finset.sum_const_zero,norm_zero];positivity
  rw [small_zero_eq,norm_mul,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum row)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum];dsimp only [V];ring
end
end DiAdditiveResearch.Arithmetic
end
