import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part034

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 Filter
open scoped Topology ContDiff ComplexConjugate
noncomputable section

set_option maxHeartbeats 800000 in
def overLong (Δ T : ℝ) (g : ℕ) (s : ℕ × ℕ) (k : ℤ) : Prop :=
  8*(g:ℝ)*(2:ℝ)^s.1*(2:ℝ)^s.2*T ≤ Δ*|(k:ℝ)|

set_option maxHeartbeats 800000 in
theorem longitudinal_block_saving {ν : ℝ} (hν : 0 < ν) (P : ℕ) :
    ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ ∞ W → ∀ (h g i j : ℕ) (k l : ℤ) (M Δ B : ℝ),
      0 < g → k ≠ 0 → 1 ≤ Δ → Δ ≤ M → (h:ℝ) ≤ M → 0 ≤ B →
      (∀ x ∉ Icc (M/2) (4*M), W x=0) → W =ᶠ[𝓝 (M/2)] 0 → W =ᶠ[𝓝 (4*M)] 0 →
      (∀ i ≤ n+1, ∀ x ∈ Icc (M/2) (4*M), Δ^i*‖iteratedDeriv i W x‖ ≤ B) →
      (i,j) ∈ radialGrid (weilDivisorLimit M h g) → overLong Δ (M^ν) g (i,j) k →
      ‖frequencyBlock W h g i (weilDivisorLimit M h g) M (2^j) k l‖ ≤ C*B/M^P := by
  obtain ⟨n,hn⟩ := exists_nat_ge (((P:ℝ)+3)/ν)
  have hn' : (P:ℝ)+3 ≤ ν*n := by simpa only [mul_comm ν (n:ℝ)] using (div_le_iff₀ hν).mp hn
  obtain ⟨D,hD,H⟩ := fixed_real_radius_decay n
  refine ⟨n,13440*D,by positivity,?_⟩
  intro W hW h g i j k l M Δ B hg hk hΔ hΔM hh hB hs hleft hright hjet hgrid hlarge
  let A := (2:ℝ)^i
  let R := (2:ℝ)^j
  let N := weilDivisorLimit M h g
  let T := M^ν
  let V := 4*M*D*B/M^(P+3)
  have hM := hΔ.trans hΔM
  have hm := zero_lt_one.trans_le hM
  have ht : 0 < T := Real.rpow_pos_of_pos hm _
  have hV : 0 ≤ V := by dsimp only [V];positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hd := zero_lt_one.trans_le hΔ
  have hk0 : 0 < |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  have hp : M^(P+3) ≤ T^n := by
    dsimp [T]
    rw [← Real.rpow_mul_natCast hm.le,← Real.rpow_natCast M (P+3)]
    apply Real.rpow_le_rpow_of_exponent_le hM;simpa using hn'
  have hsq : (N:ℝ)^2 ≤ 20*M := (divisor_range_cost hM hh hg).1
  have hN : (N:ℝ) ≤ 20*M := by
    have hb : N ≤ N^2 := by cases N <;> simp [pow_two]
    exact (by exact_mod_cast hb : (N:ℝ) ≤ (N:ℝ)^2).trans hsq
  have hR' : R ≤ 42*M := by
    have he := (box_scale_size (Finset.mem_product.mp hgrid).2).2;push_cast at he
    change R ≤ 2*((N:ℝ)+1) at he;linarith
  let Dens (a : ℕ) := (radialWeight i a:ℂ)
  let F (a : ℕ) (x : ℝ) := Dens a*modeAt W h g a k l R x
  let J (a : ℕ) (x r : ℝ) := radialBoundary W h g a R x r * eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(l:ℝ)*r/(a:ℝ))
  have each (a : ℕ) (ha : a ∈ Finset.Icc 1 N) : ‖∫ x in M/2..4*M,F a x‖ ≤ V*(4*R) := by
    have ha0 : 0 < a := (Finset.mem_Icc.mp ha).1
    letI : NeZero a := ⟨ha0.ne'⟩
    by_cases hw : radialWeight i a=0
    · simp only [F,Dens,hw,Complex.ofReal_zero,zero_mul,intervalIntegral.integral_zero,norm_zero];positivity
    have haA : (a:ℝ) ≤ 2*A := radialWeight_upper hw
    have he (r : ℝ) (hr : r ∈ Icc (R/2) (4*R)) : ‖∫ x in M/2..4*M,J a x r‖ ≤ V := by
      have hr0 : 0 < r := by linarith [hr.1]
      have hb := H h g a k l M Δ r R B hΔ hΔM hr0 hR hg ha0 hk hh hB W hW hs hleft hright hjet
      let q := (g:ℝ)*a*r
      have hq0 : 0 < q := by dsimp only [q];positivity
      have hq1 : q*T ≤ Δ*|(k:ℝ)| := by
        apply le_trans _ hlarge
        have hprod := mul_le_mul haA hr.2 hr0.le (by positivity : 0 ≤ 2*A)
        change (g:ℝ)*a*r*T ≤ 8*(g:ℝ)*A*R*T
        nlinarith only [mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ (g:ℝ)*T)]
      have hq2 : q/(2*Real.pi*Δ*|(k:ℝ)|) ≤ T⁻¹ := by
        rw [← one_div,div_le_div_iff₀ (by positivity) ht]
        have hpi : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
        nlinarith only [hq1,mul_le_mul_of_nonneg_right hpi (mul_nonneg hd.le hk0.le)]
      have hpow := pow_le_pow_left₀ (by positivity) hq2 n
      rw [inv_pow] at hpow
      have hdec := hpow.trans (inv_anti₀ (pow_pos hm _) hp)
      apply hb.trans
      dsimp only [V]
      simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hdec (by positivity : 0 ≤ 4*M*D*B)
    have hG := intervalIntegral.norm_integral_le_of_norm_le_const (a:=R/2) (b:=4*R) (C:=V)
      (f:=fun r => ∫ x in M/2..4*M,J a x r)
      (by intro r hr;rw [uIoc_of_le (by linarith)] at hr;exact he r ⟨hr.1.le,hr.2⟩)
    rw [abs_of_nonneg (by linarith : 0 ≤ 4*R-R/2)] at hG
    have hswap := actual_boundary_swap W (hW.of_le (by norm_num)) h g a hg hm hR k l
    change (∫x in M/2..4*M,∫r in R/2..4*R,J a x r) = _ at hswap
    have fmul : F a = fun x => (Dens a*((a:ℂ)⁻¹*conj (DiAdditiveResearch.Signed.signedKl a (k*((h/g:ℕ):ℤ)) l))) *
        ∫r in R/2..4*R,J a x r := by
      funext x; simp only [F,modeAt,dif_neg ha0.ne',dualMode,J];ring
    rw [fmul,intervalIntegral.integral_const_mul,hswap,norm_mul]
    have coeff := mul_le_mul (radialWeight_norm_le i a) (norm_density_kl a (k*((h/g:ℕ):ℤ)) l) (norm_nonneg _) zero_le_one
    rw [← norm_mul,one_mul] at coeff
    exact (mul_le_of_le_one_left (norm_nonneg _) coeff).trans (hG.trans (mul_le_mul_of_nonneg_left (by linarith) hV))
  have hi (a : ℕ) (ha : a ∈ Finset.Icc 1 N) := (modeAt_integrable W (hW.of_le (by norm_num)) h g a hg
    (Finset.mem_Icc.mp ha).1 hm hR k l).const_mul (Dens a)
  change ‖∫x in M/2..4*M,∑ a ∈ Finset.Icc 1 N,F a x‖ ≤ _
  rw [intervalIntegral.integral_finsetSum (f:=F) hi]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum each).trans
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  refine (mul_le_mul hN (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR' (by norm_num : 0 ≤ (4:ℝ))) hV)
    (by positivity) (by positivity)).trans_eq ?_
  dsimp only [V]
  rw [pow_add];field_simp [hm.ne'] <;> ring
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979 Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section

theorem smoothed_divisor_stationary {η δ ν : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ)
    (hν : 0 < ν) (hν' : ν ≤ 1/300) (h : ℕ) (hh : 1 ≤ h) :
    ∃ N : ℕ, ∃ C D E : ℝ, 0 < C ∧ 0 ≤ D ∧ 0 ≤ E ∧ ∀ {M Δ A B : ℝ}, 4 ≤ M →
      1 ≤ Δ → Δ ≤ M → (h:ℝ) ≤ M^(1/3:ℝ) → 0 ≤ A → 0 ≤ B →
      ∀ (W : ℝ → ℂ), ContDiff ℝ ∞ W → (∀ x ∉ Icc (M/2) (4*M), W x = 0) →
      W =ᶠ[𝓝 (M/2)] 0 → W =ᶠ[𝓝 (4*M)] 0 → (∀ x, ‖W x‖ ≤ A) →
      (∀ i ≤ N+2, ∀ x ∈ Icc (M/2) (4*M), Δ^i*‖iteratedDeriv i W x‖ ≤ B) →
      ‖(∑ m ∈ Finset.Icc 1 ⌊4*M⌋₊, ((m.divisors.card*(m+h).divisors.card:ℕ):ℂ) * W (m:ℝ)) -
        (∫ x in (M/2)..(4*M), W x * ((estermannC2 h : ℂ) * (Real.log x)^2 +
          (estermannC1 h : ℂ)*Real.log x + (estermannC0 h : ℂ))) -
        modePortion W h M Δ η (stationaryMode M (M^ν))‖ ≤
        C*A*M^(2/3+δ:ℝ) + D*(h.divisors.card:ℝ)*B + E*(M^(2/3:ℝ)*cutoffVariation W M+B) := by
  obtain ⟨N,C,D,hC,hD,H⟩ := smoothed_divisor_finite_dual hη hη1 hδ
  obtain ⟨E,hE,K⟩ := finite_stationary_reduction hν hν' h hh
  refine ⟨N,C,D,E,hC,hD,hE,?_⟩
  intro M Δ A B hM hΔ hΔM hhM hA hB W hW hs hL hR hA' hJ
  have hm1 : 1 ≤ M := by linarith
  have hh' : (h:ℝ) ≤ M := hhM.trans (by simpa only [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1/3:ℝ) ≤ 1)))
  have h₁ := H h hh hM hΔ hΔM hhM hA hB W hW hs hL hR hA' hJ
  have h₂ := K W (hW.of_le (by norm_num)) M Δ η B hΔ hΔM hη1 hh' hB
    (fun x hx => by simpa only [pow_zero,one_mul,iteratedDeriv_zero] using hJ 0 (by omega) x hx)
    (fun x hx => by simpa only [pow_one,iteratedDeriv_one] using hJ 1 (by omega) x hx)
  rw [show ∀ z f : ℂ, z-f = (z-finiteDualBoxSum h M Δ η W)+(finiteDualBoxSum h M Δ η W-f) by intros; ring]
  exact (norm_add_le ..).trans (add_le_add h₁ h₂)
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 Filter
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 550000 in
theorem sum_saved_modes (P : ℕ → ℕ × ℕ → ℤ → ℤ → Prop) (W : ℝ → ℂ) (h : ℕ)
    {D M Δ η B : ℝ} (hD : 0 ≤ D) (hΔ : 1 ≤ Δ) (hΔM : Δ ≤ M) (he : η ≤ 1) (hh : (h:ℝ) ≤ M) (hB : 0 ≤ B)
    (H : ∀ g ∈ h.divisors, ∀ s ∈ radialGrid (weilDivisorLimit M h g), ∀ k ∈ boxFrequencies (gridCutoff M Δ η g s),
      ∀ l, P g s k l → ‖frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k l‖ ≤ D*B/M^11) :
    ‖modePortion W h M Δ η P‖ ≤ (4*484*15000*1000000*D)*h.divisors.card*B := by
  classical
  have hm := hΔ.trans hΔM
  have hm0 := zero_lt_one.trans_le hm
  let E := D*B/M^11
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  let F (g : ℕ) (s : ℕ × ℕ) (k l : ℤ) := frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k l
  let L (g : ℕ) (s : ℕ × ℕ) (k : ℤ) :=
    let Y := transverseCutoff M η (2^s.2) g s.1 k
    (Finset.Icc (-⌊Y⌋) ⌊Y⌋).filter (P g s k)
  let Z := 484*M^2*(15000*M^4*(1000000*M^5*E))
  have row (g : ℕ) (hg : g ∈ h.divisors) :
      ‖∑ s ∈ radialGrid (weilDivisorLimit M h g), ∑ k ∈ boxFrequencies (gridCutoff M Δ η g s),
        (2*(Real.pi:ℂ)*I*k)⁻¹*∑ l ∈ L g s k,F g s k l‖ ≤ Z := by
    have hg0 := Nat.pos_of_mem_divisors hg
    have hgM : (g:ℝ) ≤ M := (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨dvd_rfl,(Nat.mem_divisors.mp hg).2⟩)) (Nat.dvd_of_mem_divisors hg) : (g:ℝ) ≤ h).trans hh
    have counts := dual_box_counts hm hΔ he hh hg0 hgM
    have col (s : ℕ × ℕ) (hs : s ∈ radialGrid (weilDivisorLimit M h g)) (k : ℤ)
        (hk : k ∈ boxFrequencies (gridCutoff M Δ η g s)) :
        ‖(2*(Real.pi:ℂ)*I*k)⁻¹*∑ l ∈ L g s k,F g s k l‖ ≤ 1000000*M^5*E := by
      have hc : ((L g s k).card:ℝ) ≤ 1000000*M^5 :=
        (by
          dsimp only [L]
          exact_mod_cast Finset.card_filter_le _ _ : ((L g s k).card:ℝ) ≤
            ((Finset.Icc (-⌊transverseCutoff M η ((2:ℝ)^s.2) g s.1 k⌋) ⌊transverseCutoff M η ((2:ℝ)^s.2) g s.1 k⌋).card:ℝ)).trans
          (real_transverse_count hm hΔ he hh hg0 hgM hs hk)
      rw [norm_mul]
      refine (mul_le_mul (freq_coefficient_norm hk) (norm_sum_le ..) (norm_nonneg _) zero_le_one).trans ?_
      rw [one_mul]
      apply (Finset.sum_le_sum (g:=fun _ => E) (fun l hl =>
        H g hg s hs k hk l (Finset.mem_filter.mp hl).2)).trans
      simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hc hE
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum (g:=fun _ => 15000*M^4*(1000000*M^5*E)) (fun s hs => (norm_sum_le ..).trans
      ((Finset.sum_le_sum (fun k hk => col s hs k hk)).trans (by
        simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right (counts.2.2 s hs) (by positivity : 0 ≤ 1000000*M^5*E))))).trans
    simpa only [Finset.sum_const,nsmul_eq_mul,Z] using mul_le_mul_of_nonneg_right counts.2.1 (by positivity : 0 ≤ 15000*M^4*(1000000*M^5*E))
  unfold modePortion
  rw [norm_mul,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum row)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
  simp only [Finset.sum_const,nsmul_eq_mul,Z,E]
  field_simp [hm0.ne'] <;> ring

set_option maxHeartbeats 550000 in
def retainedMode (M Δ T : ℝ) (g : ℕ) (s : ℕ × ℕ) (k l : ℤ) : Prop :=
  stationaryMode M T g s k l ∧ ¬ overLong Δ T g s k

set_option maxHeartbeats 550000 in
theorem stationary_retained_error {ν : ℝ} (hν : 0 < ν) :
    ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ ∞ W → ∀ (h : ℕ) (M Δ η B : ℝ),
      1 ≤ Δ → Δ ≤ M → η ≤ 1 → (h:ℝ) ≤ M → 0 ≤ B →
      (∀ x ∉ Icc (M/2) (4*M), W x=0) → W =ᶠ[𝓝 (M/2)] 0 → W =ᶠ[𝓝 (4*M)] 0 →
      (∀ i ≤ n+1, ∀ x ∈ Icc (M/2) (4*M), Δ^i*‖iteratedDeriv i W x‖ ≤ B) →
      ‖modePortion W h M Δ η (stationaryMode M (M^ν)) - modePortion W h M Δ η (retainedMode M Δ (M^ν))‖ ≤ C*h.divisors.card*B := by
  obtain ⟨n,D,hD,H⟩ := longitudinal_block_saving hν 11
  refine ⟨n,4*484*15000*1000000*D,by positivity,?_⟩
  intro W hW h M Δ η B hΔ hΔM he hh hB hs hL hR hjet
  let Q (g : ℕ) (s : ℕ × ℕ) (k l : ℤ) := overLong Δ (M^ν) g s k
  rw [modePortion_split W h M Δ η (stationaryMode M (M^ν)) Q]
  change ‖(_ + modePortion W h M Δ η (retainedMode M Δ (M^ν))) - _‖ ≤ _
  rw [add_sub_cancel_right]
  apply sum_saved_modes _ W h hD hΔ hΔM he hh hB
  intro g hg s hgrid k hk l hp
  exact H W hW h g s.1 s.2 k l M Δ B (Nat.pos_of_mem_divisors hg) (Finset.mem_erase.mp hk).1
    hΔ hΔM hh hB hs hL hR hjet hgrid hp.2
end
end DiAdditiveResearch.Arithmetic
end
