import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part028
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part025

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979 MeasureTheory
noncomputable section

set_option maxHeartbeats 650000 in
def weightedBoxSum (h : ℕ) (M Δ η : ℝ) (F : ℕ → ℕ × ℕ → ℕ → ℤ → ℂ) : ℂ :=
  4 * ∑ g ∈ h.divisors, ∑ s ∈ radialGrid (weilDivisorLimit M h g), ∑ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
    (radialWeight s.1 a:ℂ) * ∑ k ∈ boxFrequencies (gridCutoff M Δ η g s),
      (2*(Real.pi:ℂ)*Complex.I*k)⁻¹ * F g s a k

set_option maxHeartbeats 650000 in
theorem weightedBoxSum_sub (h : ℕ) (M Δ η : ℝ) (F G : ℕ → ℕ × ℕ → ℕ → ℤ → ℂ) :
    weightedBoxSum h M Δ η F - weightedBoxSum h M Δ η G =
      weightedBoxSum h M Δ η (fun g s a k => F g s a k-G g s a k) := by
  simp only [weightedBoxSum,mul_sub,Finset.sum_sub_distrib]

set_option maxHeartbeats 650000 in
private theorem sum_cap {ι : Type*} (S : Finset ι) (F : ι → ℂ) {A B : ℝ} (hA : 0 ≤ A)
    (hcard : (S.card:ℝ) ≤ B) (h : ∀ i ∈ S, ‖F i‖ ≤ A) : ‖∑ i ∈ S, F i‖ ≤ B*A := by
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum h).trans ?_)
  simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hcard hA

set_option maxHeartbeats 650000 in
theorem weightedBoxSum_bound (h : ℕ) {M Δ η E : ℝ} (hM : 1 ≤ M) (hΔ : 1 ≤ Δ) (hη : η ≤ 1)
    (hh : (h:ℝ) ≤ M) (hE : 0 ≤ E) (F : ℕ → ℕ × ℕ → ℕ → ℤ → ℂ)
    (hF : ∀ g ∈ h.divisors, ∀ s ∈ radialGrid (weilDivisorLimit M h g), ∀ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
      radialWeight s.1 a ≠ 0 → ∀ k ∈ boxFrequencies (gridCutoff M Δ η g s), ‖F g s a k‖ ≤ E) :
    ‖weightedBoxSum h M Δ η F‖ ≤ 580800000*h.divisors.card*M^7*E := by
  have hM0 := one_pos.trans_le hM
  let T (g : ℕ) (s : ℕ × ℕ) (a : ℕ) := ∑ k ∈ boxFrequencies (gridCutoff M Δ η g s),
    (2*(Real.pi:ℂ)*Complex.I*k)⁻¹*F g s a k
  let U (g : ℕ) (s : ℕ × ℕ) := ∑ a ∈ Finset.Icc 1 (weilDivisorLimit M h g), (radialWeight s.1 a:ℂ)*T g s a
  let V (g : ℕ) := ∑ s ∈ radialGrid (weilDivisorLimit M h g), U g s
  have hV (g : ℕ) (hg : g ∈ h.divisors) : ‖V g‖ ≤ 484*M^2*(20*M*(15000*M^4*E)) := by
    have hg0 := Nat.pos_of_mem_divisors hg
    have hgh := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2) (Nat.dvd_of_mem_divisors hg)
    obtain ⟨hL,hG,hK⟩ := dual_box_counts hM hΔ hη hh hg0 ((by exact_mod_cast hgh : (g:ℝ) ≤ h).trans hh)
    apply sum_cap _ _ (by positivity) hG
    intro s hs
    apply sum_cap _ _ (by positivity) (by simpa [Nat.card_Icc] using hL)
    intro a ha
    by_cases hw : radialWeight s.1 a = 0
    · simp only [hw,Complex.ofReal_zero,zero_mul,norm_zero]; positivity
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg (T g s a)) (radialWeight_norm_le ..)).trans
    apply sum_cap _ _ hE (hK s hs)
    intro k hk
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (freq_coefficient_norm hk)).trans (hF g hg s hs a ha hw k hk)
  change ‖(4:ℂ)*∑ g ∈ h.divisors, V g‖ ≤ _
  rw [norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num]
  calc _ ≤ 4*(h.divisors.card*(484*M^2*(20*M*(15000*M^4*E)))) :=
         mul_le_mul_of_nonneg_left (sum_cap _ _ (by positivity) le_rfl hV) (by norm_num)
       _ = _ := by ring
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979 MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 700000 in
def finiteDualBoxSum (h : ℕ) (M Δ η : ℝ) (W : ℝ → ℂ) : ℂ :=
  weightedBoxSum h M Δ η (fun g s a k =>
    ∫ x in (M/2)..(4*M), finiteRadialDual W h g a k (2^s.2) x (transverseCutoff M η (2^s.2) g s.1 k))

set_option maxHeartbeats 700000 in
theorem dualBoxSum_finite_error {η : ℝ} (he : 0 < η) (he' : η ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℕ) (M Δ B : ℝ) (W : ℝ → ℂ), 1 ≤ Δ → Δ ≤ M → (h:ℝ) ≤ M → 0 ≤ B →
      ContDiff ℝ 2 W → (∀ x ∉ Icc (M/2) (4*M), W x = 0) → (∀ x ∈ Icc (M/2) (4*M), ‖W x‖ ≤ B) →
      (∀ x ∈ Icc (M/2) (4*M), Δ*‖deriv W x‖ ≤ B) →
      ‖dualBoxSum h M Δ η W-finiteDualBoxSum h M Δ η W‖ ≤ C*h.divisors.card*B := by
  obtain ⟨D,hD,H⟩ := uniform_transverse_cutoff he 8
  refine ⟨2323200000*D,by positivity,?_⟩
  intro h M Δ B W hΔ hΔM hh hB hW hs hv hd
  have hM := hΔ.trans hΔM
  have hM0 := one_pos.trans_le hM
  let F (g : ℕ) (s : ℕ × ℕ) (a : ℕ) (k : ℤ) := ∫ x in (M/2)..(4*M), radialDual W h g a k (2^s.2) x
  let G (g : ℕ) (s : ℕ × ℕ) (a : ℕ) (k : ℤ) := ∫ x in (M/2)..(4*M),
    finiteRadialDual W h g a k (2^s.2) x (transverseCutoff M η (2^s.2) g s.1 k)
  let E := 4*M*(D*B/M^8)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hb (g : ℕ) (hg : g ∈ h.divisors) (s : ℕ × ℕ) (hgrid : s ∈ radialGrid (weilDivisorLimit M h g))
      (a : ℕ) (ha : a ∈ Finset.Icc 1 (weilDivisorLimit M h g)) (hw : radialWeight s.1 a ≠ 0)
      (k : ℤ) (_hk : k ∈ boxFrequencies (gridCutoff M Δ η g s)) : ‖F g s a k-G g s a k‖ ≤ E := by
    obtain ⟨ha0,ha'⟩ := Finset.mem_Icc.mp ha
    have hg0 := Nat.pos_of_mem_divisors hg
    have hR : 0 < (2:ℝ)^s.2 := by positivity
    exact integrate_uniform_tail hM0 _ _ (radialDual_integrable W hW h g a hg0 ha0 hM0 hR k hs)
      (finiteRadialDual_integrable W hW h g a hg0 ha0 hM0 hR k _) (by positivity)
      (fun x hx => H W (hW.of_le (by norm_num)) h g a k s.1 s.2 hΔ hΔM hh hg0 ha0 ha'
        (Finset.mem_product.mp hgrid).2 hw hx (hv x hx) (hd x hx))
  change ‖weightedBoxSum h M Δ η F-weightedBoxSum h M Δ η G‖ ≤ _
  rw [weightedBoxSum_sub]
  refine (weightedBoxSum_bound h hM hΔ he' hh hE _ hb).trans_eq ?_
  dsimp only [E]
  field_simp [hM0.ne']
  <;> ring
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979 Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 550000 in
/-- Both Poisson frequency sums in the remainder are finite, with the
transverse cutoff constant in the integration variable and across its modulus box. -/
theorem smoothed_divisor_finite_dual {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ) :
    ∃ N : ℕ, ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ ∀ (h : ℕ) {M Δ A B : ℝ}, 1 ≤ h → 4 ≤ M →
      1 ≤ Δ → Δ ≤ M → (h:ℝ) ≤ M^(1/3:ℝ) → 0 ≤ A → 0 ≤ B →
      ∀ (W : ℝ → ℂ), ContDiff ℝ ∞ W → (∀ x ∉ Icc (M/2) (4*M), W x = 0) →
      W =ᶠ[𝓝 (M/2)] 0 → W =ᶠ[𝓝 (4*M)] 0 → (∀ x, ‖W x‖ ≤ A) →
      (∀ i ≤ N+2, ∀ x ∈ Icc (M/2) (4*M), Δ^i*‖iteratedDeriv i W x‖ ≤ B) →
      ‖(∑ m ∈ Finset.Icc 1 ⌊4*M⌋₊, ((m.divisors.card*(m+h).divisors.card:ℕ):ℂ) * W (m:ℝ)) -
        (∫ x in (M/2)..(4*M), W x * ((estermannC2 h : ℂ) * (Real.log x)^2 +
          (estermannC1 h : ℂ)*Real.log x + (estermannC0 h : ℂ))) -
        finiteDualBoxSum h M Δ η W‖ ≤
        C*A*M^(2/3+δ:ℝ) + D*(h.divisors.card:ℝ)*B := by
  obtain ⟨N,C,D,hC,hD,H⟩ := smoothed_divisor_dual_reduction hη hδ
  obtain ⟨K,hK,HK⟩ := dualBoxSum_finite_error hη hη1
  refine ⟨N,C,D+K,hC,add_nonneg hD hK,?_⟩
  intro h M Δ A B hh hM hΔ hΔM hhM hA hB W hW hs hL hR hA' hJ
  have hm1 : 1 ≤ M := by linarith
  have hh' : (h:ℝ) ≤ M := hhM.trans (by simpa only [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1/3:ℝ) ≤ 1)))
  have h₁ := H h hh hM hΔ hΔM hhM hA hB W hW hs hL hR hA' hJ
  have h₂ := HK h M Δ B W hΔ hΔM hh' hB (hW.of_le (by decide)) hs
    (fun x hx => by simpa only [pow_zero,one_mul,iteratedDeriv_zero] using hJ 0 (by omega) x hx)
    (fun x hx => by simpa only [pow_one,iteratedDeriv_one] using hJ 1 (by omega) x hx)
  rw [show ∀ z f : ℂ, z-f = (z-dualBoxSum h M Δ η W)+(dualBoxSum h M Δ η W-f) by intros; ring]
  exact (norm_add_le ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))
end
end DiAdditiveResearch.Arithmetic
end
