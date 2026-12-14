import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedChars
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedScale
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.ExceptionalModuli
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad

open TwinSwitch.Disp

section PartEOneLow

open Filter Finset SwitchSqrt TwinSwitch.RChenDisp
open scoped Classical

namespace ChenTriangle

noncomputable section

/-- Exchanging the two input sets preserves the nonprincipal correction. -/
lemma lowRect_comm (I J : Finset ℕ) (d L : ℕ) :
    lowRect I J d L = lowRect J I d L := by
  by_cases h : d = 0
  · simp [lowRect, h]
  let : NeZero d := ⟨h⟩
  rw [lowRect_eq, lowRect_eq]
  unfold charRow
  simp only [← mul_sum]
  congr 1
  rw [sum_comm, sum_comm (s := I)]
  apply sum_congr rfl
  intro χ _
  simp_rw [mul_assoc, ← mul_sum, ← sum_mul]
  ring

/-- Ordinary prime Siegel–Walfisz on the short interval, uniformly for all
odd product moduli whose prime factors miss the short interval. -/
theorem norm_lowRect_short_sw (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N V d L : ℕ) (J : Finset ℕ), N₀ ≤ N → N ≤ V → V ≤ 2*N →
        0 < d → (L:ℝ) ≤ (Real.log (V:ℝ))^B →
        (∀ p ∈ (Ioc N V).filter Nat.Prime, Nat.Coprime p d) →
        ‖lowRect ((Ioc N V).filter Nat.Prime) J d L‖ ≤
          (J.card:ℝ)*(L:ℝ)^2*(C*(V:ℝ)/(Real.log (V:ℝ))^A+1)/(d.totient:ℝ) := by
  obtain ⟨C,N₀,hC,hN₀,hSW⟩ := rChen_prime_char_sum_sw A B hA hB
  refine ⟨C,hC,N₀,hN₀,?_⟩
  intro N V d L J hN hNV hV hd hL hcop
  rw [lowRect_comm]
  let : NeZero d := ⟨hd.ne'⟩
  have hlog : 0 ≤ Real.log (V:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ V by omega))
  apply norm_lowRect_le _ _ _ _ _ (by positivity)
  · have hempty : (((Ioc N V).filter Nat.Prime).filter fun p => ¬p.Coprime d) = ∅ :=
      filter_eq_empty_iff.mpr (fun p hp h => h (hcop p hp))
    simp [hempty]
  · intro f hf hfL χ hχ
    let : NeZero f := ⟨by omega⟩
    exact hSW N V f χ hN hNV hV hf
      ((Nat.cast_le.mpr hfL : (f:ℝ) ≤ L).trans hL) hχ

private lemma inv_totient_three_le {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    (1:ℝ)/((a*b*c).totient:ℝ) ≤ (1/(a.totient:ℝ))*(1/(b.totient:ℝ))*(1/(c.totient:ℝ)) := by
  have hA := Nat.totient_pos.mpr ha
  have hB := Nat.totient_pos.mpr hb
  have hC := Nat.totient_pos.mpr hc
  rw [one_div_mul_one_div, one_div_mul_one_div]
  apply one_div_le_one_div_of_le
  · positivity
  · exact_mod_cast (Nat.mul_le_mul_right _ (Nat.totient_super_multiplicative a b)).trans
      (Nat.totient_super_multiplicative (a*b) c)

/-- Three bounded modulus coefficients cost three totient harmonic factors. -/
theorem norm_three_lowRect_le (P Q R I J : Finset ℕ) (D L : ℕ) (a b c : ℕ → ℂ)
    (E : ℝ) (hE : 0 ≤ E) (hD : 1 ≤ D) (hP : P ⊆ Icc 1 D) (hQ : Q ⊆ Icc 1 D)
    (hR : R ⊆ Icc 1 D) (ha : ∀ p ∈ P, ‖a p‖ ≤ 1) (hb : ∀ q ∈ Q, ‖b q‖ ≤ 1)
    (hc : ∀ r ∈ R, ‖c r‖ ≤ 1)
    (hpt : ∀ p ∈ P, ∀ q ∈ Q, ∀ r ∈ R, ‖lowRect I J (p*q*r) L‖ ≤ E/((p*q*r).totient:ℝ)) :
    ‖∑ p ∈ P, ∑ q ∈ Q, ∑ r ∈ R, a p*b q*c r*lowRect I J (p*q*r) L‖ ≤
      E*((2*Real.log (D:ℝ)+1)*(Real.log (D:ℝ)+1))^3 := by
  have hlog := Real.log_nonneg (by exact_mod_cast hD : 1 ≤ (D:ℝ))
  let V := (2*Real.log (D:ℝ)+1)*(Real.log (D:ℝ)+1)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hbnd (S : Finset ℕ) (hS : S ⊆ Icc 1 D) : (∑ n ∈ S, 1/(n.totient:ℝ)) ≤ V :=
    (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)).trans
      (rChen_sum_inv_totient_Icc_le D hD)
  calc
    _ ≤ ∑ p ∈ P, ∑ q ∈ Q, ∑ r ∈ R,
        E*((1/(p.totient:ℝ))*(1/(q.totient:ℝ))*(1/(r.totient:ℝ))) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
      rw [norm_mul, norm_mul, norm_mul]
      calc
        _ ≤ 1*1*1*(E/((p*q*r).totient:ℝ)) := by
          gcongr <;> first | exact ha p hp | exact hb q hq | exact hc r hr | exact hpt p hp q hq r hr
        _ = E*(1/((p*q*r).totient:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (inv_totient_three_le (mem_Icc.mp (hP hp)).1
          (mem_Icc.mp (hQ hq)).1 (mem_Icc.mp (hR hr)).1) hE
    _ = E*((∑ p ∈ P, 1/(p.totient:ℝ))*(∑ q ∈ Q, 1/(q.totient:ℝ))*
          (∑ r ∈ R, 1/(r.totient:ℝ))) := by
      let A : ℕ → ℝ := fun n => 1/(n.totient:ℝ)
      let aR := ∑ r ∈ R, A r
      let aQ := ∑ q ∈ Q, A q
      let aP := ∑ p ∈ P, A p
      change (∑ p ∈ P, ∑ q ∈ Q, ∑ r ∈ R, E*(A p*A q*A r)) = E*(aP*aQ*aR)
      have hr (p q : ℕ) : (∑ r ∈ R, E*(A p*A q*A r)) = (E*A p*A q)*aR := by
        unfold aR
        rw [mul_sum]
        apply sum_congr rfl
        intro r _
        ring
      simp_rw [hr]
      have hq (p : ℕ) : (∑ q ∈ Q, (E*A p*A q)*aR) = E*A p*(aQ*aR) := by
        unfold aQ
        conv_rhs => rw [sum_mul, mul_sum]
        apply sum_congr rfl
        intro q _
        ring
      simp_rw [hq]
      calc
        _ = ∑ p ∈ P, A p*(E*(aQ*aR)) := sum_congr rfl (fun _ _ => by ring)
        _ = aP*(E*(aQ*aR)) := by
          change _ = (∑ p ∈ P, A p)*(E*(aQ*aR))
          exact (sum_mul ..).symm
        _ = _ := by ring
    _ ≤ E*(V*V*V) := by gcongr <;> apply hbnd <;> assumption
    _ = _ := by dsimp [V]; ring

end

end ChenTriangle

end PartEOneLow

section PartEOneEstimate

open Finset SwitchSqrt TwinSwitch.RChenDisp
open scoped Classical ComplexConjugate

namespace ChenTriangle

noncomputable section

/-- Sum the first frequency estimate with a fixed upper bound for the smooth weight
and its discrete variation. -/
theorem norm_firstFrequency_sum_coprime
    (I T : Finset ℕ) (β : ℕ → ℂ) (Q M H L : ℕ) (M₀ U V K : ℝ)
    (hQ : 0 < Q) (hV : 0 ≤ V) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hI : ∀ n ∈ I, n.Prime ∧ 3 * Q < n ∧ 2 < n ∧ 2 * H < n ∧ reciprocalBound n ≤ K)
    (hT : ∀ r ∈ T, 0 < r ∧ ∀ n ∈ I, Nat.Coprime r n)
    (hW0 : ∀ n ∈ I, ∀ r ∈ T, ∀ h ∈ firstFrequencyIndices H, ∀ q ≤ 3 * Q,
      ‖firstFrequencyWeight n r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) q‖ ≤ U)
    (hW1 : ∀ n ∈ I, ∀ r ∈ T, ∀ h ∈ firstFrequencyIndices H,
      ∀ j k, j ≤ k → k ≤ 3 * Q →
      ‖firstFrequencyWeight n r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) k -
        firstFrequencyWeight n r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) j‖ ≤
        V * ((k : ℝ) - j)) :
    ‖firstFrequency I T β Q M H L M₀‖ ≤
      (∑ f ∈ Icc 1 L, (f : ℝ)) * (I.card : ℝ) ^ 2 *
        (∑ r ∈ T, ‖β r‖ / (r : ℝ)) * (∑ s ∈ T, ‖β s‖ / (s.totient : ℝ)) *
        ((firstFrequencyIndices H).card : ℝ) * totientHarmonicBound (3 * Q) *
        (U + V * (3 * Q : ℕ)) * K := by
  classical
  let C := totientHarmonicBound (3 * Q) * (U + V * (3 * Q : ℕ)) * K
  have hlog : 0 ≤ Real.log (3 * Q : ℕ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * Q by omega))
  have hC : 0 ≤ C := by
    unfold C totientHarmonicBound
    positivity
  have hb (f n r s : ℕ) (hf : f ∈ Icc 1 L) (hn : n ∈ I) (hr : r ∈ T) (hs : s ∈ T)
      (h : ℤ) (hh : h ∈ firstFrequencyIndices H) :
      ‖∑ q ∈ (Icc 1 (3 * Q)).filter (fun q => Odd q ∧ f ∣ q),
        firstFrequencyWeightRaw Q M r M₀ h q / ((q : ℂ) * ((q * s).totient : ℂ)) *
          firstFrequencyPhase n r (2 * h) q‖ ≤ (s.totient : ℝ)⁻¹ * C := by
    obtain ⟨hnp, hnQ, hn2, hnH, hnK⟩ := hI n hn
    obtain ⟨hr0, hrn⟩ := hT r hr
    let : NeZero n := ⟨hnp.ne_zero⟩
    have hcop := hrn n hn
    have hA0 : 2 * h ≠ 0 := mul_ne_zero (by norm_num) (mem_filter.mp hh).2
    have hhH : h.natAbs ≤ H := by
      have ⟨hl, hu⟩ := mem_Icc.mp (mem_filter.mp hh).1
      omega
    have hA : Nat.Coprime (2 * h : ℤ).natAbs n := (hnp.coprime_iff_not_dvd.mpr (by
      rw [Int.natAbs_mul]
      intro hd
      have hpos : 0 < (2 : ℤ).natAbs * h.natAbs := by
        rw [← Int.natAbs_mul]
        exact Int.natAbs_pos.mpr hA0
      have hle := Nat.le_of_dvd hpos hd
      norm_num at hle
      omega)).symm
    apply (norm_firstFrequency_le hnp hn2 (by omega) hnQ (mem_Icc.mp hf).1 hr0 hcop
      (hT s hs).1 (2 * h) hA _ U V hV (hW0 n hn r hr h hh) (hW1 n hn r hr h hh)).trans
    change (↑s.totient : ℝ)⁻¹ * totientHarmonicBound (3 * Q) *
        ((U + V * ↑(3 * Q)) * reciprocalBound n) ≤ _ 
    unfold C
    have hrecip : 0 ≤ totientHarmonicBound (3 * Q) := by
      unfold totientHarmonicBound
      positivity
    have hprefix0 : 0 ≤ ((s.totient : ℝ)⁻¹ * totientHarmonicBound (3 * Q)) *
        (U + V * ↑(3 * Q)) := by positivity
    convert mul_le_mul_of_nonneg_left hnK hprefix0 using 1 <;> ring
  have hrs : (∑ r ∈ T, ∑ s ∈ T, (‖β r‖ * ‖β s‖ / (r : ℝ)) *
      ∑ _h ∈ firstFrequencyIndices H, (s.totient : ℝ)⁻¹ * C) =
      (∑ r ∈ T, ‖β r‖ / (r : ℝ)) * (∑ s ∈ T, ‖β s‖ / (s.totient : ℝ)) *
        (((firstFrequencyIndices H).card : ℝ) * C) := by
    simp only [sum_const, nsmul_eq_mul]
    rw [sum_mul, sum_mul]
    simp_rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    ring
  unfold firstFrequency
  calc
    _ ≤ ∑ f ∈ Icc 1 L, ∑ n₁ ∈ I, ∑ _n₂ ∈ I, (f : ℝ) *
        (∑ r ∈ T, ∑ s ∈ T, (‖β r‖ * ‖β s‖ / (r : ℝ)) *
          ∑ _h ∈ firstFrequencyIndices H, (s.totient : ℝ)⁻¹ * C) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun f hf => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun n₁ hn₁ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun n₂ _ => ?_)
      rw [norm_mul]
      apply mul_le_mul (norm_primitiveCharacterMass_le f n₁ n₂) ?_ (norm_nonneg _) (Nat.cast_nonneg _)
      refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
      rw [norm_mul, norm_div, norm_mul, Complex.norm_conj, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans (sum_le_sum fun h hh => hb f n₁ r s hf hn₁ hr hs h hh)) (by positivity)
    _ = _ := by
      rw [hrs]
      simp only [sum_const, nsmul_eq_mul]
      rw [← mul_sum, ← mul_sum, ← sum_mul]
      unfold C
      ring

/-- Genuine smooth first-frequency estimate at the prime ranges used in dispersion. -/
theorem norm_firstFrequency_smooth_coprime :
    ∃ C : ℝ, 0 < C ∧
      ∀ (I T : Finset ℕ) (β : ℕ → ℂ) (Q R M H L : ℕ) (M₀ K : ℝ),
        0 < Q → 0 < R → 0 ≤ K →
        (∀ n ∈ I, n.Prime ∧ 3 * Q < n ∧ 2 < n ∧ 2 * H < n ∧ reciprocalBound n ≤ K) →
        (∀ r ∈ T, R ≤ r ∧ ∀ n ∈ I, Nat.Coprime r n) →
        ‖firstFrequency I T β Q M H L M₀‖ ≤
          (∑ f ∈ Finset.Icc 1 L, (f : ℝ)) * (I.card : ℝ) ^ 2 *
            (∑ r ∈ T, ‖β r‖ / (r : ℝ)) * (∑ s ∈ T, ‖β s‖ / (s.totient : ℝ)) *
            ((firstFrequencyIndices H).card : ℝ) * totientHarmonicBound (3 * Q) *
            (C * firstFrequencyOscillation Q R M H M₀ / (Q : ℝ) ^ 2) * K := by
  obtain ⟨C, hC, hU, hLip⟩ := scaledFrequencyKernel_bounds
  refine ⟨4 * C, by positivity, ?_⟩
  intro I T β Q R M H L M₀ K hQ hR hK hI hT
  let Λ := firstFrequencyOscillation Q R M H M₀
  let U := C / (Q : ℝ) ^ 2
  let V := C * Λ / (Q : ℝ) ^ 3
  have hΛ : 1 ≤ Λ := by
    unfold Λ firstFrequencyOscillation
    exact le_add_of_nonneg_right (by positivity)
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQR : (Q : ℝ) ≠ 0 := hQ0.ne'
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQR
  have hQnorm : ‖((Q : ℂ) ^ 2)⁻¹‖ = ((Q : ℝ) ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_natCast]
  have hU0 : 0 ≤ U := by unfold U; positivity
  have hV0 : 0 ≤ V := by unfold V; positivity
  have hT' : ∀ r ∈ T, 0 < r ∧ ∀ n ∈ I, Nat.Coprime r n :=
    fun r hr => ⟨hR.trans_le (hT r hr).1, (hT r hr).2⟩
  have hW0 : ∀ n ∈ I, ∀ r ∈ T, ∀ h ∈ firstFrequencyIndices H, ∀ q ≤ 3 * Q,
      ‖firstFrequencyWeight n r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) q‖ ≤ U := by
    intro n hn r hr h _ q _
    rw [firstFrequency_weight_eq_scaled _ _ _ _ _ _ _ (hI n hn).1.pos (hT' r hr).1 hQ,
      norm_mul, hQnorm]
    have ht := hU ((h : ℝ) * M / ((Q : ℝ) * r))
      (((h : ℝ) * M₀ - 2 * (h : ℝ) / n) / ((Q : ℝ) * r)) ((q : ℝ) / Q)
    calc
      _ ≤ ((Q : ℝ) ^ 2)⁻¹ * C := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = U := (div_eq_inv_mul _ _).symm
  have hW1 : ∀ n ∈ I, ∀ r ∈ T, ∀ h ∈ firstFrequencyIndices H,
      ∀ j k, j ≤ k → k ≤ 3 * Q →
      ‖firstFrequencyWeight n r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) k -
        firstFrequencyWeight n r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) j‖ ≤
        V * ((k : ℝ) - j) := by
    intro n hn r hr h hh j k hjk _
    let α := (h : ℝ) * M / ((Q : ℝ) * r)
    let γ := (((h : ℝ) * M₀ - 2 * (h : ℝ) / n) / ((Q : ℝ) * r))
    have hhH : h.natAbs ≤ H := by
      have ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
      omega
    have hos : 1 + |α| + |γ| ≤ Λ :=
      firstFrequency_scaled_parameters_le _ _ _ _ _ _ _ _ hQ hR (hT r hr).1
        (Nat.le_of_lt (hI n hn).2.2.1) hhH
    rw [firstFrequency_weight_eq_scaled _ _ _ _ _ _ _ (hI n hn).1.pos (hT' r hr).1 hQ,
      firstFrequency_weight_eq_scaled _ _ _ _ _ _ _ (hI n hn).1.pos (hT' r hr).1 hQ,
      ← mul_sub, norm_mul, hQnorm]
    have hjkR : (j : ℝ) ≤ k := by exact_mod_cast hjk
    have hs : (j : ℝ) / Q ≤ (k : ℝ) / Q := by gcongr
    calc
      _ ≤ ((Q : ℝ) ^ 2)⁻¹ * (C * (1 + |α| + |γ|) * ((k : ℝ) / Q - (j : ℝ) / Q)) :=
        mul_le_mul_of_nonneg_left (hLip α γ _ _ hs) (by positivity)
      _ ≤ ((Q : ℝ) ^ 2)⁻¹ * (C * Λ * ((k : ℝ) / Q - (j : ℝ) / Q)) := by
        gcongr
      _ = V * ((k : ℝ) - j) := by
        unfold V
        field_simp
  apply (norm_firstFrequency_sum_coprime I T β Q M H L M₀ U V K hQ hV0 hU0 hK hI hT' hW0 hW1).trans
  have hlog : 0 ≤ Real.log ((3 * Q : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * Q by omega))
  have hUV : U + V * ((3 * Q : ℕ) : ℝ) ≤ (4 * C) * Λ / (Q : ℝ) ^ 2 := by
    have heq : U + V * ((3 * Q : ℕ) : ℝ) = C / (Q : ℝ) ^ 2 + 3 * C * Λ / (Q : ℝ) ^ 2 := by
      unfold U V
      push_cast
      field_simp
    rw [heq, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hΛ)]
  have htot : 0 ≤ totientHarmonicBound (3 * Q) := by
    unfold totientHarmonicBound
    positivity
  gcongr


end

end ChenTriangle

end PartEOneEstimate

section PartEOneBound

open Finset SwitchSqrt TwinSwitch.RChenDisp
open scoped Classical ComplexConjugate

namespace ChenTriangle

noncomputable section

theorem norm_firstFrequency_scaled_coprime :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Y B M₀ : ℝ) (M N Q R S L : ℕ)
        (I U : Finset ℕ) (β : ℕ → ℂ),
        2 < N → 3*Q < N → 4*truncationOne Y M Q R S < N →
        1 ≤ Y → 1 ≤ M → 1 ≤ Q → 1 ≤ R → 1 ≤ S → 0 ≤ B → |M₀| ≤ M →
        I ⊆ (Ioc N (2*N)).filter Nat.Prime → U ⊆ Icc (R*S) (4*(R*S)) →
        (∀ n ∈ I, ∀ t ∈ U, Nat.Coprime t n) →
        (∀ t ∈ U, ‖β t‖ ≤ B) →
        ‖firstFrequency I U β Q M (truncationOne Y M Q R S) L M₀‖ ≤
          ((N : ℝ)^2 / Q) *
            (C * B^2 * Y^2 * ((R*S : ℕ) : ℝ) * Real.sqrt (N : ℝ) / M *
              firstFrequencyLogFactor Q N (R*S) L) := by
  obtain ⟨C, hC, hSmooth⟩ := norm_firstFrequency_smooth_coprime
  refine ⟨3072*C, by positivity, ?_⟩
  intro Y B M₀ M N Q R S L I U β hN₂ hQ₁ hH₁ hY hM hQ hR hS hB hM₀ hI hU hCop hβ
  let T := R*S
  let H := truncationOne Y M Q R S
  let K := 24 * Real.sqrt (N : ℝ) * (1 + Real.log ((2*N : ℕ) : ℝ))
  have hT : 1 ≤ T := Nat.mul_pos hR hS
  have hN : 1 ≤ N := by omega
  have hK : 0 ≤ K := by
    have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega) : (1 : ℝ) ≤ ((2*N : ℕ) : ℝ))
    unfold K
    positivity
  have hI' : ∀ n ∈ I, n.Prime ∧ 3 * Q < n ∧ 2 < n ∧ 2 * H < n ∧ reciprocalBound n ≤ K := by
    intro n hn
    obtain ⟨hni, hnp⟩ := mem_filter.mp (hI hn)
    obtain ⟨hnL, hnU⟩ := mem_Ioc.mp hni
    have h2 : 4 * H < N := hH₁
    exact ⟨hnp, hQ₁.trans hnL, by omega, by omega, reciprocalBound_le_two N n hN (by omega) hnU⟩
  have hU' : ∀ r ∈ U, T ≤ r ∧ ∀ n ∈ I, Nat.Coprime r n :=
    fun r hr => ⟨(mem_Icc.mp (hU hr)).1, fun n hn => hCop n hn r hr⟩
  have hbound := hSmooth I U β Q T M H L M₀ K hQ hT hK hI' hU'
  have hCardI : I.card ≤ N := by
    have hh : I ⊆ Ioc N (2*N) := hI.trans (filter_subset _ _)
    refine (card_le_card hh).trans ?_
    rw [Nat.card_Ioc]
    omega
  have hF : ∑ f ∈ Icc 1 L, (f : ℝ) ≤ (L : ℝ)^2 := by
    calc
      _ ≤ ∑ _f ∈ Icc 1 L, (L : ℝ) := sum_le_sum (fun _ h => by exact_mod_cast (mem_Icc.mp h).2)
      _ = _ := by simp [Nat.card_Icc, pow_two]
  have hH : (H : ℝ) ≤ Y * Q * T / M := by unfold H truncationOne T; exact Nat.floor_le (by positivity)
  have hosc : firstFrequencyOscillation Q T M H M₀ ≤ 4*Y := by
    have hp0 : (0 : ℝ) < (Q : ℝ) * T := by positivity
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    unfold firstFrequencyOscillation
    calc
      _ ≤ 1 + (Y * Q * T / M) * ((M : ℝ) + (M : ℝ) + 1) / ((Q : ℝ) * T) := by
        gcongr
      _ = 1 + Y * ((M : ℝ) + M + 1) / M := by field_simp
      _ ≤ _ := by
        have hm1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
        have hR : ((M : ℝ) + M + 1) / M ≤ 3 := (div_le_iff₀ hM0).mpr (by linarith)
        have hYR := mul_le_mul_of_nonneg_left hR (show 0 ≤ Y by linarith)
        rw [← mul_div_assoc] at hYR
        linarith
  obtain ⟨hUr, hUs⟩ := s1_harmonic_modulus_bounds T U β B hT hU hB hβ
  have hHt : ((firstFrequencyIndices H).card : ℝ) ≤ 2 * (Y * Q * T / M) := by
    rw [card_firstFrequencyIndices, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hH (by norm_num)
  have hLog : 0 ≤ totientHarmonicBound (3*Q) := by
    unfold totientHarmonicBound
    have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3*Q by omega) : (1 : ℝ) ≤ ((3*Q : ℕ) : ℝ))
    positivity
  have hOsc0 : 0 ≤ firstFrequencyOscillation Q T M H M₀ := by
    unfold firstFrequencyOscillation
    positivity
  apply hbound.trans
  calc
    _ ≤ (L : ℝ)^2 * (N : ℝ)^2 * (4*B) * (4*B*(2*Real.log ((4*T : ℕ) : ℝ)+1)) *
        (2*(Y*Q*T/M)) * totientHarmonicBound (3*Q) * (C*(4*Y)/(Q : ℝ)^2) * K := by
      gcongr
    _ = _ := by
      unfold K firstFrequencyLogFactor
      change _ = ((N : ℝ)^2/Q) * ((3072*C)*B^2*Y^2*(T : ℝ)*Real.sqrt (N : ℝ)/M *
        ((L : ℝ)^2*(2*Real.log ((4*T : ℕ) : ℝ)+1)*totientHarmonicBound (3*Q)*
          (1+Real.log ((2*N : ℕ) : ℝ))))
      have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hQ)
      field_simp [hQ0]; ring

end

end ChenTriangle

end PartEOneBound

section PartEOnePower

open Finset TwinSwitch.RChenDisp
open scoped Classical

namespace ChenTriangle

private lemma frequency_log_bound {x : ℝ} {N Q R S : ℕ} (L : ℕ)
    (hx : 1 ≤ x) (hN₀ : 1 ≤ N) (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hS : 1 ≤ S)
    (hN : (N:ℝ) ≤ x) (hT : (((4*(R*S)):ℕ):ℝ) ≤ x) (hQN : 3*Q < N) :
    firstFrequencyLogFactor Q N (R*S) L ≤ 8*(1+Real.log x)^4*(L:ℝ)^2 := by
  have hq : (1:ℝ) ≤ ((3*Q:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 3*Q from Nat.mul_pos (by norm_num) hQ)
  have ht : (1:ℝ) ≤ ((4*(R*S):ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ 4*(R*S) from Nat.mul_pos (by norm_num) (Nat.mul_pos hR hS))
  have hn : (1:ℝ) ≤ ((2*N:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ 2*N from Nat.mul_pos (by norm_num) hN₀)
  have hq₁ := Real.log_nonneg hq
  have ht₁ := Real.log_nonneg ht
  have hn₁ := Real.log_nonneg hn
  have hx₁ := Real.log_nonneg hx
  have hq₂ := Real.log_le_log (zero_lt_one.trans_le hq)
    ((Nat.cast_le.mpr hQN.le).trans hN)
  have ht₂ := Real.log_le_log (zero_lt_one.trans_le ht) hT
  have hn₂ : Real.log ((2*N:ℕ):ℝ) ≤ 1+Real.log x := by
    refine (Real.log_le_log (zero_lt_one.trans_le hn)
      (show ((2*N:ℕ):ℝ) ≤ 2*x by push_cast; gcongr)).trans ?_
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hx).ne']
    linarith [Real.log_two_lt_d9]
  unfold firstFrequencyLogFactor totientHarmonicBound
  calc
    _ ≤ (L:ℝ)^2*(2*(1+Real.log x))*(2*(1+Real.log x)*(Real.log x+1))*(2*(1+Real.log x)) := by
      gcongr <;> linarith
    _ = _ := by ring

private lemma frequency_shift_saving {x m : ℝ}
    (hx : 1 ≤ x) (hm : m ≤ 1) :
    (dispY x m)^2*x^(-(1/20):ℝ) ≤ x^(-(m/40)) := by
  have hx₀ := zero_lt_one.trans_le hx
  unfold dispY
  rw [sq,← Real.rpow_add hx₀,← Real.rpow_add hx₀]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

private lemma frequency_normalize {A C K Y E Z J F G D : ℝ} (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hK : 1 ≤ K) (hE : 0 ≤ E) (hJ : 0 ≤ J)
    (hE' : E ≤ 3*Z) (hY : Y^2*Z ≤ F) (hF : K^10*F ≤ D) (hG : G ≤ 8*J) :
    K^2 * (A * (C * (K^2)^2 * Y^2 * E * G)) ≤ A * (24*C) * J * D := by
  have hZ : 0 ≤ Z := by linarith only [hE,hE']
  have hY' : K^6*(Y^2*Z) ≤ D := by
    refine le_trans ?_ hF
    exact mul_le_mul (pow_le_pow_right₀ hK (by norm_num)) hY (by positivity) (by positivity)
  calc
    _ ≤ K^2 * (A * (C * (K^2)^2 * Y^2 * E * (8*J))) := by gcongr
    _ ≤ K^2 * (A * (C * (K^2)^2 * Y^2 * (3*Z) * (8*J))) := by gcongr
    _ = A * (24*C) * J * (K^6*(Y^2*Z)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hY' (by positivity)

/-- The mixed frequency with the two outer divisor factors from Cauchy. -/
theorem firstFrequency_power (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x margin u : ℝ} {M N Q R S L : ℕ}
      {I T : Finset ℕ} {β : ℕ → ℂ},
      PowerBudget x margin u P → margin ≤ 1 →
      1 ≤ M → 2 < N → 1 ≤ Q → 1 ≤ R → 1 ≤ S →
      (N:ℝ) ≤ x → ((4*(R*S):ℕ):ℝ) ≤ x → 3*Q < N →
      4*truncationOne (dispY x margin) M Q R S < N →
      ((R*S:ℕ):ℝ)*Real.sqrt (N:ℝ)/M ≤ 3*x^(-(1/20:ℝ)) →
      I ⊆ (Ioc N (2*N)).filter Nat.Prime → T ⊆ Icc (R*S) (4*(R*S)) →
      (∀ n ∈ I, ∀ t ∈ T, Nat.Coprime t n) →
      (∀ t ∈ T, ‖β t‖ ≤ (dispK x margin u:ℝ)^2) →
      (dispK x margin u:ℝ)^2 *
        ‖(M:ℂ)*firstFrequency I T β Q M (truncationOne (dispY x margin) M Q R S) L 0‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q * C * (1+Real.log x)^4*(L:ℝ)^2*x^(-dispDelta margin u) := by
  obtain ⟨C,hC,hfreq⟩ := norm_firstFrequency_scaled_coprime
  refine ⟨24*C,by positivity,?_⟩
  intro x margin u M N Q R S L I T β pb hm hM hN₂ hQ hR hS hN hT hQN hH hratio hI hT' hc hβ
  let K := (dispK x margin u:ℝ)
  let Y := dispY x margin
  let E := ((R*S:ℕ):ℝ)*Real.sqrt (N:ℝ)/M
  let J := (1+Real.log x)^4*(L:ℝ)^2
  let F := firstFrequency I T β Q M (truncationOne Y M Q R S) L 0
  have hK : 1 ≤ K := by unfold K; exact_mod_cast pb.k_ge
  have hN₀ : 1 ≤ N := by omega
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hn := hfreq Y (K^2) 0 M N Q R S L I T β hN₂ hQN hH pb.y_ge hM hQ hR hS
    (by positivity) (by simp) hI hT' hc hβ
  have hlogs : firstFrequencyLogFactor Q N (R*S) L ≤ 8*J := by
    dsimp [J]
    convert frequency_log_bound L pb.x_ge hN₀ hQ hR hS hN hT hQN using 1; ring
  have hs := frequency_shift_saving pb.x_ge hm
  change K^2*‖(M:ℂ)*F‖ ≤ (M:ℝ)*(N:ℝ)^2/Q*(24*C)*(1+Real.log x)^4*(L:ℝ)^2*_
  rw [norm_mul, Complex.norm_natCast]
  calc
    _ ≤ K^2*((M:ℝ)*(((N:ℝ)^2/Q)*(C*(K^2)^2*Y^2*E*
        firstFrequencyLogFactor Q N (R*S) L))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp [F,E]
      convert hn using 1; ring
    _ = K^2*(((M:ℝ)*(N:ℝ)^2/Q)*(C*(K^2)^2*Y^2*E*
        firstFrequencyLogFactor Q N (R*S) L)) := by ring
    _ ≤ ((M:ℝ)*(N:ℝ)^2/Q)*(24*C)*J*x^(-dispDelta margin u) :=
      frequency_normalize (by positivity) hC.le hK (by dsimp [E]; positivity) hJ
        hratio hs pb.spectrum hlogs
    _ = _ := by dsimp [J]; ring

end ChenTriangle

end PartEOnePower

section PartEOneSmallFold

open Finset
open scoped Classical

namespace ChenTriangle

/-- Collect the linked three-column weight at its product. The pair of first
coordinates injects into two copies of the divisor set of that product. -/
theorem fold_three_small (P Q R : Finset ℕ) (a : ℕ → ℂ) (b : ℕ → ℕ → ℂ)
    (D B : ℕ)
    (hD : ∀ p ∈ P, ∀ q ∈ Q, ∀ r ∈ R, a p*b q r ≠ 0 → p*q*r ∈ (Icc 1 D).filter Odd)
    (ha : ∀ p ∈ P, ‖a p‖ ≤ (p.divisors.card:ℝ)^B)
    (hb : ∀ q ∈ Q, ∀ r ∈ R, ‖b q r‖ ≤ ((q*r).divisors.card:ℝ)^B) :
    ∃ (T : Finset ℕ) (w : ℕ → ℂ), T ⊆ (Icc 1 D).filter Odd ∧
      (∀ d ∈ T, ‖w d‖ ≤ (d.divisors.card:ℝ)^(2*B+2)) ∧
      (∀ d ∈ T, ∃ p ∈ P, ∃ q ∈ Q, ∃ r ∈ R, a p*b q r ≠ 0 ∧ p*q*r = d) ∧
      ∀ f : ℕ → ℂ, (∑ p ∈ P, ∑ q ∈ Q, ∑ r ∈ R, a p*b q r*f (p*q*r)) =
        ∑ d ∈ T, w d*f d := by
  classical
  let U := (P ×ˢ Q ×ˢ R).filter fun p => a p.1*b p.2.1 p.2.2 ≠ 0
  let φ (p : ℕ × ℕ × ℕ) := p.1*p.2.1*p.2.2
  let T := U.image φ
  let w (d : ℕ) := ∑ p ∈ U.filter (fun p => φ p = d), a p.1*b p.2.1 p.2.2
  have hφ (p : ℕ × ℕ × ℕ) (hp : p ∈ U) : φ p ∈ (Icc 1 D).filter Odd := by
    obtain ⟨h, hne⟩ := mem_filter.mp hp
    obtain ⟨hp', hqr⟩ := mem_product.mp h
    obtain ⟨hq', hr'⟩ := mem_product.mp hqr
    exact hD _ hp' _ hq' _ hr' hne
  have hT : T ⊆ (Icc 1 D).filter Odd := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    exact hφ p hp
  refine ⟨T,w,hT,?_,?_,?_⟩
  · intro d hd
    have hd0 := (mem_Icc.mp (mem_filter.mp (hT hd)).1).1
    have hd0' : d ≠ 0 := Nat.ne_of_gt hd0
    let F := U.filter (fun p => φ p = d)
    have hc : F.card ≤ d.divisors.card^2 := by
      rw [pow_two, ← card_product]
      apply card_le_card_of_injOn (fun p : ℕ × ℕ × ℕ => (p.1,p.2.1))
      · intro p hp
        have hp' := (mem_filter.mp hp).2
        change (p.1,p.2.1) ∈ d.divisors ×ˢ d.divisors
        simp only [mem_product, Nat.mem_divisors]
        exact ⟨⟨⟨p.2.1*p.2.2,by rw [← hp']; simp [φ,mul_assoc]⟩,hd0'⟩,
          ⟨⟨p.1*p.2.2,by rw [← hp']; simp [φ,mul_left_comm,mul_assoc]⟩,hd0'⟩⟩
      · rintro ⟨p,q,r⟩ hp ⟨p',q',r'⟩ hp' he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        have heq : p*q*r = p*q*r' := (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
        have hpos : 0 < p*q := Nat.pos_of_ne_zero (by
          intro h
          have hpr : p*q*r = d := (mem_filter.mp hp).2
          rw [h, zero_mul] at hpr
          exact hd0' hpr.symm)
        rw [Nat.eq_of_mul_eq_mul_left hpos heq]
    have hpt (p : ℕ × ℕ × ℕ) (hp : p ∈ F) :
        ‖a p.1*b p.2.1 p.2.2‖ ≤ (d.divisors.card:ℝ)^(2*B) := by
      obtain ⟨hpu, he⟩ := mem_filter.mp hp
      obtain ⟨hp',hqr⟩ := mem_product.mp (mem_filter.mp hpu).1
      obtain ⟨hq',hr'⟩ := mem_product.mp hqr
      have hdP : p.1 ∣ d := ⟨p.2.1*p.2.2,by rw [← he]; simp [φ,mul_assoc]⟩
      have hdQR : p.2.1*p.2.2 ∣ d := ⟨p.1,by rw [← he]; dsimp [φ]; ring⟩
      have h1 : (p.1.divisors.card:ℝ) ≤ d.divisors.card :=
        Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hd0' hdP))
      have h2 : ((p.2.1*p.2.2).divisors.card:ℝ) ≤ d.divisors.card :=
        Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hd0' hdQR))
      rw [norm_mul, two_mul, pow_add]
      have hA := (ha _ hp').trans (pow_le_pow_left₀ (by positivity) h1 B)
      have hB := (hb _ hq' _ hr').trans (pow_le_pow_left₀ (by positivity) h2 B)
      exact mul_le_mul hA hB (norm_nonneg _) (by positivity)
    change ‖∑ p ∈ F, a p.1*b p.2.1 p.2.2‖ ≤ _
    calc
      _ ≤ ∑ _p ∈ F, (d.divisors.card:ℝ)^(2*B) :=
        (norm_sum_le _ _).trans (sum_le_sum hpt)
      _ = (F.card:ℝ)*(d.divisors.card:ℝ)^(2*B) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (d.divisors.card:ℝ)^2*(d.divisors.card:ℝ)^(2*B) := by
        gcongr
        exact_mod_cast hc
      _ = _ := by rw [add_comm, pow_add]
  · intro d hd
    obtain ⟨⟨p,q,r⟩,h,hφ⟩ := mem_image.mp hd
    obtain ⟨h',hne⟩ := mem_filter.mp h
    obtain ⟨hp,hqr⟩ := mem_product.mp h'
    obtain ⟨hq,hr⟩ := mem_product.mp hqr
    exact ⟨p,hp,q,hq,r,hr,hne,hφ⟩
  · intro f
    calc
      _ = ∑ p ∈ P ×ˢ Q ×ˢ R, a p.1*b p.2.1 p.2.2*f (φ p) := by
        simp [sum_product, φ]
      _ = ∑ p ∈ U, a p.1*b p.2.1 p.2.2*f (φ p) := by
        symm
        apply sum_subset (filter_subset _ _)
        intro p hp hpu
        have h : a p.1*b p.2.1 p.2.2 = 0 := by
          by_contra he
          exact hpu (mem_filter.mpr ⟨hp,he⟩)
        simp [h]
      _ = ∑ d ∈ T, w d*f d := by
        rw [← sum_fiberwise_of_maps_to (t := T) (fun p hp => mem_image.mpr ⟨p,hp,rfl⟩)]
        refine sum_congr rfl fun d _ => ?_
        dsimp [w]
        rw [sum_mul]
        exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

end ChenTriangle

end PartEOneSmallFold

section PartEOneSmallScale

open Finset TwinSwitch.RChenDisp

namespace ChenTriangle

private lemma sqrt_four (a F : ℝ) (ha : 0 ≤ a) (hF : 0 ≤ F) :
    Real.sqrt ((4*a+4*F^2)*a) ≤ 2*a+2*F*Real.sqrt a := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  have hsq : (2*F*Real.sqrt a)^2 = 4*F^2*a := by
    rw [mul_pow, Real.sq_sqrt ha]
    ring
  have hcross : 0 ≤ 2*a*(2*F*Real.sqrt a) := by positivity
  nlinarith only [hsq,hcross]

lemma primitiveBilinear_small (I J : Finset ℕ) (N M F : ℕ)
    (hM : 1 ≤ M) (hI : I ⊆ Ioc N (2*N)) (hJ : J ⊆ Icc M (2*M)) :
    (∑ f ∈ Icc 1 (2*F), primitiveBilinear I J f) ≤
      (2*(N:ℝ)+2*F*Real.sqrt N)*(4*(M:ℝ)+4*F*Real.sqrt M) := by
  have hJ' : J ⊆ Ioc (M-1) (2*M) := fun j hj =>
    mem_Ioc.mpr ⟨by have := (mem_Icc.mp (hJ hj)).1; omega,(mem_Icc.mp (hJ hj)).2⟩
  have hIcard : (I.card:ℝ) ≤ N := by
    exact_mod_cast (card_le_card hI).trans (by rw [Nat.card_Ioc]; omega)
  have hJcard : (J.card:ℝ) ≤ 2*M := by
    exact_mod_cast (card_le_card hJ).trans (by rw [Nat.card_Icc]; omega)
  have hNl : (((2*N-N):ℕ):ℝ) ≤ N := by
    exact_mod_cast (show 2*N-N ≤ N by omega)
  have hMl : (((2*M-(M-1)):ℕ):ℝ) ≤ 2*M := by
    exact_mod_cast Nat.sub_le (2*M) (M-1)
  have hπ := Real.pi_lt_four.le
  have hπ0 := Real.pi_pos.le
  have hLS := primitiveBilinear_large_sieve I J N (2*N) (M-1) (2*M) (2*F)
    (by omega) (by omega) hI hJ'
  refine hLS.trans ?_
  have hsN : Real.sqrt ((Real.pi*↑(2*N-N)+((2*F:ℕ):ℝ)^2)*I.card) ≤
      2*(N:ℝ)+2*F*Real.sqrt N := by
    refine le_trans ?_ (sqrt_four (N:ℝ) F (by positivity) (by positivity))
    apply Real.sqrt_le_sqrt
    push_cast
    rw [show (2*(F:ℝ))^2 = 4*(F:ℝ)^2 by ring]
    gcongr
  have hsM : Real.sqrt ((Real.pi*↑(2*M-(M-1))+((2*F:ℕ):ℝ)^2)*J.card) ≤
      4*(M:ℝ)+4*F*Real.sqrt M := by
    calc
      _ ≤ Real.sqrt ((4*(2*(M:ℝ))+4*(F:ℝ)^2)*(2*(M:ℝ))) := by
        apply Real.sqrt_le_sqrt
        push_cast
        rw [show (2*(F:ℝ))^2 = 4*(F:ℝ)^2 by ring]
        gcongr
      _ ≤ 2*(2*(M:ℝ))+2*F*Real.sqrt (2*(M:ℝ)) := sqrt_four _ _ (by positivity) (by positivity)
      _ ≤ _ := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
        have hs : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr (by norm_num)
        nlinarith only [mul_le_mul_of_nonneg_right hs
          (show 0 ≤ (2*(F:ℝ))*Real.sqrt M by positivity)]
  exact mul_le_mul hsN hsM (Real.sqrt_nonneg _) (by positivity)

/-- A dyadic conductor block below the square-root threshold. -/
lemma small_sieve_scale {x N M F L δ σ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ)
    (hσ : 0 ≤ σ) (hσδ : σ ≤ δ/2) (hσx : σ ≤ 1/16)
    (hN : x^(1/4:ℝ) ≤ N) (hM : x^(1/4:ℝ) ≤ M) (hNM : N*M ≤ 3*x)
    (hF : 1 ≤ F) (hFx : F ≤ x^(1/2-δ)) (hL : 1 ≤ L) (hLF : L ≤ 2*F) :
    F^σ/F*(2*N+2*F*Real.sqrt N)*(4*M+4*F*Real.sqrt M) ≤
      64*x*(1/Real.sqrt L+x^(-min (δ/2) (1/16))) := by
  have hx0 := zero_lt_one.trans_le hx
  have hF0 := zero_lt_one.trans_le hF
  have hN0 := (Real.rpow_pos_of_pos hx0 _).trans_le hN
  have hM0 := (Real.rpow_pos_of_pos hx0 _).trans_le hM
  have hL0 := zero_lt_one.trans_le hL
  have hFle : F ≤ x := hFx.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (show 1/2-δ ≤ 1 by linarith))
  have hFσ : F^σ ≤ x^σ := Real.rpow_le_rpow hF0.le hFle hσ
  have hNsqrt : x^(1/8:ℝ) ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow, ← show (1/4:ℝ)*(1/2) = 1/8 by norm_num, Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow (by positivity) hN (by norm_num)
  have hMsqrt : x^(1/8:ℝ) ≤ Real.sqrt M := by
    rw [Real.sqrt_eq_rpow, ← show (1/4:ℝ)*(1/2) = 1/8 by norm_num, Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow (by positivity) hM (by norm_num)
  have hν : 0 ≤ min (δ/2) (1/16:ℝ) := le_min (by positivity) (by norm_num)
  let D := x^(-min (δ/2) (1/16:ℝ))
  have hDx : x^(-(1/16:ℝ)) ≤ D :=
    Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg (min_le_right _ _))
  have hDd : x^(-(δ/2)) ≤ D :=
    Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg (min_le_left _ _))
  have hsmall : F^σ/F ≤ 2/Real.sqrt L := by
    have h0 : F^σ/F ≤ 1/Real.sqrt F := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hF0.le]
      calc
        _ = F^(σ-1) := by rw [Real.rpow_sub hF0, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hF (by linarith)
    refine h0.trans ?_
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hF0) (Real.sqrt_pos.mpr hL0), one_mul]
    rw [show 2*Real.sqrt F = Real.sqrt (4*F) by rw [Real.sqrt_mul (by norm_num)]; norm_num]
    exact Real.sqrt_le_sqrt (by linarith only [hLF,hF0])
  have hmid (t : ℝ) (ht : 0 < t) (ht' : x^(1/8:ℝ) ≤ t) : F^σ/t ≤ D := by
    calc
      _ ≤ x^σ/x^(1/8:ℝ) := by gcongr
      _ = x^(σ-1/8) := (Real.rpow_sub hx0 _ _).symm
      _ ≤ x^(-(1/16:ℝ)) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _ ≤ _ := hDx
  have hroot : Real.sqrt N*Real.sqrt M ≤ 2*x^(1/2:ℝ) := by
    rw [← Real.sqrt_mul hN0.le, ← Real.sqrt_eq_rpow]
    refine (Real.sqrt_le_sqrt hNM).trans ?_
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr (by norm_num)) (Real.sqrt_nonneg x)
  have hlast : F^(1+σ)*(Real.sqrt N*Real.sqrt M) ≤ 2*x*D := by
    calc
      _ = F*F^σ*(Real.sqrt N*Real.sqrt M) := by rw [Real.rpow_add hF0,Real.rpow_one]
      _ ≤ x^(1/2-δ)*x^σ*(2*x^(1/2:ℝ)) := by gcongr
      _ = 2*x^(1-δ+σ) := by
        rw [show (1-δ+σ) = (1/2-δ)+σ+1/2 by ring,Real.rpow_add hx0,Real.rpow_add hx0]
        ring
      _ ≤ 2*x^(1-δ/2) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by norm_num)
      _ = 2*x*x^(-(δ/2)) := by
        rw [show (1-δ/2) = 1+(-(δ/2)) by ring,Real.rpow_add hx0,Real.rpow_one,mul_assoc]
      _ ≤ _ := by gcongr
  have hNm : N*M*(F^σ/Real.sqrt M) ≤ 3*x*D :=
    mul_le_mul hNM (hmid _ (Real.sqrt_pos.mpr hM0) hMsqrt) (by positivity) (by positivity)
  have hMn : N*M*(F^σ/Real.sqrt N) ≤ 3*x*D :=
    mul_le_mul hNM (hmid _ (Real.sqrt_pos.mpr hN0) hNsqrt) (by positivity) (by positivity)
  have hNM' : N*M*(F^σ/F) ≤ 3*x*(2/Real.sqrt L) :=
    mul_le_mul hNM hsmall (by positivity) (by positivity)
  have hsN := Real.sq_sqrt hN0.le
  have hsM := Real.sq_sqrt hM0.le
  have hNs : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN0).ne'
  have hMs : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM0).ne'
  calc
    _ = 8*(N*M*(F^σ/F)+N*M*(F^σ/Real.sqrt M)+N*M*(F^σ/Real.sqrt N)+
        F^(1+σ)*(Real.sqrt N*Real.sqrt M)) := by
      rw [Real.rpow_add hF0,Real.rpow_one,
        show N*M*(F^σ/Real.sqrt M) = N*(M/Real.sqrt M)*F^σ by ring,
        show N*M*(F^σ/Real.sqrt N) = (N/Real.sqrt N)*M*F^σ by ring,
        (div_eq_iff hMs).mpr (by nlinarith only [hsM] : M = Real.sqrt M*Real.sqrt M),
        (div_eq_iff hNs).mpr (by nlinarith only [hsN] : N = Real.sqrt N*Real.sqrt N)]
      field_simp
      ring
    _ ≤ 8*(3*x*(2/Real.sqrt L)+3*x*D+3*x*D+2*x*D) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hNM' hNm) hMn) hlast) (by norm_num)
    _ = 48*(x/Real.sqrt L)+64*(x*D) := by ring
    _ ≤ 64*(x/Real.sqrt L)+64*(x*D) := add_le_add_left
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) _
    _ = _ := by change _ = 64*x*(1/Real.sqrt L+D); ring

end ChenTriangle

end PartEOneSmallScale

section PartEOneSmall

open Finset Filter SwitchSqrt TwinSwitch.RChenDisp
open scoped Classical

namespace ChenTriangle

set_option maxHeartbeats 900000 in
/-- The conductor cutoff gives a reciprocal square-root factor. The other
terms have a power saving below the square-root modulus threshold. -/
theorem norm_weighted_small_highRect (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ} {I J T : Finset ℕ} {w : ℕ → ℂ} {D L N M : ℕ},
      1 ≤ x → 1 ≤ D → 1 ≤ L → 1 ≤ M →
      (D:ℝ) ≤ x^(1/2-δ) → x^(1/4:ℝ) ≤ N → x^(1/4:ℝ) ≤ M → (N:ℝ)*M ≤ 3*x →
      I ⊆ Ioc N (2*N) → J ⊆ Icc M (2*M) → T ⊆ (Icc 1 D).filter Odd →
      (∀ d ∈ T, ∀ n ∈ I, Nat.Coprime n d) → (∀ d ∈ T, ∀ m ∈ J, Nat.Coprime m d) →
      (∀ d ∈ T, ‖w d‖ ≤ (d.divisors.card:ℝ)^B) →
      ‖∑ d ∈ T, w d*highRect I J d L‖ ≤ C*x*(1+Real.log x)^(2^B+3:ℕ)*
        (1/Real.sqrt L+x^(-min (δ/2) (1/16))) := by
  let σ := min (δ/2) (1/16:ℝ)
  have hσ : 0 < σ := lt_min (by positivity) (by norm_num)
  let ε := σ/(B+1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨c,hc,htau⟩ := tau_le_const_rpow ε hε
  let C := 16*c^B
  have hC : 0 < C := by dsimp [C]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let H := 1+(Real.log 2)⁻¹
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨64*C*H,by positivity,?_⟩
  intro x I J T w D L N M hx hD hL hM hDx hNlo hMlo hNM hI hJ hT hunitI hunitJ hw
  let V := 1+Real.log x
  have hlog := Real.log_nonneg hx
  have hV : 1 ≤ V := by dsimp [V]; linarith
  have hx0 := zero_lt_one.trans_le hx
  have hDx' : (D:ℝ) ≤ x := hDx.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (show 1/2-δ ≤ 1 by linarith))
  have hτ (f : ℕ) (hf : 1 ≤ f) : (f.divisors.card:ℝ)^B ≤ c^B*(f:ℝ)^σ := by
    have hf' : (1:ℝ) ≤ f := by exact_mod_cast hf
    calc
      _ ≤ (c*(f:ℝ)^ε)^B := pow_le_pow_left₀ (by positivity) (htau f hf) _
      _ = c^B*(f:ℝ)^(ε*(B:ℝ)) := by
        rw [mul_pow,Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ f)]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le hf'
        dsimp [ε]
        rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ (by positivity : 0 < (B:ℝ)+1)).mpr (by nlinarith only [hσ.le])
  have harm : (∑ m ∈ Icc 1 D, (m.divisors.card:ℝ)^B/(m.totient:ℝ)) ≤
      2*V^(2^B+1:ℕ) :=
    (ExceptionalModuli.sum_divisors_pow_div_totient_le B D hD).trans (by
      dsimp [V]
      have h := Real.log_le_log (by exact_mod_cast hD : 0 < (D:ℝ)) hDx'
      gcongr)
  have subm (m n : ℕ) :
      ((m*n).divisors.card:ℝ)^B ≤ (m.divisors.card:ℝ)^B*(n.divisors.card:ℝ)^B := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by
      exact_mod_cast ExceptionalModuli.divisors_card_mul_le m n) _
  have hweight (F f : ℕ) (hF : 1 ≤ F) (hFx : (F:ℝ) ≤ x)
      (hf : f ∈ Ioc F (2*F)) :
      conductorWeight T w f ≤ (C*V^(2^B+2:ℕ))*((F:ℝ)^σ/F) := by
    have hf0 : 1 ≤ f := hF.trans (mem_Ioc.mp hf).1.le
    have hfR : (0:ℝ) < f := by exact_mod_cast hf0
    have hF0 : (0:ℝ) < F := by exact_mod_cast hF
    have hφ : (0:ℝ) < f.totient := by exact_mod_cast (Nat.totient_pos.mpr hf0)
    have hFf : (F:ℝ) ≤ f := by exact_mod_cast (mem_Ioc.mp hf).1.le
    have hfF : (f:ℝ) ≤ 2*(F:ℝ) := by exact_mod_cast (mem_Ioc.mp hf).2
    have hfx : (f:ℝ) ≤ 2*x := hfF.trans (by gcongr)
    have hlf : Real.log (f:ℝ) ≤ Real.log x + 1 := by
      refine (Real.log_le_log hfR hfx).trans ?_
      rw [Real.log_mul (by norm_num) hx0.ne']
      linarith [Real.log_two_lt_d9]
    have hfrac : (f:ℝ)/(f.totient:ℝ) ≤ 4*V :=
      (div_totient_le_two_log_add_one f hf0).trans (by dsimp [V]; linarith)
    have hfp : (f:ℝ)^σ ≤ 2*(F:ℝ)^σ := by
      calc
        _ ≤ (2*(F:ℝ))^σ := Real.rpow_le_rpow hfR.le hfF hσ.le
        _ = 2^σ*(F:ℝ)^σ := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact Real.rpow_le_self_of_one_le (by norm_num) ((min_le_right _ _).trans (by norm_num))
    have hfdiv : (1:ℝ)/f ≤ 1/F := one_div_le_one_div_of_le hF0 hFf
    have hw' := conductorWeight_le_submultiplicative T w D f
      (fun d => (d.divisors.card:ℝ)^B) hf0 (hT.trans (filter_subset _ _))
      (fun _ => by positivity) subm hw
    have hft := (hτ f hf0).trans (mul_le_mul_of_nonneg_left hfp (by positivity))
    have hquot : (f.divisors.card:ℝ)^B/(f.totient:ℝ) ≤
        c^B*(2*(F:ℝ)^σ)*(4*V)*(1/F) := by
      calc
        _ = (f.divisors.card:ℝ)^B*((f:ℝ)/(f.totient:ℝ))*(1/f) := by
          field_simp [hfR.ne',hφ.ne']
        _ ≤ _ := mul_le_mul (mul_le_mul hft hfrac (by positivity) (by positivity))
          hfdiv (by positivity) (by dsimp [V]; positivity)
    have hhar0 : 0 ≤ ∑ m ∈ Icc 1 D, (m.divisors.card:ℝ)^B/(m.totient:ℝ) :=
      sum_nonneg (fun _ _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
    have hcoef0 : 0 ≤ c^B*(2*(F:ℝ)^σ)*(4*V)*(1/F) :=
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hc.le _) (mul_nonneg (by norm_num)
        (Real.rpow_nonneg hF0.le _))) (mul_nonneg (by norm_num) (zero_le_one.trans hV)))
        (one_div_nonneg.mpr hF0.le)
    refine hw'.trans ?_
    calc
      _ ≤ (c^B*(2*(F:ℝ)^σ)*(4*V)*(1/(F:ℝ)))*(2*V^(2^B+1:ℕ)) :=
        mul_le_mul hquot harm hhar0 hcoef0
      _ = _ := by
        dsimp [C]
        rw [show (2^B+2:ℕ) = 2^B+1+1 by omega,pow_succ]
        ring
  let f (d : ℕ) : ℝ := if L < d then conductorWeight T w d*primitiveBilinear I J d else 0
  have hf (d : ℕ) : 0 ≤ f d := by
    dsimp [f]
    split_ifs with hd
    · exact mul_nonneg (conductorWeight_nonneg _ _ _) (primitiveBilinear_nonneg _ _ _)
    · exact le_rfl
  refine (norm_weighted_highRect_le I J T w D L hL hT hunitI hunitJ).trans ?_
  have hfilt : (Ioc 1 D).filter (fun d => L < d) = Ioc L D := by
    ext d
    simp only [mem_filter,mem_Ioc]
    omega
  rw [← hfilt, sum_filter]
  refine (rChen_sum_Ioc_le_dyadic 1 D le_rfl hD f hf).trans ?_
  let E := 64*C*V^(2^B+2:ℕ)*x*(1/Real.sqrt L+x^(-σ))
  have hE : 0 ≤ E := by dsimp [E,V]; positivity
  have hb (j : ℕ) (hj : j ∈ range (Nat.log 2 D + 1)) :
      (∑ d ∈ Ioc (2^j*1) (2*(2^j*1)), f d) ≤ E := by
    let F := 2^j
    have hF : 1 ≤ F := dyad_scale_pos j
    have hFD := dyad_scale_le (D:=D) (show j ∈ dyadIndices D from hj)
    rw [max_eq_right hD] at hFD
    have hFx : (F:ℝ) ≤ x^(1/2-δ) := (Nat.cast_le.mpr hFD).trans hDx
    simp only [mul_one, ← show F = 2^j from rfl]
    by_cases hLF : L ≤ 2*F
    · let U := C*V^(2^B+2:ℕ)*((F:ℝ)^σ/F)
      have hU : 0 ≤ U := by dsimp [U,V]; positivity
      calc
        _ ≤ ∑ d ∈ Ioc F (2*F), U*primitiveBilinear I J d := by
          apply sum_le_sum
          intro d hd
          dsimp [f]
          split_ifs
          · exact mul_le_mul_of_nonneg_right
              (hweight F d hF ((Nat.cast_le.mpr hFD).trans hDx') hd)
              (primitiveBilinear_nonneg _ _ _)
          · exact mul_nonneg hU (primitiveBilinear_nonneg _ _ _)
        _ ≤ ∑ d ∈ Icc 1 (2*F), U*primitiveBilinear I J d := by
          apply sum_le_sum_of_subset_of_nonneg
          · exact fun d hd => mem_Icc.mpr ⟨hF.trans (mem_Ioc.mp hd).1.le,(mem_Ioc.mp hd).2⟩
          · exact fun d _ _ => mul_nonneg hU (primitiveBilinear_nonneg _ _ _)
        _ ≤ U*((2*(N:ℝ)+2*F*Real.sqrt N)*(4*(M:ℝ)+4*F*Real.sqrt M)) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (primitiveBilinear_small I J N M F hM hI hJ) hU
        _ = (C*V^(2^B+2:ℕ))*(((F:ℝ)^σ/F)*(2*(N:ℝ)+2*F*Real.sqrt N)*
              (4*(M:ℝ)+4*F*Real.sqrt M)) := by dsimp [U]; ring
        _ ≤ _ := by
          have hs := small_sieve_scale hx hδ hσ.le (min_le_left _ _) (min_le_right _ _)
            hNlo hMlo hNM (Nat.cast_le.mpr hF) hFx (Nat.cast_le.mpr hL) (by exact_mod_cast hLF)
          refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ C*V^(2^B+2:ℕ))).trans_eq ?_
          dsimp [E]
          ring
    · suffices ∑ d ∈ Ioc F (2*F), f d = 0 by rw [this]; exact hE
      apply sum_eq_zero
      intro d hd
      have h := (mem_Ioc.mp hd).2
      simp [f, show ¬ L < d by omega]
  have hcard : ((dyadIndices D).card:ℝ) ≤ H*V := by
    refine (dyadIndices_card_le hx hDx').trans ?_
    dsimp [H,V]
    rw [div_eq_mul_inv]
    nlinarith only [inv_nonneg.mpr hlog2.le,hlog]
  calc
    _ ≤ ∑ _j ∈ range (Nat.log 2 D + 1), E := sum_le_sum hb
    _ = ((dyadIndices D).card:ℝ)*E := by rw [sum_const,nsmul_eq_mul]; rfl
    _ ≤ H*V*E := mul_le_mul_of_nonneg_right hcard hE
    _ = _ := by
      dsimp [E,V]
      rw [show (2^B+3:ℕ) = 2^B+2+1 by omega,pow_succ]
      ring

end ChenTriangle

end PartEOneSmall

section PartEOneSmallSaving

open Finset Filter TwinSwitch.RChenDisp
open scoped Classical

namespace ChenTriangle

/-- The large sieve for three linked columns when the product is below the
square-root threshold by a fixed factor (x^{-δ}). -/
theorem eventually_small_highRect (A B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {P Q R I J : Finset ℕ} {a : ℕ → ℂ} {b : ℕ → ℕ → ℂ} {D L N M : ℕ},
        1 ≤ D → 1 ≤ L → 1 ≤ M → (D:ℝ) ≤ x^(1/2-δ) →
        x^(1/4:ℝ) ≤ N → x^(1/4:ℝ) ≤ M → (N:ℝ)*M ≤ 3*x →
        I ⊆ Ioc N (2*N) → J ⊆ Icc M (2*M) →
        (Real.log x)^(2*(A+2^(2*B+2)+3):ℕ)/2 ≤ (L:ℝ) →
        (∀ p ∈ P, ∀ q ∈ Q, ∀ r ∈ R, a p*b q r ≠ 0 → p*q*r ∈ (Icc 1 D).filter Odd) →
        (∀ p ∈ P, ∀ q ∈ Q, ∀ r ∈ R, a p*b q r ≠ 0 → ∀ n ∈ I, n.Coprime (p*q*r)) →
        (∀ p ∈ P, ∀ q ∈ Q, ∀ r ∈ R, a p*b q r ≠ 0 → ∀ m ∈ J, m.Coprime (p*q*r)) →
        (∀ p ∈ P, ‖a p‖ ≤ (p.divisors.card:ℝ)^B) →
        (∀ q ∈ Q, ∀ r ∈ R, ‖b q r‖ ≤ ((q*r).divisors.card:ℝ)^B) →
        ‖∑ p ∈ P, ∑ q ∈ Q, ∑ r ∈ R, a p*b q r*highRect I J (p*q*r) L‖ ≤
          C*x/(Real.log x)^A := by
  let j := 2^(2*B+2)+3
  let ν := min (δ/2) (1/16:ℝ)
  have hν : 0 < ν := lt_min (by positivity) (by norm_num)
  obtain ⟨K,hK,hsmall⟩ := norm_weighted_small_highRect (2*B+2) hδ
  refine ⟨K*(2^(j+1)+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ)), eventually_power_log_le (2^j) j A hν]
    with x hx hl hpow
  intro P Q R I J a b D L N M hD hL hM hDx hNlo hMlo hNM hI hJ hLcut hact hunitI hunitJ ha hb
  obtain ⟨T,w,hT,hw,hrep,he⟩ := fold_three_small P Q R a b D B hact ha hb
  rw [he (fun d => highRect I J d L)]
  have hi : ∀ d ∈ T, ∀ n ∈ I, Nat.Coprime n d := by
    intro d hd n hn
    obtain ⟨p,hp,q,hq,r,hr,hne,rfl⟩ := hrep d hd
    exact hunitI p hp q hq r hr hne n hn
  have hm : ∀ d ∈ T, ∀ m ∈ J, Nat.Coprime m d := by
    intro d hd m hm
    obtain ⟨p,hp,q,hq,r,hr,hne,rfl⟩ := hrep d hd
    exact hunitJ p hp q hq r hr hne m hm
  have hlog : 0 < Real.log x := by linarith
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hr : (Real.log x)^(A+j) ≤ 2*Real.sqrt (L:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    have hp : (Real.log x)^(2*(A+j)) ≤ 2*(L:ℝ) := by
      have hEq : 2*(A+j) = 2*(A+2^(2*B+2)+3) := by dsimp [j]; omega
      rw [hEq]
      linarith only [hLcut]
    rw [← pow_mul, mul_comm (A+j) 2, mul_pow, Real.sq_sqrt hL0.le]
    linarith only [hp,hL0]
  have hrec : (1:ℝ)/Real.sqrt L ≤ 2/(Real.log x)^(A+j) := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hL0) (by positivity),one_mul]
    exact hr
  have hlog' : 1+Real.log x ≤ 2*Real.log x := by linarith only [hl]
  have hv : (1+Real.log x)^j ≤ 2^j*(Real.log x)^j :=
    (pow_le_pow_left₀ (by positivity) hlog' _).trans_eq (mul_pow _ _ _)
  have he₁ : (1+Real.log x)^j*(1/Real.sqrt L) ≤ 2^(j+1)/(Real.log x)^A := by
    calc
      _ ≤ (2^j*(Real.log x)^j)*(2/(Real.log x)^(A+j)) := by gcongr
      _ = _ := by
        rw [show (2:ℝ)^(j+1) = 2^j*2 from pow_succ _ _, pow_add]
        field_simp
        rw [pow_add]; ring
  have he₂ : (1+Real.log x)^j*x^(-ν) ≤ 1/(Real.log x)^A := by
    refine (mul_le_mul_of_nonneg_right hv (by positivity)).trans ?_
    rw [Real.rpow_natCast, Real.rpow_neg hlog.le, Real.rpow_natCast] at hpow
    simpa only [one_div] using hpow
  refine (hsmall hx hD hL hM hDx hNlo hMlo hNM hI hJ hT hi hm hw).trans ?_
  change K*x*(1+Real.log x)^j*(1/Real.sqrt L+x^(-ν)) ≤ _
  calc
    _ = K*x*((1+Real.log x)^j*(1/Real.sqrt L)+(1+Real.log x)^j*x^(-ν)) := by ring
    _ ≤ K*x*(2^(j+1)/(Real.log x)^A+1/(Real.log x)^A) :=
      mul_le_mul_of_nonneg_left (add_le_add he₁ he₂) (by positivity)
    _ = _ := by ring

end ChenTriangle

end PartEOneSmallSaving
