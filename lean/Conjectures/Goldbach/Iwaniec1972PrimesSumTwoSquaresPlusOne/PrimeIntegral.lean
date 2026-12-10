import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Quadrature

open MeasureTheory Set Real Finset
namespace IwaniecShift

private noncomputable def density (t : ℝ) := 1/(2*t*Real.log t)

private theorem density_cont {a b : ℝ} (ha : 1 < a) :
    ContinuousOn density (Icc a b) := by
  intro t ht
  have h := ha.trans_le ht.1
  have h0 : 0 < t := zero_lt_one.trans h
  have hl := Real.log_pos h
  unfold density
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

private theorem density_integral {a b : ℝ} (ha : 1<a) (hab : a ≤ b) :
    (∫ t in a..b, density t) = (Real.log (Real.log b) - Real.log (Real.log a))/2 := by
  have hd (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt (fun u => Real.log (Real.log u)/2) (density t) t := by
    have h := ha.trans_le ((uIcc_of_le hab ▸ ht).1)
    have ht0 := zero_lt_one.trans h
    have h' := ((Real.hasDerivAt_log ht0.ne').log (Real.log_pos h).ne').div_const 2
    convert h' using 1
    dsimp [density]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((density_cont ha).intervalIntegrable_of_Icc hab)
  linarith only [h]

/-- Weighted prime sums are bounded by the half-dimensional integral with a uniform endpoint error. -/
theorem prime_integral_upper : ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
    ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (m:ℝ) n) → MonotoneOn f (Set.Icc (m:ℝ) n) →
    0 ≤ f m →
    (∑ p ∈ Finset.Ioc m n, primeDensity p * f p) ≤
      (∫ t in (m:ℝ)..n, f t/(2*t*Real.log t)) + C/Real.log m * f n := by
  obtain ⟨C,hC,hQ⟩ := mertens_weighted
  refine ⟨C+1,by positivity,?_⟩
  intro m n hm hmn f hc hmon h0
  have hm' : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hmem (k : ℕ) (hk : k ∈ Finset.Icc m n) : (k:ℝ) ∈ Set.Icc (m:ℝ) n :=
    ⟨by exact_mod_cast (Finset.mem_Icc.mp hk).1,by exact_mod_cast (Finset.mem_Icc.mp hk).2⟩
  have mon : MonotoneOn (fun k : ℕ => f k) (Set.Icc m n) := fun _ ha _ hb hab =>
    hmon (hmem _ (Finset.mem_Icc.mpr ha)) (hmem _ (Finset.mem_Icc.mpr hb)) (by exact_mod_cast hab)
  have hQ' := (abs_le.mp (hQ m n hm hmn (fun k => f k) (fun k hk =>
    h0.trans (hmon ⟨le_rfl,hmn'⟩ (hmem k hk) (hmem k hk).1)) mon)).2
  let d (k : ℕ) := (Real.log (Real.log k) - Real.log (Real.log (k-1:ℕ)))/2
  let F (t : ℝ) := f t*density t
  have hcF : ContinuousOn F (Set.Icc (m:ℝ) n) := hc.mul (density_cont hm')
  have aux (k : ℕ) (hk : m ≤ k) (hkn : k ≤ n) :
      (∑ p ∈ Finset.Ioc m k, f p * d p) ≤ (∫ t in (m:ℝ)..k, F t) + (f k-f m)/Real.log m := by
    induction k,hk using Nat.le_induction with
    | base => simp [Finset.Ioc_eq_empty_of_le (le_refl m)]
    | succ k hk ih =>
      have hk' : (m:ℝ) ≤ k := by exact_mod_cast hk
      have hn' : (k+1:ℕ) ≤ (n:ℝ) := by exact_mod_cast hkn
      have hkk : (k:ℝ) ≤ (k+1:ℕ) := by exact_mod_cast Nat.le_succ k
      have hmk := hm'.trans_le hk'
      have hl := Real.log_pos hm'
      have hdc := density_cont (b:=((k+1:ℕ):ℝ)) hmk
      have hi := hdc.intervalIntegrable_of_Icc (μ:=volume) hkk
      have hf1 := (hcF.mono (Set.Icc_subset_Icc le_rfl (hkk.trans hn'))).intervalIntegrable_of_Icc (μ:=volume) hk'
      have hf2 := (hcF.mono (Set.Icc_subset_Icc hk' hn')).intervalIntegrable_of_Icc (μ:=volume) hkk
      have hd : d (k+1) = ∫ t in (k:ℝ)..(k+1:ℕ), density t := by
        rw [density_integral hmk hkk]; simp [d]
      have hB : d (k+1) ≤ 1/Real.log m := by
        rw [hd]
        have h := intervalIntegral.integral_mono_on hkk hi
          (continuous_const.intervalIntegrable _ _ : IntervalIntegrable (fun _ : ℝ => 1/Real.log m) volume k (k+1:ℕ))
          (fun t ht => by
            have ht0 := hk'.trans ht.1
            have h1 := hm'.trans_le ht0
            have h' := Real.log_le_log (zero_lt_one.trans hm') ht0
            unfold density
            apply one_div_le_one_div_of_le hl
            nlinarith only [h',mul_nonneg (by linarith : 0≤2*t-1) (Real.log_pos h1).le])
        simpa [intervalIntegral.integral_const,smul_eq_mul] using h
      have hleft : f k*d (k+1) ≤ ∫ t in (k:ℝ)..(k+1:ℕ), F t := by
        rw [hd,←intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_mono_on hkk (hi.const_mul _) hf2
        intro t ht
        apply mul_le_mul_of_nonneg_right (hmon ⟨hk',hkk.trans hn'⟩ ⟨hk'.trans ht.1,ht.2.trans hn'⟩ ht.1)
        unfold density
        have ht1 := hmk.trans_le ht.1
        have := Real.log_pos ht1
        positivity
      have hfk : f k ≤ f (k+1:ℕ) := hmon ⟨hk',hkk.trans hn'⟩ ⟨hk'.trans hkk,hn'⟩ hkk
      rw [Finset.sum_Ioc_succ_top hk,←intervalIntegral.integral_add_adjacent_intervals hf1 hf2]
      have hh := ih (by omega)
      have hw := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hfk)
      simp only [div_eq_mul_inv] at hh hw ⊢
      nlinarith only [hh,hleft,hw]
  change (∑ k ∈ Finset.Ioc m n, f k * (primeDensity k - d k)) ≤ _ at hQ'
  simp only [mul_sub,Finset.sum_sub_distrib] at hQ'
  have hf : F = fun t => f t/(2*t*Real.log t) := by funext t; dsimp [F,density]; ring
  have h := aux n hmn le_rfl
  rw [hf,sub_div] at h
  dsimp only at h
  simp_rw [mul_comm (primeDensity _) _]
  rw [add_div]
  have hnorm : f n/Real.log m = (1/Real.log m)*f n := by ring
  rw [hnorm] at h
  nlinarith only [hQ',h,div_nonneg h0 (Real.log_pos hm').le]

end IwaniecShift
